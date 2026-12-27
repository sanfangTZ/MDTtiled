#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MDTtiled 多人协作服务端（mdt-collab-server）

让两台或更多安装了 MDTtiled 的手机，通过一台公网服务器实时协作编辑同一张地图。
只用 Python 3 标准库，不需要 pip 安装任何第三方包，也不需要数据库。
地图快照只存在内存里，服务重启即清空；不写入磁盘。

启动：
    python3 mdt-collab-server.py --port 8765
    （记得在云服务器安全组 / 防火墙放行 TCP 8765 端口）

房间规则：
    - 第 1 个人在 App 里「创建房间」成为房主；
    - 之后用房间链接 / 房间码加入的人都是成员；
    - 所有人都能编辑并实时同步；房主额外可以切换 / 新建 / 打开其他地图，切换后自动推送全员；
    - 房主离开后，房主身份自动移交给最早加入的成员；
    - 空房间保留 15 分钟，期间重连还能恢复刚才的地图。

协议（WebSocket，路径 /ws，全部是 JSON 文本帧）见说明文档。
"""

import argparse
import base64
import hashlib
import json
import random
import socket
import struct
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse
import html

GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
MAX_FRAME = 12 * 1024 * 1024
MAX_MAP_CHARS = 10 * 1024 * 1024
ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
CODE_LEN = 6

ROOMS = {}
LOCK = threading.RLock()
NEXT_CID = [1]
MAX_MEMBERS = 6
ROOM_TTL = 900


def log(msg):
    print("[%s] %s" % (time.strftime("%H:%M:%S"), msg), flush=True)


class Client:
    def __init__(self, cid, handler, name="玩家"):
        self.cid = cid
        self.handler = handler
        self.name = name
        self.room = None
        self.role = None
        self.send_lock = threading.Lock()
        self.alive = True


class Room:
    def __init__(self, code):
        self.code = code
        self.rev = 0
        self.data = None
        self.members = {}
        self.host_id = None
        self.created_at = time.time()
        self.last_active = time.time()


def next_cid():
    with LOCK:
        v = NEXT_CID[0]
        NEXT_CID[0] += 1
        return v


def new_room_code():
    with LOCK:
        while True:
            code = "".join(random.choice(ALPHABET) for _ in range(CODE_LEN))
            if code not in ROOMS:
                return code


def members_of(room):
    with LOCK:
        arr = list(room.members.values())
    arr.sort(key=lambda c: (0 if c.role == "host" else 1, c.cid))
    return [{"id": c.cid, "name": c.name, "role": c.role} for c in arr]


def room_brief(room):
    with LOCK:
        return {
            "code": room.code,
            "online": len(room.members),
            "members": members_of(room),
            "rev": room.rev,
            "has_map": room.data is not None,
            "last_active": int(room.last_active),
        }


def sweep_rooms():
    now = time.time()
    dead = []
    with LOCK:
        for code, room in ROOMS.items():
            if not room.members and now - room.last_active > ROOM_TTL:
                dead.append(code)
        for code in dead:
            ROOMS.pop(code, None)
    if dead:
        log("清理过期房间: " + ", ".join(dead))


# ---------------- WebSocket 底层 ----------------

def read_exact(rfile, n):
    buf = bytearray()
    while len(buf) < n:
        chunk = rfile.read(n - len(buf))
        if not chunk:
            raise EOFError("closed")
        buf += chunk
    return bytes(buf)


def read_frame(rfile):
    b1, b2 = read_exact(rfile, 2)
    fin = bool(b1 & 0x80)
    opcode = b1 & 0x0F
    masked = bool(b2 & 0x80)
    length = b2 & 0x7F
    if length == 126:
        length = struct.unpack(">H", read_exact(rfile, 2))[0]
    elif length == 127:
        length = struct.unpack(">Q", read_exact(rfile, 8))[0]
    if length > MAX_FRAME:
        raise ValueError("frame too large: %d" % length)
    mask = read_exact(rfile, 4) if masked else None
    payload = read_exact(rfile, length) if length else b""
    if mask:
        payload = bytes(b ^ mask[i & 3] for i, b in enumerate(payload))
    return fin, opcode, payload


def build_frame(opcode, payload):
    head = bytearray()
    head.append(0x80 | (opcode & 0x0F))
    n = len(payload)
    if n < 126:
        head.append(n)
    elif n < 65536:
        head.append(126)
        head += struct.pack(">H", n)
    else:
        head.append(127)
        head += struct.pack(">Q", n)
    return bytes(head) + payload


def send_json(client, obj):
    if not client.alive:
        return False
    try:
        payload = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        frame = build_frame(0x1, payload)
        with client.send_lock:
            client.handler.wfile.write(frame)
            client.handler.wfile.flush()
        return True
    except Exception:
        client.alive = False
        return False


def send_error(client, code, message):
    send_json(client, {"type": "error", "code": code, "message": message})


def broadcast_members(room, targets=None):
    with LOCK:
        arr = list(room.members.values()) if targets is None else list(targets)
    msg = {"type": "members", "members": members_of(room)}
    for c in arr:
        send_json(c, msg)


# ---------------- 消息处理 ----------------

def handle_create(client, msg):
    name = str(msg.get("name") or "").strip()[:24] or "房主"
    data = msg.get("data")
    if data is not None and (not isinstance(data, str) or len(data) > MAX_MAP_CHARS):
        send_error(client, "bad_data", "地图数据无效或过大")
        return
    with LOCK:
        if client.room is not None:
            send_error(client, "already_in_room", "你已经在房间里了，请先离开当前房间")
            return
        sweep_rooms()
        code = new_room_code()
        room = Room(code)
        room.rev = 1
        room.data = data
        room.host_id = client.cid
        client.role = "host"
        client.room = code
        client.name = name
        room.members[client.cid] = client
        ROOMS[code] = room
        welcome = {
            "type": "welcome",
            "room": code,
            "role": "host",
            "peer": client.cid,
            "rev": 1,
            "members": members_of(room),
            "data": data,
        }
        send_json(client, welcome)
    log("创建房间 %s，房主 #%d %s" % (code, client.cid, name))


def handle_join(client, msg):
    code = str(msg.get("room") or "").strip().upper()
    name = str(msg.get("name") or "").strip()[:24] or "成员"
    if not code:
        send_error(client, "bad_room", "请填写房间码")
        return
    with LOCK:
        if client.room is not None:
            send_error(client, "already_in_room", "你已经在房间里了，请先离开当前房间")
            return
        sweep_rooms()
        room = ROOMS.get(code)
        if room is None:
            send_error(client, "no_room", "房间不存在或已过期，请确认房间码，或让房主重新创建房间")
            return
        if len(room.members) >= MAX_MEMBERS:
            send_error(client, "room_full", "房间人数已满（最多 %d 人）" % MAX_MEMBERS)
            return
        client.name = name
        client.role = "member"
        client.room = code
        room.members[client.cid] = client
        room.last_active = time.time()
        data = room.data
        others = [c for c in room.members.values() if c is not client]
        welcome = {
            "type": "welcome",
            "room": code,
            "role": "member",
            "peer": client.cid,
            "rev": room.rev,
            "members": members_of(room),
            "data": data,
        }
        send_json(client, welcome)
        broadcast_members(room, targets=others)
    log("成员 #%d %s 加入房间 %s" % (client.cid, name, code))


def handle_map(client, msg):
    data = msg.get("data")
    if not isinstance(data, str) or not data or len(data) > MAX_MAP_CHARS:
        send_error(client, "bad_data", "地图数据无效或过大")
        return
    with LOCK:
        room = ROOMS.get(client.room) if client.room else None
        if room is None or client.cid not in room.members:
            send_error(client, "not_in_room", "你不在任何房间中")
            return
        room.rev += 1
        room.data = data
        room.last_active = time.time()
        rev = room.rev
        out = {
            "type": "map",
            "from": client.cid,
            "fromName": client.name,
            "rev": rev,
            "data": data,
        }
        send_json(client, {"type": "ack", "rev": rev})
        for c in room.members.values():
            if c is not client:
                send_json(c, out)


def handle_rename(client, msg):
    name = str(msg.get("name") or "").strip()[:24]
    if not name:
        return
    client.name = name
    with LOCK:
        room = ROOMS.get(client.room) if client.room else None
    if room is not None:
        broadcast_members(room)


def handle_leave(client, reason=""):
    with LOCK:
        code = client.room
        client.room = None
        client.alive = False
        if code is None:
            return
        room = ROOMS.get(code)
        if room is None:
            return
        room.members.pop(client.cid, None)
        room.last_active = time.time()
        if room.host_id == client.cid:
            room.host_id = None
            if room.members:
                nxt = min(room.members.values(), key=lambda c: c.cid)
                nxt.role = "host"
                room.host_id = nxt.cid
        remaining = len(room.members)
        new_host = room.host_id
        members = list(room.members.values())
    log("成员 #%d %s 离开房间 %s（剩余 %d 人）%s" % (
        client.cid, client.name, code, remaining, (" · " + reason) if reason else ""))
    if remaining > 0:
        broadcast_members(room, targets=members)
        if new_host is not None:
            for c in members:
                send_json(c, {"type": "host", "peer": new_host})
    else:
        log("房间 %s 已无人，保留 %d 秒等待重连" % (code, ROOM_TTL))


def handle_message(client, msg):
    t = msg.get("type")
    if t == "create":
        handle_create(client, msg)
    elif t == "join":
        handle_join(client, msg)
    elif t == "map":
        handle_map(client, msg)
    elif t == "name":
        handle_rename(client, msg)
    elif t == "ping":
        send_json(client, {"type": "pong", "t": int(time.time() * 1000)})
    elif t == "leave":
        handle_leave(client, "主动离开")
    else:
        send_error(client, "bad_type", "未知消息类型")


# ---------------- HTTP + WebSocket 入口 ----------------

class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "MDTtiledCollab/1.0"

    def log_message(self, fmt, *args):
        pass

    def send_html(self, code, html):
        body = html.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        try:
            self.wfile.write(body)
        except Exception:
            pass

    def send_json(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False, indent=2).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        try:
            self.wfile.write(body)
        except Exception:
            pass

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path
        if path == "/ws":
            self.handle_ws()
            return
        if path == "/health":
            with LOCK:
                rc = len(ROOMS)
                online = sum(len(r.members) for r in ROOMS.values())
            self.send_json(200, {"ok": True, "rooms": rc, "online": online})
            return
        if path == "/api/rooms":
            sweep_rooms()
            with LOCK:
                arr = [room_brief(r) for r in ROOMS.values()]
            self.send_json(200, {"rooms": arr})
            return
        if path == "/join":
            q = parse_qs(parsed.query)
            code = (q.get("room") or [""])[0].strip().upper()
            self.join_page(code)
            return
        if path in ("/", "/index.html"):
            self.index_page()
            return
        self.send_html(404, self.page("404", "<h1>页面不存在</h1><p>可用路径：/join?room=房间码、/health、/api/rooms</p>"))

    def page(self, title, body):
        return (
            "<!DOCTYPE html><html lang='zh-CN'><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width,initial-scale=1'>"
            "<title>" + title + "</title>"
            "<style>"
            "body{margin:0;background:#0a0e15;color:#dce5f2;font-family:sans-serif;}"
            ".wrap{max-width:560px;margin:0 auto;padding:28px 18px;line-height:1.75;}"
            "h1{font-size:22px;margin:0 0 10px;}"
            "h2{font-size:16px;margin:22px 0 6px;color:#8fb8ff;}"
            ".card{background:#131a26;border:1px solid #233043;border-radius:12px;padding:14px 16px;margin:12px 0;}"
            ".code{font-size:26px;letter-spacing:4px;font-weight:bold;color:#7fe0a0;}"
            ".dim{color:#93a4bd;font-size:13px;}"
            "code{background:#1b2536;padding:2px 6px;border-radius:6px;color:#ffd479;word-break:break-all;}"
            "a{color:#8fb8ff;}"
            "</style></head><body><div class='wrap'>" + body + "</div></body></html>"
        )

    def index_page(self):
        with LOCK:
            arr = [room_brief(r) for r in ROOMS.values()]
            online = sum(len(r.members) for r in ROOMS.values())
        rows = ""
        for r in sorted(arr, key=lambda x: -x["last_active"]):
            state = ("在线 %d 人" % r["online"]) if r["online"] > 0 else "等待重连"
            names = "、".join(
                m["name"] + ("（房主）" if m["role"] == "host" else "") for m in r["members"]
            ) or "暂无"
            rows += (
                "<div class='card'><span class='code' style='font-size:20px'>" + r["code"] + "</span> "
                "<span class='dim'>· " + state + " · 同步版本 " + str(r["rev"]) + "</span><br>"
                "<span class='dim'>成员：" + names + "</span><br>"
                "<a href='/join?room=" + r["code"] + "'>进入房间页</a></div>"
            )
        if not rows:
            rows = "<div class='card dim'>当前还没有房间。请在 App 里打开「菜单 → 多人协作房间 → 创建房间」。</div>"
        body = (
            "<h1>MDTtiled 多人协作服务端</h1>"
            "<p class='dim'>运行中 · 当前 " + str(len(arr)) + " 个房间 · 在线 " + str(online) + " 人</p>"
            "<h2>如何协作</h2>"
            "<p>1. 房主在 MDTtiled 里打开要协作的地图，进入「菜单 → 多人协作房间」，填服务器地址后点「创建房间」。</p>"
            "<p>2. 房主把 App 里生成的房间链接发给好友，好友在 App 里粘贴链接点「加入房间」（或填房间码）。</p>"
            "<p>3. 双方对地图的修改会实时同步；房主还可以随时切换地图，切换后全体自动同步。</p>"
            "<h2>房间列表</h2>" + rows
        )
        self.send_html(200, self.page("MDTtiled 协作服务端", body))

    def join_page(self, code):
        if not code:
            self.send_html(400, self.page("缺少房间码", "<h1>缺少房间码</h1><p>链接应形如 <code>/join?room=ABC123</code></p>"))
            return
        with LOCK:
            room = ROOMS.get(code)
            brief = room_brief(room) if room else None
        if brief is None:
            body = (
                "<h1>房间 " + code + " 不存在</h1>"
                "<p class='dim'>可能房间码写错了，或者房间已经过期（空房间保留 15 分钟）。请让房主重新创建房间后再加入。</p>"
            )
            self.send_html(404, self.page("房间不存在", body))
            return
        names = "、".join(
            m["name"] + ("（房主）" if m["role"] == "host" else "") for m in brief["members"]
        ) or "暂无"
        host = html.escape(self.headers.get("Host", ""), quote=True)
        body = (
            "<h1>协作房间</h1>"
            "<div class='card'><span class='dim'>房间码</span><br><span class='code'>" + brief["code"] + "</span><br>"
            "<span class='dim'>在线 " + str(brief["online"]) + " 人 · 成员：" + names + "</span></div>"
            "<h2>用 MDTtiled 加入</h2>"
            "<p>打开 MDTtiled → 右上角「菜单」→「多人协作房间」→ 在「服务器地址 / 房间链接」里粘贴下面这一行 → 点「加入房间」：</p>"
            "<div class='card'><code>http://" + host + "/join?room=" + brief["code"] + "</code></div>"
            "<p class='dim'>App 会自动从链接中识别服务器地址和房间码。也可以分开填写服务器地址 <code>" + host + "</code> 和房间码 <code>" + brief["code"] + "</code>。</p>"
            "<h2>提示</h2>"
            "<p class='dim'>你和房间里的所有成员会实时同步同一张地图。房主可以切换地图，成员加入后会自动收到当前地图。"
            "这是公网明文 WebSocket 连接，请不要在房间里传输敏感信息。</p>"
        )
        self.send_html(200, self.page("加入房间 " + brief["code"], body))

    def handle_ws(self):
        upgrade = (self.headers.get("Upgrade") or "").lower()
        key = self.headers.get("Sec-WebSocket-Key")
        if upgrade != "websocket" or not key:
            self.send_html(400, "需要 WebSocket 连接")
            return
        accept = base64.b64encode(hashlib.sha1((key + GUID).encode("ascii")).digest()).decode("ascii")
        try:
            self.wfile.write((
                "HTTP/1.1 101 Switching Protocols\r\n"
                "Upgrade: websocket\r\n"
                "Connection: Upgrade\r\n"
                "Sec-WebSocket-Accept: " + accept + "\r\n\r\n"
            ).encode("ascii"))
            self.wfile.flush()
        except Exception:
            return

        client = Client(next_cid(), self)
        log("新连接 #%d 来自 %s" % (client.cid, self.client_address[0]))
        frag_opcode = None
        frag_buf = bytearray()
        try:
            while True:
                fin, opcode, payload = read_frame(self.rfile)
                if opcode == 0x8:
                    try:
                        with client.send_lock:
                            self.wfile.write(build_frame(0x8, payload[:2]))
                            self.wfile.flush()
                    except Exception:
                        pass
                    break
                if opcode == 0x9:
                    with client.send_lock:
                        self.wfile.write(build_frame(0xA, payload))
                        self.wfile.flush()
                    continue
                if opcode == 0xA:
                    continue
                if opcode in (0x1, 0x2):
                    frag_opcode = opcode
                    frag_buf = bytearray(payload)
                elif opcode == 0x0:
                    if frag_opcode is None:
                        continue
                    frag_buf += payload
                else:
                    continue
                if not fin:
                    continue
                if len(frag_buf) > MAX_FRAME:
                    frag_opcode = None
                    frag_buf = bytearray()
                    send_error(client, "too_large", "消息过大")
                    continue
                if frag_opcode == 0x1:
                    try:
                        msg = json.loads(frag_buf.decode("utf-8"))
                        if isinstance(msg, dict):
                            handle_message(client, msg)
                    except Exception as e:
                        send_error(client, "bad_json", "消息不是合法 JSON：" + str(e))
                else:
                    send_error(client, "bad_frame", "只支持文本 JSON 消息")
                frag_opcode = None
                frag_buf = bytearray()
        except (EOFError, ConnectionError, OSError):
            pass
        except Exception as e:
            log("连接 #%d 异常: %s" % (client.cid, e))
        finally:
            handle_leave(client, "连接断开")
            self.close_connection = True


def main():
    global MAX_MEMBERS, ROOM_TTL
    ap = argparse.ArgumentParser(description="MDTtiled 多人协作服务端")
    ap.add_argument("--host", default="0.0.0.0", help="监听地址，默认 0.0.0.0")
    ap.add_argument("--port", type=int, default=8765, help="监听端口，默认 8765")
    ap.add_argument("--max-members", type=int, default=6, help="单房间最多人数，默认 6")
    ap.add_argument("--room-ttl", type=int, default=900, help="空房间保留秒数，默认 900")
    args = ap.parse_args()
    MAX_MEMBERS = max(2, args.max_members)
    ROOM_TTL = max(30, args.room_ttl)

    ip = "你的公网IP"
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
    except Exception:
        pass
    log("MDTtiled 多人协作服务端已启动")
    log("监听 %s:%d · 房间上限 %d 人 · 空房间保留 %d 秒" % (args.host, args.port, MAX_MEMBERS, ROOM_TTL))
    log("WebSocket 地址: ws://%s:%d/ws" % (ip, args.port))
    log("状态页: http://%s:%d/" % (ip, args.port))
    log("App 内「服务器地址」填: %s:%d" % (ip, args.port))
    httpd = ThreadingHTTPServer((args.host, args.port), Handler)
    httpd.daemon_threads = True
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        log("正在关闭")
    finally:
        httpd.server_close()


if __name__ == "__main__":
    main()
