// VLESS-terminating relay with direct egress, for Netlify Server.
// Node.js port of ../render/relay-direct.py / ../deno/main.ts.
// Zero dependencies: WebSocket framing is implemented by hand, the
// same way wsframing.py does it for the Python relay.
//
// A phone client (Shadowrocket, VLESS over wss://) connects to /vless.
// This relay speaks VLESS itself: it checks the UUID, parses the target
// address, dials it directly from this host's own network, and splices
// bytes. The phone's TLS to the destination is end-to-end, so the
// destination's real certificate is what the phone sees.
//
// Netlify Server entry file: export an http.Server (not listening);
// Netlify runs it as a long-lived instance that scales to zero after
// ~5 idle minutes. WebSocket connections are capped at the plan's
// request-duration limit (30 min on Free); clients reconnect.
//
// Endpoints:
//   GET /health  -> 200 "ok" (500 if VLESS_UUID is not configured)
//   GET /        -> 200 short text
//   GET /vless   -> WebSocket; VLESS over WS, TCP (cmd 1) and UDP (cmd 2).
//
// Config (environment):
//   VLESS_UUID      required; the only credential. Connections with any
//                   other UUID are closed without a response.
//   ALLOW_LOOPBACK  "1" to allow loopback targets (local testing only).
//                   Default: loopback/private/link-local targets refused.
//   DOH_URL         DNS-over-HTTPS endpoint for UDP/53 (default
//                   https://dns.google/dns-query).
//
// UDP: datagrams to port 53 are answered via DNS-over-HTTPS (raw UDP
// egress is not guaranteed on serverless-ish hosts); other UDP targets
// use a raw UDP socket and are dropped if the platform refuses it.
//
// Safety: target port 25 (SMTP) refused; every resolved address must be
// a public unicast IP before anything is dialed, and the checked IP is
// the one dialed. No logs of traffic content; only connection
// open/close and target host:port.

import { createServer } from "node:http";
import { createHash } from "node:crypto";
import { connect as tcpConnect } from "node:net";
import { createSocket as udpCreateSocket } from "node:dgram";
import { lookup } from "node:dns/promises";

const VLESS_UUID = (process.env.VLESS_UUID ?? "").trim().toLowerCase();
const ALLOW_LOOPBACK = process.env.ALLOW_LOOPBACK === "1";
const DOH_URL = process.env.DOH_URL ?? "https://dns.google/dns-query";

const CMD_TCP = 0x01;
const CMD_UDP = 0x02;
const WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";

function log(msg) {
  console.log(`[${new Date().toISOString().slice(11, 19)}] ${msg}`);
}

function parseUuid(s) {
  const hex = s.replace(/-/g, "");
  if (!/^[0-9a-fA-F]{32}$/.test(hex)) return null;
  return Buffer.from(hex, "hex");
}

const EXPECTED_UUID = VLESS_UUID ? parseUuid(VLESS_UUID) : null;

// --- target policy (same as the Deno port) ---

function ipv4ToBytes(ip) {
  const parts = ip.split(".");
  if (parts.length !== 4) return null;
  const nums = [];
  for (const p of parts) {
    if (!/^\d+$/.test(p)) return null;
    const n = parseInt(p, 10);
    if (n < 0 || n > 255) return null;
    nums.push(n);
  }
  return nums;
}

function ipv6ToBytes(ip) {
  const clean = ip.replace(/^\[|\]$/g, "");
  const [head, tail] = clean.split("::");
  const groupsToBytes = (groups) => {
    if (groups.length !== 8) return null;
    const out = new Uint8Array(16);
    for (let i = 0; i < 8; i++) {
      const v = parseInt(groups[i], 16);
      if (isNaN(v) || v < 0 || v > 0xffff) return null;
      out[i * 2] = v >> 8;
      out[i * 2 + 1] = v & 0xff;
    }
    return out;
  };
  if (tail === undefined) return groupsToBytes(clean.split(":"));
  const hGroups = head ? head.split(":") : [];
  const tGroups = tail ? tail.split(":") : [];
  const missing = 8 - hGroups.length - tGroups.length;
  if (missing < 1) return null;
  return groupsToBytes([...hGroups, ...Array(missing).fill("0"), ...tGroups]);
}

function isPublicUnicast(ip) {
  const v4 = ipv4ToBytes(ip);
  if (v4) {
    const [a, b] = v4;
    if (a === 0 || a === 10) return false;
    if (a === 100 && b >= 64 && b <= 127) return false; // CGNAT
    if (a === 127) return false; // loopback
    if (a === 169 && b === 254) return false; // link-local
    if (a === 172 && b >= 16 && b <= 31) return false; // 172.16/12
    if (a === 192 && b === 0) return false;
    if (a === 192 && b === 168) return false;
    if (a === 198 && (b === 18 || b === 19)) return false; // benchmarking
    if (a >= 224) return false; // multicast + reserved
    return true;
  }
  const v6 = ipv6ToBytes(ip);
  if (v6) {
    if (v6.every((x) => x === 0)) return false; // ::
    if (v6.slice(0, 15).every((x) => x === 0) && v6[15] === 1) return false; // ::1
    if (v6[0] === 0xfe && (v6[1] & 0xc0) === 0x80) return false; // fe80::/10
    if (v6[0] === 0xfc || v6[0] === 0xfd) return false; // ULA
    if (v6[0] === 0xff) return false; // multicast
    if (v6[0] === 0x20 && v6[1] === 0x01 && v6[2] === 0x0d && v6[3] === 0xb8) {
      return false; // documentation
    }
    return true;
  }
  return false;
}

/** Resolve host, check every address, return the address to dial. */
async function resolveAllowed(host, port) {
  if (port === 25) return null;
  let addrs;
  try {
    addrs = await lookup(host, { all: true, verbatim: true });
  } catch {
    return null;
  }
  if (!addrs || addrs.length === 0) return null;
  if (!ALLOW_LOOPBACK) {
    for (const a of addrs) {
      if (!isPublicUnicast(a.address)) return null;
    }
  }
  return addrs[0];
}

// --- VLESS header ---

function parseVlessHeader(buf) {
  if (buf.length < 1 + 16 + 1 + 1 + 2 + 1) return { needMore: true };
  const ver = buf[0];
  const uuid = buf.subarray(1, 17);
  const addonLen = buf[17];
  let pos = 18 + addonLen;
  if (buf.length < pos + 1 + 2 + 1) return { needMore: true };
  const cmd = buf[pos];
  const port = (buf[pos + 1] << 8) | buf[pos + 2];
  const atyp = buf[pos + 3];
  pos += 4;
  let host;
  if (atyp === 0x01) {
    if (buf.length < pos + 4) return { needMore: true };
    host = `${buf[pos]}.${buf[pos + 1]}.${buf[pos + 2]}.${buf[pos + 3]}`;
    pos += 4;
  } else if (atyp === 0x02) {
    if (buf.length < pos + 1) return { needMore: true };
    const ln = buf[pos];
    if (buf.length < pos + 1 + ln) return { needMore: true };
    host = buf.subarray(pos + 1, pos + 1 + ln).toString("utf8");
    pos += 1 + ln;
  } else if (atyp === 0x03) {
    if (buf.length < pos + 16) return { needMore: true };
    const groups = [];
    for (let i = 0; i < 8; i++) {
      groups.push(((buf[pos + i * 2] << 8) | buf[pos + i * 2 + 1]).toString(16));
    }
    host = groups.join(":");
    pos += 16;
  } else {
    return { error: `bad address type ${atyp}` };
  }
  return { parsed: { version: ver, uuid, cmd, host, port, rest: buf.subarray(pos) } };
}

// --- minimal WebSocket layer (server side) ---

class WsConnection {
  constructor(socket) {
    this.socket = socket;
    this.buffer = Buffer.alloc(0);
    this.fragments = [];
    this.fragmentOpcode = null;
    this.closed = false;
    this.onmessage = null; // (Buffer) => void
    this.onclose = null; // () => void
    socket.on("data", (chunk) => this._feed(chunk));
    socket.on("close", () => this._emitClose());
    socket.on("error", () => this._emitClose());
  }

  _emitClose() {
    if (this.closed) return;
    this.closed = true;
    if (this.onclose) this.onclose();
  }

  _feed(chunk) {
    this.buffer = this.buffer.length ? Buffer.concat([this.buffer, chunk]) : chunk;
    for (;;) {
      const frame = this._parseFrame();
      if (!frame) return;
      const { fin, opcode, payload } = frame;
      if (opcode === 0x8) { // close
        this.close();
        return;
      }
      if (opcode === 0x9) { // ping -> pong
        this._sendFrame(0xa, payload);
        continue;
      }
      if (opcode === 0xa) continue; // pong
      if (opcode === 0x0) { // continuation
        this.fragments.push(payload);
        if (fin) {
          const msg = Buffer.concat(this.fragments);
          this.fragments = [];
          this.fragmentOpcode = null;
          if (this.onmessage) this.onmessage(msg);
        }
        continue;
      }
      // text (0x1) or binary (0x2)
      if (fin) {
        if (this.onmessage) this.onmessage(payload);
      } else {
        this.fragmentOpcode = opcode;
        this.fragments = [payload];
      }
    }
  }

  _parseFrame() {
    const buf = this.buffer;
    if (buf.length < 2) return null;
    const fin = (buf[0] & 0x80) !== 0;
    const opcode = buf[0] & 0x0f;
    const masked = (buf[1] & 0x80) !== 0;
    let len = buf[1] & 0x7f;
    let pos = 2;
    if (len === 126) {
      if (buf.length < pos + 2) return null;
      len = buf.readUInt16BE(pos);
      pos += 2;
    } else if (len === 127) {
      if (buf.length < pos + 8) return null;
      const big = buf.readBigUInt64BE(pos);
      if (big > 16n * 1024n * 1024n) { this.close(); return null; }
      len = Number(big);
      pos += 8;
    }
    let mask = null;
    if (masked) {
      if (buf.length < pos + 4) return null;
      mask = buf.subarray(pos, pos + 4);
      pos += 4;
    }
    if (buf.length < pos + len) return null;
    let payload = buf.subarray(pos, pos + len);
    this.buffer = buf.subarray(pos + len);
    if (mask) {
      payload = Buffer.from(payload);
      for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i & 3];
    }
    return { fin, opcode, payload };
  }

  _sendFrame(opcode, payload) {
    if (this.closed || this.socket.destroyed) return;
    const len = payload.length;
    let header;
    if (len < 126) {
      header = Buffer.from([0x80 | opcode, len]);
    } else if (len < 65536) {
      header = Buffer.alloc(4);
      header[0] = 0x80 | opcode;
      header[1] = 126;
      header.writeUInt16BE(len, 2);
    } else {
      header = Buffer.alloc(10);
      header[0] = 0x80 | opcode;
      header[1] = 127;
      header.writeBigUInt64BE(BigInt(len), 2);
    }
    try {
      this.socket.write(Buffer.concat([header, payload]));
    } catch { /* ignore */ }
  }

  send(data) {
    this._sendFrame(0x2, Buffer.isBuffer(data) ? data : Buffer.from(data));
  }

  close() {
    if (this.closed) return;
    this._sendFrame(0x8, Buffer.alloc(0));
    this._emitClose();
    try { this.socket.end(); } catch { /* ignore */ }
    setTimeout(() => { try { this.socket.destroy(); } catch { /* ignore */ } }, 250).unref?.();
  }
}

// --- relay logic ---

async function dohAnswer(query) {
  try {
    const res = await fetch(DOH_URL, {
      method: "POST",
      headers: {
        "Content-Type": "application/dns-message",
        Accept: "application/dns-message",
      },
      body: query,
      signal: AbortSignal.timeout(10000),
    });
    if (!res.ok) return null;
    return Buffer.from(await res.arrayBuffer());
  } catch {
    return null;
  }
}

function handleTcp(ws, addr, host, port, firstPayload, label) {
  const tcp = tcpConnect({ host: addr.address, port, family: addr.family });
  tcp.setNoDelay(true);
  let done = false;
  const finish = () => {
    if (done) return;
    done = true;
    try { tcp.destroy(); } catch { /* ignore */ }
    ws.close();
    log(`${label}: tcp ${host}:${port} done`);
  };
  tcp.on("connect", () => {
    log(`${label}: tcp -> ${host}:${port} (resolved ${addr.address})`);
    if (firstPayload.length > 0) tcp.write(firstPayload);
  });
  tcp.on("data", (chunk) => {
    ws.send(chunk);
    if (ws.socket.writableLength > 1024 * 1024) {
      tcp.pause();
      ws.socket.once("drain", () => tcp.resume());
    }
  });
  tcp.on("error", (e) => {
    log(`${label}: dial ${host}:${port} failed (${e.code ?? e.message})`);
    finish();
  });
  tcp.on("close", finish);
  ws.onmessage = (data) => {
    if (data.length > 0) tcp.write(data);
  };
  ws.onclose = finish;
}

function handleUdp(ws, addr, host, port, firstPayload, label) {
  log(`${label}: udp -> ${host}:${port} (resolved ${addr.address})`);
  const isDns = port === 53;
  let udp = null;
  if (!isDns) {
    try {
      udp = udpCreateSocket(addr.family === 6 ? "udp6" : "udp4");
      udp.on("message", (msg) => {
        const framed = Buffer.alloc(2 + msg.length);
        framed.writeUInt16BE(msg.length, 0);
        msg.copy(framed, 2);
        ws.send(framed);
      });
      udp.on("error", () => { try { udp.close(); } catch { /* ignore */ } udp = null; });
      udp.connect(port, addr.address);
    } catch {
      log(`${label}: raw UDP unavailable for ${host}:${port}, dropping datagrams`);
      udp = null;
    }
  }
  let buf = Buffer.from(firstPayload);
  const feed = async (data) => {
    buf = buf.length ? Buffer.concat([buf, data]) : Buffer.from(data);
    while (buf.length >= 2) {
      const ln = buf.readUInt16BE(0);
      if (buf.length < 2 + ln) return;
      const dgram = buf.subarray(2, 2 + ln);
      buf = buf.subarray(2 + ln);
      if (dgram.length === 0) continue;
      if (isDns) {
        const answer = await dohAnswer(Buffer.from(dgram));
        if (answer && !ws.closed) {
          const framed = Buffer.alloc(2 + answer.length);
          framed.writeUInt16BE(answer.length, 0);
          answer.copy(framed, 2);
          ws.send(framed);
        }
      } else if (udp) {
        try { udp.send(dgram); } catch { /* ignore */ }
      }
    }
  };
  feed(Buffer.alloc(0));
  ws.onmessage = (data) => { if (data.length > 0) feed(data); };
  ws.onclose = () => {
    try { udp?.close(); } catch { /* ignore */ }
    log(`${label}: udp ${host}:${port} done`);
  };
}

function handleVless(ws, label) {
  if (EXPECTED_UUID === null) {
    log(`${label}: VLESS_UUID not configured, refusing`);
    ws.close();
    return;
  }
  let buf = Buffer.alloc(0);
  let headerDone = false;
  ws.onmessage = async (data) => {
    if (headerDone || data.length === 0) return;
    buf = buf.length ? Buffer.concat([buf, data]) : Buffer.from(data);
    const r = parseVlessHeader(buf);
    if (r.error) {
      log(`${label}: bad vless header (${r.error})`);
      ws.close();
      return;
    }
    if (r.needMore) {
      if (buf.length > 65536) {
        log(`${label}: header too large`);
        ws.close();
      }
      return;
    }
    headerDone = true;
    const { version, uuid, cmd, host, port, rest } = r.parsed;
    if (!uuid.equals(EXPECTED_UUID)) {
      log(`${label}: uuid mismatch`);
      ws.close();
      return;
    }
    if (cmd !== CMD_TCP && cmd !== CMD_UDP) {
      log(`${label}: unsupported cmd ${cmd}`);
      ws.close();
      return;
    }
    if (!host || port === 25) {
      log(`${label}: target refused ${host}:${port}`);
      ws.close();
      return;
    }
    const addr = await resolveAllowed(host, port);
    if (!addr) {
      log(`${label}: target refused ${host}:${port} (policy/resolution)`);
      ws.close();
      return;
    }
    if (ws.closed) return;
    ws.send(Buffer.from([version, 0]));
    if (cmd === CMD_TCP) handleTcp(ws, addr, host, port, rest, label);
    else handleUdp(ws, addr, host, port, rest, label);
  };
  ws.onclose = () => log(`${label} gone`);
}

// --- HTTP server ---

const server = createServer((req, res) => {
  const { pathname } = new URL(req.url, "http://localhost");
  if (req.method !== "GET") {
    res.writeHead(405, { "Content-Length": 0 });
    res.end();
    return;
  }
  if (pathname === "/health") {
    if (EXPECTED_UUID === null) {
      res.writeHead(500, { "Content-Type": "text/plain" });
      res.end("misconfigured\n");
    } else {
      res.writeHead(200, { "Content-Type": "text/plain" });
      res.end("ok\n");
    }
    return;
  }
  if (pathname === "/") {
    res.writeHead(200, { "Content-Type": "text/plain" });
    res.end("home-proxy vless relay (direct egress)\n");
    return;
  }
  res.writeHead(404, { "Content-Length": 0 });
  res.end();
});

server.on("upgrade", (req, socket, head) => {
  const { pathname } = new URL(req.url, "http://localhost");
  const key = req.headers["sec-websocket-key"];
  if (pathname !== "/vless" || !key) {
    socket.write("HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n");
    socket.destroy();
    return;
  }
  const accept = createHash("sha1").update(key + WS_GUID).digest("base64");
  socket.write(
    "HTTP/1.1 101 Switching Protocols\r\n" +
    "Upgrade: websocket\r\n" +
    "Connection: Upgrade\r\n" +
    `Sec-WebSocket-Accept: ${accept}\r\n` +
    "\r\n",
  );
  socket.setNoDelay(true);
  const label = `client ${req.headers["x-forwarded-for"] ?? socket.remoteAddress ?? "?"}`;
  log(`${label} connected`);
  const ws = new WsConnection(socket);
  handleVless(ws, label);
  if (head && head.length > 0) ws._feed(head);
});

if (EXPECTED_UUID === null) {
  console.error("relay-netlify: VLESS_UUID is not set; /vless will refuse, /health will 500");
} else {
  log("vless direct relay (netlify) ready (/vless, /health)");
}

export default server;
