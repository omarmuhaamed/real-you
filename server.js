'use strict';
/*
 * Real You - anonymous 1:1 text chat.
 * One process, no database. Everything lives in memory;
 * the only thing written to disk is reports.log (when a user presses Report).
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

// ---------- Settings (override with environment variables) ----------
const PORT = Number(process.env.PORT) || 3000;
const TRUST_PROXY = process.env.TRUST_PROXY !== '0';       // most hosts sit behind a proxy
const INTEREST_WAIT_MS = Number(process.env.INTEREST_WAIT_MS) || 7000; // wait for a shared interest, then match anyone
const MAX_MSG_LEN = 2000;
const MAX_INTERESTS = 10;
const MAX_INTEREST_LEN = 30;
const MAX_SOCKETS_PER_IP = Number(process.env.MAX_SOCKETS_PER_IP) || 5;
const MSG_BURST = 8;               // max messages...
const MSG_WINDOW_MS = 4000;        // ...per this window
const FIND_COOLDOWN_MS = 700;      // min gap between "find" requests
const REMATCH_BLOCK_MS = 30000;    // don't re-pair the same two people right away
const REPORTS_TO_BAN = Number(process.env.REPORTS_TO_BAN) || 3; // from different people
const REPORT_WINDOW_MS = 60 * 60 * 1000;
const BAN_MS = Number(process.env.BAN_MS) || 60 * 60 * 1000;
const REPORT_LOG = process.env.REPORT_LOG || path.join(__dirname, 'reports.log');
const REPORT_KEEP_DAYS = Number(process.env.REPORT_KEEP_DAYS) || 90; // the privacy page promises this
const PUBLIC_DIR = path.join(__dirname, 'public');

// ---------- Static files ----------
const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.woff2': 'font/woff2',
  '.ico': 'image/x-icon',
  '.txt': 'text/plain; charset=utf-8',
  '.webmanifest': 'application/manifest+json'
};

const server = http.createServer((req, res) => {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405); return res.end();
  }
  let urlPath;
  try { urlPath = decodeURIComponent(req.url.split('?')[0]); }
  catch { res.writeHead(400); return res.end(); }
  if (urlPath === '/healthz') {
    res.writeHead(200, { 'Content-Type': 'text/plain' }); return res.end('ok');
  }
  if (urlPath === '/') urlPath = '/index.html';
  const file = path.normalize(path.join(PUBLIC_DIR, urlPath));
  if (!file.startsWith(PUBLIC_DIR + path.sep)) { res.writeHead(403); return res.end(); }
  fs.readFile(file, (err, data) => {
    if (err) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      return res.end('Not found');
    }
    res.writeHead(200, {
      'Content-Type': MIME[path.extname(file).toLowerCase()] || 'application/octet-stream',
      'X-Content-Type-Options': 'nosniff',
      'X-Frame-Options': 'DENY',
      'Referrer-Policy': 'no-referrer',
      'Cache-Control': 'no-cache'
    });
    res.end(req.method === 'HEAD' ? undefined : data);
  });
});

// ---------- State ----------
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 16 * 1024 });
const clients = new Map();        // id -> client
const socketsPerIp = new Map();   // ip -> count
const bans = new Map();           // ip -> until (ms)
const reportsAgainst = new Map(); // ip -> [{ by, at }]
let nextId = 1;

function ipOf(req) {
  if (TRUST_PROXY) {
    const xff = req.headers['x-forwarded-for'];
    if (xff) return String(xff).split(',')[0].trim();
  }
  return req.socket.remoteAddress || 'unknown';
}
function countryFromHeaders(req) {
  const h = req.headers;
  const c = h['cf-ipcountry'] || h['x-vercel-ip-country'] || h['x-country-code'] || '';
  return /^[A-Za-z]{2}$/.test(c) ? String(c).toUpperCase() : '';
}
const hashIp = ip => crypto.createHash('sha256').update(ip).digest('hex').slice(0, 12);
const send = (c, obj) => { if (c.ws.readyState === 1) c.ws.send(JSON.stringify(obj)); };

// Lowercase, and fold common Arabic spelling variants so "قهوة" matches "قهوه".
function normalizeInterest(s) {
  return String(s).toLowerCase()
    .replace(/[ً-ْـ]/g, '')
    .replace(/[أإآ]/g, 'ا').replace(/ة/g, 'ه').replace(/ى/g, 'ي')
    .replace(/[#,،]/g, ' ').replace(/\s+/g, ' ').trim()
    .slice(0, MAX_INTEREST_LEN);
}
function parseInterests(list) {
  const out = new Map(); // normalized -> as typed
  if (!Array.isArray(list)) return out;
  for (const raw of list) {
    if (typeof raw !== 'string') continue;
    const norm = normalizeInterest(raw);
    if (norm && !out.has(norm)) out.set(norm, raw.trim().slice(0, MAX_INTEREST_LEN));
    if (out.size >= MAX_INTERESTS) break;
  }
  return out;
}

// ---------- Matching ----------
function accepts(a, b) {            // does a's country preference accept b?
  if (a.want === 'any') return true;
  if (a.want === 'same') return a.country !== 'ZZ' && a.country === b.country;
  return a.want === b.country;
}
function sharedInterests(a, b) {
  const out = [];
  for (const [norm, shown] of a.interests) if (b.interests.has(norm)) out.push(shown);
  return out;
}
function runMatcher() {
  const now = Date.now();
  const waiting = [...clients.values()]
    .filter(c => c.state === 'waiting')
    .sort((x, y) => x.since - y.since);
  const flexible = c => c.interests.size === 0 || now - c.since >= INTEREST_WAIT_MS;
  const taken = new Set();

  for (const a of waiting) {
    if (taken.has(a.id)) continue;
    let best = null, bestShared = [];
    for (const b of waiting) {
      if (b.id === a.id || taken.has(b.id)) continue;
      if (b.ip === a.ip && process.env.ALLOW_SAME_IP !== '1') continue;
      if (!accepts(a, b) || !accepts(b, a)) continue;
      if (a.lastPartner === b.id && now - a.lastEnded < REMATCH_BLOCK_MS) continue;
      const shared = sharedInterests(a, b);
      if (shared.length === 0 && !(flexible(a) && flexible(b))) continue;
      if (!best || shared.length > bestShared.length) { best = b; bestShared = shared; }
    }
    if (best) {
      taken.add(a.id); taken.add(best.id);
      pair(a, best, bestShared);
    }
  }
}
function pair(a, b, shared) {
  const room = { a, b, log: [], startedAt: Date.now() };
  for (const [me, other] of [[a, b], [b, a]]) {
    me.state = 'chatting'; me.partner = other; me.room = room;
    send(me, {
      t: 'matched',
      common: me === a ? shared : sharedInterests(b, a),
      country: other.country,
      hue: other.hue
    });
  }
}
function endChat(c, reason) {
  const other = c.partner;
  if (!other) return;
  const now = Date.now();
  for (const x of [c, other]) {
    x.lastRoom = x.room; x.lastPartner = x.partner.id; x.lastEnded = now;
    x.partner = null; x.room = null; x.state = 'idle';
  }
  send(c, { t: 'ended', by: 'you' });
  send(other, { t: 'ended', by: 'stranger' });
}

// ---------- Reports ----------
function handleReport(c) {
  const room = c.room || (c.lastRoom && Date.now() - c.lastEnded < 120000 ? c.lastRoom : null);
  if (!room || room.reportedBy?.has(c.id)) return;
  (room.reportedBy ||= new Set()).add(c.id);
  const target = room.a === c ? room.b : room.a;
  const now = Date.now();

  const entry = {
    at: new Date(now).toISOString(),
    reporter: hashIp(c.ip),
    reported: hashIp(target.ip),
    reportedCountry: target.country,
    // Last messages of this conversation only. Nothing is stored unless someone reports.
    log: room.log.map(m => ({ from: m.from === c.id ? 'reporter' : 'reported', text: m.text }))
  };
  fs.appendFile(REPORT_LOG, JSON.stringify(entry) + '\n', () => {});

  const list = (reportsAgainst.get(target.ip) || []).filter(r => now - r.at < REPORT_WINDOW_MS);
  if (!list.some(r => r.by === c.ip)) list.push({ by: c.ip, at: now });
  reportsAgainst.set(target.ip, list);

  send(c, { t: 'reported' });
  if (c.partner) endChat(c, 'report');

  if (list.length >= REPORTS_TO_BAN) {
    const until = now + BAN_MS;
    bans.set(target.ip, until);
    reportsAgainst.delete(target.ip);
    for (const x of clients.values()) {
      if (x.ip !== target.ip) continue;
      if (x.partner) endChat(x, 'ban');
      send(x, { t: 'banned', until });
      x.ws.close(4003, 'banned');
    }
  }
}

// ---------- Connections ----------
wss.on('connection', (ws, req) => {
  const ip = ipOf(req);
  const banUntil = bans.get(ip);
  if (banUntil && banUntil > Date.now()) {
    ws.send(JSON.stringify({ t: 'banned', until: banUntil }));
    return ws.close(4003, 'banned');
  }
  const open = socketsPerIp.get(ip) || 0;
  if (open >= MAX_SOCKETS_PER_IP) {
    ws.send(JSON.stringify({ t: 'error', code: 'too_many' }));
    return ws.close(4008, 'too many connections');
  }
  socketsPerIp.set(ip, open + 1);

  const c = {
    id: nextId++, ws, ip, alive: true,
    state: 'idle', interests: new Map(), country: 'ZZ', want: 'any', hue: 0,
    since: 0, partner: null, room: null,
    lastPartner: 0, lastEnded: 0, lastRoom: null, lastFind: 0, msgTimes: []
  };
  clients.set(c.id, c);
  send(c, { t: 'hello', online: clients.size, country: countryFromHeaders(req) });

  ws.on('pong', () => { c.alive = true; });

  ws.on('message', (data, isBinary) => {
    if (isBinary) return;
    let m;
    try { m = JSON.parse(data.toString()); } catch { return; }
    if (!m || typeof m.t !== 'string') return;
    const now = Date.now();

    switch (m.t) {
      case 'find': {
        if (now - c.lastFind < FIND_COOLDOWN_MS) return;
        c.lastFind = now;
        if (c.partner) endChat(c, 'next');
        c.interests = parseInterests(m.interests);
        c.country = /^[A-Z]{2}$/.test(m.country) ? m.country : 'ZZ';
        c.want = (m.want === 'any' || m.want === 'same' || /^[A-Z]{2}$/.test(m.want)) ? m.want : 'any';
        c.hue = Number.isInteger(m.hue) && m.hue >= 0 && m.hue < 360 ? m.hue : 0; // colour shown to the partner
        c.state = 'waiting'; c.since = now;
        send(c, { t: 'waiting' });
        runMatcher();
        break;
      }
      case 'msg': {
        if (c.state !== 'chatting' || typeof m.text !== 'string') return;
        const text = m.text.slice(0, MAX_MSG_LEN).trim();
        if (!text) return;
        c.msgTimes = c.msgTimes.filter(t => now - t < MSG_WINDOW_MS);
        if (c.msgTimes.length >= MSG_BURST) return send(c, { t: 'error', code: 'slow_down' });
        c.msgTimes.push(now);
        c.room.log.push({ from: c.id, text });
        if (c.room.log.length > 30) c.room.log.shift();
        send(c.partner, { t: 'msg', text });
        break;
      }
      case 'typing':
        if (c.state === 'chatting') send(c.partner, { t: 'typing', on: !!m.on });
        break;
      case 'leave':
        if (c.partner) endChat(c, 'leave');
        else if (c.state === 'waiting') { c.state = 'idle'; send(c, { t: 'ended', by: 'you' }); }
        break;
      case 'report':
        handleReport(c);
        break;
    }
  });

  ws.on('close', () => {
    if (c.partner) endChat(c, 'disconnect');
    clients.delete(c.id);
    const n = (socketsPerIp.get(ip) || 1) - 1;
    if (n <= 0) socketsPerIp.delete(ip); else socketsPerIp.set(ip, n);
  });
  ws.on('error', () => {});
});

// ---------- Timers ----------
setInterval(runMatcher, 1000);
setInterval(() => {
  const msg = JSON.stringify({ t: 'online', n: clients.size });
  for (const c of clients.values()) if (c.ws.readyState === 1) c.ws.send(msg);
}, 5000);
setInterval(() => {                       // drop dead connections
  for (const c of clients.values()) {
    if (!c.alive) { c.ws.terminate(); continue; }
    c.alive = false;
    try { c.ws.ping(); } catch {}
  }
  const now = Date.now();
  for (const [ip, until] of bans) if (until <= now) bans.delete(ip);
}, 30000);

function pruneReports() {               // delete reports older than REPORT_KEEP_DAYS
  fs.readFile(REPORT_LOG, 'utf8', (err, txt) => {
    if (err) return;
    const cutoff = Date.now() - REPORT_KEEP_DAYS * 24 * 60 * 60 * 1000;
    const lines = txt.split('\n').filter(Boolean);
    const keep = lines.filter(l => { try { return Date.parse(JSON.parse(l).at) >= cutoff; } catch { return false; } });
    if (keep.length !== lines.length) fs.writeFile(REPORT_LOG, keep.length ? keep.join('\n') + '\n' : '', () => {});
  });
}
pruneReports();
setInterval(pruneReports, 24 * 60 * 60 * 1000);

server.listen(PORT, () => console.log(`Real You is running on http://localhost:${PORT}`));
