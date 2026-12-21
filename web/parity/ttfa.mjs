// Time to first answer: a cold-cache page load, then an example button clicked at once (as soon as it exists).
// Usage: node ttfa.mjs LABEL=SITE_DIR ... ; env TRIALS (default 5), DELAY (ms before the click; default 0). Each trial: a
// fresh incognito context (cold cache), on localhost and on an emulated 20 Mbps / 40 ms link; the server counts the
// .wasm requests it serves. A timing measurement: run it under the gate lock (CLAUDE.md rule 12).
import http from 'node:http'; import fs from 'node:fs'; import path from 'node:path';
const puppeteer = (await import('puppeteer-core')).default;
const sites = process.argv.slice(2).map(a => { const [l, d] = a.split('='); return [l, path.resolve(d)]; });
const TRIALS = Number(process.env.TRIALS ?? 5);
const DELAY = Number(process.env.DELAY ?? 0);   // ms after the buttons exist before the click (a user reading the page)
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm', '.json': 'application/json', '.png': 'image/png' };
let root = null;
let serverWasm = 0;
const server = http.createServer((req, res) => { const u = decodeURIComponent(new URL(req.url, 'http://x').pathname);
  const p = path.join(root, u.endsWith('/') ? u + 'index.html' : u);
  if (u.endsWith('.wasm')) serverWasm++;
  if (!fs.existsSync(p) || !fs.statSync(p).isFile()) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { 'content-type': types[path.extname(p)] || 'application/octet-stream', 'cache-control': 'max-age=600' });
  res.end(fs.readFileSync(p)); });
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const b = await puppeteer.launch({ executablePath: '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox'] });
const sleep = ms => new Promise(r => setTimeout(r, ms));
const nets = { local: null, '20Mbps/40ms': { offline: false, latency: 40, downloadThroughput: 20e6 / 8, uploadThroughput: 5e6 / 8 } };
const med = xs => { const s = [...xs].sort((a, b) => a - b); return s[Math.floor(s.length / 2)]; };
for (const [netName, cond] of Object.entries(nets)) {
  for (const [label, dir] of sites) {
    root = dir;
    const ts = [], ready = [];
    for (let i = 0; i < TRIALS; i++) {
      const ctx = await b.createBrowserContext();
      const t = await ctx.newPage();
      const cdp = await t.createCDPSession();
      await cdp.send('Network.enable');
      let wasmReq = 0;
      // requests from the worker too (auto-attached targets)
      const count = r => { if (/\.wasm$/.test(new URL(r.url).pathname)) wasmReq++; };
      cdp.on('Network.requestWillBeSent', e => count(e.request));
      ctx.on('targetcreated', async tg => { try { const s2 = await tg.createCDPSession(); await s2.send('Network.enable');
        if (cond) await s2.send('Network.emulateNetworkConditions', cond);
        s2.on('Network.requestWillBeSent', e => count(e.request)); } catch {} });
      if (cond) await cdp.send('Network.emulateNetworkConditions', cond);
      serverWasm = 0;
      const t0 = Date.now();
      await t.goto(base + 'index.html', { waitUntil: 'domcontentloaded' });
      // click the first example as soon as the buttons exist
      for (let k = 0; k < 2000; k++) { if (await t.evaluate(() => document.querySelectorAll('#examples button').length > 0)) break; await sleep(5); }
      if (DELAY) await sleep(DELAY);
      const tc = Date.now() - t0;
      await t.evaluate(() => document.querySelector('#examples button').click());
      let rd = null;
      for (let k = 0; k < 6000; k++) {
        const st = await t.evaluate(() => document.getElementById('status').textContent);
        if (rd === null && /Running/.test(st)) rd = Date.now() - t0;
        if (/^Done in/.test(st)) break;
        await sleep(10);
      }
      ts.push(Date.now() - t0 - tc); ready.push(serverWasm);
      await ctx.close();
    }
    console.log(`${netName}\tclick at +${DELAY} ms\t${label}\tclick to answer median ${med(ts)} ms (all: ${ts.join(', ')}); wasm requests served: ${ready.join(',')}`);
  }
}
await b.close(); server.close();
