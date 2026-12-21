// UW-preview: does a site still work for a returning visitor right after a publish? (the lead, 2026-12-20)
// Usage: node cached.mjs DIR
// DIR is a site tree as a returning visitor's browser would see it: GitHub Pages lets browsers cache a page's files
// for about 10 minutes, so the unhashed files (index.html, page.js, worker.js, app.js; the same under repl/) may be the
// previous release's while everything else comes from the new one. publish_web.sh builds DIR that way (the new tree
// with the previous release's unhashed files put back) and runs this before pushing. Serves DIR on 127.0.0.1, runs an
// example on the simple page and an input on the REPL page, and exits 0 only if both answer.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
const puppeteer = await import('puppeteer-core').then(m => m.default, () => {
  console.error('cached: puppeteer-core not found: run web/web_tools.sh link (web/README.md, "Web toolchain")');
  process.exit(2);
});

const dir = path.resolve(process.argv[2] ?? '.');
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm',
  '.json': 'application/json', '.png': 'image/png', '.txt': 'text/plain' };
const missing = [];
const server = http.createServer((req, res) => {
  let p = path.join(dir, decodeURIComponent(new URL(req.url, 'http://x').pathname));
  if (p.endsWith(path.sep)) p = path.join(p, 'index.html');
  if (!p.startsWith(dir) || !fs.existsSync(p) || fs.statSync(p).isDirectory()) {
    missing.push(req.url); res.writeHead(404); res.end(); return;
  }
  res.writeHead(200, { 'content-type': types[path.extname(p)] || 'application/octet-stream' });
  fs.createReadStream(p).pipe(res);
});
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const browser = await puppeteer.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', headless: true,
  args: ['--no-sandbox'] });
let ok = false, why = '';
try {
  const tab = await browser.newPage();
  await tab.goto(base);
  await tab.waitForFunction(() => document.getElementById('status').textContent === 'Ready.', { timeout: 60000 });
  await tab.click('#examples button');
  await tab.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent), { timeout: 60000 });
  const out = await tab.$eval('#out', e => e.textContent);
  const rtab = await browser.newPage();
  await rtab.goto(base + 'repl/');
  await rtab.waitForFunction(() => !document.getElementById('banner').hidden, { timeout: 60000 });
  await rtab.type('#line', 'x*exp(x)'); await rtab.keyboard.press('Enter');
  await new Promise(r => setTimeout(r, 300));
  await rtab.waitForFunction(() => document.getElementById('busy').hidden, { timeout: 60000 });
  const entry = await rtab.$$eval('.entry', es => es.length ? es[es.length - 1].textContent : '');
  ok = out.includes('∫') && entry.includes('(x − 1)·exp(x)');
  why = ok ? '' : `page answer ${JSON.stringify(out.slice(0, 80))}, REPL entry ${JSON.stringify(entry.slice(0, 80))}`;
} catch (e) {
  why = String(e?.message ?? e).split('\n')[0];
} finally {
  await browser.close(); server.close();
}
const miss = [...new Set(missing)].filter(u => !u.endsWith('favicon.ico'));
console.log(`cached: ${ok ? 'ok' : 'FAILED'}${why ? ' (' + why + ')' : ''}${miss.length ? '; not found: ' + miss.join(', ') : ''}`);
process.exit(ok ? 0 : 1);
