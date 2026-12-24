// The stopgap overrun guard in the browser (the lead, 2026-12-23): the Lean entry prints the plain answer before the
// trig stopgap's proof pass (web/Preview.lean, web/ReplPage.lean `earlyPrefix`), the worker forwards it to a page
// that asks (`wantEarly`), and a page whose time limit cuts the pass off shows that answer instead of its stop
// message. The CLI's own guard is Test/StopgapOverrun.lean.
//
// Usage: node overrun.mjs SITE_DIR      (a site finished by web/finish_site.py)
//
// The server serves SITE_DIR with the pages' 60 s limit set to 8 s; in the hang cases the worker adds
// `stopgapDelayMs: 30000` to each request (the Lean entry then waits 30 s before the pass; the pages never send it).
// Cases, on the simple page and on the REPL page, all with tan(x) (its interval answer is upgraded by the pass to
// "Proved in Lean, exactly as shown"):
//   hang     the limit cuts the pass off: the plain answer is shown (the formula and "proved in Lean to exist")
//   control  the same hang with the worker's forwarding of the plain answer disabled: the page's stop message, no
//            formula (so the hang case tests the guard, not a fast pass)
//   nohang   no delay: the pass's own result ("exactly as shown")
// Exit 0 when every case passes (each control by failing as it should).
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
const puppeteer = await import('puppeteer-core').then(m => m.default, () => {
  console.error('overrun: puppeteer-core not found: run web/web_tools.sh link (web/README.md, "Web toolchain")');
  process.exit(2);
});

const SITE = path.resolve(process.argv[2] ?? '');
if (!fs.existsSync(path.join(SITE, 'build.json'))) { console.error('usage: node overrun.mjs SITE_DIR'); process.exit(64); }

const FORMULA = '∫ tan(x) dx = −log|cos(x)| + C';
let mode = 'nohang';   // the served files depend on it: 'hang', 'control' or 'nohang'
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm',
  '.json': 'application/json', '.png': 'image/png', '.txt': 'text/plain' };
function serve(p) {
  let body = fs.readFileSync(p);
  if (path.extname(p) !== '.js') return body;
  let t = body.toString('utf8');
  t = t.replace('const LIMIT_MS = 60_000;', 'const LIMIT_MS = 8_000;');
  if (t.includes('self.onmessage') && mode !== 'nohang') {
    const n = t.length;
    t = t.replace('flags: data.input,', "flags: data.input.replace(/^\\{/, '{\"stopgapDelayMs\":30000,'),");
    if (t.length === n) throw new Error(`overrun: the worker ${p} no longer has 'flags: data.input,'`);
    if (mode === 'control') t = t.replace('data.wantEarly && ', 'false && ');
  }
  return Buffer.from(t, 'utf8');
}
const server = http.createServer((req, res) => {
  const u = decodeURIComponent(new URL(req.url, 'http://x').pathname);
  const p = path.join(SITE, u.endsWith('/') ? u + 'index.html' : u);
  if (!p.startsWith(SITE) || !fs.existsSync(p) || !fs.statSync(p).isFile()) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { 'content-type': types[path.extname(p)] || 'application/octet-stream', 'cache-control': 'no-store' });
  res.end(serve(p));
});
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const browser = await puppeteer.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', headless: true,
  args: ['--no-sandbox'] });
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function until(tab, f, ms = 120000) {
  const t0 = Date.now();
  for (;;) {
    const v = await tab.evaluate(f).catch(() => null);
    if (v !== null && v !== undefined && v !== false) return v;
    if (Date.now() - t0 > ms) return null;
    await sleep(200);
  }
}

const results = [];
const check = (label, ok, info = '') => { results.push({ label, ok, info }); };

/** The simple page: the output text and the status once the run ends. */
async function mainPage(m) {
  mode = m;
  const ctx = await browser.createBrowserContext();
  const tab = await ctx.newPage();
  await tab.goto(base + 'index.html?q=' + encodeURIComponent('tan(x)'));
  const st = await until(tab, `(() => { const s = document.getElementById('status').textContent;
    return (/^Done in|^Stopped/.test(s)) ? s : null; })()`);
  const out = await tab.evaluate(`document.getElementById('out').textContent`).catch(() => '');
  await ctx.close();
  return { st: st ?? '(no end)', out };
}

/** The REPL page: the last transcript entry's text once the run ends. */
async function replPage(m) {
  mode = m;
  const ctx = await browser.createBrowserContext();
  const tab = await ctx.newPage();
  await tab.goto(base + 'repl/index.html');
  await until(tab, `!document.getElementById('line').disabled && document.querySelectorAll('.entry').length > 0`, 60000);
  await sleep(500);
  await tab.type('#line', 'tan(x)');
  await tab.keyboard.press('Enter');
  const txt = await until(tab, `(() => { const es = document.querySelectorAll('.entry');
    const e = es[es.length - 1]; return e && document.getElementById('busy').hidden && e.textContent.includes('tan')
      && e.children.length > 1 ? e.textContent : null; })()`);
  await ctx.close();
  return txt ?? '(no end)';
}

const h = await mainPage('hang');
check('main/hang: the plain answer is shown', h.out.includes(FORMULA) && h.out.includes('proved in Lean to exist'),
  `status ${h.st}; ${h.out.slice(0, 200)}`);
const c = await mainPage('control');
check('main/control: without the forwarded answer, the stop message', /^Stopped after 8 s/.test(c.st) &&
  !c.out.includes(FORMULA), `status ${c.st}; ${c.out.slice(0, 200)}`);
const n = await mainPage('nohang');
check('main/nohang: the pass\'s result', n.out.includes(FORMULA) && n.out.includes('exactly as shown'),
  `status ${n.st}; ${n.out.slice(0, 200)}`);

const rh = await replPage('hang');
check('repl/hang: the plain answer is shown', rh.includes(FORMULA) && rh.includes('proved in Lean to exist'),
  rh.slice(0, 200));
const rc = await replPage('control');
check('repl/control: without the forwarded answer, no formula', !rc.includes(FORMULA), rc.slice(0, 200));
const rn = await replPage('nohang');
check('repl/nohang: the pass\'s result', rn.includes(FORMULA) && rn.includes('exactly as shown'), rn.slice(0, 200));

await browser.close();
server.close();
for (const r of results) console.log(`${r.ok ? 'ok  ' : 'FAIL'} ${r.label}${r.ok ? '' : ' -- ' + r.info}`);
const bad = results.filter(r => !r.ok).length;
console.log(`overrun: ${results.length - bad} of ${results.length} cases passed`);
process.exit(bad ? 1 : 0);
