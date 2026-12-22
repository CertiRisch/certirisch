// Back and Forward on both pages (the lead, 2026-12-21): one history entry per submitted integral (Integrate or an
// example button; on the REPL, an integrand line), never per keystroke, none for a resubmission; Back and Forward
// restore the integral and show its answer from this visit without running it again.
//
// Usage: node history.mjs SITE_DIR      (a site finished by web/finish_site.py)
//
// Main page: three integrals (typed, an example button, typed), the last resubmitted; typing without submitting.
//   Back twice -> the first integral's input and answer, with no new run; Forward -> the second's. The history grew by
//   exactly three. REPL: three integrands and a command, the last integrand resubmitted; Back twice -> the first's
//   transcript entry marked and in view; Forward -> the second's; no new run.
// Negative control (each page): pushState made a no-op (the pages' earlier replaceState behaviour); the same checks
//   must fail. Exit 0 when every check passes and both controls fail as they should.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
const puppeteer = await import('puppeteer-core').then(m => m.default, () => {
  console.error('history: puppeteer-core not found: run web/web_tools.sh link (web/README.md, "Web toolchain")');
  process.exit(2);
});

const SITE = path.resolve(process.argv[2] ?? '');
if (!fs.existsSync(path.join(SITE, 'build.json'))) { console.error('usage: node history.mjs SITE_DIR'); process.exit(64); }

const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm',
  '.json': 'application/json', '.png': 'image/png', '.txt': 'text/plain' };
const server = http.createServer((req, res) => {
  const u = decodeURIComponent(new URL(req.url, 'http://x').pathname);
  const p = path.join(SITE, u.endsWith('/') ? u + 'index.html' : u);
  if (!p.startsWith(SITE) || !fs.existsSync(p) || !fs.statSync(p).isFile()) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { 'content-type': types[path.extname(p)] || 'application/octet-stream' });
  res.end(fs.readFileSync(p));
});
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const browser = await puppeteer.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', headless: true,
  args: ['--no-sandbox'] });
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function until(tab, f, ms = 90000) {
  const t0 = Date.now();
  for (;;) {
    const v = await tab.evaluate(f).catch(() => null);
    if (v !== null && v !== undefined && v !== false) return v;
    if (Date.now() - t0 > ms) return null;
    await sleep(150);
  }
}

// every page counts the runs it asks a worker for (window.__runs), and the control disables pushState
const instrument = control => `(() => {
  window.__runs = 0;
  const pm = Worker.prototype.postMessage;
  Worker.prototype.postMessage = function (m) { if (m && m.input !== undefined && m.id !== undefined) window.__runs++; return pm.call(this, m); };
  ${control ? 'History.prototype.pushState = function () {};' : ''}
})()`;

async function openTab(url, control) {
  const tab = await browser.newPage();
  await tab.evaluateOnNewDocument(instrument(control));
  await tab.goto(url);
  return tab;
}

/** Back (-1) or Forward (1), as the browser's buttons: same-document entries, so no page load to wait for. */
async function nav(tab, d) {
  // without the entries (the control), Back leaves the page: that is a failed check, not an error
  await tab.evaluate(d => d < 0 ? history.back() : history.forward(), d).catch(() => {});
  await sleep(600);
}
/** `tab.evaluate`, or `null` when the page is gone (Back left the site). */
const ev = (tab, f, ...a) => tab.evaluate(f, ...a).catch(() => null);

const results = [];
const check = (label, ok, info = '') => { results.push({ label, ok, info }); return ok; };

/** The main page. Returns true when all its checks pass. */
async function mainPage(control) {
  const tab = await openTab(base + 'index.html', control);
  const L = (await until(tab, `document.getElementById('status').textContent === 'Ready.' && history.length`)) ?? 0;
  const done = async () => until(tab, `/^Done in/.test(document.getElementById('status').textContent) &&
    document.getElementById('out').textContent`);
  const submit = async s => {
    await tab.$eval('#input', (el, v) => { el.value = ''; }, s);
    await tab.type('#input', s);
    await tab.$eval('#status', el => { el.textContent = ''; });
    await tab.click('#go');
    return done();
  };
  const a = await submit('x*exp(x)');
  await tab.$eval('#status', el => { el.textContent = ''; });
  await tab.evaluate(() => [...document.querySelectorAll('#examples button')].find(b => b.textContent === '1/(x^2 - 1)').click());
  const b = await done();
  const c = await submit('log(x)/x');
  await submit('log(x)/x');                          // resubmitted: no new entry
  await tab.type('#input', ' + 1');                  // keystrokes, not submitted: no entry
  const grew = await tab.evaluate(L => history.length - L, L);
  const runs0 = await tab.evaluate(() => window.__runs);
  await nav(tab, -1); await nav(tab, -1);
  const back = (await ev(tab, () => [document.getElementById('input')?.value, document.getElementById('out')?.textContent,
    new URL(location).searchParams.get('q')])) ?? [];
  await nav(tab, 1);
  const fwd = (await ev(tab, () => [document.getElementById('input')?.value, document.getElementById('out')?.textContent])) ?? [];
  const runs1 = await ev(tab, () => window.__runs);
  const tag = control ? 'control: ' : '';
  const ok = [
    check(`${tag}main: three answers`, !!(a && b && c), `${!!a} ${!!b} ${!!c}`),
    check(`${tag}main: the history grew by three (resubmission and keystrokes add none)`, grew === 3, `grew ${grew}`),
    check(`${tag}main: Back twice -> the first integral and its answer`,
      back[0] === 'x*exp(x)' && back[1] === a && back[2] === 'x*exp(x)', JSON.stringify(back).slice(0, 120)),
    check(`${tag}main: Forward -> the second integral and its answer`, fwd[0] === '1/(x^2 - 1)' && fwd[1] === b,
      JSON.stringify(fwd).slice(0, 120)),
    check(`${tag}main: Back and Forward ran nothing again (answers kept from this visit)`, runs1 === runs0,
      `runs ${runs0} -> ${runs1}`),
  ].every(Boolean);
  await tab.close();
  return ok;
}

/** The REPL. Returns true when all its checks pass. */
async function replPage(control) {
  const tab = await openTab(base + 'repl/index.html', control);
  const L = (await until(tab, `!document.getElementById('banner').hidden && history.length`)) ?? 0;
  const entries = () => tab.evaluate(() => document.querySelectorAll('#transcript .entry').length);
  const submit = async s => {
    const n = await entries();
    await tab.type('#line', s); await tab.keyboard.press('Enter');
    return until(tab, `(() => { const es = document.querySelectorAll('#transcript .entry');
      return es.length > ${n} && !document.getElementById('busy')?.offsetParent && es[es.length - 1].querySelectorAll('pre').length > 1; })()`);
  };
  const ok1 = await submit('x*exp(x)');
  const ok2 = await submit('1/(x^2 - 1)');
  await submit(':help');                              // a command: no entry
  const ok3 = await submit('log(x)/x');
  await submit('log(x)/x');                           // resubmitted: no new entry
  await tab.type('#line', 'exp(x');                   // keystrokes, not submitted
  await sleep(200);
  const grew = await tab.evaluate(L => history.length - L, L);
  const runs0 = await tab.evaluate(() => window.__runs);
  const cur = () => ev(tab, () => {
    const c = document.querySelector('#transcript .entry.current');
    if (!c) return null;
    const r = c.getBoundingClientRect();
    return [c.dataset.q, r.bottom > 0 && r.top < innerHeight, new URL(location).searchParams.get('q')];
  });
  await nav(tab, -1); await nav(tab, -1);
  const back = await cur();
  await nav(tab, 1);
  const fwd = await cur();
  const runs1 = await ev(tab, () => window.__runs);
  const tag = control ? 'control: ' : '';
  const ok = [
    check(`${tag}repl: three answers`, !!(ok1 && ok2 && ok3)),
    check(`${tag}repl: the history grew by three (a command, a resubmission and keystrokes add none)`, grew === 3,
      `grew ${grew}`),
    check(`${tag}repl: Back twice -> the first integrand's entry, marked and in view`,
      !!back && back[0] === 'x*exp(x)' && back[1] && back[2] === 'x*exp(x)', JSON.stringify(back)),
    check(`${tag}repl: Forward -> the second integrand's entry`, !!fwd && fwd[0] === '1/(x^2 - 1)' && fwd[1],
      JSON.stringify(fwd)),
    check(`${tag}repl: Back and Forward ran nothing again`, runs1 === runs0, `runs ${runs0} -> ${runs1}`),
  ].every(Boolean);
  await tab.close();
  return ok;
}

const mainOk = await mainPage(false), replOk = await replPage(false);
// the controls must fail: their checks are recorded, and the control counts as passed when they do not all pass
const mainCtl = await mainPage(true), replCtl = await replPage(true);
await browser.close(); server.close();
for (const r of results) console.log(`${r.ok ? 'ok  ' : 'FAIL'} ${r.label}${r.info ? `  (${r.info})` : ''}`);
console.log(`main page: ${mainOk ? 'passed' : 'FAILED'}; control (pushState disabled): ${mainCtl ? 'NOT caught' : 'caught'}`);
console.log(`REPL: ${replOk ? 'passed' : 'FAILED'}; control (pushState disabled): ${replCtl ? 'NOT caught' : 'caught'}`);
process.exit(mainOk && replOk && !mainCtl && !replCtl ? 0 : 1);
