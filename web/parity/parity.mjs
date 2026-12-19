// UW-preview: the wasm side of the native-vs-wasm parity check (ADR 0070 §26.4, §28).
// Usage: node parity.mjs SITE_DIR INPUTS.json OUT.json [PER_QUERY_S]
// Serves SITE_DIR on 127.0.0.1, opens simple/index.html in headless Chrome, and drives the site's own worker.js (the
// published worker and wasm) over every input: one fresh Lean instance per query, as the page does, with a per-query
// limit (default 300 s, not the page's 60 s, so slow entries such as T-l05 are compared too). Then a UI smoke test:
// an example button, a run through the page, and Stop. Then the REPL page (the site's root): every input and the
// scripted session (REPL_SESSION, JSON, from compare.py's SESSION) through its worker, and a typed answer, the URL
// and Esc. Writes the answers to OUT.json.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import puppeteer from 'puppeteer-core';

const [dir0, inputsFile, outFile, perQuery = '300'] = process.argv.slice(2);
const dir = path.resolve(dir0);
const rows = JSON.parse(fs.readFileSync(inputsFile, 'utf8'));
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm',
  '.json': 'application/json', '.png': 'image/png', '.txt': 'text/plain' };
const server = http.createServer((req, res) => {
  let p = path.join(dir, decodeURIComponent(new URL(req.url, 'http://x').pathname));
  if (p.endsWith(path.sep)) p = path.join(p, 'index.html');
  if (!p.startsWith(dir) || !fs.existsSync(p) || fs.statSync(p).isDirectory()) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { 'content-type': types[path.extname(p)] || 'application/octet-stream' });
  fs.createReadStream(p).pipe(res);
});
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const browser = await puppeteer.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', headless: true,
  args: ['--no-sandbox'] });
const errors = [];
try {
  const tab = await browser.newPage();
  tab.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  await tab.goto(base + 'simple/');
  await tab.waitForFunction(() => document.getElementById('status').textContent === 'Ready.', { timeout: 60000 });

  // 1. every input through the site's worker
  const answers = [];
  for (const r of rows) {
    const a = await tab.evaluate((input, ms) => new Promise(resolve => {
      const w = new Worker('worker.js', { type: 'module' });
      const t = setTimeout(() => { w.terminate(); resolve({ ok: false, error: 'timeout' }); }, ms);
      w.onmessage = ({ data }) => {
        if (data.ready) { w.postMessage({ id: 1, input }); return; }
        clearTimeout(t); w.terminate(); resolve(data);
      };
      w.onerror = e => { clearTimeout(t); w.terminate(); resolve({ ok: false, error: e.message }); };
    }), r.input, Number(perQuery) * 1000);
    let msg = null;
    if (a.ok) { try { msg = JSON.parse(a.line); } catch { a.ok = false; a.error = 'unreadable JSON line'; } }
    answers.push({ id: r.id, input: r.input, ok: a.ok, error: a.error ?? null, ms: a.ms ?? null, msg });
    process.stderr.write(`${r.id} ${a.ok ? 'ok' : a.error} ${a.ms ? (a.ms / 1000).toFixed(2) + ' s' : ''}\n`);
  }

  // 2. the page itself: an example button, then Stop during a run
  const ui = {};
  await tab.click('#examples button');
  await tab.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent), { timeout: 60000 });
  ui.example = { input: await tab.$eval('#input', e => e.value), out: await tab.$eval('#out', e => e.textContent) };
  await tab.$eval('#input', e => { e.value = '1/(x*log(x))'; });
  await tab.click('#go');
  await new Promise(r => setTimeout(r, 1500));
  ui.during = await tab.$eval('#status', e => e.textContent);
  await tab.click('#stop');
  ui.afterStop = await tab.$eval('#status', e => e.textContent);
  await tab.waitForFunction(() => document.getElementById('status').textContent === 'Ready.', { timeout: 60000 });
  ui.readyAgain = true;

  // 3. the REPL (the site's root): every input as a one-line session, then the scripted session, through the root's
  // own worker, the state carried as JSON as the page does
  const session = JSON.parse(process.env.REPL_SESSION || '[]');
  const rtab = await browser.newPage();
  rtab.on('pageerror', e => errors.push(`repl pageerror: ${e.message}`));
  await rtab.goto(base);
  await rtab.waitForFunction(() => !document.getElementById('banner').hidden, { timeout: 60000 });
  const replAsk = (req, ms) => rtab.evaluate((req, ms) => new Promise(resolve => {
    const w = new Worker('worker.js', { type: 'module' });
    const t = setTimeout(() => { w.terminate(); resolve({ ok: false, error: 'timeout' }); }, ms);
    w.onmessage = ({ data }) => {
      if (data.ready) { w.postMessage({ id: 1, input: JSON.stringify(req) }); return; }
      clearTimeout(t); w.terminate();
      resolve(data.ok ? { ok: true, reply: JSON.parse(data.line), ms: data.ms } : { ok: false, error: data.error });
    };
    w.onerror = e => { clearTimeout(t); w.terminate(); resolve({ ok: false, error: e.message }); };
  }), req, ms);
  const fresh = { details: false, json: false, history: [], last: null };
  const replLines = [];
  for (const r of rows) {
    const a = await replAsk({ mode: 'line', state: fresh, line: r.input }, Number(perQuery) * 1000);
    replLines.push({ id: r.id, ok: a.ok, error: a.error ?? null, out: a.ok ? a.reply.out : null, ms: a.ms ?? null });
    process.stderr.write(`repl ${r.id} ${a.ok ? 'ok' : a.error}\n`);
  }
  let st = fresh, sessOut = '';
  for (const l of session) {
    const a = await replAsk({ mode: 'line', state: st, line: l }, Number(perQuery) * 1000);
    if (!a.ok) { sessOut += `#error ${a.error}\n`; continue; }
    st = a.reply.state; sessOut += a.reply.out;
  }
  // the REPL page itself: the banner, an answer typed at the prompt, the URL, Esc during a run
  const replUi = { banner: await rtab.$eval('#bannerText', e => e.textContent.split('\n')[0]) };
  await rtab.type('#line', 'x*exp(x)'); await rtab.keyboard.press('Enter');
  await new Promise(r => setTimeout(r, 300));
  await rtab.waitForFunction(() => document.getElementById('busy').hidden, { timeout: 60000 });
  replUi.transcript = await rtab.$eval('#transcript', e => e.textContent);
  replUi.url = rtab.url();
  await rtab.type('#line', '1/(x*log(x))'); await rtab.keyboard.press('Enter');
  await new Promise(r => setTimeout(r, 1500));
  await rtab.keyboard.press('Escape');
  await rtab.waitForFunction(() => document.getElementById('busy').hidden, { timeout: 10000 });
  replUi.stopped = (await rtab.$$eval('.entry', es => es[es.length - 1].textContent)).includes('1/(x*log(x))');
  var repl = { lines: replLines, session: { lines: session, out: sessOut } };
  const site_commit = JSON.parse(fs.readFileSync(path.join(dir, 'build.json'), 'utf8')).commit;
  fs.writeFileSync(outFile, JSON.stringify({ site_commit, base, answers, ui, repl, replUi, errors }, null, 1));
  console.log(JSON.stringify({ answered: answers.filter(a => a.ok).length, of: rows.length, ui,
    replAnswered: repl.lines.filter(a => a.ok).length, replUi: { ...replUi, transcript: undefined }, errors }));
} finally {
  await browser.close();
  server.close();
}
