// UW-preview: the wasm side of the native-vs-wasm parity check (ADR 0070 §26.4, §28).
// Usage: node parity.mjs SITE_DIR INPUTS.json OUT.json [PER_QUERY_S]
// Serves SITE_DIR on 127.0.0.1, opens its index.html (the simple page) in headless Chrome, and drives the site's own worker (the
// published worker and wasm) over every input: one fresh Lean instance per query, as the page does, with a per-query
// limit (default 300 s, not the page's 60 s, so slow entries such as T-l05 are compared too). Then a UI smoke test:
// an example button, a run through the page, and Stop. Then the REPL page (repl/): every input and the
// scripted session (REPL_SESSION, JSON, from compare.py's SESSION) through its worker, and a typed answer, the URL
// and Esc. Writes the answers to OUT.json.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
// puppeteer-core from the web toolchain (web/web_tools.sh link; web/README.md, "Web toolchain")
const puppeteer = await import('puppeteer-core').then(m => m.default, () => {
  console.error('parity: puppeteer-core not found: run web/web_tools.sh link (web/README.md, "Web toolchain")');
  process.exit(2);
});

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
// each page's worker, by the content-hashed name web/finish_site.py gave it (build.json's `files`; the fixed name
// worker.js is the permanent stub for old pages since the lead's design v0, 2026-12-20)
const files = JSON.parse(fs.readFileSync(path.join(dir, 'build.json'), 'utf8')).files;
if (!files) { console.error('parity: build.json has no files (the site was not finished by web/finish_site.py)'); process.exit(2); }
const withWorker = async (t, w) => { await t.evaluateOnNewDocument(w => { window.__certirischWorker = w; }, w); return t; };
try {
  const tab = await withWorker(await browser.newPage(), files['/'].worker);
  tab.on('pageerror', e => errors.push(`pageerror: ${e.message}`));
  await tab.goto(base);
  await tab.waitForFunction(() => document.getElementById('status').textContent === 'Ready.', { timeout: 60000 });

  // 1. every input through the site's worker
  const answers = [];
  for (const r of rows) {
    const a = await tab.evaluate((input, ms) => new Promise(resolve => {
      const w = new Worker(window.__certirischWorker, { type: 'module' });
      const t = setTimeout(() => { w.terminate(); resolve({ ok: false, error: 'timeout' }); }, ms);
      let stage = null;
      w.onmessage = ({ data }) => {
        if (data.ready) { w.postMessage({ id: 1, input, wantStage: true }); return; }
        if (data.stage) { stage = data.stage; return; }   // the class runs' stage note: the run goes on
        clearTimeout(t); w.terminate(); resolve({ ...data, stage });
      };
      w.onerror = e => { clearTimeout(t); w.terminate(); resolve({ ok: false, error: e.message }); };
    }), r.input, Number(perQuery) * 1000);
    let msg = null;
    if (a.ok) { try { msg = JSON.parse(a.line); } catch { a.ok = false; a.error = 'unreadable JSON line'; } }
    // the same input laid out at width 40 (the page's flags form), for the narrow-layout parity
    const a40 = await tab.evaluate((input, ms) => new Promise(resolve => {
      const w = new Worker(window.__certirischWorker, { type: 'module' });
      const t = setTimeout(() => { w.terminate(); resolve({ ok: false }); }, ms);
      w.onmessage = ({ data }) => {
        if (data.ready) { w.postMessage({ id: 1, input: JSON.stringify({ input, width: 40 }) }); return; }
        if (data.stage) return;   // the class runs' stage note
        clearTimeout(t); w.terminate(); resolve(data);
      };
    }), r.input, Number(perQuery) * 1000);
    let text40 = null;
    if (a40.ok) { try { text40 = JSON.parse(a40.line).text; } catch { text40 = null; } }
    answers.push({ id: r.id, input: r.input, ok: a.ok, error: a.error ?? null, ms: a.ms ?? null, stage: a.stage ?? null, msg,
      text40 });
    process.stderr.write(`${r.id} ${a.ok ? 'ok' : a.error} ${a.ms ? (a.ms / 1000).toFixed(2) + ' s' : ''}${a.stage ? ' (stage ' + a.stage + ')' : ''}\n`);
  }

  // the slow inputs: C7A_SLOW reaches C7a's class runs (about 290 s natively); OTHER_SLOW, the 60 s control, never does
  // (the trig route; over 420 s natively, known debt 2026-12-19-trig-t0-slow; measured 2026-12-20)
  const C7A_SLOW = '1/((1 - x^2)^(1/3)*(x^2 + 3))', OTHER_SLOW = '1/(cot(4*x)^2*(cos(x)+csc(x)))';
  // 2. the page itself: an example button, then Stop during a run
  const ui = {};
  await tab.click('#examples button');
  await tab.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent), { timeout: 60000 });
  ui.example = { input: await tab.$eval('#input', e => e.value), out: await tab.$eval('#out', e => e.textContent) };
  // the named buttons (Chebyshev, Lemniscate, Abelian, Bring radical; the lead, 2026-12-20, 2026-12-22): each one's input and the page's answer
  ui.named = [];
  for (const label of ['Chebyshev', 'Lemniscate', 'Abelian', 'Bring radical']) {
    const found = await tab.evaluate(l => {
      const b = [...document.querySelectorAll('#examples button')].find(b => b.textContent === l);
      if (b) b.click();
      return !!b;
    }, label);
    if (found) await tab.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent), { timeout: 60000 });
    ui.named.push({ label, found, input: await tab.$eval('#input', e => e.value), out: await tab.$eval('#out', e => e.textContent),
                    status: await tab.$eval('#status', e => e.textContent) });
  }
  // Stop needs a run still going after 1.5 s: C7A_SLOW (C7a's class runs, about 290 s natively; known debt
  // 2026-12-19-c7a-pseudoelliptic-time; the lead, 2026-12-20). The former inputs became fast: 1/(x*log(x)) with the
  // Taylor fix (dbd4cc5), sin(2x)²·cos(x) with posNonneg (T2-gcd's branch). If a speedup makes this one fast too, say
  // so instead of timing out below.
  await tab.$eval('#input', (e, v) => { e.value = v; }, C7A_SLOW);
  await tab.click('#go');
  await new Promise(r => setTimeout(r, 1500));
  ui.during = await tab.$eval('#status', e => e.textContent);
  if (!/^Running/.test(ui.during))
    throw new Error(`parity: the Stop test's input finished before Stop (status "${ui.during}"); choose a slower input`);
  await tab.click('#stop');
  ui.afterStop = await tab.$eval('#status', e => e.textContent);
  await tab.waitForFunction(() => document.getElementById('status').textContent === 'Ready.', { timeout: 60000 });
  ui.readyAgain = true;

  // 2a. the 60 s limit (the lead, 2026-12-20): during C7a's class runs the stop names them (the worker's stage note);
  // the control is a slow input outside the class runs (OTHER_SLOW), which keeps the generic text.
  const limitStop = async (tb, s) => {
    await tb.$eval('#input', (e, v) => { e.value = v; }, s);
    await tb.click('#go');
    await new Promise(r => setTimeout(r, 2000));
    await tb.waitForFunction(() => !/^Running/.test(document.getElementById('status').textContent), { timeout: 90000 });
    const st = await tb.$eval('#status', e => e.textContent);
    // what the user sees a moment later, once the fresh worker is ready: the stop's message must still be there
    await new Promise(r => setTimeout(r, 3000));
    const later = await tb.$eval('#status', e => e.textContent);
    return { status: st, statusLater: later, out: await tb.$eval('#out', e => e.textContent) };
  };
  const limitUi = { page: { c7a: await limitStop(tab, C7A_SLOW), other: await limitStop(tab, OTHER_SLOW) } };

  // 2b. the layout: the page at a desktop and a phone width, opened by Chebyshev's link in both encodings
  const CHEB = 'x/√(x⁴ + 10x² − 96x − 71)';
  const forms = { plus: '?q=' + new URLSearchParams({ q: CHEB }).toString().slice(2),
                  pct20: '?q=' + encodeURIComponent(CHEB) };
  const layout = [];
  for (const [vw, vh] of [[1280, 800], [360, 740]]) {
    for (const [form, search] of Object.entries(forms)) {
      const lt = await withWorker(await browser.newPage(), files['/'].worker);
      lt.on('pageerror', e => errors.push(`layout pageerror: ${e.message}`));
      await lt.setViewport({ width: vw, height: vh });
      await lt.goto(base + search);
      const done = await lt.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent),
        { timeout: 60000 }).then(() => true, () => false);
      const r = await lt.evaluate(() => {
        const out = document.getElementById('out'), box = out.parentElement;
        const probe = document.createElement('pre');
        probe.textContent = 'M'.repeat(100);
        probe.style.cssText = 'position:absolute;visibility:hidden;left:-9999px;width:auto;padding:0;border:0;margin:0';
        box.append(probe);
        const cw = probe.getBoundingClientRect().width / 100;
        probe.remove();
        const cs = getComputedStyle(out), bs = getComputedStyle(box);
        const chrome = ['paddingLeft', 'paddingRight', 'borderLeftWidth', 'borderRightWidth']
          .reduce((n, k) => n + (parseFloat(cs[k]) || 0), 0);
        const cols = Math.max(20, Math.min(100, Math.floor((box.clientWidth - parseFloat(bs.paddingLeft)
          - parseFloat(bs.paddingRight) - chrome) / cw)));
        return { input: document.getElementById('input').value, cols, whiteSpace: cs.whiteSpace,
                 overflowX: cs.overflowX, share: location.search, text: out.textContent };
      });
      // the core's own layout of the same input at the width the page measured (what the page must show)
      const ref = await lt.evaluate((input, width) => new Promise(resolve => {
        const w = new Worker(window.__certirischWorker, { type: 'module' });
        w.onmessage = ({ data }) => {
          if (data.ready) { w.postMessage({ id: 1, input: JSON.stringify({ input, width }) }); return; }
          if (data.stage) return;   // the class runs' stage note
          w.terminate(); resolve(data.ok ? JSON.parse(data.line).text : null);
        };
      }), r.input, r.cols);
      layout.push({ viewport: `${vw}x${vh}`, form, done, ...r, textAtCols: ref });
      await lt.close();
    }
  }

  // 2c. a refusal on the page (Preview.1's design, the lead 2026-12-19): the message only, no shell commands and no
  // example buttons
  const rt = await browser.newPage();
  rt.on('pageerror', e => errors.push(`refusal pageerror: ${e.message}`));
  await rt.goto(base + '?q=' + encodeURIComponent('abs(x)'));
  await rt.waitForFunction(() => /^Done in/.test(document.getElementById('status').textContent), { timeout: 60000 });
  const refusalUi = await rt.evaluate(() => ({
    text: document.getElementById('out').textContent,
    buttons: [...document.querySelectorAll('main button')].filter(b => !b.closest('.examples, form') &&
      b.id !== 'detailsToggle').map(b => b.textContent) }));
  await rt.close();

  // 3. the REPL (repl/): every input as a one-line session, then the scripted session, through the root's
  // own worker, the state carried as JSON as the page does
  const session = JSON.parse(process.env.REPL_SESSION || '[]');
  const rtab = await withWorker(await browser.newPage(), files['repl/'].worker);
  rtab.on('pageerror', e => errors.push(`repl pageerror: ${e.message}`));
  await rtab.goto(base + 'repl/');
  await rtab.waitForFunction(() => !document.getElementById('banner').hidden, { timeout: 60000 });
  const replAsk = (req, ms) => rtab.evaluate((req, ms) => new Promise(resolve => {
    const w = new Worker(window.__certirischWorker, { type: 'module' });
    const t = setTimeout(() => { w.terminate(); resolve({ ok: false, error: 'timeout' }); }, ms);
    w.onmessage = ({ data }) => {
      if (data.ready) { w.postMessage({ id: 1, input: JSON.stringify(req) }); return; }
      if (data.stage) return;   // the class runs' stage note: the run goes on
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
  // Esc during a run that is still going (C7A_SLOW, as the page's Stop test; 1/(x*log(x)) finished before Esc)
  await rtab.type('#line', C7A_SLOW); await rtab.keyboard.press('Enter');
  await new Promise(r => setTimeout(r, 1500));
  const busyBeforeEsc = !(await rtab.$eval('#busy', e => e.hidden));
  await rtab.keyboard.press('Escape');
  await rtab.waitForFunction(() => document.getElementById('busy').hidden, { timeout: 10000 });
  const escEntry = await rtab.$$eval('.entry', es => es[es.length - 1].textContent);
  replUi.stopped = busyBeforeEsc && escEntry.includes(C7A_SLOW) && !escEntry.includes('algebraic-curve');
  // 2a on the REPL page: the 60 s limit during C7a's class runs, and the control
  const replLimit = async s => {
    await rtab.type('#line', s); await rtab.keyboard.press('Enter');
    await new Promise(r => setTimeout(r, 2000));
    await rtab.waitForFunction(() => document.getElementById('busy').hidden, { timeout: 90000 });
    return await rtab.$$eval('.entry', es => es[es.length - 1].textContent);
  };
  limitUi.repl = { c7a: await replLimit(C7A_SLOW), other: await replLimit(OTHER_SLOW) };
  limitUi.inputs = { c7a: C7A_SLOW, other: OTHER_SLOW };
  var repl = { lines: replLines, session: { lines: session, out: sessOut } };
  const site_commit = JSON.parse(fs.readFileSync(path.join(dir, 'build.json'), 'utf8')).commit;
  fs.writeFileSync(outFile, JSON.stringify({ site_commit, base, answers, ui, layout, refusalUi, limitUi, repl, replUi, errors }, null, 1));
  console.log(JSON.stringify({ answered: answers.filter(a => a.ok).length, of: rows.length, ui,
    replAnswered: repl.lines.filter(a => a.ok).length, replUi: { ...replUi, transcript: undefined }, errors }));
} finally {
  await browser.close();
  server.close();
}
