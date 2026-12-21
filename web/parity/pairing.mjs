// UW-preview: what a returning visitor sees right after a publish, for every pairing of releases a browser can make
// (the lead's design v0, 2026-12-20). web/publish_web.sh runs it before pushing; it must pass.
//
// Usage: node pairing.mjs OLD_DIR NEW_DIR PUBLISHED_DIR NATIVE_JSON NATIVE_REPL_JSON [EARLIER_DIR...]
//   OLD_DIR        the site as published now (the release a visitor may still have cached or open)
//   NEW_DIR        the new site (web/build_web.sh's output)
//   PUBLISHED_DIR  what will be served after the push: NEW_DIR plus publish_web.sh's carry-over
//   NATIVE_*       the new site's parity references (compare.py native / native-repl), for the correct answers
//   EARLIER_DIR    older releases' sites (publish_web.sh passes Preview.1's, from the site repository's history):
//                  T1 and its control run with each of their workers too
//
// Every test ends in a correct answer (the native reference's text for x*exp(x), whose answer no release has
// changed) or in exactly the reload line, on the simple page and on the REPL page; anything else fails. Each
// control must end otherwise (non-vacuity). The server sends GitHub Pages' header, `cache-control: max-age=600`, on
// every file, and the tests that rely on the cache use a real browser cache (one fresh browser context per test).
//
//   T1  new page, old worker: the new worker's URL serves the old release's worker (its app from OLD_DIR).
//       Expected: the reload line. Control T1-ctl: the same with the handshake disabled (CHECK_BUILD = false in the
//       served page) must not end in the reload line (so T1's line comes from the handshake); with Preview.1's
//       worker it reproduces the failure seen after Preview.2's publish (the "looks like LaTeX" refusal).
//   T2  old page, new worker: OLD_DIR's index.html and page script with (a) PUBLISHED_DIR (the carry-over keeps the
//       old worker): expected a correct answer; (b) NEW_DIR alone: the old page's worker URL is the permanent stub:
//       expected the reload line. Control T2-ctl: (b) without the stub.
//   T3  an old index.html after a publish: (a) the browser has the old release cached, the server switches to
//       PUBLISHED_DIR, the visitor comes back: expected a correct answer or the reload line; (b) the new release's
//       own index.html once its page script is gone (two publishes within 10 minutes): expected the reload line
//       (the script's onerror). Control T3-ctl: (b) without the onerror handler.
//   T4  a tab open across a publish: the old page loaded, the server switches, the cache is bypassed, a run is
//       stopped (the worker restarts) and an input runs: (a) to PUBLISHED_DIR: a correct answer or the reload line;
//       (b) to NEW_DIR alone: the reload line. (c) the new page open while its own worker and wasm disappear (the
//       next publish but one): the reload line.
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
const puppeteer = await import('puppeteer-core').then(m => m.default, () => {
  console.error('pairing: puppeteer-core not found: run web/web_tools.sh link (web/README.md, "Web toolchain")');
  process.exit(2);
});

const [OLD, NEW, PUB, NAT, NREPL, ...EARLIER] = process.argv.slice(2).map(p => p && path.resolve(p));
if (!NREPL) { console.error('usage: node pairing.mjs OLD_DIR NEW_DIR PUBLISHED_DIR NATIVE_JSON NATIVE_REPL_JSON'); process.exit(64); }
const RELOAD = 'CertiRisch has been updated. Please reload the page.';
const INPUT = 'x*exp(x)';
const SLOW = '1/((1 - x^2)^(1/3)*(x^2 + 3))';   // a C7a run of many seconds: something for Stop to stop
const pageWant = JSON.parse(fs.readFileSync(NAT, 'utf8')).find(e => e.input === INPUT)?.text;
const replWant = JSON.parse(fs.readFileSync(NREPL, 'utf8')).lines.find(e => e.input === INPUT)?.out;
if (!pageWant || !replWant) { console.error(`pairing: no native reference for ${INPUT}`); process.exit(2); }

/** A release's code names: build.json's `files` (from this design on), else the fixed names (Preview.2 and older). */
function names(dir) {
  const b = JSON.parse(fs.readFileSync(path.join(dir, 'build.json'), 'utf8'));
  const fixed = { '/': { page: 'page.js', worker: 'worker.js' }, 'repl/': { page: 'repl.js', worker: 'worker.js' } };
  return b.files ?? fixed;
}
const oldN = names(OLD), newN = names(NEW);
if (!JSON.parse(fs.readFileSync(path.join(NEW, 'build.json'), 'utf8')).files) {
  console.error('pairing: NEW_DIR has no files in build.json (not finished by web/finish_site.py)'); process.exit(2);
}

// the server: a root, an optional fallback root, per-URL overrides (a file, or a string body) and missing URLs
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.wasm': 'application/wasm',
  '.json': 'application/json', '.png': 'image/png', '.txt': 'text/plain' };
let site = null;
const server = http.createServer((req, res) => {
  const u = decodeURIComponent(new URL(req.url, 'http://x').pathname);
  const key = u.endsWith('/') ? u + 'index.html' : u;
  const send = (body, ext) => {
    res.writeHead(200, { 'content-type': types[ext] || 'application/octet-stream', 'cache-control': 'max-age=600' });
    res.end(body);
  };
  if (site.missing.has(key)) { res.writeHead(404); res.end(); return; }
  if (key in site.over) {
    const o = site.over[key];
    send(typeof o === 'string' ? fs.readFileSync(o) : o.body, path.extname(key)); return;
  }
  for (const root of [site.root, site.fallback].filter(Boolean)) {
    const p = path.join(root, key);
    if (p.startsWith(root) && fs.existsSync(p) && fs.statSync(p).isFile()) { send(fs.readFileSync(p), path.extname(p)); return; }
  }
  res.writeHead(404); res.end();
});
await new Promise(r => server.listen(0, '127.0.0.1', r));
const base = `http://127.0.0.1:${server.address().port}/`;
const serve = (root, { fallback = null, over = {}, missing = [] } = {}) => { site = { root, fallback, over, missing: new Set(missing) }; };

const browser = await puppeteer.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', headless: true,
  args: ['--no-sandbox'] });
const sleep = ms => new Promise(r => setTimeout(r, ms));

/** Poll `f` (in the page) until it returns a non-null value, or give up after `ms`. */
async function until(tab, f, ms = 90000) {
  const t0 = Date.now();
  for (;;) {
    const v = await tab.evaluate(f).catch(() => null);
    if (v !== null && v !== undefined) return v;
    if (Date.now() - t0 > ms) return null;
    await sleep(200);
  }
}

// the simple page's state: 'reload', 'ready', ['done', text], ['error', status]; null while loading or running
const pageState = `(() => {
  const out = document.getElementById('out')?.textContent ?? '', st = document.getElementById('status')?.textContent ?? '';
  if (out === ${JSON.stringify(RELOAD)}) return 'reload';
  if (/^Done in/.test(st)) return ['done', out];
  if (/failed|no readable|Stopped/.test(st)) return ['error', st];
  if (st === 'Ready.') return 'ready';
  return null;
})()`;

/** Run INPUT on the simple page as it is now; the outcome: 'reload', 'correct', or what it showed instead. */
async function pageOutcome(tab, { reloadFirst = true } = {}) {
  let s = await until(tab, pageState);
  if (s === 'reload') return 'reload';
  if (s !== 'ready' && !(Array.isArray(s) && s[0] === 'done')) return `not ready: ${JSON.stringify(s ?? await tab.$eval('#status', e => e.textContent).catch(() => '?'))}`;
  await tab.evaluate(i => { const f = document.getElementById('input'); f.value = i; f.form.requestSubmit(); }, INPUT);
  await sleep(300);
  s = await until(tab, pageState);
  if (s === 'reload') return 'reload';
  if (Array.isArray(s) && s[0] === 'done') return s[1] === pageWant ? 'correct' : `wrong answer: ${JSON.stringify(s[1].slice(0, 160))}`;
  return `no answer: ${JSON.stringify(s)}`;
}

// the REPL page: 'reload' (the line as the last entry, or as the banner of an old page's stub), 'ready' (banner up)
const replState = `(() => {
  const es = [...document.querySelectorAll('.entry')];
  const last = es.length ? es[es.length - 1].textContent : '';
  if (last.includes(${JSON.stringify(RELOAD)})) return 'reload';
  const b = document.getElementById('banner');
  if (b && !b.hidden) return (document.getElementById('bannerText')?.textContent ?? '').includes(${JSON.stringify(RELOAD)}) ? 'reload' : 'ready';
  return null;
})()`;

async function replOutcome(tab) {
  let s = await until(tab, replState);
  if (s === 'reload') return 'reload';
  if (s !== 'ready') return `not ready: ${JSON.stringify(s)}`;
  const n = await tab.$$eval('.entry', es => es.length);
  await tab.evaluate(i => { const l = document.getElementById('line'); l.value = i; l.form.requestSubmit(); }, INPUT);
  const got = await until(tab, `(() => {
    const es = [...document.querySelectorAll('.entry')];
    if (es.length <= ${n}) return null;
    const last = es[es.length - 1];
    if (last.textContent.includes(${JSON.stringify(RELOAD)})) return ['reload'];
    if (!document.getElementById('busy').hidden) return null;
    const pres = [...last.querySelectorAll('pre')];
    return pres.length ? ['text', pres[pres.length - 1].textContent] : null;
  })()`);
  if (!got) return 'no answer';
  if (got[0] === 'reload') return 'reload';
  return got[1].trimEnd() === replWant.trimEnd() ? 'correct' : `wrong answer: ${JSON.stringify(got[1].slice(0, 160))}`;
}

/** One check: a fresh browser context (its own cache), `steps(tab, url)` returning an outcome, judged by `ok`. */
const results = [];
async function check(name, ok, want, steps) {
  const ctx = await browser.createBrowserContext();
  let outcome;
  try {
    const tab = await ctx.newPage();
    await tab.setViewport({ width: 1280, height: 900 });
    outcome = await steps(tab);
  } catch (e) {
    outcome = `error: ${String(e?.message ?? e).split('\n')[0]}`;
  } finally {
    await ctx.close();
  }
  const pass = ok(outcome);
  results.push(pass);
  console.log(`${pass ? 'ok  ' : 'FAIL'} ${name}: ${outcome}${pass ? '' : ` (expected ${want})`}`);
}
const isReload = o => o === 'reload', isCorrect = o => o === 'correct', isEither = o => o === 'reload' || o === 'correct';
const neither = o => o !== 'reload' && o !== 'correct';

for (const [d, label, outcome] of [['/', 'page', pageOutcome], ['repl/', 'REPL', replOutcome]]) {
  const sub = d === '/' ? '' : d, at = p => '/' + sub + p;
  const url = base + sub;
  const newPage = path.join(NEW, sub, newN[d].page);

  // T1: new page, an older release's worker (served at the new worker's URL; its own imports from its release)
  const noCheck = fs.readFileSync(newPage, 'utf8').replace('const CHECK_BUILD = true;', 'const CHECK_BUILD = false;');
  if (!noCheck.includes('const CHECK_BUILD = false;')) { console.error('pairing: no CHECK_BUILD in the new page'); process.exit(2); }
  for (const rel of [OLD, ...EARLIER]) {
    const v = JSON.parse(fs.readFileSync(path.join(rel, 'build.json'), 'utf8')).version ?? path.basename(rel);
    const t1 = { fallback: rel, over: { [at(newN[d].worker)]: path.join(rel, sub, names(rel)[d].worker) } };
    await check(`T1 ${label}: new page, ${v}'s worker`, isReload, 'the reload line', async tab => {
      serve(NEW, t1); await tab.goto(url); return outcome(tab);
    });
    await check(`T1-ctl ${label}: new page, ${v}'s worker, handshake disabled`, o => o !== 'reload', 'not the reload line',
      async tab => { serve(NEW, { ...t1, over: { ...t1.over, [at(newN[d].page)]: { body: noCheck } } }); await tab.goto(url); return outcome(tab); });
  }

  // T2: old page (OLD_DIR's index.html and page script), new release's tree
  const oldPage = { [at('index.html')]: path.join(OLD, sub, 'index.html'), [at(oldN[d].page)]: path.join(OLD, sub, oldN[d].page) };
  await check(`T2a ${label}: old page, published tree (carry-over)`, isCorrect, 'a correct answer', async tab => {
    serve(PUB, { fallback: OLD, over: oldPage }); await tab.goto(url); return outcome(tab);
  });
  // (b): the old page's worker URL is whatever NEW_DIR serves there (the stub at worker.js); its other files from OLD
  const oldWorkerUrl = at(oldN[d].worker);
  const oldRest = Object.fromEntries(fs.readdirSync(path.join(OLD, sub)).filter(f => /\.(css|png)$/.test(f))
    .map(f => [at(f), path.join(OLD, sub, f)]));
  await check(`T2b ${label}: old page, new tree alone`, isReload, 'the reload line', async tab => {
    serve(NEW, { over: { ...oldRest, ...oldPage } }); await tab.goto(url); return outcome(tab);
  });
  await check(`T2-ctl ${label}: old page, new tree alone, no stub`, neither, 'neither an answer nor the reload line', async tab => {
    serve(NEW, { over: { ...oldRest, ...oldPage }, missing: [oldWorkerUrl] }); await tab.goto(url); return outcome(tab);
  });

  // T3a: the old release in the browser's cache, then the publish, then the visitor comes back
  await check(`T3a ${label}: cached old release, published tree`, isEither, 'a correct answer or the reload line', async tab => {
    serve(OLD); await tab.goto(url); await outcome(tab);
    serve(PUB); await tab.goto(base + 'build.json'); await tab.goto(url); return outcome(tab);
  });
  // T3b: the new release's index.html with its page script gone; control: without the onerror handler
  await check(`T3b ${label}: new index.html, its page script gone`, isReload, 'the reload line', async tab => {
    serve(NEW, { missing: [at(newN[d].page)] }); await tab.goto(url); return outcome(tab);
  });
  const noOnerror = fs.readFileSync(path.join(NEW, sub, 'index.html'), 'utf8').replace(/ onerror="[^"]*"/, '');
  await check(`T3-ctl ${label}: new index.html without onerror, page script gone`, neither, 'neither', async tab => {
    serve(NEW, { missing: [at(newN[d].page)], over: { [at('index.html')]: { body: noOnerror } } }); await tab.goto(url); return outcome(tab);
  });
}

// T4 (the simple page): a tab open across a publish; Stop restarts the worker from the server
async function stopAndRun(tab) {
  await tab.setCacheEnabled(false);
  await tab.evaluate(i => { const f = document.getElementById('input'); f.value = i; f.form.requestSubmit(); }, SLOW);
  await sleep(1500);
  await tab.evaluate(() => document.getElementById('stop').click());
  await sleep(500);
  return pageOutcome(tab);
}
await check('T4a page: tab open, publish (published tree), Stop, run', isEither, 'a correct answer or the reload line', async tab => {
  serve(OLD); await tab.goto(base); await pageOutcome(tab);
  serve(PUB); return stopAndRun(tab);
});
await check('T4b page: tab open, publish (new tree alone), Stop, run', isReload, 'the reload line', async tab => {
  serve(OLD); await tab.goto(base); await pageOutcome(tab);
  serve(NEW); return stopAndRun(tab);
});
await check('T4c page: new page open, its worker and wasm gone, Stop, run', isReload, 'the reload line', async tab => {
  serve(NEW); await tab.goto(base); await pageOutcome(tab);
  serve(NEW, { missing: ['/' + newN['/'].worker, '/' + newN['/'].wasm] }); return stopAndRun(tab);
});

await browser.close(); server.close();
const failed = results.filter(r => !r).length;
console.log(`pairing: ${results.length - failed} of ${results.length} ${failed ? `passed; ${failed} FAILED` : 'passed'}`);
process.exit(failed ? 1 : 0);
