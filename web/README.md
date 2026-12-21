# UW-preview: CertiRisch in the browser

A preview web page (ADR 0070 §28): the `certirisch` tool compiled to WebAssembly with
[Lasm](https://github.com/Millillion/lasm), run in a Web Worker, published at <https://certirisch.github.io/> from the
repository `CertiRisch/certirisch.github.io`. The full web page (transcript, sharing, LaTeX) is stage UW, later.

## What is here

- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the page's own Lake project. It requires CertiRisch by path
  and shares its packages; the main project's `lakefile.toml` is unchanged (§26.4). Lasm's library is added only in
  the isolated build copy.
- `ReplPage.lean`: the REPL page's Lean entry (`repl/`). Every line goes through the CLI REPL's own
  `Repl.step`; the REPL's state (toggles, history, the last result) travels as JSON with each request, since every
  query runs in a fresh Lean instance. The banner is `Coverage.bannerText`, `:tutorial` is `Repl.tourText`.
- `Preview.lean`: the simple page's Lean entry (the site's root). It prints one JSON line: `result` (the tool's structured result, schema 3, exactly
  `certirisch --json`), and the core's own layouts of it, `text` and `details`. The page renders these and composes
  no mathematical wording (§27).
- `site/`: the simple page (`index.html`, `page.js`, `style.css`, the avatar). `site/repl/`: the REPL page
  (`index.html`, `repl.js`, `repl.css`, the avatar, the logo for `:about`): a fixed header, a scrolling transcript and
  a fixed `∫` prompt (↑/↓ history, Esc stops, a 60 s limit; the last integrand in `?q=`, so the URL shares it). Each
  has its own `worker.js` (one fresh Lean instance per query) and its own Lasm bundle.
- `build_web.sh`: builds the site from one commit, in an isolated copy.
- `parity/`: the native-vs-wasm parity check, the pre-publish gate.
- `publish_web.sh`: publishes a built, parity-checked site; run by the lead, with a typed confirmation.

## Build, check, publish

```bash
eval "$(web/web_tools.sh env)" && web/web_tools.sh link                   # the web toolchain, checked (below)
C=$(git rev-parse origin/main); S=${C:0:12}; W=~/scratch/uwp
scripts/build_run.sh 16384 -- web/build_web.sh $C                         # → $W/site-$S, $W/certirisch-$S
python3 -I web/parity/compare.py inputs $W/inputs.json .                   # textbook (100) + tutorial (8)
python3 -I web/parity/compare.py native $W/certirisch-$S $W/inputs.json $W/native-$S.json
python3 -I web/parity/compare.py native-repl $W/certirisch-$S $W/inputs.json $W/native-repl-$S.json
REPL_SESSION="$(python3 -I web/parity/compare.py session)" \
  node web/parity/parity.mjs $W/site-$S $W/inputs.json $W/wasm-$S.json     # headless Chrome, the site's own workers
python3 -I web/parity/compare.py check $W/native-$S.json $W/wasm-$S.json $W/native-repl-$S.json   # "parity check: PASSED"
web/publish_web.sh $W/site-$S $W/native-$S.json $W/wasm-$S.json $W/native-repl-$S.json   # the lead: "publish <sha12>"
```

**Publishing keeps the previous release's hashed files** (the lead, 2026-12-20). GitHub Pages lets browsers cache the
unhashed files (`index.html`, `page.js`, `worker.js`, `app.js`) for about 10 minutes, so right after a publish a
returning visitor's cached `app.js` may ask for the previous release's `app.<hash>.js` and `.wasm`. `publish_web.sh`
carries over exactly the hashed files the published release's `app.js` loads, in `/` and `repl/`, for one release
(older ones drop out), and before pushing runs `web/parity/cached.mjs` on the new tree with the published release's
unhashed files put back: both pages must still answer, and, as its control, must fail without the carried files. The
worker sends the class runs' stage note only to a page that asks for it (`wantStage`), so a cached older page never
mistakes it for an answer.

**Parity** (§26.4): over the 108 inputs, every answer's whole JSON, its text and its details must equal the native
build's of the same commit, run with `--time-limit 0`; and every REPL reply, and a scripted 21-line session
(commands, `!n`, `:details`, `:json`, `:as ascii`, `:about`, an unknown command), must equal the native REPL's
(`certirisch --time-limit 0` with standard input not a terminal). The pages are also checked: on the simple page an
example button, Stop and the worker restarting; on the REPL page the banner, an answer typed at the prompt, the URL's
`?q=` and Esc. Seven negative controls must each be flagged: a changed antiderivative, a flipped verdict, a dropped
note, a changed rendered text, a removed answer, a changed REPL reply and a changed session output. Why: Lasm keeps 40 of about 17,000 module initializers;
a change that came to depend on a skipped one would show only in the browser.

**Web toolchain** (the lead, 2026-12-20): exact versions in one stable location, `$WEB_TOOLS` (default
`~/scratch/web-tools`), recorded with lockfile hashes in `$WEB_TOOLS/VERSIONS`: Node 24.24.0, `@lasm/cli` 0.11.0 (which
brings its own Emscripten 6.0.9-lasm.1 and Lean 4.35.0-lasm.2 packages and caches about 3.5 GB in `~/.cache/lasm`),
`puppeteer-core` 24.43.1, and the system's Google Chrome (`CHROME`, default `/usr/bin/google-chrome`). `build_web.sh` and
the commands above run `web/web_tools.sh`, which stops with what is missing; `UWP_NODE` and `UWP_LASM` override Node and
Lasm and are checked the same way. To install it on a new machine:

```bash
W=~/scratch/web-tools; mkdir -p $W/lasm $W/puppeteer && cd $W
curl -LO https://nodejs.org/dist/v24.24.0/node-v24.24.0-linux-x64.tar.xz   # sha256 e18f625c…6dde17 (nodejs.org SHASUMS256)
tar -xJf node-v24.24.0-linux-x64.tar.xz && ln -s node-v24.24.0-linux-x64 node
PATH=$W/node/bin:$PATH npm install --prefix $W/lasm @lasm/cli@0.11.0
PATH=$W/node/bin:$PATH npm install --prefix $W/puppeteer puppeteer-core@24.43.1
web/web_tools.sh check                                                      # "web_tools: ok (…)"
``` The deploy key is
`~/.ssh/id_ed25519_certirisch_web` (alias `github-certirisch-web`, write access to the site repository only).

**Known limits of the preview:** the wording is the command line's (`--details`, `certirisch '…'` examples), since
the page renders the `cli` front end's result. (`1/(x*log(x))` took about 100 s in the browser until known debt
`2026-12-17-interval-taylor-exact-sums` was closed, 2026-12-19: now about 0.3 s.)
