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
  has its own `worker.js` (one fresh Lean instance per query) and its own Lasm bundle. `worker-stub.js` (each page):
  the permanent stub served at the old fixed name `worker.js`.
- `finish_site.py` (run by `build_web.sh`): content-hashed names for the code and stylesheets, the build in the pages
  and workers. `carry_over.py` (run by `publish_web.sh`): what the published release's pages load, kept one release.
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

**Versions: a page only runs its own release's files** (the lead's design v0, 2026-12-20). GitHub Pages lets
browsers cache every file for 10 minutes (`cache-control: max-age=600`, `index.html` included). After Preview.2's
publish, a cached Preview.1 `worker.js` served the new `page.js`, and every answer was Preview.1's "looks like LaTeX"
refusal of the page's request.
- **Hashed names.** `web/finish_site.py` gives each page's script, worker and stylesheet a content-hashed name, and the
  worker imports its `app.<hash>.js` directly (Lasm's fixed-name stub `app.js` is dropped; `app.<hash>.js` names its
  own `app.<hash>.wasm`). `index.html` is the only unhashed entry: an old one names only old files.
- **Carry-over.** `publish_web.sh` keeps, for one release, every file the published `index.html` and
  `repl/index.html` reach (`web/carry_over.py`), so an old `index.html` still loads a whole old release. Preview.2's
  fixed names (`page.js`, `worker.js`, `app.js`, `style.css`, and `repl/`'s) are kept this way once.
- **Handshake (the backstop).** The worker's first message is `{ready, build}` (or `{loadFailed, build}` if its wasm
  cannot be fetched), and every reply carries `build`. The page runs nothing until a matching `ready`, and on any
  other build, a load failure, or a missing page script (the `<script>`'s `onerror`), shows one line and stops:
  "CertiRisch has been updated. Please reload the page."
- **The permanent stub.** `worker.js` (each page) answers a page that still loads its worker by that name (Preview.2
  and older: a cached page or an old tab) with the same line, in that page's own protocol.
- **The pairing check.** Before pushing, `publish_web.sh` runs `web/parity/pairing.mjs`: a new page with an older
  release's worker (Preview.2's, and Preview.1's from the site repository), an old page with the new worker (with and
  without the carry-over), an old `index.html` after a publish with a real browser cache, and a tab open across a
  publish. Each must end in a correct answer or the reload line. Each has a control that must end otherwise: with
  the handshake disabled, Preview.1's worker reproduces the "looks like LaTeX" failure.
- **Back and Forward** (the lead, 2026-12-21). Each submitted integral (Integrate or an example button; on the REPL,
  each integrand line) adds one history entry (`pushState`). A keystroke, a command or a resubmission of the integral
  already shown adds none, and a shared `?q=` link replaces the page's own entry. On Back or Forward, the main page
  restores the input and shows the answer kept from this visit, running it again only when there is none (another
  width, a stopped run). The REPL scrolls to the integrand's transcript entry and marks it, running it again only when
  the page has no answer for it. Checked by `web/parity/history.mjs` (three integrals, Back twice, Forward; the
  negative control disables `pushState` and must fail), which `publish_web.sh` runs before the push.
- The worker sends the class runs' stage note only to a page that asks for it (`wantStage`).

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
