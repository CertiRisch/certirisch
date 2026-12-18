<!-- Copied verbatim from ~/scratch/adr70/uw-spike/REPORT.md (the WebAssembly spike session, branch uw-spike, not merged), 2026-12-17, at the lead's request (ADR 0070 §26.4). -->

# Spike report: `certirisch` in WebAssembly, Lasm vs Emscripten (ADR 0070 §26.2)

Session: the WebAssembly spike session, 2026-12-17. Branch `uw-spike` (pushed; **spike only, never to be
merged**; `Tool/WebBench.lean` in particular stays spike-only, as the lead asked). Work directory
`~/scratch/adr70/uw-spike/`. Nothing published. No change to `Risch/` or to the toolchain pins
(`lean-toolchain`, `lake-manifest.json`; `lakefile.toml` only gained two spike-only `lean_exe` entries on the branch).

## Recommendation

**Build the page on Lasm**, its `--target browser` output:
- **Run the tool in a Web Worker.** In the probe, `main` ran synchronously inside Lasm's `mount` and blocked the
  page for the whole run (105 s, because of T-l05). A worker keeps the page responsive and gives §26.1's time limit
  (terminate the worker) for free.
- **Fix T-l05 in the library, not in the toolchain:** make `Risch.Interval.taylor` round outward to dyadics
  as it sums. It is the only real slowdown (§3) and it is big-integer bound. Rounding keeps the numbers at about
  `prec` bits, where today they reach ~15,000 bits, and it helps native too (0.55 s there, locked run). This changes a
  definition signed off in ADR 0026, so it needs the lead's sign-off and its own ADR (§3.2).
- **Drop the Emscripten route** (§4): it needs upstream Lean patches, initializer pruning that Lasm already does, and
  a further fix that was not reached. Its unpruned build is 84 MB.

- **Risk: initializer pruning.** Lasm runs **40 of the 17,037** module-initialization units and skips the rest
  (`initializationPlan`, §1). It keeps an initializer when it sees the program use something that initializer
  defines or registers. Today that is right: every answer is identical. But a future change to the tool, the library,
  Mathlib or Lasm could come to depend on an initializer Lasm prunes. Examples: an environment extension, a
  `builtin_initialize` registry, or an `IO.Ref` filled at start-up and read through an indirect path. That would show up
  as a wrong or missing answer in the browser only, never natively.
- **Recommend a permanent native-vs-wasm parity test** over the benchmark (100) and the tutorial (8):
  - every answer's whole JSON must equal the native build's;
  - it carries this spike's negative controls (a changed antiderivative, a flipped verdict, a dropped note, a removed
    answer, each flagged);
  - it runs in Lasm/Node and headless Chrome **for every release and before any UW merge** (and when Lasm or the toolchain
    is bumped);
  - the spike's `tools/bench.py` (`compare`, `negctl`) and `chrome/run_chrome.mjs` are a starting point; promoting them
    is CI-reachable trust-base work, so it needs the lead's sign-off.
  - A cheap extension: `tools/sweep.py` at a 0.5 MiB stack over the 1,833 sweep inputs, which keeps the ≥ 2× stack
    headroom (§5) a checked fact, not a one-off measurement.

What the page needs from Lasm (all inside the spike's findings, not built):
1. **JS ↔ Lean interop.** Lasm's `Lasm.UI.Mount` ports (`app.ports.query.send(s)`, `(← App.port "answer").send json`)
   are the mechanism. They need `import Lasm.UI.Mount`, so the page's entry needs `[[require]] lasm` in a
   lakefile. **That is a lakefile change on `main` (needs sign-off), or better, a separate small Lake project for the page**
   that requires CertiRisch by path. This spike avoided both by compiling the benchmark in (`Tool/WebBench.lean`).
2. A worker wrapper around the loader. Lasm's documented loader mounts on a DOM element; running it inside a worker
   was **not tried** and is the first thing to check when building the page.
3. Static hosting of `app.<hash>.js` + `.wasm` (+ precompressed `.br`/`.gz`). No COOP/COEP headers are needed (the
   browser runtime is single-threaded), so GitHub Pages works as is.
4. Lasm's licence notices: `THIRD_PARTY_NOTICES.txt` (200 KB) ships with the build; it contains no LGPL code
   (no GMP), which simplifies §22.2's `:license` text for the web.

## 1. Setup and what the entry pulls in

- Worktree `~/scratch/wt-uw-spike` (branch `uw-spike` off `origin/main` `ed989f53`, later merged with `main`), `.lake/build` copied
  from `wt-adr70-ur`. The `scripts/new_worktree.sh` named in the session prompt does not exist on `main`; I followed
  CLAUDE.md's manual recipe.
- Lasm builds ran in an **isolated copy** (`lasm-proj/`, packages copied, not symlinked) so that a Lake rebuild with
  Lasm's Lean could not touch the shared checkout's Mathlib. It did not need to: Lasm's Lean is the same commit
  (`eb6cafb7`) as elan's 4.35.0, and the copied build was reused. After every Lasm build, `lakefile.toml`,
  `lake-manifest.json` and `lean-toolchain` were byte-identical to the branch's (checked with `cmp`).
- **Entries** (branch `uw-spike`): `Tool/WebCore.lean` (`query s = (Risch.Tool.run s).toJson.compress`, schema 2,
  and the timer), `Tool/WebMain.lean` (stdin lines → JSON + `#ns`), `Tool/WebBench.lean` (the 108 inputs compiled
  in, for the browser). No `Task`, no subprocess, no signal, no time limit. The run uses `IO` only for stdout and
  `IO.monoNanosNow`.
- **What it pulls in:** the import closure is about 8,500 modules (1,732 project, 4,391 Mathlib, 1,937 Lean core, 146 Lake via
  `importGraph`, the rest small packages). Native Lean links them all (149 MB unstripped binary). Lasm's link
  plan: **17,037 initialization units, 40 kept, 16,997 skipped** (`build-info.json`, `initializationPlan`). That is why
  its wasm is 3.9 MB. Lasm reported no blockers (no threads, tasks, libuv or module data needed: `"dynamic": [],
  "moduleData": [], "requiresModuleData": false`).

## 2. Lasm (0.11.0, `@lasm/cli`; Emscripten 6.0.9 inside)

**Toolchain compatibility: builds unchanged.** No patch to the project, Mathlib, CompPoly or Lean. It needs Node ≥ 24
(the host has 20; Node 24.24.0 was downloaded into scratch, SHA-256 checked). It downloads about 1.3 GB into
`~/.cache/lasm` (npm packages `@lasm/lean-*`). The first Node build took 14 min 47 s at 2 jobs (most of it compiling
5,718 modules' C for wasm). The browser build reused those objects.

### 2.1 Correctness

| Run | Answers equal to native (whole JSON) | Negative controls |
|---|---|---|
| Native web entry vs native CLI (`certirisch --json`) | 108/108 | — |
| Lasm, Node | **108/108** | 4/4 flagged |
| Lasm, headless Chrome 155 | **108/108** | 4/4 flagged |
| Lasm, Node, recursion sweep (1,833 inputs, below) | 1,833/1,833 at 1 MiB and at 0.5 MiB | — |

The comparison (`tools/bench.py compare`) checks verdict + antiderivative text first, then the whole JSON object.
Negative controls (`tools/bench.py negctl`): a changed antiderivative text, a flipped verdict (`notElementary →
integral`), a dropped note, a removed answer. Each was flagged on the right entry.

### 2.2 Size

| Build | raw | gzip | brotli |
|---|---|---|---|
| Browser (`--target browser`): `app.<hash>.wasm` | 3,926,219 B (3.74 MiB) | 829,986 B | **541,089 B (528 KiB)** |
| Browser loader `app.<hash>.js` | 63,628 B | 19,493 B | 17,428 B |
| Node (`dist/program.wasm`) | 4,972,350 B | 1,141,350 B | 755,124 B |
| (native `certirisch`, for scale) | 152 MB unstripped | | |

Lasm's own line: "app.js + app.wasm: 545.4 KiB brotli, 829.6 KiB gzip".

### 2.3 Memory, startup, time per query

**Locked run.** One run under `flock ~/scratch/ci-local/lock timeout 1200 tools/timed_run.sh`, 2026-12-17 21:05–21:22
(log `logs/timed_run.log`). It was on the same host as other sessions' unlocked work: load average 9.9 at the start,
4.1 at the end. No gate ran during it, but the host was not idle. All runs used one process each for the 108 inputs
in sequence, except "native CLI" (one process per input). Every answer in every run equals native (0 differing; Chrome's
negative controls all flagged).

| | Native web entry | Native CLI `certirisch --json` | **Lasm, Node 24** | **Lasm, headless Chrome 155** |
|---|---|---|---|---|
| Startup | 0.02–0.03 s, 72–74 MB RSS (empty stdin, 5 runs) | (included below) | 0.16–0.18 s, 129–131 MB RSS (5 runs) | first output 39 ms after navigation (`#start` at `performance.now()` 34.6 ms; local server, so download not counted) |
| Peak memory, whole benchmark | 74 MB RSS | — | 203 MB RSS (Node + wasm) | **162 MB** renderer RSS (browser process 248 MB) |
| Per query, median | **1.84 ms** | 34.9 ms per process | **4.31 ms** | **3.35 ms** |
| Per query, median, textbook / tutorial | 1.81 / 3.10 ms | | 4.13 / 5.33 ms | 3.20 / 4.15 ms |
| Per query, max | 560 ms (T-t14) | 579 ms | 102.2 s (T-l05) | 99.3 s (T-l05) |
| Sum of 108 queries | 2.5 s | | 105.7 s | 101.9 s |
| Slowest 5 | T-t14 561, T-t12 559, T-l05 547, T-t11 153, T-t02 105 ms | | T-l05 102,169, T-t12 943, T-t14 942, T-t11 261, T-t02 185 ms | T-l05 99,340, T-t14 686, T-t12 672, T-t11 187, T-t02 128 ms |
| Median ratio to native | 1 | | 1.99× | 1.54× |

Without T-l05, the whole benchmark takes 3.5 s in Lasm/Node and 2.6 s in Chrome (native: 2.0 s). Chrome's clock is
coarsened to 0.1 ms, so sub-millisecond entries read as 0.0–0.3 ms there.

In the locked run, the entries over 5× that take more than 1 ms are: T-r01 (first query: 35–38 ms), T-e01 (9–10 ms,
7×), T-l01 (12 ms, 7×), T-t01 (15 ms, 5×) and T-l05 (~100 s, 182–187×). T-e01 and T-t01 are the first `exp` and first trig
entries; first-use warm-up is the likely cause, not measured further. Only T-l05 is noticeable to a user.
Over 5×: 24 entries (Node) and 17 (Chrome); over 20×: 3 and 5. The rest of these are sub-millisecond refusals.

Unlocked runs (correctness mode, busier host) gave the same picture: Lasm/Node median 5.6 ms
against native 3.0 ms, Chrome 3.15 ms, T-l05 116 s and 103 s.

### 2.4 Big integers (no GMP)

Lasm uses Lean's own bignums (`mpn.cpp`), which give the same results as GMP (checked here: every answer equal) but run slower.
Per-entry Lasm/native ratios over the benchmark (Node, unlocked run; median 1.87×; the locked run's counts are in
§2.3 and give the same conclusion):

| Ratio | Count | What |
|---|---|---|
| > 2× | 46 | |
| > 3× | 25 | |
| **> 5×** | **22** | 19 are sub-millisecond `notAnswered` refusals (the `T-p*` entries, 0.0–0.4 ms on Lasm: fixed per-call cost); T-r01 is first-query warm-up (53 ms on the first call, then 4–6 ms against 2–2.6 ms native); T-l01 `log(x)` 5.0× (3.4 → 17.2 ms; natively 11 % of its time is bignum, the rest allocation and refcounting); **T-l05** |
| **> 20×** | **2** | **T-l05 `1/(x*log(x))` 161× (0.72 s → 116 s on Node, 103 s in Chrome)**; T-p01 21× (a 0.4 ms refusal) |

**So T-l05 is the only real outlier.** It is big-integer bound: natively (`perf`) its time is in GMP (`__gmpn_addmul_1`,
`submul_1`, `hgcd2`, `div_qr`), `lean_nat_gcd` and Mathlib's `Nat.ascFactorialBinary`. The backtrace (gdb) is
`Risch.Interval.taylor ← expPt ← logLoPt ← logI ← evalIAt ← checkRealAt ← Risch.Const.integrateC`.

The 27-digit coefficient in corpus `H-big2` is not in the textbook benchmark. Its effect was not measured separately,
but numbers of that size (~90 bits) are far below the sizes in §3.

## 3. T-l05: why the interval Taylor check's rationals grow

### 3.1 Cause

`Risch.Interval.taylor z n` computes `Σ_{m<n} zᵐ/m!` **exactly in ℚ** and rounds to a dyadic only afterwards
(`expPt`'s `dDown (s - r) (prec+8)`). `n = prec/2 + 8`. `z = y/2ᵏ` is a dyadic with about `prec` bits, because the
bisection midpoints in `logLoPt`/`logHiPt` are rounded to `prec+4` bits. So the exact partial sums have
denominators near `lcm(m!)·2^{(prec+k)·n}`. A Python reconstruction (exact `Fraction` sums, random dyadic `z` of `prec+4`
bits):

| `prec` | terms | numerator / denominator bits of the exact sum |
|---|---|---|
| 24 | 20 | 638 / 638 |
| 64 | 40 | 2,914 / 2,914 |
| **160** | **88** | **14,861 / 14,861** |

Each rational addition normalizes with a gcd of numbers that size. `logLoPt`/`logHiPt` call `expPt` `prec + 4` times
per bound. T-l05 needs `prec = 160`: gdb on `checkRealAt` counted 8 calls at 24, 4 at 64 and 4 at 160 (`precs =
[24, 64, 160]`, `Risch/Const/Defs.lean`). The side conditions fail at 24 and 64. So T-l05 does about 2 × 164 Taylor sums
of 88 terms on ~15,000-bit rationals. GMP does that in 0.7 s; Lean's built-in bignums take 100+ s.

### 3.2 Would outward-rounded dyadic endpoints keep sizes small? Yes.

The function's output is already rounded to `prec + 8` bits, so all precision beyond about `prec + 8 + log₂ n` bits in the
intermediate sum is thrown away. A version that rounds as it goes would keep every intermediate at about `prec + 16` bits
(≈ 176 bits at `prec = 160`, against ~14,900 today), with no gcds (dyadic addition needs none):
- Horner's form, or term by term `tₘ = tₘ₋₁·z/m`, each step rounded down for the lower sum and up for the upper sum;
- or keep the exact form and add a rounding error bound `n·2^{-(prec+16)}` to the remainder `r`.

Expected effect: the numbers become ~85× smaller and the per-operation cost becomes roughly linear in their size, so
both native and wasm should drop sharply. Not measured: it is a design estimate, not a test.

**Status of the code:** `Risch.Interval.taylor` is **verified library code, not tool code.** It is in
`Risch/Interval/Basic.lean`, one of the "definitions signed off in ADR 0026 (draft v2.1, Appendix A), verbatim"
(`taylor`, `halvings`, `expPt`, `expI` are I3). Its soundness facts (`taylor_fst_cast`, `taylor_snd_cast`,
`expPt_spec`, `expI_mem`, `logI_mem`) feed `checkRealAt_sound` and `integrateC`'s soundness. Changing it is a
change to a signed-off definition and its proofs: **an ADR and the lead's sign-off** (CLAUDE.md, "Definitions need
human sign-off"), with the rule 9c / degenerate-row checklist. The spike did not touch it.

## 4. Emscripten (emsdk 7.0.5): stopped, as the lead directed

**What worked:**
- **Lean's runtime** (`leanrt`, wasm32, single-threaded, no GMP, `MMAP=OFF`, no mimalloc) built with emcmake from
  Lean v4.35.0's own CMake after **3 patches to upstream Lean** (`em/lean-runtime.patch`), because its Emscripten
  paths have bit-rotted:
  1. `src/CMakeLists.txt`: drop `-pthread` and `-flto` from `EMSCRIPTEN_SETTINGS` (threads in a browser would need
     cross-origin isolation, COOP/COEP headers, which GitHub Pages cannot send);
  2. `src/runtime/thread.h`: `#include <mutex>` in the `!LEAN_MULTI_THREAD` stubs (`std::adopt_lock_t`);
  3. `src/runtime/uv/system.cpp`: the Emscripten stub `lean_uv_os_get_group()` lacked its `uint64_t gid` parameter.
  libuv (v1.48.0, Lean's ExternalProject patch) and `libleancpp` built unchanged.
- **GMP 6.3.0** (SHA-256 `a3c2b802…38898`, the published hash) built for wasm (`--host=none --disable-assembly`), and a
  GMP variant of the runtime built.
- **C for Lean's own library:** the toolchain ships no C for `Init`/`Std`/`Lean`, and `leanir` regenerates only
  initializer stubs from the shipped `.ir` files (a modified copy did no better). So the C came from
  `lean --root=<toolchain src> -c` on each core module against the shipped `.olean`s: 2,374 core modules + 146 Lake
  modules, about 7 min at 2 jobs.
- **Compile and link:** 8,489 closure objects plus all core objects compiled with `emcc -O2` (no failures); the
  hello-world pipeline ran correctly in Node (1.27 MB wasm). The full tool linked (no GMP variant):
  **84.3 MB wasm (16.2 MB gzip, 8.8 MB brotli)**, 101 MB before the link's optimizer pass. Link: 107 s, 4.5 GB peak.

**What blocked it:**
- **At startup:** `lean::exception: unknown parser category 'level'`, thrown during module initialization (found by a
  relink with `-sEXCEPTION_STACK_TRACES`). The generated `main` calls `lean_initialize()`. The link took it from
  `libleancpp.a`'s `init.cpp.o` (checked with `llvm-nm`), which is the **full** variant: it initializes the whole `Lean`
  library, elaborator and parsers included. So the failure is inside that full core initialization, and its cause
  (an ordering difference from native, or a missing module) was not found. The candidate next step was
  `initialize_minimal` (`LEAN_MINIMAL_CORE_INIT`, as `leanchecker` uses: only the modules C++ calls into), linked ahead
  of `libleancpp`. Not tried: the lead stopped the route here.
- **Size, even if it started:** without Lasm's initializer pruning (§1: 40 of 17,037 kept), every module initializer
  runs and keeps its code, which gives 84 MB. Getting near Lasm's 4 MB would mean writing that pruning again.
- Two ABI mismatches the linker warned about (`lean_io_create_tempfile`, `lean_io_create_tempdir`: Lean declares
  them `() -> i32`, the runtime defines `(i32) -> i32`). Harmless on x86, a trap in wasm if called. Not reached by the
  tool.
- **Stack size set:** `-sSTACK_SIZE=8MB` (C stack in linear memory). Not exercised, since nothing ran.

**Open:**
- the Emscripten + GMP timing comparison (the GMP runtime is built, but nothing ran);
- whether Lasm could build its runtime with `LEAN_USE_GMP`, keeping its packaging (not pursued: the lead made it
  conditional on a widespread slowdown, and there is none). Its README gives "no LGPL code" as the reason for
  avoiding GMP, so it is a licensing choice as much as a technical one.

## 5. Recursion depth

Lasm's browser stack is the engine's: about 9,000–11,000 frames of a small function, ~984 KB on V8. It cannot be raised
in a browser. Method: Lasm's Node build takes `LASM_VM_STACK_MB` (any positive value), so a 1 MiB Node run
approximates Chrome. `tools/sweep.py` restarts after any input that kills the process.

- **Inputs:** 1,833 distinct inputs: the 108 benchmark/tutorial inputs, 6 from `Test/Adr70*`, 1,654 `sympy` strings
  from `corpus/gc_route_entries.json`, 11 from `const_entries.json` and 71 from `g0f_entries.json`. Native verdicts:
  70 integral, 1 notElementary, 1,762 notAnswered. Most are refusals, but they all go through the parser, the JSON
  printer and the refusal paths.
- **Results:**
  - **1 MiB: 1,833/1,833 completed, 0 crashed, 0 differ from native.**
  - **0.5 MiB: 1,833/1,833 completed, 0 crashed, 0 differ from native.** So there is **at least 2× headroom** below Chrome's
    default for every input tried.
  - 0.25 MiB and below: every input fails, but in Lasm's JS launcher at worker start ("Maximum call stack size
    exceeded"), before any Lean code. These sizes cannot locate the deepest input; they serve as a control that the
    setting takes effect.
- **In Chrome itself:** the 108 benchmark inputs all completed with the default stack (§2.1).
- **Not established:** the deepest input and its depth in frames. The sweep shows only that the deepest needs less
  than half the browser's stack. The other corpora (Rubi-syntax and internal encodings) were not converted to the
  tool's syntax, so they were not swept.

## 6. Process notes (for the lead)

- **Timing measurements before the lock.** The first native, Node and Chrome timings ran without the gate lock, against
  rule 12. They are correctness runs. The timings in §2.3 come from one run under `flock ~/scratch/ci-local/lock
  timeout 1200` (`tools/timed_run.sh`, `logs/timed_run.log`). It waited about 55 minutes for a gate, then took 17 minutes.
- **The first Chrome harness runs failed because of my harness.** Two bugs: synchronous `ps` sampling, and a path check
  that served 404 for `index.html`. Both are fixed; the failed runs produced no data and are not counted.
- **Builds under the old light rule.** Builds before the 2026-12-17 infrastructure change ran under `heavy_run.sh --light` (2 jobs); after
  it, under `scripts/build_run.sh`. **One deviation:** a C-generation step ran 6 `lean -c` processes inside `build_run.sh`;
  by the new rule that is a heavy job. Later Lean multi-process work went through `heavy_run.sh --light` (2 processes).
- **A stray file.** A backgrounded `cd` mistake wrote one stray file, `cc-full.log` ("exit 1"), into the shared checkout
  `~/risch`. I removed it; nothing else there was touched.
- **Kills.** I killed only my own processes, by PID (my two light jobs, to restart them under `build_run.sh`).
- **No cross-session messages.** None were sent or received.

## 7. Files

`~/scratch/adr70/uw-spike/`: `bench/` (inputs, `out-*.json`, sweep results), `tools/` (`bench.py`, `sweep.py`,
`closure.py`, `console2out.py`, `timed_run.sh`), `chrome/run_chrome.mjs`, `lasm-proj/` (the isolated copy and its
Node `dist/`), `lasm-browser/` (the browser build), `em/` (Emscripten: patched Lean source, runtimes, GMP, C, objects,
`link.sh`, `out/`), `logs/`.
