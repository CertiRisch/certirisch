# Local CI (`scripts/ci_local.sh`)

Status: **tool done and tested; the policy in §5 was signed off by the lead on 2026-11-07, with
amendments (a)–(c), and is in effect from the merge of `ci-local`.**
Branch `ci-local`, 2026-11-06/07. `.github/workflows/ci.yml` is unchanged.

## 1. What it does

`scripts/ci_local.sh <commit>`:

1. **Takes a lock** (`$CI_LOCAL_DIR/lock`, default `~/scratch/ci-local/lock`, shared by every
   session). A second run waits. Load-sensitive scripts (`run_tests.py`, `fullsuite.sh`,
   `array_timing.py`, `run_corpus.py`, `run_expcorpus.py`, `many_logs.py`) take the same lock
   (`proclimit.gate_lock`), so they wait for a running gate, and a gate waits for them; they skip
   it inside CI (`CI_LOCAL_OUT`, `GITHUB_ACTIONS`) and under a parent that holds it
   (`RISCH_GATE_LOCK_HELD`). Self-test: `scripts/test_gate_lock.py` (2026-11-08).
2. **Fetches exactly that commit** (depth 1, like `actions/checkout@v4`) into a fresh
   `~/scratch/ci-local/runs/<sha12>-<UTC>/src`. Nothing is symlinked: lake clones Mathlib and
   CompPoly at the pinned revisions, and `lake exe cache get` fetches Mathlib's build cache, as
   `leanprover/lean-action@v1` does (`MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4`,
   then `lake build`). **Since 2026-12-18 (the lead, after two gates failed on GitHub SSL timeouts)**
   gates do not depend on GitHub: `ci_local.sh` first brings the local mirror `$CI_LOCAL_DIR/deps`
   (`scripts/ci_local/deps.py sync`) to the revisions `lake-manifest.json` pins, copying from the shared
   checkout's Lake clones or, once per dependency bump, fetching on the host; then copies every package
   that verifies (the manifest's commit, its origin URL, a clean working tree) into the clone's
   `.lake/packages` (`deps.py provision`), so Lake clones nothing. A package that does not verify is left
   to Lake, and the record's "Lake dependencies" line says which. The toolchain and Mathlib-cache downloads
   are kept in `$CI_LOCAL_DIR/cache` across runs. `CI_LOCAL_FRESH_DOWNLOADS=1` (every release tag) fetches
   everything as a fresh runner would. Self-test: `scripts/ci_local/test_deps.sh` (host self-test H10).
   (`CI_LOCAL_WARM`, which kept only the download caches, is gone.)
3. **Runs the steps of the commit's own `ci.yml`** in a rootless Podman container
   (`scripts/ci_local/Containerfile`: ubuntu 24.04, git, curl, python3, elan). The memory cap is
   90 GB with no swap (`CI_LOCAL_MEM`; the script refuses a cap that leaves less than 16 GB of
   MemTotal) and the CPU quota is 16 cores (`CI_LOCAL_CPUS`). The steps are read from the YAML
   (`scripts/ci_local/run_steps.py`), so a change to `ci.yml` changes local CI with it:
   - each `run:` step runs with GitHub's shell, `bash --noprofile --norc -eo pipefail`;
   - **in stages and lanes** (signed off by the lead, 2026-11-11, from the gate-lock measurement;
     GitHub still runs `ci.yml` one step after another): **S1** the checkout, the source-only
     checks, then the build; **S2**, concurrently, lane L1 the test files' parallel phase
     (`run_tests.py --phase parallel`, 14 jobs), L2 the trust-base self-tests (statement
     controls, kill-guard hook), L3 the kernel examples, L4 the axiom audit, lemma map,
     mutation harness self-test and the two mutation checks, and L5 the routed check once L1
     has ended; **S3**, alone, the timing-sensitive steps
     (array timing and its self-test, the harness, test runner and gate lock self-tests) and the
     test files' timed phase (`--phase timed`). Each step is assigned by name (`LANES` in
     `run_steps.py`); a step with no lane runs in S3, and the host self-test
     `scripts/ci_local/test_run_steps.py` (H3) fails a run whose `ci.yml` has one;
   - a failure in S1 skips the rest; in S2 it skips the rest of its lane (and L5 and S3), while
     the other lanes run to their end; the record's table has each step's lane and its start and
     end in seconds;
   - when the routed check runs, the files under `.lake/build/lib` after the build are compared
     before and after S2: one changed or removed while the lanes read them fails the routed
     check's row;
   - anything the runner does not emulate makes the run an ERROR rather than a silent pass: an
     unknown action, other `lean-action` inputs (e.g. `build: false`), `continue-on-error`/`if:`,
     or a second job.
4. **Adds one step**, the kernel examples (every `Test/Kernel/*.lean` through
   `scripts/run_tests.py`, two at a time since T2 (`--jobs 2 --timed-in-parallel`; lead,
   2026-12-17; one at a time before), each with its own TIMED/RSS_MB limits, as in the local
   suite: `ExitExamples.lean` 600 s, 20 GB; `QLogSemantic.lean` 300 s, 20 GB; ADR 0005 keeps them
   out of GitHub CI). Until 2026-11-09 the step ran only `ExitExamples.lean` (widened for ADR 0007
   K3's semantic control, signed off by the lead).
   **And the compiled routed check** (ADR 0017 T3; signed off by the lead, 2026-11-11), the last
   step, local only. `ci_local.sh` decides on the host whether it runs, because the clone is
   depth 1:
   - **Runs** when the commit changes, against its first parent, anything under `Risch/Route/`,
     `Risch/Build/`, `Risch/Sqrt/`, `Scripts/RouteCheck.lean` or `Scripts/RouteCheck/`, or
     `Risch.lean`, `lakefile.toml`, `lakefile.lean` or `lake-manifest.json` (new imports appear there;
     2026-12-03, after a new import broke routecheck while every gate skipped it). The filter is
     approximate, since routecheck depends on all of `Risch` (`notes/known-debt.md` §37). For
     `gate_merge.sh`'s merge, that is what the merge brings to `main`. It also runs whenever
     `CI_LOCAL_ROUTECHECK=always`, which is required before every release tag.
   - **What it does:** `scripts/ci_local/routecheck.sh`, under a 30 min limit. It builds
     `routecheck` (about 1 min on 16 CPUs from cold), runs the negative control (16 checks against
     wrong expectations, each of which must FAIL), then the full check: 373 checks, 16 at a time,
     about 7.5 min; each must match, and their number must be the generated one.
   - **Otherwise** the row's status is `skipped (no relevant change; paths checked against first
     parent <sha>: ...)`. `ci_local.sh` requires exactly one routecheck row, agreeing with its
     decision: no row, or a skip where it had to run, makes the record an ERROR.
   - **The record** also has a `- routecheck:` line with the decision and its reason.

   Its data (`Scripts/RouteCheck*`) is generated by `scripts/run_route_corpus.py --write-routecheck`:
   - Sq's 369 routed entries that take over 5 s interpreted;
   - ADR 0014 R3's 4 slow entries, which also stay in `Test/RouteCorpus01–04`.
5. **Samples the host** every 30 s (`scripts/ci_local/host_monitor.py`), recording:
   - CPU cores busy on the host, and the container's own share (from its cgroup), hence the
     cores busy *outside* it;
   - lean/lake processes outside the container that actually used CPU (idle language servers
     don't count);
   - memory used outside the container, and the container's peak memory.
   **The timing window and capped builds** (the interim concurrency rule; lead, 2026-12-17,
   signed off subject to measurement; design `~/scratch/fqperf2/interim-concurrency.md`):
   - capped builds (`scripts/build_run.sh MB -- CMD`, MB ≤ 24576) run beside a gate in
     `rischbuild.slice` (8 CPUs, 24 GB for all sessions together, `CPUWeight=idle`; the only slice
     with swap);
   - when S1 has passed, `run_steps.py` creates `/out/timing_window` just before S2; a watcher in
     `ci_local.sh` then writes a marker `~/scratch/ci-local/timing.d/<run>` (its PID, a deadline)
     and freezes the slice (`systemctl --user freeze`; no root), re-freezing every 2 s; the EXIT
     trap removes the marker and thaws when no other live marker remains. A build started inside
     a window waits in `build_run.sh`. A freeze left by a killed gate (dead PID, past deadline) is
     cleared by the next gate or build (`scripts/ci_local/timing_window.sh`, `tw_cleanup`);
   - why S2 as well as S3: every S2 step has a time limit too (worst over 40 gates: L2's
     statement scripts 790–900 s of 900, L1 0.49 of its limit), and CPU weights do not stop a busy
     hyperthread sibling (66 s → 130 s, 2026-12-08). After C1 (cpuset), the window may shrink to S3;
   - `host.tsv` columns `build_cores` and `in_window`; the record's "Capped builds" line gives
     their CPU outside and inside the window. Any build CPU inside it (a sample with more than
     0.05 cores), or a freeze error, prints `FREEZE FAILED` and makes the record's Busy `yes`;
   - the quiet wait before a gate (`load_wait.sh`) leaves the slice's CPU out, as "Busy" does;
   - **swap**: none for the gate (`rischgate.slice` `MemorySwapMax=0`; the container's
     `--memory-swap` equals `--memory`), light and heavy jobs (`heavy_run.sh` sets
     `MemorySwapMax=0` on their slices) and `capped.sh` scopes (unless `CAPPED_SWAP_MB`, which only
     `build_run.sh` sets, 8192); so frozen builds can be paged out, and nothing else crawls in swap.
     Not covered: `run_tests.py` run directly on the host (its cap is summed RSS, polled), which
     can still swap.
   - self-tests: `scripts/test_build_run.sh` (a host self-test of every gate, H8), the
     `window-freeze` case and its `window-nofreeze` forgery in `scripts/test_ci_local.sh`, the
     window file in `scripts/ci_local/test_run_steps.py`, swap cases in `scripts/test_capped.sh`
     and `scripts/test_heavy_run.sh`. Self-tests use their own slice and marker directory
     (`RISCH_BUILD_SLICE`, `RISCH_TIMING_DIR`), never the real ones.
   **Warm builds (T1; lead, 2026-12-17; design approved, measurement before enabling):**
   - a seed is the container's own `.lake/build` of the last `gate_merge.sh` gate that passed and
     was pushed: `ci_local.sh` (under `CI_LOCAL_SEED_OUT`) moves the clone's build to a pending
     seed after a passed run; `gate_merge.sh` promotes it after its push to
     `~/scratch/ci-local/seed/<merge sha>/` (read-only; `MANIFEST`: commit, tree, image, the
     SHA-256 of `lean-toolchain`/lakefiles/`lake-manifest.json`, the record; `files.sha256`: every
     file's SHA-256), repoints `seed/current` and deletes the previous seed. A failed or unpushed
     gate leaves no seed (`scripts/ci_local/seed.sh`);
   - **a seed holds only the build stage's output** (2026-12-18, after record ba8e164a): `run_steps.py`
     writes `build_manifest.txt` (every file under `.lake/build`) right after the build stage, and the
     stash deletes every other file first: routecheck's `Scripts/RouteCheck/Chunk*` and m3timeguard's
     targets, built later in the run. Before the fix a seed kept them; in a later warm gate that changed
     `Risch.lean` they were stale, routecheck rebuilt them in place during S2, and the build-directory check
     failed the run. A seed without a manifest (made before the fix) is not used: cold, and the record says
     why;
   - with `CI_LOCAL_SEED=use` (the default since 2026-12-18, signed off after the measurement: the
     build step on a typical merge ~1,460 s -> ~150 s; a full gate 2,812 s -> 1,438 s, every step's
     result identical; `off` builds cold),
     `ci_local.sh` verifies the seed, copies it into the clone, deletes the artifacts of modules
     whose source is gone, and the build step runs as before; Lake rebuilds what its traces show
     changed. Cold: `CI_LOCAL_COLD=1` (`daily_full.sh`, release tags), an inputs or image change,
     no seed, a seed that fails its check. The record's "Build" line says warm (seed, files
     verified, stale artifacts removed) or cold (why);
   - controls: `test_ci_local.sh`'s seed cases (produce, not from a failed run, promote, warm,
     each cold reason, a tampered seed, a bad value), `test_gate_merge.sh` (the seed after a
     pushed gate only), and a third real-Lean control in `run_negctl.sh`, `deleted-module`
     (`Risch/Spec/Leaf.lean` deleted while still imported: must fail at the build, warm).
   **The trust-base lane (T3; lead, 2026-12-18):** `run_selftests.py` starts its scripts longest first,
   by the times of the last passed, pushed gate (its `selftests.tsv`, kept with its seed and passed in as
   `RISCH_SELFTEST_TIMES`); scripts with no passed time there start first; without the file, ci.yml's
   order. The record's "Trust-base self-tests' start order" line says which. Per-script limits from solo
   times in the gate image (warm): `test_pregate_t8.sh` 1,500 s (580 s solo), `test_adr55_statements.py`
   1,200 s (473 s solo), with `test_k0_wrappers.py` 1,200 s and `test_s2b_statements.py` 2,400 s as before.
   The job count (4) is unchanged: the 4/5/6-job measurement was deferred by the lead.
6. **Appends a record** to `notes/ci-runs/<sha>.md`:
   - the commit and its tree hash, the date and the wall time;
   - the cap, and whether the cap killed anything (Podman's conmon leaves a file `oom`);
   - whether other sessions were busy (`yes` when at least 10% of samples had ≥ 2 busy cores
     outside the container);
   - the full log, step log and sample paths, and a per-step status/exit/time table.

Exit code: 0 passed, 1 a step failed, 2 setup error, container killed, or unsupported workflow.

Under `RISCH_GATE_LOCK_HELD` (set by the wrapper below, which holds the lock for the whole merge)
`ci_local.sh` does not take the lock itself.

### Merging: `scripts/ci_local/gate_merge.sh BRANCH [MESSAGE]` (2026-11-08)

Proposal A of ADR 0007's follow-ups, as scoped by the lead on 2026-11-08 (no documentation-only
re-merge). Holding the lock from the first step to the last, so no gate or load-sensitive
measurement runs meanwhile, it:

1. fetches `origin` and merges `origin/BRANCH` into `origin/main` (`--no-ff`) in a fresh detached
   worktree, `$CI_LOCAL_DIR/merge`;
2. runs pre-flight tier 0 (below); a failure stops it before the gate;
3. runs `ci_local.sh` on the merge commit, with the record in that worktree (a copy in
   `$CI_LOCAL_DIR/records/`); a failure or error stops it, and nothing is pushed;
4. commits the record and fetches again: if `origin/main` is unchanged, it pushes the merge and the
   record in one push. If `main` moved, nothing is pushed: a move with code is reported as "main
   moved with code during the gate" (someone merged code without the wrapper), a
   documentation-only move as such; either way, merge again.

The lock's descriptor is closed in every child, so a detached process (conmon) cannot keep it, and
it is released on every exit path. On SIGTERM, SIGINT or SIGHUP the running child's process group
is terminated and the gate's container (named after the gated commit) stopped: its PID 1 ignores
the forwarded signal. The wrapper stops code moves only if every session that merges code uses it.
Documentation-only merges do not use it.

Self-test: `scripts/test_gate_merge.sh` (Podman, no Lean, about 4 minutes): a scratch bare
repository as `origin`, a private `CI_LOCAL_DIR`, stub `ci.yml` steps. Controls: a second run waits
and fetches only after the first finished; a move with code, a move of only `notes/lemma-map.md`
(read by a check, so code) and a documentation-only move during the gate are not pushed over; a
failing gate pushes nothing and keeps its record; SIGTERM releases the lock and leaves no container;
a pre-flight failure starts no gate; no move: merge and record in one push; `ci_local.sh` under
`RISCH_GATE_LOCK_HELD` does not wait, a plain one does; a detached child of the gate does not keep
the lock.

### Pre-flight tier 0: `scripts/ci_local/preflight.sh` (2026-11-08)

Proposal B, tier 0 only (the lead's scope, 2026-11-08). No build, seconds, on the working tree
(uncommitted files count): `ci.yml`'s sorry/admit step (its command read from `ci.yml`),
`check_imports.py`, and `check_lemma_map.py --text-only` (headlines, signed-off statements'
lemmas, superseded rows; no existence or axiom checks, which the gate's full check does). The
wrapper runs it before the gate; run it yourself before calling the wrapper. Self-test:
`scripts/test_preflight.sh` (an uncommitted sorry; a file not imported; `bf12fef`'s missing row,
replayed from its own files, with the fixed map as the positive counterpart; a headline's rows
removed; a superseded row with an unknown ID; the honest copy passes; `--text-only` accepts a
nonexistent name).

## 2. Validation

### Self-test: `scripts/test_ci_local.sh` (19 cases, about 100 s, no Lean)

Synthetic commits are made with git plumbing (no refs or working tree touched). Each has stub
steps in `ci.yml` and a stub `scripts/run_tests.py`. Result on `a1d7356`: **all 19 ok**.

- **Positive controls:**
  - `pass`: every step passes, giving exit 0 and a "passed" record;
  - `pass-names-tree`: the record names the right tree.
- **Negative controls and forgeries** (each must not pass):
  - `exit-code-decides`: a step prints "all tests passed", then exits 3;
  - `skipped-after-failure`;
  - `pipefail`: `false | cat`;
  - `errexit`: `false` followed by `echo`;
  - `forged-table`: a failing step writes a "passed" results table, and the partial table too;
  - `forged-table-early`: a passing step blanks the table before a later failure;
  - `build-disabled`: lean-action with `build: false`;
  - `unknown-action`;
  - `continue-on-error`;
  - `second-job`;
  - `kernel-file-missing`;
  - `memory-cap`: a 3 GB allocation under a 1 GB cap. The record must say "out of memory: yes",
    and no stray `./oom` may appear;
  - `cap-too-large`;
  - `busy-detected`: 8 cores burned outside the container must raise the reported mean by
    ≥ 4 cores over a baseline run, and the verdict must be `yes`. Other load is uncontrolled, so a
    large swing in it can fail this case spuriously. With 3 cores and a margin of 2 it did, once,
    during the concurrent `5ee1e63` build (6.9 → 8.1 cores);
  - `script-edited-mid-run`: the script is overwritten mid-run with `echo HIJACKED; exit 0`, and
    the run must still report its failure;
  - `lock`: two concurrent 8 s runs must take ≥ 16 s;
  - `bad-arg`.

**Mutation checks**: each mutation was applied by hand, the self-test re-run, then reverted.

| Mutation | Cases that then fail |
|---|---|
| no `-eo pipefail` | pipefail, errexit |
| no fail-fast | 7 cases |
| results table written incrementally | forged-table |
| extra step keys ignored | continue-on-error |
| no memory cap | memory-cap |
| container exit code ignored | 4 setup cases |
| script body not wrapped in `main()` | script-edited-mid-run (exits 0: hijacked) |
| no burn in busy-detected | busy-detected |
| podman not run from the run dir | memory-cap (no OOM report, stray `./oom`) |
| no lock | lock |

### Real-Lean negative controls

These are deterministic broken commits made by `scripts/ci_local/make_negctl.sh` on `5fb3ac3`,
with one line appended to the leaf module `Risch/Examples/Positive.lean`.

| Control | Commit | Expected | Result |
|---|---|---|---|
| `type-error`: `example : (1 : ℕ) = 2 := rfl` | `68c96a2` | build fails | **FAILED** at "Build with Mathlib cache": `Positive.lean:93:25: Type mismatch`. Later steps skipped. 9m54s |
| `sorry`: `theorem … : (1 : ℕ) = 2 := by sorry` | `39b1334` | build passes (sorry is a warning); sorry scan fails | build **passed** (583 s); **FAILED** at "Reject sorry and admit", naming line 93. 9m44s |

Records: `notes/ci-runs/68c96a2….md`, `notes/ci-runs/39b1334….md`.

## 3. Time compared with GitHub CI

Same commit, `5fb3ac3` (GitHub run 42250302203; local run with no download caches).

| Step | GitHub | Local |
|---|---|---|
| Build with Mathlib cache | 58m42s | **10m00s** |
| Reject sorry … Lemma map | 34 s | 20 s |
| Array timing | 35 s | 33 s |
| Harness self-test | 1 s | 1 s |
| Test files | 1h31m14s | **39m47s** |
| Set.Iic mutation | 18 s | 6 s |
| Checker mutation | 1m54s | 49 s |
| Kernel examples | not run | 1m24s (13.1 GB peak) |
| **Total** | **2h33m22s** (job; queue +20 s) | **53m01s** with the kernel examples, about 51m37s without |

So local CI is about 2.9× faster. The build gains most (5.9×, from 16 cores against 2). The test
step gains 2.3×: `ci.yml` runs the test files one at a time, so it is bound by single-core
speed. The busy line of this first record counted processes, which included the owner's idle
language servers. The monitor now counts CPU. For the CPU view, the `sorry` control saw mean 0.1
busy cores outside the container.

### Later runs

- **Broken-commit checks again**, after the pins and the `ci.yml` changes (base `cc94d9d`, image
  `9be3692f65e4`). Both FAILED as required:
  - `type-error` `14b43cc` failed at the build (`Positive.lean:93:25`);
  - `sorry` `45975de` failed at "Reject sorry and admit", after a passing build.

- `5ee1e63` (structure-descent tip, 2026-11-07): **passed** in 1h04m34s.
  - Build 612 s, test files 3067 s, kernel examples 86 s; container peak 17.5 GB.
  - Busy: yes, mean 2.9 / max 12.4 cores outside the container, partly this session's own
    self-test runs.
  - Download caches were kept: the run started before the default changed.

## 4. Known differences from GitHub's runner

- **More memory and cores than GitHub's runner.** Local CI has 90 GB and 16 cores. GitHub's
  standard `ubuntu-latest` runner for a **private** repository, which this is, has **2 CPUs and
  8 GB** (public repositories get 4 CPUs and 16 GB). Source: the "Standard GitHub-hosted runners
  for private repositories" table at
  docs.github.com/en/actions/reference/runners/github-hosted-runners, read 2026-11-07. An
  earlier draft of this report said 4 cores and 16 GB, which is wrong (lead's amendment (c)). A
  change that needs more than 8 GB passes locally and would fail on GitHub. This is how the
  kernel examples (13 GB peak) fit locally but not there. The runner image of GitHub's last run
  was `ubuntu-24.04` (its log: "Image: ubuntu-24.04").
- **Lake may run 32 jobs.** `nproc` inside the container reports 32, because cpuset is not
  delegated to rootless Podman. Lake therefore starts up to 32 jobs under a 16-core quota.
- **Pinning.** These are pinned (lead's amendment (a)):
  - the base image, by digest;
  - elan v4.2.4, by release and SHA-256.

  Negative controls: a wrong elan hash fails the image build, and so does a wrong base digest.
  Not pinned: the apt packages, which come from Ubuntu's archive when the image is built. lean-action
  is emulated, not executed. GitHub's log of run 42250302203 shows it doing elan, then
  `lake exe cache get`, then `lake build` with no arguments, which is what `run_steps.py` does. If its `v1` tag adds a step, `run_steps.py` will not know, though a
  new *input* in `ci.yml` makes the run an ERROR.
- **Same machine as the work.** A test that depends on the host would pass here and not on a
  clean runner. Examples: something in `~` (the container's `~` is fresh), or the network.
- **No PARI/GP in the image** (lead's decision, 2026-11-21). The image has neither `gp` nor
  `sympy`, so `scripts/gc/prod5b.py --selftest` (GI5b's root-term producer) runs only in
  `scripts/fullsuite.sh`, on the host, through `scripts/gc/prod5b_selftest.sh`. That step fails,
  never skips, if `gp` is missing, if `gp --version-short` is not exactly `2.17.2` (the producer
  parses `gp`'s printed output), or if `~/venvs/risch/bin/python` is missing; its self-test is
  `scripts/test_prod5b_selftest.sh` (1 positive, 8 negative controls). Ubuntu 24.04's archive has
  only `pari-gp` 2.15.4-2.1build1 and `python3-sympy` 1.12-7.
  **Plan, if the self-test is ever wanted in `ci.yml`:** build PARI/GP 2.17.2 in the Containerfile
  from `https://pari.math.u-bordeaux.fr/pub/pari/OLD/2.17/pari-2.17.2.tar.gz`, pinned by SHA-256
  (`7d30578f5cf97b137a281f4548d131aafc0cde86bcfd10cc1e1bd72a81e65061`, computed from a download
  on 2026-11-20) and checked against PARI's GPG signature, and install `sympy==1.14.0` (the venv's
  version) by pip with `--require-hashes`. It is a change to the image, so it needs the lead's
  sign-off and both `make_negctl.sh` controls re-run (rule 12).
- **Not the full local suite.** `ci.yml`, and therefore `ci_local.sh`, does not run these four
  self-tests, which `scripts/fullsuite.sh` does:
  - `test_fullsuite.sh`;
  - `test_check_failure_sites.py`;
  - `test_extract_subagent_report.py`;
  - `test_array_timing.py`.

## 5. Policy (signed off 2026-11-07 with amendments (a)–(c))

1. **Merge gate.** `main` moves only to a commit whose tree has a passing `ci_local.sh` record.
   The record must cover the exact merge result, run from the detached merge worktree before
   `git push origin HEAD:main`. Code merges go through `scripts/ci_local/gate_merge.sh` (§1;
   lead, 2026-11-08), which does all of this under the lock.
   - The record goes to `main` in a follow-up commit that touches only `notes/ci-runs/`, pushed
     together with the merge.
   - If `main` moved and the merge is redone, the old record still counts when the new merge
     commit's tree is identical. The record states the tree; otherwise re-run.
   - A documentation-only merge needs no record: `scripts/ci_local/docs_only.sh origin/main HEAD`
     must print `docs-only` (§6). The record commit itself is documentation-only.
2. **A failure blocks.** A failed or ERROR record blocks the merge: stop and report. One
   exception: if the record says `Busy: yes` and the only failing step is timing-sensitive
   (array timing, the 300 s certificate budgets), re-run once on a quiet machine before treating
   it as real. Both records stay.
3. **GitHub CI is manual-only, not off.** `ci.yml`'s only trigger is `workflow_dispatch`. Run it
   by hand:
   - before every release tag (`v0.x`);
   - weekly once the Education minutes are active.

   Before every release tag, local CI also runs on the tagged commit with
   `CI_LOCAL_ROUTECHECK=always`, so the compiled routed check runs whatever the last merge
   touched (lead, 2026-11-11). Since 2026-11-20 that run sets every path rule's scope to always:
   `CI_LOCAL_ROUTECHECK=always CI_LOCAL_MUTATE_SELFTEST=always CI_LOCAL_LEAN=always
   CI_LOCAL_STATEMENTS=always`.

   **Path rules and the daily full run** (lead, 2026-11-20, from the profile of the 20 gates to
   87f0b3a: wall time 2,616 s mean; S2 CPU-bound at 16 of 16 cores, S3 at about 1 core):
   - the Lean lanes (`Test files`, both phases, and the kernel examples) run only when the commit
     changes a Lean input against its first parent (`LEAN_PATHS` in `scripts/ci_local.sh`);
   - each statement script runs only when one of its inputs changed (`scripts/run_selftests.py`:
     the script, its scripts/ imports, its `Test/*.lean` files and their import closure, the
     toolchain and lake files, the runner);
   - four slow files that are not timing-sensitive moved from the timed phase to budgets
     (`scripts/run_tests.py`);
   - `scripts/ci_local/daily_full.sh` runs local CI on `main`'s tip with every scope `always`
     once a day, when the 5-minute load is below 4, and pushes the record (documentation-only)
     like a gate's. It takes the gate lock (waiting behind a running gate) and the memory wait as
     `gate_merge.sh` does. It writes one line (date, `PASS` / `FAIL` / `NOT-RUN`, the record
     path) to `~/scratch/ci-local/daily.last`, and appends it to `daily.history`. The main session
     reads `daily.last` each morning and reports to the lead any line that is not `PASS`, or that
     is not dated today (CLAUDE.md rule 12).

   **The crontab entry** (installed 2026-11-20 in user `claude`'s crontab; lead's go-ahead). It
   fetches `origin` in the shared checkout (fetch only, no switch), puts a dedicated detached
   worktree `~/scratch/ci-local/daily-launch` at `origin/main`, and runs that worktree's
   `daily_full.sh`. The environment variables are the ones rootless podman needs outside a login
   session. One line:

   ```
   30 3 * * * PATH=/home/claude/.elan/bin:/usr/local/bin:/usr/bin:/bin XDG_RUNTIME_DIR=/run/user/1001 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1001/bus /bin/bash -c 'L=/home/claude/scratch/ci-local/daily-launch; git -C /home/claude/risch fetch -q origin && { [ -e "$L" ] || git -C /home/claude/risch worktree add -q --detach "$L" origin/main; } && git -C "$L" checkout -q --detach origin/main && exec "$L/scripts/ci_local/daily_full.sh"' >>/home/claude/scratch/ci-local/daily.log 2>&1 # risch daily full run
   ```

   - **See it:** `crontab -l`.
   - **Remove it** (only this entry, by its trailing tag):
     `crontab -l | grep -v '# risch daily full run$' | crontab -`.
   - **Run it by hand** (the same full run, now):
     `scripts/ci_local/daily_full.sh` from an up-to-date checkout of `main`.

   It is the only check on a clean machine, and with 2 CPUs and 8 GB it catches host dependence
   and memory growth that the 90 GB cap hides. It costs about 2.5 h of minutes per run.
4. **Validating the runner.** After any change to `scripts/ci_local*` or `ci.yml`:
   - run `scripts/test_ci_local.sh`, `scripts/test_docs_only.sh`, `scripts/test_gate_merge.sh`
     and `scripts/test_preflight.sh`;
   - when a check starts reading a new file, re-run `scripts/ci_local/trace_reads.py` on a built
     checkout, and update `READ_BY_CHECKS` (the tripwire in `test_docs_only.sh` flags it);
   - after a change to the image, the build, or the step emulation, also re-run both real-Lean
     controls with `scripts/ci_local/run_negctl.sh <base>`. Each must fail at its intended step,
     and the output names the step; a control failing elsewhere is an error (lead, 2026-11-11):
     - the type error at "Build with Mathlib cache";
     - `sorry` at the host self-test `test_preflight.sh`. Its honest-copy case runs preflight, and
       so ci.yml's sorry/admit scan, on the commit's tree. Since T4 (lead, 2026-12-17) the host
       self-tests run beside the container instead of before it, and a failing one stops it.

     The container's "Reject sorry and admit" step is the same scan. `test_preflight.sh`'s own
     `sorry` case covers it, so no real-Lean control reaches that step (option 1, lead,
     2026-11-11). The `sorry` control is a `lemma`, not a headline `theorem`, so that it fails on
     the sorry scan rather than on a missing lemma-map row.
5. **CLAUDE.md rule 12** is rewritten to match (draft for the lead's approval, not in this
   branch). The CI-freeze memory note stays until the lead retires it.
6. **Amendments done on `ci-local`:**
   - (a) pins: §4;
   - (b) the four self-tests from `scripts/fullsuite.sh` are now in `ci.yml`;
   - (c) the runner-size correction: §4.

   Still a separate, open decision: running `ci.yml`'s test loop in parallel through
   `scripts/run_tests.py`.

## 6. Documentation-only changes (`scripts/ci_local/docs_only.sh`)

`docs_only.sh BASE HEAD` compares the two trees. A path counts as documentation when:
- it is under `notes/` or `bibliography/`, or it is a root-level `*.md`, or it is
  `sources/SOURCES.md` (that file only; added 2026-11-08, signed off by the lead, after a grep
  of `scripts/`, `.github/`, `Test/`, `Risch/` and `lakefile.toml` found no reader);
- and no check reads it.

Any other path prints `needs CI: <path>` (exit 1). Rename detection is off, so a rename out of
`Risch/` lists its old path too. Names are read NUL-separated, and a failing `git diff` is an
error.

**What the checks read** (2026-11-07):
- `scripts/ci_local/trace_reads.py` ran every non-Lean step of `ci.yml` under
  `strace -f -y` on a built checkout. The steps were the sorry scan, imports, both axiom steps,
  the lemma map, all eight self-tests, array timing and both mutation checks. All exited 0.
- The only documentation file opened was `notes/lemma-map.md` (by `check_lemma_map.py`). It is
  `READ_BY_CHECKS`; no ADR under `notes/decisions/` is read.
- The Lean-only steps (test files, kernel examples) were not traced. `lean` opens the files it
  is given, `.olean`s, and what the Lean code reads. A grep of `Risch/`, `Test/` and `Scripts/`
  for `IO.FS`, `readFile` and `include_str` finds only `Scripts/ExpCorpus.lean`, the corpus
  runner, which CI does not run.

**Self-test** (`scripts/test_docs_only.sh`, under 1 s; all ok):
- 27 classification cases:
  - 9 positive, including an empty diff and a name containing a newline;
  - 15 negative: the lemma map changed or deleted, Markdown below the root, `notesX/`,
    `Notes/`, `scripts/notes/`, `notes.lean`, `README.md.lean`, a rename from `Risch/` into
    `notes/`, a name `Risch/a<newline>notes/b.md`, and mixed changes;
  - 3 usage errors.
- A tripwire over the code of the 19 scripts CI runs. It reads Python string constants
  (docstrings excluded) and shell lines outside comments. Every mention of a documentation path
  needs an entry with a reason (11 today: the lemma map, and test fixtures in `~/scratch`).
  Stale entries also fail.
- The tracer's control: a child process that opens `../notes/ci-local.md` from `scripts/` must
  be reported. The tracer's first version missed it, because it read the relative argument path;
  it now reads the path of the returned descriptor.

**Mutation checks** (applied by hand, then reverted). Each makes the self-test fail:
- emptying `READ_BY_CHECKS` (2 cases);
- counting any `*.md` as documentation (5 cases);
- line-based parsing (2 cases; it fails safe, but is caught);
- turning rename detection on (1 case);
- a new `notes/` string in `check_lemma_map.py` (tripwire).

## 7. Scratch cleanup logs

Removed worktrees and scratch directories are logged in `~/scratch/cleanup-logs/` (first cleanup 2026-12-20: `recreate-index.tsv` gives each removed worktree's path, branch, full commit and where that commit is pushed, `origin/main` or an `archive/<name>` branch holding its uncommitted files; `removed-*.log` and `tier2-archive.log` are the raw logs); recreate one on demand with `scripts/new_worktree.sh ~/scratch/<name> --detach <commit>` (then copy a `.lake/build` and rebuild, rule 13).
