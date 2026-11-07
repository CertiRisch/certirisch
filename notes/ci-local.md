# Local CI (`scripts/ci_local.sh`)

Status: **tool done and tested; the policy in §5 is a proposal awaiting the lead's sign-off.**
Branch `ci-local`, 2026-11-06/07. `.github/workflows/ci.yml` is unchanged.

## 1. What it does

`scripts/ci_local.sh <commit>`:

1. **Takes a lock** (`$CI_LOCAL_DIR/lock`, default `~/scratch/ci-local/lock`, shared by every
   session). A second run waits.
2. **Fetches exactly that commit** (depth 1, like `actions/checkout@v4`) into a fresh
   `~/scratch/ci-local/runs/<sha12>-<UTC>/src`. Nothing is symlinked: lake clones Mathlib and
   CompPoly at the pinned revisions, and `lake exe cache get` fetches Mathlib's build cache, as
   `leanprover/lean-action@v1` does (`MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4`,
   then `lake build`). By default no download cache survives between runs (`CI_LOCAL_WARM=1` keeps
   them, which saves only 6–16 s).
3. **Runs the steps of the commit's own `ci.yml`** in a rootless Podman container
   (`scripts/ci_local/Containerfile`: ubuntu 24.04, git, curl, python3, elan). The memory cap is
   90 GB with no swap (`CI_LOCAL_MEM`; the script refuses a cap that leaves less than 16 GB of
   MemTotal) and the CPU quota is 16 cores (`CI_LOCAL_CPUS`). The steps are read from the YAML
   (`scripts/ci_local/run_steps.py`), so a change to `ci.yml` changes local CI with it:
   - each `run:` step runs with GitHub's shell, `bash --noprofile --norc -eo pipefail`;
   - the first failure skips the rest, as on GitHub;
   - anything the runner does not emulate makes the run an ERROR rather than a silent pass: an
     unknown action, other `lean-action` inputs (e.g. `build: false`), `continue-on-error`/`if:`,
     or a second job.
4. **Adds one step**, the kernel examples (`Test/Kernel/ExitExamples.lean` through
   `scripts/run_tests.py`: 600 s, 20 GB cap, as in the local suite; ADR 0005 keeps them out of
   GitHub CI).
5. **Samples the host** every 30 s (`scripts/ci_local/host_monitor.py`), recording:
   - CPU cores busy on the host, and the container's own share (from its cgroup), hence the
     cores busy *outside* it;
   - lean/lake processes outside the container that actually used CPU (idle language servers
     don't count);
   - memory used outside the container, and the container's peak memory.
6. **Appends a record** to `notes/ci-runs/<sha>.md`:
   - the commit and its tree hash, the date and the wall time;
   - the cap, and whether the cap killed anything (Podman's conmon leaves a file `oom`);
   - whether other sessions were busy (`yes` when at least 10% of samples had ≥ 2 busy cores
     outside the container);
   - the full log, step log and sample paths, and a per-step status/exit/time table.

Exit code: 0 passed, 1 a step failed, 2 setup error, container killed, or unsupported workflow.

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

So local CI is about 2.9× faster. The build gains most (5.9×, from 16 cores against 4). The test
step gains 2.3×: `ci.yml` runs the test files one at a time, so it is bound by single-core
speed. The busy line of this first record counted processes, which included the owner's idle
language servers. The monitor now counts CPU. For the CPU view, the `sorry` control saw mean 0.1
busy cores outside the container.

### Later runs

- `5ee1e63` (structure-descent tip, 2026-11-07): **passed** in 1h04m34s.
  - Build 612 s, test files 3067 s, kernel examples 86 s; container peak 17.5 GB.
  - Busy: yes, mean 2.9 / max 12.4 cores outside the container, partly this session's own
    self-test runs.
  - Download caches were kept: the run started before the default changed.

## 4. Known differences from GitHub's runner

- **More memory and cores than GitHub's runner** (90 GB and 16 cores, against 16 GB and 4). A
  change that needs more than 16 GB passes locally and would fail on GitHub. This is how the
  kernel examples fit.
- **Lake may run 32 jobs.** `nproc` inside the container reports 32, because cpuset is not
  delegated to rootless Podman. Lake therefore starts up to 32 jobs under a 16-core quota.
- **Tools not pinned exactly.** The image is `ubuntu:24.04`, which matches `ubuntu-latest`
  today, but by tag, not digest. elan comes from its master install script. lean-action is
  emulated, not executed. If its `v1` tag adds a step, `run_steps.py` will not know, though a
  new *input* in `ci.yml` makes the run an ERROR.
- **Same machine as the work.** A test that depends on the host would pass here and not on a
  clean runner. Examples: something in `~` (the container's `~` is fresh), or the network.
- **Not the full local suite.** `ci.yml`, and therefore `ci_local.sh`, does not run these four
  self-tests, which `scripts/fullsuite.sh` does:
  - `test_fullsuite.sh`;
  - `test_check_failure_sites.py`;
  - `test_extract_subagent_report.py`;
  - `test_array_timing.py`.

## 5. Policy proposal (for sign-off; nothing below is in effect)

1. **Merge gate.** `main` moves only to a commit whose tree has a passing `ci_local.sh` record.
   The record must cover the exact merge result, run from the detached merge worktree before
   `git push origin HEAD:main`.
   - The record goes to `main` in a follow-up docs-only commit (`notes/**` starts no GitHub
     run).
   - If `main` moved and the merge is redone, the old record still counts when the new merge
     commit's tree is identical. The record states the tree; otherwise re-run.
   - Documentation-only merges, which start no GitHub run today, need no record.
2. **A failure blocks.** A failed or ERROR record blocks the merge, as a red GitHub run does
   now (rule 12: stop and report). One exception: if the record says `Busy: yes` and the only
   failing step is timing-sensitive (array timing, the 300 s certificate budgets), re-run once on
   a quiet machine before treating it as real. Both records stay.
3. **GitHub CI becomes manual-only, not off.** Change `on:` to `workflow_dispatch` only (the
   lead's edit; I have not touched `ci.yml`). Run it:
   - before every release tag (`v0.x`);
   - weekly once the Education minutes are active.

   It is the only check on a clean machine with 16 GB. It would catch host dependence, and a
   memory regression that the 90 GB cap hides. It costs 2.5 h of minutes per run. Turning it off
   entirely would also orphan `ci.yml`, which defines what local CI runs.
4. **Validating the runner.** After any change to `scripts/ci_local*` or `ci.yml`:
   - run `scripts/test_ci_local.sh`;
   - after a change to the build or step emulation, also re-run both `make_negctl.sh` controls.
5. **CLAUDE.md rule 12 would be rewritten** to say: "Run `scripts/ci_local.sh` on the merge
   result; push to `main` only with a passing record; record it in `notes/ci-runs/`." The CI
   freeze memory note would then be retired. Left for the lead, since rules live in CLAUDE.md
   (rule 15).
6. **Optional, separate decisions:**
   - add the four missing self-tests to `ci.yml`;
   - let `ci.yml`'s test loop run in parallel through `scripts/run_tests.py`. This would cut the
     40-minute step, but it changes `ci.yml` and the timing-sensitive files' conditions.
