# Gate throughput: scoping (2026-12-17; read-only, for sign-off)

The lead asked (2026-12-17) for a plan to shorten the gate of about 50 minutes, and to let gates or heavy jobs run
at the same time. This note measures where the time goes and proposes changes in order of value. It changes no
file. Every change below is to the CI scripts (trust base), so each needs sign-off before it is built.

**Prior decisions searched** (rule 22): `notes/ci-local.md`, CLAUDE.md rule 12, `notes/decisions/`,
`notes/known-debt.md`, for cold/warm build, build cache, cpuset, merge queue, concurrent gates and the kernel lane.
- §1.2 and §4 of `notes/ci-local.md` make the gate a fresh, depth-1 clone with no download cache, emulating a
  clean GitHub runner. `CI_LOCAL_WARM=1` keeps only the download caches.
- CLAUDE.md rule 12 leaves hyperthread sharing open: cpuset pinning needs a root change, and the intended fix is a
  dedicated gate host (lead, 2026-12-08).
- The kernel lane runs one file at a time "for memory" (`run_steps.py`).
- Nothing on record decides a warm build, a merge queue, or the kernel lane's job count.

## 1. Where the time goes

**Data:** the 58 gate runs recorded on main since 2026-12-13 (the last 40 all passed), and five gates' host
samples (`host.tsv`).

**A typical gate** (44 of the 58) takes about 53 minutes:
- 60 s of load wait;
- H1, the host self-test `test_preflight.sh`, 234 s, before the container starts;
- the container, 2,750–2,950 s.

**A heavy gate** (14 of the 58) takes 3,230–4,080 s in the container. In those, many statement scripts run in the
trust-base lane L2, which takes 1,490–2,280 s.

| Phase (typical gate) | Wall time | Container cores in use (mean of 16) | Critical path |
|---|---|---|---|
| S1: the build, cold every time | 1,300–1,450 s | **6.8–7.1** | yes |
| S2: the lanes, first ~940 s | | 11.5–15.6 | |
| S2: the tail, ~500 s | | **1.0** (L3, the kernel examples, one file at a time) | yes (L3: 900–1,150 s) |
| S3: the timing-sensitive steps, alone | ~370 s | 2.1 | yes (by design) |

**Two findings:**
- **The cold build leaves half the cores idle.** It is limited by chains of modules that import each other.
- **The last ~500 s of S2 run on one core.** That is L3, the 17 kernel files run one after another: 1,154 s in
  total, the longest 154 s, peak memory at most 14.7 GB each. The container's peak is 34 GB against its 90 GB cap.

**How much of the build a typical merge needs** (the transitive importers of its changed `.lean` files, measured
on the import graph of main at `29f6f106`, for the 84 gate merges since 2026-12-10):
- the median merge needs **0.5%** of the 2,314 `Risch` modules;
- 73 of the 84 need under 10%;
- 9 need over 50%: the foundational changes (`@[csimp]` fast paths, ADR 0062 M4, ADR 0065 C1).

## 2. Changes that shorten one gate

| # | Change | Typical gate saves | Heavy gate saves | Risk, and what it changes | Size |
|---|---|---|---|---|---|
| **T1** | **Warm build:** seed `.lake/build` from the last passed gate's own container build | ~1,050–1,300 s (when under 10% must rebuild); ~0 on foundational merges | same | Policy: the gate no longer starts from a clean build (§1.2). Below. | 80–150 lines + self-test |
| **T2** | **Kernel lane at 2 jobs, longest first** | ~400–500 s (S2 becomes L1's ~870 s) | same | Memory: 2 × 14.7 GB beside L1. Timing: each kernel file's TIMED limit now shares CPU. Measure first. | ~10 lines + a row in the self-test |
| **T3** | **Trust-base lane L2: longest first, 4 → 6 jobs** | ~0 | ~700–1,200 s (floor: `test_adr55_statements.py`, 756 s) | Those scripts' 900 s self-test limit (one passed it twice before, known debt). Measure first. | ~20 lines |
| **T4** | **Run H1 (`test_preflight.sh`, 234 s) on the host while the container builds** | ~230 s | ~230 s | H1 must not be load-sensitive: check it reads no timing. A failure must still block the push. | ~30 lines in `ci_local.sh` |

**Projection** (estimates, to be measured before sign-off):
- typical gate: about **27 minutes** with T1–T4 (60 + ~300 build + ~900 S2 + 370 S3), against about 53 now;
- **about 42 minutes** without T1, if the clean build is to stay;
- heavy gate: about 35–45 minutes with T1–T4, against 55–70 now.

**T1 in detail** (the largest saving, and a policy change):
- **The seed.**
  - Only the container's own `.lake/build` from a **passed** gate on main, kept read-only.
  - Named by its tree hash and listed with SHA-256s.
  - Never a host build.
  - Lake rebuilds every module whose trace (source and imports' hashes) differs, so a stale seed costs time, never
    a wrong pass. This is the argument signed off for `sync_build.sh` (2026-12-15).
- **Stale artifacts.** A module deleted on the branch leaves its `.olean` in the seed. Before the build, T1 deletes
  every artifact whose source no longer exists. A negative control (a deleted module still imported) must fail the
  build.
- **Cold builds stay:**
  - the daily full run;
  - every release tag;
  - any gate that changes `lean-toolchain`, `lakefile.*` or `lake-manifest.json`;
  - with `CI_LOCAL_COLD=1`.
- **Measurement before building:** re-run three past merges, warm and cold, under the lock: one small (~1%), one
  medium (~8%), one foundational (~90%). Record the build time and confirm every step's result is identical.

## 3. Concurrency: gates beside heavy jobs, or two gates at once

**The host:** 16 physical cores with 2 threads each (32 logical), and 122 GB of memory. The user manager has only
the `cpu`, `memory` and `pids` controllers, **not `cpuset`**: pinning needs one root change by the owner, for
example a `Delegate=` drop-in for `user@.service`.

| # | Change | Gain | Cost or risk |
|---|---|---|---|
| **C1** | **Pin by cpuset** (owner's root change): the gate on physical cores 0–7 with their sibling threads, `rischbg.slice` on the rest. Heavy jobs run during S1 and S2; `heavy_pause.sh` waits only during S3 (~6 min). | Heavy jobs no longer wait ~50 min per gate. This also closes rule 12's open item on hyperthread sharing. | The gate has 8 physical cores instead of 16 shared: the build may slow (it already uses ~7). The all-core clock drop remains (66 → 76 s measured on 2026-12-08), so S3 keeps the host to itself. Measure: one gate pinned, beside a heavy job. |
| **C2** | **Two gates at once** | At most ~1.5 times the throughput on this host. | Each gate tests merge(main, branch). When both pass, the second finds that main has moved and pushes nothing. That needs a merge queue (B tests main+A+B and re-runs if A fails), plus timing steps in half a machine, plus 2 × 34 GB beside the owner's workloads. **Not recommended on this host.** The dedicated gate host (rule 12's intended fix) gives this more simply. |

## 4. Proposed order (each step for sign-off, then built, gated, measured)

1. **T4 and T2**: small, no policy change. Measure first: one gate with the kernel lane at 2 jobs, comparing each
   file's time against its TIMED limit.
2. **T1**: the warm build, after the three-merge measurement and the lead's decision on the clean-build policy.
3. **T3**: if heavy gates stay frequent.
4. **C1**, if the owner makes the root change; **C2** deferred to a dedicated gate host.

**Expected effect:** with T1, T2 and T4, gate occupancy drops from about 9–10 hours a day to about 5. Heavy jobs
still wait for the gate (CLAUDE.md rule 12) until C1.
