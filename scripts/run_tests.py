"""Run every Test/*.lean and Test/Kernel/*.lean with `lake env lean`, in two phases.

1. Correctness files, in parallel (`--jobs`, default 10). The files of BUDGET below run here too,
   each with its time limit (a budget, not a timing measurement), and start first, longest limit
   first, so the longest jobs do not start last. Each job runs under
   scripts/proclimit.py with a per-job resident-memory cap (`--rss-mb`) and a
   system guard: a job is killed when the system's used memory comes within
   `--sys-reserve-mb` of MemTotal (the machine is shared). The default reserve is
   min(4 GB, MemTotal / 16), `sys_reserve_mb`: 4 GB on this machine and in local CI, about
   0.5 GB on GitHub's 8 GB runner, where a fixed 4 GB reserve would kill every file (each
   peaks at 4-5.3 GB).
2. Timing-sensitive files (TIMED below), afterwards, one at a time, so their
   times are not distorted by the parallel phase; also the kernel examples, for their memory.

`--phase parallel` or `--phase timed` runs only that phase (default `all`, both): local CI runs the
parallel phase in a lane beside other steps and the timed phase alone afterwards
(scripts/ci_local/run_steps.py; lead, 2026-11-11). The file selection, limits and checks are the
same; the other phase's files are not run.

On GitHub's runner (GITHUB_ACTIONS set) every TIMED and BUDGET limit is multiplied by
GITHUB_FACTOR (4): with `--jobs auto` = 1 on its 2 CPUs the budget files timed out (run
42536370129, signed off by the lead 2026-11-09). Local limits are unchanged, and limits given with
`--timed`/`--budget` (the self-test's controls) are never scaled.

A file in neither TIMED nor BUDGET has the default limit DEFAULT_SECS (300 s; lead, 2026-11-10),
scaled by GITHUB_FACTOR on GitHub (1,200 s), and is reported like a budget overrun when it runs
over (`FAIL f (timeout)`). `--default-secs` overrides it (for the self-test; not scaled). A TIMED
entry of `None` still means no limit.

Every file named in TIMED or BUDGET must exist when the whole suite runs (no `--only`): a renamed
or split file would otherwise silently lose its limit.

A file fails ("FAIL f") when lean exits non-zero or proclimit kills it (the
status is printed), and errs ("ERR f") when lean exits non-zero or its output has one of Lean's
error diagnostics: a line `<f>:<line>:<col>: error…` (the file's own path, as Lean prints it) or a
line starting `error:` (lead, 2026-11-15; before, any output containing "error" erred, so a
declaration named e.g. `classNZ_error`, printed by Test/Axioms.lean, failed the audit spuriously). A failing file's output tail is printed (so a CI log
shows the error). Prints the slowest files, then `tests fail=0|1`, and exits 1 on any failure.
Per-file times and peak RSS go to `--log` (TSV).

`--jobs auto` takes the smaller of the CPUs available and the memory limit divided by `--rss-mb`
(after a 4 GB reserve), both read from the cgroup when there is one (a container sees the host's
/proc/meminfo and CPU count, not its own caps), and is at least 1: GitHub's runner for a private
repository (2 CPUs, 8 GB; notes/ci-local.md §4) gets 1 job, local CI's container 14. `--no-kernel` skips Test/Kernel/ (CI's `Test files`
step: the GitHub runner has too little memory for it; local CI runs it as its own step).

Run: python3 scripts/run_tests.py [--jobs N|auto] [--rss-mb M] [--no-kernel] [--only FILE...]
     [--timed FILE=SECS...] [--budget FILE=SECS...]
"""

import argparse
import concurrent.futures as cf
import os
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import proclimit  # noqa: E402

# Timing-sensitive files: file -> time limit in seconds (None: no limit). Run one at a time after
# the parallel phase, so their times are not distorted by it.
TIMED = {
    "Test/ArrayTiming.lean": None,             # bound enforced by scripts/array_timing.py
    "Test/CorpusCertificates.lean": 300,       # task-11 budget: 5 min per certificate file
    "Test/ManyLogsCertificates.lean": 300,     # same
    "Test/P10cAccept.lean": 300,               # lead's 5-minute bound, documented in the file; enforced
                                             # since 2026-11-16 (8.4 s max over 21 gates)
    "Test/HermiteGcdU.lean": 120,              # v0.5 review M-1: ~5 s with gcdU, > 300 s scaled
    "Test/FastResultant.lean": 120,            # P10c status 13: ~30 s; Euclidean ~40 min on case 21
    "Test/Kernel/ExitExamples.lean": 600,    # Phase 3 exit: risch in the kernel (~85 s, 13 GB peak;
                                             # with ADR 0037 A1's NV1 instantiation 71.0 s, 11.6 GB
                                             # peak under the gate lock, 2026-11-17; with ADR 0040's
                                             # NV-E 84.4 s, 11.8 GB peak under the gate lock,
                                             # 2026-11-18;
                                             # sequential for its memory, not its time)
    "Test/Kernel/QLogSemantic.lean": 300,    # ADR 0007 K3: semantic_ctl, the RDE driver in the kernel
                                             # (58 s, 14.0 GB peak, 2026-11-09; sequential for its memory)
    "Test/Kernel/G5NonVacTor.lean": 300,    # ADR 0038 G5-S9: checkTor5 in the kernel (56.3 s, 14.3 GB
                                             # peak alone under the gate lock, 2026-11-18; sequential
                                             # for its memory; lead, 2026-11-18)
    "Test/Kernel/G5NonVacK.lean": 650,      # ADR 0038 G5-S8: checkK5 in the kernel, one declaration per
                                             # expensive conjunct (170.1 s, 13.3 GB peak alone under the
                                             # gate lock, 2026-11-18; sequential for its memory). Was 400;
                                             # 321.4 s (0.803) in gate 6c47e4d8, 163.5 s alone 2026-11-25:
                                             # about 4x solo, per the SIZING RULE below (lead, 2026-11-25,
                                             # ADR 0057 K0-3 T1)
    "Test/Kernel/Adr42Atan.lean": 300,      # ADR 0042 D4: path_atan, integrateExpr (1/(x²+1)) in the
                                             # kernel (64.0 s, 7.7 GB alone, 2026-11-19; sequential
                                             # for its memory)
    "Test/Kernel/Adr46Hyp.lean": 300,       # ADR 0046 A7-D3: path_hyp, rischHyp on the literal input in
                                             # the kernel (16.2 s, 7.0 GB alone under the lock,
                                             # 2026-11-20; sequential for its memory)
    "Test/Kernel/Adr46HypB.lean": 300,      # ADR 0046: path_hypB (17.1 s, 7.1 GB; as above)
    "Test/Kernel/Adr46HypK.lean": 300,      # ADR 0046: path_hypK (25.2 s, 8.5 GB; as above)
    "Test/Kernel/Adr49Atan.lean": 300,      # ADR 0049 (A6a): path_atan_a6, branch_change_atan,
                                             # integrateExpr (1/(x²+1)) in the kernel (42.4 s, 7.7 GB
                                             # alone, 2026-11-21; sequential for its memory)
    "Test/Kernel/Adr49K1.lean": 300,        # ADR 0049 review L-2: k1_run, integrateC in the kernel
                                             # (28.3 s, 9.0 GB alone, 2026-11-21; as above)
    "Test/Kernel/Adr50Roots.lean": 300,     # ADR 0050 (A6b): path_atan, path_real_roots, the
                                             # argument and openness controls, integrateExpr in the
                                             # kernel (84.7 s, 7.8 GB, nice 19, 2026-11-21; sequential
                                             # for its memory)
    "Test/Kernel/Adr50LogAtan.lean": 300,   # ADR 0050 review L-1: path_log_atan (59.8 s, 8.4 GB; as
                                             # above)
    "Test/Kernel/Adr66Quad.lean": 300,      # ADR 0066 (A6c) review G-4: path_cross_quad, integrateExpr
                                             # (2/(x²+1)) in the kernel (47.1 s, 8.9 GB alone, nice 10,
                                             # 2026-12-13; sequential for its memory)
    "Test/Kernel/Adr66Trig.lean": 300,      # ADR 0066 (A6d-1a): path_trig, routeTrig3 on 1/(2+cos x) in
                                             # the kernel (37.3 s, 9.2 GB alone, 2026-12-13; sequential
                                             # for its memory)
    "Test/Kernel/Adr69Sq.lean": 300,        # ADR 0069 §29: path_sq, Sq's checks on √x/√(1−x) in the kernel
                                             # (25.1 s, 7.4 GB alone, 2026-12-17; sequential for its memory)
    "Test/Kernel/Adr69SqK1.lean": 300,      # ADR 0069 §29.5: the k = 1 probe, Sq's checks on 1/√(1−x²) in
                                             # the kernel (20.3 s, 7.8 GB alone, 2026-12-17; sequential)
    "Test/Kernel/Adr69SqLog.lean": 300,     # ADR 0069 §29.7: Sq-H on √(x+1)·√(x²−x+1)/x, its checks in the
                                             # kernel (18.6 s, 7.5 GB alone, 2026-12-17; sequential)
    "Test/Kernel/Adr69G0K.lean": 300,       # ADR 0069 §31: the g0k path tests (d > 0, d < 0) and the d > 0
                                             # headline's false control, G0K's checks in the kernel (31.0 s,
                                             # 7.5 GB alone, 2026-12-17; sequential)
}

# Budget-only files: file -> time limit in seconds, enforced in the parallel phase. The split
# pieces' limits are about 2x their time measured under parallel load (run_tests.py --jobs 14
# --no-kernel, 2026-11-08: parallel phase 526 s; rounded up to 30 s, at least 60 s); the files not
# split keep their earlier limits, each already at least 2x its measured time, except
# UnknownIffExample, 2x its time after D3's retargeting (ADR 0007).
BUDGET = {
    "Test/RunU.lean": 240,                    # P11a: the run end to end on exp towers (85 s)
    "Test/RunULog.lean": 240,                 # P11a (1): the log-below-exp runs (63 s)
    "Test/UnknownIffExample.lean": 1170,     # P11-iff: the run on ∫ e^{b₀} (573 s since D3)
    "Test/LocalIffPositiveM.lean": 1080,     # P11a review M-1: risch on ∫ e^{bM} (526 s)
    "Test/LocalIffPositiveMCore.lean": 600,  # L-2: runUWith coreFam on ∫ e^{bM} (296 s)
    "Test/LocalIffPositiveS.lean": 60,       # L-2: risch on TS (10 s)
    "Test/LocalIffPositiveSUndec.lean": 60,  # L-2: runUWith undecFam on TS (10 s)
    "Test/P11bCheckpoint.lean": 600,         # P11b checkpoint: log over exp end to end (177 s, 5.2 GB)
    "Test/P11bMixed.lean": 900,              # P11b: the run on mixed towers, incl. ∫ xˣ (419 s; P14 M2)
    "Test/B1PathTest.lean": 600,             # ADR 0007 P2: the path test, rischW (risch = rischW by rfl) (299 s)
    "Test/B1PathTestV.lean": 630,            # the path test, rischV (302 s)
    "Test/B1PathTestB.lean": 570,            # the path test, rischB (283 s)
    "Test/StructureCheckLift.lean": 510,     # ADR 0006 control: relNotRat on T_lift's witness (246 s)
    "Test/StructureCheckAbove.lean": 480,    # ADR 0006 control (item 2): relNotRat above T_logx2 (236 s)
    # ADR 0008 S2 (re-review N-3): 2x the time measured alone under the lock, 2026-11-09
    "Test/BuildShapes.lean": 180,            # the builder's shapes, changed expectations (81 s)
    "Test/BuildForgeries.lean": 60,          # forged certificates against the checker (5 s)
    "Test/BuildTotality.lean": 330,          # totality probes, incl. Lvl 3 towers (154 s)
    "Test/BuildPath.lean": 90,               # Appendix C: the path test, build then risch (44 s)
    # lead, 2026-11-19: over the default 300 s on a busy gate (record 4f45792f; 198-289 s in the
    # five passing gates before it); 117 s alone (4.6 GB), so about 2x its worst passing time
    "Test/Adr35Checks.lean": 600,            # ADR 0035's Appendix B (GI5a): tests and controls
    # Moved from TIMED (lead, 2026-11-20: shorter gates): slow, not timing-sensitive; they were
    # sequential only because they timed out in the parallel phase under load. Budget files start
    # first, longest limit first, so they add no tail to the parallel phase. Over the 20 gates to
    # 87f0b3a, the timed phase spent ~500 s of its ~660 s on the first three.
    # SIZING RULE for parallel-phase budgets (lead, 2026-11-20): a generous multiple, about 4x, of
    # the file's solo time (`lake env lean` alone), because it runs beside up to 13 other files and
    # the other lanes on a host that may be busy. The timed phase's 2x-of-solo limits are not enough
    # here: record 59346ddc (busy, 12-20 cores in use outside the container) killed M2ISplit364/368
    # at their old 420/450 s and Adr43Checks at the default 300 s.
    "Test/M2ISplit368.lean": 900,            # ADR 0018 F8: alone 237.8 s (2026-11-20; 185.5-212.2 s
                                             # earlier), 3.26 GB: about 4x solo
    "Test/M2ISplit364.lean": 900,            # ADR 0018 F8: alone 232.5 s (2026-11-20), 3.27 GB
    "Test/Adr43Checks.lean": 630,            # ADR 0043 (GI5b): alone 156.4 s (2026-11-20, twice),
                                             # 4.64 GB: about 4x solo
    "Test/Adr39M4.lean": 600,                # ADR 0039 M4: 280.0 s in K0-2a's gate (2e0eeb9), timed out at 300.2 s in K0-2b's (9fe69a0, Busy: yes); 113 s alone (lead, 2026-11-24)
    "Test/Adr45Checks.lean": 720,            # ADR 0045 (R1): alone 176.1 s (2026-11-21, beside one
                                             # producer run), 4.65 GB: about 4x solo
    "Test/LogPartFast.lean": 400,            # P11.13 item 4: ~105 s; dynGcd alone > 30 min on case 21
    "Test/RouteRunSlow.lean": 420,           # ADR 0014 R2: route sub's irregular tower (105 s, 3.4 GB
                                             # peak, 2026-11-10; lead's sign-off 2026-11-10). Was 300
                                             # (about 2.9x solo); timed out at 300.2 s in gate 7968e45c
                                             # (Busy: yes); about 4x solo per the SIZING RULE above
                                             # (lead, 2026-11-26)
    # lead, 2026-11-20: files above ~75 s alone get a parallel-phase budget of about 4x their solo time
    "Test/Adr44.lean": 400,                  # ADR 0044 (parametric front end): answers, refusals,
                                             # degenerate inputs, conservativity (101.5 s alone, 4.1 GB,
                                             # under the lock at load 1.3, 2026-11-20)
    # lead, 2026-11-25 (ADR 0057 K0-3 T1): were the 300 s default; 215.7-218.1 s (0.72-0.73) in gate
    # 6c47e4d8, 103.0-104.3 s alone (2026-11-25): about 4x solo, per the SIZING RULE above
    "Test/Route2SqSlow01.lean": 420,
    "Test/Route2SqSlow02.lean": 420,
    "Test/Route2SqSlow03.lean": 420,
    "Test/Route2SqSlow04.lean": 420,
    # lead, 2026-11-26: was the 300 s default, 3.01x its solo 99.8 s (scripts/check_budget_headroom.py
    # on the ADR 0057 T1 data); about 4x solo per the SIZING RULE above
    "Test/M2IChecks.lean": 420,
}
assert not set(TIMED) & set(BUDGET)

# The default per-file resident-memory cap (MB), --rss-mb, sized against the gate's container (lead,
# 2026-12-07: 8 jobs within 90 GB; was 7168 since 2026-11-26, 6144 before). It is the largest cap at which
# --jobs auto still runs 8 jobs in local CI's container (16 CPUs, 90 GiB = 92160 MB):
# (92160 - auto_jobs' 4096 MB reserve) // 8 = 11008. scripts/test_run_tests.py checks both that it gives 8 jobs
# there and that 1 MB more gives 7. Why: every file that imports all of Risch carries `import Risch`'s baseline,
# 5.75-6.3 GB in the gate and growing (notes/known-debt.md §41), which had reached 88% of 7168 (gate of
# 33902a7: 6311 MB). At 12 jobs the gate's parallel phase took 1765 s; at 8, by the same per-file times, about
# 2600 s (an upper bound: 8 jobs contend less for the 16 CPUs).
DEFAULT_RSS_MB = 11008

# Per-file resident-memory caps (MB) overriding --rss-mb, in either phase (parallel-phase files since
# 2026-11-26, lead: before, timed files only). --jobs auto still sizes the pool by --rss-mb, so a
# parallel file listed here may use its own cap's excess over --rss-mb out of the pool's reserve.
# Test/Kernel/ is not in CI's `Test/*.lean` loop: the private runner has too little memory for
# whole-algorithm kernel evaluation (ADR 0005 "Phase 3 exit"); the local suite runs it.
RSS_MB = {
    "Test/Kernel/ExitExamples.lean": 20000,
    "Test/Kernel/QLogSemantic.lean": 20000,  # 14.0 GB measured (2026-11-09), with headroom
    "Test/Kernel/G5NonVacTor.lean": 20000,   # 14.3 GB measured (2026-11-18), with headroom
    "Test/Kernel/G5NonVacK.lean": 20000,     # 13.3 GB measured (2026-11-18), with headroom
    "Test/Kernel/Adr42Atan.lean": 12000,     # 7.7 GB measured (2026-11-19), with headroom
    "Test/Kernel/Adr46Hyp.lean": 12000,      # 7.0 GB measured (2026-11-20), with headroom
    "Test/Kernel/Adr46HypB.lean": 12000,     # 7.1 GB measured (2026-11-20), with headroom
    "Test/Kernel/Adr46HypK.lean": 12000,     # 8.5 GB measured (2026-11-20), with headroom
    "Test/Kernel/Adr49Atan.lean": 12000,     # 7.7 GB measured (2026-11-21), with headroom
    "Test/Kernel/Adr49K1.lean": 12000,       # 9.0 GB measured (2026-11-21), with headroom
    "Test/Kernel/Adr50Roots.lean": 12000,    # 7.8 GB measured (2026-11-21), with headroom
    "Test/Kernel/Adr50LogAtan.lean": 12000,  # 8.4 GB measured (2026-11-21), with headroom
    "Test/Kernel/Adr66Quad.lean": 12000,     # 8.9 GB measured (2026-12-13), with headroom
    "Test/Kernel/Adr66Trig.lean": 13000,     # 11.1 GB at the R2-Q gate (2026-12-16; 10.3 GB outside the container);
                                             # raised from 12000, signed off (lead, 2026-12-16; ADR 0069 §21.8)
    "Test/Kernel/Adr69Sq.lean": 12000,       # 7.4 GB measured outside the container (2026-12-17); ≤ 9.5 GB in it (lead, §29.13)
    "Test/Kernel/Adr69SqK1.lean": 12000,     # 7.8 GB measured outside the container (2026-12-17); ≤ 9.5 GB in it (lead, §29.13)
    "Test/Kernel/Adr69SqLog.lean": 12000,    # 7.5 GB measured outside the container (2026-12-17); ≤ 9.5 GB in it (lead, §29.13)
    "Test/Kernel/Adr69G0K.lean": 12000,      # 7.5 GB measured outside the container (2026-12-17); ≤ 9.5 GB in it (lead, §29.13)
    # (2026-12-07: the parallel-phase overrides below the new default are removed: NoImplementedBy's 8192
    # and the eight ADR 0060 S6a files' 8704 would now tighten their caps. scripts/test_run_tests.py checks
    # that no override is below DEFAULT_RSS_MB.)
}
NO_LIMIT = 10 ** 9
GITHUB_FACTOR = 4
# The limit for a file in neither TIMED nor BUDGET (lead, 2026-11-10): 3.3x the slowest such file
# in the gate (SqCorpusNE3, 91 s on 5608786), so a hung file cannot hold the gate lock forever.
# Scaled by GITHUB_FACTOR on GitHub; a --default-secs given on the command line is not scaled.
DEFAULT_SECS = 300


def limit_factor(env):
    """GITHUB_FACTOR on GitHub's runner (GITHUB_ACTIONS set and non-empty), else 1."""
    return GITHUB_FACTOR if env.get("GITHUB_ACTIONS") else 1


def scale_limits(table, factor):
    """Each limit times factor; None (no limit) stays None."""
    return {f: None if s is None else s * factor for f, s in table.items()}


def _fields(path):
    try:
        return Path(path).read_text().split()
    except OSError:
        return None


def auto_jobs(rss_mb, reserve_mb=4096, cgroup="/sys/fs/cgroup", meminfo="/proc/meminfo", cpus=None):
    """min(CPUs, (memory limit - reserve) / rss_mb), from the cgroup (v2) when it limits them."""
    cpus = cpus or len(os.sched_getaffinity(0))
    cm = _fields(f"{cgroup}/cpu.max")
    if cm and cm[0] != "max":
        cpus = min(cpus, max(1, int(cm[0]) // int(cm[1])))
    with open(meminfo) as fh:
        mem_mb = int(next(l for l in fh if l.startswith("MemTotal:")).split()[1]) // 1024
    mm = _fields(f"{cgroup}/memory.max")
    if mm and mm[0] != "max":
        mem_mb = min(mem_mb, int(mm[0]) // 2 ** 20)
    return max(1, min(cpus, (mem_mb - reserve_mb) // rss_mb)), cpus, mem_mb


def sys_reserve_mb(total_mb):
    """Default system-guard reserve: min(4 GB, MemTotal / 16), relative to MemTotal (CLAUDE.md 8)."""
    return min(proclimit.SYS_RESERVE_MB, total_mb // 16)


def order_parallel(files, budget):
    """The parallel phase's order: budget files first, longest limit first, then the rest."""
    return sorted(files, key=lambda f: (-(budget.get(f) or 0), f))


def missing_entries(files, no_kernel, tables):
    """Entries of the limit tables that name no selected file (Test/Kernel/ exempt under
    --no-kernel)."""
    return sorted(f for t in tables for f in t
                  if f not in files and not (no_kernel and f.startswith("Test/Kernel/")))


def phase(f):
    return "timed" if f in TIMED else "budget" if f in BUDGET else "parallel"


def select_files(root, no_kernel):
    return sorted(str(p.relative_to(root)) for p in
                  [*(root / "Test").glob("*.lean"),
                   *([] if no_kernel else (root / "Test" / "Kernel").glob("*.lean"))])


# file -> CPU seconds (user + system, lake and its lean), recorded in the log's cpu_secs column only: no
# limit uses it yet (lead, 2026-11-15: CPU-time limits, step 1, measurement). From the run's cgroup where
# cgroup v2 is writable (every process, killed or not), else os.wait4's; empty for a killed file without
# cgroup accounting, never lake's ~1 s alone (proclimit.run_limited_rusage; ADR 0060 §11ay)
CPU = {}


def run_one(f, secs, rss_mb, sys_mb):
    st, wall, peak, rc, out, err, CPU[f] = proclimit.run_limited_rusage(
        ["lake", "env", "lean", f], secs or NO_LIMIT, rss_mb, cwd=str(ROOT), sys_mb=sys_mb)
    return f, st, wall, peak, rc, diagnose(f, st, rc, out + err)


def lean_error(f, text):
    """Does `text` have a Lean error diagnostic for file `f` (as passed to lean), or an `error:` line?"""
    return bool(re.search(rf"(?m)^{re.escape(f)}:\d+:\d+: error\b", text)
                or re.search(r"(?m)^error:", text))


def diagnose(f, st, rc, text):
    """FAIL on a kill or a non-zero exit; ERR on a non-zero exit or a Lean error diagnostic; then the
    output's tail. Empty when the file passed."""
    msgs = []
    if st != "ok" or rc != 0:
        msgs.append(f"FAIL {f}" + (f" ({st})" if st != "ok" else ""))
    if rc != 0 or lean_error(f, text):
        msgs.append(f"ERR {f}")
    if msgs:
        tail = text.strip().splitlines()[-40:]
        msgs.append("\n".join(f"    | {l}" for l in tail) if tail else "    | (no output)")
    return msgs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--jobs", default="10", help="a number, or `auto` (see above)")
    ap.add_argument("--rss-mb", type=int, default=DEFAULT_RSS_MB)
    ap.add_argument("--sys-reserve-mb", type=int, default=sys_reserve_mb(proclimit.total_mb()))
    ap.add_argument("--log", default=os.path.expanduser("~/scratch/run_tests.tsv"))
    ap.add_argument("--only", nargs="+", help="run only these files (for controls)")
    ap.add_argument("--progress", action="store_true",
                    help="print a flushed `progress:` line as each file starts and ends (the gate log shows them live)")
    ap.add_argument("--no-kernel", action="store_true", help="skip Test/Kernel/*.lean")
    ap.add_argument("--timed", nargs="+", default=[], metavar="FILE=SECS",
                    help="treat FILE as timing-sensitive with this limit (for controls)")
    ap.add_argument("--budget", nargs="+", default=[], metavar="FILE=SECS",
                    help="give FILE this limit in the parallel phase (for controls)")
    ap.add_argument("--rss-file", nargs="+", default=[], metavar="FILE=MB",
                    help="give FILE this memory cap in either phase, as RSS_MB (for controls)")
    ap.add_argument("--timed-in-parallel", action="store_true",
                    help="with --only: run the TIMED files among them in the parallel phase, each with "
                         "its TIMED limit (local CI's kernel examples, T2; lead, 2026-12-17)")
    ap.add_argument("--phase", choices=("all", "parallel", "timed"), default="all",
                    help="run only the parallel phase (budget files included) or only the timed "
                         "phase (local CI's lanes, scripts/ci_local/run_steps.py); default both")
    ap.add_argument("--default-secs", type=float, default=None, metavar="SECS",
                    help=f"limit for files in neither TIMED nor BUDGET (default {DEFAULT_SECS} s, "
                         f"x{GITHUB_FACTOR} on GitHub; a value given here is not scaled)")
    a = ap.parse_args()
    proclimit.gate_lock("run_tests")  # wait for a running gate (CLAUDE.md rule 12)
    if a.jobs == "auto":
        a.jobs, cpus, mem_mb = auto_jobs(a.rss_mb)
        print(f"--jobs auto: {a.jobs} (CPUs {cpus}, memory limit {mem_mb} MB, {a.rss_mb} MB per job)")
    else:
        a.jobs = int(a.jobs)
    factor = limit_factor(os.environ)
    if factor != 1:  # before the command-line limits, which are never scaled
        TIMED.update(scale_limits(TIMED, factor))
        BUDGET.update(scale_limits(BUDGET, factor))
        print(f"GITHUB_ACTIONS set: TIMED and BUDGET limits x{factor} "
              f"(longest budget {max(BUDGET.values()):g} s, "
              f"longest timed limit {max(v for v in TIMED.values() if v):g} s)")
    default_secs = a.default_secs if a.default_secs is not None else DEFAULT_SECS * factor
    print(f"default limit for files in neither TIMED nor BUDGET: {default_secs:g} s")
    for spec in a.timed:
        f, secs = spec.rsplit("=", 1)
        BUDGET.pop(f, None)
        TIMED[f] = float(secs)
    for spec in a.budget:
        f, secs = spec.rsplit("=", 1)
        TIMED.pop(f, None)
        BUDGET[f] = float(secs)
    for spec in a.rss_file:
        f, mb = spec.rsplit("=", 1)
        RSS_MB[f] = int(mb)

    os.chdir(ROOT)
    files = a.only or select_files(ROOT, a.no_kernel)
    if not files:
        print("error: no Test/*.lean files found", file=sys.stderr)
        sys.exit(1)
    if not a.only:
        missing = missing_entries(files, a.no_kernel, [TIMED, BUDGET])
        if missing:
            print(f"error: limit entries name missing files: {missing}", file=sys.stderr)
            sys.exit(1)
    if a.timed_in_parallel:
        if not a.only:
            print("error: --timed-in-parallel needs --only", file=sys.stderr)
            sys.exit(2)
        for f in files:
            if f in TIMED:
                BUDGET[f] = TIMED.pop(f)
    sys_mb = proclimit.default_sys_mb(a.sys_reserve_mb)
    par = order_parallel([f for f in files if f not in TIMED], BUDGET)
    seq = [f for f in files if f in TIMED]
    if a.phase != "all":
        print(f"--phase {a.phase}: only the {a.phase} phase "
              f"({len(par) if a.phase == 'parallel' else len(seq)} files; "
              f"{len(seq) if a.phase == 'parallel' else len(par)} left to the other phase)")
        par, seq = (par, []) if a.phase == "parallel" else ([], seq)
    results = []

    def one(f, secs, rss_mb):
        """run_one, with `progress:` lines around it under --progress (lead, 2026-12-16)."""
        if a.progress:
            print(f"progress: start {f} at {time.strftime('%H:%M:%SZ', time.gmtime())}", flush=True)
        r = run_one(f, secs, rss_mb, sys_mb)
        if a.progress:
            print(f"progress: done  {f} at {time.strftime('%H:%M:%SZ', time.gmtime())}: {r[1]} "
                  f"({r[2]:.1f} s, exit {r[4]})", flush=True)
        return r

    t0 = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = [ex.submit(one, f, BUDGET.get(f, default_secs), RSS_MB.get(f, a.rss_mb)) for f in par]
        for fu in cf.as_completed(futs):
            results.append(fu.result())
    t_par = time.monotonic() - t0

    load = os.getloadavg()[0]
    t1 = time.monotonic()
    for f in seq:
        results.append(one(f, TIMED[f], RSS_MB.get(f, a.rss_mb)))
    t_seq = time.monotonic() - t1

    fail = 0
    for f, st, wall, peak, rc, msgs in sorted(results):
        for m in msgs:
            print(m)
            fail = 1
    Path(a.log).parent.mkdir(parents=True, exist_ok=True)
    with open(a.log, "w") as fh:
        fh.write("file\tphase\tstatus\trc\tsecs\tpeak_rss_mb\tcpu_secs\n")
        for f, st, wall, peak, rc, _ in sorted(results, key=lambda r: -r[2]):
            cpu = CPU.get(f)
            fh.write(f"{f}\t{phase(f)}\t{st}\t{rc}\t{wall:.1f}\t{peak}\t"
                     f"{'' if cpu is None else f'{cpu:.1f}'}\n")
    print("slowest files:")
    for f, st, wall, peak, rc, _ in sorted(results, key=lambda r: -r[2])[:15]:
        print(f"  {wall:7.1f} s  {peak:6d} MB  {phase(f):8s}  {f}")
    peak_max = max((r[3] for r in results), default=0)
    print(f"parallel: {len(par)} files ({sum(f in BUDGET for f in par)} with budgets), "
          f"{a.jobs} jobs, {t_par:.0f} s; "
          f"timed: {len(seq)} files sequential, {t_seq:.0f} s (1-min load at start {load:.1f}); "
          f"max peak RSS {peak_max} MB; details {a.log}")
    print(f"tests fail={fail}")
    sys.exit(fail)


if __name__ == "__main__":
    main()
