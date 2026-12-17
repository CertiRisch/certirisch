"""Self-test of scripts/run_tests.py (run: python3 scripts/test_run_tests.py), CLAUDE.md rules 9, 9b.

CI's `Test files` step is `run_tests.py --jobs auto --no-kernel`, so this checks that the step fails
when it should. Each control runs run_tests.py on small Lean files (no imports, ~1 s each) in a
scratch directory:
  positive: two passing files in the parallel phase, a timed file within its limit, and a budget
    file within its limit in the parallel phase, exit 0;
  positive (lead, 2026-11-15): a file declaring and printing `classNZ_error` and printing "an error
    in the output" passes (only Lean's own error diagnostics, or a non-zero exit, make ERR);
  negative: a false `#guard` (exit 1, FAIL and ERR, its error text printed); a type error (FAIL,
    ERR); a failure among passing files in the parallel phase (not lost); a
    timed file over its limit (timeout); a false `#guard` in the timed phase; a budget file over
    its limit in the parallel phase (timeout).
Pure functions: `select_files` with and without `--no-kernel`; `auto_jobs` on fake cgroup files
(GitHub's runner for a private repository, 2 CPUs and 8 GB with no cgroup limits, gives 1 job;
local CI's container 14; a 2-CPU cgroup with ample memory gives 2; unlimited cgroups fall back to
CPUs and MemTotal; a limit below the reserve, or zero, still gives 1 job); `order_parallel` (budget files
first, longest limit first); `missing_entries` (a stale entry is found; Test/Kernel/ is exempt only
under `--no-kernel`), and the repository's own TIMED and BUDGET tables name only existing files, with P10cAccept's documented 300 s bound enforced; `sys_reserve_mb` (4 GB on
a large machine; on the 8 GB runner small enough that the largest file, 5.3 GB, plus 1.5 GB for
the system is not killed, and not zero); the GitHub multiplier (`limit_factor`: 4 with
GITHUB_ACTIONS=true, 1 unset or empty; `scale_limits` keeps None; a run with GITHUB_ACTIONS=true
reports the repository's longest budget and longest timed limit times 4, a run without it reports nothing, and a
`--budget` limit given on the command line still times out under GITHUB_ACTIONS: it is not
scaled); the default limit for files with no entry (lead, 2026-11-10: a slow file with no entry
times out under `--default-secs 2`, a fast one passes under the 300 s default, the default is
x4 under GITHUB_ACTIONS, and a `--default-secs` given on the command line is not scaled); and
ci.yml's `Test files` step calls run_tests.py with
`--jobs auto --no-kernel`. `--phase` (lead, 2026-11-11): `--phase parallel` passes with a failing
timed file it does not run and fails on a failing file of its own; `--phase timed` likewise with a
failing parallel file, and fails on a false guard or a timeout of its own; each logs only the
files it ran. `--timed-in-parallel` (T2, lead 2026-12-17): with `--only`, TIMED files run in the
parallel phase under their own limits (a slow one still times out); refused without `--only`.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import run_tests  # noqa: E402

GOOD = "#guard (1 : Nat) + 1 == 2\n"
BAD = "#guard (1 : Nat) + 1 == 3  -- run_tests negative control\n"
SAYS_ERROR = ('theorem classNZ_error : True := trivial\n#print axioms classNZ_error\n'
              '#eval IO.println "an error in the output"\n')
TYPE_ERROR = "example : (1 : Nat) = 2 := rfl  -- run_tests negative control\n"
SLOW = "#eval IO.sleep 8000\n"


def run(files, *extra, env=None):
    r = subprocess.run([sys.executable, str(HERE / "run_tests.py"), "--jobs", "2", "--log",
                        str(WORK / "log.tsv"), "--only", *files, *extra],
                       cwd=ROOT, capture_output=True, text=True, timeout=600,
                       # a private lock (proclimit.gate_lock): these tiny runs must not wait for a
                       # gate; scripts/test_gate_lock.py tests the lock itself
                       env={**(os.environ if env is None else env),
                            "CI_LOCAL_DIR": str(WORK / "lockdir")})
    return r.returncode, r.stdout + r.stderr


def write(name, text):
    f = WORK / name
    f.write_text(text)
    return str(f)


def main():
    fails = []

    def expect(name, files, rc_want, pats=(), extra=()):
        rc, out = run(files, *extra)
        if rc != rc_want:
            fails.append(f"{name}: exit {rc}, expected {rc_want}\n{out[-1500:]}")
        for p in pats:
            if not re.search(p, out):
                fails.append(f"{name}: output lacks /{p}/\n{out[-1500:]}")

    g1, g2 = write("Good1.lean", GOOD), write("Good2.lean", GOOD)
    bad, says, slow = write("Bad.lean", BAD), write("SaysError.lean", SAYS_ERROR), write("Slow.lean", SLOW)
    expect("positive: two passing files", [g1, g2], 0, [r"tests fail=0", r"slowest files:"])
    expect("positive: timed file within its limit", [g1, slow], 0, [r"tests fail=0"],
           ["--timed", f"{slow}=60"])
    expect("negative: false #guard", [bad], 1, [r"FAIL .*Bad\.lean", r"\| .*Bad\.lean:1:0: error",
                                                r"tests fail=1"])
    expect("positive: a declaration named classNZ_error and 'error' in output, lean exit 0", [says],
           0, [r"tests fail=0"])
    expect("negative: false #guard is FAIL and ERR", [bad], 1, [r"FAIL .*Bad\.lean", r"ERR .*Bad\.lean"])
    # --progress (lead, 2026-12-16): a start and a done line per file, with the result; none without it
    expect("--progress: start and done for each file, the result on done", [g1, bad], 1,
           [r"progress: start .*Good1\.lean at \d\d:\d\d:\d\dZ", r"progress: done  .*Good1\.lean at .*: ok ",
            r"progress: start .*Bad\.lean", r"progress: done  .*Bad\.lean at .*exit 1\)"], ["--progress"])
    rc, out = run([g1])
    if "progress:" in out:
        fails.append(f"without --progress: progress lines printed\n{out[-800:]}")
    terr = write("TypeError.lean", TYPE_ERROR)
    expect("negative: a type error is FAIL and ERR", [terr], 1,
           [r"FAIL .*TypeError\.lean", r"ERR .*TypeError\.lean"])
    # diagnose(), pure: a non-zero exit with no error line is still FAIL and ERR (lead, 2026-11-15)
    d = run_tests.diagnose
    f = "Test/X.lean"
    for name, got, want in [
        ("non-zero exit, no error line", d(f, "ok", 1, "something went wrong\n")[:2],
         ["FAIL Test/X.lean", "ERR Test/X.lean"]),
        ("killed (timeout), no output", d(f, "timeout", -9, "")[:2],
         ["FAIL Test/X.lean (timeout)", "ERR Test/X.lean"]),
        ("exit 0, Lean error line for the file", d(f, "ok", 0, "Test/X.lean:3:4: error: boom\n")[:1],
         ["ERR Test/X.lean"]),
        ("exit 0, an `error:` line", d(f, "ok", 0, "error: unknown package 'x'\n")[:1], ["ERR Test/X.lean"]),
        ("exit 0, 'error' inside names and text only",
         d(f, "ok", 0, "'Risch.classNZ_error' depends on axioms: [propext]\nno error here\n"
                       "Test/Y.lean:1:0: error: another file's line\n  Test/X.lean:1:0: error: indented\n"), []),
        ("exit 0, a warning", d(f, "ok", 0, "Test/X.lean:1:8: warning: declaration uses 'sorry'\n"), []),
    ]:
        if got != want:
            fails.append(f"diagnose, {name}: got {got}, expected {want}")
    expect("negative: one failure among passing files (parallel)", [g1, bad, g2], 1,
           [r"FAIL .*Bad\.lean"])
    expect("negative: timed file over its limit", [slow], 1, [r"FAIL .*Slow\.lean \(timeout"],
           ["--timed", f"{slow}=2"])
    expect("negative: false #guard in the timed phase", [g1, bad], 1, [r"FAIL .*Bad\.lean"],
           ["--timed", f"{bad}=60"])
    expect("positive: budget file within its limit (parallel phase)", [g1, slow], 0,
           [r"tests fail=0", r"budget +\S*Slow\.lean"], ["--budget", f"{slow}=60"])
    expect("negative: budget file over its limit (parallel phase)", [g1, slow, g2], 1,
           [r"FAIL .*Slow\.lean \(timeout", r"budget +\S*Slow\.lean"], ["--budget", f"{slow}=2"])
    # RSS_MB in the parallel phase (lead, 2026-11-26): a per-file cap applies there too. A 64 MB cap
    # kills Lean at startup; without it the same file passes under the default --rss-mb.
    expect("negative: a parallel-phase file over its own RSS_MB cap", [g1, g2], 1,
           [r"FAIL .*Good2\.lean \(memory"], ["--rss-file", f"{g2}=64"])
    expect("positive: the same files without the per-file cap", [g1, g2], 0, [r"tests fail=0"])
    # the default cap (lead, 2026-12-07): 8 jobs within the gate's 90 GB container, and no per-file override
    # below it (an override lower than the default would silently tighten that file's cap)
    if run_tests.DEFAULT_RSS_MB != 11008:
        fails.append(f"DEFAULT_RSS_MB is {run_tests.DEFAULT_RSS_MB}, not 11008 (lead, 2026-12-07)")
    low = {f: mb for f, mb in run_tests.RSS_MB.items() if mb < run_tests.DEFAULT_RSS_MB}
    if low:
        fails.append(f"RSS_MB overrides below DEFAULT_RSS_MB ({run_tests.DEFAULT_RSS_MB}): {low}")

    # --phase (local CI's lanes, lead 2026-11-11): each phase runs only its own files and still
    # fails on its own failures; the log lists only the files it ran
    def logged():
        return sorted(Path(l.split("\t")[0]).name for l in
                      (WORK / "log.tsv").read_text().splitlines()[1:])
    expect("positive: --phase parallel skips a failing timed file", [g1, bad], 0,
           [r"--phase parallel: only the parallel phase \(1 files; 1 left", r"tests fail=0"],
           ["--timed", f"{bad}=60", "--phase", "parallel"])
    if logged() != ["Good1.lean"]:
        fails.append(f"--phase parallel: logged {logged()}, expected only Good1.lean")
    expect("negative: --phase parallel fails on its own failure", [g1, bad], 1, [r"FAIL .*Bad\.lean"],
           ["--phase", "parallel"])
    expect("positive: --phase timed skips a failing parallel file", [bad, g1], 0,
           [r"--phase timed: only the timed phase \(1 files; 1 left", r"tests fail=0"],
           ["--timed", f"{g1}=60", "--phase", "timed"])
    if logged() != ["Good1.lean"]:
        fails.append(f"--phase timed: logged {logged()}, expected only Good1.lean")
    # the log's cpu_secs column (lead, 2026-11-15: CPU-time limits step 1): a positive number for
    # every file run (lean's start-up alone uses CPU); test_proclimit.py checks it is CPU, not wall
    hdr, *rows = (WORK / "log.tsv").read_text().splitlines()
    try:
        cpu_ok = hdr.split("\t")[-1] == "cpu_secs" and rows and \
            all(float(r.split("\t")[-1]) > 0 for r in rows)
    except ValueError:
        cpu_ok = False
    if not cpu_ok:
        fails.append(f"log: no positive cpu_secs column:\n{hdr}\n" + "\n".join(rows))
    expect("negative: --phase timed fails on its own failure", [g1, bad], 1, [r"FAIL .*Bad\.lean"],
           ["--timed", f"{bad}=60", "--phase", "timed"])
    expect("negative: --phase timed, timed file over its limit", [g1, slow], 1,
           [r"FAIL .*Slow\.lean \(timeout"], ["--timed", f"{slow}=2", "--phase", "timed"])
    # --timed-in-parallel (T2, lead 2026-12-17; local CI's kernel examples): with --only, the TIMED
    # files run in the parallel pool, each still under its own TIMED limit
    expect("positive: --timed-in-parallel moves timed files to the parallel phase", [g1, g2], 0,
           [r"parallel: 2 files \(2 with budgets\), 2 jobs", r"timed: 0 files sequential", r"tests fail=0"],
           ["--timed", f"{g1}=60", f"{g2}=60", "--timed-in-parallel"])
    expect("negative: --timed-in-parallel keeps a timed file's limit", [g1, slow], 1,
           [r"FAIL .*Slow\.lean \(timeout", r"timed: 0 files sequential"],
           ["--timed", f"{slow}=2", "--timed-in-parallel"])
    r = subprocess.run([sys.executable, str(HERE / "run_tests.py"), "--timed-in-parallel", "--log",
                        str(WORK / "log.tsv")], cwd=ROOT, capture_output=True, text=True, timeout=120,
                       env={**os.environ, "CI_LOCAL_DIR": str(WORK / "lockdir")})
    if r.returncode != 2 or "--timed-in-parallel needs --only" not in r.stderr:
        fails.append(f"--timed-in-parallel without --only: exit {r.returncode}, expected 2\n{r.stderr[-500:]}")

    # the GitHub multiplier (lead, 2026-11-09)
    for env, want in [({}, 1), ({"GITHUB_ACTIONS": ""}, 1), ({"GITHUB_ACTIONS": "true"}, 4)]:
        if run_tests.limit_factor(env) != want:
            fails.append(f"limit_factor({env}): {run_tests.limit_factor(env)}, expected {want}")
    if run_tests.scale_limits({"a": 300, "b": None}, 4) != {"a": 1200, "b": None}:
        fails.append(f"scale_limits: {run_tests.scale_limits({'a': 300, 'b': None}, 4)}")
    local = {k: v for k, v in os.environ.items() if k != "GITHUB_ACTIONS"}
    longest = 4 * max(run_tests.BUDGET.values())
    longest_t = 4 * max(v for v in run_tests.TIMED.values() if v)
    rc, out = run([g1], env={**local, "GITHUB_ACTIONS": "true"})
    if rc != 0 or not re.search(rf"limits x4 \(longest budget {longest:g} s, "
                                rf"longest timed limit {longest_t:g} s\)", out):
        fails.append(f"GITHUB_ACTIONS=true: no x4 report (longest budget {longest:g} s, "
                     f"longest timed limit {longest_t:g} s)\n{out[-1500:]}")
    rc, out = run([g1], env=local)
    if rc != 0 or "limits x" in out:
        fails.append(f"without GITHUB_ACTIONS: limits scaled or run failed\n{out[-1500:]}")
    # 3 s: Slow.lean (~9 s) times out at 3 s but not at 12 s, so a scaled limit is seen
    rc, out = run([g1, slow], "--budget", f"{slow}=3", env={**local, "GITHUB_ACTIONS": "true"})
    if rc != 1 or not re.search(r"FAIL .*Slow\.lean \(timeout", out):
        fails.append(f"GITHUB_ACTIONS=true: a --budget limit was scaled (no timeout)\n{out[-1500:]}")

    # the default limit for files in neither TIMED nor BUDGET (lead, 2026-11-10)
    expect("negative: a file with no entry over the default limit (parallel phase)", [g1, slow, g2],
           1, [r"FAIL .*Slow\.lean \(timeout", r"default limit .*: 2 s"], ["--default-secs", "2"])
    expect("positive: a file with no entry within the default limit", [g1, slow], 0,
           [r"tests fail=0", r"default limit .*: 300 s"])
    rc, out = run([g1], env={**local, "GITHUB_ACTIONS": "true"})
    if rc != 0 or not re.search(rf"default limit .*: {4 * run_tests.DEFAULT_SECS:g} s", out):
        fails.append(f"GITHUB_ACTIONS=true: the default limit is not x4\n{out[-1500:]}")
    rc, out = run([g1, slow], "--default-secs", "3", env={**local, "GITHUB_ACTIONS": "true"})
    if rc != 1 or not re.search(r"FAIL .*Slow\.lean \(timeout", out):
        fails.append(f"GITHUB_ACTIONS=true: a --default-secs limit was scaled (no timeout)\n"
                     f"{out[-1500:]}")

    # order_parallel and missing_entries
    order = run_tests.order_parallel(["Test/A.lean", "Test/B.lean", "Test/C.lean", "Test/D.lean"],
                                     {"Test/C.lean": 100, "Test/D.lean": 900})
    if order != ["Test/D.lean", "Test/C.lean", "Test/A.lean", "Test/B.lean"]:
        fails.append(f"order_parallel: {order}")
    tabs = [{"Test/A.lean": 1, "Test/Kernel/K.lean": 2}, {"Test/Gone.lean": 3}]
    if run_tests.missing_entries(["Test/A.lean"], True, tabs) != ["Test/Gone.lean"]:
        fails.append("missing_entries does not find a stale entry")
    if run_tests.missing_entries(["Test/A.lean"], False, tabs) != ["Test/Gone.lean",
                                                                   "Test/Kernel/K.lean"]:
        fails.append("missing_entries exempts Test/Kernel/ without --no-kernel")
    if run_tests.missing_entries(["Test/A.lean", "Test/Kernel/K.lean"], False, tabs[:1]):
        fails.append("missing_entries reports present files")
    stale = run_tests.missing_entries(run_tests.select_files(ROOT, False), False,
                                      [run_tests.TIMED, run_tests.BUDGET])
    if stale:
        fails.append(f"run_tests.py's TIMED/BUDGET name missing files: {stale}")
    # P10cAccept's written 5-minute bound is enforced (lead, 2026-11-16; before, its entry was None:
    # no limit), and the file still documents the bound it enforces
    if run_tests.TIMED.get("Test/P10cAccept.lean") != 300:
        fails.append(f"P10cAccept's limit is {run_tests.TIMED.get('Test/P10cAccept.lean')}, not its "
                     "documented 300 s")
    if "5-minute bound" not in (ROOT / "Test" / "P10cAccept.lean").read_text():
        fails.append("Test/P10cAccept.lean no longer documents the 5-minute bound its limit enforces")
    # the slow, not timing-sensitive files moved from TIMED to BUDGET (lead, 2026-11-20): in the
    # parallel phase, started first (order_parallel); M2ISplit364/368 and Adr43Checks at about 4x
    # their solo time (the sizing rule for parallel-phase budgets, after record 59346ddc)
    moved = {"Test/M2ISplit368.lean": 900, "Test/M2ISplit364.lean": 900, "Test/Adr43Checks.lean": 630,
             "Test/LogPartFast.lean": 400, "Test/RouteRunSlow.lean": 420}  # RouteRunSlow: 300 -> 420
             # (about 4x solo; lead, 2026-11-26, after gate 7968e45c)
    got = {f: (run_tests.BUDGET.get(f), f in run_tests.TIMED) for f in moved}
    if got != {f: (s, False) for f, s in moved.items()}:
        fails.append(f"the moved files' (budget, timed) are {got}, not {moved} in BUDGET only")
    order = run_tests.order_parallel(["Test/A.lean", *sorted(moved)], run_tests.BUDGET)
    if order[:len(moved)] != sorted(moved, key=lambda f: (-moved[f], f)) or order[-1] != "Test/A.lean":
        fails.append(f"order_parallel does not start the moved files first, longest limit first: {order}")

    # select_files
    t = WORK / "tree"
    (t / "Test" / "Kernel").mkdir(parents=True)
    (t / "Test" / "A.lean").write_text("")
    (t / "Test" / "Kernel" / "K.lean").write_text("")
    if run_tests.select_files(t, False) != ["Test/A.lean", "Test/Kernel/K.lean"]:
        fails.append(f"select_files without --no-kernel: {run_tests.select_files(t, False)}")
    if run_tests.select_files(t, True) != ["Test/A.lean"]:
        fails.append(f"select_files with --no-kernel: {run_tests.select_files(t, True)}")

    # auto_jobs on fake cgroups
    def cg(name, cpu, mem, total_kb):
        d = WORK / name
        d.mkdir()
        if cpu is not None:
            (d / "cpu.max").write_text(cpu + "\n")
        if mem is not None:
            (d / "memory.max").write_text(mem + "\n")
        (d / "meminfo").write_text(f"MemTotal:       {total_kb} kB\nMemFree: 1 kB\n")
        return dict(cgroup=str(d), meminfo=str(d / "meminfo"), cpus=32)
    cases = [
        ("GitHub private runner (2 CPUs, 8 GB, no cgroup files)",
         dict(cg("gh", None, None, 8 * 10**9 // 1024), cpus=2), 1),
        ("public-repo runner (4 CPUs, 16 GiB)", cg("gh16", "400000 100000", str(16 * 2**30), 128 * 2**20), 2),
        ("local CI container (16 CPUs, 90 GiB)", cg("ci", "1600000 100000", str(90 * 2**30), 128 * 2**20), 14),
        ("CPU-bound cgroup (2 CPUs, 64 GiB)", cg("cpu2", "200000 100000", str(64 * 2**30), 128 * 2**20), 2),
        ("no cgroup limits: CPUs and MemTotal", cg("none", "max 100000", "max", 64 * 2**20), 10),
        ("no cgroup files", cg("nofiles", None, None, 256 * 2**20), 32),
        ("memory below the reserve: still 1 job", cg("tiny", "max 100000", str(2 * 2**30), 2**20), 1),
        ("zero memory limit: still 1 job", cg("zero", "max 100000", "0", 2**20), 1),
    ]
    for name, kw, want in cases:
        got = run_tests.auto_jobs(6144, **kw)[0]
        if got != want:
            fails.append(f"auto_jobs, {name}: {got}, expected {want}")
    # the default cap against local CI's container (90 GiB, 16 CPUs; that these are still its defaults is
    # checked by the local-CI self-test, not here: naming that script here put it in CI's script closure):
    # exactly 8 jobs, and it is the largest such cap (1 MB more gives 7)
    ci_kw = cg("ci8", "1600000 100000", str(90 * 2**30), 128 * 2**20)
    for mb, want in ((run_tests.DEFAULT_RSS_MB, 8), (run_tests.DEFAULT_RSS_MB + 1, 7)):
        got = run_tests.auto_jobs(mb, **ci_kw)[0]
        if got != want:
            fails.append(f"auto_jobs({mb}) in the 90 GiB / 16-CPU container: {got} jobs, expected {want}")

    # the system guard's default reserve
    gh_total = 8 * 10**9 // 2**20 - 300  # MemTotal on an 8 GB runner (a little under 8 GB)
    r = run_tests.sys_reserve_mb(gh_total)
    if not 0 < r <= gh_total - 5300 - 1500:
        fails.append(f"sys_reserve_mb on an 8 GB runner: {r} MB (the 5.3 GB files would be killed)")
    if run_tests.sys_reserve_mb(128 * 1024) != 4096:
        fails.append(f"sys_reserve_mb on 128 GB: {run_tests.sys_reserve_mb(128 * 1024)}, expected 4096")

    # ci.yml's step uses run_tests.py with --jobs auto --no-kernel
    ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text()
    step = ci.split("- name: Test files", 1)[1].split("- name:", 1)[0]
    if not re.search(r"run: python3 scripts/run_tests\.py --jobs auto --no-kernel ", step):
        fails.append("ci.yml's `Test files` step does not run run_tests.py --jobs auto --no-kernel")

    if fails:
        print("run_tests.py self-test FAILED:")
        print("\n".join("  " + f for f in fails))
        return 1
    print(f"run_tests.py self-test passed (5 positive and 8 negative run controls; --progress on and off; 6 diagnose cases; --phase: 2 "
          f"positive and 3 negative; select_files, "
          f"{len(cases)} auto_jobs cases, the default cap (8 jobs at 90 GiB, 7 at 1 MB more; no override below it), sys_reserve_mb, the GitHub multiplier (3 runs), "
          f"the default limit (4 runs), order_parallel, missing_entries, the ci.yml step)")
    return 0


if __name__ == "__main__":
    (Path.home() / "scratch").mkdir(exist_ok=True)
    WORK = Path(tempfile.mkdtemp(prefix="test_run_tests-", dir=Path.home() / "scratch"))
    try:
        rc = main()
    finally:
        shutil.rmtree(WORK, ignore_errors=True)
    sys.exit(rc)
