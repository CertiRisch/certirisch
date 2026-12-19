"""Self-test of scripts/ci_local/run_steps.py's stages and lanes (CLAUDE.md rules 9, 9b, 12).
Run: python3 scripts/ci_local/test_run_steps.py (from the repository root; a host self-test of
every local CI run, scripts/ci_local.sh, so it checks the commit's own ci.yml). No Lean, ~10 s.

The plan of the repository's ci.yml: every step has an explicit lane (a new step must be given one;
`unassigned` is empty), the `Test files` step splits into `--phase parallel` (L1) and
`--phase timed` (S3) with separate logs, the timing-sensitive steps are in S3, and the kernel
examples and routecheck in L3 and L5. `split_test_files` refuses a command it cannot split (two
lines, no run_tests.py, two logs, a --phase already given).

The scheduler, on stub steps (`sleep`, `exit 1`) in a scratch directory:
  positive: S1 runs before S2; the S2 lanes run concurrently (two 1.5 s steps in L1 and L2 start
    within 0.5 s of each other); L5 starts only after L1 has ended; S3 starts only after every S2
    lane has ended, also when a lane outlasts L1 and L5; rows come out in plan order with 8
    columns; exit status passed;
  negative: a failing L2 step skips the rest of L2 but not L1 (which runs to its end), and skips
    L5 and S3, and the run fails; a failing S1 step skips everything after it; a step that writes
    a "passed" steps.tsv itself does not change the result;
  the build directory: `changed_files` flags a file whose mtime or size changed and a removed
    file, not a new one; with a routecheck step in L5, a step that rewrites a file under
    .lake/build/lib during S2 fails the routecheck row (exit 3, its log names the file), and one
    that only adds a file does not (forgery: the rewrite keeps the size, only the mtime differs).
`merge_test_logs` merges the two phases' logs under one header.
The Lean lanes (lead, 2026-11-20): CI_LOCAL_LEAN_DECISION=skip plans exactly the two Test files
phases and the kernel examples as skip rows with CI_LOCAL_LEAN_WHY; run plans none; a bad or a
missing decision is refused.
"""

import os
import shutil
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import run_steps  # noqa: E402
import yaml  # noqa: E402

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def rows_of(out):
    return [l.split("\t") for l in (out / "steps.tsv").read_text().splitlines()[1:]]


def go(work, name, steps):
    out = work / name
    (out / "steps").mkdir(parents=True)
    r = run_steps.Runner(out, steps, echo=False)
    rows = r.go()
    (out / "steps.tsv").write_text(run_steps.HEADER + "".join(rows))
    return r.failed, {row[1]: row for row in rows_of(out)}, out


def main():
    # 1. the repository's ci.yml
    wf = yaml.safe_load((ROOT / ".github" / "workflows" / "ci.yml").read_text())
    check(run_steps.unassigned(wf) == [],
          f"ci.yml steps with no lane (give each one in run_steps.LANES): {run_steps.unassigned(wf)}")
    os.environ["CI_LOCAL_ROUTECHECK_DECISION"], os.environ["CI_LOCAL_ROUTECHECK_WHY"] = "run", "test"
    # the Lean lanes (lead, 2026-11-20): skip makes both Test files phases and the kernel examples
    # skip rows (their lanes kept), and nothing else; run plans them as commands; any other
    # decision, or none, is refused
    os.environ["CI_LOCAL_LEAN_DECISION"], os.environ["CI_LOCAL_LEAN_WHY"] = "skip", "lean test"
    skipped = {n for n, s, _ in run_steps.plan(wf) if isinstance(s, tuple) and s[0] == "skip"}
    want = {"Test files (parallel phase)", "Test files (timed phase)", run_steps.KERNEL_NAME,
            run_steps.M3TIME_NAME}
    check(skipped == want, f"CI_LOCAL_LEAN_DECISION=skip skips {sorted(skipped)}, not {sorted(want)}")
    check(all(s == ("skip", "lean test") for n, s, _ in run_steps.plan(wf) if n in want),
          "the Lean lanes' skip rows do not carry CI_LOCAL_LEAN_WHY")
    for bad in ("sometimes", None):
        if bad is None:
            del os.environ["CI_LOCAL_LEAN_DECISION"]
        else:
            os.environ["CI_LOCAL_LEAN_DECISION"] = bad
        try:
            run_steps.plan(wf)
            fails.append(f"plan accepted CI_LOCAL_LEAN_DECISION={bad!r}")
        except SystemExit:
            pass
    os.environ["CI_LOCAL_LEAN_DECISION"] = "run"
    plan = run_steps.plan(wf)
    check(not any(isinstance(s, tuple) for n, s, _ in plan if n in want),
          "CI_LOCAL_LEAN_DECISION=run still skips a Lean lane")
    lanes = {name: lane for name, _, lane in plan}
    cmds = {name: script for name, script, _ in plan}
    check(lanes.get("Test files (parallel phase)") == "L1" and lanes.get("Test files (timed phase)") == "S3",
          f"Test files phases: {lanes.get('Test files (parallel phase)')}, {lanes.get('Test files (timed phase)')}")
    par, tim = cmds.get("Test files (parallel phase)", ""), cmds.get("Test files (timed phase)", "")
    check(par.endswith("--phase parallel") and "run_tests.parallel.tsv" in par and "run_tests.tsv" not in par,
          f"parallel phase command: {par}")
    check(tim.endswith("--phase timed") and "run_tests.timed.tsv" in tim, f"timed phase command: {tim}")
    check("Test files" not in lanes, "the unsplit Test files step is still planned")
    for n in ("Array-based elimination timing (P10a.1; closure-based control must time out)",
              "Gate lock self-test (load-sensitive scripts wait for a running local gate)",
              "Test runner self-test (scripts/run_tests.py, which runs the next step)",
              "Harness self-test (process-group cleanup)",
              "Array timing self-test (a memory kill of the closure control must fail)"):
        check(lanes.get(n) == "S3", f"timing-sensitive step not in S3: {n} ({lanes.get(n)})")
    check(lanes.get(run_steps.KERNEL_NAME) == "L3", "kernel examples not in L3")
    check(lanes.get(run_steps.ROUTECHECK_NAME) == "L5", "routecheck not in L5")
    # ADR 0060's timing guard (2026-12-07): timing-sensitive, so S3, and planned last (after the timed phase)
    check(lanes.get(run_steps.M3TIME_NAME) == "S3", "the M3 timing guard not in S3")
    check([n for n, _, ln in plan if ln == "S3"][-1:] == [run_steps.M3TIME_NAME],
          "the M3 timing guard is not S3's last step")
    check(f"timeout --kill-after=60 {run_steps.M3TIME_SECS} bash {run_steps.M3TIME_SCRIPT}" in
          cmds.get(run_steps.M3TIME_NAME, ""), f"M3 timing guard command: {cmds.get(run_steps.M3TIME_NAME)}")
    check((ROOT / run_steps.M3TIME_SCRIPT).is_file(), f"{run_steps.M3TIME_SCRIPT} missing")
    check(lanes.get("Build with Mathlib cache") == "S1-build", "the build is not S1's last step")
    for bad in ("python3 scripts/run_tests.py --log a/run_tests.tsv\necho more",
                "echo no runner --log run_tests.tsv",
                "python3 scripts/run_tests.py --log run_tests.tsv --log run_tests.tsv",
                "python3 scripts/run_tests.py --phase timed --log run_tests.tsv"):
        try:
            run_steps.split_test_files(bad)
            fails.append(f"split_test_files accepted {bad!r}")
        except SystemExit:
            pass
    wf2 = {"jobs": {"build": {"steps": wf["jobs"]["build"]["steps"] + [{"name": "New step", "run": "true"}]}}}
    check(run_steps.unassigned(wf2) == ["New step"], "a new ci.yml step is not reported as unassigned")

    work = Path(tempfile.mkdtemp(prefix="test_run_steps-", dir=Path.home() / "scratch"))
    cwd = os.getcwd()
    os.chdir(work)
    try:
        # 2. the scheduler: all pass
        # the timing window (lead, 2026-12-17): absent during the build, present when S2 starts
        # T1's build manifest (2026-12-18): written after the build stage, it lists the build's files and not
        # files a later step builds (here l3 adds one under .lake/build during S2)
        steps = [("s1", "true", "S1"), ("build", f'sleep 0.2; test ! -e "{work}/pass/timing_window"; '
                                                 'mkdir -p .lake/build/lib && echo b >.lake/build/lib/BuildStep.olean', "S1-build"),
                 ("l1", f'test -e "{work}/pass/timing_window" && sleep 1.5', "L1"), ("l2", "sleep 1.5", "L2"),
                 ("l3", "echo late >.lake/build/lib/LaterStep.olean", "L3"),
                 ("l4a", "true", "L4"), ("l4b", "true", "L4"), ("l5", "true", "L5"),
                 ("s3a", "true", "S3"), ("s3b", "true", "S3")]
        failed, rows, out = go(work, "pass", steps)
        st = {k: float(v[6]) for k, v in rows.items()}
        en = {k: float(v[7]) for k, v in rows.items()}
        check(not failed and all(v[2] == "passed" for v in rows.values()),
              f"all-pass run: {[(k, v[2]) for k, v in rows.items()]}")
        mf = (Path(out) / "build_manifest.txt").read_text().split() if (Path(out) / "build_manifest.txt").exists() else None
        check(mf is not None and "lib/BuildStep.olean" in mf and "lib/LaterStep.olean" not in mf,
              f"build manifest: the build stage's file listed, a later step's not ({mf})")
        shutil.rmtree(".lake", ignore_errors=True)  # later cases build their own .lake/build
        check(all(len(v) == 8 for v in rows.values()), "rows without 8 columns")
        check([r[1] for r in rows_of(out)] == [s[0] for s in steps], "rows not in plan order")
        check(st["l1"] >= en["build"] - 0.05 and st["l2"] >= en["build"] - 0.05, "S2 started before the build ended")
        check(abs(st["l1"] - st["l2"]) < 0.5, f"L1 and L2 not concurrent: {st['l1']:.2f} vs {st['l2']:.2f}")
        check(st["l5"] >= en["l1"] - 0.05, f"L5 started ({st['l5']:.2f}) before L1 ended ({en['l1']:.2f})")
        check(min(st["s3a"], st["s3b"]) >= max(en[k] for k in ("l1", "l2", "l3", "l4b", "l5")) - 0.05,
              "S3 started before S2 ended")
        check(en["l2"] - st["l1"] < 2.6, f"S2 took {en['l2'] - st['l1']:.1f} s (lanes not concurrent?)")
        # a lane that outlasts L1 (and L5): S3 still waits for it
        steps = [("l1", "sleep 0.2", "L1"), ("l3", "sleep 1.5", "L3"), ("l5", "true", "L5"),
                 ("s3", "true", "S3")]
        failed, rows, _ = go(work, "long-lane", steps)
        check(not failed and "l3" in rows and "s3" in rows
              and float(rows["s3"][6]) >= float(rows["l3"][7]) - 0.05,
              f"S3 did not wait for the longest lane: {sorted((k, v[6:8]) for k, v in rows.items())}")

        # 3. a failing L2 step
        steps = [("s1", "true", "S1"), ("l1", "sleep 1", "L1"), ("l1b", "true", "L1"),
                 ("l2a", "exit 1", "L2"), ("l2b", "true", "L2"), ("l5", "true", "L5"), ("s3", "true", "S3")]
        failed, rows, _ = go(work, "l2fail", steps)
        want = {"s1": "passed", "l1": "passed", "l1b": "passed", "l2a": "FAILED", "l2b": "skipped",
                "l5": "skipped", "s3": "skipped"}
        check(failed and {k: v[2] for k, v in rows.items()} == want,
              f"failing L2 step: {[(k, v[2]) for k, v in rows.items()]}, expected {want}")

        # 4. a failing S1 step
        steps = [("s1", "exit 1", "S1"), ("build", "true", "S1-build"), ("l1", "true", "L1"),
                 ("s3", "true", "S3")]
        failed, rows, out = go(work, "s1fail", steps)
        check(failed and [rows[k][2] for k in ("s1", "build", "l1", "s3")] ==
              ["FAILED", "skipped", "skipped", "skipped"],
              f"failing S1 step: {[(k, v[2]) for k, v in rows.items()]}")
        check(not (Path(out) / "timing_window").exists(), "a failed S1 still opened the timing window")

        # 5. a step forging steps.tsv, then failing
        forge = ('printf "n\\tname\\tstatus\\trc\\tsecs\\tlane\\tstart\\tend\\n1\\tf\\tpassed\\t0\\t0\\tL1\\t0\\t0\\n" '
                 '> "$OUT/steps.tsv"; exit 1')
        os.environ["OUT"] = str(work / "forge")
        failed, rows, _ = go(work, "forge", [("f", forge, "L1")])
        check(failed and rows["f"][2] == "FAILED", "a step's forged steps.tsv changed the result")

        # 6. the build directory
        lib = Path(run_steps.BUILD_LIB)
        lib.mkdir(parents=True)
        a, b = lib / "A.olean", lib / "B.olean"
        a.write_text("aaaa")
        b.write_text("bbbb")
        s0 = run_steps.snapshot(run_steps.BUILD_LIB)
        os.utime(a, ns=(1, 1))
        b.unlink()
        (lib / "New.olean").write_text("n")
        ch = run_steps.changed_files(s0, run_steps.snapshot(run_steps.BUILD_LIB))
        check(ch == sorted([str(a), str(b)]), f"changed_files: {ch}")
        b.write_text("bbbb")
        # forgery: same size, only the mtime moves (touch -d), during S2, from L4 while L5 runs
        steps = [("l1", "true", "L1"), ("l4", f"sleep 0.3; touch -d '2001-01-01' {b}", "L4"),
                 ("rc", "sleep 1", "L5"), ("s3", "true", "S3")]
        failed, rows, out = go(work, "builddir", steps)
        log = (out / "steps" / "03.log").read_text()
        check(failed and rows["rc"][2] == "FAILED" and rows["rc"][3] == "3" and str(b) in log
              and rows["s3"][2] == "skipped",
              f"build file rewritten during S2: routecheck {rows['rc'][2:4]}, s3 {rows['s3'][2]}; log: {log[-300:]}")
        steps = [("l1", "true", "L1"), ("rc", f"sleep 0.2; echo x > {lib}/Added.olean", "L5")]
        failed, rows, out = go(work, "builddir-add", steps)
        check(not failed and rows["rc"][2] == "passed"
              and "0 changed or removed" in (out / "steps" / "02.log").read_text(),
              f"a new build file failed the routecheck row: {rows['rc'][2:4]}")
        steps = [("l1", "true", "L1"), ("rc", ("skip", "why"), "L5"), ("l4", f"touch {a}", "L4")]
        failed, rows, _ = go(work, "builddir-skip", steps)
        check(not failed and rows["rc"][2].startswith("skipped (no relevant change"),
              "the build directory is checked when routecheck is skipped")

        # 7. merge_test_logs
        m = work / "merge"
        m.mkdir()
        hdr = "file\tphase\tstatus\trc\tsecs\tpeak_rss_mb\n"
        (m / "run_tests.parallel.tsv").write_text(hdr + "A\tparallel\tok\t0\t5.0\t1\n")
        (m / "run_tests.timed.tsv").write_text(hdr + "B\ttimed\tok\t0\t9.0\t1\n")
        run_steps.merge_test_logs(m)
        got = (m / "run_tests.tsv").read_text()
        check(got == hdr + "B\ttimed\tok\t0\t9.0\t1\nA\tparallel\tok\t0\t5.0\t1\n", f"merge_test_logs: {got!r}")
    finally:
        os.chdir(cwd)
    # live progress lines (lead, 2026-12-16): a step's `progress: ` lines reach stdout while it runs, before its
    # output block; other lines (including one that only contains "progress:") do not
    import io
    class Clock(io.StringIO):
        def __init__(self):
            super().__init__(); self.at = []
        def write(self, t):
            self.at.append((time.monotonic(), t)); return super().write(t)
    pd = work / "progress"
    (pd / "steps").mkdir(parents=True)
    r = run_steps.Runner(pd, [], echo=True)
    saved, sys.stdout = sys.stdout, Clock()
    try:
        r.run(1, "progress step", "echo 'progress: one'; echo 'noise'; echo 'x progress: not me'; sleep 3; "
                                  "echo 'progress: two'", "L2")
        cap = sys.stdout
    finally:
        sys.stdout = saved
    t_one = [t for t, x in cap.at if x == "== [1] progress: one\n"]
    t_block = [t for t, x in cap.at if ": output\n" in x]
    check(len(t_one) == 1 and len(t_block) == 1 and t_block[0] - t_one[0] > 2,
          f"progress: 'one' not echoed live before the block: {cap.at!r}")
    check(any(x == "== [1] progress: two\n" for _, x in cap.at), "progress: the last line 'two' not echoed")
    check(not any(x.startswith("== [1] noise") or x.startswith("== [1] x progress") for _, x in cap.at),
          f"progress: a non-progress line echoed: {cap.at!r}")
    os.environ["CI_LOCAL_LEAN_DECISION"], os.environ["CI_LOCAL_LEAN_WHY"] = "run", "progress test"
    wf = yaml.safe_load((ROOT / ".github" / "workflows" / "ci.yml").read_text())
    kern = [sc for name, sc, _ in run_steps.plan(wf) if name == run_steps.KERNEL_NAME]
    check(len(kern) == 1 and isinstance(kern[0], str) and "run_tests.py --only Test/Kernel/*.lean" in kern[0]
          and "--progress" in kern[0], f"the kernel step does not run run_tests.py with --progress: {kern!r}")
    # T2 (lead, 2026-12-17): two kernel files at a time, the TIMED ones in the parallel pool
    check(len(kern) == 1 and "--jobs 2 --timed-in-parallel" in kern[0],
          f"the kernel step does not run two files at a time (T2): {kern!r}")

    if fails:
        print("run_steps self-test FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"kept {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print("run_steps self-test passed (ci.yml plan: every step has a lane, Test files split, the M3 timing guard S3's last, S3 and "
          "L3/L5 assignments, 4 unsplittable commands refused, a new step reported; the Lean "
          "lanes: skip skips exactly the 2 Test files phases and the kernel examples, run none, "
          "a bad or missing decision refused; scheduler: "
          "all-pass ordering and concurrency, a failing L2 step, a failing S1 step, a forged "
          "steps.tsv; live progress lines (echoed while the step runs, others not); build directory: changed_files, a rewrite during S2 fails routecheck, an "
          "added file does not, skipped routecheck not checked; merge_test_logs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
