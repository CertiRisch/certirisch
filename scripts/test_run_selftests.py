#!/usr/bin/env python3
"""Self-test of scripts/run_selftests.py's per-script limits (LIMITS; lead, 2026-11-29) and its early warning
(over 75% of the limit, statement scripts only; lead, 2026-12-17).

Stub scripts that sleep 3 s, run with --limit 1: one named test_k0_wrappers.py (LIMITS gives it 1,200 s)
must pass; one with another name must time out (the global limit still applies to it); `limit_for` reads
the table by file name and falls back to --limit. Run from the repository root.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_selftests  # noqa: E402

# The nested runs must not write into the enclosing local-CI run's $CI_LOCAL_OUT: there they replaced the
# step's own decision table, and the gate stopped with ERROR (record de250639, 2026-11-29).
ENV = {k: v for k, v in os.environ.items() if k != "CI_LOCAL_OUT"}

STUB = "import time\ntime.sleep(3)\nprint('slept')\n"
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok &= cond


check(run_selftests.limit_for("scripts/test_k0_wrappers.py", 900) == 1200, "limit_for: the override by file name")
check(run_selftests.limit_for("/x/y/test_k0_wrappers.py", 900) == 1200, "limit_for: any directory")
check(run_selftests.limit_for("scripts/test_k0g5_wrappers.py", 900) == 900, "limit_for: other scripts keep --limit")
check(run_selftests.limit_for("scripts/test_s2b_statements.py", 900) == 2400, "limit_for: test_s2b_statements.py's override (2026-12-03; 2,400 s since 2026-12-08)")
check(run_selftests.limit_for("scripts/test_s2_statements.py", 900) == 900, "limit_for: a near name keeps --limit")
check(run_selftests.limit_for("scripts/test_pregate_t8.sh", 900) == 1500, "limit_for: test_pregate_t8.sh's override (T3, 2026-12-18)")
check(run_selftests.limit_for("scripts/test_adr55_statements.py", 900) == 1200, "limit_for: test_adr55_statements.py's override (T3, 2026-12-18)")
check(run_selftests.limit_for("scripts/test_adr56_statements.py", 900) == 900, "limit_for: its neighbour keeps --limit (control)")

with tempfile.TemporaryDirectory() as d:
    over = Path(d) / "test_k0_wrappers.py"
    other = Path(d) / "test_other_selftest.py"
    over.write_text(STUB)
    other.write_text(STUB)
    r = subprocess.run([sys.executable, str(HERE / "run_selftests.py"), "--limit", "1", str(over)],
                       capture_output=True, text=True, env=ENV)
    check(r.returncode == 0 and "passed" in r.stdout, f"the overridden script runs past --limit 1 (exit {r.returncode})")
    r = subprocess.run([sys.executable, str(HERE / "run_selftests.py"), "--limit", "1", str(other)],
                       capture_output=True, text=True, env=ENV)
    check(r.returncode != 0 and "timeout" in r.stdout, f"another script still times out at --limit 1 (exit {r.returncode})")

# The early warning (lead, 2026-12-17): a statement script over 75% of its limit warns, and still passes; one under
# it does not; a script that is not a statement check does not, however long it takes.
check(run_selftests.near_limit("scripts/test_x_statements.py", 0.8, 1), "near_limit: a statement script at 80%")
check(not run_selftests.near_limit("scripts/test_x_statements.py", 0.7, 1), "near_limit: not at 70%")
check(not run_selftests.near_limit("scripts/test_other_selftest.py", 0.8, 1), "near_limit: not for other scripts")
with tempfile.TemporaryDirectory() as d:
    slow = Path(d) / "test_zz_statements.py"
    fast = Path(d) / "test_zy_statements.py"
    plain = Path(d) / "test_zz_selftest.py"
    slow.write_text("import time\ntime.sleep(1.6)\nprint('done')\n")
    fast.write_text("print('done')\n")
    plain.write_text("import time\ntime.sleep(1.6)\nprint('done')\n")
    for f, want in ((slow, True), (fast, False), (plain, False)):
        r = subprocess.run([sys.executable, str(HERE / "run_selftests.py"), "--limit", "2", str(f)],
                           capture_output=True, text=True, env=ENV)
        check(r.returncode == 0 and ("WARNING" in r.stdout) == want,
              f"{f.name}: passes, {'warns' if want else 'no warning'} at --limit 2 (exit {r.returncode})")

# T3, the start order (lead, 2026-12-18): longest first by an earlier run's times; scripts with no passed time
# first, in the order given; no times file (or an unreadable one) = the order given; the output keeps the order
# given. Negative controls: the file's times reversed reverse the order (it is read, not ignored); a run without
# the variable starts in the given order.
with tempfile.TemporaryDirectory() as d:
    tt = Path(d) / "times.tsv"
    tt.write_text("script\tstatus\trc\tsecs\tlast\tlog\n"
                  "b.py\tpassed\t0\t100\tx\ty\nc.py\tpassed\t0\t300\tx\ty\nd.py\tskipped (no relevant change)\t\t0.0\tx\ty\n"
                  "e.py\tFAILED\t1\t500\tx\ty\n")
    so = run_selftests.start_order
    check(so(["a.py", "b.py", "c.py", "d.py", "e.py"], str(tt)) == ["a.py", "d.py", "e.py", "c.py", "b.py"],
          "start_order: no passed time first (new, skipped, failed) in the given order, then longest first")
    check(so(["scripts/b.py", "scripts/c.py"], str(tt)) == ["scripts/c.py", "scripts/b.py"], "start_order: by file name")
    check(so(["b.py", "c.py"], None) == ["b.py", "c.py"], "start_order: no file: the order given")
    check(so(["b.py", "c.py"], str(Path(d) / "missing.tsv")) == ["b.py", "c.py"], "start_order: unreadable file: the order given")
    tt2 = Path(d) / "rev.tsv"
    tt2.write_text("script\tstatus\trc\tsecs\tlast\tlog\nb.py\tpassed\t0\t300\tx\ty\nc.py\tpassed\t0\t100\tx\ty\n")
    check(so(["b.py", "c.py"], str(tt2)) == ["b.py", "c.py"], "start_order: the times reversed reverse the order (control)")
    # a real run, one job at a time: the stubs log their start; the output stays in the order given
    log = Path(d) / "started"
    names = ["test_p1_selftest.py", "test_p2_selftest.py", "test_p3_selftest.py"]
    for n in names:
        (Path(d) / n).write_text(f"open({str(log)!r}, 'a').write({n!r} + '\\n')\nprint('ran')\n")
    (Path(d) / "t.tsv").write_text("script\tstatus\trc\tsecs\tlast\tlog\n"
                                   "test_p1_selftest.py\tpassed\t0\t10\tx\ty\ntest_p3_selftest.py\tpassed\t0\t90\tx\ty\n")
    for env_times, want in ((str(Path(d) / "t.tsv"), ["test_p2_selftest.py", "test_p3_selftest.py", "test_p1_selftest.py"]),
                            (None, names)):
        log.write_text("")
        env = dict(ENV)
        env.pop("RISCH_SELFTEST_TIMES", None)
        if env_times:
            env["RISCH_SELFTEST_TIMES"] = env_times
        r = subprocess.run([sys.executable, str(HERE / "run_selftests.py"), "--jobs", "1", *[str(Path(d) / n) for n in names]],
                           capture_output=True, text=True, env=env)
        got = log.read_text().split()
        headers = [l.split("/")[-1].split(":")[0] for l in r.stdout.splitlines() if l.startswith("===== ")]
        check(r.returncode == 0 and got == want and headers == names,
              f"run, {'with' if env_times else 'without'} a times file: started {got}, output in the order given (exit {r.returncode})")

outer = os.environ.get("CI_LOCAL_OUT")
if outer:
    dec = Path(outer) / "selftests_decisions.tsv"
    check(not dec.exists() or "test_other_selftest.py" not in dec.read_text(),
          "the enclosing run's decision table is untouched by the nested runs")

print("test_run_selftests: all cases ok" if ok else "test_run_selftests: FAILURE")
sys.exit(0 if ok else 1)
