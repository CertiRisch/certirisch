#!/usr/bin/env python3
"""Self-test of scripts/run_selftests.py's per-script limits (LIMITS; lead, 2026-11-29).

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

outer = os.environ.get("CI_LOCAL_OUT")
if outer:
    dec = Path(outer) / "selftests_decisions.tsv"
    check(not dec.exists() or "test_other_selftest.py" not in dec.read_text(),
          "the enclosing run's decision table is untouched by the nested runs")

print("test_run_selftests: all cases ok" if ok else "test_run_selftests: FAILURE")
sys.exit(0 if ok else 1)
