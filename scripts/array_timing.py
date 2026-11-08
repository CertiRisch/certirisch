"""Timing test for the array-based elimination (ADR 0005 P10a.1).

Run: python3 scripts/array_timing.py [--secs S]

1. `Test/ArrayTiming.lean` (ConstantSystem, kernel and solve on P9's 10-column system over
   `ℚ(x)`, array versions, with correctness `#guard`s) must finish within the bound with exit
   code 0.
2. **Negative control:** `scripts/fixtures/ClosureTiming.lean` (the same system through P6's
   closure-based `constantSystem` and `kernel`) must **not** finish within the same bound: it
   passes only when killed by the time limit. Any other kill (memory) is a failure, since it
   says nothing about the bound. This shows the bound separates the two implementations.

System-memory limit: MemTotal minus `--sys-reserve-mb` (proclimit.default_sys_mb). Self-test:
scripts/test_array_timing.py.

Both run under `scripts/proclimit.py` (whole session killed, no survivors).
"""

import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import proclimit  # noqa: E402


def run(path, secs, sys_mb, rss_mb=None):
    return proclimit.run_limited(["lake", "env", "lean", str(path)], secs, rss_mb, cwd=str(ROOT),
                                 sys_mb=sys_mb, capture=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", type=float, default=30)
    ap.add_argument("--sys-reserve-mb", type=int, default=proclimit.SYS_RESERVE_MB,
                    help="kill a run when used memory exceeds MemTotal minus this")
    ap.add_argument("--closure-rss-mb", type=int, default=None,
                    help="RSS cap for the closure control only (for the self-test: a memory "
                         "kill must be reported as a failure, not as the expected timeout)")
    a = ap.parse_args()
    proclimit.gate_lock("array_timing")  # wait for a running gate (CLAUDE.md rule 12)
    sys_mb = proclimit.default_sys_mb(a.sys_reserve_mb)
    fail = 0
    status, secs, peak, rc, out, err = run(ROOT / "Test" / "ArrayTiming.lean", a.secs, sys_mb)
    print(f"array: status={status} rc={rc} secs={secs:.1f} peak_rss_mb={peak}")
    if status != "ok" or rc != 0 or "error" in out + err:
        print("FAIL: the array-based elimination did not pass within the bound\n" + out + err)
        fail = 1
    status, secs, peak, rc, out, err = run(ROOT / "scripts" / "fixtures" / "ClosureTiming.lean",
                                           a.secs, sys_mb, a.closure_rss_mb)
    print(f"closure control: status={status} rc={rc} secs={secs:.1f} peak_rss_mb={peak}")
    if status == "ok":
        print("FAIL: the closure-based control finished within the bound; the bound does not "
              "separate the implementations")
        fail = 1
    elif status != "timeout":
        # a memory kill says nothing about the time bound
        print(f"FAIL: the closure-based control was killed ({status}), not timed out; "
              "the bound was not tested")
        fail = 1
    if fail:
        sys.exit(1)
    print(f"array timing test passed (bound {a.secs:.0f} s; closure control exceeded it)")


if __name__ == "__main__":
    main()
