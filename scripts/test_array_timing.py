"""Self-test of scripts/array_timing.py (run: python3 scripts/test_array_timing.py).

Negative controls: the closure control must pass only on a timeout, so a run in
which it is killed for memory instead must fail.
1. `--closure-rss-mb 1000` (its measured peak is about 4.1 GB): killed for memory
   (status "memory"); array_timing.py must exit 1 and name the kill.
2. `--sys-reserve-mb` larger than MemTotal: every run is killed with status
   "system-memory"; array_timing.py must exit 1.
The positive control is the suite's own `array timing` step (exit 0).
"""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(*args):
    r = subprocess.run([sys.executable, str(HERE / "array_timing.py"), *args],
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    fail = 0
    rc, out = run("--closure-rss-mb", "1000")
    if rc == 0 or "killed (memory), not timed out" not in out:
        print(f"FAIL memory-kill control: rc={rc}\n{out}")
        fail = 1
    else:
        print("ok   memory-kill of the closure control is a failure (exit 1)")
    rc, out = run("--sys-reserve-mb", str(10 ** 9))
    if rc == 0 or "status=system-memory" not in out:
        print(f"FAIL system-memory control: rc={rc}\n{out}")
        fail = 1
    else:
        print("ok   system-memory kill is a failure (exit 1)")
    if fail:
        sys.exit(1)
    print("array_timing.py self-test passed (2 negative controls)")


if __name__ == "__main__":
    main()
