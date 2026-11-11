"""Run trust-base self-tests a few at a time: the `ci.yml` step "Statement-check controls" (lead,
2026-11-11).

    python3 scripts/run_selftests.py [--jobs N] [--limit SECS] SCRIPT...

Each SCRIPT (`*.py` with python3, else executed directly) runs with its output captured in its own
log. At most N run at once (default 4). After the first failure no further script is started (the
running ones finish), and the step fails: exit 1 if any script failed or was not run. A script
over SECS (default 900) is killed and counts as failed.

Every script's full output is printed afterwards, in the order given, each under a header, so the
step log keeps each test's output whole rather than interleaved. Under local CI ($CI_LOCAL_OUT
set) each output is also kept as $CI_LOCAL_OUT/selftests/<script>.log, and a table
$CI_LOCAL_OUT/selftests.tsv (script, status, exit code, seconds, last output line, log) is written,
which scripts/ci_local.sh copies into the record. Statuses: passed, FAILED, timeout, not run.
"""

import argparse
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=float, default=900)
    ap.add_argument("scripts", nargs="+")
    a = ap.parse_args()
    for s in a.scripts:
        if not Path(s).is_file():
            print(f"run_selftests: {s} does not exist", file=sys.stderr)
            sys.exit(1)
    out_dir = Path(os.environ["CI_LOCAL_OUT"]) / "selftests" if os.environ.get("CI_LOCAL_OUT") else None
    if out_dir:
        out_dir.mkdir(parents=True, exist_ok=True)
    res = {s: ("not run", "", 0.0, "") for s in a.scripts}
    lock = threading.Lock()
    failed = threading.Event()
    pending = list(a.scripts)

    def worker():
        while True:
            with lock:
                if failed.is_set() or not pending:
                    return
                s = pending.pop(0)
            cmd = ["python3", s] if s.endswith(".py") else [s]
            t0 = time.monotonic()
            # its own process group, so a timeout also kills the `lake env lean` children
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                 errors="replace", start_new_session=True)
            try:
                out, _ = p.communicate(timeout=a.limit)
                status, rc = ("passed" if p.returncode == 0 else "FAILED"), p.returncode
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                out, _ = p.communicate()
                status, rc = "timeout", ""
            secs = time.monotonic() - t0
            with lock:
                res[s] = (status, rc, secs, out)
                if status != "passed":
                    failed.set()
            print(f"run_selftests: {s}: {status} ({secs:.1f} s)", flush=True)

    threads = [threading.Thread(target=worker) for _ in range(max(1, a.jobs))]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    rows = []
    for s in a.scripts:
        status, rc, secs, out = res[s]
        name = Path(s).name
        print(f"\n===== {s}: {status} (exit {rc}, {secs:.1f} s) =====", flush=True)
        sys.stdout.write(out if out.endswith("\n") or not out else out + "\n")
        last = next((l.strip() for l in reversed(out.splitlines()) if l.strip()), "")
        log = ""
        if out_dir:
            log = str(out_dir / f"{name}.log")
            Path(log).write_text(out)
        rows.append(f"{name}\t{status}\t{rc}\t{secs:.1f}\t{last.replace(chr(9), ' ')[:200]}\t{log}\n")
    if out_dir:
        (out_dir.parent / "selftests.tsv").write_text(
            "script\tstatus\trc\tsecs\tlast line\tlog\n" + "".join(rows))
    bad = [s for s in a.scripts if res[s][0] != "passed"]
    print(f"\nrun_selftests: {len(a.scripts) - len(bad)} of {len(a.scripts)} passed"
          + (f"; not passed: {', '.join(bad)}" if bad else ""), flush=True)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
