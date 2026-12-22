"""Run trust-base self-tests a few at a time: the `ci.yml` step "Trust-base self-tests" (lead,
2026-11-11).

    python3 scripts/run_selftests.py [--jobs N] [--limit SECS] SCRIPT...

Each SCRIPT (`*.py` with python3, else executed directly) runs with its output captured in its own
log. At most N run at once (default 4). After the first failure no further script is started (the
running ones finish), and the step fails: exit 1 if any script failed or was not run. A script
over SECS (default 900) is killed and counts as failed. A script in LIMITS gets its own limit instead
(`LIMITS`, by file name; lead, 2026-11-29: `test_k0_wrappers.py`, whose 22 compiles of the wrapper check
timed out at 900 s in two gates under the step's other self-tests; ~4× its 270-285 s solo time;
lead, 2026-12-03: `test_s2b_statements.py`, whose sequential compiles timed out at 900 s in two gates;
1,200 s, ~4× its 295 s solo time at 2 compiles at a time; lead, 2026-12-08: raised to 2,400 s after
gate 106a242a timed it out at 1,213 s, ~2.3× its 1,053 s solo time at 152 negative controls). Self-test:
scripts/test_run_selftests.py.

**Early warning** (lead, 2026-12-17, ADR 0069 §29.13): a statement script (`test_*_statements.py`) that passes but
takes more than WARN_FRAC (75%) of its limit gets a `WARNING` line in the step log, and `WARNING (… % of the … s
limit)` before its last output line in selftests.tsv (so in the record). It still counts as passed: the warning
is for splitting the check before the limit is reached, as test_adr69_statements.py had to be.

**Start order** (T3; lead, 2026-12-18): with RISCH_SELFTEST_TIMES naming a `selftests.tsv` of an earlier run
(scripts/ci_local.sh passes the previous passed gate's, kept with its seed), the scripts start longest first:
first every script with no passed time there (in the order given: it may be new and long, or was skipped
last time), then the others by that time, descending. Without the file, or if it cannot be read, the order
given. Only the start order changes: the output below stays in the order given.

Every script's full output is printed afterwards, in the order given, each under a header, so the
step log keeps each test's output whole rather than interleaved. Under local CI ($CI_LOCAL_OUT
set) each output is also kept as $CI_LOCAL_OUT/selftests/<script>.log, and a table
$CI_LOCAL_OUT/selftests.tsv (script, status, exit code, seconds, last output line, log) is written,
which scripts/ci_local.sh copies into the record. Statuses: passed, FAILED, timeout, not run, and
`skipped (no relevant change; ...)`.

The statement checks' path rule (lead, 2026-11-20): a statement script (`test_*_statements.py`) runs
only when one of its inputs changed against the commit's first parent. Its inputs (`inputs_of`):
the script, the scripts/ modules it imports (transitively), every `Test/*.lean` it names, those
files' Lean import closure (from source), INPUT_FILES (the toolchain, the lake files, this runner).
The decision needs the changed files, which only the host knows (the container's clone is depth 1):
scripts/ci_local.sh sets RISCH_STATEMENTS_SCOPE=auto and RISCH_CHANGED_FILES (a file, one path per
line). Any other setting (unset on GitHub; `always`, CI_LOCAL_STATEMENTS=always, for release tags)
runs every script. A statement script naming no Lean file runs. Other scripts always run. The
decisions (script, run|skip, reason) go to $CI_LOCAL_OUT/selftests_decisions.tsv; ci_local.sh
makes the record an ERROR when a script decided to run has no passing row.
"""

import argparse
import os
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Per-script limits, by file name, overriding --limit (lead, 2026-11-29; see the docstring).
# The global per-script limit (--limit's default; scripts/ci_local/near_limit.py reads it too).
DEFAULT_LIMIT = 900
LIMITS = {"test_k0_wrappers.py": 1200,
          # (lead, 2026-12-03) ~4× its 295 s solo time at 2 compiles at a time; (lead, 2026-12-08)
          # 2,400 s, ~2.3× its 1,053 s solo time at 152 negative controls (gate 106a242a: 1,213 s)
          "test_s2b_statements.py": 2400,
          # T3 (lead, 2026-12-18): ~2.5× the solo time, measured alone in the gate image (16 CPUs, warm):
          # test_pregate_t8.sh 580 s solo (gates: median 589 s, worst 749 s, 83% of 900 s on a warm gate,
          # where the host self-tests now overlap the lanes); test_adr55_statements.py 473 s solo (gates:
          # median 537 s, worst 756 s, 84% of 900 s)
          "test_pregate_t8.sh": 1500,
          "test_adr55_statements.py": 1200,
          # (proposed for the lead's sign-off, 2026-12-20) the smallest piece test_adr65_statements.py's split
          # allows (C5b to C6-7b's P3: P2/P3 compare against the C5b/C5c-4 copies): 372 s solo, 397 s and 404 s at
          # --jobs 4 under the lock; x1.89, the gates' worst ratio for test_adr60_statements.py since 2026-12-17
          # (379 s vs 200 s in the same runs), gives ~763 s, 85% of 900 s and 64% of 1,200 s
          "test_adr65c5b_statements.py": 1200}


def limit_for(script, default):
    """The limit in seconds for `script`: its LIMITS entry, else the global --limit."""
    return LIMITS.get(Path(script).name, default)


STATEMENT_SCRIPT = re.compile(r"(^|/)test_\w+_statements\.py$")
WARN_FRAC = 0.75


def near_limit(script, secs, limit):
    """A statement script's run over WARN_FRAC of its limit (the early warning; module docstring)."""
    return bool(STATEMENT_SCRIPT.search(str(script))) and secs > WARN_FRAC * limit
def start_order(scripts, times_path):
    """The order to start `scripts` in (the module docstring's start order): no passed time first, in the
    order given; then the rest longest first. The order given when times_path is unset or unreadable."""
    if not times_path:
        return list(scripts)
    try:
        rows = Path(times_path).read_text(encoding="utf-8").splitlines()
    except OSError:
        return list(scripts)
    times = {}
    for line in rows[1:]:
        f = line.split("\t")
        if len(f) >= 4 and f[1] == "passed":
            try:
                times[f[0]] = float(f[3])
            except ValueError:
                pass
    key = {s: (0, i) if Path(s).name not in times else (1, -times[Path(s).name])
           for i, s in enumerate(scripts)}
    return sorted(scripts, key=lambda s: key[s])


INPUT_FILES = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json",
               "scripts/run_selftests.py")


def lean_closure(root, files):
    """Repository paths of `files` (Lean) and everything they import from this repository."""
    seen, stack = set(), list(files)
    while stack:
        f = stack.pop()
        if f in seen or not (root / f).is_file():
            continue
        seen.add(f)
        for m in re.findall(r"^import\s+(\S+)", (root / f).read_text(errors="replace"), re.M):
            p = m.replace(".", "/") + ".lean"
            if (root / p).is_file():
                stack.append(p)
    return seen


def inputs_of(root, script):
    """(the repository paths a statement script's result depends on, its Lean files): see the
    module docstring."""
    paths, leans, stack = set(), set(), [str(Path(script))]
    while stack:
        s = stack.pop()
        if s in paths or not (root / s).is_file():
            continue
        paths.add(s)
        src = (root / s).read_text(errors="replace")
        leans |= set(re.findall(r"\bTest/[\w/]+\.lean\b", src))
        leans |= {"Test/" + m for m in re.findall(r'"Test"\s*/\s*"([\w/]+\.lean)"', src)}
        for m in re.findall(r"^\s*(?:import|from)\s+(\w+)", src, re.M):
            if (root / "scripts" / f"{m}.py").is_file():
                stack.append(f"scripts/{m}.py")
    leans = {f for f in leans if (root / f).is_file()}
    return paths | lean_closure(root, leans) | {f for f in INPUT_FILES if (root / f).is_file()}, leans


def decide(root, scripts, scope, changed):
    """{script: (run?, reason)}: the statement checks' path rule (module docstring). Scripts are
    repository-relative paths, as ci.yml's step names them."""
    out = {}
    for s in scripts:
        if not STATEMENT_SCRIPT.search(s):
            out[s] = (True, "not a statement script: always runs")
        elif scope != "auto" or changed is None:
            out[s] = (True, f"RISCH_STATEMENTS_SCOPE={scope or '(unset)'}: every script runs")
        else:
            inp, leans = inputs_of(root, s)
            hit = sorted(inp & changed)
            if not leans:
                out[s] = (True, "names no Test/*.lean file: runs")
            elif hit:
                out[s] = (True, f"{len(hit)} of its {len(inp)} inputs changed, e.g. {hit[0]}")
            else:
                out[s] = (False, f"none of its {len(inp)} inputs changed; Lean files {', '.join(sorted(leans))}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=float, default=DEFAULT_LIMIT)
    ap.add_argument("scripts", nargs="+")
    a = ap.parse_args()
    for s in a.scripts:
        if not Path(s).is_file():
            print(f"run_selftests: {s} does not exist", file=sys.stderr)
            sys.exit(1)
    out_dir = Path(os.environ["CI_LOCAL_OUT"]) / "selftests" if os.environ.get("CI_LOCAL_OUT") else None
    if out_dir:
        out_dir.mkdir(parents=True, exist_ok=True)
    scope = os.environ.get("RISCH_STATEMENTS_SCOPE", "")
    cf = os.environ.get("RISCH_CHANGED_FILES")
    changed = set(Path(cf).read_text().split()) if scope == "auto" and cf and Path(cf).is_file() else None
    if scope == "auto" and changed is None:
        print(f"run_selftests: RISCH_STATEMENTS_SCOPE=auto without a readable RISCH_CHANGED_FILES "
              f"({cf!r}): every script runs", flush=True)
    dec = decide(ROOT, a.scripts, scope, changed)
    if out_dir:
        (out_dir.parent / "selftests_decisions.tsv").write_text(
            "script\tdecision\treason\n" + "".join(
                f"{Path(s).name}\t{'run' if r else 'skip'}\t{why}\n" for s, (r, why) in dec.items()))
    for s, (r, why) in dec.items():
        print(f"run_selftests: {s}: {'runs' if r else 'skipped'} ({why})", flush=True)
    res = {s: ("not run", "", 0.0, "") for s in a.scripts}
    for s, (r, why) in dec.items():
        if not r:
            res[s] = (f"skipped (no relevant change; {why})", "", 0.0, "")
    lock = threading.Lock()
    failed = threading.Event()
    pending = start_order([s for s in a.scripts if dec[s][0]], os.environ.get("RISCH_SELFTEST_TIMES"))
    print("run_selftests: start order " + ("(longest first, from " + os.environ["RISCH_SELFTEST_TIMES"] + "): "
          if os.environ.get("RISCH_SELFTEST_TIMES") else "(as given): ") + " ".join(Path(s).name for s in pending),
          flush=True)

    def worker():
        while True:
            with lock:
                if failed.is_set() or not pending:
                    return
                s = pending.pop(0)
            cmd = ["python3", s] if s.endswith(".py") else [s]
            t0 = time.monotonic()
            # its own process group, so a timeout kills the script and what it started
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                 errors="replace", start_new_session=True)
            try:
                out, _ = p.communicate(timeout=limit_for(s, a.limit))
                status, rc = ("passed" if p.returncode == 0 else "FAILED"), p.returncode
            except subprocess.TimeoutExpired:
                # SIGTERM first: a check's capped Lean runs (proclimit.run_lean) are in sessions of
                # their own, outside this group, and proclimit's SIGTERM handler kills them; then
                # SIGKILL for whatever is left of the group
                for sig, grace in ((signal.SIGTERM, 30), (signal.SIGKILL, None)):
                    try:
                        os.killpg(p.pid, sig)
                    except ProcessLookupError:
                        pass
                    try:
                        out, _ = p.communicate(timeout=grace)
                        break
                    except subprocess.TimeoutExpired:
                        continue
                status, rc = "timeout", ""
            secs = time.monotonic() - t0
            with lock:
                res[s] = (status, rc, secs, out)
                if status != "passed":
                    failed.set()
            print(f"run_selftests: {s}: {status} ({secs:.1f} s)", flush=True)
            if status == "passed" and near_limit(s, secs, limit_for(s, a.limit)):
                print(f"run_selftests: WARNING: {s} took {secs:.1f} s, {100 * secs / limit_for(s, a.limit):.0f}% of "
                      f"its {limit_for(s, a.limit):.0f} s limit (over {100 * WARN_FRAC:.0f}%): split it", flush=True)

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
        if status == "passed" and near_limit(s, secs, limit_for(s, a.limit)):
            last = f"WARNING ({100 * secs / limit_for(s, a.limit):.0f}% of the {limit_for(s, a.limit):.0f} s limit) {last}"
        log = ""
        if out_dir:
            log = str(out_dir / f"{name}.log")
            Path(log).write_text(out)
        rows.append(f"{name}\t{status}\t{rc}\t{secs:.1f}\t{last.replace(chr(9), ' ')[:200]}\t{log}\n")
    if out_dir:
        (out_dir.parent / "selftests.tsv").write_text(
            "script\tstatus\trc\tsecs\tlast line\tlog\n" + "".join(rows))
    ran = [s for s in a.scripts if dec[s][0]]
    bad = [s for s in ran if res[s][0] != "passed"]
    print(f"\nrun_selftests: {len(ran) - len(bad)} of {len(ran)} run passed; "
          f"{len(a.scripts) - len(ran)} skipped (no relevant change)"
          + (f"; not passed: {', '.join(bad)}" if bad else ""), flush=True)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
