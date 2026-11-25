"""T1's data-driven watch list (ADR 0057 amendment D, D-7; signed off by the lead, 2026-11-24).

Usage: python3 scripts/t1_watch.py [RECORD_DIR] [--frac F] [--runs RUNS_DIR] [--last N]

Reads the most recent **passed** run of `main` among the gate records in RECORD_DIR (default
notes/ci-runs; newest by the run's `Started` line) and prints every Test file whose row in that run's
test-headroom table (scripts/ci_local/headroom.py) has a ratio over F (default 0.7), or did not pass.
T1 watches these beside its hand-picked files.

Errors (exit 2), never an empty list: no passed run; the newest passed run has no headroom table,
or its table says `missing`. A table that says `skipped` (the Lean lanes did not run) is passed over
for the next older passed run. A `Busy: yes` run is read (its times are upper bounds) and named.
Exit 0 otherwise.

**Run directories (amendment D review M-3, the lead 2026-11-24).** A failed gate pushes nothing to
`main`, so its record never reaches RECORD_DIR, and a timeout would not be seen. So the list also
reads, among the gate run directories in RUNS_DIR (default ~/scratch/ci-local/runs; newest first by
the stamp in the directory name, `<sha12>-<YYYYMMDDTHHMMSSZ>`), **the N newest that have per-file times**
(N = 3), whatever their outcome, from their `out/run_tests.tsv` and `out/kernel_examples.tsv`, with
scripts/ci_local/headroom.py's reading; so it can reach past newer directories without times. Each
run directory's busy state (scripts/ci_local/busy_report.awk on its `out/host.tsv`) is named. A run
directory's source checkout is removed after its gate, so **their ratios are against this
checkout's `run_tests.py` limits** (named in the output): after a limit change an old row's ratio can
be off; a row that did not pass is watched by its status whatever its ratio. A run directory without per-file times (a gate stopped before
the tests) is skipped and named. RUNS_DIR missing: named, and the record alone is used.
"""

import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "ci_local"))
import headroom  # noqa: E402

STAMP = re.compile(r"-(\d{8}T\d{6}Z)$")

RUN = re.compile(r"^## Run (\S+): (\w+)", re.M)


def record_runs(text):
    """(started, status, body) for each run section of one record file."""
    ms = list(RUN.finditer(text))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        yield m.group(1), m.group(2), text[m.start():end]


def table(body):
    """('ok'|'skipped'|'missing'|None, rows) of a run's headroom section."""
    m = re.search(r"<!-- headroom: (\w+) -->", body)
    if not m:
        return None, []
    rows = []
    for line in body[m.end():].splitlines():
        r = re.match(r"\| `([^`]+)` \| (\S+) \| ([\d.]+) \| (\S+) \| ([\d.]*) \|", line)
        if r:
            rows.append((r.group(1), r.group(2), float(r.group(3)), r.group(4),
                         float(r.group(5)) if r.group(5) else None))
        elif line.startswith("#"):
            break
    return m.group(1), rows


def opt(args, name, default):
    if name in args:
        i = args.index(name)
        v = args[i + 1]
        del args[i:i + 2]
        return v
    return default


def busy_of(out):
    """The run's busy state, as its record would say (busy_report.awk on out/host.tsv)."""
    host = out / "host.tsv"
    awk = Path(__file__).resolve().parent / "ci_local" / "busy_report.awk"
    if not host.is_file():
        return "unknown (no host.tsv)"
    try:
        r = subprocess.run(["awk", "-F\t", "-v", f"nproc={os.cpu_count()}", "-f", str(awk), str(host)],
                           capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        return f"unknown ({e})"
    return r.stdout.strip().split(":")[0] if r.returncode == 0 and r.stdout.strip() else "unknown"


def from_runs(runs, last, frac):
    """(lines, watched) from the `last` newest run directories with per-file times."""
    lines, watched = [], []
    if not runs.is_dir():
        return [f"t1_watch: no run directories at {runs} (the record alone is used)"], []
    dirs = sorted((d for d in runs.iterdir() if STAMP.search(d.name)),
                  key=lambda d: STAMP.search(d.name).group(1), reverse=True)
    limit = headroom.limits(Path(__file__).resolve().parent.parent)
    taken = 0
    for d in dirs:
        if taken == last:
            break
        out = d / "out"
        state, paths = headroom.tsvs(out)
        if state == "missing":
            lines.append(f"t1_watch: run {d.name}: no per-file times (skipped)")
            continue
        taken += 1
        lines.append(f"t1_watch: run {d.name} ({state}: {', '.join(p.name for p in paths)}; "
                     f"Busy: {busy_of(out)}; ratios against this checkout's run_tests.py limits)")
        for f, secs, lim, ratio, st in headroom.rows(out, limit, paths):
            if st != "ok" or (ratio is not None and ratio > frac):
                watched.append((f, st, secs, lim, ratio, d.name))
    return lines, watched


def main(argv):
    args = list(argv)
    frac = float(opt(args, "--frac", 0.7))
    runs = Path(opt(args, "--runs", os.path.expanduser("~/scratch/ci-local/runs")))
    last = int(opt(args, "--last", 3))
    d = Path(args[0]) if args else Path("notes/ci-runs")
    passed = []
    for f in d.glob("*.md"):
        for started, status, body in record_runs(f.read_text()):
            if status == "passed":
                passed.append((started, f.name, body))
    if not passed:
        print(f"t1_watch: ERROR: no passed run in {d}")
        return 2
    for started, name, body in sorted(passed, reverse=True):
        state, rows = table(body)
        if state == "skipped":
            continue
        # a passed gate has both per-file tables; `partial` there means a lost table, so it is an
        # error like `missing` (review M-2′, the lead 2026-11-24); `partial` is read only from run
        # directories (a gate stopped mid-way)
        if state != "ok":
            print(f"t1_watch: ERROR: the newest passed run ({name}, {started}) has "
                  f"{'no headroom table' if state is None else f'per-file times {state}'}")
            return 2
        busy = re.search(r"^- Busy: (yes|no)", body, re.M)
        print(f"t1_watch: {name}, run {started}" +
              (" (Busy: yes; times are upper bounds)" if busy and busy.group(1) == "yes" else ""))
        watched = [r for r in rows if r[1] != "ok" or (r[4] is not None and r[4] > frac)]
        rlines, rwatched = from_runs(runs, last, frac)
        for line in rlines:
            print(line)
        seen = set()
        for f, st, secs, lim, ratio in watched:
            seen.add(f)
            print(f"watch {f} {st} {secs:.1f} {lim} {'' if ratio is None else f'{ratio:.3f}'} (record)")
        for f, st, secs, lim, ratio, run in rwatched:
            print(f"watch {f} {st} {secs:.1f} {lim} {'' if ratio is None else f'{ratio:.3f}'} (run {run})")
            seen.add(f)
        print(f"t1_watch: {len(seen)} file(s) over {frac:.0%} of their limit or not passed")
        return 0
    print(f"t1_watch: ERROR: every passed run in {d} skipped the Lean lanes")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
