"""T1's data-driven watch list (ADR 0057 amendment D, D-7; signed off by the lead, 2026-11-24).

Usage: python3 scripts/t1_watch.py [RECORD_DIR] [--frac F]

Reads the most recent **passed** run of `main` among the gate records in RECORD_DIR (default
notes/ci-runs; newest by the run's `Started` line) and prints every Test file whose row in that run's
test-headroom table (scripts/ci_local/headroom.py) has a ratio over F (default 0.7), or did not pass.
T1 watches these beside its hand-picked files.

Errors (exit 2), never an empty list: no passed run; the newest passed run has no headroom table,
or its table says `missing`. A table that says `skipped` (the Lean lanes did not run) is passed over
for the next older passed run. A `Busy: yes` run is read (its times are upper bounds) and named.
Exit 0 otherwise.
"""

import re
import sys
from pathlib import Path

RUN = re.compile(r"^## Run (\S+): (\w+)", re.M)


def runs(text):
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


def main(argv):
    frac = 0.7
    args = list(argv)
    if "--frac" in args:
        i = args.index("--frac")
        frac = float(args[i + 1])
        del args[i:i + 2]
    d = Path(args[0]) if args else Path("notes/ci-runs")
    passed = []
    for f in d.glob("*.md"):
        for started, status, body in runs(f.read_text()):
            if status == "passed":
                passed.append((started, f.name, body))
    if not passed:
        print(f"t1_watch: ERROR: no passed run in {d}")
        return 2
    for started, name, body in sorted(passed, reverse=True):
        state, rows = table(body)
        if state == "skipped":
            continue
        if state != "ok":
            print(f"t1_watch: ERROR: the newest passed run ({name}, {started}) has "
                  f"{'no headroom table' if state is None else 'per-file times missing'}")
            return 2
        busy = re.search(r"^- Busy: (yes|no)", body, re.M)
        print(f"t1_watch: {name}, run {started}" +
              (" (Busy: yes; times are upper bounds)" if busy and busy.group(1) == "yes" else ""))
        watched = [r for r in rows if r[1] != "ok" or (r[4] is not None and r[4] > frac)]
        for f, st, secs, lim, ratio in watched:
            print(f"watch {f} {st} {secs:.1f} {lim} {'' if ratio is None else f'{ratio:.3f}'}")
        print(f"t1_watch: {len(watched)} file(s) over {frac:.0%} of their limit or not passed")
        return 0
    print(f"t1_watch: ERROR: every passed run in {d} skipped the Lean lanes")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
