"""CPU-time limits, step 2: wall and CPU time of the timed test files across gate runs with cpu_secs."""
import datetime as dt
import json
import re
import statistics as st
import subprocess
import sys
from pathlib import Path

RUNS = Path.home() / "scratch/ci-local/runs"
RECS = Path.home() / "scratch/ci-local/records"


def ts(s):
    return dt.datetime.strptime(s, "%Y%m%dT%H%M%SZ")


def busy_of(sha12, start):
    """(busy yes/no, mean busy cores, max) from the record's run nearest `start`."""
    recs = list(RECS.glob(sha12 + "*.md"))
    best = None
    for r in recs:
        text = r.read_text()
        for m in re.finditer(r"## Run (\S+?)Z: (\w+)(.*?)(?=\n## Run |\Z)", text, re.S):
            t = dt.datetime.strptime(m.group(1), "%Y-%m-%dT%H:%M:%S")
            b = re.search(r"- Busy: (yes|no|unknown)[^\n]*?mean ([0-9.]+) / max ([0-9.]+)", m.group(3))
            d = abs((t - start).total_seconds())
            if b and (best is None or d < best[0]):
                best = (d, b.group(1), float(b.group(2)), float(b.group(3)), m.group(2))
    return best[1:] if best and best[0] < 600 else None


# today's limits, from main's run_tests.py
src = subprocess.run(["git", "show", "origin/main:scripts/run_tests.py"], capture_output=True, text=True,
                     cwd="/home/claude/scratch/wt-ci-par").stdout
ns = {}
block = src[src.index("TIMED = {"):src.index("NO_LIMIT")]
exec(block, ns)
TIMED, BUDGET = ns["TIMED"], ns["BUDGET"]

data = {}  # file -> list of dict
runs = []
for d in sorted(RUNS.iterdir()):
    for name in ("run_tests.tsv", "kernel_examples.tsv"):
        f = d / "out" / name
        if not f.exists():
            continue
        lines = f.read_text().splitlines()
        if not lines or "cpu_secs" not in lines[0]:
            continue
        hdr = lines[0].split("\t")
        sha12, start = d.name.split("-")[0], ts(d.name.split("-")[1])
        b = busy_of(sha12, start)
        if name == "run_tests.tsv":
            runs.append((d.name, b))
        for l in lines[1:]:
            row = dict(zip(hdr, l.split("\t")))
            if row["file"] not in TIMED:
                continue
            data.setdefault(row["file"], []).append({
                "run": d.name, "busy": b[0] if b else "?", "cores": b[1] if b else None,
                "status": row["status"], "wall": float(row["secs"]),
                "cpu": float(row["cpu_secs"]) if row.get("cpu_secs") else None, "rss": int(row["peak_rss_mb"])})

print(f"runs with cpu_secs: {len(runs)}; busy: {sum(1 for _, b in runs if b and b[0] == 'yes')}, "
      f"quiet: {sum(1 for _, b in runs if b and b[0] == 'no')}, unknown: {sum(1 for _, b in runs if not b)}")
for r, b in runs:
    print("  ", r, b)
out = {}
for f in sorted(data, key=lambda f: -max(x["wall"] for x in data[f])):
    xs = [x for x in data[f] if x["cpu"] is not None]
    q = [x for x in xs if x["busy"] == "no"]
    y = [x for x in xs if x["busy"] == "yes"]
    stat = lambda v: (min(v), st.median(v), max(v)) if v else (None,) * 3
    out[f] = {"limit": TIMED[f], "n": len(xs), "n_quiet": len(q), "n_busy": len(y),
              "wall": stat([x["wall"] for x in xs]), "cpu": stat([x["cpu"] for x in xs]),
              "cpu_quiet": stat([x["cpu"] for x in q]), "cpu_busy": stat([x["cpu"] for x in y]),
              "wall_quiet": stat([x["wall"] for x in q]), "wall_busy": stat([x["wall"] for x in y]),
              "ratio": [round(x["cpu"] / x["wall"], 2) for x in xs if x["wall"] > 0],
              "statuses": sorted({x["status"] for x in data[f]}), "rss_max": max(x["rss"] for x in data[f])}
json.dump(out, open("/home/claude/scratch/p3/cpu_analysis.json", "w"), indent=1)
for f, o in out.items():
    print(f"{f}: limit {o['limit']}; n {o['n']} ({o['n_quiet']} quiet, {o['n_busy']} busy); "
          f"wall {o['wall']}; cpu {o['cpu']}; cpu quiet {o['cpu_quiet']}; cpu busy {o['cpu_busy']}; "
          f"statuses {o['statuses']}; rss {o['rss_max']}; cpu/wall {min(o['ratio']) if o['ratio'] else None}"
          f"-{max(o['ratio']) if o['ratio'] else None}")
