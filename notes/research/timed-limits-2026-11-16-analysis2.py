"""(1) every non-ok test row in any run directory (timeouts, kills); (2) the BUDGET (parallel-phase)
files' wall vs CPU in the runs with cpu_secs, quiet vs busy."""
import statistics as st
import subprocess
from pathlib import Path
import importlib.util
spec = importlib.util.spec_from_file_location("ca", "/home/claude/scratch/p3/cpu_analysis.py")
RUNS = Path.home() / "scratch/ci-local/runs"
src = subprocess.run(["git", "show", "origin/main:scripts/run_tests.py"], capture_output=True, text=True,
                     cwd="/home/claude/scratch/wt-ci-par").stdout
ns = {}
exec(src[src.index("TIMED = {"):src.index("NO_LIMIT")], ns)
TIMED, BUDGET = ns["TIMED"], ns["BUDGET"]
print("== non-ok rows in all run directories")
n_dirs = 0
for d in sorted(RUNS.iterdir()):
    for name in ("run_tests.tsv", "run_tests.parallel.tsv", "run_tests.timed.tsv", "kernel_examples.tsv"):
        f = d / "out" / name
        if not f.exists():
            continue
        n_dirs += name == "run_tests.tsv"
        lines = f.read_text().splitlines()
        hdr = lines[0].split("\t")
        for l in lines[1:]:
            row = dict(zip(hdr, l.split("\t")))
            if row.get("status") != "ok":
                lim = TIMED.get(row["file"], BUDGET.get(row["file"], "default"))
                print(f"  {d.name} {name}: {row['file']} {row['status']} wall {row['secs']} "
                      f"cpu {row.get('cpu_secs', '-')} limit {lim}")
print(f"  ({n_dirs} run directories with a merged log)")

# busy flags from the first analysis
import json
runs_busy = {}
import re, datetime as dt
exec(open("/home/claude/scratch/p3/cpu_analysis.py").read().split("# today's limits")[0])
print("== BUDGET files (parallel phase): wall and cpu, quiet vs busy")
for d in sorted(RUNS.iterdir()):
    f = d / "out" / "run_tests.tsv"
    if f.exists() and "cpu_secs" in f.read_text().splitlines()[0]:
        b = busy_of(d.name.split("-")[0], ts(d.name.split("-")[1]))
        runs_busy[d.name] = b[0] if b else "?"
rows = {}
for r, b in runs_busy.items():
    lines = (RUNS / r / "out" / "run_tests.tsv").read_text().splitlines()
    hdr = lines[0].split("\t")
    for l in lines[1:]:
        row = dict(zip(hdr, l.split("\t")))
        if row["file"] in BUDGET and row.get("cpu_secs"):
            rows.setdefault(row["file"], []).append((b, float(row["secs"]), float(row["cpu_secs"])))
for f, xs in sorted(rows.items(), key=lambda kv: -max(x[1] for x in kv[1])):
    q = [x for x in xs if x[0] == "no"]; y = [x for x in xs if x[0] == "yes"]
    mx = lambda v, i: max(x[i] for x in v) if v else None
    print(f"  {f}: limit {BUDGET[f]}; wall max quiet {mx(q,1)} busy {mx(y,1)}; cpu max quiet {mx(q,2)} "
          f"busy {mx(y,2)}; cpu/wall {min(x[2]/x[1] for x in xs):.2f}-{max(x[2]/x[1] for x in xs):.2f}")
