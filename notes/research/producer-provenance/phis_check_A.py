"""Do corpus/g0f_entries.json's `phis` equal the spike front end's substitution steps (composed as
spike adr31/reach.py `phis` does) recorded in ~/scratch/spike-gc-integrate/corpus/triage.json?
Read-only. Usage: python -I phis_check.py REPO_ROOT TRIAGE_JSON"""
import json
import sys
from pathlib import Path

import sympy as sp

repo, tri_path = Path(sys.argv[1]), Path(sys.argv[2])
t = sp.Symbol("t")
tri = {r["line"]: r for r in json.loads(tri_path.read_text()) if r.get("fate") == "genus0"}
ents = json.loads((repo / "corpus" / "g0f_entries.json").read_text())


def phis(front):
    out = []
    steps = [st for st in (front or {}).get("steps", []) if isinstance(st, dict)]
    for k in range(1, len(steps) + 1):
        phi = t
        for st in reversed(steps[:k]):
            phi = sp.cancel(sp.sympify(st["phi"]).subs(sp.Symbol("t"), phi))
        out.append(sp.cancel(phi))
    return out


same = diff = missing = 0
for e in ents:
    r = tri.get(e["line"])
    if r is None or r["integrand"] != e["integrand"]:
        missing += 1
        print("no matching triage row:", e["line"])
        continue
    a = [sp.sympify(p) for p in e["phis"]]
    b = phis(r.get("front"))
    if len(a) == len(b) and all(sp.cancel(x - y) == 0 for x, y in zip(a, b)):
        same += 1
    else:
        diff += 1
        print("differs:", e["line"], e["phis"], [str(p) for p in b])
print(f"phis equal to the spike front end's: {same}; differ: {diff}; no triage row: {missing}; "
      f"triage genus0 rows: {len(tri)}")
# negative control (rule 9): a perturbed phi must be reported as different
e = next(x for x in ents if x["phis"])
b = phis(tri[e["line"]].get("front"))
print("negative control (phi + 1 flagged):", sp.cancel(sp.sympify(e["phis"][0]) + 1 - b[0]) != 0)
# which keys does the spike front end read? (its input is the integrand only)
print("triage row keys:", sorted(next(iter(tri.values())).keys()))
