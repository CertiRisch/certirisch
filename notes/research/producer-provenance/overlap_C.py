"""Overlap of gi5b ids with gc_route_results rows (read-only). python3 -I overlap.py CORPUS_DIR"""
import json
import sys
from collections import Counter

D = sys.argv[1]
g = {r["id"]: r for r in json.load(open(f"{D}/gc_route_results.json"))}
a = {r["id"]: r for r in json.load(open(f"{D}/gi5b_results.json"))}
b = {r["id"]: r for r in json.load(open(f"{D}/gi5b_amendB36_results.json"))}
rep = {i for i, r in g.items() if not r["routeExpr6"].startswith("gc ")}
print("gc_route report/no-answer ids:", len(rep))
print("gi5b ids in gc_route:", len(set(a) & set(g)), " of which gc_route report:", len(set(a) & rep))
print("B36 ids in gc_route:", len(set(b) & set(g)), " of which gc_route report:", len(set(b) & rep))
print("gi5b & B36 overlap:", len(set(a) & set(b)))
print("B36 residue_type in gc_route:", Counter(g[i]["residue_type"] for i in b if i in g))
print("gi5b residue_type:", Counter(r["residue_type"] for r in a.values()))
left = rep - set(a) - set(b)
print("gc_route reports not in either gi5b file:", len(left), Counter(g[i]["residue_type"] for i in left))
# combined per-entry provenance of a decided answer over the 914 gc_route rows
comb = Counter()
for i, r in g.items():
    if r["routeExpr6"].startswith("gc "):
        comb[("hint-free prodP", "notElementary" if "notElementary" in r["routeExpr6"] else "integral")] += 1
    else:
        s = a.get(i) or b.get(i)
        ans = s["routeExpr6"] if s else None
        if ans and ans.startswith("gc "):
            comb[("Rubi-assisted prod5b", "notElementary" if "notElementary" in ans else "integral")] += 1
        else:
            comb[("undecided", "-")] += 1
for k, v in sorted(comb.items()):
    print("  combined:", k, v)
