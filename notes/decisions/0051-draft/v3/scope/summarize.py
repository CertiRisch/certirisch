"""Summarize probe.txt: per input, the scope (sfIn and no log in an exp's argument) against the
builder's outcome. 'bad' = in scope, not answered by ADR 0044's producer, and the builder's checked
certificate has a witness generator, or no descent and a ledger not certified free."""
import sys, re, collections
rows = []
for line in open(sys.argv[1]):
    if line.startswith("START") or " :: " not in line: continue
    name, rest = line.rstrip("\n").split(" :: ", 1)
    kv = dict(re.findall(r"(\w+)=(\S+)", rest.split(" L=")[0]))
    rows.append((name, kv, rest))
started = sum(1 for l in open(sys.argv[1]) if l.startswith("START"))
print(f"inputs finished: {len(rows)} (started: {started})")
c = collections.Counter()
bad, refused = [], []
for name, kv, rest in rows:
    sf, pa, vp = kv.get("sfIn") == "true", kv.get("pA") == "true", kv.get("viaP") == "true"
    if not sf: c["not sfIn"] += 1; continue
    scope = "in scope" if pa else "out of scope"
    if vp: c[f"{scope}: viaP (ADR 0044's producer)"] += 1; continue
    if "refused:" in rest or "unchecked:" in rest:
        c[f"{scope}: builder refused/unchecked"] += 1
        if pa: refused.append((name, rest)); continue
        continue
    w, d, f = kv.get("W") == "true", kv.get("desc") == "true", kv.get("free") == "true"
    if w: k = "witness"
    elif d: k = "descent"
    elif f: k = "free ledger"
    else: k = "NON-FREE ledger"
    c[f"{scope}: {k}"] += 1
    if pa and (w or (not d and not f)): bad.append((name, rest))
for k in sorted(c): print(f"  {c[k]:4d}  {k}")
print("in scope with a witness or a non-free ledger (must be none):", len(bad))
for b in bad: print("   ", b)
print("in scope and refused by the builder (listed):", len(refused))
for r in refused: print("   ", r)
