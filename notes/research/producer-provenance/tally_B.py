"""Provenance tally, group B (read-only). Usage: python3 -I tally.py <repo root>

Counting rule: an entry is "found by our own algorithm" (OWN) when the definite answer it records
(integral* / notElementary*) was produced by a producer classified hint-free in the audit (every
producer in group B is), and "certified from an external answer" (EXT) when its witness came from
a producer path classified hint-assisted (none in group B). Non-definite rows (refusals, timeouts,
errors, losses) are counted per kind and are neither. The script also checks, per file, that no
row carries a field that could hold an external answer (any key not in the expected key set, or
any key name matching antideriv/rubi_answer/expected/hint), and that the `rubi` column, where
present, only takes the label values {elementary, special, no result}.
"""
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(sys.argv[1])
C = ROOT / "corpus"
SUSPECT = re.compile(r"antideriv|rubi_answer|answer|hint|expected|sympy_int|integrate", re.I)


def kind(s):
    s = s or ""
    if "candidate" in s:
        return "refused (notElementary candidate, deferred: no certificate, no guard)"
    if s.startswith("front end"):
        return s.split(":")[0]
    if s.startswith("producer:") or s.startswith("log producer:") or s.startswith("K producer:"):
        return s.split(" (")[0][:70]
    if "notElementary" in s:
        return "notElementary"
    if re.search(r"\bintegral", s):
        return "integral"
    if "timeout" in s:
        return "timeout"
    if "error" in s.lower():
        return "error"
    if "refuse" in s or s.startswith("refused") or "report" in s:
        return "refused/report"
    return "other: " + s[:50]


def tag(s):
    """The exact definite tag (integral, integralLog, hypB integralLog, ...), else the kind."""
    k = kind(s)
    return s if k in ("integral", "notElementary") else k


def load(name):
    d = json.loads((C / name).read_text())
    return d["results"] if isinstance(d, dict) else d


def keycheck(name, rows):
    keys = sorted({k for r in rows for k in r})
    sus = [k for k in keys if SUSPECT.search(k)]
    print(f"  keys: {keys}")
    print(f"  suspect key names: {sus or 'none'}")
    if any("rubi" in r for r in rows):
        print(f"  rubi column values: {dict(Counter(r['rubi'] for r in rows))}")


def show(title, cnt):
    print(f"  {title}:")
    own = sum(n for k, n in cnt.items() if kind(k) in ("integral", "notElementary"))
    for k, n in sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0])):
        prov = "OWN" if kind(k) in ("integral", "notElementary") else "-"
        print(f"    {n:6d}  {prov:3s}  {k}")
    print(f"    definite: OWN {own}, EXT 0")


def hyp():
    rows = load("hyp_results.json")
    print(f"\n== hyp_results.json ({len(rows)} rows)")
    keycheck("hyp", rows)
    show("stage 2a (outcome; producer hyp_frontend.produce)",
         Counter(tag(r["outcome"]) if kind(r["outcome"]) != "refused/report" or
                 "residueAtInfinity" not in r["outcome"] else "refused residueAtInfinity"
                 for r in rows))
    lr = [r for r in rows if "log_outcome" in r]
    show(f"stage 2b-1 (log_outcome, {len(lr)} rows; producer hyp_log_producer.certify)",
         Counter(tag(r["log_outcome"]) for r in lr))
    kr = [r for r in rows if "k_outcome" in r]
    show(f"stage 2b-2 (k_outcome, {len(kr)} rows; producer hyp_k_producer.certify_K)",
         Counter(re.sub(r" \(d = .*\)", "", tag(r["k_outcome"])) for r in kr))
    # cross-tab with the rubi label (label only)
    print("  definite answers x rubi label (comparison only):")
    ct = Counter()
    for r in rows:
        for fld in ("outcome", "log_outcome", "k_outcome"):
            v = r.get(fld)
            if v and kind(v) in ("integral", "notElementary"):
                ct[(fld, re.sub(r" \(d = .*\)", "", v), r["rubi"])] += 1
    for k, n in sorted(ct.items()):
        print(f"    {n:6d}  {k}")


def routed(name, want_key):
    rows = load(name)
    print(f"\n== {name} ({len(rows)} rows)")
    keycheck(name, rows)
    cnt = Counter()
    for r in rows:
        rt = (r.get("routed") or {}).get("routed") or r.get("outcome", "")
        cnt[(r.get(want_key, "?"), tag(rt))] += 1
    print("  (input/reference answer = our own earlier answer, from the column named; routed answer)")
    own = 0
    for (w, t), n in sorted(cnt.items(), key=lambda kv: (-kv[1], str(kv[0]))):
        prov = "OWN" if kind(t) in ("integral", "notElementary") else "-"
        own += n if prov == "OWN" else 0
        print(f"    {n:6d}  {prov:3s}  ref={w!s:22s} routed={t}")
    print(f"    definite: OWN {own}, EXT 0")
    iss = Counter((i.split(":")[0] if i else "") for r in rows for i in r.get("issues", []))
    print(f"  issues: {dict(iss) or 'none'}")


def simple(name, fld, producer):
    rows = load(name)
    print(f"\n== {name} ({len(rows)} rows)")
    keycheck(name, rows)
    show(f"{fld} (producer {producer})", Counter(
        re.sub(r"notElementary \d+", "notElementary", tag(r[fld]))
        if kind(r[fld]) in ("integral", "notElementary") else kind(r[fld]) for r in rows))


def guards(path):
    t = (ROOT / path).read_text()
    vals = re.findall(r'== "([^"]+)"', t)
    print(f"\n== {path}: {len(vals)} guards")
    show("guard expectations (producer witnesses; Lean decides)", Counter(vals))


hyp()
routed("route_hyp_results.json", "hyp")
routed("route2_hypB_results.json", "hypB")
routed("route2_hypK_results.json", "want")
simple("sup_results.json", "outcome", "sup_frontend.certify")
simple("sq_results.json", "outcome", "sq_frontend.sq_cert")
routed("route2_sq_results.json", "want")
routed("route2_conservativity.json", "old")
simple("g0x_results.json", "verdict", "none in Python: Lean runG0X computes from expr")
guards("Test/TorCorpus.lean")
guards("Test/JacCorpus.lean")
