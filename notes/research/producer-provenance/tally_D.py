"""Group D provenance tally (read-only). Run: python3 -I tally_D.py <repo root>.

Counting rule (applies to every file): an entry counts as
  OWN   = the answer kind was produced by our own code from the integrand alone
          (Lean `risch`/`integrateRational`/`rischG0With`/`rischSubWith`/`integrateExpr`, or the
          hint-free Python producer g0k_frontend whose certificate Lean's rischG0K checks);
  EXT   = the answer/certificate was taken from an external answer (Rubi antiderivative, SymPy
          integrate/risch_integrate/ratint, a stored previous answer, a closed form);
  NONE  = no answer (refused / timeout / unknown / error): reported per outcome, still split by
          whether any external answer fed the attempt (none did in group D).
Labels taken from external answers (expected, rubi, sympy columns) are reported separately as
"label only" and never make an entry EXT.
"""
import collections as C
import csv
import json
import sys
from pathlib import Path

ROOT = Path(sys.argv[1])
CORP = ROOT / "corpus"


def load(name):
    return json.loads((CORP / name).read_text(encoding="utf-8"))


def show(title, counter, note=""):
    print(f"\n== {title}" + (f"  ({note})" if note else ""))
    for k, n in sorted(counter.items(), key=lambda kv: (str(kv[0]))):
        print(f"  {n:5d}  {k}")
    print(f"  {sum(counter.values()):5d}  TOTAL")


# --- G0K: g0k_rubialg_results.json (outcome written by the Python producer; Lean #guards check)
rows = load("g0k_rubialg_results.json")
c = C.Counter()
for r in rows:
    prov = "OWN (g0k_frontend cert, rischG0K #guard)" if r["outcome"] == "integral" else "NONE"
    c[(r["outcome"], prov, "rubi label=" + r["rubi"])] += 1
show("g0k_rubialg_results.json", c)
cd = C.Counter(r.get("d") for r in rows if r["outcome"] == "integral")
print("  fields d used:", dict(cd))
cref = C.Counter(r.get("reason", "").split(" [")[0][:70] for r in rows if r["outcome"] != "integral")
print("  refusal reasons:", dict(cref))

# --- route2_g0k_results.json
rows = load("route2_g0k_results.json")
c = C.Counter()
for r in rows:
    routed = (r.get("routed") or {}).get("routed") or r["outcome"]
    c[(f"want={r['want']}", f"routed={routed}", "OWN (produce_g0k from toXY problem)")] += 1
show("route2_g0k_results.json", c)

# --- G0Q: g0q_results.json
rows = load("g0q_results.json")
c = C.Counter()
for r in rows:
    prov = "NONE" if r["outcome"].startswith("refused") else "OWN (rischG0With = risch on stored problem)"
    c[(r["outcome"], prov, "expected=" + str(r.get("expected")))] += 1
show("g0q_results.json", c)
# stored_f / stored_args: are they the integrand in t? (check: every row's stored_* present only on
# translated rows; they are written by g0q_frontend.store from src_f/steps)
tr = [r for r in rows if "stored_f" in r]
print(f"  rows with stored_f/stored_args: {len(tr)} (all translated rows; outcome != refused: "
      f"{sum(1 for r in tr if not r['outcome'].startswith('refused'))})")

# --- g0qsub_results.json
rows = load("g0qsub_results.json")
c = C.Counter()
for r in rows:
    prov = "NONE" if r["outcome"].startswith("refused") else "OWN (rischSubWith = risch on stored problem)"
    c[(r["outcome"], prov, "expected=" + str(r.get("expected")))] += 1
show("g0qsub_results.json", c)

# --- g0q_rubialg_results.json (outcome = Rubi's label for translated rows; Lean #guards decide)
rows = load("g0q_rubialg_results.json")
c = C.Counter()
for r in rows:
    if r["outcome"].startswith("refused"):
        c[(r["outcome"], "NONE", "rubi label=" + r["rubi"])] += 1
    else:
        same = r["outcome"] == r["rubi"]
        c[(f"translated; JSON outcome={r['outcome']} (copied from rubi: {same})",
           "OWN (rischG0With #guard in Test/G0RubiAlg*.lean)", "rubi label=" + r["rubi"])] += 1
show("g0q_rubialg_results.json", c)

# guard tally in the Lean tests (what Lean is asked to confirm)
for pat, label in (("G0RubiAlg*.lean", "G0RubiAlg"), ("G0KRubiAlg*.lean", "G0KRubiAlg"),
                   ("Route2G0k*.lean", "Route2G0k")):
    g = C.Counter()
    for p in sorted((ROOT / "Test").glob(pat)):
        for ln in p.read_text(encoding="utf-8").splitlines():
            if ln.startswith("#guard"):
                g[ln.rsplit("==", 1)[-1].strip() if "==" in ln else "(no ==)"] += 1
    print(f"  Test/{pat} #guard right-hand sides:", dict(g))

# --- results.json (rational corpus; producer = compiled Lean integrateRational)
d = load("results.json")
c = C.Counter()
for r in d["results"]:
    o = r["outcome"]
    prov = "OWN (Lean integrateRational exe)" if r["producer_status"] == "ok" else "NONE"
    c[(o, f"producer_status={r['producer_status']}", f"kernel={r.get('kernel_status', '-')}", prov)] += 1
show("results.json", c, "label 'expected' from textbook source, compare only")

# --- many_logs.csv
c = C.Counter()
with open(CORP / "many_logs.csv", newline="") as fh:
    for r in csv.DictReader(fh):
        prov = "OWN (producer)" if r["certificate"] == "producer" else "EXT (closed form)"
        c[(f"n={r['n']}", r["producer"], f"certificate={r['certificate']}", prov)] += 1
show("many_logs.csv", c)

# --- sympy_crosscheck.json (comparison only)
rows = load("sympy_crosscheck.json")
c = C.Counter((r["ours"], f"sympy_class={r['sympy_class']}", "issues" if r["issues"] else "ok")
              for r in rows)
show("sympy_crosscheck.json", c, "comparison only; 'ours' copied from results.json")

# --- explog_results.json (ours = Lean risch on the explog.json tower/f)
corpus = {e["id"]: e for e in load("explog.json")}
HAND_TOWER = {i for i, e in corpus.items() if "given by hand" in e.get("note", "")
              or e["id"] in ("H-unknown-T4b",)}
rows = load("explog_results.json")
c = C.Counter()
for r in rows:
    o = r["ours"]["outcome"]
    src = "hand tower" if r["id"] in HAND_TOWER else "SymPy DifferentialExtension tower"
    prov = "OWN (Lean risch)" if o in ("integral", "notElementary") else "NONE"
    c[(o, prov, src)] += 1
show("explog_results.json", c)
print("  hand-tower ids:", sorted(HAND_TOWER))
cs = C.Counter((r["ours"]["outcome"], "sympy=" + r["sympy"]["class"]) for r in rows)
show("explog_results.json ours vs SymPy risch_integrate (comparison only)", cs)
ce = C.Counter((r["ours"]["outcome"], "expected=" + r["expected"], r["strength"]) for r in rows)
show("explog_results.json ours vs expected label", ce)

# --- explog_expr_results.json (Lean integrateExpr: builder + checker + risch, from the expression)
rows = load("explog_expr_results.json")
c = C.Counter()
for r in rows:
    if "skipped" in r:
        c[(r["group"], "skipped (no expr)", "NONE")] += 1
        continue
    o = (r.get("res") or {}).get("outcome")
    prov = "OWN (Lean integrateExpr)" if o in ("integral", "notElementary") else "NONE"
    hand = " [EXPR_HAND expression]" if r["id"] in ("H-exp-x-plus-logx", "H-exp-x-plus-logx-ne") else ""
    c[(r["group"], o, prov + hand)] += 1
show("explog_expr_results.json", c)

# --- speccorpus_results.json
d = load("speccorpus_results.json")
c = C.Counter()
for r in d["rows"]:
    def oc(k):
        v = r.get(k) or {}
        return v.get("outcome") or v.get("status")
    o = oc("risch")
    prov = "OWN (Lean risch/spec)" if o in ("integral", "notElementary") else "NONE"
    c[(r.get("route"), f"risch={o}", f"spec={oc('spec')}", prov)] += 1
show("speccorpus_results.json", c)
