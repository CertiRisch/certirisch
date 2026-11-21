"""Provenance tally for group C corpora (read-only). Run: python3 -I tally.py CORPUS_DIR

Counting rule:
  answer kind = 'integral' / 'notElementary' if the route's answer string contains that word
  (and starts with 'gc ' for routeExpr6, or comes from integrateP for param); 'report' if the
  answer is a report (e.g. 'base rootOverLog'); '-' / 'none' when there is no Lean answer.
  provenance:
    gc_route_results (prodP.py --reach): every produced entry is HINT-FREE (prodP reads only the
      integrand's sympy text and Lean's toXY of it); non-produced entries carry routeExpr5's answer
      with empty producers (no certificate at all).
    gi5b_results / gi5b_amendB36_results (prod5b.py --reach): every produced entry is
      HINT-ASSISTED (prod5b.entry calls rubi_side first, which parses Rubi's antiderivative; it
      refuses when Rubi's answer has no log terms). Sub-split by the number of log/root terms in
      the certificate (from the answer string 'gc [gi5a ]kind/L[/R]').
    param_results / param_ff_results (run_paramcorpus.py --run): HINT-FREE (Lean reads only 'e'
      and 'k'; the Rubi antiderivative is used only for the rubi_elementary label/STOP check).
"""
import json
import re
import sys
from collections import Counter

D = sys.argv[1]


def kind(ans):
    if ans is None:
        return "none"
    if ans.startswith("gc ") and "notElementary" in ans:
        return "notElementary"
    if ans.startswith("gc ") and "integral" in ans:
        return "integral"
    if ans.startswith("base "):
        return "report(" + ans[5:] + ")"
    return ans


def terms(ans):
    m = re.match(r"gc (gi5a )?(integral|notElementary)/(\d+)(?:/(\d+))?$", ans or "")
    if not m:
        return None
    return int(m.group(3)), int(m.group(4) or 0)


print("=== gc_route_results.json (producer prodP.py, route routeExpr6)")
g = json.load(open(f"{D}/gc_route_results.json"))
print("rows", len(g))
c = Counter((r["producer"], kind(r["routeExpr6"])) for r in g)
for k, v in sorted(c.items()):
    print("  ", k, v)
print("  routeExpr6 strings among answers:", Counter(r["routeExpr6"] for r in g if r["routeExpr6"].startswith("gc ")))
print("  agree:", Counter(r["agree"] for r in g))
print("  agree x kind:", Counter((kind(r["routeExpr6"]), r["agree"], r["rubi"]) for r in g if r["routeExpr6"].startswith("gc ")))
print("  routeExpr5 field:", Counter(r["routeExpr5"] for r in g))
print("  answered_on_main among gc answers:", Counter((kind(r["routeExpr6"]), r["answered_on_main"]) for r in g if r["routeExpr6"].startswith("gc ")))

for fn in ("gi5b_results.json", "gi5b_amendB36_results.json"):
    print(f"=== {fn} (producer prod5b.py, route routeExpr6)")
    t = json.load(open(f"{D}/{fn}"))
    print("rows", len(t))
    c = Counter((r["producer"], kind(r["routeExpr6"])) for r in t)
    for k, v in sorted(c.items()):
        print("  ", k, v)
    print("  answer strings:", Counter(r["routeExpr6"] for r in t))
    print("  agree:", Counter(r["agree"] for r in t))
    zero = [r["id"] for r in t if terms(r["routeExpr6"]) == (0, 0)]
    print("  answers with 0 log and 0 root terms:", len(zero), zero)
    gi5a = Counter(kind(r["routeExpr6"]) for r in t if r["routeExpr6"].startswith("gc gi5a"))
    gi5b = Counter(kind(r["routeExpr6"]) for r in t if r["routeExpr6"].startswith("gc ") and not r["routeExpr6"].startswith("gc gi5a"))
    print("  GI5a (log terms only, rational residues):", dict(gi5a), " GI5b (root terms):", dict(gi5b))
    ef = Counter(bool(r["meta"] and r["meta"].get("extra_fibres")) for r in t if r["producer"] == "produced")
    print("  produced rows with nonempty meta.extra_fibres:", ef.get(True, 0), "of", sum(ef.values()))
    pad = sum(1 for r in t if r["meta"] and r["producer"] == "produced" and r["meta"].get("Dinf") != r["meta"].get("Dinf_rem"))
    print("  produced rows where Dinf != Dinf_rem (inf_pad may lengthen the base expansions):", pad)
    sp = Counter((r["meta"] or {}).get("special") for r in t if r["producer"] == "produced")
    print("  produced rows with Rubi special terms dropped (meta.special):", dict(sp))
    print("  refusal reasons:", Counter(r["reason"][:60] for r in t if r["producer"] != "produced"))

for fn in ("param_results.json", "param_ff_results.json"):
    print(f"=== {fn} (producer: Lean buildS inside integrateP; runner run_paramcorpus.py)")
    t = json.load(open(f"{D}/{fn}"))["entries"]
    print("rows", len(t))
    pk = lambda a: (a or "none").split(" (")[0].split(":")[0]  # noqa: E731
    print("  status x kind:", Counter((r["status"], pk(r["answer"])) for r in t))
    print("  kind x rubi_elementary:", Counter((pk(r["answer"]), r["rubi_elementary"]) for r in t))
    print("  by k (params-1) x kind:", sorted(Counter((r["k"], pk(r["answer"])) for r in t).items()))
pe = json.load(open(f"{D}/param_entries.json"))
print("=== param_entries.json: rows", len(pe), "with e:", sum("e" in r for r in pe),
      "producer_reject:", sum("producer_reject" in r for r in pe))
