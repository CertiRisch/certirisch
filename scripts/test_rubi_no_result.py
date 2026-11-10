"""Rubi's `0` antiderivative means "no result", not "elementary" (lead, 2026-11-10).

Usage: ~/venvs/risch/bin/python -I scripts/test_rubi_no_result.py

Unit checks of `make_expcorpus.rubi_no_result` / `rubi_expected`, `run_hypcorpus.rubi_kind` and
`run_g0qrubialg.rubi_expected`, with controls (an elementary and a special antiderivative; a zero
integrand, whose antiderivative `0` is a real answer), and a corpus check: no committed answer
row is an entry whose Rubi antiderivative is `0`, and `corpus/hyp_results.json` records those
entries as "no result".
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import sympy as sp  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402
import make_expcorpus as M  # noqa: E402
import run_hypcorpus as RH  # noqa: E402
import run_g0qrubialg as RG  # noqa: E402

x = sp.Symbol("x")
fails = 0


def check(name, cond):
    global fails
    print(("ok   " if cond else "FAIL ") + name)
    fails += not cond


f = parse_mathematica("Sqrt[3 - x + 2*x^2]/(2 + 3*x + 5*x^2)^(3/2)")
zero, elem, spec = sp.Integer(0), parse_mathematica("ArcTan[x]"), parse_mathematica("EllipticF[x, 2]")
check("rubi_no_result(0, f)", M.rubi_no_result(zero, f))
check("rubi_no_result(0) without f", M.rubi_no_result(zero))
check("control: the zero integrand's 0 is an answer", not M.rubi_no_result(zero, sp.Integer(0)))
check("control: ArcTan is not no-result", not M.rubi_no_result(elem, f))
check("make_expcorpus.rubi_expected(0)", M.rubi_expected(zero, f)[0] == "noResult")
check("make_expcorpus.rubi_expected(ArcTan)", M.rubi_expected(elem, f)[0] == "integral")
check("make_expcorpus.rubi_expected(EllipticF)", M.rubi_expected(spec, f)[0] == "notElementary")
check("run_hypcorpus.rubi_kind(0)", RH.rubi_kind(zero, f) == "no result")
check("run_hypcorpus.rubi_kind(ArcTan)", RH.rubi_kind(elem, f) == "elementary")
check("run_hypcorpus.rubi_kind(EllipticF)", RH.rubi_kind(spec, f) == "special")
check("run_g0qrubialg.rubi_expected(0)", RG.rubi_expected(zero, f) == "noResult")
check("run_g0qrubialg.rubi_expected(ArcTan)", RG.rubi_expected(elem, f) == "integral")

# the corpus: Rubi's 0 entries in the algebraic files
zeros = set()
for path in sorted((ROOT / "sources" / "rubi-algebraic").glob("*.m")):
    for i, ln in enumerate(open(path, encoding="utf-8"), start=1):
        ln = ln.strip()
        if ln.startswith("{") and ln.endswith("}"):
            p = M.split_top(ln)
            if len(p) == 4 and p[1] == "x" and p[3].strip() == "0":
                zeros.add((path.name, i))
check(f"the algebraic files have Rubi-0 entries ({len(zeros)})", len(zeros) > 0)
hyp = json.loads((ROOT / "corpus" / "hyp_results.json").read_text())
hz = [r for r in hyp if (r["file"], r["line"]) in zeros]
check(f"hyp_results.json: its {len(hz)} Rubi-0 entries are 'no result'",
      bool(hz) and all(r["rubi"] == "no result" for r in hz))
answered = ("integral", "notElementary")
check("hyp_results.json: none of them answered by stage 2a",
      all(r["outcome"] not in answered for r in hz))
check("hyp_results.json: none of them answered by the log stage",
      all(r.get("log_outcome", "") not in ("integralLog", "notElementaryLog") for r in hz))
for name in ("g0q_rubialg_results.json", "g0k_rubialg_results.json"):
    rows = json.loads((ROOT / "corpus" / name).read_text())
    check(f"{name}: no Rubi-0 entry", not any((r["file"], r["line"]) in zeros for r in rows))
print(f"{fails} failure(s)")
sys.exit(1 if fails else 0)
