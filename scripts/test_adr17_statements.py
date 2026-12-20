"""Negative control for Test/Adr17Statements.lean (run: python3 scripts/test_adr17_statements.py).

`Test/Adr17Statements.lean` restates ADR 0017's signed-off statements proved so far verbatim
(it grows with each stage), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Signed off
by the lead in advance (2026-11-10, ADR 0017), on the pattern of `scripts/test_adr14_statements.py`;
the perturbation list grows with the statements.

The perturbations include weaker statements (a conclusion conjunct dropped, an extra hypothesis),
stronger ones (a hypothesis dropped), a changed conclusion, and a changed binder kind (caught by
`#same_binders` only). Docstrings are not compared. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr17_statements-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr17Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("N4 without its hypothesis",
     "    (h : ∀ r : ExprResult e, routeExpr pr e ≠ .direct r) :\n    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by",
     "    :\n    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by",
     "a stronger, false statement"),
    ("N2 without checkParamK (draft v1, review M-1)",
     "    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)\n    (hsrc : checkSrcK",
     "    (o : G0KOffer)\n    (hsrc : checkSrcK",
     "the statement the review showed false"),
    ("N2 with hsrc implicit",
     "    (hsrc : checkSrcK (p.toG0K o.s) o.w = true)",
     "    {hsrc : checkSrcK (p.toG0K o.s) o.w = true}",
     "a binder kind (only #same_binders catches it)"),
    ("N6-g0k without 'not a refusal'",
     "      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) ∧ ∀ why, r ≠ .refused why := by",
     "      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) := by",
     "a weaker conclusion"),
    ("N6-hypB with the producer's log certificate dropped",
     "        r = rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s)) ∧",
     "        r = rischHypB (fun _ => ca) (fun _ => none) (p.toHyp s)) ∧",
     "a different statement"),
    ("N6-hypK without 'not a refusal'",
     "      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) ∧\n      ∀ w wl wk, r ≠ .refused w wl wk := by",
     "      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) := by",
     "a weaker conclusion"),
    ("N1 without y ≠ 0",
     "      (∀ i < p.P.length, y i ≠ 0) ∧\n",
     "",
     "a weaker conclusion"),
    ("N3 without the transport",
     "      ∃ R : SqRealization (p.toSq s) C K, ((R.srcVal : K) : L) = e.eval S X ∧\n        (HasElementaryIntegralAnyConstants L (e.eval S X) →\n          HasElementaryIntegralAnyConstants K R.srcVal) := by",
     "      ∃ R : SqRealization (p.toSq s) C K, ((R.srcVal : K) : L) = e.eval S X := by",
     "a weaker conclusion"),
    ("N5′ with HasElementaryIntegral",
     "    (hdef : e.Defined S X) (h : (routeExpr2 pr pr2 e).verdict = some true) :\n    HasElementaryIntegralAnyConstants L (e.eval S X) := by",
     "    (hdef : e.Defined S X) (h : (routeExpr2 pr pr2 e).verdict = some true) :\n    HasElementaryIntegral L (e.eval S X) := by",
     "a stronger statement than signed off"),
    ("N8 with one producer pair",
     "    (pr pr' : Producers) (pr2 pr2' : Producers2) :\n    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr' pr2' e).verdict = some false) := by",
     "    (pr pr' : Producers) (pr2 pr2' : Producers2) :\n    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr pr2 e).verdict = some false) := by",
     "a weaker statement (one run, not two)"),
    ("N3 with checkSrcQ back (before the T3 amendment)",
     "theorem sq_bridge {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)\n    (hconst",
     "theorem sq_bridge {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)\n    (hsrc : checkSrcQ (p.toSq s) = true)\n    (hconst",
     "the pre-amendment, weaker statement"),
    ("N7-g0k without e.Defined",
     "    (hs : checkSrcK (p.toG0K o.s) o.w = true) :\n    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)\n      (S : ExpLog L) (X : L), X′ = 1 ∧\n      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧\n      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧\n      IntermediateField.adjoin (AlgebraicClosure ℚ)\n        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by",
     "    (hs : checkSrcK (p.toG0K o.s) o.w = true) :\n    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)\n      (S : ExpLog L) (X : L), X′ = 1 ∧\n      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧\n      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧\n      IntermediateField.adjoin (AlgebraicClosure ℚ)\n        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ := by",
     "a weaker conclusion"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem routeExpr2_base (pr', 'theorem  routeExpr2_base (pr')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr17Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr17_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr17Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr17Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
