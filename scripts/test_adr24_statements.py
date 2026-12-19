"""Negative control for Test/Adr24Statements.lean (run: python3 scripts/test_adr24_statements.py).

`Test/Adr24Statements.lean` restates ADR 0024's 31 signed-off statements (W1–W10, draft v2)
verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. For sign-off with ADR 0024's stage N2 (trust base), on the pattern of
`scripts/test_adr22_statements.py` (identical driver; only the file and the perturbations differ).

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis dropped), wrong transfers (the factor `g` on the wrong side), and changed binder kinds
(caught by `#same_binders` only). Docstrings are not compared. Copies are compiled from the repo
root in a fresh per-run directory ~/scratch/test_adr24_statements-XXXXXXXX/ (rule 8), removed when
the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr24Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("W1 without g ≠ 1",
     "isPoly r.P = true ∧ r.g ≠ 1 :=", "isPoly r.P = true :=",
     "a weaker statement than signed off"),
    ("W1 with g·P = a",
     "r.g ^ 2 * r.P = a ∧", "r.g * r.P = a ∧",
     "a different, false statement"),
    ("W1′ with the source unsubstituted",
     "nq.q = ⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩ :=", "nq.q = ⟨.g0, 2, r.P, p.src⟩ :=",
     "a different, false statement (the provenance lost)"),
    ("W2 with the y-coordinate divided by g",
     "⟨u.a, u.b * nq.g⟩ :=", "⟨u.a, u.b / nq.g⟩ :=",
     "a different, false transfer"),
    ("W2′ with B times g",
     "checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) :=", "checkSrcH (p.toHyp ⟨s.A, s.B * nq.g⟩) :=",
     "a different, false statement"),
    ("W3 without the factor ev g",
     "f.eval (ev (Lvl.x 0)) (Y * ev g) θ :=", "f.eval (ev (Lvl.x 0)) Y θ :=",
     "a different, false statement"),
    ("W4 with Y = y·g",
     "R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal :=",
     "R'.ev = R.ev ∧ R'.y = R.y * R.ev nq.g ∧ R'.srcVal = R.srcVal :=",
     "a different, false statement (the review's wrong placement)"),
    ("W4′ without the source value",
     "R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g ∧ R.srcVal = R'.srcVal :=",
     "R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g :=",
     "a weaker statement than signed off"),
    ("W5 with (h + b)·g",
     "(((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′",
     "(((R.ev c.h + R.ev c.lin.solVal) * R.ev nq.g) * R.y)′",
     "a different, false statement (W5's control in Appendix E)"),
    ("W6 without hsrc",
     "(s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)\n    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)\n    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n    (hdef : e.Defined S X) :\n    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),\n      letI : Differential K := restrictDifferential K hK\n      ∃ R : HypRealization (nq.q.toHyp s)",
     "(s : HypStored)\n    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)\n    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n    (hdef : e.Defined S X) :\n    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),\n      letI : Differential K := restrictDifferential K hK\n      ∃ R : HypRealization (nq.q.toHyp s)",
     "a stronger, false statement (any stored part)"),
    ("W7b without the routable hypothesis",
     "    (h : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false) :\n    routeExpr3 pr pr2 e = .base (routeExpr2 pr pr2 e) :=",
     "    :\n    routeExpr3 pr pr2 e = .base (routeExpr2 pr pr2 e) :=",
     "a stronger, false statement"),
    ("W7c with the verdict flipped",
     "(routeExpr3 pr pr2 e).verdict = some b :=", "(routeExpr3 pr pr2 e).verdict = some (!b) :=",
     "a different, false statement"),
    ("W7d: the producer asked about p",
     "(∃ c, pr.hyp nq.q = some (s, c) ∧", "(∃ c, pr.hyp p = some (s, c) ∧",
     "a different statement (rule 9c: the chosen sub-problem)"),
    ("W8a with its conclusion dropped",
     "(hdef : e.Defined S X) : (routeExpr3 pr pr2 e).Holds C S X :=",
     "(hdef : e.Defined S X) : True :=",
     "a weaker statement than signed off"),
    ("W8d without definedness in hmod",
     "(insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)\n    (pr pr' : Producers)",
     "(insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ True)\n    (pr pr' : Producers)",
     "a stronger statement (models where e is undefined)"),
    ("W9 without t′ = 1",
     "    (ht : t'′ = 1) (hdef : et.Defined S' t') (h : (routeExpr3 pr pr2 et).verdict = some true) :",
     "    (hdef : et.Defined S' t') (h : (routeExpr3 pr pr2 et).verdict = some true) :",
     "a stronger, false statement"),
    ("W10c with the opposite verdict",
     "(h : (routeTrig3 pr pr2 e).verdict = some false) :\n    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) :=",
     "(h : (routeTrig3 pr pr2 e).verdict = some true) :\n    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) :=",
     "a different, false statement"),
    ("W10d read by the whole-field Routed3.Holds",
     "    trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))\n      (routeExpr3 pr pr2 p.et) :=",
     "    Routed3.Holds C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))\n      (routeExpr3 pr pr2 p.et) :=",
     "a different statement (ADR 0022's N-H1)"),
    ("W2 with hq explicit→implicit",
     "theorem toH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq) :",
     "theorem toH_norm {p : XYProblem} {nq : NormProblem} {hq : normXY p = some nq} :",
     "a binder kind (only #same_binders catches it)"),
    ("W8a with pr implicit",
     "theorem routeExpr3_sound (pr : Producers)",
     "theorem routeExpr3_sound {pr : Producers}",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem routeExpr3_sound (pr", "theorem  routeExpr3_sound (pr")]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr24Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr24_statements-", dir=SCRATCH))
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
        print("Adr24Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr24Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
