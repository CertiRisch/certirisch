"""Negative control for Test/Adr30Statements.lean (run: python3 scripts/test_adr30_statements.py).

`Test/Adr30Statements.lean` restates ADR 0030's signed-off statements proved so far (draft v3,
Appendix A) verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl`
and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. For sign-off with ADR 0030's stage X1 (trust base), on the pattern of
`scripts/test_adr24_statements.py` (identical driver; only the file and the perturbations differ).
Each later stage that adds statements to the check adds perturbations here.

The perturbations include weaker statements (a conclusion term dropped), different false ones (a
changed constant, a changed citation, a different monomial), stronger ones (a hypothesis dropped:
the source equation, (F3), `b ≠ 0`), and a changed binder kind (caught by `#same_binders` only). Docstrings are not compared. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr30_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr30Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("L1 without definedness",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "    e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "a weaker statement than signed off"),
    ("L1 at another position",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get 0).getD []) :=",
     "a different, false statement (position 0 is a leaf)"),
    ("L1 without agreement",
     "    (φ : Lvl s.n →+* L) (z : List L) (hA : Agrees s S X φ z) :",
     "    (φ : Lvl s.n →+* L) (z : List L) :",
     "a stronger, false statement (an arbitrary structure)"),
    ("L1 without CharZero",
     "    {L : Type u} [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)",
     "    {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)",
     "a stronger statement (the root's division by N needs characteristic 0)"),
    ("L1 with c explicit",
     "theorem mwalk_agrees {e : Expr} {c : MCert} {s : MSt}",
     "theorem mwalk_agrees {e : Expr} (c : MCert) {s : MSt}",
     "a changed binder kind (#same_binders)"),
    ("L2 without the constants",
     "      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) :=\n  _root_.Risch.NonVac.exists_agrees h C",
     "      (∀ c : C, (algebraMap C L c)′ = 0) :=\n  _root_.Risch.NonVac.exists_agrees h C",
     "a weaker statement than signed off"),
    ("L2 without IsAlgClosed",
     "theorem exists_agrees {e : Expr} {c : MCert} {s : MSt} (h : modelCheckE e c = .ok s)\n    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :",
     "theorem exists_agrees {e : Expr} {c : MCert} {s : MSt} (h : modelCheckE e c = .ok s)\n    (C : Type u) [Field C] [CharZero C] :",
     "a stronger statement than signed off"),
    ("S1 without generation",
     "      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧\n      e.Defined S X :=\n  _root_.Risch.NonVac.modelCheck_sound h C",
     "      e.Defined S X :=\n  _root_.Risch.NonVac.modelCheck_sound h C",
     "a weaker statement than signed off (no hgen)"),
    ("S1 with X′ = 0",
     "      X′ = 1 ∧ (∀ c : C, (algebraMap C L c)′ = 0) ∧\n      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧\n      IntermediateField.adjoin C",
     "      X′ = 0 ∧ (∀ c : C, (algebraMap C L c)′ = 0) ∧\n      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧\n      IntermediateField.adjoin C",
     "a different, false statement"),
    ("S2 not at AlgebraicClosure ℚ",
     "    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)\n      (S : ExpLog L) (X : L), X′ = 1 ∧",
     "    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℚ L)\n      (S : ExpLog L) (X : L), X′ = 1 ∧",
     "a different statement (not N8's or W8d's hmod)"),
    ("S5 without the certificate",
     "theorem routed_no_flip_of_check {e : Expr} {c : MCert} (h : modelCheck e c = true)\n    (pr₁ pr₂ : Risch.Route.Producers)",
     "theorem routed_no_flip_of_check {e : Expr} {c : MCert}\n    (pr₁ pr₂ : Risch.Route.Producers)",
     "a stronger, unproved statement (route-level K8, open: e4)"),
    ("S6 without repOf's acceptance",
     "theorem repOf_modelCheck {e : Expr} {c : RepCert} {o : RepOut} (h : repOf e c = .ok o) :",
     "theorem repOf_modelCheck {e : Expr} {c : RepCert} {o : RepOut} :",
     "a stronger, false statement (any Rep certificate)"),
    ("S6 concluding false",
     "    modelCheck e ⟨c.visit.map fun pa => (pa.1, ofAnn pa.2)⟩ = true :=",
     "    modelCheck e ⟨c.visit.map fun pa => (pa.1, ofAnn pa.2)⟩ = false :=",
     "a different, false statement"),
    ('S7a with a false conclusion',
     '    (hv : (routeExpr pr e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed_check_of_hyp hr hv',
     '    (hv : (routeExpr pr e).verdict = some b) : ∃ c : MCert, modelCheck e c = false :=\n  _root_.Risch.NonVac.routed_check_of_hyp hr hv',
     'a different, false statement'),
    ('S7b without the verdict',
     '    (hv : (routeExpr2 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed2_check_of_hypB hr hv',
     '    : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed2_check_of_hypB hr hv',
     'a stronger statement (no verdict; refused results have no checks)'),
    ('S7c with n = 3',
     '{hk : p.kind = .g0} {hn : p.n = 2} {s : HypStored} {o : HypKOffer}',
     '{hk : p.kind = .g0} {hn : p.n = 3} {s : HypStored} {o : HypKOffer}',
     'a different statement (n = 3)'),
    ('S7d-a (P0 drift): ∃ c, modelCheck e c = false',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hyp hr hv',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = false :=\n  _root_.Risch.NonVac.routed3_check_of_hyp hr hv',
     'a statement-drift control (the perturbed statement is true: empty_refused)'),
    ('S7d-b (P1 drift): without the verdict',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypB hr hv',
     '    : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypB hr hv',
     'a statement-drift control (the perturbed statement is true: hr implies a verdict)'),
    ('S7d-c (P2 false): for every certificate',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypK hr hv',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∀ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypK hr hv',
     'a false statement (empty_refused)'),
    ('S7d-a (P3 false): the empty certificate',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hyp hr hv',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : modelCheck e ⟨[]⟩ = true :=\n  _root_.Risch.NonVac.routed3_check_of_hyp hr hv',
     'a false statement (empty_refused)'),
    ('S7d-b (P4 false): the undefined padding',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypB hr hv',
     '    (hv : (routeExpr3 pr pr2 e).verdict = some b) :\n    ∃ c : MCert, modelCheck (.add e (.mul (.rat 0) (.inv (.add .x (.neg .x))))) c = true :=\n  _root_.Risch.NonVac.routed3_check_of_hypB hr hv',
     'a false statement (padded_never)'),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem mwalk_agrees {e", "theorem  mwalk_agrees {e")]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr30Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr30_statements-", dir=SCRATCH))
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
        print("Adr30Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr30Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
