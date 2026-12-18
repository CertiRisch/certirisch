"""Negative control for Test/Adr25Statements.lean (run: python3 scripts/test_adr25_statements.py).

`Test/Adr25Statements.lean` restates ADR 0025's signed-off statements proved so far verbatim (it
grows with each stage), each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr25_statements-XXXXXXXX/ (rule 8), removed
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
SRC = ROOT / "Test" / "Adr25Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S2 without its certificate hypothesis",
     "(c : IrrCert) (h : checkIrrQ g c = true) :\n    Irreducible (CPolynomial.toPoly g)",
     "(c : IrrCert) :\n    Irreducible (CPolynomial.toPoly g)",
     "a stronger, false statement (g = y² − 1)"),
    ("S2 with a weaker conclusion",
     "    Irreducible (CPolynomial.toPoly g) ",
     "    (Irreducible (CPolynomial.toPoly g) ∨ True) ",
     "a weaker statement than signed off"),
    ("S2 with c implicit",
     "theorem irreducible_of_checkIrrQ (g : PQ) (c : IrrCert)",
     "theorem irreducible_of_checkIrrQ (g : PQ) {c : IrrCert}",
     "a binder kind (only #same_binders catches it)"),
    ("S1 without its certificate hypothesis",
     "(c : IrrCert) (h : checkIrr C a c = true) :\n    Irreducible C.toPolyK",
     "(c : IrrCert) :\n    Irreducible C.toPolyK",
     "a stronger, false statement (y² − x²)"),
    ("S1 over ℚ[x] instead of ℚ(x)",
     "    Irreducible C.toPolyK ",
     "    Irreducible C.toPoly ",
     "a different statement than signed off"),
    ("S1 with a implicit",
     "theorem irreducible_of_checkIrr (C : Curve) (a : ℚ)",
     "theorem irreducible_of_checkIrr (C : Curve) {a : ℚ}",
     "a binder kind (only #same_binders catches it)"),
    ("S3 without the integrality hypothesis",
     "(z : FF C) (hz : IsIntegral (Polynomial ℚ) z)\n    (hk :",
     "(z : FF C)\n    (hk :",
     "a stronger, false statement (z = 1/p)"),
    ("S3 without the p-power hypothesis",
     "(hz : IsIntegral (Polynomial ℚ) z)\n    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C",
     "(hz : IsIntegral (Polynomial ℚ) z) : z ∈ B.span C",
     "a stronger, false statement (local maximality is not global)"),
    ("S3 with z implicit",
     "    (z : FF C) (hz : IsIntegral (Polynomial ℚ) z)\n    (hk :",
     "    {z : FF C} (hz : IsIntegral (Polynomial ℚ) z)\n    (hk :",
     "a binder kind (only #same_binders catches it)"),
    ("S4 from the local check only",
     "(h : checkMax C B c = true) :\n    B.span C =",
     "(h : checkMaxAt C B c = true) :\n    B.span C =",
     "a stronger, false statement (maximal at p only)"),
    ("S4 as an inclusion",
     "    B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by",
     "    B.span C ≤ (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by",
     "a weaker statement than signed off"),
    ("S5 irreducibility over ℚ[t]",
     "theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by",
     "theorem irreducible_atInf : Irreducible C.atInf.toPoly := by",
     "a different statement than signed off"),
    ("S5 with x ↦ t",
     "∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧",
     "∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = xF C.atInf ∧",
     "a different, false statement"),
    ("S5 with the wrong exponent",
     "((xF C.atInf) ^ C.infExp)⁻¹ := by",
     "((xF C.atInf) ^ (C.infExp + 1))⁻¹ := by",
     "a different, false statement"),
    ("S6 without the place check",
     "(w : PlaceW) (h : checkPlace C B π w = true) :\n    ∃ ε",
     "(w : PlaceW) :\n    ∃ ε",
     "a stronger, false statement (a witness not on the curve)"),
    ("S6 with a weaker conclusion",
     "      IsExpansion C w (RingEquiv.refl _) ε := by",
     "      (IsExpansion C w (RingEquiv.refl _) ε ∨ True) := by",
     "a weaker statement than signed off"),
    ("S6 with π implicit",
     "theorem exists_expansion (B : OrderBasis) (π : PQ)",
     "theorem exists_expansion (B : OrderBasis) {π : PQ}",
     "a binder kind (only #same_binders catches it)"),
    ("S7 without the maximality check",
     "theorem place_ideal (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (π : PQ)",
     "theorem place_ideal (B : OrderBasis) (mc : MaxCert) (π : PQ)",
     "a stronger statement than signed off"),
    ("S7 with ramification index e + 1",
     "      P.ramificationIdx (Polynomial ℚ) = w.e ∧",
     "      P.ramificationIdx (Polynomial ℚ) = w.e + 1 ∧",
     "a different, false statement"),
    ("S7 without the valuation clause",
     "IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧",
     "IsExpansion C w (RingEquiv.refl _) ε ∧ P.IsMaximal ∧",
     "a weaker statement than signed off"),
    ("S7 with π implicit",
     "(hB : checkMax C B mc = true) (π : PQ)\n    (w : PlaceW) (h : checkPlace C B π w = true) :\n    ∃ (ε",
     "(hB : checkMax C B mc = true) {π : PQ}\n    (w : PlaceW) (h : checkPlace C B π w = true) :\n    ∃ (ε",
     "a binder kind (only #same_binders catches it)"),
    ("S8 without injectivity",
     "    ∃ P : Fin fw.places.length → Ideal (OC C),\n      Function.Injective P ∧\n",
     "    ∃ P : Fin fw.places.length → Ideal (OC C),\n",
     "a weaker statement than signed off"),
    ("S8 without completeness",
     "      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →\n        ∃ i, Q = P i := by",
     "      True := by",
     "a weaker statement than signed off"),
    ("S8 from the local check only",
     "theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)",
     "theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMaxAt C B mc = true)",
     "a different statement than signed off"),
    ("S8 with fw implicit",
     "(hB : checkMax C B mc = true)\n    (fw : FibreW) (h : checkFibre C B fw = true) :",
     "(hB : checkMax C B mc = true)\n    {fw : FibreW} (h : checkFibre C B fw = true) :",
     "a binder kind (only #same_binders catches it)"),
    ("S9 without the fibre being t",
     "(hB : checkMaxAt C.atInf B mc = true) (fw : FibreW) (hπ : fw.π = pX)",
     "(hB : checkMaxAt C.atInf B mc = true) (fw : FibreW)",
     "a stronger, false statement (a fibre over another point)"),
    ("S9 with hp restored",
     "(hB : checkMaxAt C.atInf B mc = true) (fw : FibreW) (hπ : fw.π = pX)",
     "(hB : checkMaxAt C.atInf B mc = true) (hp : mc.p = pX) (fw : FibreW) (hπ : fw.π = pX)",
     "a weaker statement than the amended one (v3: hp dropped)"),
    ("S9 with x ↦ t",
     "        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧",
     "        ε (φ (xF C)) = (fw.places.get i).xSeries) ∧",
     "a different, false statement"),
    ("S9 with the wrong inertia degree",
     "        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree) ∧",
     "        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree + 1) ∧",
     "a different, false statement"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem irreducible_of_checkIrrQ (g', 'theorem  irreducible_of_checkIrrQ (g')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr25Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr25_statements-", dir=SCRATCH))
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
        print("Adr25Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr25Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
