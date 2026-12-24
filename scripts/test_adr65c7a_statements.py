"""Negative control for Test/Adr65C7aStatements.lean (run: python3 scripts/test_adr65c7a_statements.py).

`Test/Adr65C7aStatements.lean` restates ADR 0065 C7a's signed texts (§29.7 v2.1 and §29.8, signed 2026-12-19) verbatim,
each proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders` comparisons, and pins the
signed definitions' bodies. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below
must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. A copy of
`scripts/test_adr65_statements.py`'s driver (logic unchanged). Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr65c7a_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for inspection when
it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C7aStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("bridge3 without the source check",
     "    (hs : checkSrc3 p inp = true) :\n    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),\n      letI : Differential K := restrictDifferential K hK\n      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧\n        (HasElementaryIntegralAnyConstants",
     "    :\n    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),\n      letI : Differential K := restrictDifferential K hK\n      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧\n        (HasElementaryIntegralAnyConstants",
     "a stronger, false statement (a forged input: the curve need not be e's)"),
    ("bridge3 with C implicit",
     "theorem bridge3 {L : Type} [Field L] [Differential L] (C : Type)",
     "theorem bridge3 {L : Type} [Field L] [Differential L] {C : Type}",
     "a binder kind (only #same_binders catches it)"),
    ("reads_of_sound without its soundness hypothesis",
     "    (hs : checkSrc3 p inp = true) (r : AlgResult2 inp)\n    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']\n      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :\n    Reads C S X e r := by",
     "    (hs : checkSrc3 p inp = true) (r : AlgResult2 inp) :\n    Reads C S X e r := by",
     "a stronger, false statement (any answer would read about e)"),
    ("runC7a_reads without hdef",
     "    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) :\n    Reads C S X e (runC7a inp) := by",
     "    (p : XYProblem) (hp : toXY e = some p) (inp : AlgInput) (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) :\n    Reads C S X e (runC7a inp) := by",
     "a stronger, false statement (e need not be defined at X)"),
    ("runC7a_sound for an arbitrary result",
     "[Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (runC7a inp).Holds R := by",
     "[Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : AlgResult2 inp) : r.Holds R := by",
     "a stronger, false statement"),
    ("runC7a_refused for any reason",
     "theorem runC7a_refused (inp : AlgInput) (why : AlgRefuse) (h : runC7a inp = .refused why) :",
     "theorem runC7a_refused (inp : AlgInput) (why : AlgRefuse) :",
     "a stronger, false statement"),
    ("runC7a_refused with genus 1",
     "why.Meaning (fun inp => Risch.GC.C6c.SC inp ∧ Risch.GC.C6c.genusMC inp = 0) inp := by",
     "why.Meaning (fun inp => Risch.GC.C6c.SC inp ∧ Risch.GC.C6c.genusMC inp = 1) inp := by",
     "a different statement (the class is genus 0)"),
    ("nonvacuous13 without definedness",
     "IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e13.subterms, y = s.eval S X}) = ⊤ ∧ e13.Defined S X := by",
     "IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e13.subterms, y = s.eval S X}) = ⊤ := by",
     "a weaker statement than signed off (§29.7 amendment 1: the full conjunction)"),
    ("monic_reads without x′ = 1",
     "    [Algebra C L] [CharZero L] (x y : L) (hx : x′ = 1)\n    (hF : ((List.range F.length).map fun i =>\n      (CPolynomial.toPoly (F.getD i 0)).eval₂",
     "    [Algebra C L] [CharZero L] (x y : L)\n    (hF : ((List.range F.length).map fun i =>\n      (CPolynomial.toPoly (F.getD i 0)).eval₂",
     "a stronger, false statement (a(x) may vanish when x is a constant)"),
    ("curveOf_toPoly with + T",
     "    (curveOf p).toPoly = X ^ p.n - Polynomial.C (τ (curveT p)) := by",
     "    (curveOf p).toPoly = X ^ p.n + Polynomial.C (τ (curveT p)) := by",
     "a false statement"),
    ("pow_Qy_eq_T without Q ≠ 0",
     "    (hQ : (τ p.a.1.den).eval₂ (algebraMap ℚ L) x ≠ 0)\n",
     "",
     "a stronger, false statement (at Q(x) = 0, P/Q is 0 in a field)"),
    ("checkSrc3_quot without the check",
     "theorem checkSrc3_quot {p : XYProblem} {inp : AlgInput} (hs : checkSrc3 p inp = true) :",
     "theorem checkSrc3_quot {p : XYProblem} {inp : AlgInput} :",
     "a stronger, false statement"),
    ("checkSrc3_quot with a square of the curve",
     "Polynomial.C (τ inp.den) * K.toPolyY Np = q * (curveOf p).toPoly := by",
     "Polynomial.C (τ inp.den) * K.toPolyY Np = q * (curveOf p).toPoly ^ 2 := by",
     "a stronger, false statement"),
    ("monicModel_spec without a ≠ 0",
     "    3 ≤ F.length ∧ a = F.getD (F.length - 1) 0 ∧ a ≠ 0 ∧ inp.C",
     "    3 ≤ F.length ∧ a = F.getD (F.length - 1) 0 ∧ inp.C",
     "a weaker statement than signed off"),
    ("monicModel_spec with a^n instead of a^(n−1)",
     "inp.C.toPoly.comp (Polynomial.C (τ a) * X) = Polynomial.C (τ a ^ (F.length - 2)) * K.toPolyY F ∧",
     "inp.C.toPoly.comp (Polynomial.C (τ a) * X) = Polynomial.C (τ a ^ (F.length - 1)) * K.toPolyY F ∧",
     "a false statement"),
    ("toXY_g0_root with the square root",
     "∃ (y : L) (θ : ℕ → L), y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (A.eval S X)) ∧",
     "∃ (y : L) (θ : ℕ → L), y = S.E ((((2 : ℚ)⁻¹ : ℚ) : L) * S.Lg (A.eval S X)) ∧",
     "a different, false statement (the branch is the n-th root)"),
    ("rOfXY_value without rDen(x) ≠ 0",
     "    (hd : XYDef x y θ r) (hr : (τ rDen).eval₂ (algebraMap ℚ L) x ≠ 0) :",
     "    (hd : XYDef x y θ r) :",
     "a stronger, false statement"),
    ("rOfXY_value without definedness",
     "    (hd : XYDef x y θ r) (hr : (τ rDen).eval₂ (algebraMap ℚ L) x ≠ 0) :",
     "    (hr : (τ rDen).eval₂ (algebraMap ℚ L) x ≠ 0) :",
     "a stronger, false statement (an inverse of zero)"),
    # body pins
    ("checkSrc3 body without the degree comparison",
     "  (decide (inp.C.n = (curveOf p).n) && decide (inp.C.low = (curveOf p).low) &&",
     "  (decide (inp.C.low = (curveOf p).low) &&",
     "a different definition (§29.7 amendment 2: the whole curve)"),
    ("runC7a body with M4 first",
     "  (match Risch.AlgC.M3.integrateM3 inp with\n  | .refused _ =>\n    match Risch.AlgC.M4.P8.integrateM4 inp with",
     "  (match Risch.AlgC.M4.P8.integrateM4 inp with\n  | .refused _ =>\n    match Risch.AlgC.M3.integrateM3 inp with",
     "a different definition (the signed order is M3, M4, MCcQ; MCc until route R's switch, MC0 until §29.15)"),
    ("runC7a body with the genus-0 run as the last step",
     "    | .refused _ => Risch.AlgCK.integrateMCcQ inp",
     "    | .refused _ => Risch.GC.C6c.integrateMC0 inp",
     "a different definition (the genus-0 run refuses genus ≥ 1; the old class C run was removed in ADR 0065 §28.59)"),
    ("Reads notElementary without the negation",
     "    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := rfl",
     "    HasElementaryIntegralAnyConstants L (e.eval S X) := rfl",
     "the opposite reading"),
    ("e13 with x⁵",
     "  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))\n    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3)))) := rfl",
     "  .mul (.mul (.zpow .x 5) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))\n    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3)))) := rfl",
     "a different integrand"),
    ("lpow 0 as [0]",
     "example (u : List PQ) : _root_.Risch.C7a.lpow u 0 = [1] := rfl",
     "example (u : List PQ) : _root_.Risch.C7a.lpow u 0 = [0] := rfl",
     "a different definition"),
    ("fracXY inv without the swap",
     "    pure (ma, na)) := rfl",
     "    pure (na, ma)) := rfl",
     "a different definition (1/a is not a)"),
    ("fracXY y as 1",
     "example : _root_.Risch.C7a.fracXY .y = some ([0, 1], [1]) := rfl",
     "example : _root_.Risch.C7a.fracXY .y = some ([1], [1]) := rfl",
     "a different definition"),
    ("checkR body without rDen ≠ 0",
     "  rDen != 0 && leqN (max lhs.length rhs.length) lhs rhs) := by",
     "  leqN (max lhs.length rhs.length) lhs rhs) := by",
     "a weaker check (the zero-rDen forgery passes)"),
    ("rOfXY body without the check",
     "  if _root_.Risch.C7a.checkR F A B rNum rDen q then some (rNum, rDen) else none) := rfl",
     "  some (rNum, rDen)) := rfl",
     "a different definition (the producer would be trusted)"),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem checkSrc3_quot {p : XYProblem}', 'theorem  checkSrc3_quot {p : XYProblem}')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C7aStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c7a_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C7aStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C7aStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
