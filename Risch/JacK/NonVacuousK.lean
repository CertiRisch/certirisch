import Risch.JacK.DivFactsT9

/-!
# ADR 0027 T22: T8's hypotheses are satisfiable (as ADR 0023's V21)

The instance: Appendix B's path-test input `∫ dx/((x − 1)·y)` on `y² = x⁵ − x + 1` with its residue
witnesses `res0` (`checkRes`, by the kernel), `p = 3` (good reduction), and the rational point
`(7/9, 173/243)` (`(7/9)⁵ − 7/9 + 1 = (173/243)²`): `X = (x − 7/9, 173/243)`, of degree `1 ≤ g = 2`.
`kcheck` passes at `e = (3, 0, 1, 0)` (by the kernel, `decide +kernel`; no `native_decide`, rule 3),
so `kcheck_facts`, T7 (`kcheck_pattern`) and `kcheck_hcen` give every hypothesis of `kernel_K` except
principality. (`X`'s root has `‖7/9‖₃ = 9 > 1`: the pattern and `hcen` hold with no integral root;
ADR 0027 v2's suggested `29·D` also passes `kcheck` (Appendix B) but its witness has 600-digit
coefficients.) `X` is rational, so any embedding `ℚ(√−2) → ℚ̄_3` serves.
-/

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

namespace NonVacuousK

local notation "X" => Lvl.x 0

/-- The input built from `P` and the integrand (as Appendix B's `inp`). -/
def inpOf (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

def sP : Lvl 0 := (1600/2869 : ℚ) * X ^ 3 + (2000/2869 : ℚ) * X ^ 2 + (2500/2869 : ℚ) * X +
  (3125/2869 : ℚ)
def tP : Lvl 0 := (-320/2869 : ℚ) * X ^ 4 + (-400/2869 : ℚ) * X ^ 3 + (-500/2869 : ℚ) * X ^ 2 +
  (-625/2869 : ℚ) * X + (256/2869 : ℚ)

/-- Appendix B's residue witnesses for `i0`. -/
def res0 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩

/-- `∫ dx/((x − 1)·y)` on `y² = x⁵ − x + 1`. -/
def i0 : HypInput := inpOf (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat (-1))) .y))

instance : Fact (¬ IsSquare res0.d) := QF.fact_not_isSquare (by decide)

instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

/-- `X = (x − 7/9, 173/243)`. -/
def X1 : MP (QF (-2)) := ⟨ofList ([-7/9, 1].map fun q : ℚ => (q : QF (-2))),
  ofList ([173/243].map fun q : ℚ => (q : QF (-2)))⟩

/-- The embedding data at `p = 3` (rational `X`: `s`, `k`, `sk` are irrelevant). -/
abbrev e3 : PEmb := ⟨3, 0, 1, 0⟩

instance : Fact (Nat.Prime e3.p) := ⟨by decide⟩

/-- The producer's witnesses (`kprod i0.P e3 X1`). -/
def w1 : KWit := ⟨[], [(81/49, 0)], [2, 1, 2, 1], [1, 2, 1, 2, 1]⟩

theorem checkRes_i0 : checkRes i0 res0 = true := by decide +kernel

theorem kcheck_X1 : kcheck i0.P e3 X1 w1 = true := by decide +kernel

theorem ratMP_X1 : ratMP X1 = true := by decide +kernel

theorem pembOK_e3 : pembOK (-2) true e3 = true := by decide +kernel

end NonVacuousK

section Statements

open Classical

open NonVacuousK in
/-- **T22 (non-vacuity of T8's hypotheses; as ADR 0023's V21).** At `p = 3` there are an input with
checked residue witnesses and good reduction, a realization over `ℚ̄_3`, an embedding and a valid
reduced `X` with `1 ≤ deg X ≤ g` and the disc pattern (v2, review L-1: e.g. `X = 29·D` on
`y² = x⁵ − x + 1`, of degree 2): every hypothesis of `kernel_K` except principality is
satisfiable. -/
theorem kernel_K_nonvacuous :
    ∃ (inp : HypInput) (res : TorCert) (hres : checkRes inp res = true)
      (_ : Fact (¬ IsSquare res.d)) (L : Type) (_ : Field L) (_ : Differential L)
      (_ : Algebra (PadicAlgCl 3) L) (R : HypRealization inp (PadicAlgCl 3) L)
      (σ : QF res.d →+* PadicAlgCl 3) (X : MP (QF res.d)),
      GoodRed 3 inp.P ∧ X.Valid (polyQF res.d inp.P) ∧ X.u.natDegree ≤ genus inp.P ∧
      1 ≤ X.u.natDegree ∧ (ratMP X = true ∨ ∃ r : ℚ_[3], σ (QF.ω res.d) = (r : PadicAlgCl 3)) ∧
      K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v) ∧
      (∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[3], ‖α - (c : PadicAlgCl 3)‖ < 1) := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ :=
    exists_hypRealization (checkCurve_of_checkRes checkRes_i0) (PadicAlgCl 3)
  obtain ⟨hgood, hXv, hdeg, hX0⟩ := kcheck_facts kcheck_X1
  obtain ⟨σ, hag, -⟩ := exists_sigmaK (X := X1) true pembOK_e3 fun _ => ratMP_X1
  exact ⟨i0, res0, checkRes_i0, inferInstance, L, i1, i2, i3, R, σ, X1, hgood, hXv, hdeg, hX0,
    Or.inl ratMP_X1, kcheck_pattern kcheck_X1 σ hag, kcheck_hcen kcheck_X1 σ hag⟩

end Statements

end Risch.JacK
