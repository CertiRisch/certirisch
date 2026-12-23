import Risch.Analytic.QI.Lower
import Risch.Analytic.QI.RealFormK
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# ADR 0076 Q1 tests: the fragment, the lowering, and the κ-reading

- `InQI` and `lowerQ` on inputs in and out of the fragment (the draft's guards).
- T0-agree: on T0's class over `QI`, `lowerQ` is T0's signed encoding `T0Expr.toK`.
- The reading is not vacuous: `sinQ` reads as `sin` and `cosQ` as `cos` for **both** embeddings of `ℚ(i)` (`σC` and
  its conjugate), at a point where they differ from each other and from `0`; the conjugate embedding reads `ι` as `−I`.
-/

set_option autoImplicit false

namespace Risch.Analytic.QI.Q1Tests

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.QI

def X : DExpr := .x
def lin (q : ℚ) : DExpr := .mul (.rat q) .x

/-! ## QI-D1, QI-D2 -/

#guard InQI (.tan (.log X)) == true
#guard InQI (.exp (.sin (.mul X X))) == true
#guard InQI (.mul X .pi) == false
#guard InQI (.rpow X (1 / 2)) == false
#guard InQI (.arctan X) == true   -- ADR 0076 §13
#guard InQI (.arcsin X) == false
#guard InQI (.abs X) == false
#guard InQI (.param 0) == false
#guard (lowerQ ιI (.sin .pi)).isNone
#guard (lowerQ ιI (.sin (.log X))).isSome
#guard (lowerQ ιI (.mul (.exp X) (.csc (.zpow X (-2))))).isSome

/-- T0's class inside `DExpr`. -/
def embT0 : Risch.Trig.T0.T0Expr → DExpr
  | .rat q => .rat q
  | .sin q => .sin (lin q) | .cos q => .cos (lin q) | .tan q => .tan (lin q)
  | .cot q => .cot (lin q) | .sec q => .sec (lin q) | .csc q => .csc (lin q)
  | .add a b => .add (embT0 a) (embT0 b) | .mul a b => .mul (embT0 a) (embT0 b)
  | .neg a => .neg (embT0 a) | .inv a => .inv (embT0 a) | .zpow a k => .zpow (embT0 a) k

/-! T0-agree (over `QI`). -/
#guard lowerQ (K := QI) ι (embT0 (.sin 2)) == some (Risch.Trig.T0.T0Expr.toK (.sin 2))
#guard lowerQ (K := QI) ι (embT0 (.cos (1 / 2))) == some (Risch.Trig.T0.T0Expr.toK (.cos (1 / 2)))
#guard lowerQ (K := QI) ι (embT0 (.tan 3)) == some (Risch.Trig.T0.T0Expr.toK (.tan 3))
#guard lowerQ (K := QI) ι (embT0 (.cot 1)) == some (Risch.Trig.T0.T0Expr.toK (.cot 1))
#guard lowerQ (K := QI) ι (embT0 (.add (.sec 1) (.mul (.rat 2) (.zpow (.csc 3) (-2))))) ==
  some (Risch.Trig.T0.T0Expr.toK (.add (.sec 1) (.mul (.rat 2) (.zpow (.csc 3) (-2)))))
-- a negative control for the comparison: sin and cos are not confused
#guard lowerQ (K := QI) ι (embT0 (.sin 2)) != some (Risch.Trig.T0.T0Expr.toK (.cos 2))

/-! ## The κ-reading on both embeddings (QI-L's hypothesis `κ ι² = −1`, QI-CJ) -/

/-- The conjugate embedding. -/
noncomputable def σC' : QI →+* ℂ := (starRingEnd ℂ).comp σC

theorem σC'_ι : σC' ι = -Complex.I := by simp [σC', σC_ι]

theorem hσ : σC ι * σC ι = -1 := by rw [σC_ι, Complex.I_mul_I]
theorem hσ' : σC' ι * σC' ι = -1 := by rw [σC'_ι, neg_mul_neg, Complex.I_mul_I]

/-- The two embeddings differ on `ι` (so the "either embedding" tests are two tests). -/
theorem σC_ne : σC ι ≠ σC' ι := by
  rw [σC_ι, σC'_ι]; intro h
  have := congrArg Complex.im h; simp at this; norm_num at this

theorem sin_σC (z : ℂ) : cvalP σC (sinQ ι .x) z = Complex.sin z := cvalP_sinQ σC ι hσ .x z
theorem sin_σC' (z : ℂ) : cvalP σC' (sinQ ι .x) z = Complex.sin z := cvalP_sinQ σC' ι hσ' .x z
theorem cos_σC (z : ℂ) : cvalP σC (cosQ ι .x) z = Complex.cos z := cvalP_cosQ σC ι hσ .x z
theorem cos_σC' (z : ℂ) : cvalP σC' (cosQ ι .x) z = Complex.cos z := cvalP_cosQ σC' ι hσ' .x z

/-- Not vacuous: `sinQ` and `cosQ` read differently at `0`. -/
theorem sin_ne_cos : cvalP σC (sinQ ι .x) 0 ≠ cvalP σC (cosQ ι .x) 0 := by
  rw [sin_σC, cos_σC]; simp

/-- Without `κ ι² = −1` the transfer fails: over `ℚ` with `ι = 1` (so `κ ι = 1`), `sinQ` reads as `sinh`, not
`sin`. -/
theorem sinQ_one (z : ℂ) : cvalP (Rat.castHom ℂ) (sinQ (1 : ℚ) .x) z = Complex.sinh z := by
  simp [sinQ, cvalP, Complex.sinh]; ring

theorem sinQ_one_ne : cvalP (Rat.castHom ℂ) (sinQ (1 : ℚ) .x) 1 ≠ Complex.sin 1 := by
  rw [sinQ_one]
  have h1 : Real.sin 1 < 1 := by simpa using Real.sin_lt one_pos
  have h2 : (1 : ℝ) < Real.sinh 1 := Real.self_lt_sinh_iff.2 one_pos
  intro h
  have h' : ((Real.sinh 1 : ℝ) : ℂ) = ((Real.sin 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sinh, Complex.ofReal_sin]; simpa using h
  have := Complex.ofReal_injective h'
  linarith

end Risch.Analytic.QI.Q1Tests
