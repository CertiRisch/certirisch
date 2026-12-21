import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Risch.Lint.DroppedHyp

/-!
# Quadratic constant fields (ADR 0012, Part Q, stage S2)

* **E4** `QF d = ℚ(√d)`: Mathlib's computable `QuadraticAlgebra ℚ d 0`, a field under
  `Fact (¬ IsSquare d)` (`QuadraticAlgebra.instField`), with `QF.ω d = √d`. It is algebraic over
  `ℚ` by instance search (`QuadraticAlgebra.instFinite`, `Algebra.IsAlgebraic.of_finite`).
* `QF.fact_not_isSquare`: the `Fact` for a given `d`, by `decide` on the numerator and
  denominator (`Rat.isSquare_iff`).
* **K0** `deriv_eq_zero_of_isAlgebraic`: in a differential field of characteristic `0`, an element
  algebraic over `ℚ` is a constant. The `ℤ`-derivation is `ℚ`-linear (`map_rat_smul`), so it is a
  `ℚ`-derivation, and differentiating `p(a) = 0` for `a`'s minimal polynomial `p` gives
  `p′(a)·a′ = 0` (`Derivation.map_aeval`), with `p′(a) ≠ 0` because `p` is separable in
  characteristic `0`. (The signed-off plan's route through `ℤ[X]` is not needed.)
-/

universe u

namespace Risch

open scoped Differential

/-- **E4.** `ℚ(√d)` as `ℚ[ω]/(ω² − d)`: Mathlib's computable `QuadraticAlgebra`, a field under
`Fact (¬ IsSquare d)` (`QuadraticAlgebra.instField`). -/
abbrev QF (d : ℚ) : Type := QuadraticAlgebra ℚ d 0

/-- `√d` itself. -/
def QF.ω (d : ℚ) : QF d := ⟨0, 1⟩

/-- A non-square `d`, decided on its numerator and denominator. -/
theorem QF.fact_not_isSquare {d : ℚ}
    (h : ¬ (IsSquare d.num ∧ IsSquare (d.den : ℤ))) : Fact (¬ IsSquare d) :=
  ⟨by rw [Rat.isSquare_iff]; exact_mod_cast h⟩

/-- **K0 (constants).** In a differential field of characteristic `0`, an element algebraic over
`ℚ` is a constant. -/
theorem deriv_eq_zero_of_isAlgebraic {L : Type u} [Field L] [CharZero L] [Differential L]
    {a : L} (ha : IsAlgebraic ℚ a) : a′ = 0 := by
  let D0 : Derivation ℤ L L := Differential.deriv
  let D : Derivation ℚ L L :=
    { toFun := D0
      map_add' := D0.map_add
      map_smul' := fun c b => map_rat_smul D0 c b
      map_one_eq_zero' := D0.map_one_eq_zero
      leibniz' := D0.leibniz }
  have h0 : Polynomial.aeval a (minpoly ℚ a) = 0 := minpoly.aeval ℚ a
  have hne : Polynomial.aeval a (Polynomial.derivative (minpoly ℚ a)) ≠ 0 :=
    (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  have hd := D.map_aeval (minpoly ℚ a) a
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left hne

end Risch
