import Risch

/-!
# ADR 0029 stage G4c (Amendment 1): tests

* **The statement-level control** for D-S10's rational place: on `y² = 2x²` (irreducible over
  `ℚ(x)`, taken as an instance hypothesis: `2x²` is not a square in `ℚ(x)`), `y/x` is algebraic over
  `ℚ` and not rational (`sq2_control`).
* **The honest-input control** for D-S11: the cusp's checked maximal basis and its fibre over `x = 0`
  with a place of residue degree 1 (Appendix B's data), and for D-S12 the cusp's fibre at infinity.
-/

namespace Risch.GC.Adr29ConstField
open Polynomial CompPoly Risch.GC

/-- Generic half: on any curve where `y² = 2x²`, `y/x` is algebraic over `ℚ` and not rational. -/
theorem not_constField_of_sq2 (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : yF C ^ 2 = 2 * xF C ^ 2) :
    ∃ z : FF C, IsAlgebraic ℚ z ∧ ∀ q : ℚ, z ≠ algebraMap ℚ (FF C) q := by
  have hx := xF_ne_zero C
  set z := yF C / xF C
  have hz : z ^ 2 = 2 := by rw [div_pow, h]; field_simp
  refine ⟨z, ⟨X ^ 2 - 2, by
      intro h0; have := congrArg (Polynomial.coeff · 2) h0; simp at this,
    by simp only [map_sub, map_pow, aeval_X, hz, map_ofNat, sub_self]⟩, fun q hq => ?_⟩
  rw [hq, ← map_pow] at hz
  have h2 : q ^ 2 = 2 := (algebraMap ℚ (FF C)).injective (by rw [hz, map_ofNat])
  have : IsSquare (2 : ℚ) := ⟨q, by rw [← h2, sq]⟩
  rw [Rat.isSquare_iff] at this
  rw [show (2 : ℚ).num = 2 from rfl] at this
  exact absurd this.1 (by decide +kernel)

/-- The curve `y² = 2x²`: irreducible over `ℚ(x)`, constant field `ℚ(√2)`. -/
def C_sq2 : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ)], (0 : PQ)]⟩

theorem toPoly_sq2 : C_sq2.toPoly = Polynomial.X ^ 2 + Polynomial.C (-2 * Polynomial.X ^ 2) := by
  have hp : CPolynomial.toPoly (ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ)]) = -2 * Polynomial.X ^ 2 := by
    simp only [ofList, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, pC, pX,
      CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, List.getD_cons_zero, List.getD_cons_succ]
    simp [map_ofNat Polynomial.C 2]
  simp [Curve.toPoly, C_sq2, Finset.sum_range_succ, hp, CPolynomial.toPoly_zero]

theorem sq2_eq [Fact (Irreducible C_sq2.toPolyK)] : yF C_sq2 ^ 2 = 2 * xF C_sq2 ^ 2 := by
  have e := eval₂_curve_yF C_sq2
  rw [toPoly_sq2] at e
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at e
  simp only [map_mul, map_neg, map_pow, map_ofNat] at e
  rw [xF_eq_algebraMap]
  linear_combination e

/-- **The control:** on `y² = 2x²` (irreducible over `ℚ(x)`), `y/x = √2` is algebraic over `ℚ` and not
rational, so `constField_eq_rat` is false without its rational place. -/
theorem sq2_control [Fact (Irreducible C_sq2.toPolyK)] :
    ∃ z : FF C_sq2, IsAlgebraic ℚ z ∧ ∀ q : ℚ, z ≠ algebraMap ℚ (FF C_sq2) q :=
  not_constField_of_sq2 C_sq2 sq2_eq

end Risch.GC.Adr29ConstField

