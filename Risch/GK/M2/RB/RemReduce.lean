import Risch.AlgC.M2.RB.RemReduce
import Risch.GK.M2.RB.RemDefs

/-!
# ADR 0065 GK group 4 (over a field `K`): exact division by a monic divisor (for `bReduce`)

Ported from `Risch/AlgC/M2/RB/RemReduce.lean` (ADR 0065 §28.49, route R): `eq_mul_divByMonic` (the declaration of the
file in class C's completeness proof that is specific to `ℚ`), with a constant field `K` for `ℚ`; same proof.
`eVal_bReduce*` (on `superM1`/Eisenstein curves) are not in the run's closure. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M2

open CompPoly

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- Exact division by a monic `g` dividing `p` (`p %ₘ g = 0`): `p = g·(p /ₘ g)`. -/
lemma eq_mul_divByMonic {p g : Risch.Poly K} (hg : g.monic) (h : p.modByMonic g = 0) : p = g * p.divByMonic g := by
  apply CPolynomial.toPoly_injective
  have h1 := Polynomial.modByMonic_add_div (tp p) (tp g)
  have h2 := congrArg CPolynomial.toPoly h
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hg, CPolynomial.toPoly_zero] at h2
  rw [CPolynomial.toPoly_mul, CPolynomial.divByMonic_toPoly_eq_divByMonic _ _ hg]
  rw [h2, zero_add] at h1
  exact h1.symm

end Risch.GK.M2
