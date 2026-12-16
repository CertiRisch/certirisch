import Risch.Rational.PolyDivCsimp
import CompPoly.Univariate.ToPoly
import CompPoly.Univariate.Deriv
import CompPoly.Univariate.DivisionCorrectness
import CompPoly.Univariate.EuclideanAlgorithm

/-!
# Executable polynomials

Mathlib's `Polynomial` is noncomputable, so the executable integrator computes
with CompPoly's `CPolynomial` (ADR 0003). This file is the narrow interface
through which the rest of the project uses it. If CompPoly is ever replaced,
only this file and the bridge lemmas it names should change.

The correspondence with Mathlib is `CompPoly.CPolynomial.toPoly`. The bridge
lemmas the project relies on are audited by `scripts/check_axioms.sh` (see
`Test/Axioms.lean`):

* `CompPoly.CPolynomial.ringEquiv`, `toPoly_injective`, `toPoly_add`,
  `toPoly_mul`, `toPoly_one`, `toPoly_pow`, `toPoly_sub`, `toPoly_zero`, `C_toPoly` —
  ring structure;
* `CompPoly.CPolynomial.leadingCoeff_toPoly`, `natDegree_toPoly` — leading
  coefficient and degree;
* `CompPoly.CPolynomial.derivative_toPoly` — derivative;
* `CompPoly.CPolynomial.div_toPoly_eq_div`, `mod_toPoly_eq_smul_mod` —
  division with remainder;
* `CompPoly.CPolynomial.xgcd_toPoly_eq_xgcd`,
  `gcdMonic_toPoly_eq_normalize_gcd` — gcd and Bézout coefficients.
* `CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate` — Lagrange
  interpolation.
-/

namespace Risch

/-- Executable polynomials over `K`: CompPoly's canonical dense
representation (coefficient arrays with no trailing zeros). -/
abbrev Poly (K : Type*) [Zero K] := CompPoly.CPolynomial K

end Risch
