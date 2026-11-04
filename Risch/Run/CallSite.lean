import Risch.Run.SideSpec
import Risch.Monomial.Normal

/-!
# Call-site degree facts for the root-sum producer (ADR 0005 P10c status 9)

At the only call of `rootSumsB` (in `logPartB`), `a` is a remainder modulo `d` and `B = Dd` with
`d` monic in a primitive extension, so both have degree below `deg d`: the hypotheses that the
revised `dynGcd_ne_fail` and `rootSumsB_isSome` take.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **`deg (Dd) < deg d` for monic `d`** (primitive case, any `η₀`): the top coefficient is `1`,
whose derivative is `0`. -/
theorem polyDM_C_natDegree_lt (η₀ : K) (d : Poly K) (hd : d.leadingCoeff = 1)
    (h1 : 1 ≤ d.natDegree) :
    (Poly.polyDM (CompPoly.CPolynomial.C η₀) d).natDegree < d.natDegree := by
  rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly d,
    Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly]
  set q := CompPoly.CPolynomial.toPoly d
  have hq : q.Monic := by rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hd
  have hn : 1 ≤ q.natDegree := by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h1
  by_cases h0 : Differential.implicitDeriv (Polynomial.C η₀) q = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Risch.coeff_implicitDeriv_C, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree
    < m + 1), zero_mul, mul_zero, add_zero]
  rcases (show q.natDegree ≤ m by exact_mod_cast hm).lt_or_eq with hlt | heq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Derivation.map_zero]
  · rw [← heq, ← Polynomial.leadingCoeff, hq.leadingCoeff, Derivation.map_one_eq_zero]

/-- **The call-site degrees** (status 9): `deg a < deg d` and `deg B < deg d` when `deg d ≥ 1`. -/
theorem logInputs_deg_lt [ToRat K] [FastResultant K] (η₀ : K) (f : Frac K)
    (h1 : 1 ≤ (logInputs η₀ f).2.2.1.natDegree) :
    (logInputs η₀ f).1.natDegree < (logInputs η₀ f).2.2.1.natDegree ∧
      (logInputs η₀ f).2.1.natDegree < (logInputs η₀ f).2.2.1.natDegree := by
  refine ⟨?_, polyDM_C_natDegree_lt η₀ _ (logInputs_den_monic η₀ f) h1⟩
  set h := (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).2.1
  show (CompPoly.CPolynomial.modU h.num h.den).natDegree < h.den.natDegree
  have hd0 : h.den ≠ 0 := h.den_ne_zero
  rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly h.den,
    CompPoly.CPolynomial.modU_toPoly _ _ hd0]
  exact Polynomial.natDegree_mod_lt _ (by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact Nat.one_le_iff_ne_zero.mp h1)

end Risch.Run
