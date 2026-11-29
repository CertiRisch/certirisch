import Risch.G5.GoodPrime
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant
import Risch.G5.K.IntBasis
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3a: `ℚ[x, y]/(yⁿ − f)` is the maximal order when `f` is squarefree

`inR_of_regular`: an element of `FF C` regular at every finite place has coordinates in `ℚ[x]` in
the power basis `1, y, …, y^{n−1}`. It is integral over `ℚ[x]`; the discriminant `±nⁿ f^{n−1}` of
the power basis gives `c·f^{n−1}·z ∈ ℚ[x][y]` (`Algebra.discr_mul_isIntegral_mem_adjoin`), and
`yⁿ − f` is Eisenstein at every prime factor of the squarefree `f`, which removes the denominator
one prime at a time (`mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
lemma toPoly_monic : C.toPoly.Monic := by
  unfold Curve.toPoly
  refine Polynomial.monic_X_pow_add ?_
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  rw [Finset.mem_range] at hi
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast hi

lemma aeval_yF_toPoly : aeval (yF C) C.toPoly = 0 :=
  Risch.G5.K.aeval_yF_toPolyK C

lemma isIntegral_yF : IsIntegral ℚ[X] (yF C) :=
  ⟨C.toPoly, toPoly_monic C, by rw [← aeval_def]; exact aeval_yF_toPoly C⟩

omit [Fact (Irreducible C.toPolyK)] in
/-- `f` is squarefree: `s·f + t·f′ = 1`. -/
lemma squarefree_of_bezout (f : PQ) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : Squarefree (CPolynomial.toPoly f) :=
  Risch.G5.K.squarefree_of_bezoutK f ⟨gw.s, gw.t⟩ hgw

/-- The power basis `1, y, …, y^{n−1}` of `FF C` over `ℚ(x)`. -/
noncomputable abbrev pbY : PowerBasis (RatFunc ℚ) (FF C) :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible C.toPolyK).ne_zero

lemma pbY_gen : (pbY C).gen = yF C :=
  Risch.G5.K.pbY_genK C

/-- The discriminant of the power basis is `c·f^{n−1}` (`c = ±nⁿ`). -/
lemma discr_pbY {f : PQ} (hf : superF C = some f) :
    ∃ c : ℚ, c ≠ 0 ∧ Algebra.discr (RatFunc ℚ) (pbY C).basis =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c * CPolynomial.toPoly f ^ (C.n - 1)) :=
  Risch.G5.K.discr_pbYK C hf

/-- Removing a denominator whose prime factors divide `f`, one prime at a time (Eisenstein). -/
lemma mem_adjoin_of_smul {f : PQ} (hf : superF C = some f) (hsq : Squarefree (CPolynomial.toPoly f))
    (g : ℚ[X]) (hg : g ≠ 0) (hdiv : ∀ q : ℚ[X], Prime q → q ∣ g → q ∣ CPolynomial.toPoly f)
    (z : FF C) (hz : IsIntegral ℚ[X] z) (hmem : g • z ∈ Algebra.adjoin ℚ[X] {yF C}) :
    z ∈ Algebra.adjoin ℚ[X] {yF C} :=
  Risch.G5.K.mem_adjoin_of_smulK C hf hsq g hg hdiv z hz hmem

end Risch.G5

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

/-- **P3a (the bridge: integrality).** On `yⁿ = f` with `f` squarefree over `ℚ` (a Bézout pair),
an element regular at every finite place lies in `R`: `ℚ[x, y]/(yⁿ − f)` is the maximal order
(ADR 0029's `OC C` is the integral closure of `ℚ[x]`). -/
theorem inR_of_regular (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (z : FF C) (hz : ∀ v : HeightOneSpectrum (OC C), Place.val C (.inl v) z ≤ 1) :
    ∃ b : Fin C.n → Polynomial ℚ, InR C z b :=
  Risch.G5.K.inR_of_regularK C f hf ⟨gw.s, gw.t⟩ hgw z (by rw [Risch.K0.Wrap.placeVal_eq]; exact hz)

end Risch.G5
