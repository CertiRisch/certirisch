import Risch.G5.K.GoodPrime
import Risch.G5.K.RedDefs
import Risch.GC.K.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant

/-!
# K0-3 (G5 `IntBasis` over `K`), ADR 0038 P3a: `K[x, y]/(yⁿ − f)` is the maximal order when `f` is squarefree

`inR_of_regularK`: an element of `FF C` regular at every finite place has coordinates in `K[x]` in
the power basis `1, y, …, y^{n−1}`. It is integral over `K[x]`; the discriminant `±nⁿ f^{n−1}` of
the power basis gives `c·f^{n−1}·z ∈ K[x][y]` (`Algebra.discr_mul_isIntegral_mem_adjoin`), and
`yⁿ − f` is Eisenstein at every prime factor of the squarefree `f`, which removes the denominator
one prime at a time (`mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Polynomial IsDedekindDomain CompPoly

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
/-- On `yⁿ = f`, `C.toPoly = Yⁿ − f`. -/
lemma toPoly_of_superFK {f : (Poly K)} (hf : Risch.GC.K.superF C = some f) :
    C.toPoly = X ^ C.n - Polynomial.C (CPolynomial.toPoly f) := by
  unfold Risch.GC.K.superF at hf
  split_ifs at hf with h
  simp only [Option.some.injEq] at hf
  subst hf
  simp only [Bool.and_eq_true, Curve.Valid, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hlen⟩, hz⟩ := h
  unfold Curve.toPoly
  rw [sub_eq_add_neg, ← Polynomial.C_neg]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [List.getD_eq_getElem?_getD]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    have hil : i < C.low.length := by omega
    have hmem : C.low[i] ∈ C.low.drop 1 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 1, by simp; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    rw [List.getD_eq_getElem _ _ hil, hz _ hmem]
    simp
  · intro h0; simp at h0; omega

omit [Fact (Irreducible C.toPolyK)] in
lemma toPolyK_monicK : C.toPolyK.Monic := (Risch.GC.K.toPoly_monic C).map _

lemma aeval_yF_toPolyK : aeval (yF C) C.toPoly = 0 := by
  rw [← Polynomial.aeval_map_algebraMap (RatFunc K), yF]
  show aeval (AdjoinRoot.root C.toPolyK) C.toPolyK = 0
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
lemma minpoly_yFK : minpoly K[X] (yF C) = C.toPoly := by
  have hK : minpoly (RatFunc K) (yF C) = C.toPolyK := by
    rw [yF, AdjoinRoot.minpoly_root (Fact.out : Irreducible C.toPolyK).ne_zero,
      (toPolyK_monicK C).leadingCoeff, inv_one, map_one, mul_one]
  have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) (Risch.GC.K.isIntegral_yF C)
  rw [hK] at h2
  exact (Polynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K)) h2).symm

omit [Fact (Irreducible C.toPolyK)] in
/-- `Yⁿ − g` is Eisenstein at every prime factor of a squarefree `g`. -/
lemma isEisensteinAt_X_pow_subK (n : ℕ) (hn : 1 ≤ n) (g q : K[X]) (hq : Prime q) (hqg : q ∣ g)
    (hsq : Squarefree g) :
    (X ^ n - Polynomial.C g : K[X][X]).IsEisensteinAt (Ideal.span {q}) := by
  have hmon : (X ^ n - Polynomial.C g : K[X][X]).Monic := Polynomial.monic_X_pow_sub_C g (by omega)
  have hdeg : (X ^ n - Polynomial.C g : K[X][X]).natDegree = n := Polynomial.natDegree_X_pow_sub_C
  refine ⟨?_, ?_, ?_⟩
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    rw [hdeg] at hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega)]
    split_ifs with h0
    · rw [zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton]; exact hqg
    · simp
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega),
      if_pos rfl, zero_sub, Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    exact hq.not_isUnit (hsq q (by rwa [← sq]))

omit [Fact (Irreducible C.toPolyK)] in
/-- `f` is squarefree: `s·f + t·f′ = 1`. -/
lemma squarefree_of_bezoutK (f : (Poly K)) (gw : (GoodWK K))
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : Squarefree (CPolynomial.toPoly f) := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.separable_def]
  refine ⟨CPolynomial.toPoly gw.s, CPolynomial.toPoly gw.t, ?_⟩
  have := congrArg CPolynomial.toPoly hgw
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this

/-- The power basis `1, y, …, y^{n−1}` of `FF C` over `K(x)`. -/
noncomputable abbrev pbY : PowerBasis (RatFunc K) (FF C) :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible C.toPolyK).ne_zero

lemma pbY_genK : (pbY C).gen = yF C := AdjoinRoot.powerBasis_gen _

lemma minpoly_K_yFK : minpoly (RatFunc K) (yF C) = C.toPolyK := by
  rw [yF, AdjoinRoot.minpoly_root (Fact.out : Irreducible C.toPolyK).ne_zero,
    (toPolyK_monicK C).leadingCoeff, inv_one, map_one, mul_one]

/-- The discriminant of the power basis is `c·f^{n−1}` (`c = ±nⁿ`). -/
lemma discr_pbYK {f : (Poly K)} (hf : Risch.GC.K.superF C = some f) :
    ∃ c : K, c ≠ 0 ∧ Algebra.discr (RatFunc K) (pbY C).basis =
      algebraMap K[X] (RatFunc K) (Polynomial.C c * CPolynomial.toPoly f ^ (C.n - 1)) := by
  set F := CPolynomial.toPoly f
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hK : C.toPolyK = X ^ C.n - Polynomial.C (algebraMap K[X] (RatFunc K) F) := by
    rw [Curve.toPolyK, toPoly_of_superFK C hf, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hdim : (pbY C).dim = C.n := by
    rw [AdjoinRoot.powerBasis_dim, hK, Polynomial.natDegree_X_pow_sub_C]
  have hfr : Module.finrank (RatFunc K) (FF C) = C.n := by rw [(pbY C).finrank, hdim]
  have hc0 : C.toPolyK.coeff 0 = -(algebraMap K[X] (RatFunc K) F) := by
    rw [hK, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_pos rfl,
      if_neg (by omega), zero_sub]
  have hder : derivative C.toPolyK = Polynomial.C (C.n : RatFunc K) * X ^ (C.n - 1) := by
    rw [hK, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  have hNy : Algebra.norm (RatFunc K) (yF C) = (-1) ^ C.n * -(algebraMap K[X] (RatFunc K) F) := by
    rw [← pbY_genK, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, pbY_genK, minpoly_K_yFK, hc0,
      hdim]
  refine ⟨(-1) ^ (C.n * (C.n - 1) / 2) * (C.n : K) ^ C.n * ((-1) ^ C.n * -1) ^ (C.n - 1), ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_))
      (pow_ne_zero _ (by simp))
    exact_mod_cast (show C.n ≠ 0 by omega)
  · rw [Algebra.discr_powerBasis_eq_norm, pbY_genK, minpoly_K_yFK, hder, hfr,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow,
      Algebra.norm_algebraMap, hfr, hNy]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring

/-- Removing a denominator whose prime factors divide `f`, one prime at a time (Eisenstein). -/
lemma mem_adjoin_of_smulK {f : (Poly K)} (hf : Risch.GC.K.superF C = some f) (hsq : Squarefree (CPolynomial.toPoly f))
    (g : K[X]) (hg : g ≠ 0) (hdiv : ∀ q : K[X], Prime q → q ∣ g → q ∣ CPolynomial.toPoly f)
    (z : FF C) (hz : IsIntegral K[X] z) (hmem : g • z ∈ Algebra.adjoin K[X] {yF C}) :
    z ∈ Algebra.adjoin K[X] {yF C} := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  induction g using UniqueFactorizationMonoid.induction_on_prime generalizing z with
  | h₁ => exact absurd rfl hg
  | h₂ u hu =>
    obtain ⟨u, rfl⟩ := hu
    have := Subalgebra.smul_mem _ hmem (↑u⁻¹ : K[X])
    rwa [smul_smul, Units.inv_mul, one_smul] at this
  | h₃ a p ha hp ih =>
    have hpf : p ∣ CPolynomial.toPoly f := hdiv p hp (dvd_mul_right p a)
    have haz : IsIntegral K[X] (a • z) := hz.smul a
    have h1 : p ^ 1 • (a • z) ∈ Algebra.adjoin K[X] {(pbY C).gen} := by
      rw [pow_one, smul_smul, pbY_genK]; exact hmem
    have hE : (minpoly K[X] (pbY C).gen).IsEisensteinAt (Ideal.span {p}) := by
      rw [pbY_genK, minpoly_yFK, toPoly_of_superFK C hf]
      exact isEisensteinAt_X_pow_subK C.n (by omega) _ p hp hpf hsq
    have h2 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt hp
      (by rw [pbY_genK]; exact Risch.GC.K.isIntegral_yF C) haz h1 hE
    rw [pbY_genK] at h2
    exact ih ha (fun q hq hqa => hdiv q hq (dvd_mul_of_dvd_right hqa p)) z hz h2

end Risch.G5.K

namespace Risch.G5.K

open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Polynomial IsDedekindDomain CompPoly

/-- **P3a (the bridge: integrality).** On `yⁿ = f` with `f` squarefree over `K` (a Bézout pair),
an element regular at every finite place lies in `R`: `K[x, y]/(yⁿ − f)` is the maximal order
(ADR 0029's `Risch.GC.K.OC C` is the integral closure of `K[x]`). -/
theorem inR_of_regularK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K))
    (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (z : FF C) (hz : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.Place.val C (.inl v) z ≤ 1) :
    ∃ b : Fin C.n → Polynomial K, InRK C z b := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hsq := squarefree_of_bezoutK f gw hgw
  set F := CPolynomial.toPoly f
  have hF0 : F ≠ 0 := hsq.ne_zero
  -- `z` is integral over `K[x]`
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z hz
  have hzint : IsIntegral K[X] z := by rw [← ha]; exact a.2
  -- the discriminant clears the denominators up to `c·f^{n−1}`
  obtain ⟨c, hc, hdisc⟩ := discr_pbYK C hf
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (RatFunc K) (B := pbY C)
    (by rw [pbY_genK]; exact Risch.GC.K.isIntegral_yF C) hzint
  rw [hdisc, pbY_genK, algebraMap_smul] at h1
  have hmem := mem_adjoin_of_smulK C hf hsq _ (mul_ne_zero (Polynomial.C_ne_zero.2 hc)
    (pow_ne_zero _ hF0)) (fun q hq hqd => hq.dvd_of_dvd_pow
      ((Polynomial.isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 hqd)) z hzint h1
  -- read the coordinates
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  have hdegT : C.toPoly.natDegree = C.n := by
    rw [toPoly_of_superFK C hf, Polynomial.natDegree_X_pow_sub_C]
  have hQ : aeval (yF C) (P %ₘ C.toPoly) = z := by
    rw [aeval_modByMonic_eq_self_of_root (aeval_yF_toPolyK C)]; exact hP
  have hdeg : (P %ₘ C.toPoly).natDegree < C.n := by
    have := natDegree_modByMonic_lt P (Risch.GC.K.toPoly_monic C) (fun h => by
      have := congrArg Polynomial.natDegree h; rw [hdegT, natDegree_one] at this; omega)
    rwa [hdegT] at this
  refine ⟨fun k => (P %ₘ C.toPoly).coeff k, ?_⟩
  unfold InRK
  rw [← hQ, aeval_eq_sum_range' hdeg, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]

end Risch.G5.K
