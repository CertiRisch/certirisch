import Risch.DifferentialAlgebra.Elementary

/-!
# Rosenlicht's §6 criterion: H5 (ADR 0004, T11)

For `t = e^g` regular over `F` with `F⟮t⟯ = E`:
`∫ f·t` is elementary over `E` iff `f = a′ + a·g′` for some `a ∈ F`
(Rosenlicht 1972 §6, pp.970–971). Any `F` of characteristic 0.

The forward direction: Liouville (H4) gives `f·t = Σ cᵢ·uᵢ′/uᵢ + v′` in `E`;
pull back to the model `F(t)` (H1); there `v = q/tᵏ` (no pole at a normal
`p ≠ t`), the `p′/p` coefficients vanish at every normal `p ≠ t`, and the
coefficient of `t^{k+1}` in `f·t^{k+1} = (…)·tᵏ + D q − k·g′·q` gives
`f = a′ + a·g′` with `a = q_{k+1}`.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero
open scoped Differential

universe u v

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **H5, model core**: on `K(t)`, `t′ = β·t`, from
`f·t = Σ cᵢ·uᵢ′/uᵢ + v′` get `f = a′ + a·β`. -/
theorem exists_eq_deriv_add_mul_of_hyperexp [CharZero K] {β : K}
    (hnc : ModelNoNewConstants (C β * X)) (f : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h : algebraMap K (RatFunc K) f * RatFunc.X = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    ∃ a : K, f = a′ + a * β := by
  classical
  have hX0 : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hft : algebraMap K (RatFunc K) f * RatFunc.X = φ (C f * X) := by
    rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  -- 1. `v = q/tᵏ`
  obtain ⟨q, k, hv⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX => by
    have hn := not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX
    apply valuation_le_one_of_deriv_le (C β * X) hp hn
    rw [show monomialDerivation (φ (C β * X)) v = algebraMap K (RatFunc K) f * RatFunc.X -
      ∑ x, algebraMap K (RatFunc K) (c x) * (monomialDerivation (φ (C β * X)) (u x) / u x) by
        rw [h]; ring, hft]
    refine (Valuation.map_sub _ _ _).trans (max_le ((valuation_algebraMap_le_one hp _).trans ?_)
      (valuation_sum_logDeriv_le hp hn c u))
    rw [← exp_zero]
    exact exp_le_exp.mpr (by norm_num)
  -- 2. the logarithmic part
  obtain ⟨P, d, hP, -, hsum⟩ := exists_sum_logDeriv_eq (C β * X) c u
  set L := ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff
  have hrest : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) =
        φ (C f * X) - algebraMap K (RatFunc K) L - monomialDerivation (φ (C β * X)) v := by
    rw [← hft, h, hsum]
    ring
  have hpX : ∀ p ∈ P, p ≠ X → ¬ p ∣ X := fun p hpP hne hdvd =>
    hne (eq_of_monic_of_associated (hP p hpP).2 monic_X
      ((hP p hpP).1.associated_of_dvd irreducible_X hdvd))
  have hd0 : ∀ p ∈ P, p ≠ X → d p = 0 := fun p hpP hne =>
    eq_zero_of_valuation_sum_le_one (C β * X) (hP p hpP).1 (hP p hpP).2
      (not_dvd_implicitDeriv_of_hyperexp β hnc (hP p hpP).1 (hpX p hpP hne)) P hP hpP d (by
        rw [hrest, hv, monomialDerivation_div_X_pow]
        refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
          (max_le (valuation_algebraMap_le_one _ _) (valuationAt_algebraMap_le_one _ _))) ?_)
        rw [map_div₀, map_pow, (valuation_algebraMap_eq_one_iff (hP p hpP).1 X).mpr
          (hpX p hpP hne), one_pow, div_one]
        exact valuation_algebraMap_le_one _ _)
  set dX := if X ∈ P then d X else 0
  have hβ : monomialDerivation (φ (C β * X)) (φ X) / φ X = algebraMap K (RatFunc K) β := by
    rw [monomialDerivation_X_of_hyperexp, map_mul, mul_div_cancel_right₀ _ hX0,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hsumX : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) = algebraMap K (RatFunc K) (dX * β) := by
    by_cases hXP : X ∈ P
    · rw [Finset.sum_eq_single_of_mem X hXP
        (fun p hp hne => by rw [hd0 p hp hne, map_zero, zero_mul]), hβ, ← map_mul]
      simp [dX, hXP]
    · rw [Finset.sum_eq_zero (fun p hp => by
        rw [hd0 p hp (fun h => hXP (h ▸ hp)), map_zero, zero_mul])]
      simp [dX, hXP]
  -- 3. compare the coefficients of `t^{k+1}`
  have hpoly : C f * X ^ (k + 1) =
      C (L + dX * β) * X ^ k + (Differential.implicitDeriv (C β * X) q - C (β * k) * q) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    have h2 := hrest
    rw [hsumX, hv, monomialDerivation_div_X_pow] at h2
    have h3 : φ (Differential.implicitDeriv (C β * X) q - C (β * k) * q) =
        (φ (C f * X) - algebraMap K (RatFunc K) L - algebraMap K (RatFunc K) (dX * β)) *
          φ X ^ k := by
      rw [h2]
      field_simp
      ring
    rw [map_add, h3, map_mul, map_mul, map_pow, map_pow, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    simp only [map_add, map_mul]
    ring
  have hc := congrArg (fun r => r.coeff (k + 1)) hpoly
  simp only [coeff_add, coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hc
  simp only [coeff_X_pow_self, coeff_X_pow, Nat.succ_ne_self, ↓reduceIte, mul_one, mul_zero,
    zero_add] at hc
  refine ⟨q.coeff (k + 1), ?_⟩
  push_cast at hc
  linear_combination hc

section H5

variable {F : Type v} {E : Type u} [Field F] [Differential F] [Field E] [Differential E]
  [Algebra F E] [DifferentialAlgebra F E]

/-- **H5** (Rosenlicht 1972 §6, pp.970–971). Any `F` of characteristic 0
(ADR 0004 D7). -/
theorem hasElementaryIntegral_mul_exp_iff [CharZero F] (t : E) (g f : F)
    (ht : t′ = algebraMap F E g′ * t) (hreg : IsRegular F t)
    (hgen : IntermediateField.adjoin F {t} = ⊤) :
    HasElementaryIntegral E (algebraMap F E f * t) ↔ ∃ a : F, f = a′ + a * g′ := by
  constructor
  · intro hE
    have : CharZero E :=
      charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F E)
    obtain ⟨ι, _, c, hc, u, w, hfw⟩ := liouville hE
    obtain ⟨htr, hnc⟩ := hreg
    have ht' : t′ = Polynomial.aeval t (C g′ * X) := by rw [ht, map_mul, aeval_C, aeval_X]
    have hmnc := (noNewConstants_iff_model t htr ht').mp hnc
    -- the constants `cᵢ` lie in `F`
    have hcF : ∀ i, ∃ c₀ : F, algebraMap F E c₀ = c i := fun i =>
      hnc (c i) (by rw [hgen]; trivial) (hc i)
    choose c₀ hc₀ using hcF
    -- pull back to the model
    obtain ⟨e, het, he⟩ := exists_monomialExt_equiv t htr hgen ht'
    have hs : ∀ y, e.symm (y′) = (e.symm y)′ := fun y => by
      apply e.injective
      rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hmodel := congrArg e.symm hfw
    simp only [map_add, map_sum, map_mul, AlgEquiv.commutes, Differential.logDeriv,
      map_div₀, hs, ← hc₀] at hmodel
    rw [← het, AlgEquiv.symm_apply_apply] at hmodel
    exact exists_eq_deriv_add_mul_of_hyperexp hmnc f c₀ (fun i => e.symm (u i)) (e.symm w) hmodel
  · rintro ⟨a, rfl⟩
    refine hasElementaryIntegral_of_eq_deriv (v := algebraMap F E a * t) ?_
    rw [Derivation.leibniz, ht, deriv_algebraMap, smul_eq_mul, smul_eq_mul, map_add, map_mul]
    ring

end H5

end Risch
