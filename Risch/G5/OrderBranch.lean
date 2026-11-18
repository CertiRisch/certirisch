import Risch.G5.Branch

/-!
# ADR 0038 P3b: the order at a `ℚ_p`-point on a branch

`order_on_branch`: at a witnessed unramified place `v` with a `ℚ_p`-point (a root `z₀` of `μ` where
`x = x_A` and `y = η`, a unit), `ord_v z ≥ k` iff `z`'s expansion on the branch `Y` (`Y(0) = η`)
vanishes to order `k`. The place's expansion `ε` specialized at `θ ↦ z₀` (`ε′ = lmap σ ∘ ε`) has
`x ↦ x_A + c₀t`, and its `y`-series is `Y(c₀t)` (`pow_eq_pow_unique`); `x − x_A` has `ε′`-order `1`,
so `mem_pow_iff_spec` reads `ord_v` from `ε′`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- A Laurent series of nonnegative order is a power series. -/
lemma eq_ofPS_of_nonneg {R : Type*} [Semiring R] (s : LaurentSeries R)
    (h : ((0 : ℤ) : WithTop ℤ) ≤ s.orderTop) :
    s = HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => s.coeff n) := by
  ext i
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  · rw [(le_orderTop_iff s 0).1 h i hi, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega

lemma rescale_C' {R : Type*} [CommSemiring R] (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale]
  rcases n with _ | n <;> simp [PowerSeries.coeff_C]

/-- The specialized `a(x(t))`: with `x ↦ α + c·t` and `σ(α) = x_A`, `σ(c) = c₀`, it is
`a(x_A + c₀ t)`, i.e. `rescale c₀` of `a(x_A + s)`. -/
lemma map_rhoW (w : PlaceW) (he : w.e = 1) {L : Type*} [Field L] [CharZero L]
    (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L) (xA c₀ : L) (hα : σ (ev w.μ w.α) = xA)
    (hc : σ (ev w.μ w.c) = c₀) (a : ℚ[X]) :
    PowerSeries.map σ (rhoW w a) = PowerSeries.rescale c₀
      (((a.map (algebraMap ℚ L)).comp (X + Polynomial.C xA) : L[X]) : PowerSeries L) := by
  have key : (PowerSeries.map σ).comp (rhoW w) = (PowerSeries.rescale c₀).comp
      ((Polynomial.coeToPowerSeries.ringHom).comp
        ((Polynomial.compRingHom (X + Polynomial.C xA)).comp (Polynomial.mapRingHom (algebraMap ℚ L)))) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_compRingHom,
        Polynomial.C_comp, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [PowerSeries.algebraMap_apply, PowerSeries.map_C, rescale_C']
      congr 1
      exact congrArg (fun φ : ℚ →+* L => φ q) (RingHom.ext_rat (σ.comp (algebraMap ℚ _)) (algebraMap ℚ L))
    · simp only [RingHom.comp_apply, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.coe_compRingHom,
        Polynomial.X_comp, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C, xPS, he, pow_one, map_add, map_mul,
        PowerSeries.map_C, PowerSeries.map_X, hα, hc, PowerSeries.rescale_X, rescale_C']
      ring
  exact congrArg (fun φ => φ a) key


lemma ofPS_coeff_neg {R : Type*} [Semiring R] (u : PowerSeries R) (i : ℤ) (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ R u).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

lemma lmap_ofPS {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (s : PowerSeries R) :
    lmap ρ (HahnSeries.ofPowerSeries ℤ R s) = HahnSeries.ofPowerSeries ℤ S (PowerSeries.map ρ s) := by
  ext i
  rw [lmap_coeff]
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
  · rw [ofPS_coeff_neg _ _ hi, ofPS_coeff_neg _ _ hi, map_zero]

/-- `k ≤ ord (ofPS S)` iff the first `k` coefficients of `S` vanish. -/
lemma le_orderTop_ofPS_iff {R : Type*} [Semiring R] (S : PowerSeries R) (k : ℕ) :
    (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ R S).orderTop ↔
      ∀ i < k, PowerSeries.coeff i S = 0 := by
  rw [le_orderTop_iff]
  constructor
  · intro h i hi
    have := h (i : ℤ) (by exact_mod_cast hi)
    rwa [LaurentSeries.coeff_coe_powerSeries] at this
  · intro h i hi
    rcases le_or_gt 0 i with hi0 | hi0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact h n (by exact_mod_cast hi)
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      simp only [Nat.castOrderEmbedding_apply] at hn
      omega

section Internal

variable {p : ℕ} [Fact p.Prime]

/-- **P3b (the bridge: the order at a `ℚ_p`-point on a branch).** Let `w` be a witness of the finite
place `v` (`PlaceIs`, unramified), and `z₀ ∈ ℚ_p` a root of its `μ` at which the residues are
`x = x_A` and `y = η`, with `η` a `p`-adic unit; let `Y` be the branch of `yⁿ = f(x_A + t)` with
`Y(0) = η`. Then for `z ∈ R`, `ord_v z ≥ k` iff `z`'s expansion on `Y` vanishes to order `k`.
Used at `A` (`η = y_A`, sheet 0) and at the points `(x_A, ζʳ y_A)`, `r ≠ 0` (step 3: `φ` has no zero
or pole there, because check (i) puts `E` on sheet 0). -/
theorem order_on_branch (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (v : HeightOneSpectrum (OC C)) (w : PlaceW)
    (hw : PlaceIs C w v.asIdeal) (he : w.e = 1) (xA : ℚ) (η z₀ : ℚ_[p]) (hη : ‖η‖ = 1)
    (hμ : (qpPoly p w.μ).eval z₀ = 0) (hα : (qpPoly p w.α).eval z₀ = (xA : ℚ_[p]))
    (hys : (qpPoly p (lget w.ys 0)).eval z₀ = η)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQp p f xA) (hY0 : PowerSeries.constantCoeff Y = η)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ) :
    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔
      ∀ i < k, PowerSeries.coeff i (sheetExp xA Y b) = 0 := by
  obtain ⟨ε, hε, hvε⟩ := hw
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hη0 : η ≠ 0 := by intro h; rw [h, norm_zero] at hη; exact zero_ne_one hη
  have hμ' : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ ℚ_[p]) z₀ = 0 := by
    rw [← Polynomial.eval_map]; exact hμ
  set σ := AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) z₀ hμ'
  have hσ : ∀ a : PQ, σ (ev w.μ a) = (qpPoly p a).eval z₀ := by
    intro a; rw [ev_apply, AdjoinRoot.lift_mk, qpPoly, Polynomial.eval_map]
  set c₀ := σ (ev w.μ w.c)
  set ε' := (lmap σ).comp ε
  -- the polynomial part: `ε′(a(x)) = a(x_A + c₀ t)`
  let shift : ℚ[X] → PowerSeries ℚ_[p] := fun a =>
    (((a.map (algebraMap ℚ ℚ_[p])).comp (X + Polynomial.C (xA : ℚ_[p])) : ℚ_[p][X]) : PowerSeries ℚ_[p])
  have hεa : ∀ a : ℚ[X], ε' (algebraMap ℚ[X] (FF C) a) =
      HahnSeries.ofPowerSeries ℤ ℚ_[p] (PowerSeries.rescale c₀ (shift a)) := by
    intro a
    simp only [ε', RingHom.comp_apply]
    rw [eps_algebraMap hε, lmap_ofPS, map_rhoW w he σ (xA : ℚ_[p]) c₀ (by rw [hσ]; exact hα) rfl a]
  -- `c₀ ≠ 0`: else `ε′(x − x_A) = 0`
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have h1 := hεa (X - Polynomial.C xA)
    simp only [shift, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, eq_ratCast, add_sub_cancel_right, Polynomial.coe_X, h0,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_X, map_zero] at h1
    have hinj : Function.Injective ε' := ε'.injective
    have : algebraMap ℚ[X] (FF C) (X - Polynomial.C xA) = 0 := hinj (by rw [h1, map_zero])
    have hX : (X - Polynomial.C xA : ℚ[X]) = 0 :=
      (FaithfulSMul.algebraMap_injective ℚ[X] (FF C)) (by rw [this, map_zero])
    exact Polynomial.X_sub_C_ne_zero xA hX
  -- `y`'s specialized series is `Y(c₀ t)`
  have hy0 : ((0 : ℤ) : WithTop ℤ) ≤ (ε' (yF C)).orderTop := spec_nonneg hvε σ (yOC C)
  set T := PowerSeries.mk fun n => (ε' (yF C)).coeff n
  have hyT : ε' (yF C) = HahnSeries.ofPowerSeries ℤ ℚ_[p] T := eq_ofPS_of_nonneg _ hy0
  have hyn : yF C ^ C.n = algebraMap ℚ[X] (FF C) (CPolynomial.toPoly f) := by
    have h := aeval_yF_toPoly C
    rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    exact h
  have hTn : T ^ C.n = PowerSeries.rescale c₀ (Y ^ C.n) := by
    have h := congrArg ε' hyn
    rw [map_pow, hyT, hεa, ← map_pow] at h
    rw [HahnSeries.ofPowerSeries_injective h, hY]
    rfl
  have hys0 : 0 < w.ys.length := by
    by_contra h
    have h0 : w.ys = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h0] at hys
    simp [lget, qpPoly] at hys
    exact hη0 hys.symm
  have hT0 : PowerSeries.constantCoeff T = η := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp only [ε', RingHom.comp_apply]
    rw [lmap_coeff]
    have h1 := hε.2.1 0 hys0
    simp only [Nat.cast_zero, RingEquiv.refl_apply] at h1
    rw [Nat.cast_zero, h1, ← ev_apply, hσ, hys]
  have hrc : PowerSeries.constantCoeff (PowerSeries.rescale c₀ Y) = η := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]
  have hTY : T = PowerSeries.rescale c₀ Y :=
    pow_eq_pow_unique C.n (by omega) T _ (by rw [hTn, map_pow]) (by rw [hT0, hrc])
      (by rw [hT0]; exact hη0)
  -- `z`'s specialized expansion is its sheet expansion, rescaled
  set zOC : OC C := ∑ k, algebraMap ℚ[X] (OC C) (b k) * yOC C ^ (k : ℕ)
  have hzOC : (zOC : FF C) = z := by
    rw [hz]
    simp only [zOC]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
    rfl
  have hεz : ε' z = HahnSeries.ofPowerSeries ℤ ℚ_[p] (PowerSeries.rescale c₀ (sheetExp xA Y b)) := by
    rw [hz, map_sum, sheetExp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hyT, hTY, ← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), hεa,
      map_mul, map_mul, map_pow, map_pow]
  -- `x − x_A` has specialized order `1`
  set tOC : OC C := algebraMap ℚ[X] (OC C) (X - Polynomial.C xA)
  have htOT : (ε' tOC.1).orderTop = ((1 : ℤ) : WithTop ℤ) := by
    have h1 : (tOC : FF C) = algebraMap ℚ[X] (FF C) (X - Polynomial.C xA) := rfl
    rw [h1, hεa]
    simp only [shift, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, eq_ratCast, add_sub_cancel_right, Polynomial.coe_X,
      PowerSeries.rescale_X]
    rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.orderTop_single hc₀]
  -- read the order
  have hval : Place.val C (.inl v) z = v.intValuation zOC := by
    show v.valuation (FF C) z = _
    rw [← hzOC]
    exact HeightOneSpectrum.valuation_of_algebraMap v zOC
  rw [hval, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    mem_pow_iff_spec hvε σ v.isPrime v.ne_bot tOC htOT k zOC, hzOC, hεz, le_orderTop_ofPS_iff]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [PowerSeries.coeff_rescale]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc₀), fun h => by rw [h, mul_zero]⟩

end Internal

end Risch.G5
