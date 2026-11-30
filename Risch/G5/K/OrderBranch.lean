import Risch.G5.K.Branch
import Risch.G5.K.Internal
import Risch.G5.Base.OrderBranch

/-!
# ADR 0038 P3b: the order at a `ℚ_p`-point on a branch

`order_on_branchσ`: at a witnessed unramified place `v` with a `ℚ_p`-point (a root `z₀` of `μ` where
`x = x_A` and `y = η`, a unit), `ord_v z ≥ k` iff `z`'s expansion on the branch `Y` (`Y(0) = η`)
vanishes to order `k`. The place's expansion `ε` specialized at `θ ↦ z₀` (`ε′ = lmap σ ∘ ε`) has
`x ↦ x_A + c₀t`, and its `y`-series is `Y(c₀t)` (`pow_eq_pow_unique`); `x − x_A` has `ε′`-order `1`,
so `mem_pow_iff_specK` reads `ord_v` from `ε′`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- The specialized `a(x(t))`: with `x ↦ α + c·t` and `σ(α) = x_A`, `σ(c) = c₀`, it is
`a(x_A + c₀ t)`, i.e. `rescale c₀` of `a(x_A + s)`. -/
lemma map_rhoWK (w : (PlaceWK K W)) (he : w.e = 1) {L : Type*} [Field L]
    (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L) (xA c₀ : L) (hα : σ (Risch.GC.K.ev w.μ w.α) = xA)
    (hc : σ (Risch.GC.K.ev w.μ w.c) = c₀) (a : K[X]) :
    PowerSeries.map σ (Risch.GC.K.rhoW w a) = PowerSeries.rescale c₀
      (((a.map (σ.comp (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ))))).comp (X + Polynomial.C xA) : L[X]) : PowerSeries L) := by
  have key : (PowerSeries.map σ).comp (Risch.GC.K.rhoW w) = (PowerSeries.rescale c₀).comp
      ((Polynomial.coeToPowerSeries.ringHom).comp
        ((Polynomial.compRingHom (X + Polynomial.C xA)).comp (Polynomial.mapRingHom (σ.comp (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ))))))) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_compRingHom,
        Polynomial.C_comp, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [PowerSeries.algebraMap_apply, PowerSeries.map_C, rescale_C']
    · simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.coe_compRingHom,
        Polynomial.X_comp, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C, Risch.GC.K.xPS, he, pow_one, map_add, map_mul,
        PowerSeries.map_C, PowerSeries.map_X, hα, hc, PowerSeries.rescale_X, rescale_C']
      ring
  exact congrArg (fun φ => φ a) key


/-! `eq_ofPS_of_nonneg`, `rescale_C'`, `ofPS_coeff_neg`, `lmap_ofPS`, `le_orderTop_ofPS_iff` are
generic in `main` (`Risch.G5`) and are reused. -/

section Internal

variable {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p])

/-- **P3b (the bridge: the order at a `ℚ_p`-point on a branch).** Let `w` be a witness of the finite
place `v` (`Risch.GC.K.PlaceIs`, unramified), and `z₀ ∈ ℚ_p` a root of its `μ` at which the residues are
`x = x_A` and `y = η`, with `η` a `p`-adic unit; let `Y` be the branch of `yⁿ = f(x_A + t)` with
`Y(0) = η`. Then for `z ∈ R`, `ord_v z ≥ k` iff `z`'s expansion on `Y` vanishes to order `k`.
Used at `A` (`η = y_A`, sheet 0) and at the points `(x_A, ζʳ y_A)`, `r ≠ 0` (step 3: `φ` has no zero
or pole there, because check (i) puts `E` on sheet 0). -/
theorem order_on_branchσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K))
    (hf : Risch.GC.K.superF C = some f) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (w : (PlaceWK K W))
    (hw : Risch.GC.K.PlaceIs C w v.asIdeal) (he : w.e = 1) (xA : K) (η z₀ : ℚ_[p]) (hη : ‖η‖ = 1)
    (hμ : (qpPolyσ σ₀ w.μ).eval z₀ = 0) (hα : (qpPolyσ σ₀ w.α).eval z₀ = σ₀ xA)
    (hys : (qpPolyσ σ₀ (lget w.ys 0)).eval z₀ = η)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQpσ σ₀ f xA) (hY0 : PowerSeries.constantCoeff Y = η)
    (b : Fin C.n → Polynomial K) (z : FF C) (hz : InRK C z b) (k : ℕ) :
    Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔
      ∀ i < k, PowerSeries.coeff i (sheetExpσ σ₀ xA Y b) = 0 := by
  obtain ⟨ε, hε, hvε⟩ := hw
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hη0 : η ≠ 0 := by intro h; rw [h, norm_zero] at hη; exact zero_ne_one hη
  have hμ' : (CPolynomial.toPoly w.μ).eval₂ (σ₀) z₀ = 0 := by
    rw [← Polynomial.eval_map]; exact hμ
  set σ := AdjoinRoot.lift (σ₀) z₀ hμ'
  have hσ : ∀ a : (Poly K), σ (Risch.GC.K.ev w.μ a) = (qpPolyσ σ₀ a).eval z₀ := by
    intro a; rw [Risch.GC.K.ev_apply, AdjoinRoot.lift_mk, qpPolyσ, Polynomial.eval_map]
  set c₀ := σ (Risch.GC.K.ev w.μ w.c)
  set ε' := (lmap σ).comp ε
  -- the polynomial part: `ε′(a(x)) = a(x_A + c₀ t)`
  let shift : K[X] → PowerSeries ℚ_[p] := fun a =>
    (((a.map (σ₀)).comp (X + Polynomial.C (σ₀ xA)) : ℚ_[p][X]) : PowerSeries ℚ_[p])
  have hεa : ∀ a : K[X], ε' (algebraMap K[X] (FF C) a) =
      HahnSeries.ofPowerSeries ℤ ℚ_[p] (PowerSeries.rescale c₀ (shift a)) := by
    intro a
    simp only [ε', RingHom.comp_apply]
    have hσK : σ.comp (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ))) = σ₀ :=
      RingHom.ext fun q => AdjoinRoot.lift_of hμ'
    rw [Risch.GC.K.eps_algebraMap hε, lmap_ofPS, map_rhoWK w he σ (σ₀ xA) c₀ (by rw [hσ]; exact hα) rfl a, hσK]
  -- `c₀ ≠ 0`: else `ε′(x − x_A) = 0`
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have h1 := hεa (X - Polynomial.C xA)
    simp only [shift, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, Polynomial.coe_X, h0,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_X, map_zero] at h1
    have hinj : Function.Injective ε' := ε'.injective
    have : algebraMap K[X] (FF C) (X - Polynomial.C xA) = 0 := hinj (by rw [h1, map_zero])
    have hX : (X - Polynomial.C xA : K[X]) = 0 :=
      (FaithfulSMul.algebraMap_injective K[X] (FF C)) (by rw [this, map_zero])
    exact Polynomial.X_sub_C_ne_zero xA hX
  -- `y`'s specialized series is `Y(c₀ t)`
  have hy0 : ((0 : ℤ) : WithTop ℤ) ≤ (ε' (yF C)).orderTop := spec_nonnegK hvε σ (Risch.GC.K.yOC C)
  set T := PowerSeries.mk fun n => (ε' (yF C)).coeff n
  have hyT : ε' (yF C) = HahnSeries.ofPowerSeries ℤ ℚ_[p] T := eq_ofPS_of_nonneg _ hy0
  have hyn : yF C ^ C.n = algebraMap K[X] (FF C) (CPolynomial.toPoly f) := by
    have h := aeval_yF_toPolyK C
    rw [toPoly_of_superFK C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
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
    simp [lget, qpPolyσ] at hys
    exact hη0 hys.symm
  have hT0 : PowerSeries.constantCoeff T = η := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp only [ε', RingHom.comp_apply]
    rw [lmap_coeff]
    have h1 := hε.2.1 0 hys0
    simp only [Nat.cast_zero, RingEquiv.refl_apply] at h1
    rw [Nat.cast_zero, h1, ← Risch.GC.K.ev_apply, hσ, hys]
  have hrc : PowerSeries.constantCoeff (PowerSeries.rescale c₀ Y) = η := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]
  have hTY : T = PowerSeries.rescale c₀ Y :=
    pow_eq_pow_unique C.n (by omega) T _ (by rw [hTn, map_pow]) (by rw [hT0, hrc])
      (by rw [hT0]; exact hη0)
  -- `z`'s specialized expansion is its sheet expansion, rescaled
  set zOC : Risch.GC.K.OC C := ∑ k, algebraMap K[X] (Risch.GC.K.OC C) (b k) * Risch.GC.K.yOC C ^ (k : ℕ)
  have hzOC : (zOC : FF C) = z := by
    rw [hz]
    simp only [zOC]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    rfl
  have hεz : ε' z = HahnSeries.ofPowerSeries ℤ ℚ_[p] (PowerSeries.rescale c₀ (sheetExpσ σ₀ xA Y b)) := by
    rw [hz, map_sum, sheetExpσ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hyT, hTY, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), hεa,
      map_mul, map_mul, map_pow, map_pow]
  -- `x − x_A` has specialized order `1`
  set tOC : Risch.GC.K.OC C := algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA)
  have htOT : (ε' tOC.1).orderTop = ((1 : ℤ) : WithTop ℤ) := by
    have h1 : (tOC : FF C) = algebraMap K[X] (FF C) (X - Polynomial.C xA) := rfl
    rw [h1, hεa]
    simp only [shift, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, Polynomial.coe_X,
      PowerSeries.rescale_X]
    rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.orderTop_single hc₀]
  -- read the order
  have hval : Risch.GC.K.Place.val C (.inl v) z = v.intValuation zOC := by
    show v.valuation (FF C) z = _
    rw [← hzOC]
    exact HeightOneSpectrum.valuation_of_algebraMap v zOC
  rw [hval, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    mem_pow_iff_specK hvε σ v.isPrime v.ne_bot tOC htOT k zOC, hzOC, hεz, le_orderTop_ofPS_iff]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [PowerSeries.coeff_rescale]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc₀), fun h => by rw [h, mul_zero]⟩

end Internal

end Risch.G5.K
