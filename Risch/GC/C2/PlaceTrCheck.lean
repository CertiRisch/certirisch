import Risch.GC.C2.NormFy

/-!
# ADR 0065 C2, P3′: the transported witness passes `checkPlaceK`

* `evalSer_deriv_eq`: `F_y(X, Y) = Σ_{i<n} (i+1)·a_{i+1}(X)·Yⁱ`.
* **`placeTr_check`**: if the θ-model witness `wθ` passes `checkPlaceK` on the θ-model's power basis, `θ` passes
  `thetaOK` at `π`, `wθ` has at least `NC + 1` coefficients and `NC ≥ e·(deg N(F_y(y)) + deg D) + 3`, then
  `placeTr … wθ NC` passes `checkPlaceK` on `C` through `B` (`checkPlaceK_of_series`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `F_y` at `(X, Y)`, explicitly. -/
lemma evalSer_deriv_eq (C : Curve K) (hv : C.low.length = C.n) (hn : 1 ≤ C.n) {L : Type} [Field L] [Algebra K L]
    (X Y : PowerSeries L) :
    Risch.AlgC.M4.evalSerL ((derivative C.toPoly).map (mapRingHom (algebraMap K L))) X Y =
      ∑ i ∈ Finset.range C.n, Polynomial.aeval X (tp (pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1))) * Y ^ i := by
  rw [Risch.AlgC.M4.evalSerL]
  have hdeg : (((derivative C.toPoly).map (mapRingHom (algebraMap K L))).map
      (eval₂RingHom PowerSeries.C X)).natDegree < C.n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_map_le) (lt_of_le_of_lt Polynomial.natDegree_map_le ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) ?_
    rw [Risch.GC.K.natDegree_curve C hv]; omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_derivative, Risch.GC.K.coeff_toPoly_curve C hv]
  have hc : (if i + 1 = C.n then (1 : K[X]) else tp (lget C.low (i + 1))) = tp (Risch.GC.K.coefA C (i + 1)) := by
    simp only [Risch.GC.K.coefA, lget]
    split_ifs <;> simp
  rw [hc, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, mul_comm]
  simp only [coe_eval₂RingHom, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_natCast]
  rw [Polynomial.eval₂_mul, Polynomial.aeval_mul, Polynomial.eval₂_map, Polynomial.aeval_def]
  congr 1
  · simp
  · rw [Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
    exact RingHom.ext fun a => PowerSeries.algebraMap_apply.symm

section Main

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
variable {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem K W)

/-- **P3′: the transported witness passes `checkPlaceK` through `B`.** -/
theorem placeTr_check (hB : checkMax C B mc = true) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Poly K} (hπm : (tp π).Monic) (hπi : Irreducible (tp π))
    (u : List (Poly K)) (hok : thetaOK C.n mc π u = true) (wθ : Risch.GC.K.PlaceWK K W)
    [hμi : Fact (Irreducible (tp wθ.μ))]
    (hθ : Risch.GC.K.checkPlaceK S (thetaCurve C.n mc u) (powBK C.n) π wθ = true) (NC : ℕ)
    (hNθ : NC + 1 ≤ wθ.ys.length)
    (hNC : wθ.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) + 3 ≤ NC) :
    Risch.GC.K.checkPlaceK S C B π (placeTr C B mc u wθ NC) = true := by
  classical
  have hv := hmax.order.valid
  -- the θ-model
  have hdet := (thetaOK_iff hmax hspan hπm u).1 hok
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0'; apply hdet; rw [← toPoly_thetaDet hmax hspan, h0', CPolynomial.toPoly_zero]; exact Ideal.zero_mem _
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  -- the θ-witness's fields
  have hθ' := hθ
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hθ'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπlc, hμlc⟩, hcπ⟩, hcμ⟩, he⟩, hαr⟩, hcu⟩, -⟩, -⟩, -⟩, -⟩ := hθ'
  have hμm := Risch.GC.K.monic_of_lc hμlc
  have hc0 : Risch.GC.K.ev wθ.μ wθ.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev wθ.μ) hcu
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  -- `α` is a root of `π`
  have hπα : Polynomial.aeval (Risch.GC.K.ev wθ.μ wθ.α) (tp π) = 0 := by
    have hx1 : Risch.GC.K.Approx wθ.μ 1 [wθ.α] (PowerSeries.C (Risch.GC.K.ev wθ.μ wθ.α)) := by
      intro k hk; obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Risch.AlgC.M4.P6.cc_aeval, PowerSeries.constantCoeff_C] at hαr
    exact hαr
  set xs := Risch.GC.K.xPS wθ
  -- `d(xs)(0) ≠ 0`
  have hD0 : PowerSeries.constantCoeff (Polynomial.aeval xs (tp (thetaDet C.n mc u))) ≠ 0 := by
    rw [Risch.AlgC.M4.P6.cc_aeval, Risch.GC.K.constantCoeff_xPS he]
    intro h0
    apply hdet
    rw [← toPoly_thetaDet hmax hspan, Ideal.mem_span_singleton]
    have hmin : minpoly K (Risch.GC.K.ev wθ.μ wθ.α) = tp π :=
      (minpoly.eq_of_irreducible_of_monic hπi hπα hπm).symm
    rw [← hmin]
    exact minpoly.dvd K _ h0
  -- the θ-model's expansion and `ε_C`
  obtain ⟨Yθ, ψ, hYθ, -, hψx, hψy, hψK⟩ := exists_expansionY S (thetaCurve C.n mc u) (powBK C.n) π wθ hθ
  obtain ⟨hεx, hεK, hεy⟩ := epsC_props hB hmax hspan u hd ψ xs Yθ hψx hψy hψK hD0
  set ε := ψ.comp (chiTheta hmax hspan u hd).symm.toRingEquiv.toRingHom
  set A := Polynomial.aeval xs (tp (thetaDet C.n mc u))
  set YC := (∑ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget (rhoNum C.n mc B u) i)) * Yθ ^ i) * A⁻¹
  -- the computed series
  set T := NC + 1
  set wC := placeTr C B mc u wθ NC
  have : Fact (Irreducible (tp wC.μ)) := hμi
  have hxsC : Risch.GC.K.xPS wC = xs := rfl
  have hthS : Risch.GC.K.Approx wθ.μ T ((List.range T).map (lget wθ.ys)) Yθ := by
    intro k hk
    rw [Risch.GC.K.lget_map_range _ hk, hYθ k (by omega)]
  have hyS : Risch.GC.K.Approx wθ.μ T (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))) YC :=
    approx_ySeriesT hμm (by omega) le_rfl C.n mc B u (Risch.GC.K.approx_xs wθ T) hthS hD0
  have hlenY : (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))).length = T := by
    simp [ySeriesT, smul']
  have hwys : wC.ys.length = NC := by
    show ((ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))).take NC).length = NC
    rw [List.length_take, hlenY]; omega
  have hY : ∀ k < wC.ys.length, Risch.GC.K.ev wC.μ (lget wC.ys k) = PowerSeries.coeff k YC := by
    intro k hk
    rw [hwys] at hk
    show Risch.GC.K.ev wθ.μ (lget ((ySeriesT C.n mc B u wθ.μ T (wθ.xs T)
      ((List.range T).map (lget wθ.ys))).take NC) k) = _
    rw [Risch.AlgC.M4.P6.lget_take' hk]
    exact hyS k (by omega)
  have hz0 : Risch.GC.K.ev wC.μ wC.z0 = PowerSeries.coeff wC.ys.length YC := by
    rw [hwys]; exact hyS NC (by omega)
  -- Hensel data
  have hF : Risch.AlgC.M4.evalSerL (Risch.AlgC.M4.P6.Fμ C wθ.μ) xs YC = 0 :=
    evalSer_F_eq_zero ε xs YC hεx hεK hεy
  set Fy := Risch.AlgC.M4.evalSerL (derivative (Risch.AlgC.M4.P6.Fμ C wθ.μ)) xs YC
  have hFyeq : Fy = Risch.AlgC.M4.evalSerL ((derivative C.toPoly).map (mapRingHom (algebraMap K _))) xs YC := by
    simp only [Fy, Risch.AlgC.M4.P6.Fμ, Polynomial.derivative_map]
  have hFy0 : Fy ≠ 0 := by
    rw [hFyeq]; exact evalSer_Fy_ne_zero ε xs YC hεx hεK hεy
  have hFyE : Fy = ∑ i ∈ Finset.range C.n,
      Polynomial.aeval xs (tp (pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1))) * YC ^ i := by
    rw [hFyeq]
    exact evalSer_deriv_eq C hv.1 (by omega) xs YC
  set st := Fy.order.toNat
  -- the bound `st ≤ e·deg N(F_y(y))`
  have hfyO : (Risch.GC.K.zOC hmax (fyCoords C B mc) : FF C) =
      ∑ i ∈ Finset.range C.n, algebraMap K[X] (FF C) (tp (lget (fyPoly C) i)) * yF C ^ i := by
    have h := vecL_toB hmax (ycoordsB B C.n) (fyPoly C)
    rw [show thetaF hmax (ycoordsB B C.n) = yF C from vecL_ycoordsB hB hmax] at h
    exact h
  have hεfy : ε (Risch.GC.K.zOC hmax (fyCoords C B mc) : FF C) = ofPS _ Fy := by
    rw [hfyO, map_sum, hFyE, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, eps_poly ε xs hεx hεK, hεy, ← map_pow, ← map_mul]
    congr 3
    simp only [fyPoly, lget, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Finset.mem_range.1 hi), Option.map_some, Option.getD_some]
  have hχθ : (chiTheta hmax hspan u hd).symm (thetaF hmax u) = yF (thetaCurve C.n mc u) := by
    rw [AlgEquiv.symm_apply_eq, chiTheta_root]
  have hεθ : ε (thetaF hmax u) = ofPS _ Yθ := by
    show ψ ((chiTheta hmax hspan u hd).symm (thetaF hmax u)) = _
    rw [hχθ, hψy]
  have hint := epsC_int hmax hspan u ε xs Yθ hεx hεK hεθ hD0
  have hle := order_le_norm ε xs (eps_poly ε xs hεx hεK) hint _ Fy hεfy
  rw [← toPoly_normFyE hmax hspan] at hle
  have hN0 : tp (normFyE C B mc) ≠ 0 := by
    rw [toPoly_normFyE hmax hspan, Algebra.norm_ne_zero_iff]
    intro h0
    apply hFy0
    have := hεfy
    rw [h0, ZeroMemClass.coe_zero, map_zero] at this
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_zero]; exact this)).symm
  have hle2 := order_aeval_le (K := K) (Risch.GC.K.ev wθ.μ wθ.α) (Risch.GC.K.ev wθ.μ wθ.c) hc0 wθ.e he _ hN0
  have hst : st ≤ (tp (normFyE C B mc)).natDegree * wθ.e := by
    have h3 := hle.trans hle2
    have hfin : Fy.order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    rw [← ENat.natCast_toNat hfin] at h3
    exact_mod_cast h3
  -- the computed `s` is `st`
  have hfyS := approx_fySeriesT hμm le_rfl C (Risch.GC.K.approx_xs wθ T) hyS
  rw [← hFyE] at hfyS
  have hstN : st + 3 ≤ NC := by
    have h1 : (tp (normFyE C B mc)).natDegree * wθ.e ≤
        wθ.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have hs : sord wθ.μ T (fySeriesT C wθ.μ T (wθ.xs T)
      (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys)))) = st :=
    Risch.G5.K.sord_eq_of_coeff hμm hfyS (fun j hj => PowerSeries.coeff_of_lt_order_toNat _ hj)
      (PowerSeries.coeff_order hFy0) (by omega) (by omega)
  -- `F_y = t^st·υ`, `dinv`
  set υ := PowerSeries.divXPowOrder Fy
  have hFyυ : Fy = PowerSeries.X ^ st * υ := PowerSeries.X_pow_order_mul_divXPowOrder.symm
  have hυ0 : PowerSeries.constantCoeff υ ≠ 0 := by
    rw [Ne, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]; exact hFy0
  have hυc : PowerSeries.constantCoeff υ = PowerSeries.coeff st Fy := PowerSeries.constantCoeff_divXPowOrder
  have hM : wC.M = wC.ys.length + st := by
    rw [hwys]; show NC + sord wθ.μ T _ = NC + st; rw [hs]
  have hdinv : Risch.GC.K.ev wθ.μ wC.dinv * PowerSeries.constantCoeff υ = 1 := by
    show Risch.GC.K.ev wθ.μ (Risch.AlgC.M4.P6.invModK wθ.μ (lget (fySeriesT C wθ.μ T (wθ.xs T)
      (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))))
      (sord wθ.μ T (fySeriesT C wθ.μ T (wθ.xs T)
        (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))))))) * _ = 1
    rw [hs]
    have hv' : Risch.GC.K.ev wθ.μ (lget (fySeriesT C wθ.μ T (wθ.xs T)
        (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys)))) st) = PowerSeries.constantCoeff υ := by
      rw [hυc]; exact hfyS st (by omega)
    rw [← hv']
    exact Risch.AlgC.M4.P6.ev_invModK hμm hμi.out (by rw [hv']; exact hυ0)
  -- readings
  obtain ⟨hZu0, hZu1, hZr⟩ := readings_of_check S (thetaCurve C.n mc u) π wθ hθ Yθ hYθ
  have hval : ∀ v : List (Poly K), ε (Risch.GC.K.vecL B C (toB C.n mc u v)) =
      ofPS _ (∑ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget v i)) * Yθ ^ i) := by
    intro v
    rw [vecL_toB hmax u v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eps_poly ε xs hεx hεK, hεθ, map_mul, map_pow]
  have hnu := numT_eq wC ε YC hεx hεK hεy hmax (toB C.n mc u wθ.unif) _ (hval wθ.unif)
  have hnr := numT_eq wC ε YC hεx hεK hεy hmax (toB C.n mc u wθ.resgen) _ (hval wθ.resgen)
  -- the denominator's order
  have hDall : tp (denExcept B C.n C.n) ≠ 0 := by
    intro h0
    have := hmax.order.den_ne
    rw [Risch.GC.K.toPoly_denAll] at h0
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    exact this k (List.mem_range.1 hk) (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))
  have hdT0 : denT C B wC ≠ 0 := Risch.GC.K.aeval_xPS_ne_zero hc0 he hDall
  set od := (denT C B wC).order.toNat
  have hod : od ≤ (tp (denExcept B C.n C.n)).natDegree * wθ.e := by
    have h3 := order_aeval_le (K := K) (Risch.GC.K.ev wθ.μ wθ.α) (Risch.GC.K.ev wθ.μ wθ.c) hc0 wθ.e he _ hDall
    have hfin : (denT C B wC).order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    have h4 : (denT C B wC).order ≤ _ := h3
    rw [← ENat.natCast_toNat hfin] at h4
    exact_mod_cast h4
  have hodN : od + 1 < wC.ys.length := by
    rw [hwys]
    have h1 : (tp (denExcept B C.n C.n)).natDegree * wθ.e ≤
        wθ.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  exact checkPlaceK_of_series S C B π wC hπlc hμlc hcπ hcμ he hαr hcu YC hY st υ hF (hFyυ ▸ rfl)
    hυ0 hM (by rw [hwys]; omega) hz0 hdinv _ _ hnu hZu0 hZu1 hnr hZr od
    (fun j hj => PowerSeries.coeff_of_lt_order_toNat _ hj) (PowerSeries.coeff_order hdT0) hodN

/-- **P3′'s data**, for P4′'s separators: the θ-series `Yθ` (agreeing with `wθ.ys`), the transported `y`-series `YC`
(agreeing with `placeTr`'s `ys`), the numerator identity for every transported element, and the denominator's order
below the precision. -/
theorem placeTr_data (hB : checkMax C B mc = true) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Poly K} (hπm : (tp π).Monic) (hπi : Irreducible (tp π))
    (u : List (Poly K)) (hok : thetaOK C.n mc π u = true) (wθ : Risch.GC.K.PlaceWK K W)
    [hμi : Fact (Irreducible (tp wθ.μ))]
    (hθ : Risch.GC.K.checkPlaceK S (thetaCurve C.n mc u) (powBK C.n) π wθ = true) (NC : ℕ)
    (hNθ : NC + 1 ≤ wθ.ys.length)
    (hNC : wθ.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) + 3 ≤ NC) :
    ∃ (Yθ YC : PowerSeries (Risch.GC.K.Kμ (placeTr C B mc u wθ NC).μ)) (od : ℕ),
      (∀ k < wθ.ys.length, PowerSeries.coeff k Yθ = Risch.GC.K.ev (placeTr C B mc u wθ NC).μ (lget wθ.ys k)) ∧
      (∀ k < (placeTr C B mc u wθ NC).ys.length,
        Risch.GC.K.ev (placeTr C B mc u wθ NC).μ (lget (placeTr C B mc u wθ NC).ys k) = PowerSeries.coeff k YC) ∧
      (∀ v : List (Poly K), numT C B (placeTr C B mc u wθ NC) YC (toB C.n mc u v) =
        (∑ i ∈ Finset.range C.n, Polynomial.aeval (Risch.GC.K.xPS (placeTr C B mc u wθ NC)) (tp (lget v i)) * Yθ ^ i) *
          denT C B (placeTr C B mc u wθ NC)) ∧
      (∀ j < od, PowerSeries.coeff j (denT C B (placeTr C B mc u wθ NC)) = 0) ∧
      PowerSeries.coeff od (denT C B (placeTr C B mc u wθ NC)) ≠ 0 ∧
      od + 1 < (placeTr C B mc u wθ NC).ys.length := by
  classical
  have hv := hmax.order.valid
  -- the θ-model
  have hdet := (thetaOK_iff hmax hspan hπm u).1 hok
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0'; apply hdet; rw [← toPoly_thetaDet hmax hspan, h0', CPolynomial.toPoly_zero]; exact Ideal.zero_mem _
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  -- the θ-witness's fields
  have hθ' := hθ
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hθ'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπlc, hμlc⟩, hcπ⟩, hcμ⟩, he⟩, hαr⟩, hcu⟩, -⟩, -⟩, -⟩, -⟩ := hθ'
  have hμm := Risch.GC.K.monic_of_lc hμlc
  have hc0 : Risch.GC.K.ev wθ.μ wθ.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev wθ.μ) hcu
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  -- `α` is a root of `π`
  have hπα : Polynomial.aeval (Risch.GC.K.ev wθ.μ wθ.α) (tp π) = 0 := by
    have hx1 : Risch.GC.K.Approx wθ.μ 1 [wθ.α] (PowerSeries.C (Risch.GC.K.ev wθ.μ wθ.α)) := by
      intro k hk; obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Risch.AlgC.M4.P6.cc_aeval, PowerSeries.constantCoeff_C] at hαr
    exact hαr
  set xs := Risch.GC.K.xPS wθ
  -- `d(xs)(0) ≠ 0`
  have hD0 : PowerSeries.constantCoeff (Polynomial.aeval xs (tp (thetaDet C.n mc u))) ≠ 0 := by
    rw [Risch.AlgC.M4.P6.cc_aeval, Risch.GC.K.constantCoeff_xPS he]
    intro h0
    apply hdet
    rw [← toPoly_thetaDet hmax hspan, Ideal.mem_span_singleton]
    have hmin : minpoly K (Risch.GC.K.ev wθ.μ wθ.α) = tp π :=
      (minpoly.eq_of_irreducible_of_monic hπi hπα hπm).symm
    rw [← hmin]
    exact minpoly.dvd K _ h0
  -- the θ-model's expansion and `ε_C`
  obtain ⟨Yθ, ψ, hYθ, -, hψx, hψy, hψK⟩ := exists_expansionY S (thetaCurve C.n mc u) (powBK C.n) π wθ hθ
  obtain ⟨hεx, hεK, hεy⟩ := epsC_props hB hmax hspan u hd ψ xs Yθ hψx hψy hψK hD0
  set ε := ψ.comp (chiTheta hmax hspan u hd).symm.toRingEquiv.toRingHom
  set A := Polynomial.aeval xs (tp (thetaDet C.n mc u))
  set YC := (∑ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget (rhoNum C.n mc B u) i)) * Yθ ^ i) * A⁻¹
  -- the computed series
  set T := NC + 1
  set wC := placeTr C B mc u wθ NC
  have : Fact (Irreducible (tp wC.μ)) := hμi
  have hxsC : Risch.GC.K.xPS wC = xs := rfl
  have hthS : Risch.GC.K.Approx wθ.μ T ((List.range T).map (lget wθ.ys)) Yθ := by
    intro k hk
    rw [Risch.GC.K.lget_map_range _ hk, hYθ k (by omega)]
  have hyS : Risch.GC.K.Approx wθ.μ T (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))) YC :=
    approx_ySeriesT hμm (by omega) le_rfl C.n mc B u (Risch.GC.K.approx_xs wθ T) hthS hD0
  have hlenY : (ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))).length = T := by
    simp [ySeriesT, smul']
  have hwys : wC.ys.length = NC := by
    show ((ySeriesT C.n mc B u wθ.μ T (wθ.xs T) ((List.range T).map (lget wθ.ys))).take NC).length = NC
    rw [List.length_take, hlenY]; omega
  have hY : ∀ k < wC.ys.length, Risch.GC.K.ev wC.μ (lget wC.ys k) = PowerSeries.coeff k YC := by
    intro k hk
    rw [hwys] at hk
    show Risch.GC.K.ev wθ.μ (lget ((ySeriesT C.n mc B u wθ.μ T (wθ.xs T)
      ((List.range T).map (lget wθ.ys))).take NC) k) = _
    rw [Risch.AlgC.M4.P6.lget_take' hk]
    exact hyS k (by omega)
  have hz0 : Risch.GC.K.ev wC.μ wC.z0 = PowerSeries.coeff wC.ys.length YC := by
    rw [hwys]; exact hyS NC (by omega)
  have hχθ : (chiTheta hmax hspan u hd).symm (thetaF hmax u) = yF (thetaCurve C.n mc u) := by
    rw [AlgEquiv.symm_apply_eq, chiTheta_root]
  have hεθ : ε (thetaF hmax u) = ofPS _ Yθ := by
    show ψ ((chiTheta hmax hspan u hd).symm (thetaF hmax u)) = _
    rw [hχθ, hψy]
  have hval : ∀ v : List (Poly K), ε (Risch.GC.K.vecL B C (toB C.n mc u v)) =
      ofPS _ (∑ i ∈ Finset.range C.n, Polynomial.aeval xs (tp (lget v i)) * Yθ ^ i) := by
    intro v
    rw [vecL_toB hmax u v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eps_poly ε xs hεx hεK, hεθ, map_mul, map_pow]
  -- the denominator's order
  have hDall : tp (denExcept B C.n C.n) ≠ 0 := by
    intro h0
    have := hmax.order.den_ne
    rw [Risch.GC.K.toPoly_denAll] at h0
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    exact this k (List.mem_range.1 hk) (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))
  have hdT0 : denT C B wC ≠ 0 := Risch.GC.K.aeval_xPS_ne_zero hc0 he hDall
  set od := (denT C B wC).order.toNat
  have hod : od ≤ (tp (denExcept B C.n C.n)).natDegree * wθ.e := by
    have h3 := order_aeval_le (K := K) (Risch.GC.K.ev wθ.μ wθ.α) (Risch.GC.K.ev wθ.μ wθ.c) hc0 wθ.e he _ hDall
    have hfin : (denT C B wC).order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    have h4 : (denT C B wC).order ≤ _ := h3
    rw [← ENat.natCast_toNat hfin] at h4
    exact_mod_cast h4
  have hodN : od + 1 < wC.ys.length := by
    rw [hwys]
    have h1 : (tp (denExcept B C.n C.n)).natDegree * wθ.e ≤
        wθ.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  exact ⟨Yθ, YC, od, hYθ, hY, fun v => numT_eq wC ε YC hεx hεK hεy hmax (toB C.n mc u v) _ (hval v),
    fun j hj => PowerSeries.coeff_of_lt_order_toNat _ hj, PowerSeries.coeff_order hdT0, hodN⟩

end Main

end Risch.GC.C2
