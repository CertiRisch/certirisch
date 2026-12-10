import Risch.AlgC.M4.P6.RamPlace

/-!
# ADR 0062 P6 (§2.27, A): a checked witness at an unramified place of P

Milestone 3's K0-H6 `exists_checked_of_resMapK` (G5/K/PlaceWit) on class P, its text with `F` in place of `yⁿ − f`:
the seed's root and derivative are `F(a₀, b₀) = 0` and `F_y(a₀, b₀) ≠ 0` (Hensel on `F` itself), and the residue
map is pinned by `ringHom_ext_OC_P` (`OC = K[x][y]`, `normal_main`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Risch.GC Risch.GC.K Risch.G5.K
open Risch.AlgC (IrrCertSystem)
open Polynomial CompPoly IsDedekindDomain IntermediateField

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- **K0-H6 on class P (unramified).** A `K`-linear surjection `φ : OC → K(θ)` at a point where `F_y ≠ 0` has a
checked witness (`e = 1`) naming its kernel. -/
theorem exists_checked_unram_P {C : Curve K} [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc)
    (hspan : OrderBasis.span C B = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)))
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1)
    (μ : Poly K) (cμ : W) (hμ : S.check μ cμ = true) (hμm : μ.leadingCoeff = 1)
    (φ : OC C →+* Risch.GC.K.Kμ μ) (hφs : Function.Surjective φ)
    (hK : ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ μ) a)
    (hπ0 : φ (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly π)) = 0)
    (α y0 : Poly K) (hx : φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = Risch.GC.K.ev μ α)
    (hy : φ (yOC C) = Risch.GC.K.ev μ y0)
    (hyP : ((derivative (C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))))).map
      (evalRingHom (Risch.GC.K.ev μ α))).eval (Risch.GC.K.ev μ y0) ≠ 0) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ Risch.GC.K.ev μ (lget w.ys 0) = Risch.GC.K.ev μ y0 := by
  classical
  have hB := hmax
  have hμm' := monic_of_lc hμm
  have hμirr := S.sound _ _ hμ
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hdeg : 0 < (CPolynomial.toPoly μ).natDegree := hμirr.natDegree_pos
  have : CharZero (Risch.GC.K.Kμ μ) :=
    charZero_of_injective_algebraMap (algebraMap K (Risch.GC.K.Kμ μ)).injective
  have hπirr := S.sound _ _ hπ
  have hπφ := hπ0
  have hα := hx
  -- `φ` on `K[x]` is evaluation at `α` (constants: `hK`, the `K`-linearity; `main`'s used `ℚ →+* _`'s
  -- uniqueness)
  have hφa : ∀ a : K[X], φ (algebraMap K[X] (Risch.GC.K.OC C) a) = aeval (Risch.GC.K.ev μ α) a := by
    intro a
    have : φ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = (aeval (Risch.GC.K.ev μ α)).toRingHom :=
      Polynomial.ringHom_ext (fun q => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
        exact hK q)
        (by simp [hα])
    exact RingHom.congr_fun this a
  have hon : ((C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))).map (evalRingHom (ev μ α))).eval
      (ev μ y0) = 0 := by
    have h0 := congrArg φ (aeval_yOC C)
    rw [map_zero, aeval_def, Polynomial.hom_eval₂, hy] at h0
    rw [Polynomial.map_map, Polynomial.eval_map]
    rw [← h0]
    congr 1
    exact Polynomial.ringHom_ext (fun q => by simp [hφa, hK]) (by simp [hφa])
  have hπα : aeval (ev μ α) (CPolynomial.toPoly π) = 0 := by rw [← hφa, hπφ]
  set D0 : Risch.GC.K.Kμ μ := ((derivative (C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))))).map
    (evalRingHom (ev μ α))).eval (ev μ y0) with hD0
  have hD0ne : D0 ≠ 0 := hyP
  set dinv : (Poly K) := Risch.GC.K.liftK μ D0⁻¹
  have hdinv : D0 * ev μ dinv = 1 := by rw [Risch.GC.K.ev_liftK]; exact mul_inv_cancel₀ hD0ne
  -- coordinates of `π(x)` and of a preimage of `θ`
  obtain ⟨uπ, -, huπ⟩ := Risch.GC.K.exists_coords_of hB hspan _ (algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly π)).2
  obtain ⟨rr, hrr⟩ := hφs (AdjoinRoot.root (CPolynomial.toPoly μ))
  obtain ⟨ur, -, hur⟩ := Risch.GC.K.exists_coords_of hB hspan _ rr.2
  have hzπ : Risch.GC.K.zOC hmax uπ = algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly π) := Subtype.ext huπ
  have hzr : Risch.GC.K.zOC hmax ur = rr := Subtype.ext hur
  -- the seed and its root `Y`
  set Sd := seedW cπ μ cμ α y0 dinv uπ ur with hS
  set F0 := Risch.GC.K.fPS C Sd with hF0
  have hcc : ∀ a : K[X], PowerSeries.constantCoeff (aeval (Risch.GC.K.xPS Sd) a) = aeval (ev μ α) a := fun a =>
    (Risch.GC.K.constantCoeff_rhoW (w := Sd) le_rfl a).trans (ev2_eq_aeval Sd a)
  have hF0bar : F0.map PowerSeries.constantCoeff =
      (C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))).map (evalRingHom (ev μ α)) := by
    rw [hF0, fPS_seedW, Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcc, RingHom.comp_apply, coe_evalRingHom,
      coe_mapRingHom, Polynomial.eval_map, ← aeval_def]
  have h₁ : (F0.map PowerSeries.constantCoeff).eval (ev μ y0) = 0 := by
    rw [hF0bar]; exact hon
  have h₂' : (F0.map PowerSeries.constantCoeff).derivative.eval (ev μ y0) = D0 := by
    rw [hF0bar, Polynomial.derivative_map]
  obtain ⟨Y, hYr, hY0⟩ := PowerSeries.exists_root_hensel F0 (ev μ y0) h₁ (by rw [h₂']; exact hD0ne)
  -- the denominator's order
  set D : PowerSeries (Risch.GC.K.Kμ μ) := aeval (Risch.GC.K.xPS Sd) (CPolynomial.toPoly (denExcept B C.n C.n)) with hDdef
  have hDne : D ≠ 0 := Risch.GC.K.aeval_xPS_ne_zero (w := Sd)
    (show ev μ 1 ≠ 0 by rw [map_one]; exact one_ne_zero) le_rfl (Risch.GC.K.toPoly_denAll_ne_zero hmax)
  obtain ⟨o, ho⟩ : ∃ o : ℕ, D.order = o :=
    ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hDne).ne |>.imp fun _ h => h.symm
  obtain ⟨hDo, hD0'⟩ := PowerSeries.order_eq_nat.1 ho
  -- the witness at precision `N`
  set N := max N₀ (o + 2) with hN
  have hN1 : 1 ≤ N := by omega
  set W := Risch.GC.K.extW Sd Y N with hW
  have hWlen : W.ys.length = N := by rw [hW, Risch.GC.K.extW_ys_length, show Sd.ys.length = 0 from rfl, zero_add]
  have hWys : ∀ j < N, ev μ (lget W.ys j) = PowerSeries.coeff j Y := by
    intro j hj
    have := Risch.GC.K.lget_extW_ys (w := Sd) Y N j
    simp only [show Sd.ys.length = 0 from rfl, Nat.not_lt_zero, ite_false, zero_add, hj, ite_true,
      Nat.sub_zero] at this
    exact this
  have hhen := Risch.GC.K.extW_hensel (C := C) (w := Sd) hμm' hdeg F0 (by rw [show Sd.M = 0 from rfl, pow_zero, map_one, one_mul]) Y hYr.eq_zero hY0
    (by rw [h₂']; exact hdinv) N hN1
  -- the expansion of `W`
  have : Fact (Irreducible (CPolynomial.toPoly W.μ)) := ⟨hμirr⟩
  have hc : ev W.μ W.c ≠ 0 := by show ev μ 1 ≠ 0; rw [map_one]; exact one_ne_zero
  have he : 1 ≤ W.e := le_rfl
  have hys : 0 < W.ys.length := by omega
  have hYeq : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS W) (CPolynomial.toPoly (Risch.GC.K.coefA C i)) * Y ^ i = 0 := by
    have h := hYr.eq_zero
    rw [hF0, fPS_seedW, ← sum_coefA C, Polynomial.map_sum, Polynomial.eval_finsetSum] at h
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact h
  set ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ W.μ) := AdjoinRoot.lift (Risch.GC.K.epsQ hc he)
    (HahnSeries.ofPowerSeries ℤ _ Y) (Risch.GC.K.eval₂_toPolyK hc he Y hYeq) with hεdef
  have hε : Risch.GC.K.IsExpansion C W (RingEquiv.refl _) ε := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hεdef, xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X,
        Risch.GC.K.epsQ_algebraMap, Polynomial.aeval_X]
      ext g
      rw [HahnSeries.map_coeff]
      rfl
    · intro i hi
      rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff]
      exact (hWys i (by omega)).symm
    · rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff, hWlen]
      show _ = ev μ (Risch.GC.K.liftK μ (PowerSeries.coeff N Y))
      rw [Risch.GC.K.ev_liftK]
    · -- amendment B: `ε` is `K`-linear (as `Risch.GC.K.exists_expansion`)
      intro a
      rw [hεdef, IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, Risch.GC.K.epsQ_algebraMap,
        Polynomial.aeval_C]
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      rfl
  -- every expansion of `W` has residue map `φ`
  have hres : ∀ {ε' : FF C →+* LaurentSeries (Risch.GC.K.Kμ W.μ)} (hε' : Risch.GC.K.IsExpansion C W (RingEquiv.refl _) ε'),
      resW hε' = φ := by
    intro ε' hε'
    refine ringHom_ext_OC_P C hsm (fun a => ?_) ?_
    · rw [resW_algebraMapK hε' he, ev2_eq_aeval, hφa]
    · rw [resW_yOCK hε' hys, hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, hy]
  -- the readings at `T = N + 1`
  have hT : max (W.M + 1) (W.ys.length + 1) = N + 1 := by
    rw [hWlen, show W.M = 0 + N from rfl, zero_add, max_self]
  have hD' : Risch.GC.K.rhoW W (CPolynomial.toPoly (denExcept B C.n C.n)) = D := rfl
  have hodd : o + 2 ≤ N := le_max_right _ _
  -- the uniformizer
  have hπW : Risch.GC.K.ev2 W (CPolynomial.toPoly π) = 0 := by rw [ev2_eq_aeval]; exact hπα
  have hρπ : (Risch.GC.K.rhoW W (CPolynomial.toPoly π)).order = (1 : ℕ) := by
    have h1 := (Risch.GC.K.X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 1).2 le_rfl
    have h2 := (Risch.GC.K.X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 2).not.2 (by
      show ¬ 2 ≤ 1; omega)
    exact order_eq_one_of_dvd (by simpa using h1) h2
  have hu : sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 < W.ys.length ∧
    sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).1 =
      sord W.μ (max (W.M + 1) (W.ys.length + 1))
        (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 := by
    obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm' (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.unif
    have hmul := Risch.GC.K.sigma_zOC_mul hε hmax W.unif
    have hσ : Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax W.unif) = Risch.GC.K.rhoW W (CPolynomial.toPoly π) := by
      show Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax uπ) = _
      rw [hzπ, Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap]
    rw [hσ, hD'] at hmul
    have hord : (Risch.GC.K.rhoW W (CPolynomial.toPoly π) * D).order = (o + 1 : ℕ) := by
      rw [PowerSeries.order_mul, hρπ, ho]; push_cast; ring
    obtain ⟨hno, hn0⟩ := PowerSeries.order_eq_nat.1 hord
    rw [hmul] at hno hn0
    rw [hD'] at hd
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    have hsn := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hn hn0 hno
      (by rw [hWlen]; omega) (by rw [hT]; omega)
    rw [hsd, hsn]
    exact ⟨by omega, rfl⟩
  -- the residue generator
  have hr : (sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2 < W.ys.length ∧
      sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).1 ≥
        sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2) ∧
    nred W.μ (lget (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).1
        (sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2) -
      pXK * lget (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2
        (sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2)) = 0 := by
    obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm' (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.resgen
    have hmul := Risch.GC.K.sigma_zOC_mul hε hmax W.resgen
    have hσ : Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax W.resgen) = Risch.GC.K.sigmaW hε rr := by
      show Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax ur) = _
      rw [hzr]
    rw [hσ, hD'] at hmul
    rw [hD'] at hd
    have hcc : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε rr) = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      show resW hε rr = _
      rw [hres hε, hrr]
    have hlow : ∀ j < o, PowerSeries.coeff j (Risch.GC.K.sigmaW hε rr * D) = 0 := by
      have hX : PowerSeries.X ^ o ∣ Risch.GC.K.sigmaW hε rr * D :=
        dvd_mul_of_dvd_right (PowerSeries.X_pow_dvd_iff.2 hD0') _
      exact PowerSeries.X_pow_dvd_iff.1 hX
    have hco := Risch.GC.K.constantCoeff_mul_coeff (a := Risch.GC.K.sigmaW hε rr) (b := D) rfl (o := o) hD0'
    rw [hmul] at hlow hco
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    rw [hsd]
    refine ⟨⟨by omega, le_sord_of_coeff hμm' hn hlow (by rw [hWlen]; omega)
      (by rw [hT]; omega)⟩, ?_⟩
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', map_sub, map_mul, hn o (by omega), hd o (by omega),
      ← hco, hcc]
    have : ev W.μ pXK = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      rw [Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
    rw [this, sub_self]
  -- `π(α) = 0` and `c·cinv = 1`
  have hαr : nred W.μ (sevalQ W.μ 1 π [W.α]).head! = 0 := by
    have hx : Risch.GC.K.Approx W.μ 1 [W.α] (PowerSeries.C (ev W.μ W.α)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm' le_rfl π hx 0 one_pos
    rw [Risch.GC.K.aeval_C_eq, PowerSeries.coeff_zero_C, ← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', h, hπW]
  have hcu : nred W.μ (W.c * W.cinv) = 1 :=
    Risch.GC.K.nred_eq_one hμm' hdeg (by show ev μ (1 * 1) = 1; rw [mul_one, map_one])
  have hcheck : checkPlaceK S C B π W = true := by
    simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπm, hμm⟩, hπ⟩, hμ⟩, he⟩, hαr⟩, hcu⟩, by rw [hWlen]; exact le_of_eq (zero_add N).symm⟩,
      hhen⟩, hu⟩, hr⟩
  -- the place
  obtain ⟨ε', hε', hval, -⟩ := Risch.GC.K.placeOf_spec hmax W hcheck
  have hplace : Risch.GC.K.placeOf W hcheck = RingHom.ker φ := by
    have hε'' := Classical.choose_spec (Risch.GC.K.exists_expansion S C B π W hcheck)
    show placeW hε'' = _
    rw [← Risch.GC.K.ker_resW hε'', hres hε'']
  refine ⟨W, hcheck, ⟨ε', hε', hplace ▸ hval⟩, rfl, ?_, rfl, rfl, ?_⟩
  · rw [hWlen]; exact le_max_left _ _
  · rw [hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]

end Risch.AlgC.M4.P6
