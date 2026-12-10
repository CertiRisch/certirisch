import Risch.AlgC.M4.P6.UnramPlace
import Risch.AlgC.M4.Chart

/-!
# ADR 0062 P6 (§2.27, A): a checked witness at a ramified place of P

`exists_checked_ram_P`: at a point where `F_y = 0` (so `F_x ≠ 0` and `e = mult ≥ 2`), milestone 3's K0-H6 assembly
with the normalized branch (`ram_branch`), the ramified seed and its Hensel data (`ramSeed_hensel`, the generic
`extW_hensel`, `M = N + e − 1`), the uniformizer `G(x, y)` (`exists_unif_poly`, `unif_order`), and the residue map
pinned by `ringHom_ext_OC_P`. The unramified case is `exists_checked_unram_P` (UnramPlace.lean).

(The unramified file's description follows, for its shared prefix.)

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

set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H6 on class P (ramified).** A `K`-linear surjection `φ : OC → K(θ)` at a point where `F_y = 0` (so
`F_x ≠ 0`, and `e = mult ≥ 2`) has a checked witness naming its kernel. -/
theorem exists_checked_ram_P {C : Curve K} [Fact (Irreducible C.toPolyK)]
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
    (hyR : ((derivative (C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))))).map
      (evalRingHom (Risch.GC.K.ev μ α))).eval (Risch.GC.K.ev μ y0) = 0)
    (hxR : ((Risch.AlgC.M4.dXR (C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))))).map
      (evalRingHom (Risch.GC.K.ev μ α))).eval (Risch.GC.K.ev μ y0) ≠ 0) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧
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
  -- the ramified branch over `Kμ`
  set FE := C.toPoly.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))) with hFE
  have hfib : FE.map (evalRingHom (ev μ α)) ≠ 0 := by
    rw [hFE, Polynomial.map_map]; exact ((Risch.GC.K.toPoly_monic C).map _).ne_zero
  obtain ⟨σ, c₀, υ, hσ0, hσ1, hc₀, hυ, he1, hFxy, hFyxy⟩ :=
    ram_branch FE (ev μ α) (ev μ y0) hon hyR (by rw [← Risch.AlgC.M4.dXR_eq_dXL]; exact hxR) hfib
  set e := (FE.map (evalRingHom (ev μ α))).rootMultiplicity (ev μ y0) with he_def
  have he2 : 2 ≤ e := by
    have := (one_lt_rootMultiplicity_iff_isRoot hfib).2 ⟨hon, by
      rw [IsRoot, ← Polynomial.derivative_map] at *; exact hyR⟩
    omega
  -- coordinates of the uniformizer `G(x, y)` and of a preimage of `θ`
  have : FiniteDimensional K (Risch.GC.K.Kμ μ) :=
    (AdjoinRoot.powerBasis (hμirr.ne_zero)).finite
  obtain ⟨G, hG0, hG1⟩ := exists_unif_poly (K := K) (L := Risch.GC.K.Kμ μ) (ev μ α) (ev μ y0)
  set zG : Risch.GC.K.OC C := ∑ i ∈ Finset.range (G.natDegree + 1),
    algebraMap K[X] (Risch.GC.K.OC C) (G.coeff i) * Risch.GC.K.yOC C ^ i with hzGdef
  obtain ⟨uG, -, huG⟩ := Risch.GC.K.exists_coords_of hB hspan _ zG.2
  obtain ⟨rr, hrr⟩ := hφs (AdjoinRoot.root (CPolynomial.toPoly μ))
  obtain ⟨ur, -, hur⟩ := Risch.GC.K.exists_coords_of hB hspan _ rr.2
  have hzG : Risch.GC.K.zOC hmax uG = zG := Subtype.ext huG
  have hzr : Risch.GC.K.zOC hmax ur = rr := Subtype.ext hur
  -- the denominator's order along `x = a₀ + c₀tᵉ`
  set xs := PowerSeries.C (ev μ α) + PowerSeries.C c₀ * PowerSeries.X ^ e with hxs
  set D : PowerSeries (Risch.GC.K.Kμ μ) := aeval xs (CPolynomial.toPoly (denExcept B C.n C.n)) with hDdef
  have hDne : D ≠ 0 := by
    have hcS : ev μ (Risch.GC.K.liftK μ c₀) ≠ 0 := by rw [Risch.GC.K.ev_liftK]; exact hc₀
    have := Risch.GC.K.aeval_xPS_ne_zero
      (w := ramSeed cπ cμ μ α e N₀ c₀ c₀⁻¹ 0 0 0 uG ur) hcS (by show 1 ≤ e; omega)
      (Risch.GC.K.toPoly_denAll_ne_zero hmax)
    rwa [xPS_ramSeed] at this
  obtain ⟨o, ho⟩ : ∃ o : ℕ, D.order = o :=
    ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hDne).ne |>.imp fun _ h => h.symm
  obtain ⟨hDo, hD0'⟩ := PowerSeries.order_eq_nat.1 ho
  -- the seed, its Hensel data, and the witness at precision `N + 1`
  set Y := PowerSeries.C (ev μ y0) + σ with hYdef
  set N := max N₀ (max e (o + 2)) with hN
  have hNe : e ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  set tail := PowerSeries.mk fun k => PowerSeries.coeff (k + N) Y with htail
  set Sd := ramSeed cπ cμ μ α e N c₀ c₀⁻¹ Y (PowerSeries.constantCoeff tail) (PowerSeries.constantCoeff υ)⁻¹
    uG ur with hS
  obtain ⟨Ft, hFt, hFt0, hz0, hFtd⟩ := ramSeed_hensel C μ α cπ cμ uG ur e N (by omega) hNe c₀ c₀⁻¹ Y υ hυ
    hFxy hFyxy
  set W := Risch.GC.K.extW Sd tail 1 with hW
  have hhen := Risch.GC.K.extW_hensel (C := C) (w := Sd) hμm' hdeg Ft hFt tail hFt0 hz0 hFtd 1 le_rfl
  have hWlen : W.ys.length = N + 1 := by
    rw [hW, Risch.GC.K.extW_ys_length]; simp [Sd, ramSeed]
  have hSlen : Sd.ys.length = N := by simp [Sd, ramSeed]
  have hWys : ∀ j < N + 1, ev μ (lget W.ys j) = PowerSeries.coeff j Y := by
    intro j hj
    have := Risch.GC.K.lget_extW_ys (w := Sd) tail 1 j
    rw [hSlen] at this
    show ev μ (lget (Risch.GC.K.extW Sd tail 1).ys j) = _
    rw [this]
    split_ifs with h1 h2
    · simp [Sd, ramSeed, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        Risch.GC.K.ev_liftK]
    · rw [htail, PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
  -- the expansion of `W`
  have : Fact (Irreducible (CPolynomial.toPoly W.μ)) := ⟨hμirr⟩
  have hc : ev W.μ W.c ≠ 0 := by
    show ev μ (Risch.GC.K.liftK μ c₀) ≠ 0; rw [Risch.GC.K.ev_liftK]; exact hc₀
  have he : 1 ≤ W.e := by show 1 ≤ e; omega
  have hxW : Risch.GC.K.xPS W = xs := xPS_ramSeed (cπ := cπ) (cμ := cμ) (N := N) (ci := c₀⁻¹) (Y := Y)
    (z0v := PowerSeries.constantCoeff tail) (dinvv := (PowerSeries.constantCoeff υ)⁻¹) (u := uG) (r := ur)
  have hys : 0 < W.ys.length := by omega
  have hYeq : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS W) (CPolynomial.toPoly (Risch.GC.K.coefA C i)) * Y ^ i = 0 := by
    rw [hxW, ← evalSerL_toPoly_map]; exact hFxy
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
      show _ = ev μ (Risch.GC.K.liftK μ (PowerSeries.coeff 1 tail))
      rw [Risch.GC.K.ev_liftK, htail, PowerSeries.coeff_mk, add_comm]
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
    · rw [resW_yOCK hε' hys, hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hYdef, map_add, PowerSeries.constantCoeff_C, hσ0,
      add_zero, hy]
  -- the readings at `T = N + e + 1`
  have hT : max (W.M + 1) (W.ys.length + 1) = N + e + 1 := by
    rw [hWlen, show W.M = N + e - 1 + 1 from rfl]; omega
  have hD' : Risch.GC.K.rhoW W (CPolynomial.toPoly (denExcept B C.n C.n)) = D := by
    show aeval (Risch.GC.K.xPS W) _ = D; rw [hxW]
  have hodd : o + 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  -- the uniformizer
  have hπW : Risch.GC.K.ev2 W (CPolynomial.toPoly π) = 0 := by rw [ev2_eq_aeval]; exact hπα
  have hσy : Risch.GC.K.sigmaW hε (Risch.GC.K.yOC C) = Y := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [Risch.GC.K.sigmaW, Risch.GC.K.ofPS_sigma]
    show ε (yF C) = _
    rw [hεdef, yF, AdjoinRoot.lift_root]
  have hρG : (evalSerL (G.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))) xs Y).order = (1 : ℕ) :=
    unif_order _ (ev μ α) (ev μ y0) c₀ e he2 σ hσ0 hσ1 hG0 hG1
  have hσG : Risch.GC.K.sigmaW hε zG = evalSerL (G.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))) xs Y := by
    rw [hzGdef, map_sum, evalSerL, Polynomial.map_map, Polynomial.eval_eq_sum_range' (n := G.natDegree + 1)
      ((natDegree_map_le).trans_lt (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hσy, Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap, coeff_map, RingHom.comp_apply,
      coe_mapRingHom, coe_eval₂RingHom, ← aeval_eq_eval₂_map]
    show aeval (Risch.GC.K.xPS W) (G.coeff i) * Y ^ i = _
    rw [hxW]
  have hu : sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 < W.ys.length ∧
    sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).1 =
      sord W.μ (max (W.M + 1) (W.ys.length + 1))
        (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 := by
    obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm' (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.unif
    have hmul := Risch.GC.K.sigma_zOC_mul hε hmax W.unif
    have hσ : Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax W.unif) =
        evalSerL (G.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))) xs Y := by
      show Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax uG) = _
      rw [hzG, hσG]
    rw [hσ, hD'] at hmul
    have hord : (evalSerL (G.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))) xs Y * D).order = (o + 1 : ℕ) := by
      rw [PowerSeries.order_mul, hρG, ho]; push_cast; ring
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
    Risch.GC.K.nred_eq_one hμm' hdeg (by
      show ev μ (Risch.GC.K.liftK μ c₀ * Risch.GC.K.liftK μ c₀⁻¹) = 1
      rw [map_mul, Risch.GC.K.ev_liftK, Risch.GC.K.ev_liftK, mul_inv_cancel₀ hc₀])
  have hcheck : checkPlaceK S C B π W = true := by
    simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπm, hμm⟩, hπ⟩, hμ⟩, he⟩, hαr⟩, hcu⟩, by rw [hWlen]; show N + 1 ≤ N + e - 1 + 1; omega⟩,
      hhen⟩, hu⟩, hr⟩
  -- the place
  obtain ⟨ε', hε', hval, -⟩ := Risch.GC.K.placeOf_spec hmax W hcheck
  have hplace : Risch.GC.K.placeOf W hcheck = RingHom.ker φ := by
    have hε'' := Classical.choose_spec (Risch.GC.K.exists_expansion S C B π W hcheck)
    show placeW hε'' = _
    rw [← Risch.GC.K.ker_resW hε'', hres hε'']
  refine ⟨W, hcheck, ⟨ε', hε', hplace ▸ hval⟩, ?_, rfl, rfl, ?_⟩
  · rw [hWlen]; have := le_max_left N₀ (max e (o + 2)); omega
  · rw [hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hYdef, map_add,
      PowerSeries.constantCoeff_C, hσ0, add_zero]


end Risch.AlgC.M4.P6
