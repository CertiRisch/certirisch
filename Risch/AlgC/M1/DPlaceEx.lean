import Risch.AlgC.M1.ResFin

/-!
# ADR 0054 stage P5 (M1⁰): places through a point (for M1-S13⁰)

Given a transcendental Laurent series `s` and `Y` with `Yⁿ = T(s)`, a realization of a G5 curve has a
ring hom `φ : L → Ck⸨t⸩` with `x ↦ s`, `y ↦ Y` (`exists_lift`; `f` is `y`'s minimal polynomial over
`Ck⟮x⟯`), compatible with the derivations through `w = s′` (`dplaceOf`).
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- **The lift, from its inputs** (ADR 0060 S3: `f` irreducible over `Ck⟮x⟯`, generalized in place). -/
theorem exists_lift_of (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) {T : PQ} (hT : superF inp.C = some T)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) :
    ∃ φ : L →+* LaurentSeries Ck, (∀ W, φ (R.ψ W) = expand s hs W) ∧ φ R.y = Y := by
  set τ : R.Kx →+* LaurentSeries Ck := (expand s hs).comp R.eψ.symm.toRingHom
  letI : Algebra R.Kx (LaurentSeries Ck) := τ.toAlgebra
  have hmin : minpoly R.Kx R.y = R.fK :=
    (minpoly.eq_of_irreducible_of_monic hirr R.aeval_y_fK R.fK_monic).symm
  let pb := IntermediateField.adjoin.powerBasis R.y_isIntegral
  have hroot : aeval Y (minpoly R.Kx pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin, AlgReal.fK,
      aeval_def, eval₂_map]
    have hστ : (algebraMap R.Kx (LaurentSeries Ck)).comp R.σ =
        (expand s hs).comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck))) := by
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, AlgReal.σ, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingHom.algebraMap_toAlgebra, τ, RingEquiv.symm_apply_apply]
    rw [hστ, toPoly_of_superF inp.C hT]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, coe_mapRingHom]
    rw [hY, sub_eq_zero]
    rfl
  set φ₀ := (pb.lift Y hroot).toRingHom
  have htop : IntermediateField.adjoin R.Kx {R.y} = ⊤ := R.adjoin_y_eq_top
  let e : L ≃+* IntermediateField.adjoin R.Kx {R.y} :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toRingEquiv
  refine ⟨φ₀.comp e.toRingHom, fun W => ?_, ?_⟩
  · have h1 : e (R.ψ W) = algebraMap R.Kx _ (R.eψ W) := by
      apply Subtype.ext; rfl
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1]
    simp only [φ₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    show τ _ = _
    simp [τ]
  · have h1 : e R.y = pb.gen := by
      apply Subtype.ext; rfl
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1]
    exact pb.lift_gen Y hroot

/-- **The place through `(s, Y)`, from its inputs** (ADR 0060 S3: generalized in place). -/
theorem lift_deriv_of (R : AlgReal inp Ck L) (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n)
    [hF : Fact (Irreducible inp.C.toPolyK)] {T : PQ} (hT : superF inp.C = some T) (hd2 : 1 ≤ T.natDegree)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) (φ : L →+* LaurentSeries Ck)
    (hφ : ∀ W, φ (R.ψ W) = expand s hs W) (hφy : φ R.y = Y) (z : L) :
    ld (φ z) = φ (z′) * ld s := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := hF
  set G := R.toGd hdeg
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hT' : superF (gin inp).C = some T := hT
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow_of hT)
  obtain ⟨W, hW⟩ := G.decomp hmax z
  have hGψ : ∀ a, G.ψ a = R.ψ a := fun a => rfl
  have hTe : expand s hs (ι (tCk T)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective Ck)).2 (tCk_ne_zero hT' hT0))
  have hY0 : Y ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hY; exact hTe hY.symm
  have hn0 : (inp.C.n : LaurentSeries Ck) ≠ 0 := by
    rw [← map_natCast (algebraMap Ck (LaurentSeries Ck))]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
  have hldY : (inp.C.n : LaurentSeries Ck) * expand s hs (ι (tCk T)) * ld Y =
      expand s hs (ratDeriv (ι (tCk T))) * ld s * Y := by
    have h1 := congrArg ld hY
    rw [ld_pow, ld_expand] at h1
    have hYn : Y ^ inp.C.n = Y ^ (inp.C.n - 1) * Y := by rw [← pow_succ]; congr 1; omega
    rw [← hY, hYn, ← h1]; ring
  have hterm : ∀ (a : RatFunc Ck) (k : ℕ), ld (φ (G.ψ a * G.y ^ k)) = φ ((G.ψ a * G.y ^ k)′) * ld s := by
    intro a k
    rw [G.deriv_mono hT' hT0 (show 1 ≤ (gin inp).C.n from show 1 ≤ inp.C.n by omega) a k]
    simp only [map_mul, map_pow, hGψ, hφ, show G.y = R.y from rfl, hφy]
    rw [ld_mul, ld_pow, ld_expand]
    simp only [map_add, map_mul, map_div₀, map_natCast]
    simp only [show (gin inp).C.n = inp.C.n from rfl]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hYk : Y ^ k = Y ^ (k - 1) * Y := by rw [← pow_succ]; congr 1; omega
      have key : (k : LaurentSeries Ck) * expand s hs (ratDeriv (ι (tCk T))) /
          ((inp.C.n : LaurentSeries Ck) * expand s hs (ι (tCk T))) * expand s hs a * Y ^ k * ld s =
          expand s hs a * ((k : LaurentSeries Ck) * Y ^ (k - 1) * ld Y) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hn0 hTe)]
        calc _ = expand s hs a * (k : LaurentSeries Ck) * Y ^ (k - 1) *
              (expand s hs (ratDeriv (ι (tCk T))) * ld s * Y) := by rw [hYk]; ring
          _ = expand s hs a * (k : LaurentSeries Ck) * Y ^ (k - 1) *
              ((inp.C.n : LaurentSeries Ck) * expand s hs (ι (tCk T)) * ld Y) := by rw [hldY]
          _ = _ := by ring
      rw [← key]; ring
  rw [hW, map_sum, map_sum, map_sum, Finset.sum_mul, ld, map_sum]
  exact Finset.sum_congr rfl fun k _ => hterm (W k) k

/-- **The lift.** -/
theorem exists_lift (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ} (hT : superF inp.C = some T)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) :
    ∃ φ : L →+* LaurentSeries Ck, (∀ W, φ (R.ψ W) = expand s hs W) ∧ φ R.y = Y :=
  exists_lift_of R (R.fK_irreducible hS) hT s hs Y hY

/-- **The place through `(s, Y)`**: the lift is compatible with the derivations, `w = s′`. -/
theorem lift_deriv (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ} (hT : superF inp.C = some T)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) (φ : L →+* LaurentSeries Ck)
    (hφ : ∀ W, φ (R.ψ W) = expand s hs W) (hφy : φ R.y = Y) (z : L) :
    ld (φ z) = φ (z′) * ld s := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T', hTT, hn2, hd2, -⟩ := infData_facts hS
  have hTe : T' = T := Option.some.inj (hTT.symm.trans hT)
  rw [hTe] at hd2
  exact lift_deriv_of R (R.deg hS) hT (by omega) s hs Y hY φ hφ hφy z

/-- **The `DPlace` through `(s, Y)`.** -/
noncomputable def dplaceOf (φ : L →+* LaurentSeries Ck) (s : LaurentSeries Ck) (hφC : ∀ k : Ck, φ (algebraMap Ck L k) = HahnSeries.C k)
    (hs0 : ld s ≠ 0) (hd : ∀ z, ld (φ z) = φ (z′) * ld s) : DPlace Ck L :=
  ⟨φ, hφC, ld s, hs0, hd⟩

/-! ### Explicit points `(α, β)` -/

section Points

open Risch.Super

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- Data of a parametrized point `(α, β)` of `yⁿ = T`: `x ↦ s = α + (order e ≥ 1)`, `y ↦ Y` regular with
`Y(0) = β` and `Yⁿ = T(s)`. -/
structure PtData (n : ℕ) (Tc : Ck[X]) (α β : Ck) where
  s : LaurentSeries Ck
  hs : IsTransc s
  Y : LaurentSeries Ck
  hY : Y ^ n = expand s hs (ι Tc)
  e : ℤ
  he : 1 ≤ e
  hse : (s - Cc α).orderTop = (e : WithTop ℤ)
  hY0 : (0 : WithTop ℤ) ≤ Y.orderTop
  hYc : Y.coeff 0 = β

lemma ld_ne_zero_of_order {s : LaurentSeries Ck} {α : Ck} {e : ℤ} (he : 1 ≤ e)
    (hse : (s - Cc α).orderTop = (e : WithTop ℤ)) : ld s ≠ 0 := by
  have h := orderTop_ld hse (by omega)
  rw [show ld (s - Cc α) = ld s - ld (Cc α) from map_sub _ _ _, Risch.GCInt.C_eq_algebraMap', ld_C,
    sub_zero] at h
  intro h0; rw [h0, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h

/-- **An unramified point** (`T(α) ≠ 0`): `x = α + t`, `y = β·(T(α+t)/T(α))^{1/n}`. -/
noncomputable def ptUnram {n : ℕ} (hn : 0 < n) (Tc : Ck[X]) (α β : Ck) (hα : Tc.eval α ≠ 0)
    (hβ : β ^ n = Tc.eval α) : PtData n Tc α β :=
  have hG : PowerSeries.constantCoeff ((taylor α Tc : Ck[X]) : PowerSeries Ck) ≠ 0 := by
    rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα
  have hH0 : PowerSeries.constantCoeff (rootPS hn _ hG) ^ n = Tc.eval α := by
    rw [← map_pow, rootPS_pow, ofPS_coe_constantCoeff, taylor_coeff_zero]
  have hHne : PowerSeries.constantCoeff (rootPS hn _ hG) ≠ 0 := rootPS_constantCoeff hn _ hG
  { s := algebraMap Ck _ α + T
    hs := isTransc_shift α
    Y := HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C (β / PowerSeries.constantCoeff (rootPS hn _ hG)) *
      rootPS hn _ hG)
    hY := by
      rw [← map_pow, mul_pow, rootPS_pow, ← map_pow, div_pow, hβ, hH0, div_self hα, map_one, one_mul,
        expand_shift_poly, kap_eq]
    e := 1
    he := le_rfl
    hse := by
      rw [← Risch.GCInt.C_eq_algebraMap', add_sub_cancel_left]
      exact HahnSeries.orderTop_single one_ne_zero
    hY0 := (Risch.GC.le_orderTop_iff_coeff _ 0).2 fun i hi => Risch.GC.coeff_ofPS_neg _ hi
    hYc := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Risch.GC.coeff_ofPS_nat, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_C, div_mul_cancel₀ _ hHne] }

lemma powN_ofPS_nonneg {n : ℕ} (hn : 0 < n) (H : PowerSeries Ck) :
    (0 : WithTop ℤ) ≤ (powN hn (HahnSeries.ofPowerSeries ℤ Ck H)).orderTop := by
  refine (Risch.GC.le_orderTop_iff_coeff _ 0).2 fun i hi => ?_
  by_cases hd : (n : ℤ) ∣ i
  · obtain ⟨m, rfl⟩ := hd
    rw [powN_coeff_mul]
    exact Risch.GC.coeff_ofPS_neg _ (by
      by_contra h; push Not at h; have : (0 : ℤ) ≤ n * m := mul_nonneg (by positivity) h; omega)
  · exact powN_coeff_not_dvd hn _ hd

/-- **A ramified point** (`T(α) = 0`, a simple root): `x = α + tⁿ`, `y = t·Q(α+tⁿ)^{1/n}` with
`T = (X − α)·Q`. -/
noncomputable def ptRam {n : ℕ} (hn : 0 < n) (Tc : Ck[X]) (hTs : Squarefree Tc) (α : Ck)
    (hα : Tc.eval α = 0) : PtData n Tc α 0 :=
  have hfac : (X - Polynomial.C α) * (Tc /ₘ (X - Polynomial.C α)) = Tc := mul_divByMonic_eq_iff_isRoot.2 hα
  have hQα : (Tc /ₘ (X - Polynomial.C α)).eval α ≠ 0 := by
    intro h0
    have hdvd : (X - Polynomial.C α) * (X - Polynomial.C α) ∣ Tc := by
      rw [← hfac]; exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h0)
    exact not_isUnit_X_sub_C α (hTs _ hdvd)
  have hG : PowerSeries.constantCoeff ((taylor α (Tc /ₘ (X - Polynomial.C α)) : Ck[X]) : PowerSeries Ck) ≠ 0 := by
    rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hQα
  have hkey : kap (taylor α Tc) = T * kap (taylor α (Tc /ₘ (X - Polynomial.C α))) := by
    conv_lhs => rw [← hfac]
    rw [taylor_mul, map_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right, kap, aeval_X]
  have hP := powN_ofPS_nonneg hn (rootPS hn _ hG)
  { s := powN hn (algebraMap Ck _ α + T)
    hs := isTransc_powN hn (isTransc_shift α)
    Y := T * powN hn (HahnSeries.ofPowerSeries ℤ Ck (rootPS hn _ hG))
    hY := by
      rw [expand_powN hn (isTransc_shift α), expand_shift_poly, hkey, map_mul, powN_T, mul_pow,
        ← map_pow, ← map_pow, rootPS_pow, kap_eq]
    e := n
    he := by exact_mod_cast hn
    hse := by
      rw [map_add, powN_algebraMap, powN_T, ← Risch.GCInt.C_eq_algebraMap', add_sub_cancel_left]
      unfold T
      rw [HahnSeries.single_pow, HahnSeries.orderTop_single (by simp)]
      simp
    hY0 := by
      rw [HahnSeries.orderTop_mul]
      have h1 : (0 : WithTop ℤ) ≤ (T : LaurentSeries Ck).orderTop := by
        unfold T; rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_le_coe.2 (by norm_num)
      simpa using add_le_add h1 hP
    hYc := by
      unfold T
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le
        (WithTop.coe_lt_coe.2 (by norm_num : (0 : ℤ) - 1 < 0)) hP) }

end Points

/-- **A place through every point `(α, β)`** of `yⁿ = T` in a realization. -/
theorem exists_dplace_of (R : AlgReal inp Ck L) (hirr : Irreducible R.fK)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n) [Fact (Irreducible inp.C.toPolyK)]
    {T : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (CPolynomial.toPoly T)) (hd1 : 1 ≤ T.natDegree)
    (α β : Ck) (hβ : β ^ inp.C.n = (tCk T).eval α) :
    ∃ (p : DPlace Ck L) (D : PtData inp.C.n (tCk T) α β), (∀ W, p.φ (R.ψ W) = expand D.s D.hs W) ∧
      p.φ R.y = D.Y ∧ p.w = ld D.s := by
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hTs : Squarefree (tCk (Ck := Ck) T) :=
    squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq)
  have hn : 0 < inp.C.n := by omega
  have hD : PtData inp.C.n (tCk T) α β := by
    by_cases hα : (tCk (Ck := Ck) T).eval α = 0
    · have hβ0 : β = 0 := by rw [hα] at hβ; exact pow_eq_zero_iff (by omega) |>.1 hβ
      subst hβ0; exact ptRam hn _ hTs α hα
    · exact ptUnram hn _ α β hα hβ
  obtain ⟨φ, hφ, hφy⟩ := exists_lift_of R hirr hT hD.s hD.hs hD.Y hD.hY
  refine ⟨dplaceOf φ hD.s (fun k => by rw [← R.ψ_C, hφ, Hyp.expand_C, Risch.GCInt.C_eq_algebraMap'])
    (ld_ne_zero_of_order hD.he hD.hse) (lift_deriv_of R hdeg hT hd1 hD.s hD.hs hD.Y hD.hY φ hφ hφy), hD, hφ, hφy, rfl⟩

/-- **A place through every point `(α, β)`** of `yⁿ = T` in a realization. -/
theorem exists_dplace (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ} (hT : superF inp.C = some T)
    (α β : Ck) (hβ : β ^ inp.C.n = (tCk T).eval α) :
    ∃ (p : DPlace Ck L) (D : PtData inp.C.n (tCk T) α β), (∀ W, p.φ (R.ψ W) = expand D.s D.hs W) ∧
      p.φ R.y = D.Y ∧ p.w = ld D.s := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T', hTT, -, hd2, -⟩ := infData_facts hS
  have hTe : T' = T := Option.some.inj (hTT.symm.trans hT)
  obtain ⟨T'', hT'', hsq⟩ := squarefree_of_superM1 hS
  have hTe' : T'' = T := Option.some.inj (hT''.symm.trans hT)
  rw [hTe'] at hsq
  rw [hTe] at hd2
  exact exists_dplace_of R (R.fK_irreducible hS) (R.deg hS) hT hsq (by omega) α β hβ

end Risch.AlgC.M1
