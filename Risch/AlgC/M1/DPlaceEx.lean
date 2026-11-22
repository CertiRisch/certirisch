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

/-- **The lift.** -/
theorem exists_lift (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ} (hT : superF inp.C = some T)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) :
    ∃ φ : L →+* LaurentSeries Ck, (∀ W, φ (R.ψ W) = expand s hs W) ∧ φ R.y = Y := by
  set τ : R.Kx →+* LaurentSeries Ck := (expand s hs).comp R.eψ.symm.toRingHom
  letI : Algebra R.Kx (LaurentSeries Ck) := τ.toAlgebra
  have hmin : minpoly R.Kx R.y = R.fK :=
    (minpoly.eq_of_irreducible_of_monic (R.fK_irreducible hS) R.aeval_y_fK R.fK_monic).symm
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

/-- **The place through `(s, Y)`**: the lift is compatible with the derivations, `w = s′`. -/
theorem lift_deriv (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {T : PQ} (hT : superF inp.C = some T)
    (s : LaurentSeries Ck) (hs : IsTransc s) (Y : LaurentSeries Ck)
    (hY : Y ^ inp.C.n = expand s hs (ι (tCk T))) (φ : L →+* LaurentSeries Ck)
    (hφ : ∀ W, φ (R.ψ W) = expand s hs W) (hφy : φ R.y = Y) (z : L) :
    ld (φ z) = φ (z′) * ld s := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  obtain ⟨T', hTT, hn2, hd2, -⟩ := infData_facts hS
  have hTe : T' = T := Option.some.inj (hTT.symm.trans hT)
  rw [hTe] at hd2
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hT' : superF (gin inp).C = some T := hT
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow inp.C hS)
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

/-- **The `DPlace` through `(s, Y)`.** -/
noncomputable def dplaceOf (φ : L →+* LaurentSeries Ck) (s : LaurentSeries Ck) (hφC : ∀ k : Ck, φ (algebraMap Ck L k) = HahnSeries.C k)
    (hs0 : ld s ≠ 0) (hd : ∀ z, ld (φ z) = φ (z′) * ld s) : DPlace Ck L :=
  ⟨φ, hφC, ld s, hs0, hd⟩

end Risch.AlgC.M1
