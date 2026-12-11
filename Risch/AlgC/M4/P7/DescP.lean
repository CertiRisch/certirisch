import Risch.AlgC.M4.P7.PrecNP
import Risch.AlgC.M4.P4.BranchInf
import Risch.AlgC.M4.P7.LiftRiemP

/-!
# ADR 0062 P7 (D): descent on class P — a `DPlace` over every place (`dplace_surj_P`)

For a realization `R` of a class P input, every place `P` of `C` (finite or infinite) has a `DPlace` over it: a point
of `C` over `P` in `Ck` (`ncard_over`), P4's branch place at it (`exists_place_fin`, `exists_place_inf`), M1's
`dplace_over_of`, and place uniqueness (`place_uniqueτ`) through the center (`center_over_fin`, `center_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.Hyp

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- At an infinite place, `ord φ(x) < 0`. -/
lemma ord_x_neg_inf (hC : ClassP inp.C) (R : AlgReal inp Ck L) (p : DPlace Ck L) {w : Risch.GC.K.InfPlace inp.C}
    {k : ℕ} (hP : DOver R p (.inr w) k) : (p.φ R.x).order = -(k : ℤ) := by
  obtain ⟨hCs, hsq, -⟩ := id hC
  have hxv := val_xF_inf inp.C hCs hsq w
  rw [Risch.K0.Wrap.placeVal_eq, show WithZero.exp (1 : ℤ) = WithZero.exp (-(-1 : ℤ)) by norm_num] at hxv
  have hx0 : xF inp.C ≠ 0 := fun h => by
    rw [h] at hxv
    cases w with | mk v hv =>
      simp [Place.val] at hxv
      exact WithZero.exp_ne_zero hxv.symm
  have hord := hP.2 _ _ hx0 hxv
  rw [embR_x] at hord
  rw [hord]; ring

/-- **A `DPlace` over every place.** -/
theorem dplace_surj_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (P : Place inp.C) :
    ∃ (q : DPlace Ck L) (k : ℕ), DOver R q P k := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  set τ := algebraMap ℚ Ck with hτ
  have hne : {Q : Risch.AlgC.M3.PtK3 Ck | OverPlσP τ inp.C P Q}.ncard ≠ 0 := by
    rw [ncard_over inp.C τ hCs hsq hsm P]; exact (cntP_pos _ _).ne'
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero hne
  simp only [Set.mem_setOf_eq] at hQ
  rcases P with v | w <;> rcases Q with ⟨α, β⟩ | u
  · -- a finite place and a point `(α, β)` over it
    have hf0 : (FCk Ck inp.C).map (evalRingHom α) ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
    have hβ : β ∈ ((FCk Ck inp.C).map (evalRingHom α)).roots := (mem_roots hf0).2 hQ.1
    obtain ⟨Rs, hRc, hRs⟩ := root_data (inp := gin inp) hC α β hβ
    have he0 : 0 < rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) :=
      (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
    obtain ⟨ζ, hζ⟩ : Rs.Nonempty := Finset.card_pos.1 (by rw [hRc]; exact he0)
    obtain ⟨p, hpx, hp0, -⟩ := exists_place_fin (toGP R hC) α β ζ hf0 _ rfl he0 (hRs ζ hζ).1 (hRs ζ hζ).2 _ he0
      dvd_rfl
    have hpx' : p.φ R.x = algebraMap Ck (LaurentSeries Ck) α +
        T ^ rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) := hpx
    -- `π(x)` vanishes at the point
    obtain ⟨π, -, hπirr, hπv⟩ := exists_irr_mem inp.C v
    have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
      rw [hpx', ← Risch.GCInt.C_eq_algebraMap]
      refine le_trans (le_min (nn_C α).1 ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [T, HahnSeries.single_pow, one_pow, HahnSeries.orderTop_single one_ne_zero]
      simp
    have hc0 : (p.φ R.x).coeff 0 = α := by
      rw [hpx', HahnSeries.coeff_add, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_same,
        T, HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_of_ne (by simp; omega), add_zero]
    have hπα : π.eval₂ τ α = 0 := by
      have hlt : Risch.GC.K.Place.val inp.C (.inl v)
          (algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) π)) < 1 := by
        show v.valuation (FF inp.C) _ < 1
        rw [← IsScalarTower.algebraMap_apply, algebraMap_polyQ_FF, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hπv
      have := hQ.2 _ _ (inRK_vecX inp.C (by have := hCs.1; omega) π) hlt
      rwa [evKσ_vecX _ _ (by have := hCs.1; omega)] at this
    have hφπ := phi_poly_x R p hx π
    rw [hc0, hπα] at hφπ
    have hz0 : algebraMap ℚ[X] (FF inp.C) π ≠ 0 := by
      rw [algebraMap_polyQ_FF]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (OC inp.C) (FF inp.C))).2
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC inp.C))).2 hπirr.ne_zero)
    have hφne : p.φ (embR R (algebraMap ℚ[X] (FF inp.C) π)) ≠ 0 :=
      (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
    obtain ⟨P', k, hD⟩ := dplace_over_of Ck L R p ⟨_, hz0, by
      have := order_pos_of hφne hφπ.1 hφπ.2; omega⟩
    rcases P' with v' | w'
    · obtain ⟨-, -, hover⟩ := center_over_fin R p hD
      have hp0' : (p.φ R.y).coeff 0 = β := hp0
      rw [hc0, hp0'] at hover
      have := place_uniqueτ inp.C τ hCs hsq hsm (.inl v) (.inl v') _ hQ hover
      exact ⟨p, k, this ▸ hD⟩
    · exfalso
      have hneg := ord_x_neg_inf hC R p hD
      have hx0 : p.φ R.x ≠ 0 := by
        rw [← embR_x]; exact (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 (Risch.GC.xF_ne_zero inp.C)
      have := hx
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hneg] at this
      have hk := hD.1
      have := WithTop.coe_le_coe.1 this
      omega
  · exact (show False from hQ).elim
  · exact (show False from hQ).elim
  · -- an infinite place and a point `u` over it
    obtain ⟨p, hpx, hpy⟩ := exists_place_inf (toGP R hC) hC u (by rw [← topF_mapP]; exact hQ.1)
    have hpx' : p.φ R.x = T⁻¹ := hpx
    have hx0 : xF inp.C ≠ 0 := Risch.GC.xF_ne_zero inp.C
    have hφx : p.φ (embR R (xF inp.C)) ≠ 0 := (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hx0
    obtain ⟨P', k, hD⟩ := dplace_over_of Ck L R p ⟨_, hx0, by
      rw [embR_x, hpx', ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq]
      simp⟩
    rcases P' with v' | w'
    · exfalso
      have hxv : Place.val inp.C (.inl v') (xF inp.C) ≤ 1 := Risch.AlgC.M2.val_xF_le_one inp.C v'
      have h := ord_nonneg_of_val R p hD _ hxv
      rw [embR_x, hpx', ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, HahnSeries.orderTop_single one_ne_zero] at h
      have := WithTop.coe_le_coe.1 h
      simp at this
    · obtain ⟨-, hover⟩ := center_inf_over hC R p hD
      have hβ : (p.φ R.y * (p.φ R.x)⁻¹).coeff 0 = u := by
        rw [hpx', inv_inv, T, HahnSeries.coeff_mul_single, mul_one, zero_sub]
        exact hpy
      rw [hβ] at hover
      have := place_uniqueτ inp.C τ hCs hsq hsm (.inr w) (.inr w') _ hQ hover
      exact ⟨p, k, this ▸ hD⟩

/-- **A `DPlace` over a finite place for each embedding of its residue field**, reading every `c ∈ OC` as `σ(c̄)`. -/
theorem dplace_of_emb_fin_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (v : HeightOneSpectrum (OC inp.C))
    (σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : OC inp.C, (0 : WithTop ℤ) ≤ (q.φ (embR R c)).orderTop ∧
        (q.φ (embR R c)).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  set τ := algebraMap ℚ Ck with hτ
  set mk := Ideal.Quotient.mk v.asIdeal
  set ρ : OC inp.C →+* Ck := (σ : (OC inp.C ⧸ v.asIdeal) →+* Ck).comp mk with hρ
  set ξ := ρ (algebraMap ℚ[X] (OC inp.C) X) with hξ
  set η := ρ (yOC inp.C) with hη
  have hρhom : ρ.comp (algebraMap ℚ[X] (OC inp.C)) = Polynomial.eval₂RingHom τ ξ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have e1 : algebraMap ℚ[X] (OC inp.C) (Polynomial.C c) = algebraMap ℚ (OC inp.C) c := by
        rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (OC inp.C), Polynomial.algebraMap_eq]
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      change (σ : (OC inp.C ⧸ v.asIdeal) →+* Ck) (Ideal.Quotient.mk v.asIdeal
        (algebraMap ℚ[X] (OC inp.C) (Polynomial.C c))) = τ c
      rw [e1, Ideal.Quotient.mk_algebraMap]
      exact σ.commutes c
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rfl
  have hρq : ∀ b : ℚ[X], ρ (algebraMap ℚ[X] (OC inp.C) b) = b.eval₂ τ ξ := fun b =>
    congrArg (fun g : ℚ[X] →+* Ck => g b) hρhom
  -- coordinates of `OC`
  have hcoord : ∀ c : OC inp.C, ∃ b : Fin inp.C.n → ℚ[X],
      c = ∑ k : Fin inp.C.n, algebraMap ℚ[X] (OC inp.C) (b k) * yOC inp.C ^ (k : ℕ) ∧
      (c : FF inp.C) = ∑ k : Fin inp.C.n, algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (b k)) *
        yF inp.C ^ (k : ℕ) := by
    intro c
    obtain ⟨b, hb⟩ := normal_main inp.C hsm c
    refine ⟨b, ?_, hb⟩
    apply Subtype.ext
    rw [hb]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  -- the point is on the curve
  have hon : evalAt (inp.C.toPoly.map (mapRingHom τ)) ξ η = 0 := by
    rw [evalAt_map_eqτ, ← hρhom, ← Polynomial.hom_eval₂, ← aeval_def, Risch.G5.yOC_root, map_zero]
  -- the branch place at `(ξ, η)`
  have hf0 : (FCk Ck inp.C).map (evalRingHom ξ) ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
  have hβ : η ∈ ((FCk Ck inp.C).map (evalRingHom ξ)).roots := (mem_roots hf0).2 hon
  obtain ⟨Rs, hRc, hRs⟩ := root_data (inp := gin inp) hC ξ η hβ
  have he0 : 0 < rootMultiplicity η ((FCk Ck inp.C).map (evalRingHom ξ)) :=
    (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
  obtain ⟨ζ, hζ⟩ : Rs.Nonempty := Finset.card_pos.1 (by rw [hRc]; exact he0)
  obtain ⟨p, hpx, hp0, -⟩ := exists_place_fin (toGP R hC) ξ η ζ hf0 _ rfl he0 (hRs ζ hζ).1 (hRs ζ hζ).2 _ he0
    dvd_rfl
  have hpx' : p.φ R.x = algebraMap Ck (LaurentSeries Ck) ξ +
      T ^ rootMultiplicity η ((FCk Ck inp.C).map (evalRingHom ξ)) := hpx
  have hp0' : (p.φ R.y).coeff 0 = η := hp0
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [hpx', ← Risch.GCInt.C_eq_algebraMap]
    refine le_trans (le_min (nn_C ξ).1 ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [T, HahnSeries.single_pow, one_pow, HahnSeries.orderTop_single one_ne_zero]
    simp
  have hc0 : (p.φ R.x).coeff 0 = ξ := by
    rw [hpx', HahnSeries.coeff_add, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      T, HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_of_ne (by simp; omega), add_zero]
  -- seen through `π_v(x)`
  obtain ⟨π, -, hπirr, hπv⟩ := exists_irr_mem inp.C v
  have hπξ : π.eval₂ τ ξ = 0 := by
    rw [← hρq, hρ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hπv, map_zero]
  have hφπ := phi_poly_x R p hx π
  rw [hc0, hπξ] at hφπ
  have hz0 : algebraMap ℚ[X] (FF inp.C) π ≠ 0 := by
    rw [algebraMap_polyQ_FF]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (OC inp.C) (FF inp.C))).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC inp.C))).2 hπirr.ne_zero)
  have hφne : p.φ (embR R (algebraMap ℚ[X] (FF inp.C) π)) ≠ 0 :=
    (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
  obtain ⟨P', k, hD⟩ := dplace_over_of Ck L R p ⟨_, hz0, by
    have := order_pos_of hφne hφπ.1 hφπ.2; omega⟩
  rcases P' with v' | w'
  · have hyv : Place.val inp.C (.inl v') (yF inp.C) ≤ 1 := by
      show v'.valuation (FF inp.C) (algebraMap (OC inp.C) (FF inp.C) (yOC inp.C)) ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v'.intValuation_le_one _
    have hy := ord_nonneg_of_val R p hD _ hyv
    rw [embR_y] at hy
    have hval : ∀ c : OC inp.C, (0 : WithTop ℤ) ≤ (p.φ (embR R c)).orderTop ∧
        (p.φ (embR R c)).coeff 0 = σ (mk c) := by
      intro c
      obtain ⟨b, hbO, hbF⟩ := hcoord c
      rw [hbF, phi_embR_sum]
      refine ⟨(coeff0_sum_aeval hx hy b).1, ?_⟩
      rw [(coeff0_sum_aeval hx hy b).2, hc0, hp0']
      show _ = ρ c
      conv_rhs => rw [hbO]
      simp only [map_sum, map_mul, map_pow, hρq]
      rfl
    have hvv : v = v' := by
      have hle : v.asIdeal ≤ v'.asIdeal := by
        intro c hc
        by_cases hc0' : (c : FF inp.C) = 0
        · rw [show c = 0 from Subtype.ext hc0']; exact v'.asIdeal.zero_mem
        have hφc : p.φ (embR R c) ≠ 0 := (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hc0'
        obtain ⟨h1, h2⟩ := hval c
        rw [show mk c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at h2
        exact mem_of_order_pos R p v' k hD.2 c hc0' (order_pos_of hφc h1 h2)
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top hle)
    subst hvv
    exact ⟨p, k, hD, hx, hval⟩
  · exfalso
    have hneg := ord_x_neg_inf hC R p hD
    have hx0 : p.φ R.x ≠ 0 := by
      rw [← embR_x]; exact (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 (Risch.GC.xF_ne_zero inp.C)
    have := hx
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hneg] at this
    have hk := hD.1
    have := WithTop.coe_le_coe.1 this
    omega

end Risch.AlgC.M4.P7
