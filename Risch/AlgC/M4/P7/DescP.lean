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

/-- `φ(x)⁻¹`-power series and their constant coefficients at a place with `φ(x) = T⁻¹`. -/
lemma orderTop_T : (0 : WithTop ℤ) ≤ (T : LaurentSeries Ck).orderTop := by
  rw [T, HahnSeries.orderTop_single one_ne_zero]; exact_mod_cast zero_le_one

lemma coeff0_T : (T : LaurentSeries Ck).coeff 0 = 0 := by
  rw [T, HahnSeries.coeff_single_of_ne (by norm_num)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **A `DPlace` over an infinite place for each embedding of its residue field**, reading every
`c ∈ OC(C.atInf)` (through `phiInf⁻¹`) as `σ(c̄)`. -/
theorem dplace_of_emb_inf_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (w : Risch.GC.K.InfPlace inp.C)
    (σ : (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) →ₐ[ℚ] Ck) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q (.inr w) e ∧
      ∀ c : Risch.GC.K.OC inp.C.atInf,
        (0 : WithTop ℤ) ≤ (q.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c))).orderTop ∧
        (q.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c))).coeff 0 = σ (Ideal.Quotient.mk w.1.asIdeal c) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  haveI : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf inp.C⟩
  have hE := infExp_eq_one inp.C hCs hsq
  have hT := atInf_toPoly inp.C hCs hE
  have hCI := classPShape_atInf inp.C hCs hsq
  have hsmI := smoothProjP_atInf inp.C hCs hsq hsm
  set τ := algebraMap ℚ Ck with hτ
  set mk := Ideal.Quotient.mk w.1.asIdeal
  set ρ : Risch.GC.K.OC inp.C.atInf →+* Ck := (σ : (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) →+* Ck).comp mk with hρ
  set u := ρ (Risch.GC.K.yOC inp.C.atInf) with hu
  have hρhom : ρ.comp (algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf)) = Polynomial.eval₂RingHom τ 0 := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have e1 : algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf) (Polynomial.C c) =
          algebraMap ℚ (Risch.GC.K.OC inp.C.atInf) c := by
        rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (Risch.GC.K.OC inp.C.atInf), Polynomial.algebraMap_eq]
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      change (σ : _ →+* Ck) (Ideal.Quotient.mk w.1.asIdeal (algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf)
        (Polynomial.C c))) = τ c
      rw [e1, Ideal.Quotient.mk_algebraMap]
      exact σ.commutes c
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      change (σ : _ →+* Ck) (Ideal.Quotient.mk w.1.asIdeal _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 w.2, map_zero]
  have hρq : ∀ b : ℚ[X], ρ (algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf) b) = b.eval₂ τ 0 := fun b =>
    congrArg (fun g : ℚ[X] →+* Ck => g b) hρhom
  -- `u` is a root of `F_n(1, ·)`
  have hroot : ((topF inp.C.n inp.C.toPoly).map τ).IsRoot u := by
    have h0 : evalAt (inp.C.atInf.toPoly.map (mapRingHom τ)) 0 u = 0 := by
      rw [evalAt_map_eqτ, ← hρhom, ← Polynomial.hom_eval₂, ← aeval_def, Risch.G5.K.yOC_rootK, map_zero]
    rw [hT, Fst_map, evalAt_Fst_zero, topF_mapP] at h0
    exact h0
  obtain ⟨p, hpx, hpy⟩ := exists_place_inf (toGP R hC) hC u hroot
  have hpx' : p.φ R.x = T⁻¹ := hpx
  have hpy' : (p.φ R.y).coeff (-1) = u := hpy
  have hxo : (p.φ R.x).orderTop = ((-(1 : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hpx', ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, HahnSeries.orderTop_single one_ne_zero]; rfl
  obtain ⟨-, -, hY, -, -⟩ := res_inf R hC p (e := 1) one_pos hxo
  rw [hpx', inv_inv] at hY
  have hYc : (p.φ R.y * T).coeff 0 = u := by
    rw [T, HahnSeries.coeff_mul_single, mul_one, zero_sub]; exact hpy'
  -- the readings
  have hval : ∀ c : Risch.GC.K.OC inp.C.atInf,
      (0 : WithTop ℤ) ≤ (p.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c))).orderTop ∧
      (p.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c))).coeff 0 = σ (mk c) := by
    intro c
    obtain ⟨b, hb⟩ := normal_main inp.C.atInf hsmI c
    have hxa : Risch.GC.K.phiInf inp.C (xF inp.C)⁻¹ = xF inp.C.atInf := by
      rw [map_inv₀, Risch.GC.K.phiInf_xF, inv_inv]
    have hya : Risch.GC.K.phiInf inp.C (yF inp.C / xF inp.C) = yF inp.C.atInf := by
      have hx0 : xF inp.C.atInf ≠ 0 := Risch.GC.K.xF_ne_zero inp.C.atInf
      rw [map_div₀, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, hE, pow_one]; field_simp
    have hxA : (algebraMap ℚ[X] (FF inp.C.atInf)) =
        Polynomial.eval₂RingHom (algebraMap ℚ (FF inp.C.atInf)) (xF inp.C.atInf) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · rw [coe_eval₂RingHom, eval₂_C]
        exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap ℚ[X] (FF inp.C.atInf)).comp Polynomial.C)
          (algebraMap ℚ (FF inp.C.atInf))) c
      · rw [coe_eval₂RingHom, eval₂_X, xF, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C.atInf),
          RatFunc.algebraMap_X]
    have hφq : ∀ (a : FF inp.C) (q : ℚ[X]), Risch.GC.K.phiInf inp.C (q.eval₂ (algebraMap ℚ _) a) =
        q.eval₂ (algebraMap ℚ _) (Risch.GC.K.phiInf inp.C a) := fun a q => by
      rw [show (Risch.GC.K.phiInf inp.C) (q.eval₂ (algebraMap ℚ _) a) =
          ((Risch.GC.K.phiInf inp.C : FF inp.C →+* FF inp.C.atInf)) (q.eval₂ (algebraMap ℚ _) a) from rfl,
        Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_rat _ _
    have hsymm : (Risch.GC.K.phiInf inp.C).symm c =
        ∑ k : Fin inp.C.atInf.n, (b k).eval₂ (algebraMap ℚ _) (xF inp.C)⁻¹ * (yF inp.C / xF inp.C) ^ (k : ℕ) := by
      rw [RingEquiv.symm_apply_eq, map_sum, hb]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hφq, hxa, hya, ← IsScalarTower.algebraMap_apply, hxA, coe_eval₂RingHom]
    have hcO : c = ∑ k : Fin inp.C.atInf.n, algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf) (b k) *
        Risch.GC.K.yOC inp.C.atInf ^ (k : ℕ) := by
      apply Subtype.ext
      rw [hb]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    have hφ : p.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c)) =
        ∑ k : Fin inp.C.atInf.n, aeval (T : LaurentSeries Ck) (b k) * (p.φ R.y * T) ^ (k : ℕ) := by
      rw [hsymm, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, embR_x, embR_y, hpx', div_inv_eq_mul,
        Polynomial.hom_eval₂, Polynomial.hom_eval₂, map_inv₀, map_inv₀, embR_x, hpx', inv_inv, aeval_def]
      congr 2
      exact RingHom.ext_rat _ _
    have h := coeff0_sum_aeval orderTop_T hY b
    rw [hφ]
    refine ⟨h.1, ?_⟩
    rw [h.2, coeff0_T, hYc]
    show _ = ρ c
    conv_rhs => rw [hcO]
    simp only [map_sum, map_mul, map_pow, hρq]
    rfl
  -- the `DPlace` lies over `w`
  have hx0 : xF inp.C ≠ 0 := Risch.GC.xF_ne_zero inp.C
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
  · have hww : w = w' := by
      have hle : w.1.asIdeal ≤ w'.1.asIdeal := by
        intro c hc
        by_cases hc0 : (c : FF inp.C.atInf) = 0
        · rw [show c = 0 from Subtype.ext hc0]; exact w'.1.asIdeal.zero_mem
        have hz0 : (Risch.GC.K.phiInf inp.C).symm c ≠ 0 := by
          rw [ne_eq, RingEquiv.symm_apply_eq, map_zero]; exact hc0
        have hφc : p.φ (embR R ((Risch.GC.K.phiInf inp.C).symm c)) ≠ 0 :=
          (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
        obtain ⟨h1, h2⟩ := hval c
        rw [show mk c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at h2
        have hpos := order_pos_of hφc h1 h2
        -- the value of `phiInf⁻¹ c` at `w'` is `w'(c) ≤ 1`, and `< 1` by `DOver`
        have hvc : Place.val inp.C (.inr w') ((Risch.GC.K.phiInf inp.C).symm c) =
            w'.1.intValuation c := by
          rw [← Risch.K0.Wrap.placeVal_eq]
          show w'.1.valuation (FF inp.C.atInf) (Risch.GC.K.phiInf inp.C ((Risch.GC.K.phiInf inp.C).symm c)) = _
          rw [RingEquiv.apply_symm_apply]
          exact HeightOneSpectrum.valuation_of_algebraMap _ c
        have hv0 : w'.1.intValuation c ≠ 0 := w'.1.intValuation_ne_zero _ (fun h => hc0 (by rw [h]; rfl))
        obtain ⟨j, hj⟩ : ∃ j : ℤ, w'.1.intValuation c = WithZero.exp (-j) :=
          ⟨-WithZero.log (w'.1.intValuation c), by rw [neg_neg, WithZero.exp_log hv0]⟩
        have hord := hD.2 _ j hz0 (by rw [hvc, hj])
        have hk1 := hD.1
        have hj1 : 1 ≤ j := by
          rw [hord] at hpos
          by_contra hlt
          push Not at hlt
          have : (k : ℤ) * j ≤ 0 := by nlinarith
          omega
        rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, hj, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      exact Subtype.ext (HeightOneSpectrum.ext (w.1.isMaximal.eq_of_le w'.1.isPrime.ne_top hle))
    subst hww
    exact ⟨p, k, hD, hval⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **The CL lemma at a finite place** (M3's `cl_finK3` on P, at `K = ℚ`). -/
theorem cl_fin_P (hC : ClassP inp.C) (R : AlgReal inp Ck L)
    (v : HeightOneSpectrum (OC inp.C))
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → ℚ, ∑ j, algebraMap ℚ Ck (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF inp.C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j))).order) :
    ∀ j, Place.val inp.C (.inl v) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => Place.val inp.C (.inl v) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Place.val inp.C (.inl v) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Place.val inp.C (.inl v) (a j0) ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ha0
  set m : ℤ := -WithZero.log (Place.val inp.C (.inl v) (a j0)) with hm
  have hvm : Place.val inp.C (.inl v) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF inp.C := fun j => a j / a j0 with hb
  have hbv : ∀ j, v.valuation (FF inp.C) (b j) ≤ 1 := fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Place.val] at h1 hv0
    rw [hb, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => v.exists_primeCompl_mul_eq_of_integer (K := FF inp.C) (b j) (hbv j)
  have := v.isMaximal
  let _ : Field (OC inp.C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType ℚ (OC inp.C) :=
    Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
  have : Algebra.FiniteType ℚ (OC inp.C ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := OC inp.C) inferInstance inferInstance
  have : Module.Finite ℚ (OC inp.C ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing ℚ (OC inp.C ⧸ v.asIdeal)
  set mk := Ideal.Quotient.mk v.asIdeal
  have hd0 : ∀ j, mk (d j : OC inp.C) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → OC inp.C ⧸ v.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : ℚ, (σ : (OC inp.C ⧸ v.asIdeal) →+* Ck)
        (mk (algebraMap ℚ[X] (OC inp.C) (Polynomial.C c))) = algebraMap ℚ Ck c := by
      intro c
      have e1 : mk (algebraMap ℚ[X] (OC inp.C) (Polynomial.C c)) =
          algebraMap ℚ (OC inp.C ⧸ v.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply ℚ ℚ[X]
          (OC inp.C), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, -, hval⟩ := dplace_of_emb_fin_P hC R v σ
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embR R (b j))).orderTop ∧
        (q.φ (embR R (b j))).coeff 0 = σ (γ j) := fun j => by
      have hm' : q.φ (embR R (b j)) * q.φ (embR R (d j : OC inp.C)) =
          q.φ (embR R (n j : OC inp.C)) := by
        rw [← map_mul, ← map_mul]; exact congrArg (fun z => q.φ (embR R z)) (hnd j)
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]⟩
    have hU : ∑ j, algebraMap Ck L (β j) * embR R (a j) =
        embR R (a j0) * ∑ j, algebraMap Ck L (β j) * embR R (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : embR R (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * embR R (b j) ≠ 0 := by
      intro h0; rw [hU, h0, mul_zero] at hu; exact hu rfl
    have hφa : q.φ (embR R (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) ≠ 0 := (_root_.map_ne_zero _).2 hU0
    have hord := h q e hD
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hD.2 (a j0) m ha0 hvm] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) =
        ∑ j, HahnSeries.C (β j) * q.φ (embR R (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (embR R (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (embR R (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, algebraMap ℚ Ck (Algebra.trace ℚ (OC inp.C ⧸ v.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := ℚ), mul_comm]
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, one_mul] at h1
    have h2 : (d j0 : OC inp.C) = n j0 :=
      (IsFractionRing.injective (OC inp.C) (FF inp.C)) h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : OC inp.C ⧸ v.asIdeal) = algebraMap ℚ _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz


set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The CL lemma at an infinite place** (through `C.atInf`). -/
theorem cl_inf_P (hC : ClassP inp.C) (R : AlgReal inp Ck L)
    (w : Risch.GC.K.InfPlace inp.C)
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → ℚ, ∑ j, algebraMap ℚ Ck (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF inp.C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inr w) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j))).order) :
    ∀ j, Risch.GC.K.Place.val inp.C (.inr w) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => Risch.GC.K.Place.val inp.C (.inr w) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Risch.GC.K.Place.val inp.C (.inr w) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Risch.GC.K.Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Risch.GC.K.Place.val inp.C (.inr w) (a j0) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]
    exact (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (Risch.GC.K.phiInf inp.C).injective).2 ha0)
  set m : ℤ := -WithZero.log (Risch.GC.K.Place.val inp.C (.inr w) (a j0)) with hm
  have hvm : Risch.GC.K.Place.val inp.C (.inr w) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hvm' : Place.val inp.C (.inr w) (a j0) = WithZero.exp (-m) := by
    rw [← Risch.K0.Wrap.placeVal_eq]; exact hvm
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF inp.C := fun j => a j / a j0 with hb
  have hbv : ∀ j, w.1.valuation (FF inp.C.atInf) ((Risch.GC.K.phiInf inp.C) (b j)) ≤ 1 := fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Risch.GC.K.Place.val] at h1 hv0
    rw [hb, map_div₀, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => w.1.exists_primeCompl_mul_eq_of_integer (K := FF inp.C.atInf) ((Risch.GC.K.phiInf inp.C) (b j)) (hbv j)
  have := w.1.isMaximal
  let _ : Field (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType ℚ (Risch.GC.K.OC inp.C.atInf) :=
    Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
  have : Algebra.FiniteType ℚ (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC inp.C.atInf) inferInstance inferInstance
  have : Module.Finite ℚ (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing ℚ (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal)
  set mk := Ideal.Quotient.mk w.1.asIdeal
  have hd0 : ∀ j, mk (d j : Risch.GC.K.OC inp.C.atInf) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : ℚ, (σ : (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) →+* Ck)
        (mk (algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf) (Polynomial.C c))) = algebraMap ℚ Ck c := by
      intro c
      have e1 : mk (algebraMap ℚ[X] (Risch.GC.K.OC inp.C.atInf) (Polynomial.C c)) =
          algebraMap ℚ (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply ℚ ℚ[X]
          (Risch.GC.K.OC inp.C.atInf), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, hval⟩ := dplace_of_emb_inf_P hC R w σ
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embR R (b j))).orderTop ∧
        (q.φ (embR R (b j))).coeff 0 = σ (γ j) := fun j => by
      have hbd : b j * (Risch.GC.K.phiInf inp.C).symm (d j : Risch.GC.K.OC inp.C.atInf) = (Risch.GC.K.phiInf inp.C).symm (n j : Risch.GC.K.OC inp.C.atInf) := by
        apply (Risch.GC.K.phiInf inp.C).injective
        rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact hnd j
      have hm' : q.φ (embR R (b j)) * q.φ (embR R ((Risch.GC.K.phiInf inp.C).symm (d j : Risch.GC.K.OC inp.C.atInf))) =
          q.φ (embR R ((Risch.GC.K.phiInf inp.C).symm (n j : Risch.GC.K.OC inp.C.atInf))) := by
        rw [← map_mul, ← map_mul]; exact congrArg (fun z => q.φ (embR R z)) hbd
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]⟩
    have hU : ∑ j, algebraMap Ck L (β j) * embR R (a j) =
        embR R (a j0) * ∑ j, algebraMap Ck L (β j) * embR R (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : embR R (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * embR R (b j) ≠ 0 := by
      intro h0; exact hu (hU.trans (by rw [h0, mul_zero]))
    have hφa : q.φ (embR R (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) ≠ 0 := (map_ne_zero_iff q.φ q.φ.injective).2 hU0
    have hord := h q e hD
    have hDa := hD.2 (a j0) m ha0 hvm'
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hDa] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) =
        ∑ j, HahnSeries.C (β j) * q.φ (embR R (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (embR R (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (embR R (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, algebraMap ℚ Ck (Algebra.trace ℚ (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := ℚ), mul_comm]
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, map_one, one_mul] at h1
    have h2 : (d j0 : Risch.GC.K.OC inp.C.atInf) = n j0 :=
      (IsFractionRing.injective (Risch.GC.K.OC inp.C.atInf) (FF inp.C.atInf)) h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : Risch.GC.K.OC inp.C.atInf ⧸ w.1.asIdeal) = algebraMap ℚ _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz

end Risch.AlgC.M4.P7
