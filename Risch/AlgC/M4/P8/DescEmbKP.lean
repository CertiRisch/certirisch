import Risch.AlgC.M4.P8.ResReadPK
import Risch.AlgC.M4.P8.ResResInfPK
import Risch.AlgC.M4.P7.DescP
import Risch.AlgC.M3.DescInfPl3

/-!
# ADR 0062 P8 (§2.29.2 step 7): a `DPlace` over a `Kᵢ`-place for each embedding of its residue field

M3's `dplace_of_embK3`/`dplace_of_embK_inf3` on class P: the only place where milestone 3's descent over `K` uses its
Kummer data. Ported from P7's `dplace_of_emb_fin_P`/`dplace_of_emb_inf_P` (at `K = ℚ`) with `τ : K → Ck`: the point
`(ξ, η) = (σ(x̄), σ(ȳ))` lies on `C`, P4's branch place at it is a `DPlace`, it lies over some `K`-place
(`dplace_overK`), and reads every `c ∈ OC` as `σ(c̄)`, so that place is `v`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 Risch.AlgC.M4.P4 Risch.Hyp

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- Positive order at a `DPlace` over `v` puts an integral element in `v`. -/
lemma mem_of_order_pos_K (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ} (hD : DOverK K R τ p (.inl v) e)
    (z : Risch.GC.K.OC (inp.C.baseChange K)) (hz : (z : FF (inp.C.baseChange K)) ≠ 0)
    (hpos : 1 ≤ (p.φ (embRK K R τ z)).order) : z ∈ v.asIdeal := by
  by_contra hn
  have hle := HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange K)) v z
  have hnlt := mt (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K)) z).1 hn
  have h1 : v.valuation (FF (inp.C.baseChange K)) (algebraMap _ (FF (inp.C.baseChange K)) z) = 1 :=
    le_antisymm hle (not_lt.1 hnlt)
  have hord := hD.2 (z : FF (inp.C.baseChange K)) 0 hz (by rw [neg_zero, WithZero.exp_zero]; exact h1)
  rw [mul_zero] at hord
  rw [hord] at hpos
  omega

lemma bc_FCk (τ : K →+* Ck) : (inp.C.baseChange K).toPoly.map (mapRingHom τ) = FCk Ck inp.C := by
  rw [Risch.GC.toPoly_baseChange, Polynomial.map_map, mapRingHom_comp,
    RingHom.ext_rat (τ.comp (Rat.castHom K)) (algebraMap ℚ Ck)]

lemma smoothProjP_bcK (hC : ClassP inp.C) :
    SmoothProjP (inp.C.baseChange K).n ((inp.C.baseChange K).toPoly.map
      (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have h := smoothProjP_curveMap (algebraMap ℚ K) inp.C hC
  rwa [← baseChange_eq_curveMap] at h

set_option synthInstance.maxHeartbeats 200000 in
/-- **A `DPlace` over a finite `K`-place for each embedding of its residue field** (`dplace_of_embK3` on P). -/
theorem dplace_of_embK_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K)))
    (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk v.asIdeal
      (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (Polynomial.C c))) = τ c) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ c)).orderTop ∧
        (q.φ (embRK K R τ c)).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c) := by
  classical
  have hsmK := smoothProjP_bcK K hC
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Risch.GC.K.OC (inp.C.baseChange K) →+* Ck, ρ = σ.comp (Ideal.Quotient.mk v.asIdeal) :=
    ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ρ (Risch.GC.K.yOC (inp.C.baseChange K)) := ⟨_, rfl⟩
  have hρhom : ρ.comp (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))) = Polynomial.eval₂RingHom τ ξ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, hρ]
      exact hστ c
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, hξ]
  have hρq : ∀ b : K[X], ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) b) = b.eval₂ τ ξ := fun b =>
    congrArg (fun g : K[X] →+* Ck => g b) hρhom
  -- coordinates of `OC`
  have hcoord : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), ∃ b : Fin (inp.C.baseChange K).n → K[X],
      c = ∑ k : Fin (inp.C.baseChange K).n, algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (b k) *
        Risch.GC.K.yOC (inp.C.baseChange K) ^ (k : ℕ) ∧
      (c : FF (inp.C.baseChange K)) = ∑ k : Fin (inp.C.baseChange K).n, algebraMap (RatFunc K)
        (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (b k)) * yF (inp.C.baseChange K) ^ (k : ℕ) := by
    intro c
    obtain ⟨b, hb⟩ := normal_main (inp.C.baseChange K) hsmK c
    refine ⟨b, ?_, hb⟩
    apply Subtype.ext
    rw [hb]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  -- the point is on the curve
  have hon : evalAt (FCk Ck inp.C) ξ η = 0 := by
    rw [← bc_FCk K τ, evalAt_map_eqτ, ← hρhom, hη, ← Polynomial.hom_eval₂, ← aeval_def,
      Risch.G5.K.yOC_rootK, map_zero]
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
  obtain ⟨π, -, hπirr, hπv⟩ := exists_irr_mem (inp.C.baseChange K) v
  have hπξ : π.eval₂ τ ξ = 0 := by
    rw [← hρq, hρ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hπv, map_zero]
  have hz0 : algebraMap K[X] (FF (inp.C.baseChange K)) π ≠ 0 :=
    (_root_.map_ne_zero_iff _ (Risch.GC.K.algebraMap_injective _)).2 hπirr.ne_zero
  have hφπ : p.φ (embRK K R τ (algebraMap K[X] (FF (inp.C.baseChange K)) π)) =
      π.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) := by
    rw [embRK_poly, phi_poly]
  have hc := Risch.AlgC.M1.coeff_zero_eval₂ τ (p.φ R.x) hx π
  rw [← hφπ, hc0, hπξ] at hc
  have hφne : p.φ (embRK K R τ (algebraMap K[X] (FF (inp.C.baseChange K)) π)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hz0)
  obtain ⟨P', k, hD⟩ := dplace_overK K R τ p ⟨_, hz0, by
    have := order_pos_of hφne hc.1 hc.2; omega⟩
  rcases P' with v' | w'
  · have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
      have := orderTop_nonneg_of_DOverK K R τ p v' hD (yF (inp.C.baseChange K))
        (HeightOneSpectrum.valuation_le_one _ (Risch.GC.K.yOC _))
      rwa [embRK_y] at this
    have hval : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (p.φ (embRK K R τ c)).orderTop ∧
        (p.φ (embRK K R τ c)).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c) := by
      intro c
      obtain ⟨b, hbO, hbF⟩ := hcoord c
      have hs : p.φ (embRK K R τ (c : FF (inp.C.baseChange K))) =
          ∑ k : Fin inp.C.n, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) *
            (p.φ R.y) ^ (k : ℕ) := by
        rw [hbF]
        erw [embRK_sum (K := K) R τ b]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, phi_poly]
      have h := coeff0_sum_eval₂ K τ hx hy (n := inp.C.n) b
      refine ⟨by rw [hs]; exact h.1, ?_⟩
      rw [hs, h.2, hc0, hp0']
      show _ = (σ.comp (Ideal.Quotient.mk v.asIdeal)) c
      rw [← hρ]
      conv_rhs => rw [hbO]
      rw [map_sum]
      refine (Finset.sum_congr rfl fun k _ => ?_).symm
      rw [map_mul, map_pow, hρq, ← hη]
    have hvv : v = v' := by
      have hle : v.asIdeal ≤ v'.asIdeal := by
        intro c hc'
        by_cases hc0' : (c : FF (inp.C.baseChange K)) = 0
        · rw [show c = 0 from Subtype.ext hc0']; exact v'.asIdeal.zero_mem
        have hφc : p.φ (embRK K R τ c) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0')
        obtain ⟨h1, h2⟩ := hval c
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hc', map_zero] at h2
        exact mem_of_order_pos_K K R τ p v' hD c hc0' (order_pos_of hφc h1 h2)
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top hle)
    subst hvv
    exact ⟨p, k, hD, hx, hval⟩
  · exfalso
    obtain ⟨e', he', hxo⟩ := neg_order_of_DOverK_inf K R τ p w' hD
    have := hx
    rw [hxo] at this
    have := WithTop.coe_le_coe.1 this
    omega

section Inf

variable [Fact (Irreducible (inp.C.baseChange K).atInf.toPolyK)]

/-- `phiInf⁻¹` of a polynomial in the chart coordinate `t` is that polynomial in `x⁻¹`. -/
lemma phiInf_symm_poly (q : K[X]) :
    (Risch.GC.K.phiInf (inp.C.baseChange K)).symm (algebraMap K[X] (FF (inp.C.baseChange K).atInf) q) =
      q.eval₂ (algebraMap K (FF (inp.C.baseChange K))) (xF (inp.C.baseChange K))⁻¹ := by
  have hq : algebraMap K[X] (FF (inp.C.baseChange K).atInf) q =
      q.eval₂ (algebraMap K (FF (inp.C.baseChange K).atInf)) (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X) :=
    (Polynomial.eval₂_algebraMap_X q (IsScalarTower.toAlgHom K K[X] (FF (inp.C.baseChange K).atInf))).symm
  rw [hq]
  rw [show (Risch.GC.K.phiInf (inp.C.baseChange K)).symm (q.eval₂ (algebraMap K (FF (inp.C.baseChange K).atInf))
      (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X)) =
      ((Risch.GC.K.phiInf (inp.C.baseChange K)).symm.toRingHom) (q.eval₂ (algebraMap K _)
        (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X)) from rfl, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, Risch.GC.K.phiInf_const]
  · exact M3.phiInf_symm_X K

set_option synthInstance.maxHeartbeats 200000 in
/-- **A `DPlace` over an infinite `K`-place for each embedding of its residue field** (`dplace_of_embK_inf3` on P). -/
theorem dplace_of_embK_inf_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K))
    (σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk w.1.asIdeal
      (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (Polynomial.C c))) = τ c) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e ∧
      ∀ c : Risch.GC.K.OC (inp.C.baseChange K).atInf, (0 : WithTop ℤ) ≤ (M3.readInf K R τ q c).orderTop ∧
        (M3.readInf K R τ q c).coeff 0 = σ (Ideal.Quotient.mk w.1.asIdeal c) := by
  classical
  obtain ⟨hCs, hsq, -⟩ := id hC
  have hCsK := classPShape_bc K hCs
  have hsqK := topSep_bc K hsq
  have hsmK := smoothProjP_bcK K hC
  have hE := infExp_eq_one (inp.C.baseChange K) hCsK hsqK
  have hT := atInf_toPoly (inp.C.baseChange K) hCsK hE
  have hsmI := smoothProjP_atInf (inp.C.baseChange K) hCsK hsqK hsmK
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Risch.GC.K.OC (inp.C.baseChange K).atInf →+* Ck,
      ρ = σ.comp (Ideal.Quotient.mk w.1.asIdeal) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ρ (Risch.GC.K.yOC (inp.C.baseChange K).atInf) := ⟨_, rfl⟩
  have hρhom : ρ.comp (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf)) =
      Polynomial.eval₂RingHom τ 0 := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, hρ]
      exact hστ c
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, hρ]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 w.2, map_zero]
  have hρq : ∀ b : K[X], ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) b) = b.eval₂ τ 0 :=
    fun b => congrArg (fun g : K[X] →+* Ck => g b) hρhom
  -- `u` is a root of `F_n(1, ·)`
  have hroot : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot u := by
    have h0 : evalAt ((inp.C.baseChange K).atInf.toPoly.map (mapRingHom τ)) 0 u = 0 := by
      rw [evalAt_map_eqτ, ← hρhom, hu, ← Polynomial.hom_eval₂, ← aeval_def, Risch.G5.K.yOC_rootK, map_zero]
    rw [hT, Fst_map, evalAt_Fst_zero, topF_mapP, Risch.GC.toPoly_baseChange, topF_mapP, Polynomial.map_map,
      RingHom.ext_rat (τ.comp (Rat.castHom K)) (algebraMap ℚ Ck)] at h0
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
  have hya : (Risch.GC.K.phiInf (inp.C.baseChange K)).symm (yF (inp.C.baseChange K).atInf) =
      yF (inp.C.baseChange K) / xF (inp.C.baseChange K) := by
    rw [RingEquiv.symm_apply_eq, map_div₀, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, hE, pow_one]
    have hx0 : xF (inp.C.baseChange K).atInf ≠ 0 := Risch.GC.K.xF_ne_zero _
    field_simp
  have hemb : ∀ q : K[X], p.φ (embRK K R τ (q.eval₂ (algebraMap K (FF (inp.C.baseChange K)))
      (xF (inp.C.baseChange K))⁻¹)) = q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) T := fun q => by
    rw [show p.φ (embRK K R τ (q.eval₂ (algebraMap K (FF (inp.C.baseChange K))) (xF (inp.C.baseChange K))⁻¹)) =
      (p.φ.comp (embRK K R τ)) (q.eval₂ (algebraMap K (FF (inp.C.baseChange K))) (xF (inp.C.baseChange K))⁻¹)
      from rfl, Polynomial.hom_eval₂]
    congr 1
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply]
      rw [IsScalarTower.algebraMap_apply K K[X] (FF (inp.C.baseChange K)), Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, embRK_C, p.φ_C]
    · simp only [RingHom.comp_apply]
      rw [map_inv₀, map_inv₀, Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X, hpx', inv_inv]
  have hval : ∀ c : Risch.GC.K.OC (inp.C.baseChange K).atInf,
      (0 : WithTop ℤ) ≤ (M3.readInf K R τ p c).orderTop ∧ (M3.readInf K R τ p c).coeff 0 = ρ c := by
    intro c
    obtain ⟨b, hb⟩ := normal_main (inp.C.baseChange K).atInf hsmI c
    have hφ : M3.readInf K R τ p c = ∑ k : Fin (inp.C.baseChange K).atInf.n,
        (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) T * (p.φ R.y * T) ^ (k : ℕ) := by
      rw [M3.readInf_apply, show ((c : FF (inp.C.baseChange K).atInf)) = _ from hb, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ← IsScalarTower.algebraMap_apply,
        phiInf_symm_poly, hemb, hya, map_div₀, map_div₀, embRK_y, Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X,
        hpx', div_inv_eq_mul]
    have hcO : c = ∑ k : Fin (inp.C.baseChange K).atInf.n,
        algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (b k) *
          Risch.GC.K.yOC (inp.C.baseChange K).atInf ^ (k : ℕ) := by
      apply Subtype.ext
      rw [hb]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    have h := coeff0_sum_eval₂ K τ orderTop_T hY b
    rw [hφ]
    refine ⟨h.1, ?_⟩
    rw [h.2, coeff0_T, hYc]
    conv_rhs => rw [hcO]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hρq, ← hu]
  -- the `DPlace` lies over `w`
  have hx0 : xF (inp.C.baseChange K) ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hxR : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  have hxord : (p.φ R.x).order = -1 := by
    rw [hpx', ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq]; simp
  obtain ⟨P', k, hD⟩ := dplace_overK K R τ p ⟨_, hx0, by rw [hxR, hxord]; omega⟩
  rcases P' with v' | w'
  · exfalso
    have h := orderTop_nonneg_of_DOverK K R τ p v' hD (xF (inp.C.baseChange K)) (by
      rw [Risch.GC.K.xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC (inp.C.baseChange K))
        (FF (inp.C.baseChange K))]
      exact HeightOneSpectrum.valuation_le_one _ _)
    rw [hxR] at h
    have hX0 : p.φ R.x ≠ 0 := by rw [← hxR]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0, hxord] at h
    exact absurd (WithTop.coe_le_coe.1 h) (by norm_num)
  · have hww : w = w' := by
      have hle : w.1.asIdeal ≤ w'.1.asIdeal := by
        intro c hc
        refine (M3.mem_iff_coeff0 K R τ p w' hD ρ (fun c => (hval c).2.symm) (fun c => (hval c).1) c).2 ?_
        rw [hρ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
      exact Subtype.ext (HeightOneSpectrum.ext (w.1.isMaximal.eq_of_le w'.1.isPrime.ne_top hle))
    subst hww
    refine ⟨p, k, hD, fun c => ⟨(hval c).1, ?_⟩⟩
    rw [(hval c).2, hρ, RingHom.comp_apply]

end Inf

end Risch.AlgC.M4.P8
