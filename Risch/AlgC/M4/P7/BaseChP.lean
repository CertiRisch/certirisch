import Risch.AlgC.M4.P7.PrimeCofP
import Risch.AlgC.M4.P4.ResFin
import Risch.AlgC.M2.RB.RBNotElemAux2
import Risch.AlgC.M2.RB.DescentK
import Risch.AlgC.M2.RB.PlaceOverK

/-!
# ADR 0062 P7 (D, E1): base change of class P curves from `ℚ` to a number field

`C' = curveMap ι C` for a class P curve `C` over `ℚ` and `ι : ℚ →+* K'` (§2.28.22 E1, signed off §2.28.23):
- `C'` is class P over `K'` (`classPShape_curveMap`, `topSep_curveMap`, `smoothProjP_curveMap`) and `C'.toPolyK` is
  irreducible (`irreducible_curveMap`);
- the points over a place `Q'` of `C'` lying over `Q` are points over `Q` (`bc_incl`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M2

section ShapeK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K)

lemma toPoly_curveMapQ : (curveMap ι C).toPoly = C.toPoly.map (mapRingHom ι) := toPoly_curveMap ι C

lemma classPShape_curveMap (hC : ClassPShape C) : ClassPShape (curveMap ι C) := by
  obtain ⟨hn, hv, hsh⟩ := hC
  refine ⟨hn, by simp [curveMap, hv], fun i j h => hsh i j fun h0 => h ?_⟩
  rw [toPoly_curveMapQ, coeff_map, coe_mapRingHom, coeff_map, h0, map_zero]

lemma topF_curveMap : topF (curveMap ι C).n (curveMap ι C).toPoly = (topF C.n C.toPoly).map ι := by
  rw [toPoly_curveMapQ, show (curveMap ι C).n = C.n from rfl, topF_mapP]

lemma topSep_curveMap (hsq : (topF C.n C.toPoly).Separable) :
    (topF (curveMap ι C).n (curveMap ι C).toPoly).Separable := by
  rw [topF_curveMap]; exact hsq.map

end ShapeK

section Shape

variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : ℚ →+* K') (C : Curve)

lemma smoothProjP_curveMap (hC : ClassP C) :
    SmoothProjP (curveMap ι C).n ((curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))) := by
  have h := Risch.AlgC.M4.P4.smoothProjP_any (AlgebraicClosure K') C hC
  rw [toPoly_curveMapQ, Polynomial.map_map, mapRingHom_comp,
    RingHom.ext_rat ((algebraMap K' (AlgebraicClosure K')).comp ι) (algebraMap ℚ (AlgebraicClosure K'))]
  exact h

theorem irreducible_curveMap (hC : ClassP C) : Irreducible (curveMap ι C).toPolyK := by
  have hm := Risch.GC.K.toPoly_monic (curveMap ι C)
  refine (Monic.irreducible_iff_irreducible_map_fraction_map hm).1 ?_
  have hI := Risch.AlgC.M4.P4.irreducible_Ck (AlgebraicClosure K') C hC
  have hF : Risch.AlgC.M4.P4.FCk (AlgebraicClosure K') C =
      (curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K'))) := by
    rw [Risch.AlgC.M4.P4.FCk, toPoly_curveMapQ, Polynomial.map_map, mapRingHom_comp,
      RingHom.ext_rat ((algebraMap K' (AlgebraicClosure K')).comp ι) (algebraMap ℚ (AlgebraicClosure K'))]
  rw [hF] at hI
  refine (Monic.irreducible_iff_natDegree hm).2 ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · apply hI.not_isUnit
    rw [h1, Polynomial.map_one]; exact isUnit_one
  · have h := (Monic.irreducible_iff_natDegree (hm.map _)).1 hI
    rcases h.2 (f.map (mapRingHom (algebraMap K' (AlgebraicClosure K'))))
      (g.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))) (hf.map _) (hg.map _)
      (by rw [← Polynomial.map_mul, hfg]) with h0 | h0
    · left; rwa [hf.natDegree_map] at h0
    · right; rwa [hg.natDegree_map] at h0

end Shape

section Incl

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)]

lemma relMap_polyMap {ιF : FF C →+* FF (curveMap ι C)} (hF : RelMapK ι C (curveMap ι C) ιF) (q : K[X]) :
    ιF (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) q)) =
      algebraMap (RatFunc K') (FF (curveMap ι C)) (algebraMap K'[X] (RatFunc K') (q.map ι)) := by
  have : (ιF.comp ((algebraMap (RatFunc K) (FF C)).comp (algebraMap K[X] (RatFunc K)))) =
      ((algebraMap (RatFunc K') (FF (curveMap ι C))).comp (algebraMap K'[X] (RatFunc K'))).comp
        (Polynomial.mapRingHom ι) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have h1 := hF.2.2 a
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        show algebraMap K[X] (FF C) (Polynomial.C a) = algebraMap K _ a from
          (IsScalarTower.algebraMap_apply K K[X] _ a).symm,
        show algebraMap K'[X] (FF (curveMap ι C)) (Polynomial.C (ι a)) = algebraMap K' _ (ι a) from
          (IsScalarTower.algebraMap_apply K' K'[X] _ (ι a)).symm]
      exact h1
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
      exact hF.1
  exact RingHom.congr_fun this q

lemma relMap_aeval {ιF : FF C →+* FF (curveMap ι C)} (hF : RelMapK ι C (curveMap ι C) ιF) (a : FF C) (P : K[X]) :
    ιF (Polynomial.aeval a P) = Polynomial.aeval (ιF a) (P.map ι) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun c => hF.2.2 c

variable {T : Type} [Field T] (τ : K →+* T) (τ' : K' →+* T) (hτ : τ'.comp ι = τ)

include hτ in
/-- **The points over `Q'` are points over `Q`.** -/
lemma bc_incl {Q' : Risch.GC.K.Place (curveMap ι C)} {Q : Risch.GC.K.Place C} {e : ℕ} (hlo : LiesOverK ι C (curveMap ι C) Q' Q e)
    (pt : Risch.AlgC.M3.PtK3 T) (h : OverPlσP τ' (curveMap ι C) Q' pt) : OverPlσP τ C Q pt := by
  obtain ⟨he, ιF, hF, hv⟩ := hlo
  have hx := hv (xF C)
  rw [hF.1] at hx
  rcases Q' with v' | w' <;> rcases Q with v | w
  · rcases pt with ⟨ξ, η⟩ | u
    · obtain ⟨hc, hz⟩ := h
      refine ⟨?_, fun z b hb hvz => ?_⟩
      · rw [toPoly_curveMap ι C, Polynomial.map_map, mapRingHom_comp, hτ] at hc; exact hc
      · have hb' : Risch.G5.K.InRK (curveMap ι C) (ιF z) (fun k => (b k).map ι) := by
          rw [hb, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, relMap_polyMap ι C hF, hF.2.1]
        have hlt : Risch.GC.K.Place.val _ (.inl v') (ιF z) < 1 := by
          rw [hv]; exact pow_lt_one₀ zero_le hvz (by omega)
        have := hz _ _ hb' hlt
        unfold Risch.G5.K.evKσ at this ⊢
        simp only [Polynomial.eval₂_map, hτ] at this
        exact this
    · exact (show False from h).elim
  · exfalso
    have h1 := val_xF_le_oneK (curveMap ι C) v'
    have h2 := one_lt_val_xFK C w
    rw [hx] at h1
    exact absurd h1 (not_le.2 (one_lt_pow₀ h2 (by omega)))
  · exfalso
    have h1 := one_lt_val_xFK (curveMap ι C) w'
    have h2 := val_xF_le_oneK C v
    rw [hx] at h1
    exact absurd h1 (not_lt.2 (pow_le_one₀ zero_le h2))
  · rcases pt with ⟨ξ, η⟩ | u
    · exact (show False from h).elim
    · obtain ⟨hc, hz⟩ := h
      refine ⟨?_, fun P hP => ?_⟩
      · rw [toPoly_curveMap ι C, show (curveMap ι C).n = C.n from rfl, topF_mapP, topF_mapP, Polynomial.map_map,
          hτ] at hc
        rw [topF_mapP]
        exact hc
      · have hyx : ιF (yF C / xF C) = yF (curveMap ι C) / xF (curveMap ι C) := by
          rw [map_div₀, hF.1, hF.2.1]
        have hlt : Risch.GC.K.Place.val _ (.inr w') (Polynomial.aeval (yF (curveMap ι C) / xF (curveMap ι C)) (P.map ι)) < 1 := by
          rw [← hyx, ← relMap_aeval ι C hF, hv]; exact pow_lt_one₀ zero_le hP (by omega)
        have := hz _ hlt
        rwa [Polynomial.eval₂_map, hτ] at this

end Incl

section Cover

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)]

/-- A finite place contains a monic irreducible polynomial in `x`. -/
lemma exists_irr_mem (v : HeightOneSpectrum (OC C)) :
    ∃ π : K[X], π.Monic ∧ Irreducible π ∧ algebraMap K[X] (OC C) π ∈ v.asIdeal := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hint : IsIntegral K[X] x := Algebra.IsIntegral.isIntegral x
  have hJ := Ideal.under_ne_bot_of_integral_mem hx0 hx hint
  set J := v.asIdeal.under K[X]
  haveI : J.IsPrime := Ideal.IsPrime.under K[X] v.asIdeal
  have hg := Submodule.IsPrincipal.prime_generator_of_isPrime J hJ
  set g := Submodule.IsPrincipal.generator J
  have hgJ : g ∈ J := Submodule.IsPrincipal.generator_mem J
  have hg0 : g ≠ 0 := hg.ne_zero
  refine ⟨g * Polynomial.C (g.leadingCoeff)⁻¹, monic_mul_leadingCoeff_inv hg0,
    (associated_mul_unit_right g _ (isUnit_C.2 (isUnit_iff_ne_zero.2
      (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))))).irreducible hg.irreducible, ?_⟩
  have : g * Polynomial.C (g.leadingCoeff)⁻¹ ∈ J := J.mul_mem_right _ hgJ
  exact this

variable (hK' : Algebra.IsAlgebraic ℚ K')

include hK' in
lemma bc_hcov (Q' : Risch.GC.K.Place (curveMap ι C)) : ∃ Q e, LiesOverK ι C (curveMap ι C) Q' Q e := by
  obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι C (curveMap ι C) ⟨rfl, rfl⟩
  obtain ⟨Q, e, he, hv⟩ := exists_place_overK hK' ι C (curveMap ι C) ⟨rfl, rfl⟩ ιF hx hy hc Q'
  exact ⟨Q, e, he, ιF, ⟨hx, hy, hc⟩, hv⟩

variable (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
  (hsm' : SmoothProjP (curveMap ι C).n ((curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))))
  {T : Type} [Field T] (τ : K →+* T) (τ' : K' →+* T) (hτ : τ'.comp ι = τ)

include hK' hC hsq hsm hsm' hτ in
/-- **Every point over `Q` lies over some place of `C'` above `Q`.** -/
theorem bc_cover (Q : Risch.GC.K.Place C) (pt : Risch.AlgC.M3.PtK3 T) (h : OverPlσP τ C Q pt) :
    ∃ Q' e, LiesOverK ι C (curveMap ι C) Q' Q e ∧ OverPlσP τ' (curveMap ι C) Q' pt := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hC' := classPShape_curveMap ι C hC
  have hsq' := topSep_curveMap ι C hsq
  have hQ' : ∃ Q' : Risch.GC.K.Place (curveMap ι C), OverPlσP τ' (curveMap ι C) Q' pt := by
    rcases Q with v | w <;> rcases pt with ⟨ξ, η⟩ | u
    · obtain ⟨π, -, hπirr, hπv⟩ := exists_irr_mem C v
      have ha1 : algebraMap (OC C) (FF C) (algebraMap K[X] (OC C) π) =
          algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π) := by
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      have hlt : Risch.GC.K.Place.val C (.inl v)
          (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) < 1 := by
        show v.valuation (FF C) _ < 1
        rw [← ha1, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hπv
      have hπξ := h.2 _ _ (inRK_vecX C hn π) hlt
      rw [evKσ_vecX _ _ hn] at hπξ
      have h0' : evalAt ((curveMap ι C).toPoly.map (mapRingHom τ')) ξ η = 0 := by
        rw [toPoly_curveMapQ, Polynomial.map_map, mapRingHom_comp, hτ]; exact h.1
      obtain ⟨v', hv', -⟩ := exists_place_of_pt (curveMap ι C) τ' hsm' ξ η h0' (π.map ι)
        ((Polynomial.map_ne_zero_iff ι.injective).2 hπirr.ne_zero) (by rw [eval₂_map, hτ]; exact hπξ)
      exact ⟨.inl v', hv'⟩
    · exact (show False from h).elim
    · exact (show False from h).elim
    · haveI : Fact (Irreducible (curveMap ι C).atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf _⟩
      have hT' := atInf_toPoly (curveMap ι C) hC' (infExp_eq_one _ hC' hsq')
      have h0 : evalAt ((curveMap ι C).atInf.toPoly.map (mapRingHom τ')) 0 u = 0 := by
        rw [hT', Fst_map, evalAt_Fst_zero, toPoly_curveMapQ, show (curveMap ι C).n = C.n from rfl,
          Polynomial.map_map, mapRingHom_comp, hτ]
        exact h.1
      obtain ⟨v, hv, hmem⟩ := exists_place_of_pt (curveMap ι C).atInf τ'
        (smoothProjP_atInf _ hC' hsq' hsm') 0 u h0 X X_ne_zero (by simp)
      have hX := hmem X (by simp)
      exact ⟨.inr ⟨v, hX⟩, (overPlσP_inf_iff_P τ' _ hC' hsq' ⟨v, hX⟩ u).2 hv⟩
  obtain ⟨Q', hQ'⟩ := hQ'
  obtain ⟨Q'', e, hlo⟩ := bc_hcov ι C hK' Q'
  have h2 := bc_incl ι C τ τ' hτ hlo pt hQ'
  have hQQ := place_uniqueτ C τ hC hsq hsm Q Q'' pt h h2
  subst hQQ
  exact ⟨Q', e, hlo, hQ'⟩

end Cover

end Risch.AlgC.M4.P7
