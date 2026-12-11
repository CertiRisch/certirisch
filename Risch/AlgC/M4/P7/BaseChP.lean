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

/-- The value of `π(x)` at a finite place containing it is `exp (−e)` with `e ≥ 1`. -/
lemma val_mem_exp (v : HeightOneSpectrum (OC C)) (π : K[X]) (hπ0 : π ≠ 0)
    (hπv : algebraMap K[X] (OC C) π ∈ v.asIdeal) :
    ∃ e : ℕ, 1 ≤ e ∧ Risch.GC.K.Place.val C (.inl v)
      (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) = WithZero.exp (-(e : ℤ)) := by
  have ha1 : algebraMap (OC C) (FF C) (algebraMap K[X] (OC C) π) =
      algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hr0 : algebraMap K[X] (OC C) π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] (OC C))).2 hπ0
  show ∃ e : ℕ, 1 ≤ e ∧ v.valuation (FF C) _ = _
  rw [← ha1, HeightOneSpectrum.valuation_of_algebraMap]
  have ha0 := v.intValuation_ne_zero _ hr0
  have hlt := (v.intValuation_lt_one_iff_mem _).2 hπv
  generalize v.intValuation (algebraMap K[X] (OC C) π) = a at ha0 hlt ⊢
  obtain ⟨k, rfl⟩ : ∃ k, a = WithZero.exp k := ⟨_, (WithZero.exp_log ha0).symm⟩
  have hl : k < 0 := by rw [← WithZero.exp_lt_exp]; simpa using hlt
  refine ⟨(-k).toNat, by omega, ?_⟩
  congr 1
  omega

end Cover

section EOne

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)]

lemma coeff_coeff_curveMap (i j : ℕ) :
    (((curveMap ι C).toPoly.coeff i).coeff j) = ι ((C.toPoly.coeff i).coeff j) := by
  rw [toPoly_curveMapQ, coeff_map, coe_mapRingHom, coeff_map]

/-- **Constant field extension does not ramify** on class P: a place of `C'` lies over its place of `C` with
index 1. At infinity, `val(x) = exp 1` on both curves; at a finite place, the multiplicity of one point over both
places (`mult_eq_e_C`, at an auxiliary service prime of `K'`) is `e_Q` and `e_Q·e`. -/
theorem bc_e_one (D' : DegOnePrimeSystem K') (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm' : SmoothProjP (curveMap ι C).n
      ((curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))))
    {Q' : Risch.GC.K.Place (curveMap ι C)} {Q : Risch.GC.K.Place C} {e : ℕ}
    (hlo : LiesOverK ι C (curveMap ι C) Q' Q e) : e = 1 := by
  classical
  have hC' := classPShape_curveMap ι C hC
  have hsq' := topSep_curveMap ι C hsq
  have hn : 1 ≤ C.n := by have := hC.1; omega
  obtain ⟨he, ιF, hF, hv⟩ := hlo
  have hx := hv (xF C)
  rw [hF.1] at hx
  rcases Q' with v' | w' <;> rcases Q with v | w
  · -- finite: an auxiliary prime
    obtain ⟨π, -, hπirr, hπv⟩ := exists_irr_mem C v
    obtain ⟨eQ, heQ, hval⟩ := val_mem_exp C v π hπirr.ne_zero hπv
    obtain ⟨B₀, hB₀⟩ := cof_and (cof_and (curveInt_cofinite D' (curveMap ι C))
      (goodTest_cofinite D' (curveMap ι C) hC' hsm' hsq'))
      (cofinite_listK D' 1 ((List.range (π.natDegree + 1)).map fun j => ι (π.coeff j)))
    set R' := D'.find B₀ 1
    haveI : Fact R'.p.Prime := ⟨D'.prime B₀ 1⟩
    obtain ⟨σ', hR'⟩ := D'.realizes B₀ 1
    obtain ⟨⟨hci, hgd⟩, hπL⟩ := hB₀ B₀ le_rfl
    set σ := σ'.comp ι with hσdef
    have hint' : ∀ i j, ‖σ' (((curveMap ι C).toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j =>
      (hR'.isInt_iff _).1 (Risch.AlgC.M4.P2.bivIntK_of R' hR' _ hci i j)
    have hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => by
      have := hint' i j; rwa [coeff_coeff_curveMap] at this
    simp only [goodTestP, Bool.and_eq_true] at hgd
    obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
    have hgood' : SmoothProjP (curveMap ι C).n (redBivσ σ' (curveMap ι C).toPoly) :=
      Risch.AlgC.M4.P2.smoothProjP_of R' hR' _ hci ha hai hbi hci' hu hui hvi hwi
    have hredeq : redBivσ σ C.toPoly = redBivσ σ' (curveMap ι C).toPoly := by
      ext i j
      rw [coeff_coeff_redBivσ, coeff_coeff_redBivσ, coeff_coeff_curveMap]
      rfl
    have hsmCp' := smoothCp_of_goodRed σ' (curveMap ι C) hC' hint' hgood'
    have hsmCp := smoothCp_of_goodRed σ C hC hint (by rw [hredeq]; exact hgood')
    have hπi : ∀ j, ‖σ (π.coeff j)‖ ≤ 1 := fun j => by
      by_cases hj : j ≤ π.natDegree
      · by_cases h0 : ι (π.coeff j) = 0
        · rw [show σ (π.coeff j) = σ' (ι (π.coeff j)) from rfl, h0, map_zero, norm_zero]; exact zero_le_one
        · exact (hR'.isInt_iff _).1 (hπL _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩) h0).1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]; exact zero_le_one
    have hπi' : ∀ j, ‖σ' ((π.map ι).coeff j)‖ ≤ 1 := fun j => by rw [coeff_map]; exact hπi j
    -- a point over `v'`
    have hτ : (embC σ').comp ι = embC σ := by rw [embC, embC, RingHom.comp_assoc]
    have hne : {P : Risch.AlgC.M3.PtK3 ℂ_[R'.p] | OverPlσP (embC σ') (curveMap ι C) (.inl v') P}.ncard ≠ 0 := by
      rw [ncard_over (curveMap ι C) (embC σ') hC' hsq' hsm' (.inl v')]; exact (cntP_pos _ _).ne'
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero hne
    simp only [Set.mem_setOf_eq] at hP
    rcases P with ⟨ξ, η⟩ | u
    · have hP2 := bc_incl ι C (embC σ) (embC σ') hτ ⟨he, ιF, hF, hv⟩ _ hP
      have hm := mult_eq_e_C σ C hn hint hsmCp v ξ η hP2 π hπi hπirr.separable eQ heQ hval
      have hval' : Risch.GC.K.Place.val (curveMap ι C) (.inl v')
          (algebraMap (RatFunc K') (FF (curveMap ι C)) (algebraMap K'[X] (RatFunc K') (π.map ι))) =
          WithZero.exp (-((eQ * e : ℕ) : ℤ)) := by
        rw [← relMap_polyMap ι C hF, hv, hval, ← WithZero.exp_nsmul,
          show e • (-(eQ : ℤ)) = -((eQ * e : ℕ) : ℤ) by rw [nsmul_eq_mul]; push_cast; ring]
      have hm' := mult_eq_e_C σ' (curveMap ι C) hn hint' hsmCp' v' ξ η hP (π.map ι) hπi'
        hπirr.separable.map (eQ * e) (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))) hval'
      have hpoly : (((curveMap ι C).toPoly.map (mapRingHom (embC σ'))).map (evalRingHom ξ)) =
          ((C.toPoly.map (mapRingHom (embC σ))).map (evalRingHom ξ)) := by
        rw [toPoly_curveMapQ, Polynomial.map_map (mapRingHom ι) (mapRingHom (embC σ')), mapRingHom_comp, hτ]
      rw [hpoly, hm] at hm'
      have : eQ * 1 = eQ * e := by rw [mul_one]; exact hm'
      exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
    · exact (show False from hP).elim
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
  · rw [val_xF_inf (curveMap ι C) hC' hsq' w', val_xF_inf C hC hsq w, ← WithZero.exp_nsmul] at hx
    have := WithZero.exp_injective hx
    simp at this
    omega

end EOne

section RedEq

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)]
  (hK' : Algebra.IsAlgebraic ℚ K') (D' : DegOnePrimeSystem K')
  (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
  (hsm' : SmoothProjP (curveMap ι C).n ((curveMap ι C).toPoly.map (mapRingHom (algebraMap K' (AlgebraicClosure K')))))
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)

include hσ in
lemma bc_emb : (embσ σ').comp ι = embσ σ := by
  unfold embσ
  rw [RingHom.comp_assoc, hσ]

include hK' hC hsq hsm hsm' hσ in
/-- **Per place:** `Q`'s reduction is the sum of those of the places of `C'` above it. -/
theorem bc_pts (Q : Risch.GC.K.Place C) :
    ptsRedσP σ C Q = ∑ Q' ∈ (finite_liesOverK ι C (curveMap ι C) Q).toFinset, ptsRedσP σ' (curveMap ι C) Q' := by
  classical
  have hC' := classPShape_curveMap ι C hC
  have hsq' := topSep_curveMap ι C hsq
  have hτ := bc_emb ι σ σ' hσ
  have hfin := finite_over C σ hC hsm Q
  have hfin' := fun Q' => finite_over (curveMap ι C) σ' hC' hsm' Q'
  rw [ptsRedσP, dif_pos hfin]
  simp_rw [ptsRedσP, dif_pos (hfin' _)]
  have hmemF : ∀ Q', Q' ∈ (finite_liesOverK ι C (curveMap ι C) Q).toFinset ↔
      ∃ e, LiesOverK ι C (curveMap ι C) Q' Q e := fun Q' => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hset : hfin.toFinset = (finite_liesOverK ι C (curveMap ι C) Q).toFinset.biUnion
      fun Q' => (hfin' Q').toFinset := by
    ext P
    rw [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hP
      obtain ⟨Q', e, hlo, hP'⟩ := bc_cover ι C hK' hC hsq hsm hsm' (embσ σ) (embσ σ') hτ Q P hP
      exact ⟨Q', (hmemF Q').2 ⟨e, hlo⟩, (hfin' Q').mem_toFinset.2 hP'⟩
    · rintro ⟨Q', hQ', hP'⟩
      obtain ⟨e, hlo⟩ := (hmemF Q').1 hQ'
      exact bc_incl ι C (embσ σ) (embσ σ') hτ hlo P ((hfin' Q').mem_toFinset.1 hP')
  rw [hset, Finset.sum_biUnion]
  intro Q₁ _ Q₂ _ hne
  refine Finset.disjoint_left.2 fun P h₁ h₂ => hne ?_
  exact place_uniqueτ (curveMap ι C) (embσ σ') hC' hsq' hsm' Q₂ Q₁ P
    ((hfin' Q₂).mem_toFinset.1 h₂) ((hfin' Q₁).mem_toFinset.1 h₁)

include hK' D' hC hsq hsm hsm' hσ in
/-- **E1's reduction compatibility:** the base change of a divisor reduces to the same divisor on `C̄`. -/
theorem bc_redDivσP (D : Risch.GC.K.Divisor C) :
    redDivσP σ' (curveMap ι C) (divBCK ι C (curveMap ι C) D) = redDivσP σ C D := by
  classical
  have hpl := bc_pts ι C hK' hC hsq hsm hsm' σ σ' hσ
  set F : Risch.GC.K.Place C → Finset (Risch.GC.K.Place (curveMap ι C)) :=
    fun Q => (finite_liesOverK ι C (curveMap ι C) Q).toFinset with hF
  have hFmem : ∀ Q Q', Q' ∈ F Q ↔ ∃ e, LiesOverK ι C (curveMap ι C) Q' Q e := fun Q Q' => by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hsub : (divBCK ι C (curveMap ι C) D).support ⊆ D.support.biUnion F := by
    intro Q' hQ'
    rw [Finsupp.mem_support_iff, divBCK, Finsupp.onFinset_apply] at hQ'
    by_cases hex : ∃ Q e, LiesOverK ι C (curveMap ι C) Q' Q e
    · obtain ⟨Q, e, hlo⟩ := hex
      rw [divBCFunK_eq ι C (curveMap ι C) D hlo] at hQ'
      exact Finset.mem_biUnion.2 ⟨Q, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hQ'), (hFmem Q Q').2 ⟨e, hlo⟩⟩
    · exfalso; apply hQ'
      unfold divBCFunK
      rw [dite_eq_right_of_eq_false (eq_false hex)]
  have hdisj : (D.support : Set (Risch.GC.K.Place C)).PairwiseDisjoint F := by
    intro Q₁ _ Q₂ _ hne
    refine Finset.disjoint_left.2 fun Q' h₁ h₂ => hne ?_
    obtain ⟨e₁, hlo₁⟩ := (hFmem Q₁ Q').1 h₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem Q₂ Q').1 h₂
    exact (liesOverK_unique hlo₁ hlo₂).1
  unfold redDivσP
  rw [Finsupp.sum_of_support_subset _ hsub
    (fun v m => m • ptsRedσP σ' (curveMap ι C) v) (fun _ _ => zero_smul _ _), Finset.sum_biUnion hdisj]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun Q _ => ?_
  show _ = D Q • ptsRedσP σ C Q
  rw [hpl Q, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨e, hlo⟩ := (hFmem Q Q').1 hQ'
  rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι C (curveMap ι C) D hlo,
    bc_e_one ι C D' hC hsq hsm' hlo, Nat.cast_one, one_mul]

end RedEq

end Risch.AlgC.M4.P7
