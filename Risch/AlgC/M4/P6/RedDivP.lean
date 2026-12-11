import Risch.AlgC.M4.P6.RedInj
import Risch.AlgC.M2.RB.OrdKGeoRed
import Risch.AlgC.M2.RB.OrdKVal
import Risch.G5.K.ValPi

/-!
# ADR 0062 P6 (C, the reduction): the reduced divisor at the reduction of a listed affine point

`redDivσP_at_fin` (the plane `redDiv_at_red3`): at the reduction of a point over a listed finite place, `D̄` is the
place's multiplicity. The ingredients:
- `pt_factsP`: a point `(ξ, η)` over a listed place has `π(ξ) = 0`, is integral, and `η` has multiplicity `e_w` in
  `F(ξ, ·)` (`mult_eq_e` with `val_piHat_ofK`);
- `place_uniqueP`: a point lies over one place (smoothness: `OC = K[x, y]`);
- `red_inj_pt` with milestone 2's `sep_fibreK` (read with `f = 0`: its third clause is then trivial, and the proof
  uses only the first two): two listed points with the same reduction are equal, given the reduced multiplicity
  condition `hmult`.

The hypotheses are raw: `π`'s integral with `Π π̄` separable, `F` integral, `SmoothCp`, smoothness over `K̄`, and
`hmult` (a point's multiplicity `e_w` does not grow under reduction).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M3 (PtK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Place

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {T : Type} [Field T] (τ : K →+* T)

/-- **A point lies over one place** (on a curve smooth over `K̄`). -/
theorem place_uniqueP (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (v v' : HeightOneSpectrum (OC C)) (ξ η : T) (h : OverPlσP τ C (.inl v) (.inl (ξ, η)))
    (h' : OverPlσP τ C (.inl v') (.inl (ξ, η))) : v = v' := by
  obtain ⟨g₁, hK₁, hx₁, hy₁⟩ := exists_hom_of_overPlσP C τ v hsm ξ η h
  obtain ⟨g₂, hK₂, hx₂, hy₂⟩ := exists_hom_of_overPlσP C τ v' hsm ξ η h'
  set G₁ := g₁.comp (Ideal.Quotient.mk v.asIdeal)
  set G₂ := g₂.comp (Ideal.Quotient.mk v'.asIdeal)
  have hG : G₁ = G₂ := by
    ext z
    obtain ⟨b, rfl⟩ := psiD_surjective C hsm z
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [hom_psiD_eq, hom_psiD_eq]
    have e₁ : G₁.comp (algebraMap K (OC C)) = τ := RingHom.ext hK₁
    have e₂ : G₂.comp (algebraMap K (OC C)) = τ := RingHom.ext hK₂
    have x₁ : G₁ (xOC C) = ξ := hx₁
    have x₂ : G₂ (xOC C) = ξ := hx₂
    have y₁ : G₁ (yOC C) = η := hy₁
    have y₂ : G₂ (yOC C) = η := hy₂
    rw [e₁, e₂, x₁, x₂, y₁, y₂]
  have hker : ∀ (u : HeightOneSpectrum (OC C)) (g : (OC C ⧸ u.asIdeal) →+* T),
      u.asIdeal = RingHom.ker (g.comp (Ideal.Quotient.mk u.asIdeal)) := fun u g => by
    refine u.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun z hz => ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hz, map_zero]
  exact HeightOneSpectrum.ext (by rw [hker v g₁, hker v' g₂]; exact congrArg RingHom.ker hG)

end Place

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

section Int

omit [DecidableEq K] [CharZero K] in
lemma norm_eval₂_le_one_of (q : K[X]) (hq : ∀ j, ‖σ₀ (q.coeff j)‖ ≤ 1) (θ : 𝕂) (hθ : ‖θ‖ ≤ 1) :
    ‖q.eval₂ (embσ σ₀) θ‖ ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow, norm_embσ]
  calc ‖σ₀ (q.coeff i)‖ * ‖θ‖ ^ i ≤ 1 * 1 :=
        mul_le_mul (hq i) (pow_le_one₀ (norm_nonneg _) hθ) (by positivity) zero_le_one
    _ = 1 := one_mul 1

omit [DecidableEq K] [CharZero K] in
lemma intPoly_fibreP (F : K[X][X]) (hF : ∀ i j, ‖σ₀ ((F.coeff i).coeff j)‖ ≤ 1) (ξ : 𝕂) (hξ : ‖ξ‖ ≤ 1) :
    Risch.JacK.IntPoly ((F.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)) := fun k => by
  rw [coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom, eval_map]
  exact norm_eval₂_le_one_of R (F.coeff k) (hF k) ξ hξ

include hR in
lemma coeff_int_of_polyInt (a : Poly K) (ha : polyIntK R a = true) (j : ℕ) :
    ‖σ₀ ((CPolynomial.toPoly a).coeff j)‖ ≤ 1 := by
  by_cases hj : j ≤ (CPolynomial.toPoly a).natDegree
  · have hc : pIntK R (a.coeff j) = true := by
      simp only [polyIntK, List.all_eq_true, List.mem_range] at ha
      exact ha j (by have := CPolynomial.natDegree_toPoly a; omega)
    rw [← norm_embσ, ← CPolynomial.coeff_toPoly]
    exact norm_le_one_of_pIntσ R hR _ hc
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]; exact zero_le_one

/-- `Σ bₖ yᵏ` for `b = (π, 0, …)` at `(ξ, η)` is `π(ξ)`. -/
lemma evKσ_vecX {T : Type} [Field T] (τ : K →+* T) (n : ℕ) (hn : 1 ≤ n) (π : K[X]) (ξ η : T) :
    evKσ τ (vecX n π) ξ η = π.eval₂ τ ξ := by
  rw [evKσ, Finset.sum_eq_single ⟨0, hn⟩ (fun b _ hb => by
    rw [vecX, if_neg (fun h => hb (Fin.ext h)), eval₂_zero, zero_mul]) (by simp)]
  simp [vecX]

end Int

section Facts

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **A point over a listed place.** `π(ξ) = 0`, the point is integral, and `η` has multiplicity `e_w`. -/
theorem pt_factsP (hn : 1 ≤ C.n) (hsF : SuppFacts S C B mc Bi mci s)
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (fw : FibreWK K W) (hfw : fw ∈ s.fins) (hπi : polyIntK R fw.π = true)
    (w : PlaceWK K W) (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (ξ η : 𝕂) (hP : OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η))) :
    (CPolynomial.toPoly fw.π).eval₂ (embσ σ₀) ξ = 0 ∧ ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧
      ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)).rootMultiplicity η = w.e := by
  obtain ⟨hπm, hπirr⟩ := pi_monic_irrK C hn s hsF fw hfw
  obtain ⟨-, -, pc⟩ := placeCheck_of_supp_ofK C B mc Bi mci s hsF fw hfw w hw
  have hval := val_piHat_ofK C B mc Bi mci s hsF fw hfw w hw v hv
  rw [piHat_of_monicK _ hπm] at hval
  have hroot : (CPolynomial.toPoly fw.π).eval₂ (embσ σ₀) ξ = 0 := by
    have hlt : Place.val C (.inl v) (algebraMap (RatFunc K) (FF C)
        (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly fw.π))) < 1 := by
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]; have := pc.e_pos; omega
    have := hP.2 _ _ (inRK_vecX C hn _) hlt
    rwa [evKσ_vecX _ _ hn] at this
  have hξ := norm_le_one_of_rootσ R hR fw.π hπm hπi ξ hroot
  have hFm : ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)).Monic :=
    ((Risch.GC.K.toPoly_monic C).map _).map _
  have hη := norm_root_le_one _ hFm (intPoly_fibreP R C.toPoly hF ξ hξ) η hP.1
  exact ⟨hroot, hξ, hη, mult_eq_e σ₀ C hn hF hsmCp v ξ η hP _ (coeff_int_of_polyInt R hR _ hπi)
    hπirr.separable w.e pc.e_pos hval⟩

end Facts

section Main

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

open Classical in
lemma ptsRedσP_apply (u : Place C) (hfin : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C u P}.Finite)
    (Pb : PtK3 𝓀[𝕂]) :
    ptsRedσP σ₀ C u Pb = ((hfin.toFinset.filter fun P => redPtP P = Pb).card : ℤ) := by
  classical
  rw [ptsRedσP, dif_pos hfin, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

lemma ptsRedσP_eq_zero (u : Place C) (Pb : PtK3 𝓀[𝕂])
    (h : ∀ P, OverPlσP (embσ σ₀) C u P → redPtP P ≠ Pb) : ptsRedσP σ₀ C u Pb = 0 := by
  classical
  by_cases hfin : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C u P}.Finite
  · rw [ptsRedσP_apply R C u hfin, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP; exact h P ((Set.Finite.mem_toFinset hfin).1 hP)
  · rw [ptsRedσP, dif_neg hfin, Finsupp.zero_apply]

lemma redDivσP_apply (D : Divisor C) (Pb : PtK3 𝓀[𝕂]) (U : Finset (Place C)) (hU : D.support ⊆ U) :
    redDivσP σ₀ C D Pb = ∑ v ∈ U, D v * ptsRedσP σ₀ C v Pb := by
  rw [redDivσP, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hU (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul,
    Finsupp.zero_apply])]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

lemma overPlσP_finite_inl (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (v : HeightOneSpectrum (OC C)) : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inl v) P}.Finite := by
  refine ((ncard_overPlσP C (embσ σ₀) v hsm).2.image Sum.inl).subset fun P hP => ?_
  rcases P with q | u
  · exact ⟨q, hP, rfl⟩
  · exact (show False from hP).elim

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
open Classical in
/-- **The reduced divisor at the reduction of a listed affine point** is the place's multiplicity (the plane
`redDiv_at_red3`). -/
theorem redDivσP_at_fin (hn : 1 ≤ C.n)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hPi : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable)
    (hmult : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ v : HeightOneSpectrum (OC C), PlaceIs C w v.asIdeal →
      ∀ ξ η : 𝕂, OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η)) →
        (Risch.JacK.redP ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ))).rootMultiplicity
          (Risch.JacK.rd η) ≤ w.e)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (ξ η : 𝕂)
    (hP : OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η))) :
    redDivσP σ₀ C D (.inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) = (m.fin.getD k []).getD j 0 := by
  have hsep : SepRedK R σ₀ s 0 := ⟨hπi, hPi, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπ, hξ1, hη1, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (hπi _ hfw) _
    (List.get_mem _ _) v hv ξ η hP
  have hred : redPtP (.inl (ξ, η)) = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η) := redPtP_int ξ η hξ1
  have key : ∀ (u : Place C) (P' : PtK3 𝕂), D u ≠ 0 → OverPlσP (embσ σ₀) C u P' →
      redPtP P' = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η) → u = .inl v ∧ P' = .inl (ξ, η) := by
    intro u P' hDu hP' hrP
    rcases u with u | w
    · rcases P' with ⟨ξ', η'⟩ | u'
      · have hne : wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
        have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w u.asIdeal := by
          by_contra hno
          push Not at hno
          exact hne (wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
        obtain ⟨fw, hfw', w, hw, hPl⟩ := hex
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw'
        obtain ⟨hπ', hξ1', -, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw' (hπi _ hfw') w hw
          u hPl ξ' η' hP'
        rw [redPtP_int ξ' η' hξ1'] at hrP
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hrP
        obtain ⟨hx, hy⟩ := hrP
        -- the same fibre
        have hrt : ∀ (i : Fin s.fins.length) (x : 𝕂), ‖x‖ ≤ 1 →
            (CPolynomial.toPoly (s.fins[(i : ℕ)]).π).eval₂ (embσ σ₀) x = 0 →
            (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(i : ℕ)]).π)).eval (Risch.JacK.rd x) = 0 := fun i x hx1 hx0 => by
          rw [← rd_aevalσ R hR _ (hπi _ (List.getElem_mem i.2)) x hx1, hx0, Risch.G5.K.rd_zeroK]
        have hkk : (⟨k', hk'⟩ : Fin s.fins.length) = k := by
          by_contra hne'
          obtain ⟨a, b, hab⟩ := (sep_fibreK R hR s 0 hsep k).2 ⟨k', hk'⟩ hne'
          have := congrArg (eval (Risch.JacK.rd ξ)) hab
          rw [eval_add, eval_mul, eval_mul, hrt k ξ hξ1 hπ, ← hx, hrt ⟨k', hk'⟩ ξ' hξ1' hπ', mul_zero, mul_zero,
            add_zero, eval_one] at this
          exact zero_ne_one this
        have hk : k' = (k : ℕ) := congrArg Fin.val hkk
        subst hk
        have hπm := (pi_monic_irrK C hn s hsF _ hfw).1
        have hGr : ∀ x : 𝕂, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).eval₂ (embσ σ₀) x = 0 →
            (toKKσ (embσ σ₀) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).IsRoot x :=
          fun x hx0 => by rw [IsRoot.def, toKKσ, eval_map]; exact hx0
        obtain ⟨rfl, rfl⟩ := red_inj_pt (toKKσ (embσ σ₀) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)) (hπm.map _) (intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ (hπi _ hfw)))
          (sep_fibreK R hR s 0 hsep k).1 (C.toPoly.map (mapRingHom (embσ σ₀))) ξ η ξ' η' (hGr ξ hπ)
          (hGr ξ' hπ') (((Risch.GC.K.toPoly_monic C).map _).map _) (intPoly_fibreP R C.toPoly hF ξ hξ1)
          hP.1 hP'.1 _ rfl (le_trans (hmult _ hfw _ (List.get_mem _ _) v hv ξ η hP)
            (pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (hπi _ hfw) _ (List.get_mem _ _) v hv ξ η hP).2.2.2.ge)
          hx.symm hy.symm
        exact ⟨congrArg Sum.inl (place_uniqueP C (embσ σ₀) hsm u v ξ η hP' hP), rfl⟩
      · exact (show False from hP').elim
    · exfalso
      rcases P' with ⟨ξ', η'⟩ | u'
      · exact hP'
      · rw [redPtP_inr] at hrP; exact Sum.inr_ne_inl hrP
  have hDv : D (.inl v) = (m.fin.getD k []).getD j 0 := by
    rw [hD]; exact wdivFun_inl_of C hsF hm k k.2 j j.2 v hv
  rw [redDivσP_apply R C D _ (insert (.inl v) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inl v)]
  · by_cases h0 : D (.inl v) = 0
    · rw [h0, zero_mul, ← hDv, h0]
    · rw [ptsRedσP_apply R C _ (overPlσP_finite_inl R (σ₀ := σ₀) C hsm v), hDv]
      have hc : ((overPlσP_finite_inl R (σ₀ := σ₀) C hsm v).toFinset.filter
          fun P' => redPtP P' = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) = {.inl (ξ, η)} := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hP, hred⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro u _ hu
    by_cases hDu : D u = 0
    · rw [hDu, zero_mul]
    · rw [ptsRedσP_eq_zero R C u _ fun P' h1 h2 => hu (key _ _ hDu h1 h2).1, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end Main

end Risch.AlgC.M4.P6
