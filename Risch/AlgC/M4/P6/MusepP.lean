import Risch.AlgC.M4.P6.RedHyp

/-!
# ADR 0062 P6-S5 (assembly): `μ̄` is separable at every witness

`rowsPlace_of_ord` needs `μ̄_w` separable. Under `RedHypP` it is, as milestone 3's `musep_redK3`:
- `pt_root_injP`: distinct roots `θ` of `μ_w^σ` give distinct points `(α(θ), y₀(θ))`. There are `deg μ_w` points over
  the place (`ncard_ptsP_fin`) and `deg μ_w` roots (`μ_w` is separable in characteristic 0).
- At a finite witness (`musepP`), reduction is injective on these points (`red_inj_pt`, with `ok`'s multiplicity
  bound through `hmultK_of`).
- At a witness at infinity (`musepInfP`), the points are `(0, u)` with `u` a root of `F_n(1, ·)^σ`, and `topSep`
  makes reduction injective on those roots (`rd_injOn_roots`).

So the roots of `μ̄_w`, which are the reductions of the roots of `μ_w^σ` (`roots_redPolyσ`), are distinct.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M3 (PtK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Inj

variable {T : Type} [Field T] [IsAlgClosed T] (τ : K →+* T)

open Classical in
/-- **Distinct roots of `μ` give distinct points** over a witnessed place. -/
theorem pt_root_injP (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc) {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (θ₁ θ₂ : T) (h₁ : (CPolynomial.toPoly w.μ).eval₂ τ θ₁ = 0) (h₂ : (CPolynomial.toPoly w.μ).eval₂ τ θ₂ = 0)
    (hx : (CPolynomial.toPoly w.α).eval₂ τ θ₁ = (CPolynomial.toPoly w.α).eval₂ τ θ₂)
    (hy : (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ₁ = (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ₂) :
    θ₁ = θ₂ := by
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := π) (w := w) h
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  set μT := (CPolynomial.toPoly w.μ).map τ with hμT
  have hμT0 : μT ≠ 0 := (Polynomial.map_ne_zero_iff τ.injective).2 hμirr.ne_zero
  set Rr := μT.roots.toFinset
  set pt : T → PtK3 T := fun θ =>
    .inl ((CPolynomial.toPoly w.α).eval₂ τ θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ)
  have hmemR : ∀ θ, θ ∈ Rr ↔ (CPolynomial.toPoly w.μ).eval₂ τ θ = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμT0, IsRoot, eval_map]
  have hset : {P : PtK3 T | OverPlσP τ C (.inl v) P} = ↑(Rr.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
    rcases P with ⟨ξ, η⟩ | u
    · rw [overPlσP_iff_root τ C hsm B mc hmax π w pc v hv ξ η]
      constructor
      · rintro ⟨θ, hθ, rfl, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
      · rintro ⟨θ, hθ, h⟩
        simp only [pt, Sum.inl.injEq, Prod.mk.injEq] at h
        exact ⟨θ, (hmemR θ).1 hθ, h.1.symm, h.2.symm⟩
    · constructor
      · intro h; exact (show False from h).elim
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp [pt])
  have hRv : Rr.val = μT.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hμirr.separable.map))]
  have hRcard : Rr.card = w.μ.natDegree := by
    rw [Finset.card_def, hRv, IsAlgClosed.card_roots_eq_natDegree, hμT, natDegree_map,
      CPolynomial.natDegree_toPoly]
  have hinj : Set.InjOn pt ↑Rr := by
    refine Finset.card_image_iff.1 ?_
    rw [hRcard, ← Set.ncard_coe_finset, Finset.coe_image, ← Finset.coe_image, ← hset]
    exact ncard_ptsP_fin τ C hsm hmax h v hv
  exact hinj ((hmemR θ₁).2 h₁) ((hmemR θ₂).2 h₂) (by simp only [pt, hx, hy])

end Inj

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

/-- Distinct roots with equal reductions: the separability of the reduction. -/
lemma sep_of_rd_inj (μ : Poly K) (hμm : (CPolynomial.toPoly μ).Monic) (hμi : polyIntK R μ = true)
    (hμs : (CPolynomial.toPoly μ).Separable) (hR : R.Realizes σ₀)
    (hinj : ∀ θ₁ θ₂ : 𝕂, (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ₁ = 0 →
      (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ₂ = 0 → Risch.JacK.rd θ₁ = Risch.JacK.rd θ₂ → θ₁ = θ₂) :
    (redPolyσ σ₀ (CPolynomial.toPoly μ)).Separable := by
  classical
  set G := (CPolynomial.toPoly μ).map (embσ σ₀)
  have hGm : G.Monic := hμm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hμi)
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => norm_root_le_one G hGm hGi θ (isRoot_of_mem_roots hθ)
  have hroot : ∀ θ ∈ G.roots, (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ = 0 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, eval_map] at hθ; exact hθ
  have hne : Risch.JacK.redP G ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod G hGm hGi hGr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  show (Risch.JacK.redP G).Separable
  refine (nodup_roots_iff_of_splits hne (IsAlgClosed.splits _)).1 ?_
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr]
  exact Multiset.Nodup.map_on (fun θ₁ h₁ θ₂ h₂ he => hinj θ₁ θ₂ (hroot θ₁ h₁) (hroot θ₂ h₂) he)
    (nodup_roots (hμs.map))

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **`μ̄` is separable at a finite witness.** -/
theorem musepP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (h : RedHypP R σ₀ C s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (w : PlaceWK K W) (hw : w ∈ fw.places) :
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).Separable := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hF := h.hF R hR C s
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF h.good
  have hpl := (checkFibre_spec (hsF.fibs fw hfw)).1 w hw
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := fw.π) (w := w) hpl
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨hμi, hαi, hyi⟩ := h.hint fw hfw w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨v, hv⟩ := exists_place_listedK C _ _ hsF.fin _ (hsF.fibs _ hfw) (pi_monic_irrK C hn s hsF _ hfw).2.ne_zero
    ⟨j, hj⟩
  have hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w := fun fw' hfw' w' hw' =>
    hokP_of R hR C s hC h fw' hfw' w' hw' (monic_of_lc (placeCheck_of (S := S) (C := C) (B := B) (π := fw'.π)
      (w := w') ((checkFibre_spec (hsF.fibs fw' hfw')).1 w' hw')).μlc)
  have hmK := hmultK_of R hR C B mc Bi mci s hn hsm hF hsF h.hint hok
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨h.piInt, h.piSep, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm := (pi_monic_irrK C hn s hsF _ hfw).1
  refine sep_of_rd_inj R _ hμm hμi (S.sound _ _ pc.μIrr).separable hR fun θ₁ θ₂ h₁ h₂ he => ?_
  have hθ₁ := norm_le_one_of_rootσ R hR _ hμm hμi θ₁ h₁
  have hθ₂ := norm_le_one_of_rootσ R hR _ hμm hμi θ₂ h₂
  have hP : ∀ θ, (CPolynomial.toPoly (s.fins[k].places[j]).μ).eval₂ (embσ σ₀) θ = 0 →
      OverPlσP (embσ σ₀) C (.inl v) (.inl ((CPolynomial.toPoly (s.fins[k].places[j]).α).eval₂ (embσ σ₀) θ,
        (CPolynomial.toPoly (lget (s.fins[k].places[j]).ys 0)).eval₂ (embσ σ₀) θ)) := fun θ hθ =>
    (overPlσP_iff_root (embσ σ₀) C hsm B mc hsF.fin _ _ pc v hv _ _).2 ⟨θ, hθ, rfl, rfl⟩
  obtain ⟨hπ₁, hξ₁, -, hm₁⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (h.piInt _ hfw) _ hw v hv _ _
    (hP θ₁ h₁)
  obtain ⟨hπ₂, -, -, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (h.piInt _ hfw) _ hw v hv _ _
    (hP θ₂ h₂)
  have hGr : ∀ x : 𝕂, (CPolynomial.toPoly (s.fins[k]).π).eval₂ (embσ σ₀) x = 0 →
      (toKKσ (embσ σ₀) (CPolynomial.toPoly (s.fins[k]).π)).IsRoot x :=
    fun x hx0 => by rw [IsRoot.def, toKKσ, eval_map]; exact hx0
  obtain ⟨hξ, hη⟩ := red_inj_pt (toKKσ (embσ σ₀) (CPolynomial.toPoly (s.fins[k]).π)) (hπm.map _)
    (intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ (h.piInt _ hfw)))
    (sep_fibreK R hR s 0 hsep ⟨k, hk⟩).1 (C.toPoly.map (mapRingHom (embσ σ₀))) _ _ _ _ (hGr _ hπ₁) (hGr _ hπ₂)
    (((Risch.GC.K.toPoly_monic C).map _).map _) (intPoly_fibreP R C.toPoly hF _ hξ₁) (hP θ₁ h₁).1 (hP θ₂ h₂).1 _ hm₁
    (hmK _ hfw _ hw v hv _ _ (hP θ₁ h₁))
    (by rw [rd_aevalσ R hR _ hαi θ₁ hθ₁, rd_aevalσ R hR _ hαi θ₂ hθ₂, he])
    (by rw [rd_aevalσ R hR _ hyi θ₁ hθ₁, rd_aevalσ R hR _ hyi θ₂ hθ₂, he])
  exact pt_root_injP (embσ σ₀) C hsm hsF.fin hpl v hv θ₁ θ₂ h₁ h₂ hξ hη

include hR in
/-- **`μ̄` is separable at a witness at infinity.** -/
theorem musepInfP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (h : RedHypP R σ₀ C s) (w : PlaceWK K W) (hw : w ∈ s.inf.places) :
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).Separable := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hF := h.hF R hR C s
  have hpl := (checkFibre_spec hsF.fibInf).1 w hw
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w) hpl
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨hμi, hαi, hyi⟩ := h.hintInf w hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hsmI := smoothProjP_atInf C hC hsq hsm
  obtain ⟨v, -, -, -, huniq, -, hπv⟩ := fibre_place Bi mci hsF.inf s.inf hsF.fibInf ⟨j, hj⟩
  have hv : PlaceIs C.atInf (s.inf.places[j]) v.asIdeal := (huniq v).2 rfl
  have hX : CPolynomial.toPoly s.inf.π = Polynomial.X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  set wI : InfPlace C := ⟨v, by rw [← hX]; exact hπv⟩
  have hP : ∀ θ, (CPolynomial.toPoly (s.inf.places[j]).μ).eval₂ (embσ σ₀) θ = 0 →
      OverPlσP (embσ σ₀) C.atInf (.inl v) (.inl ((CPolynomial.toPoly (s.inf.places[j]).α).eval₂ (embσ σ₀) θ,
        (CPolynomial.toPoly (lget (s.inf.places[j]).ys 0)).eval₂ (embσ σ₀) θ)) := fun θ hθ =>
    (overPlσP_iff_root (embσ σ₀) C.atInf hsmI Bi mci hsF.inf _ _ pc v hv _ _).2 ⟨θ, hθ, rfl, rfl⟩
  -- the roots of `F_n(1, ·)^σ` reduce injectively
  set T := (topF C.n C.toPoly).map (embσ σ₀) with hTdef
  have hTm : T.Monic := (topF_monic C hC).map _
  have hTi : Risch.JacK.IntPoly T := fun k => by
    rw [hTdef, coeff_map, norm_embσ, coeff_topF_le]
    split_ifs
    · exact hF _ _
    · simp
  have hTr : ∀ z ∈ T.roots, ‖z‖ ≤ 1 := fun z hz => norm_root_le_one T hTm hTi z (isRoot_of_mem_roots hz)
  have hTs : (Risch.JacK.redP T).Separable := by rw [hTdef, redP_topF]; exact h.topSep
  have hroot : ∀ θ, (CPolynomial.toPoly (s.inf.places[j]).μ).eval₂ (embσ σ₀) θ = 0 →
      (CPolynomial.toPoly (lget (s.inf.places[j]).ys 0)).eval₂ (embσ σ₀) θ ∈ T.roots := fun θ hθ => by
    have h0 := (hP θ hθ).1
    rw [fst_eq_zero_of_inf (embσ σ₀) C hn wI _ _ (hP θ hθ), atInf_toPoly C hC (infExp_eq_one C hC hsq), Fst_map,
      evalAt_Fst_zero, topF_mapP] at h0
    exact (mem_roots hTm.ne_zero).2 h0
  refine sep_of_rd_inj R _ hμm hμi (S.sound _ _ pc.μIrr).separable hR fun θ₁ θ₂ h₁ h₂ he => ?_
  have hθ₁ := norm_le_one_of_rootσ R hR _ hμm hμi θ₁ h₁
  have hθ₂ := norm_le_one_of_rootσ R hR _ hμm hμi θ₂ h₂
  have hy := Risch.AlgC.M1.rd_injOn_roots T hTm hTi hTr hTs (hroot θ₁ h₁) (hroot θ₂ h₂)
    (by rw [rd_aevalσ R hR _ hyi θ₁ hθ₁, rd_aevalσ R hR _ hyi θ₂ hθ₂, he])
  have hx : (CPolynomial.toPoly (s.inf.places[j]).α).eval₂ (embσ σ₀) θ₁ =
      (CPolynomial.toPoly (s.inf.places[j]).α).eval₂ (embσ σ₀) θ₂ := by
    rw [fst_eq_zero_of_inf (embσ σ₀) C hn wI _ _ (hP θ₁ h₁), fst_eq_zero_of_inf (embσ σ₀) C hn wI _ _ (hP θ₂ h₂)]
  exact pt_root_injP (embσ σ₀) C.atInf hsmI hsF.inf hpl v hv θ₁ θ₂ h₁ h₂ hx hy

end Risch.AlgC.M4.P6
