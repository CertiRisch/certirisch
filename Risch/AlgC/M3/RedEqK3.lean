import Risch.AlgC.M3.BaseChange3
import Risch.AlgC.M2.RB.RedEqK

/-!
# ADR 0060 stage S4: M2-S7Kb on the K1 model (`redEq_baseChangeK3`)

`redDivσ3 σ' (C ⊗ K') (mapP f) (divBCK ι D) = redDivσ3 σ (C ⊗ K) (mapP f) D` for `kumSqf C`, at
compatible primes (`σ' ∘ ι = σ`): milestone 2's `rk_place` with the K1 finite sets (`b3_fin_sets3`,
transported to `PtK3`) and, at infinity, `rk_inf3` (the producer's branch on both curves; no
`gcd = 1`). All point sets are over `𝕂`: no `p ∤ n` is needed (§11d's check).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2 IsDedekindDomain Risch.NumField

section RK3

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] {ι : K →+* K'} {C : Curve} [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]
  (ιF : FF (C.baseChange K) →+* FF (C.baseChange K'))
  (hF : RelMapK ι (C.baseChange K) (C.baseChange K') ιF)

include hF in
lemma rk_z0 (f : PQ) : ιF (z0FK (C.baseChange K) (mapP (K := K) f)) = z0FK (C.baseChange K') (mapP (K := K') f) := by
  rw [z0FK, z0FK, map_div₀, map_pow, map_pow, hF.1, hF.2.1, natDegree_mapRingHom, natDegree_mapRingHom]; rfl

include hF in
lemma rk_aeval_z0 (f : PQ) (P : K[X]) :
    ιF (Polynomial.aeval (z0FK (C.baseChange K) (mapP (K := K) f)) P) =
      Polynomial.aeval (z0FK (C.baseChange K') (mapP (K := K') f)) (P.map ι) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, rk_z0 ιF hF]
  congr 1
  ext c
  exact hF.2.2 c

end RK3

section RKInf

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The places at infinity, one level up** (K1): the points over an infinite place `w₁` of `C ⊗ K` are
the disjoint union of those over the places of `C ⊗ K'` above it. -/
theorem rk_inf3 (hK' : Algebra.IsAlgebraic ℚ K') (h : kumSqf C = true) (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (w₁ : Risch.GC.K.InfPlace (C.baseChange K)) :
    ptsRedσ3 σ (C.baseChange K) (mapP f) (.inr w₁) =
      ∑ Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset,
        ptsRedσ3 σ' (C.baseChange K') (mapP f) Q' := by
  classical
  obtain ⟨ιF, hx0, hy0, hc0⟩ := exists_bcMapK ι (C.baseChange K) (C.baseChange K') (rk_hC ι C)
  have hF : RelMapK ι (C.baseChange K) (C.baseChange K') ιF := ⟨hx0, hy0, hc0⟩
  obtain ⟨f1, hf1, hsq⟩ := squarefree_of_kumSqf h
  have hff : f1 = f := Option.some.inj (hf1.symm.trans hf)
  subst hff
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  obtain ⟨gwK', hgwK'⟩ := lb_goodW K' gw hgw
  have hfK := cb_superF_bc K C hf
  have hfK' := cb_superF_bc K' C hf
  have hf0K : mapP (K := K) f1 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgwK
    exact zero_ne_one hgwK
  have hf0K' : mapP (K := K') f1 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgwK'
    exact zero_ne_one hgwK'
  set τ : K →+* PadicAlgCl p := Risch.G5.K.embσ σ with hτ
  set τ' : K' →+* PadicAlgCl p := Risch.G5.K.embσ σ' with hτ'
  have hemb : τ'.comp ι = τ := rk_emb hσ
  have hn : (C.baseChange K').n = (C.baseChange K).n := rfl
  have hRK : ((infDatumK1 (C.baseChange K').n (CPolynomial.toPoly (mapP (K := K') f1))).R.map τ') =
      ((infDatumK1 (C.baseChange K).n (CPolynomial.toPoly (mapP (K := K) f1))).R.map τ) := by
    rw [hn, ← rk_mapP ι f1, CPolynomial.toPoly_mapRingHom, infDatumK1_R_map, Polynomial.map_map, hemb]
  -- a point over a place above `w` lies over `w`
  have hdown : ∀ (q : Risch.GC.K.InfPlace (C.baseChange K')) (w : Risch.GC.K.InfPlace (C.baseChange K))
      (e : ℕ) (u : PadicAlgCl p), 1 ≤ e →
      (∀ z, Risch.GC.K.Place.val _ (.inr q) (ιF z) = Risch.GC.K.Place.val _ (.inr w) z ^ e) →
      OverPlσ3 τ' (C.baseChange K') (mapP f1) (.inr q) (.inr u) →
        OverPlσ3 τ (C.baseChange K) (mapP f1) (.inr w) (.inr u) := by
    intro q w e u he hv hq
    refine ⟨by rw [← hRK]; exact hq.1, fun P hP => ?_⟩
    have h1 := hv (Polynomial.aeval (z0FK (C.baseChange K) (mapP (K := K) f1)) P)
    rw [rk_aeval_z0 ιF hF] at h1
    have hlt : Risch.GC.K.Place.val (C.baseChange K') (.inr q)
        (Polynomial.aeval (z0FK (C.baseChange K') (mapP (K := K') f1)) (P.map ι)) < 1 := by
      rw [h1]; exact pow_lt_one₀ zero_le hP (by omega)
    have := hq.2 _ hlt
    rwa [Polynomial.eval₂_map, hemb] at this
  have hFmem : ∀ Q', Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset ↔
      ∃ e', 1 ≤ e' ∧ ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val _ (.inr w₁) z ^ e' := by
    intro Q'
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e', he', ιF', hF', hv⟩
      obtain rfl := relMapK_unique hF' hF
      exact ⟨e', he', hv⟩
    · rintro ⟨e', he', hv⟩
      exact ⟨e', he', ιF, hF, hv⟩
  have hinr : ∀ Q', Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset →
      ∃ q e', Q' = .inr q ∧ 1 ≤ e' ∧
        ∀ z, Risch.GC.K.Place.val _ (.inr q) (ιF z) = Risch.GC.K.Place.val _ (.inr w₁) z ^ e' := by
    intro Q' hQ'
    obtain ⟨e', he', hv⟩ := (hFmem Q').1 hQ'
    rcases Q' with v' | q
    · exact (rk_not_inl_inr ιF hF he' hv).elim
    · exact ⟨q, e', rfl, he', hv⟩
  set A : Set (PtK3 (PadicAlgCl p)) := {pt | OverPlσ3 τ (C.baseChange K) (mapP f1) (.inr w₁) pt}
  set B : Risch.GC.K.Place (C.baseChange K') → Set (PtK3 (PadicAlgCl p)) :=
    fun Q => {pt | OverPlσ3 τ' (C.baseChange K') (mapP f1) Q pt}
  have hR0 : (infDatumK1 (C.baseChange K).n (CPolynomial.toPoly (mapP (K := K) f1))).R.map τ ≠ 0 := by
    obtain ⟨hg, -⟩ := infK_arith hfK
    refine (Polynomial.map_ne_zero_iff τ.injective).2 ?_
    show Polynomial.X ^ _ - Polynomial.C _ ≠ 0
    rw [← CPolynomial.natDegree_toPoly]
    exact Polynomial.X_pow_sub_C_ne_zero hg _
  have hfin : A.Finite := by
    refine (((((infDatumK1 (C.baseChange K).n (CPolynomial.toPoly (mapP (K := K) f1))).R.map τ).roots.toFinset).image
      (Sum.inr : PadicAlgCl p → PtK3 (PadicAlgCl p))).finite_toSet.subset fun pt hpt => ?_)
    rcases pt with x | u
    · exact absurd hpt (by simp [A, OverPlσ3])
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
      exact ⟨u, (Polynomial.mem_roots hR0).2 hpt.1, rfl⟩
  have hcov : ∀ pt, pt ∈ A ↔
      ∃ Q ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset, pt ∈ B Q := by
    intro pt
    constructor
    · intro hpt
      rcases pt with x | u
      · exact absurd hpt (by simp [A, OverPlσ3])
      have hRu : ((infDatumK1 (C.baseChange K').n (CPolynomial.toPoly (mapP (K := K') f1))).R.map τ').IsRoot u := by
        rw [hRK]; exact hpt.1
      obtain ⟨q, hq⟩ := over_inr_exists hfK' hf0K' τ' u hRu
      obtain ⟨hx, hy, hc⟩ := hF
      obtain ⟨Q₃, e₃, he₃, hv₃⟩ := exists_place_overK hK' ι (C.baseChange K) (C.baseChange K') (rk_hC ι C)
        ιF hx hy hc (.inr q)
      rcases Q₃ with v₃ | w₃
      · exact (rk_not_inr_inl ιF ⟨hx, hy, hc⟩ hv₃).elim
      have hw₃ : w₃ = w₁ :=
        over_inr_unique hfK hf0K τ u w₃ w₁ (hdown q w₃ e₃ u he₃ hv₃ hq) hpt
      subst hw₃
      exact ⟨.inr q, (hFmem _).2 ⟨e₃, he₃, hv₃⟩, hq⟩
    · rintro ⟨Q, hQ, hpt⟩
      obtain ⟨q, e', rfl, he', hv⟩ := hinr Q hQ
      rcases pt with x | u
      · exact absurd hpt (by simp [B, OverPlσ3])
      · exact hdown q w₁ e' u he' hv hpt
  have hdisj : ∀ Q₁ ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset,
      ∀ Q₂ ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset,
      ∀ pt, pt ∈ B Q₁ → pt ∈ B Q₂ → Q₁ = Q₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ pt h₁ h₂
    obtain ⟨q₁, -, rfl, -⟩ := hinr Q₁ hQ₁
    obtain ⟨q₂, -, rfl, -⟩ := hinr Q₂ hQ₂
    rcases pt with x | u
    · exact absurd h₁ (by simp [B, OverPlσ3])
    · rw [over_inr_unique hfK' hf0K' τ' u q₁ q₂ h₁ h₂]
  unfold ptsRedσ3
  simp only [natDegree_mapRingHom, hn]
  exact b3_sum_partition _ _ _ _ hfin hcov hdisj

end RKInf

section Place3

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] {W W' : Type} [Inhabited W] [Inhabited W']

/-- `OverPlσ3` at an affine point is D-D3's `OverPlσ`. -/
lemma overPlσ3_inl_iff {L T : Type} [Field L] [Field T] [DecidableEq L] [CharZero L] (τ : L →+* T)
    (C' : Curve L) [Fact (Irreducible C'.toPolyK)] (f' : Poly L) (Q : Risch.GC.K.Place C') (x : T × T) :
    OverPlσ3 τ C' f' Q (.inl x) ↔ Risch.G5.K.OverPlσ τ C' f' Q (some x) := by
  rcases Q with q | q <;> rcases x with ⟨ξ, η⟩
  · exact Iff.rfl
  · simp [OverPlσ3, Risch.G5.K.OverPlσ]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **Per place (finite and infinite), K1:** every `Q'` over `Q` has index 1, and `Q`'s reduction is
the sum of the reductions of the `Q'` above it. -/
theorem rk_place3 (hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')
    (S : Risch.AlgC.IrrCertSystem K W) (Fs : FactorSystem K)
    (S' : Risch.AlgC.IrrCertSystem K' W') (Fs' : FactorSystem K')
    (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]
    (f : PQ) (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
    (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (Q : Risch.GC.K.Place (C.baseChange K)) :
    (∀ Q' e', LiesOverK ι (C.baseChange K) (C.baseChange K') Q' Q e' → e' = 1) ∧
      ptsRedσ3 σ (C.baseChange K) (mapP f) Q =
        ∑ Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') Q).toFinset,
          ptsRedσ3 σ' (C.baseChange K') (mapP f) Q' := by
  classical
  obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι (C.baseChange K) (C.baseChange K') (rk_hC ι C)
  have hF : RelMapK ι (C.baseChange K) (C.baseChange K') ιF := ⟨hx, hy, hc⟩
  have hFmem : ∀ Q', Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') Q).toFinset ↔
      ∃ e', 1 ≤ e' ∧ ∀ z, Risch.GC.K.Place.val (C.baseChange K') Q' (ιF z) = Risch.GC.K.Place.val (C.baseChange K) Q z ^ e' := by
    intro Q'
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e', he', ιF', hF', hv⟩
      obtain rfl := relMapK_unique hF' hF
      exact ⟨e', he', hv⟩
    · rintro ⟨e', he', hv⟩
      exact ⟨e', he', ιF, hF, hv⟩
  -- the ℚ-place under `Q`
  obtain ⟨P, e, he, hPv⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) Q
  have hlo : LiesOver C K Q P e := ⟨he, hPv⟩
  -- index 1 over ℚ for `K'`
  have hone' : ∀ Q₁ e₁, LiesOver C K' Q₁ P e₁ → e₁ = 1 := by
    rcases P with v | w0
    · exact (b3_fin_sets3 hK' S' Fs' C h f hf σ' v).1
    · exact (b3_inf3 C hK' h f hf σ' w0).1
  have hidx : ∀ Q' e', 1 ≤ e' →
      (∀ z, Risch.GC.K.Place.val (C.baseChange K') Q' (ιF z) = Risch.GC.K.Place.val (C.baseChange K) Q z ^ e') → e' = 1 :=
    fun Q' e' he' hv => by
      have := hone' Q' _ (rk_trans ιF hF hlo he' hv)
      exact Nat.eq_one_of_mul_eq_one_left this
  refine ⟨fun Q' e' ⟨he', ιF', hF', hv⟩ => ?_, ?_⟩
  · obtain rfl := relMapK_unique hF' hF
    exact hidx Q' e' he' hv
  rcases Q with v₁ | w₁
  swap
  · exact rk_inf3 ι C hK' h f hf σ σ' hσ w₁
  -- a finite place: `P` is finite
  obtain ⟨v, rfl⟩ | ⟨w0, rfl⟩ : (∃ v, P = .inl v) ∨ (∃ w0, P = .inr w0) := by
    rcases P with v | w
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨w, rfl⟩]
  swap
  · exact absurd hlo (b3_inl_not_over_inr C v₁ w0 e)
  obtain ⟨-, hfinQ, hcovK, hdisjK⟩ := b3_fin_sets3 hK S Fs C h f hf σ v
  obtain ⟨-, -, hcovK', hdisjK'⟩ := b3_fin_sets3 hK' S' Fs' C h f hf σ' v
  have hFK : ∀ Q₁, Q₁ ∈ (finite_liesOver C K (.inl v)).toFinset ↔ ∃ e, LiesOver C K Q₁ (.inl v) e :=
    fun Q₁ => by rw [Set.Finite.mem_toFinset]; rfl
  have hFK' : ∀ Q₁, Q₁ ∈ (finite_liesOver C K' (.inl v)).toFinset ↔
      ∃ e, LiesOver C K' Q₁ (.inl v) e :=
    fun Q₁ => by rw [Set.Finite.mem_toFinset]; rfl
  have hQin : (.inl v₁ : Risch.GC.K.Place (C.baseChange K)) ∈ (finite_liesOver C K (.inl v)).toFinset :=
    (hFK _).2 ⟨e, hlo⟩
  have hsubQ : ∀ pt, Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) (.inl v₁) pt →
      OverPl (p := p) C f (.inl v) pt := fun pt hpt => (hcovK pt).2 ⟨_, hQin, hpt⟩
  -- the cover and disjointness on `PtK` (milestone 2's argument)
  have hcovPt : ∀ pt, Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) (.inl v₁) pt ↔
      ∃ Q₂ ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inl v₁)).toFinset,
        Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f) Q₂ pt := by
    intro pt
    constructor
    · intro hpt
      obtain ⟨Q₂, hQ₂, hpt₂⟩ := (hcovK' pt).1 (hsubQ pt hpt)
      obtain ⟨e₂, hlo₂⟩ := (hFK' Q₂).1 hQ₂
      obtain ⟨Q₃, e₃, he₃, hv₃⟩ := exists_place_overK hK' ι (C.baseChange K) (C.baseChange K') (rk_hC ι C) ιF hx hy hc Q₂
      obtain ⟨P₃, e₄, he₄, hP₃⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C)
        (bcMap_y K C) Q₃
      have hlo₃ : LiesOver C K Q₃ P₃ e₄ := ⟨he₄, hP₃⟩
      have hlo₂' := rk_trans ιF hF hlo₃ he₃ hv₃
      obtain ⟨rfl, -⟩ := liesOver_unique hlo₂' hlo₂
      have hpt₃ := rk_incl ιF hF hσ f he₃ hv₃ pt hpt₂
      have hQ₃ : Q₃ = .inl v₁ := hdisjK Q₃ ((hFK Q₃).2 ⟨e₄, hlo₃⟩) _ hQin pt hpt₃ hpt
      subst hQ₃
      exact ⟨Q₂, (hFmem Q₂).2 ⟨e₃, he₃, hv₃⟩, hpt₂⟩
    · rintro ⟨Q₂, hQ₂, hpt₂⟩
      obtain ⟨e₂, he₂, hv₂⟩ := (hFmem Q₂).1 hQ₂
      exact rk_incl ιF hF hσ f he₂ hv₂ pt hpt₂
  have hdisjPt : ∀ Q₂ ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inl v₁)).toFinset,
      ∀ Q₂' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inl v₁)).toFinset, ∀ pt,
      Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f) Q₂ pt →
      Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f) Q₂' pt → Q₂ = Q₂' := by
    intro Q₂ hQ₂ Q₂' hQ₂' pt h₂ h₂'
    obtain ⟨e₂, he₂, hv₂⟩ := (hFmem Q₂).1 hQ₂
    obtain ⟨e₂', he₂', hv₂'⟩ := (hFmem Q₂').1 hQ₂'
    exact hdisjK' Q₂ ((hFK' Q₂).2 ⟨_, rk_trans ιF hF hlo he₂ hv₂⟩) Q₂'
      ((hFK' Q₂').2 ⟨_, rk_trans ιF hF hlo he₂' hv₂'⟩) pt h₂ h₂'
  -- no point at infinity lies over a finite place
  have hnoinr : ∀ Q₂ ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inl v₁)).toFinset,
      ∀ u, ¬ OverPlσ3 (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f) Q₂ (.inr u) := by
    intro Q₂ hQ₂ u hu
    obtain ⟨e₂, he₂, hv₂⟩ := (hFmem Q₂).1 hQ₂
    rcases Q₂ with q | q
    · simp [OverPlσ3] at hu
    · exact rk_not_inr_inl ιF hF hv₂
  -- transport to `PtK3`
  have hfin3 : {pt : PtK3 (PadicAlgCl p) |
      OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) (.inl v₁) pt}.Finite := by
    have hA : {x : PadicAlgCl p × PadicAlgCl p |
        Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) (.inl v₁) (some x)}.Finite :=
      (hfinQ.subset fun pt hpt => hsubQ pt hpt).preimage (Option.some_injective _).injOn
    refine (hA.image Sum.inl).subset fun pt hpt => ?_
    rcases pt with x | u
    · exact ⟨x, (overPlσ3_inl_iff (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) (.inl v₁) x).1 hpt, rfl⟩
    · exact absurd hpt (by simp [OverPlσ3])
  unfold ptsRedσ3
  simp only [natDegree_mapRingHom, show (C.baseChange K').n = (C.baseChange K).n from rfl]
  refine b3_sum_partition _ _ _ _ hfin3 (fun pt => ?_) (fun Q₂ hQ₂ Q₂' hQ₂' pt h₂ h₂' => ?_)
  · rcases pt with x | u
    · simp only [Set.mem_ofPred_eq, overPlσ3_inl_iff]
      exact hcovPt (some x)
    · constructor
      · intro hpt; exact absurd hpt (by simp [OverPlσ3])
      · rintro ⟨Q₂, hQ₂, hpt⟩; exact absurd hpt (hnoinr Q₂ hQ₂ u)
  · rcases pt with x | u
    · exact hdisjPt Q₂ hQ₂ Q₂' hQ₂' (some x) ((overPlσ3_inl_iff _ _ _ _ x).1 h₂)
        ((overPlσ3_inl_iff _ _ _ _ x).1 h₂')
    · exact absurd h₂ (hnoinr Q₂ hQ₂ u)

/-- **The key identity one level up, K1.** -/
theorem rk_redDivσ3 (hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')
    (S : Risch.AlgC.IrrCertSystem K W) (Fs : FactorSystem K)
    (S' : Risch.AlgC.IrrCertSystem K' W') (Fs' : FactorSystem K')
    (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]
    (f : PQ) (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
    (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ) (D : Risch.GC.K.Divisor (C.baseChange K)) :
    redDivσ3 σ' (C.baseChange K') (mapP f) (divBCK ι (C.baseChange K) (C.baseChange K') D) =
      redDivσ3 σ (C.baseChange K) (mapP f) D := by
  classical
  have hpl := rk_place3 hK hK' S Fs S' Fs' ι C h f hf σ σ' hσ
  set F : Risch.GC.K.Place (C.baseChange K) → Finset (Risch.GC.K.Place (C.baseChange K')) :=
    fun Q => (finite_liesOverK ι (C.baseChange K) (C.baseChange K') Q).toFinset with hF
  have hFmem : ∀ Q Q', Q' ∈ F Q ↔ ∃ e, LiesOverK ι (C.baseChange K) (C.baseChange K') Q' Q e := fun Q Q' => by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hsub : (divBCK ι (C.baseChange K) (C.baseChange K') D).support ⊆ D.support.biUnion F := by
    intro Q' hQ'
    rw [Finsupp.mem_support_iff, divBCK, Finsupp.onFinset_apply] at hQ'
    by_cases hex : ∃ Q e, LiesOverK ι (C.baseChange K) (C.baseChange K') Q' Q e
    · obtain ⟨Q, e, hlo⟩ := hex
      rw [divBCFunK_eq ι (C.baseChange K) (C.baseChange K') D hlo] at hQ'
      exact Finset.mem_biUnion.2 ⟨Q, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hQ'),
        (hFmem Q Q').2 ⟨e, hlo⟩⟩
    · exfalso; apply hQ'
      unfold divBCFunK
      rw [dite_eq_right_of_eq_false (eq_false hex)]
  have hdisj : (D.support : Set (Risch.GC.K.Place (C.baseChange K))).PairwiseDisjoint F := by
    intro Q₁ _ Q₂ _ hne
    refine Finset.disjoint_left.2 fun Q' h₁ h₂ => hne ?_
    obtain ⟨e₁, hlo₁⟩ := (hFmem Q₁ Q').1 h₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem Q₂ Q').1 h₂
    exact (liesOverK_unique hlo₁ hlo₂).1
  unfold redDivσ3
  rw [Finsupp.sum_of_support_subset _ hsub
    (fun v m => m • ptsRedσ3 σ' (C.baseChange K') (mapP f) v) (fun _ _ => zero_smul _ _),
    Finset.sum_biUnion hdisj]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun Q _ => ?_
  show _ = D Q • ptsRedσ3 σ (C.baseChange K) (mapP f) Q
  rw [(hpl Q).2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨e, hlo⟩ := (hFmem Q Q').1 hQ'
  rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι (C.baseChange K) (C.baseChange K') D hlo, (hpl Q).1 Q' e hlo, Nat.cast_one,
    one_mul]

end Place3

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1 IsDedekindDomain Risch.NumField
open Risch.AlgC.M3
/-- **M3-K1-redEq_baseChangeK (`redEq_baseChangeK`; source: M2-S7Kb [new; D1, sweep: part A's B3 one level up, so A3's 'superM1' is inherited]).** Generated K1 text (ADR 0060 part 2). -/
theorem redEq_baseChangeK3 (P P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible P'.poly)] (ι : NF P →+* NF P') (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : kumSqf C = true) [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P')).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : NF P →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (D : Risch.GC.K.Divisor (C.baseChange (NF P))) (N : ℕ)
    (hred : Risch.AlgC.M3.LinEqK3 (C.baseChange (NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.AlgC.M3.redDivσ3 σ (C.baseChange (NF P)) (CPolynomial.mapRingHom (Rat.castHom _) f) D) 0) :
    Risch.AlgC.M3.LinEqK3 (C.baseChange (NF P')).n
      (Risch.G5.K.redPolyσ σ' (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.AlgC.M3.redDivσ3 σ' (C.baseChange (NF P')) (CPolynomial.mapRingHom (Rat.castHom _) f)
        (divBCK ι (C.baseChange (NF P)) (C.baseChange (NF P')) D)) 0 := by
  have hkey := Risch.AlgC.M3.rk_redDivσ3 Risch.NumField.NF.isAlgebraic Risch.NumField.NF.isAlgebraic
    (W := Unit) (W' := Unit) (Risch.AlgC.F2.irrCertNF P) (Risch.AlgC.F2.factorSystemNF P)
    (Risch.AlgC.F2.irrCertNF P') (Risch.AlgC.F2.factorSystemNF P') ι C h f hf σ σ' hσ D
  rw [show CPolynomial.mapRingHom (Rat.castHom (NF P')) f = mapP f from rfl, hkey,
    b3_redPolyσ_mapP]
  rw [show CPolynomial.mapRingHom (Rat.castHom (NF P)) f = mapP f from rfl,
    b3_redPolyσ_mapP] at hred
  exact hred
end Risch.AlgC.M2
end

