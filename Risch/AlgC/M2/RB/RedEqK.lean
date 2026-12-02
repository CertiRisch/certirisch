import Risch.AlgC.M2.B3
import Risch.AlgC.M2.RB.PlaceOverK

/-!
# ADR 0058 part B, B5: M2-S7Kb `redEq_baseChangeK` (part A's B3 one level up)

For a `superM1` curve `C` over ℚ and `ι : K →+* K'`, the base changes `C_K`, `C_{K'}` and degree-1
primes with `σ' ∘ ι = σ`. No new witnesses: part A's B3 (`b3_fin_sets`, `b3_inf`) is used **twice**, for
`K` and for `K'`, over the same ℚ-place `P`:

* `rk_hcomp`: `ιF ∘ bcMap_K = bcMap_{K'}` (both fix `x`, `y`);
* `rk_trans`: `Q'` over `Q` (index `e'`) and `Q` over `P` (index `e`) give `Q'` over `P` (index `e·e'`);
* `rk_incl`: the points over `Q'` are points over `Q` (an element of `Q`'s prime maps into `Q'`'s);
* `rk_place`: every `Q'` over `Q` has index 1 (part A: `e·e' = 1` over ℚ), and the points over `Q`
  are the disjoint union of those over the `Q'` above it (part A's cover over `K'`, then
  `pt_place_unique` over `K`). At infinity: one place on each curve;
* `rk_redDivσ`: so `redDivσ σ' (divBCK D) = redDivσ σ D`; **M2-S7Kb** follows (`redPolyσ` of both is
  ℚ's `redPoly`).
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1 IsDedekindDomain Risch.NumField

set_option linter.unusedSectionVars false

section RK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]

lemma rk_mapRingHom_comp :
    (CPolynomial.mapRingHom ι).comp (CPolynomial.mapRingHom (Rat.castHom K)) =
      CPolynomial.mapRingHom (Rat.castHom K') := by
  refine RingHom.ext fun a => CPolynomial.toPoly_injective ?_
  rw [RingHom.comp_apply, CPolynomial.toPoly_mapRingHom, CPolynomial.toPoly_mapRingHom,
    CPolynomial.toPoly_mapRingHom, Polynomial.map_map, RingHom.ext_rat (ι.comp (Rat.castHom K))]

lemma rk_hC : (C.baseChange K').n = (C.baseChange K).n ∧
    (C.baseChange K').low = (C.baseChange K).low.map (CPolynomial.mapRingHom ι) := by
  refine ⟨rfl, ?_⟩
  simp only [Curve.baseChange, List.map_map]
  congr 1
  exact (congrArg DFunLike.coe (rk_mapRingHom_comp ι)).symm

lemma rk_mapP (f : PQ) : CPolynomial.mapRingHom ι (mapP (K := K) f) = mapP (K := K') f :=
  RingHom.congr_fun (rk_mapRingHom_comp ι) f

variable {ι C}
variable (ιF : FF (C.baseChange K) →+* FF (C.baseChange K'))
  (hF : RelMapK ι (C.baseChange K) (C.baseChange K') ιF)

include hF in
lemma rk_hcomp : ιF.comp (bcMap K C) = bcMap K' C :=
  bcMap_unique K' C _ (by rw [RingHom.comp_apply, bcMap_x, hF.1])
    (by rw [RingHom.comp_apply, bcMap_y, hF.2.1])

include hF in
lemma rk_trans {Q' : Risch.GC.K.Place (C.baseChange K')} {Q : Risch.GC.K.Place (C.baseChange K)}
    {P : Place C} {e e' : ℕ} (hlo : LiesOver C K Q P e) (he' : 1 ≤ e')
    (hv : ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val _ Q z ^ e') :
    LiesOver C K' Q' P (e * e') := by
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hlo.1; omega) (by omega)),
    fun z => ?_⟩
  rw [← rk_hcomp ιF hF, RingHom.comp_apply, hv, hlo.2, pow_mul]

include hF in
/-- `x` separates finite and infinite places: a finite `Q'` is over no infinite `Q`. -/
lemma rk_not_inl_inr {v' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K'))}
    {w : Risch.GC.K.InfPlace (C.baseChange K)} {e' : ℕ} (he' : 1 ≤ e')
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inl v') (ιF z) = Risch.GC.K.Place.val _ (.inr w) z ^ e') :
    False := by
  have h1 := hv (xF _)
  rw [hF.1] at h1
  have hl := val_xF_le_oneK _ v'
  have hr := one_lt_pow₀ (one_lt_val_xFK _ w) (show e' ≠ 0 by omega)
  rw [h1] at hl
  exact absurd hl (not_le.2 hr)

include hF in
/-- An infinite `Q'` is over no finite `Q`. -/
lemma rk_not_inr_inl {w' : Risch.GC.K.InfPlace (C.baseChange K')}
    {v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {e' : ℕ}
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inr w') (ιF z) = Risch.GC.K.Place.val _ (.inl v) z ^ e') :
    False := by
  have h1 := hv (xF _)
  rw [hF.1] at h1
  have hl := one_lt_val_xFK _ w'
  have hr := pow_le_one' (val_xF_le_oneK _ v) e'
  rw [h1] at hl
  exact absurd hl (not_lt.2 hr)

include hF in
lemma rk_polyMap (q : K[X]) :
    ιF (algebraMap (RatFunc K) (FF (C.baseChange K)) (algebraMap K[X] (RatFunc K) q)) =
      algebraMap (RatFunc K') (FF (C.baseChange K')) (algebraMap K'[X] (RatFunc K') (q.map ι)) := by
  have : (ιF.comp ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (algebraMap K[X] (RatFunc K)))) =
      ((algebraMap (RatFunc K') (FF (C.baseChange K'))).comp (algebraMap K'[X] (RatFunc K'))).comp
        (Polynomial.mapRingHom ι) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have h1 := hF.2.2 a
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        show algebraMap K[X] (FF (C.baseChange K)) (Polynomial.C a) = algebraMap K _ a from
          (IsScalarTower.algebraMap_apply K K[X] _ a).symm,
        show algebraMap K'[X] (FF (C.baseChange K')) (Polynomial.C (ι a)) = algebraMap K' _ (ι a) from
          (IsScalarTower.algebraMap_apply K' K'[X] _ (ι a)).symm]
      exact h1
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        RatFunc.algebraMap_X]
      exact hF.1
  exact RingHom.congr_fun this q

variable {p : ℕ} [Fact p.Prime] {σ : K →+* ℚ_[p]} {σ' : K' →+* ℚ_[p]}

lemma rk_emb (hσ : σ'.comp ι = σ) :
    (Risch.G5.K.embσ σ').comp ι = Risch.G5.K.embσ σ := by
  unfold Risch.G5.K.embσ
  rw [RingHom.comp_assoc, hσ]

include hF in
/-- **The points over `Q'` are points over `Q`.** -/
lemma rk_incl (hσ : σ'.comp ι = σ) (f : PQ) {Q' : Risch.GC.K.Place (C.baseChange K')}
    {Q : Risch.GC.K.Place (C.baseChange K)} {e' : ℕ} (he' : 1 ≤ e')
    (hv : ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val _ Q z ^ e')
    (pt : G5.PtK (PadicAlgCl p))
    (h : Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f) Q' pt) :
    Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q pt := by
  have hemb := rk_emb (ι := ι) hσ
  rcases Q' with v' | w' <;> rcases Q with v | w
  · rcases pt with _ | ⟨ξ, η⟩
    · exact h.elim
    obtain ⟨hc, hz⟩ := h
    refine ⟨?_, fun z b hb hvz => ?_⟩
    · refine (show η ^ (C.baseChange K').n = _ from hc).trans ?_
      rw [← rk_mapP ι f, CPolynomial.toPoly_mapRingHom, Polynomial.eval₂_map, hemb]
    · have hb' : Risch.G5.K.InRK (C.baseChange K') (ιF z) (fun k => (b k).map ι) := by
        rw [hb, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, rk_polyMap ιF hF, hF.2.1]
      have hlt : Risch.GC.K.Place.val _ (.inl v') (ιF z) < 1 := by
        rw [hv]; exact pow_lt_one₀ zero_le hvz (by omega)
      have := hz _ _ hb' hlt
      unfold Risch.G5.K.evKσ at this ⊢
      simp only [Polynomial.eval₂_map, hemb] at this
      exact this
  · exact (rk_not_inl_inr ιF hF he' hv).elim
  · exact (rk_not_inr_inl ιF hF hv).elim
  · rcases pt with _ | ⟨ξ, η⟩
    · trivial
    · exact h.elim

end RK

section Place

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] {W W' : Type} [Inhabited W] [Inhabited W']

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **Per place (finite and infinite):** every `Q'` over `Q` has index 1, and `Q`'s reduction is the sum
of the reductions of the `Q'` above it. -/
theorem rk_place (hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')
    (S : Risch.AlgC.IrrCertSystem K W) (Fs : FactorSystem K)
    (S' : Risch.AlgC.IrrCertSystem K' W') (Fs' : FactorSystem K')
    (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]
    (f : PQ) (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
    (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (Q : Risch.GC.K.Place (C.baseChange K)) :
    (∀ Q' e', LiesOverK ι (C.baseChange K) (C.baseChange K') Q' Q e' → e' = 1) ∧
      Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) Q =
        ∑ Q' ∈ (finite_liesOverK ι (C.baseChange K) (C.baseChange K') Q).toFinset,
          Risch.G5.K.ptsRedσ σ' (C.baseChange K') (mapP f) Q' := by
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
  -- index 1 over ℚ for `K'` (part A)
  have hone' : ∀ Q₁ e₁, LiesOver C K' Q₁ P e₁ → e₁ = 1 := by
    rcases P with v | w0
    · exact (b3_fin_sets hK' S' Fs' C h f hf σ' v).1
    · exact (b3_inf hK' C h f hf σ' w0).1
  have hidx : ∀ Q' e', 1 ≤ e' →
      (∀ z, Risch.GC.K.Place.val (C.baseChange K') Q' (ιF z) = Risch.GC.K.Place.val (C.baseChange K) Q z ^ e') → e' = 1 :=
    fun Q' e' he' hv => by
      have := hone' Q' _ (rk_trans ιF hF hlo he' hv)
      exact Nat.eq_one_of_mul_eq_one_left this
  refine ⟨fun Q' e' ⟨he', ιF', hF', hv⟩ => ?_, ?_⟩
  · obtain rfl := relMapK_unique hF' hF
    exact hidx Q' e' he' hv
  -- the points
  obtain ⟨f0, hf0, hsq⟩ := M1.squarefree_of_superM1 h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  obtain ⟨v₁, rfl⟩ | ⟨w₁, rfl⟩ : (∃ v₁, Q = .inl v₁) ∨ (∃ w₁, Q = .inr w₁) := by
    rcases Q with v | w
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨w, rfl⟩]
  · -- a finite place: `P` is finite
    obtain ⟨v, rfl⟩ | ⟨w0, rfl⟩ : (∃ v, P = .inl v) ∨ (∃ w0, P = .inr w0) := by
      rcases P with v | w
      exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨w, rfl⟩]
    swap
    · exact absurd hlo (b3_inl_not_over_inr C v₁ w0 e)
    obtain ⟨-, hfinQ, hcovK, hdisjK⟩ := b3_fin_sets hK S Fs C h f0 hf σ v
    obtain ⟨-, -, hcovK', hdisjK'⟩ := b3_fin_sets hK' S' Fs' C h f0 hf σ' v
    have hFK : ∀ Q₁, Q₁ ∈ (finite_liesOver C K (.inl v)).toFinset ↔ ∃ e, LiesOver C K Q₁ (.inl v) e :=
      fun Q₁ => by rw [Set.Finite.mem_toFinset]; rfl
    have hFK' : ∀ Q₁, Q₁ ∈ (finite_liesOver C K' (.inl v)).toFinset ↔
        ∃ e, LiesOver C K' Q₁ (.inl v) e :=
      fun Q₁ => by rw [Set.Finite.mem_toFinset]; rfl
    have hQin : (.inl v₁ : Risch.GC.K.Place (C.baseChange K)) ∈ (finite_liesOver C K (.inl v)).toFinset :=
      (hFK _).2 ⟨e, hlo⟩
    have hsubQ : ∀ pt, Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f0) (.inl v₁) pt →
        OverPl (p := p) C f0 (.inl v) pt := fun pt hpt => (hcovK pt).2 ⟨_, hQin, hpt⟩
    unfold Risch.G5.K.ptsRedσ
    refine b3_sum_partition _ _ _ _ ((hfinQ.subset fun pt hpt => hsubQ pt hpt)) (fun pt => ?_) ?_
    · simp only [Set.mem_ofPred_eq]
      constructor
      · intro hpt
        obtain ⟨Q₂, hQ₂, hpt₂⟩ := (hcovK' pt).1 (hsubQ pt hpt)
        obtain ⟨e₂, hlo₂⟩ := (hFK' Q₂).1 hQ₂
        -- the `K`-place under `Q₂`
        obtain ⟨Q₃, e₃, he₃, hv₃⟩ := exists_place_overK hK' ι (C.baseChange K) (C.baseChange K') (rk_hC ι C) ιF hx hy hc Q₂
        obtain ⟨P₃, e₄, he₄, hP₃⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C)
          (bcMap_y K C) Q₃
        have hlo₃ : LiesOver C K Q₃ P₃ e₄ := ⟨he₄, hP₃⟩
        have hlo₂' := rk_trans ιF hF hlo₃ he₃ hv₃
        obtain ⟨rfl, -⟩ := liesOver_unique hlo₂' hlo₂
        have hpt₃ := rk_incl ιF hF hσ f0 he₃ hv₃ pt hpt₂
        have hQ₃ : Q₃ = .inl v₁ := hdisjK Q₃ ((hFK Q₃).2 ⟨e₄, hlo₃⟩) _ hQin pt hpt₃ hpt
        subst hQ₃
        exact ⟨Q₂, (hFmem Q₂).2 ⟨e₃, he₃, hv₃⟩, hpt₂⟩
      · rintro ⟨Q₂, hQ₂, hpt₂⟩
        obtain ⟨e₂, he₂, hv₂⟩ := (hFmem Q₂).1 hQ₂
        exact rk_incl ιF hF hσ f0 he₂ hv₂ pt hpt₂
    · intro Q₂ hQ₂ Q₂' hQ₂' pt h₂ h₂'
      obtain ⟨e₂, he₂, hv₂⟩ := (hFmem Q₂).1 hQ₂
      obtain ⟨e₂', he₂', hv₂'⟩ := (hFmem Q₂').1 hQ₂'
      exact hdisjK' Q₂ ((hFK' Q₂).2 ⟨_, rk_trans ιF hF hlo he₂ hv₂⟩) Q₂'
        ((hFK' Q₂').2 ⟨_, rk_trans ιF hF hlo he₂' hv₂'⟩) pt h₂ h₂'
  · -- the infinite place: one on each curve
    obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
    obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
    obtain ⟨gwK', hgwK'⟩ := lb_goodW K' gw hgw
    have hgcd := b3_gcd h hf
    have hgcdK : Nat.gcd (C.baseChange K).n (mapP (K := K) f0).natDegree = 1 := by
      rw [Risch.AlgC.M2.natDegree_mapRingHom]; exact hgcd
    have hgcdK' : Nat.gcd (C.baseChange K').n (mapP (K := K') f0).natDegree = 1 := by
      rw [Risch.AlgC.M2.natDegree_mapRingHom]; exact hgcd
    have huK := Risch.G5.K.infPlace_uniqueK (C.baseChange K) (mapP f0) (cb_superF_bc K C hf) hgcdK gwK hgwK
    have huK' := Risch.G5.K.infPlace_uniqueK (C.baseChange K') (mapP f0) (cb_superF_bc K' C hf) hgcdK' gwK' hgwK'
    obtain ⟨wK'⟩ := Risch.G5.K.exists_infPlace'K (C.baseChange K')
    have hF1 : (finite_liesOverK ι (C.baseChange K) (C.baseChange K') (.inr w₁)).toFinset = {.inr wK'} := by
      ext Q₂
      rw [hFmem, Finset.mem_singleton]
      constructor
      · rintro ⟨e₂, he₂, hv₂⟩
        rcases Q₂ with v₂ | w₂
        · exact (rk_not_inl_inr ιF hF he₂ hv₂).elim
        · rw [huK' w₂ wK']
      · rintro rfl
        obtain ⟨Q₃, e₃, he₃, hv₃⟩ := exists_place_overK hK' ι (C.baseChange K) (C.baseChange K') (rk_hC ι C) ιF hx hy hc (.inr wK')
        rcases Q₃ with v₃ | w₃
        · exact (rk_not_inr_inl ιF hF hv₃).elim
        · rw [huK w₃ w₁] at hv₃
          exact ⟨e₃, he₃, hv₃⟩
    rw [hF1, Finset.sum_singleton]
    have hs : {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f0) (.inr w₁) pt} =
        {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ') (C.baseChange K') (mapP f0) (.inr wK') pt} := by
      ext pt
      rcases pt with _ | ⟨ξ, η⟩ <;> exact Iff.rfl
    unfold Risch.G5.K.ptsRedσ
    exact b3_fsum_congr hs _

/-- **The key identity one level up.** The reduction of `divBCK D` through `σ'` is the reduction of
`D` through `σ`. -/
theorem rk_redDivσ (hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')
    (S : Risch.AlgC.IrrCertSystem K W) (Fs : FactorSystem K)
    (S' : Risch.AlgC.IrrCertSystem K' W') (Fs' : FactorSystem K')
    (ι : K →+* K') (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] [Fact (Irreducible (C.baseChange K').toPolyK)]
    (f : PQ) (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
    (σ' : K' →+* ℚ_[p]) (hσ : σ'.comp ι = σ) (D : Risch.GC.K.Divisor (C.baseChange K)) :
    Risch.G5.K.redDivσ σ' (C.baseChange K') (mapP f)
        (divBCK ι (C.baseChange K) (C.baseChange K') D) =
      Risch.G5.K.redDivσ σ (C.baseChange K) (mapP f) D := by
  classical
  have hpl := rk_place hK hK' S Fs S' Fs' ι C h f hf σ σ' hσ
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
  unfold Risch.G5.K.redDivσ
  rw [Finsupp.sum_of_support_subset _ hsub
    (fun v m => m • Risch.G5.K.ptsRedσ σ' (C.baseChange K') (mapP f) v) (fun _ _ => zero_smul _ _),
    Finset.sum_biUnion hdisj]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun Q _ => ?_
  show _ = D Q • Risch.G5.K.ptsRedσ σ (C.baseChange K) (mapP f) Q
  rw [(hpl Q).2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨e, hlo⟩ := (hFmem Q Q').1 hQ'
  rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι (C.baseChange K) (C.baseChange K') D hlo, (hpl Q).1 Q' e hlo, Nat.cast_one,
    one_mul]

end Place

/-- **M2-S7Kb (new; D1, sweep: part A's B3 one level up, so A3's `superM1` is inherited).** The
reduction of a `Kᵢ`-divisor's base change to the compositum `K'` is its reduction, at compatible
degree-1 primes (`σ' ∘ ι = σ`): so `ordRedK`'s `N` over `Kᵢ` gives `hred` for TD-S over `K'`. On
`superM1` curves only (A3's counterexample: `y² = x²(x + 2)`, `K = ℚ(√2)`, `p = 7`). -/
theorem redEq_baseChangeK (P P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible P'.poly)] (ι : NF P →+* NF P') (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P')).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : NF P →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (D : Risch.GC.K.Divisor (C.baseChange (NF P))) (N : ℕ)
    (hred : LinEqK (C.baseChange (NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (NF P)) (CPolynomial.mapRingHom (Rat.castHom _) f) D) 0) :
    LinEqK (C.baseChange (NF P')).n
      (Risch.G5.K.redPolyσ σ' (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ' (C.baseChange (NF P')) (CPolynomial.mapRingHom (Rat.castHom _) f)
        (divBCK ι (C.baseChange (NF P)) (C.baseChange (NF P')) D)) 0 := by
  have hkey := rk_redDivσ Risch.NumField.NF.isAlgebraic Risch.NumField.NF.isAlgebraic
    (W := Unit) (W' := Unit) (Risch.AlgC.F2.irrCertNF P) (Risch.AlgC.F2.factorSystemNF P)
    (Risch.AlgC.F2.irrCertNF P') (Risch.AlgC.F2.factorSystemNF P') ι C h f hf σ σ' hσ D
  rw [show CPolynomial.mapRingHom (Rat.castHom (NF P')) f = mapP f from rfl, hkey,
    b3_redPolyσ_mapP]
  rw [show CPolynomial.mapRingHom (Rat.castHom (NF P)) f = mapP f from rfl,
    b3_redPolyσ_mapP] at hred
  exact hred

end Risch.AlgC.M2
