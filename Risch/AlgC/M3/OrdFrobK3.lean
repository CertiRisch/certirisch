import Risch.AlgC.M3.RedPrinK3
import Risch.AlgC.M3.RiemFrob3
import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M2.RB.OrdKFrob

/-!
# ADR 0060 stage S5b1: `redDivσ3` is Frobenius-stable and algebraic over `𝔽_p` (E-S4 over `K` on K1)

The inputs of `ordFuel3_bound` for `ordRedK_complete3`:
* at affine points `redDivσ3 D (.inl z) = redDivσ D (some z)` (`redDivσ3_inl`: `redPt3` and D-D1's `redPt` agree on
  affine targets, and places at infinity reduce to points at infinity on both models), so milestone 2's
  `redDiv_frob_ofK`/`redDiv_alg_ofK` apply;
* at points at infinity: a witnessed finite place's points are integral (`HintK`), so they reduce to affine points;
  a place at infinity `w` reduces to the roots of `q̄_w`, `q_w ∣ Yᵍ − lc f` (`overInf_iff_minpoly`), and with `lc f`
  an `R`-unit the roots have norm `1`, so `q_w` is `R`-integral and Frobenius permutes the roots of `q̄_w`
  (`ptsRedσ3_inr`, the σ form of S4's `ptsRed3_inr`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Inl

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

local notation "𝕂" => PadicAlgCl p

open Classical in
lemma ptsRedσ3_inl_eq (v : Risch.GC.K.Place C) (z : 𝓀[𝕂] × 𝓀[𝕂]) :
    ptsRedσ3 σ₀ C f v (.inl z) = ptsRedσ σ₀ C f v (some z) := by
  rcases v with v | w
  · set A : Set (𝕂 × 𝕂) := {x | Risch.G5.K.OverPlσ (embσ σ₀) C f (.inl v) (some x)}
    have h3 : {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inl v) P} = Sum.inl '' A := by
      ext P
      rcases P with ⟨ξ, η⟩ | u
      · simp [A, OverPlσ3]
      · simp [OverPlσ3]
    have h2 : {P : Risch.G5.PtK 𝕂 | Risch.G5.K.OverPlσ (embσ σ₀) C f (.inl v) P} = some '' A := by
      ext P
      rcases P with _ | ⟨ξ, η⟩
      · simp [Risch.G5.K.OverPlσ]
      · simp [A]
    by_cases hA : A.Finite
    · have f3 : {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inl v) P}.Finite := by rw [h3]; exact hA.image _
      have f2 : {P : Risch.G5.PtK 𝕂 | Risch.G5.K.OverPlσ (embσ σ₀) C f (.inl v) P}.Finite := by
        rw [h2]; exact hA.image _
      rw [ptsRed_applyσ3 σ₀ C f _ f3, ptsRed_applyσ σ₀ C f _ f2]
      have e3 : f3.toFinset = hA.toFinset.image Sum.inl := by
        ext P; rw [Set.Finite.mem_toFinset, h3, Finset.mem_image]; simp
      have e2 : f2.toFinset = hA.toFinset.image some := by
        ext P; rw [Set.Finite.mem_toFinset, h2, Finset.mem_image]; simp
      rw [e3, e2, Finset.filter_image, Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ (Option.some_injective _)]
      congr 2
      ext x
      simp only [Finset.mem_filter]
      obtain ⟨ξ, η⟩ := x
      simp only [redPt3, Risch.G5.redPt]
      split_ifs <;> simp
    · have n3 : ¬ {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inl v) P}.Finite := by
        rw [h3]; exact fun h => hA (h.of_finite_image Sum.inl_injective.injOn)
      have n2 : ¬ {P : Risch.G5.PtK 𝕂 | Risch.G5.K.OverPlσ (embσ σ₀) C f (.inl v) P}.Finite := by
        rw [h2]; exact fun h => hA (h.of_finite_image (Option.some_injective _).injOn)
      rw [ptsRedσ3, dif_neg n3, ptsRedσ, dif_neg n2]
      rfl
  · rw [Risch.AlgC.M2.ptsRed_inrσ σ₀ C f w, if_neg (Option.some_ne_none z), ptsRedσ3]
    split_ifs with hfin
    · rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun P hP => ?_
      have hP' := hfin.mem_toFinset.1 hP
      rw [Finsupp.single_apply]
      split_ifs with h
      · rcases P with x | u
        · exact absurd hP' (by simp [OverPlσ3])
        · simp [redPt3] at h
      · rfl
    · rfl

/-- **`redDivσ3` at affine points is milestone 2's `redDivσ`.** -/
lemma redDivσ3_inl (D : Risch.GC.K.Divisor C) (z : 𝓀[𝕂] × 𝓀[𝕂]) :
    redDivσ3 σ₀ C f D (.inl z) = redDivσ σ₀ C f D (some z) := by
  classical
  rw [redDiv_applyσ3 σ₀ C f D _ D.support subset_rfl, redDiv_applyσ σ₀ C f D _ D.support subset_rfl]
  exact Finset.sum_congr rfl fun v _ => by rw [ptsRedσ3_inl_eq]

end Inl

section Inr

variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgFr3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

open Classical in
/-- A witnessed finite place's points are integral, so none reduces to a point at infinity. -/
lemma ptsRedσ3_inl_inr (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : Risch.GC.K.PlaceIs C w v.asIdeal)
    (hμi : polyIntK R w.μ = true) (hαi : polyIntK R w.α = true) (u : 𝓀[𝕂]) :
    ptsRedσ3 σ₀ C f (.inl v) (.inr u) = 0 := by
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec (hs.fibs fw hfw)).1 w hw)
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  rw [ptsRedσ3]
  split_ifs with hfin
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun P hP => ?_
    have hP' := hfin.mem_toFinset.1 hP
    rw [Finsupp.single_apply, if_neg]
    rcases P with ⟨ξ, η⟩ | u'
    · have hov : Risch.G5.K.OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)) := hP'
      obtain ⟨θ, hθ, he⟩ := (overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv _).1 hov
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      have h1 := norm_le_one_of_rootσ R hR w.μ hμm hμi θ hθ
      have h2 : ‖ξ‖ ≤ 1 := by rw [he.1]; exact norm_eval₂_le_oneσ R hR w.α hαi θ h1
      simp [redPt3, h2]
    · exact absurd hP' (by simp [OverPlσ3])
  · rfl

open Classical in
/-- **The reduction of the points over a place at infinity over `K`** (S4's `ptsRed3_inr` through `σ₀`). -/
lemma ptsRedσ3_inr (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (hlc : ‖embσ σ₀ (CPolynomial.toPoly f).leadingCoeff‖ = 1) (w : Risch.GC.K.InfPlace C) :
    ∃ q : K[X], QIntσ σ₀ q ∧ ∀ Q : PtK3 𝓀[𝕂],
      ptsRedσ3 σ₀ C f (.inr w) Q = (((redPolyσ σ₀ q).roots.map fun t => (.inr t : PtK3 𝓀[𝕂])).count Q : ℤ) := by
  obtain ⟨q, hqm, hqirr, hqR, hiff⟩ := overInf_iff_minpoly (embσ σ₀) hf w
  set qK := q.map (embσ σ₀) with hqK
  have hqK0 : qK ≠ 0 := (Polynomial.map_ne_zero_iff (embσ σ₀).injective).2 hqirr.ne_zero
  have hmem : ∀ u, u ∈ qK.roots ↔ q.eval₂ (embσ σ₀) u = 0 := fun u => by
    rw [mem_roots hqK0, IsRoot, eval_map]
  obtain ⟨hg, -⟩ := Risch.AlgC.M3.infK_arith hf
  have hunit : ∀ u ∈ qK.roots, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨r, hr⟩ := hqR
    have h1 : (infDatumK1 C.n (CPolynomial.toPoly f)).R.eval₂ (embσ σ₀) u = 0 := by
      rw [hr, eval₂_mul, (hmem u).1 hu, zero_mul]
    change (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree -
      Polynomial.C (CPolynomial.toPoly f).leadingCoeff).eval₂ (embσ σ₀) u = 0 at h1
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h1
    have h2 := congrArg norm h1
    rw [norm_pow, hlc, ← CPolynomial.natDegree_toPoly] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hg.ne').1 h2
  have hint : Risch.JacK.IntPoly qK := by
    have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hqm.map (embσ σ₀))
      IsAlgClosed.card_roots_eq_natDegree
    rw [show qK = _ from hprod.symm]
    exact intPoly_prod_X_sub_C _ fun u hu => (hunit u hu).le
  have hQI : QIntσ σ₀ q := fun i => by
    have := hint i
    rw [hqK, coeff_map, ← embσ_apply, norm_algebraMap'] at this
    exact this
  refine ⟨q, hQI, fun Q => ?_⟩
  set Rr := qK.roots.toFinset
  have hset : {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inr w) P} = ↑(Rr.image (Sum.inr : 𝕂 → PtK3 𝕂)) := by
    ext P
    rw [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
    rcases P with x | u
    · constructor
      · intro h; exact absurd h (by simp [OverPlσ3])
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp)
    · rw [hiff]
      constructor
      · intro h; exact ⟨u, Multiset.mem_toFinset.2 ((hmem u).2 h), rfl⟩
      · rintro ⟨θ, hθ, h⟩
        rw [← Sum.inr_injective h]
        exact (hmem θ).1 (Multiset.mem_toFinset.1 hθ)
  have hfin : {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f (.inr w) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = Rr.image Sum.inr := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hroots : (redPolyσ σ₀ q).roots = qK.roots.map Risch.JacK.rd := by
    rw [show redPolyσ σ₀ q = Risch.JacK.redP qK from rfl,
      Risch.JacK.Unram.redP_eq_finRed (hqm.map _) hint, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
      Multiset.filter_eq_self.2]
    intro θ hθ
    exact (hunit θ hθ).le
  rw [ptsRed_applyσ3 σ₀ C f _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injective _ Sum.inr_injective, hroots, Multiset.map_map, Multiset.count_map]
  congr 1
  have hRv : Rr.val = qK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hqirr.separable.map))]
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  simp only [Function.comp_apply, redPt3]
  exact eq_comm

/-- **E-S4 over `K` on K1: `redDivσ3` is Frobenius-stable.** -/
theorem redDiv_frob_ofK3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (m : Mults)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : Risch.AlgC.M2.HintK R s)
    (D : Risch.GC.K.Divisor C) (hD : ∀ v, D v = Risch.GC.K.wdivFun C s m v) (P : PtK3 𝓀[𝕂]) :
    redDivσ3 σ₀ C f D (frobPt3 R.p P) = redDivσ3 σ₀ C f D P := by
  classical
  have hgw := bezout_of_goodRed5K hp
  rcases P with ⟨ξ, η⟩ | u
  · show redDivσ3 σ₀ C f D (.inl (frobenius _ R.p ξ, frobenius _ R.p η)) = _
    rw [redDivσ3_inl, redDivσ3_inl]
    exact Risch.AlgC.M2.redDiv_frob_ofK R hR C f hf gw hp B mc Bi mci s m hs hint D hD (some (ξ, η))
  · obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpackK R hp
    have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
      rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
    have hlc1 : ‖embσ σ₀ (CPolynomial.toPoly f).leadingCoeff‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hlc'
    rw [redDiv_applyσ3 σ₀ C f D _ D.support subset_rfl, redDiv_applyσ3 σ₀ C f D _ D.support subset_rfl]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    rcases v with v | w
    · have hne : Risch.GC.K.wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact Finsupp.mem_support_iff.1 hv
      have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
        by_contra hno
        push Not at hno
        exact hne (Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)
      obtain ⟨fw, hfw, w, hw, hP⟩ := hex
      obtain ⟨hμi, hαi, -⟩ := hint fw hfw w hw
      show ptsRedσ3 σ₀ C f (.inl v) (.inr (frobenius _ R.p u)) = _
      rw [ptsRedσ3_inl_inr R hR C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi,
        ptsRedσ3_inl_inr R hR C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi]
    · obtain ⟨q, hq, hc⟩ := ptsRedσ3_inr R hR C f hf hlc1 w
      rw [hc, hc]
      exact_mod_cast count_frob3_inr R.p (redPolyσ σ₀ q) (Risch.AlgC.M2.redPoly_frobσ σ₀ q hq) (.inr u)

/-- **The affine support of `redDivσ3 D` is algebraic over `𝔽_p`.** -/
lemma redDiv_alg_ofK3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (m : Mults)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : Risch.AlgC.M2.HintK R s)
    (D : Risch.GC.K.Divisor C) (hD : ∀ v, D v = Risch.GC.K.wdivFun C s m v) (ξ η : 𝓀[𝕂])
    (h : redDivσ3 σ₀ C f D (.inl (ξ, η)) ≠ 0) :
    IsIntegral (ZMod R.p) ξ ∧ IsIntegral (ZMod R.p) η := by
  rw [redDivσ3_inl] at h
  exact Risch.AlgC.M2.redDiv_alg_ofK R hR C f hf gw hgw B mc Bi mci s m hs hint D hD ξ η h

end Inr

end Risch.AlgC.M3
