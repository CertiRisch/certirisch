import Risch.AlgC.M4.P6.RedDegP
import Risch.AlgC.M4.P6.WitPts
import Risch.AlgC.M2.RB.OrdKFrob
import Risch.AlgC.M3.RiemFrob3
import Risch.AlgC.M4.C2

/-!
# ADR 0062 P6 (C, the reduction): `D̄` is Frobenius-stable and algebraic over `𝔽_p`

The remaining inputs of `ordFuelP_bound` for P6-S5.

- `ptsRedσP_witnessed`: the reduction of the points over a witnessed finite place is the multiset
  `{(ᾱ(t), ȳ(t)) : t a root of μ̄}` (milestone 2's `ptsRed_witnessed_ofσ` on P: the points are those of
  `overPlσP_iff_root`, injectively in `θ` since there are `deg μ` of them, `ncard_ptsP_fin`).
- `ptsRedσP_witnessed_inf`: at a place at infinity, through the link, `{.inr ȳ(t) : t a root of μ̄}` for the
  witness on `C.atInf`.
- Frobenius fixes `μ̄`, `ᾱ`, `ȳ` (their coefficients are in `𝔽_p`), so it permutes these multisets
  (`redDivσP_frob`), and their points are algebraic over `𝔽_p` (`redDivσP_alg`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M3 (PtK3 frobPt3)

section Generic

variable {k : Type*} [Field k] (p : ℕ) [ExpChar k p]

open Classical in
/-- Frobenius permutes `{.inr y(t) : t a root of μ}` when it fixes `μ` and `y`. -/
lemma count_frob_inrP [IsAlgClosed k] (μ y : k[X]) (hμ : μ.map (frobenius k p) = μ)
    (hy : y.map (frobenius k p) = y) (Q : PtK3 k) :
    (μ.roots.map fun t => (.inr (y.eval t) : PtK3 k)).count (frobPt3 p Q) =
      (μ.roots.map fun t => (.inr (y.eval t) : PtK3 k)).count Q := by
  have hr : μ.roots.map (frobenius k p) = μ.roots := by
    have := (IsAlgClosed.splits μ).roots_map (frobenius k p)
    rw [hμ] at this
    exact this.symm
  have hc : (fun t => (.inr (y.eval t) : PtK3 k)) ∘ (frobenius k p) =
      frobPt3 p ∘ (fun t => (.inr (y.eval t) : PtK3 k)) := by
    funext t
    simp only [Function.comp, frobPt3, Risch.G5.eval_frob_of_fixed p y hy]
  conv_lhs => rw [← hr, Multiset.map_map, hc, ← Multiset.map_map]
  exact Multiset.count_map_eq_count' _ _ (Risch.AlgC.M3.frobPt3_injective p) Q

end Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgFrP : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

section Witnessed

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The roots of `μ^σ` reduce to the roots of `μ̄`. -/
lemma roots_redPolyσ (μ : Poly K) (hμm : (CPolynomial.toPoly μ).Monic) (hμi : polyIntK R μ = true)
    (hR : R.Realizes σ₀) :
    (redPolyσ σ₀ (CPolynomial.toPoly μ)).roots = ((CPolynomial.toPoly μ).map (embσ σ₀)).roots.map Risch.JacK.rd := by
  have hmK : ((CPolynomial.toPoly μ).map (embσ σ₀)).Monic := hμm.map _
  have hiK : Risch.JacK.IntPoly ((CPolynomial.toPoly μ).map (embσ σ₀)) :=
    intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR μ hμi)
  rw [show redPolyσ σ₀ (CPolynomial.toPoly μ) = Risch.JacK.redP ((CPolynomial.toPoly μ).map (embσ σ₀)) from rfl,
    Risch.JacK.Unram.redP_eq_finRed hmK hiK, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
    Multiset.filter_eq_self.2]
  intro θ hθ
  rw [mem_roots hmK.ne_zero, IsRoot, eval_map] at hθ
  exact norm_le_one_of_rootσ R hR μ hμm hμi θ hθ

include hR in
open Classical in
/-- **The reduction of the points over a witnessed finite place**: `{(ᾱ(t), ȳ(t)) : μ̄(t) = 0}`. -/
lemma ptsRedσP_witnessed
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (hμi : polyIntK R w.μ = true) (hαi : polyIntK R w.α = true) (hyi : polyIntK R (lget w.ys 0) = true)
    (Q : PtK3 𝓀[𝕂]) :
    ptsRedσP σ₀ C (.inl v) Q =
      (((redPolyσ σ₀ (CPolynomial.toPoly w.μ)).roots.map fun t =>
        (.inl ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t,
          (redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t) : PtK3 𝓀[𝕂])).count Q : ℤ) := by
  set μK := (CPolynomial.toPoly w.μ).map (embσ σ₀) with hμKdef
  set Rr := μK.roots.toFinset
  let pt : 𝕂 → PtK3 𝕂 := fun θ =>
    .inl ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ)
  let φ : 𝓀[𝕂] → PtK3 𝓀[𝕂] := fun t =>
    .inl ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t, (redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := fw.π) (w := w)
    ((checkFibre_spec (hs.fibs fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  have hμK : μK ≠ 0 := (Polynomial.map_ne_zero_iff (embσ σ₀).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ Rr ↔ (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map]
  have hset : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inl v) P} = ↑(Rr.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
    rcases P with ⟨ξ, η⟩ | u
    · rw [overPlσP_iff_root (embσ σ₀) C hsm B mc hs.fin fw.π w pc v hv ξ η]
      constructor
      · rintro ⟨θ, hθ, rfl, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
      · rintro ⟨θ, hθ, h⟩
        simp only [pt, Sum.inl.injEq, Prod.mk.injEq] at h
        exact ⟨θ, (hmemR θ).1 hθ, h.1.symm, h.2.symm⟩
    · constructor
      · intro h; exact (show False from h).elim
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp [pt])
  have hfin : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inl v) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = Rr.image pt := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hRv : Rr.val = μK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hμirr.separable.map))]
  have hRcard : Rr.card = w.μ.natDegree := by
    rw [Finset.card_def, hRv, IsAlgClosed.card_roots_eq_natDegree, hμKdef,
      natDegree_map, CPolynomial.natDegree_toPoly]
  have hinj : Set.InjOn pt ↑Rr := by
    refine Finset.card_image_iff.1 ?_
    rw [hRcard, ← Set.ncard_coe_finset, Finset.coe_image, ← Finset.coe_image, ← hset]
    exact ncard_ptsP_fin (embσ σ₀) C hsm hs.fin ((checkFibre_spec (hs.fibs fw hfw)).1 w hw) v hv
  have hθint : ∀ θ ∈ Rr, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_rootσ R hR w.μ hμm hμi θ ((hmemR θ).1 hθ)
  have hred : ∀ θ ∈ Rr, redPtP (pt θ) = φ (Risch.JacK.rd θ) := by
    intro θ hθ
    have h1 := hθint θ hθ
    simp only [pt, φ]
    rw [redPtP_int _ _ (norm_eval₂_le_oneσ R hR w.α hαi θ h1), rd_aevalσ R hR _ hαi θ h1,
      rd_aevalσ R hR _ hyi θ h1]
  rw [ptsRedσP_apply R C _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
    roots_redPolyσ R w.μ hμm hμi hR, Multiset.map_map, Multiset.count_map]
  congr 1
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  rw [Function.comp_apply, hred θ (Multiset.mem_toFinset.2 hθ), eq_comm]

include hR in
open Classical in
/-- **The reduction of the points over a place at infinity**: `{.inr ȳ(t) : μ̄(t) = 0}`, for the witness on
`C.atInf`. -/
lemma ptsRedσP_witnessed_inf (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (w' : PlaceWK K W) (hw' : w' ∈ s.inf.places) (w : InfPlace C)
    (hv : PlaceIs C.atInf w' w.1.asIdeal)
    (hμi : polyIntK R w'.μ = true) (hyi : polyIntK R (lget w'.ys 0) = true) (Q : PtK3 𝓀[𝕂]) :
    ptsRedσP σ₀ C (.inr w) Q =
      (((redPolyσ σ₀ (CPolynomial.toPoly w'.μ)).roots.map fun t =>
        (.inr ((redPolyσ σ₀ (CPolynomial.toPoly (lget w'.ys 0))).eval t) : PtK3 𝓀[𝕂])).count Q : ℤ) := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set μK := (CPolynomial.toPoly w'.μ).map (embσ σ₀) with hμKdef
  set Rr := μK.roots.toFinset
  let pt : 𝕂 → PtK3 𝕂 := fun θ => .inr ((CPolynomial.toPoly (lget w'.ys 0)).eval₂ (embσ σ₀) θ)
  let φ : 𝓀[𝕂] → PtK3 𝓀[𝕂] := fun t => .inr ((redPolyσ σ₀ (CPolynomial.toPoly (lget w'.ys 0))).eval t)
  have hpl := (checkFibre_spec hs.fibInf).1 w' hw'
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w') hpl
  have hμirr : Irreducible (CPolynomial.toPoly w'.μ) := S.sound _ _ pc.μIrr
  have hμm : (CPolynomial.toPoly w'.μ).Monic := monic_of_lc pc.μlc
  have hμK : μK ≠ 0 := (Polynomial.map_ne_zero_iff (embσ σ₀).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ Rr ↔ (CPolynomial.toPoly w'.μ).eval₂ (embσ σ₀) θ = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map]
  have hsmI := smoothProjP_atInf C hC hsq hsm
  have hiff := fun ξ η => overPlσP_iff_root (embσ σ₀) C.atInf hsmI Bi mci hs.inf s.inf.π w' pc w.1 hv ξ η
  have hset : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inr w) P} = ↑(Rr.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
    rcases P with ⟨ξ, η⟩ | u
    · constructor
      · intro h; exact (show False from h).elim
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp [pt])
    · rw [overPlσP_inf_iff_P (embσ σ₀) C hC hsq w u, hiff]
      constructor
      · rintro ⟨θ, hθ, -, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
      · rintro ⟨θ, hθ, h⟩
        simp only [pt, Sum.inr.injEq] at h
        refine ⟨θ, (hmemR θ).1 hθ, ?_, h.symm⟩
        have hpt := (hiff _ _).2 ⟨θ, (hmemR θ).1 hθ, rfl, rfl⟩
        exact (fst_eq_zero_of_inf (embσ σ₀) C hn w _ _ hpt).symm
  have hfin : {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inr w) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = Rr.image pt := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hRv : Rr.val = μK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hμirr.separable.map))]
  have hRcard : Rr.card = w'.μ.natDegree := by
    rw [Finset.card_def, hRv, IsAlgClosed.card_roots_eq_natDegree, hμKdef,
      natDegree_map, CPolynomial.natDegree_toPoly]
  have hinj : Set.InjOn pt ↑Rr := by
    refine Finset.card_image_iff.1 ?_
    rw [hRcard, ← Set.ncard_coe_finset, Finset.coe_image, ← Finset.coe_image, ← hset]
    exact ncard_ptsP_inf (embσ σ₀) C hC hsq hsm hs.inf hpl w hv
  have hθint : ∀ θ ∈ Rr, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_rootσ R hR w'.μ hμm hμi θ ((hmemR θ).1 hθ)
  have hred : ∀ θ ∈ Rr, redPtP (pt θ) = φ (Risch.JacK.rd θ) := by
    intro θ hθ
    simp only [pt, φ]
    rw [redPtP_inr, rd_aevalσ R hR _ hyi θ (hθint θ hθ)]
  rw [ptsRedσP_apply R C _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
    roots_redPolyσ R w'.μ hμm hμi hR, Multiset.map_map, Multiset.count_map]
  congr 1
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  rw [Function.comp_apply, hred θ (Multiset.mem_toFinset.2 hθ), eq_comm]

end Witnessed

section Divisor

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma exists_ptsRedσP_ne (D : Divisor C) (Q : PtK3 𝓀[𝕂]) (h : redDivσP σ₀ C D Q ≠ 0) :
    ∃ v, D v ≠ 0 ∧ ptsRedσP σ₀ C v Q ≠ 0 := by
  classical
  rw [redDivσP_apply R C D Q D.support subset_rfl] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finsupp.mem_support_iff.1 hv, right_ne_zero_of_mul hne⟩

/-- A finite place in `D`'s support is listed. -/
lemma listed_of_ne (s : WSuppK K W) (m : Mults) (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v)
    (v : HeightOneSpectrum (OC C)) (hv : D (.inl v) ≠ 0) :
    ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal := by
  by_contra hno
  push Not at hno
  exact hv (by rw [hD]; exact wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **`D̄` is Frobenius-stable.** -/
theorem redDivσP_frob (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hs : SuppFacts S C B mc Bi mci s) (m : Mults) (hint : HintK R s)
    (hintI : ∀ w ∈ s.inf.places, polyIntK R w.μ = true ∧ polyIntK R (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (Q : PtK3 𝓀[𝕂]) :
    redDivσP σ₀ C D (frobPt3 R.p Q) = redDivσP σ₀ C D Q := by
  classical
  rw [redDivσP_apply R C D _ D.support subset_rfl, redDivσP_apply R C D _ D.support subset_rfl]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  rcases v with v | w
  · obtain ⟨fw, hfw, w, hw, hP⟩ := listed_of_ne C s m D hD v (Finsupp.mem_support_iff.1 hv)
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRedσP_witnessed R hR C hsm B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi,
      ptsRedσP_witnessed R hR C hsm B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi]
    exact_mod_cast Risch.AlgC.M3.count_frob3_inl R.p _ _ _
      (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hμi)) (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hαi))
      (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hyi)) Q
  · obtain ⟨k, hk, hPk⟩ := inf_listed_of C hs w
    obtain ⟨hμi, hyi⟩ := hintI _ (List.getElem_mem hk)
    rw [ptsRedσP_witnessed_inf R hR C hC hsq hsm B mc Bi mci s hs _ (List.getElem_mem hk) w hPk hμi hyi,
      ptsRedσP_witnessed_inf R hR C hC hsq hsm B mc Bi mci s hs _ (List.getElem_mem hk) w hPk hμi hyi]
    exact_mod_cast count_frob_inrP R.p _ _ (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hμi))
      (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hyi)) Q

include hR in
/-- **The affine support of `D̄` is algebraic over `𝔽_p`.** -/
theorem redDivσP_alg (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hs : SuppFacts S C B mc Bi mci s) (m : Mults) (hint : HintK R s)
    (hintI : ∀ w ∈ s.inf.places, polyIntK R w.μ = true ∧ polyIntK R (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (ξ η : 𝓀[𝕂])
    (h : redDivσP σ₀ C D (.inl (ξ, η)) ≠ 0) :
    IsIntegral (ZMod R.p) ξ ∧ IsIntegral (ZMod R.p) η := by
  classical
  obtain ⟨v, hv, hne⟩ := exists_ptsRedσP_ne R C D _ h
  rcases v with v | w
  · obtain ⟨fw, hfw, w, hw, hP⟩ := listed_of_ne C s m D hD v hv
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRedσP_witnessed R hR C hsm B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi] at hne
    have hmem := Multiset.count_ne_zero.1 (by exact_mod_cast hne)
    obtain ⟨t, ht, he⟩ := Multiset.mem_map.1 hmem
    simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    have hti := isIntegral_of_mem_roots_redσ σ₀ _ (qInt_toPolyσ R hR _ hμi) t ht
    rw [← he.1, ← he.2]
    exact ⟨isIntegral_eval_redσ σ₀ _ (qInt_toPolyσ R hR _ hαi) t hti,
      isIntegral_eval_redσ σ₀ _ (qInt_toPolyσ R hR _ hyi) t hti⟩
  · obtain ⟨k, hk, hPk⟩ := inf_listed_of C hs w
    obtain ⟨hμi, hyi⟩ := hintI _ (List.getElem_mem hk)
    rw [ptsRedσP_witnessed_inf R hR C hC hsq hsm B mc Bi mci s hs _ (List.getElem_mem hk) w hPk hμi hyi] at hne
    simp at hne

end Divisor

section Curve

/-- Reduction commutes with evaluation at an integral point. -/
lemma rd_evalAtP (F : K[X][X]) (hF : ∀ i j, ‖σ₀ ((F.coeff i).coeff j)‖ ≤ 1) (ξ η : 𝕂) (hξ : ‖ξ‖ ≤ 1)
    (hη : ‖η‖ ≤ 1) :
    evalAt (redBivσ σ₀ F) (Risch.JacK.rd ξ) (Risch.JacK.rd η) =
      Risch.JacK.rd (evalAt (F.map (mapRingHom (embσ σ₀))) ξ η) := by
  rw [evalAt, evalAt, Risch.JacK.rd_eval (intPoly_fibreP R F hF ξ hξ) hη]
  congr 1
  ext i
  rw [Risch.JacK.coeff_redP, coeff_map, coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom, coe_evalRingHom]
  have hq : Risch.JacK.IntPoly ((F.coeff i).map (embσ σ₀)) := fun j => by
    rw [coeff_map, norm_embσ]; exact hF i j
  have hc : (redBivσ σ₀ F).coeff i = Risch.JacK.redP ((F.coeff i).map (embσ σ₀)) := by
    ext j; rw [coeff_coeff_redBivσ, Risch.JacK.coeff_redP, coeff_map]
  rw [hc, ← Risch.JacK.rd_eval hq hξ, eval_map]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **`D̄` lies on the reduced curve.** -/
theorem redDivσP_onCurve (hC : ClassPShape C)
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hs : SuppFacts S C B mc Bi mci s) (m : Mults) (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (Q : PtK3 𝓀[𝕂]) (h : redDivσP σ₀ C D Q ≠ 0) :
    onCurveP C.n (redBivσ σ₀ C.toPoly) Q := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  obtain ⟨v, hv, hne⟩ := exists_ptsRedσP_ne R C D _ h
  obtain ⟨P, hP, hPQ⟩ : ∃ P, OverPlσP (embσ σ₀) C v P ∧ redPtP P = Q := by
    by_contra hno
    push Not at hno
    exact hne (ptsRedσP_eq_zero R C v Q hno)
  subst hPQ
  rcases v with v | w
  · obtain ⟨fw, hfw, w, hw, hPl⟩ := listed_of_ne C s m D hD v hv
    rcases P with ⟨ξ, η⟩ | u
    · obtain ⟨-, hξ, hη, -⟩ := pt_factsP R hR C B mc Bi mci s hn hs hF hsmCp fw hfw (hπi _ hfw) w hw v hPl ξ η hP
      rw [redPtP_int ξ η hξ]
      show evalAt (redBivσ σ₀ C.toPoly) (Risch.JacK.rd ξ) (Risch.JacK.rd η) = 0
      rw [rd_evalAtP R C.toPoly hF ξ η hξ hη, hP.1, rd_zero']
    · exact (show False from hP).elim
  · rcases P with ⟨ξ, η⟩ | u
    · exact (show False from hP).elim
    · rw [redPtP_inr]
      show (topF C.n (redBivσ σ₀ C.toPoly)).IsRoot (Risch.JacK.rd u)
      have hT : (topF C.n C.toPoly).map (embσ σ₀) = topF C.n (C.toPoly.map (mapRingHom (embσ σ₀))) :=
        (topF_mapP _ _ _).symm
      have hTm : ((topF C.n C.toPoly).map (embσ σ₀)).Monic := (topF_monic C hC).map _
      have hTi : Risch.JacK.IntPoly ((topF C.n C.toPoly).map (embσ σ₀)) := fun k => by
        rw [coeff_map, norm_embσ, coeff_topF_le]
        split_ifs
        · exact hF _ _
        · simp
      have hroot : ((topF C.n C.toPoly).map (embσ σ₀)).IsRoot u := by rw [hT]; exact hP.1
      have hu := norm_root_le_one _ hTm hTi u hroot
      have hred : topF C.n (redBivσ σ₀ C.toPoly) = Risch.JacK.redP ((topF C.n C.toPoly).map (embσ σ₀)) := by
        ext k
        rw [Risch.JacK.coeff_redP, coeff_map, coeff_topF_le, coeff_topF_le]
        split_ifs
        · rw [coeff_coeff_redBivσ]
        · rw [map_zero, rd_zero']
      rw [IsRoot.def, hred, ← Risch.JacK.rd_eval hTi hu, hroot.eq_zero, rd_zero']

end Curve

end Risch.AlgC.M4.P6
