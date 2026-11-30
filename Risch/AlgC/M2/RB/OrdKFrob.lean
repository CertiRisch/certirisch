import Risch.AlgC.M2.RB.OrdKThm
import Risch.G5.RiemFrob
import Risch.G5.RiemTorsRed

/-!
# ADR 0058 part B, B3: `redDivσ` is Frobenius-stable and algebraic over `𝔽_p` (G5's E-S4 over `K`)

G5's `RiemFrob.lean` (`redPoly_frob`, `ptsRed_witnessed_of`, `redDiv_frob_of`) and `RiemTorsRed.lean`'s
`redDiv_alg_of` through `σ₀ : K →+* ℚ_[p]` at a realized degree-1 prime: the reductions of
`R`-integral `K`-polynomials have coefficients in `𝔽_p` (`redPoly_frobσ`), so Frobenius permutes the
reduced points of a witnessed place (G5's generic `count_frob`), and those points are algebraic over
`𝔽_p`. Needed by `ordRedK_complete` (milestone 1's `ordFuel_bound` reads both).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section

variable {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

noncomputable local instance zmodAlgFr : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

lemma redPoly_eq_mapσ (P : K[X]) (h : QIntσ σ₀ P) :
    ((zLiftσ σ₀ P h).map red).map (algebraMap (ZMod p) 𝓀[𝕂]) = redPolyσ σ₀ P := by
  rw [redPoly_zLiftσ σ₀ P h, Risch.AlgC.M1.algebraMap_zmod_eq_zmodK]

/-- The reduction of an integral `K`-polynomial has coefficients in `F_p`. -/
lemma redPoly_frobσ (P : K[X]) (h : QIntσ σ₀ P) :
    (redPolyσ σ₀ P).map (frobenius 𝓀[𝕂] p) = redPolyσ σ₀ P := by
  rw [redPoly_zLiftσ σ₀ P h, Polynomial.map_map]
  congr 1
  ext a
  rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card]

lemma isIntegral_of_mem_roots_redσ (P : K[X]) (h : QIntσ σ₀ P) (t : 𝓀[𝕂])
    (ht : t ∈ (redPolyσ σ₀ P).roots) : IsIntegral (ZMod p) t := by
  have hne : redPolyσ σ₀ P ≠ 0 := fun h0 => by
    rw [h0, roots_zero] at ht; exact Multiset.notMem_zero _ ht
  have hG := redPoly_eq_mapσ σ₀ P h
  have hG0 : (zLiftσ σ₀ P h).map red ≠ 0 := fun h0 =>
    hne (by rw [← hG, h0, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨_, hG0, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hG]
  exact (mem_roots hne).1 ht

lemma isIntegral_eval_redσ (P : K[X]) (h : QIntσ σ₀ P) (t : 𝓀[𝕂]) (ht : IsIntegral (ZMod p) t) :
    IsIntegral (ZMod p) ((redPolyσ σ₀ P).eval t) := by
  rw [← redPoly_eq_mapσ σ₀ P h, eval_map, ← aeval_def]
  have := (aeval (⟨t, ht⟩ : integralClosure (ZMod p) 𝓀[𝕂]) ((zLiftσ σ₀ P h).map red)).2
  rw [Polynomial.aeval_subalgebra_coe] at this
  exact (mem_integralClosure_iff (ZMod p) 𝓀[𝕂]).1 this

end

section Witnessed

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgFrR : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

open Classical in
/-- **The reduction of the points over a witnessed finite place** (`R`-integral witness): the
multiset `{(ᾱ(t), Ȳ₀(t)) : t a root of μ̄}`. -/
lemma ptsRed_witnessed_ofσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : Risch.GC.K.PlaceIs C w v.asIdeal)
    (hμi : polyIntK R w.μ = true) (hαi : polyIntK R w.α = true) (hyi : polyIntK R (lget w.ys 0) = true)
    (Q : G5.PtK 𝓀[𝕂]) :
    ptsRedσ σ₀ C f (.inl v) Q =
      (((redPolyσ σ₀ (CPolynomial.toPoly w.μ)).roots.map fun t =>
        (some ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t,
          (redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t) : G5.PtK 𝓀[𝕂])).count Q : ℤ) := by
  set Rr := ((CPolynomial.toPoly w.μ).map (embσ σ₀)).roots.toFinset
  set pt : 𝕂 → G5.PtK 𝕂 := fun θ =>
    some ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ)
  set φ : 𝓀[𝕂] → G5.PtK 𝓀[𝕂] := fun t =>
    some ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t,
      (redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec (hs.fibs fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  set μK := (CPolynomial.toPoly w.μ).map (embσ σ₀) with hμKdef
  have hμK : μK ≠ 0 := (Polynomial.map_ne_zero_iff (embσ σ₀).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ Rr ↔ (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map]
  have hset : {P : G5.PtK 𝕂 | OverPlσ (embσ σ₀) C f (.inl v) P} = ↑(Rr.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv,
      Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).1 hθ, rfl⟩
  have hinj : Set.InjOn pt ↑Rr := by
    intro θ₁ h₁ θ₂ h₂ h
    simp only [pt, Option.some.injEq, Prod.mk.injEq] at h
    exact pt_root_injective_ofσ (embσ σ₀) C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv θ₁ θ₂
      ((hmemR θ₁).1 h₁) ((hmemR θ₂).1 h₂) h.1 h.2
  have hfin : {P : G5.PtK 𝕂 | OverPlσ (embσ σ₀) C f (.inl v) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = Rr.image pt := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hθint : ∀ θ ∈ Rr, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_rootσ R hR w.μ hμm hμi θ ((hmemR θ).1 hθ)
  have hred : ∀ θ ∈ Rr, G5.redPt (pt θ) = φ (Risch.JacK.rd θ) := by
    intro θ hθ
    have h1 := hθint θ hθ
    simp only [pt, φ]
    rw [G5.redPt_int _ _ (norm_eval₂_le_oneσ R hR w.α hαi θ h1), rd_aevalσ R hR _ hαi θ h1,
      rd_aevalσ R hR _ hyi θ h1]
  have hroots : (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).roots = μK.roots.map Risch.JacK.rd := by
    have hmK : μK.Monic := hμm.map _
    have hiK : Risch.JacK.IntPoly μK := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR w.μ hμi)
    rw [show redPolyσ σ₀ (CPolynomial.toPoly w.μ) = Risch.JacK.redP μK from rfl,
      Risch.JacK.Unram.redP_eq_finRed hmK hiK, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
      Multiset.filter_eq_self.2]
    intro θ hθ
    exact hθint θ (Multiset.mem_toFinset.2 hθ)
  rw [ptsRed_applyσ σ₀ C f _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
    hroots, Multiset.map_map, Multiset.count_map]
  congr 1
  have hRv : Rr.val = μK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hμirr.separable.map))]
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  rw [Function.comp_apply, hred θ (Multiset.mem_toFinset.2 hθ), eq_comm]

/-- **E-S4 over `K`: `redDivσ` is Frobenius-stable.** -/
theorem redDiv_frob_ofK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (m : Mults)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s)
    (D : Risch.GC.K.Divisor C) (hD : ∀ v, D v = Risch.GC.K.wdivFun C s m v) (P : G5.PtK 𝓀[𝕂]) :
    redDivσ σ₀ C f D (frobPt R.p P) = redDivσ σ₀ C f D P := by
  classical
  have hgw := bezout_of_goodRed5K hp
  rw [redDiv_applyσ σ₀ C f D _ D.support subset_rfl, redDiv_applyσ σ₀ C f D _ D.support subset_rfl]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  rcases v with v | w
  · have hne : Risch.GC.K.wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact Finsupp.mem_support_iff.1 hv
    have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
      by_contra hno
      push Not at hno
      exact hne (Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)
    obtain ⟨fw, hfw, w, hw, hP⟩ := hex
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRed_witnessed_ofσ R hR C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi,
      ptsRed_witnessed_ofσ R hR C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi]
    exact_mod_cast count_frob R.p _ _ _ (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hμi))
      (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hαi)) (redPoly_frobσ σ₀ _ (qInt_toPolyσ R hR _ hyi)) P
  · rw [ptsRed_inrσ σ₀ C f w, ptsRed_inrσ σ₀ C f w]
    rcases P with _ | ⟨ξ, η⟩ <;> simp [frobPt]

/-- **The affine support of `redDivσ D` is algebraic over `F_p`.** -/
lemma redDiv_alg_ofK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (m : Mults)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s)
    (D : Risch.GC.K.Divisor C) (hD : ∀ v, D v = Risch.GC.K.wdivFun C s m v) (ξ η : 𝓀[𝕂])
    (h : redDivσ σ₀ C f D (some (ξ, η)) ≠ 0) :
    IsIntegral (ZMod R.p) ξ ∧ IsIntegral (ZMod R.p) η := by
  classical
  obtain ⟨v, hv, hne⟩ := exists_ptsRed_neσ σ₀ C f D _ h
  rcases v with v | w
  · have hne' : Risch.GC.K.wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact hv
    have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
      by_contra hno
      push Not at hno
      exact hne' (Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)
    obtain ⟨fw, hfw, w, hw, hP⟩ := hex
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRed_witnessed_ofσ R hR C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi] at hne
    have hmem := Multiset.count_ne_zero.1 (by exact_mod_cast hne)
    obtain ⟨t, ht, he⟩ := Multiset.mem_map.1 hmem
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    have hti := isIntegral_of_mem_roots_redσ σ₀ _ (qInt_toPolyσ R hR _ hμi) t ht
    rw [← he.1, ← he.2]
    exact ⟨isIntegral_eval_redσ σ₀ _ (qInt_toPolyσ R hR _ hαi) t hti,
      isIntegral_eval_redσ σ₀ _ (qInt_toPolyσ R hR _ hyi) t hti⟩
  · rw [ptsRed_inrσ σ₀ C f w] at hne
    simp at hne

end Witnessed

end Risch.AlgC.M2
