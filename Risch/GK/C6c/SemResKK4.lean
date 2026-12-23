import Risch.GK.C6c.SemResKK3
import Risch.GK.M2.RB.AvgK
import Risch.GK.M2.RB.EmbK
import Risch.GK.C6c.SemRBHolds

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the averaging step relative to `K`

Port of `Risch/AlgC/M2/RB/ResDivKAvg.lean` (`eq_embAt`, `avgOver_poly_root`) and `Risch/AlgC/M4/P8/ResAtBC.lean`'s
`avg_step` relative to `K` (decision 6: `π_ρ = avgOverF K`), for `Kᵢ = NF (presField w)`:

* `eq_embPK`: every embedding `τ : Kᵢ → Ck` extending `algebraMap K Ck` along `presHom` is `τ_ρ = embP` at
  `ρ = τ(θ)`;
* `avgOverF_poly_rootK`: `π_ρ(r(β)) = (Σ_{τ_ρ S(y)=0} r(y))/deg S` for `r ∈ K[X]`, `β` a root of `τ_ρ(S)`, `S` monic
  irreducible over `Kᵢ` (the trace from `K(ρ)(β)`, its `K(ρ)`-embeddings being the roots: `minpoly_factorK`);
* **`avg_stepK`**: at a root `θ` (algebraic over `K`) of `τ(μₖ)`, `π_ρ(e·r(θ)) = τ(e·Tr(r mod μₖ)/deg μₖ)`.

Also `res_fin_unlistedKK` (`SemRes7`'s `res_fin_unlistedK` over `K`): at a finite place of `C_{K'}` not containing
`ι(r.d)`, `res_p(r) = 0`. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField IntermediateField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

section Avg

variable (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))]

/-- `τ(θ)` is a root of `Rᵢ`. -/
lemma root_of_embK (τ : NF (presField w) →+* Ck)
    (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q) :
    (tp π).eval₂ (algebraMap K Ck) (τ (NF.ofCPoly w.θ)) = 0 := by
  have h0 := congrArg τ (Risch.GK.M2.presRoot π w h)
  rw [map_zero, Polynomial.hom_eval₂] at h0
  rw [← h0]
  congr 1
  exact (RingHom.ext hτ).symm

/-- **Every embedding over `K` is some `τ_ρ`.** -/
lemma eq_embPK (τ : NF (presField w) →+* Ck)
    (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q) :
    τ = Risch.GK.M2.embP π w h (τ (NF.ofCPoly w.θ)) (root_of_embK π w h τ hτ) := by
  ext y
  obtain ⟨p, rfl⟩ := Risch.GK.M2.presGen π w h y
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, Risch.GK.M2.embP_θ]
  congr 1
  ext q
  rw [RingHom.comp_apply, RingHom.comp_apply, hτ]
  exact (embP_presHom π w h _ _ q).symm

variable [Fact (Irreducible (presField w).poly)]
variable (ρ : Ck) (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0) (hm : (tp π).Monic)
  (hR : ρ ∈ rootsZK Ck π)

include hm hR in
/-- **`π_ρ` (relative to `K`) of `r(β)`, `β` a root of an irreducible factor over `Kᵢ`.** -/
theorem avgOverF_poly_rootK (S : Poly (NF (presField w))) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (Risch.GK.M2.embP π w h ρ hρ)).eval β = 0) (r : K[X]) :
    Risch.GK.M2.avgOverF K ρ (aeval β r) =
      (((tp S).map (Risch.GK.M2.embP π w h ρ hρ)).roots.map fun y => aeval y r).sum / (S.natDegree : Ck) := by
  classical
  set A := adjoin K {ρ}
  have hmin := Risch.GK.M2.minpoly_factorK π w h ρ hρ hm hR S hlc hirr β hβ
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hint : IsIntegral A β := by
    by_contra h'
    have h0 := minpoly.eq_zero h'
    rw [hmin] at h0
    exact (hmon.map _).ne_zero h0
  set M : IntermediateField A Ck := A⟮β⟯
  have hfin : FiniteDimensional A M := adjoin.finiteDimensional hint
  have hβM : β ∈ M := mem_adjoin_simple_self A β
  have hK : ∀ q : K, algebraMap K Ck q ∈ M := fun q => by
    have hq : algebraMap K Ck q = algebraMap A Ck (algebraMap K A q) := rfl
    rw [hq]; exact M.algebraMap_mem _
  have hvM : aeval β r ∈ M := by
    rw [aeval_eq_sum_range]
    refine M.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact M.mul_mem (hK _) (pow_mem hβM i)
  rw [Risch.GK.M2.avgOverF_eq_trace ρ _ M hvM, trace_eq_sum_embeddings Ck, adjoin.finrank hint, hmin,
    natDegree_map, ← CPolynomial.natDegree_toPoly]
  congr 1
  set m := ((tp S).map (Risch.GK.M2.embP π w h ρ hρ)).roots with hmdef
  have hcomp : (algebraMap A Ck).comp (Risch.GK.M2.embPE π w h ρ hρ hm hR).toRingHom =
      Risch.GK.M2.embP π w h ρ hρ := RingHom.ext fun y => rfl
  have haroots : (minpoly A β).aroots Ck = m := by
    rw [hmin, aroots, Polynomial.map_map, hcomp]
  have hnd : m.Nodup := nodup_roots (hirr.separable.map)
  let e : (M →ₐ[A] Ck) ≃ {x // x ∈ m.toFinset} :=
    (algHomAdjoinIntegralEquiv A hint).trans (Equiv.subtypeEquivRight fun x => by
      rw [haroots, Multiset.mem_toFinset])
  have hval : ∀ σ : M →ₐ[A] Ck, σ ⟨aeval β r, hvM⟩ = aeval (σ (AdjoinSimple.gen A β)) r := by
    intro σ
    have h1 : (⟨aeval β r, hvM⟩ : M) = ∑ i ∈ Finset.range (r.natDegree + 1),
        (⟨algebraMap K Ck (r.coeff i), hK _⟩ : M) * (AdjoinSimple.gen A β) ^ i := by
      apply Subtype.ext
      simp [aeval_eq_sum_range, Algebra.smul_def]
    rw [h1, map_sum, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def]
    congr 1
    have hc : (⟨algebraMap K Ck (r.coeff i), hK _⟩ : M) = algebraMap A M (algebraMap K A (r.coeff i)) := rfl
    rw [hc, AlgHom.commutes]
    rfl
  have hgen : ∀ σ : M →ₐ[A] Ck, σ (AdjoinSimple.gen A β) = (e σ : Ck) := by
    intro σ
    show σ _ = ((algHomAdjoinIntegralEquiv A hint) σ : Ck)
    conv_lhs => rw [← (algHomAdjoinIntegralEquiv A hint).symm_apply_apply σ]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen A hint _
  rw [Fintype.sum_equiv e _ (fun x => aeval (x : Ck) r) (fun σ => by rw [hval, hgen])]
  rw [Finset.sum_coe_sort m.toFinset (fun x => aeval x r), Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, hnd.dedup]

end Avg

/-- **The averaging step relative to `K`**: at a root `θ` (algebraic over `K`) of `τ(μₖ)`,
`π_ρ(e·r(θ)) = τ(e·Tr(r mod μₖ)/deg μₖ)`, `ρ = τ(θ_w)`. -/
theorem avg_stepK (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))]
    (hm : (tp π).Monic) [Fact (Irreducible (presField w).poly)] (τ : NF (presField w) →+* Ck)
    (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
    (μk : Poly (NF (presField w))) (hlc : μk.leadingCoeff = 1) (hirr : Irreducible (tp μk)) (θ : Ck)
    (hθ : ((tp μk).map τ).eval θ = 0) (hθa : IsAlgebraic K θ) (r : Poly K) (e : ℕ) :
    τ ((e : NF (presField w)) * (Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom π w h) r)) /
      (μk.natDegree : NF (presField w)))) =
      Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) ((e : Ck) * (tp r).eval₂ (algebraMap K Ck) θ) := by
  classical
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm
  set ρ := τ (NF.ofCPoly w.θ)
  have hρ := root_of_embK π w h τ hτ
  have hR : ρ ∈ rootsZK Ck π := (Risch.GK.M2.mem_rootsZK hπ0 ρ).2 hρ
  have hτe := eq_embPK π w h τ hτ
  have hvalg : IsAlgebraic K (aeval θ (tp r)) := by
    have hθi := hθa.isIntegral
    rw [aeval_def, Polynomial.eval₂_eq_sum_range]
    exact (IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hθi.pow i)).isAlgebraic
  have hcastK : ((e : ℕ) : Ck) = algebraMap K Ck (e : K) := by rw [map_natCast]
  rw [hcastK, ← aeval_def, Risch.GK.M2.avgOverF_smul _ _ _ hvalg]
  have hβ : ((tp μk).map (Risch.GK.M2.embP π w h ρ hρ)).eval θ = 0 := by rw [← hτe]; exact hθ
  rw [avgOverF_poly_rootK π w h ρ hρ hm hR μk hlc hirr θ hβ (tp r), ← hτe]
  have hfun : (fun y => ((tp (CM.pm (Risch.GK.M2.presHom π w h) r)).map τ).eval y) = fun y => aeval y (tp r) := by
    funext y
    rw [CM.toPoly_pm, Polynomial.map_map, eval_map, aeval_def]
    congr 1
    exact RingHom.ext hτ
  rw [map_mul, map_natCast, map_div₀, map_natCast, Risch.AlgC.M2.trK_nred_map τ hlc hirr, hfun, ← map_natCast
    (algebraMap K Ck)]

/-! ## At an unlisted finite place -/

local instance instFactMonicSRKK4 {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) :
    Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Unlisted

open Risch.GC.C6c (RelV res_mul_of_ot ot_ld_of_ot)
open Risch.GCInt (DPlace)

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K')
variable {inp : AlgInputK K} {L : Type} [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L]
  [CharZero L] (R : AlgRealK inp Ck L) [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]

/-- **At a finite `K'`-place not containing `ι(r.d)`:** `res_p(r) = 0`. -/
theorem res_fin_unlistedKK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc)) (r : BElt K)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι inp.C)))
    (hv : algebraMap (Polynomial K') (Risch.GC.K.OC (CM.mapC ι inp.C)) ((tp r.d).map ι) ∉ v.asIdeal)
    (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) (p : DPlace Ck L) (e : ℕ)
    (hpQ : Risch.GC.C6c.DOverG (embRKK ι R τ hτ) p (.inl v) e) :
    p.res (phiK R hC (BElt.val inp.C B r)) = 0 := by
  set V := v.valuation (FF (CM.mapC ι inp.C))
  have h : RelV (embRKK ι R τ hτ) V p e := hpQ
  have hO : ∀ a : Risch.GC.K.OC (CM.mapC ι inp.C), V (algebraMap _ (FF (CM.mapC ι inp.C)) a) ≤ 1 := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := FF (CM.mapC ι inp.C)) v a
  have hι : ∀ q : Polynomial K', algebraMap (Polynomial K') (FF (CM.mapC ι inp.C)) q =
      algebraMap (Risch.GC.K.OC (CM.mapC ι inp.C)) (FF (CM.mapC ι inp.C))
        (algebraMap (Polynomial K') (Risch.GC.K.OC (CM.mapC ι inp.C)) q) := fun q =>
    IsScalarTower.algebraMap_apply _ _ _ q
  have hd1 : V (algebraMap (Polynomial K') (FF (CM.mapC ι inp.C)) ((tp r.d).map ι)) = 1 := by
    rw [hι]
    refine le_antisymm (hO _) (not_lt.1 fun hlt => hv ?_)
    exact (v.valuation_lt_one_iff_mem (K := FF (CM.mapC ι inp.C)) _).1 hlt
  have hg : V (Risch.GK.BC.bcMap ι inp.C (BElt.val inp.C B r)) ≤ 1 := by
    rw [Risch.GK.GCInt.val_eq_vecL, map_mul, map_inv₀, Risch.GK.BC.bcMap_vecL, Risch.GK.BC.bcMap_iota,
      Valuation.map_mul, Valuation.map_inv, hd1, inv_one, mul_one]
    exact hO (Risch.GC.K.zOC hmaxK (r.c.map (CM.pm ι)))
  have hx : V (xF (CM.mapC ι inp.C)) ≤ 1 := by
    rw [Risch.GC.K.xF_eq_algebraMap, hι]; exact hO _
  rw [Risch.GCInt.DPlace.res, DPlace_w_eqK R p, ← embRKK_xF ι R τ hτ, ← embRKK_bcMap_phiK ι R τ hτ hC]
  exact res_mul_of_ot (h.ot_nonneg hg) (ot_ld_of_ot (h.ot_nonneg hx))

end Unlisted

end Risch.GK.C6c
