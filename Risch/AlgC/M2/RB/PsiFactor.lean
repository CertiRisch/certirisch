import Risch.AlgC.M2.RB.PsiTrace

/-!
# ADR 0058 part B, stage B2: F2's factors over `NF P`, seen at a root `ρ`

* `embAtE`: `τ_ρ : NF P ≃ ℚ(ρ)`;
* `minpoly_factor`: for a monic irreducible `S` over `NF P` and a root `β` of `τ_ρ(S)`, `β`'s minimal
  polynomial over `ℚ(ρ)` is `τ_ρ(S)`;
* `avgOver_factor`: then `π_ρ(β) = τ_ρ(π_S)`, `π_S = −S_{d−1}/d`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt IntermediateField

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
variable (ρ : Ck) (hρ : aeval ρ P.poly = 0)

lemma embAt_mem (y : NF P) : embAt P ρ hρ y ∈ IntermediateField.adjoin ℚ {ρ} := by
  rw [embAt_apply]
  refine sum_mem fun i _ => mul_mem (by simp)
    (pow_mem (subset_adjoin ℚ {ρ} rfl) _)

/-- `τ_ρ` into `ℚ(ρ)`. -/
noncomputable def embAtK : NF P →+* IntermediateField.adjoin ℚ {ρ} :=
  (embAt P ρ hρ).codRestrict (IntermediateField.adjoin ℚ {ρ}) (embAt_mem P ρ hρ)

lemma embAtK_coe (y : NF P) : ((embAtK P ρ hρ y : IntermediateField.adjoin ℚ {ρ}) : Ck) = embAt P ρ hρ y := rfl

lemma embAtK_surj : Function.Surjective (embAtK P ρ hρ) := by
  rintro ⟨w, hw⟩
  have hint : IsIntegral ℚ ρ := ⟨P.poly, P.monic_poly, by rw [← aeval_def]; exact hρ⟩
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨p, rfl⟩ := hw
  refine ⟨NF.algEquivAdjoinRoot (AdjoinRoot.mk P.poly p), Subtype.ext ?_⟩
  rw [embAtK_coe]
  set f : AdjoinRoot P.poly →+* Ck := (embAt P ρ hρ).comp (NF.algEquivAdjoinRoot (P := P)).toRingHom
  have hroot : f (AdjoinRoot.root P.poly) = ρ := by
    show embAt P ρ hρ ((NF.equivAdjoinRoot P).symm (AdjoinRoot.root P.poly)) = ρ
    rw [← equivAdjoinRoot_gen, RingEquiv.symm_apply_apply, embAt_gen]
  have hmk : f.comp (AdjoinRoot.mk P.poly) = (aeval ρ).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · rw [RingHom.comp_apply, AdjoinRoot.mk_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        eq_ratCast (algebraMap ℚ Ck)]
      exact (congrArg f (eq_ratCast (AdjoinRoot.of P.poly) q)).trans (map_ratCast f q)
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, hroot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X]
  exact congrArg (· p) hmk

/-- `τ_ρ : NF P ≃ ℚ(ρ)`. -/
noncomputable def embAtE : NF P ≃+* IntermediateField.adjoin ℚ {ρ} :=
  RingEquiv.ofBijective (embAtK P ρ hρ) ⟨(embAtK P ρ hρ).injective, embAtK_surj P ρ hρ⟩

lemma embAtE_coe (y : NF P) :
    ((embAtE P ρ hρ y : IntermediateField.adjoin ℚ {ρ}) : Ck) = embAt P ρ hρ y := rfl

/-- **The minimal polynomial over `ℚ(ρ)` of a root of `τ_ρ(S)`**, `S` monic irreducible over `NF P`. -/
theorem minpoly_factor (S : Poly (NF P)) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (embAt P ρ hρ)).eval β = 0) :
    minpoly (IntermediateField.adjoin ℚ {ρ}) β = (tp S).map (embAtE P ρ hρ).toRingHom := by
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hcomp : (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck).comp (embAtE P ρ hρ).toRingHom =
      embAt P ρ hρ := RingHom.ext fun y => rfl
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hmon.map _)).symm
  · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (embAtE P ρ hρ)).toMulEquiv).2 hirr
    simpa using this
  · rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hcomp, hβ]

/-- `π_S = −S_{d−1}/d` as `psiBlockNF` computes it. -/
noncomputable def piOf (S : Poly (NF P)) : NF P :=
  -(((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray[S.natDegree - 1]!) *
    NF.ofRat ((S.natDegree : ℚ)⁻¹)

/-- **`π_ρ` at a root of `τ_ρ(S)`** is `τ_ρ(π_S)`. -/
theorem avgOver_factor (S : Poly (NF P)) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (embAt P ρ hρ)).eval β = 0) :
    avgOver ρ β = embAt P ρ hρ (piOf P S) := by
  have hnat : (tp S).natDegree = S.natDegree := (CPolynomial.natDegree_toPoly S).symm
  have hd : 1 ≤ S.natDegree := by rw [← hnat]; exact hirr.natDegree_pos
  have hnc : (tp S).nextCoeff = S.coeff (S.natDegree - 1) := by
    rw [nextCoeff, hnat, if_neg (show ¬ CPolynomial.natDegree S = 0 by omega)]
    exact (CPolynomial.coeff_toPoly S _).symm
  have hget : ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray[S.natDegree - 1]! =
      S.coeff (S.natDegree - 1) := by
    rw [getElem!_pos _ _ (by simp)]
    simp [hlc]
  rw [avgOver, minpoly_factor P ρ hρ S hlc hirr β hβ, natDegree_map,
    nextCoeff_map (f := (embAtE P ρ hρ).toRingHom) (embAtE P ρ hρ).injective, hnc, hnat,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, embAtE_coe, piOf, hget, map_mul, map_neg,
    embAt_ofRat]
  push_cast
  ring

/-- The roots of `τ_ρ(S)`. -/
noncomputable def rootsS (S : Poly (NF P)) : Finset Ck :=
  open Classical in ((tp S).map (embAt P ρ hρ)).roots.toFinset

lemma mem_rootsS (S : Poly (NF P)) (hS : S ≠ 0) (β : Ck) :
    β ∈ rootsS P ρ hρ S ↔ ((tp S).map (embAt P ρ hρ)).eval β = 0 := by
  classical
  have h0 : (tp S).map (embAt P ρ hρ) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (embAt P ρ hρ).injective]
    intro h; exact hS (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  rw [rootsS, Multiset.mem_toFinset, mem_roots h0, IsRoot]

/-- `τ_ρ` of `R_j`'s lift is `R_j` in `Ck`. -/
lemma map_liftQ (Rj : PQ) :
    (tp (Risch.AlgC.F2.liftQ (P := P) Rj)).map (embAt P ρ hρ) = (tp Rj).map (algebraMap ℚ Ck) := by
  rw [Risch.AlgC.F2.toPoly_liftQ, Polynomial.map_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- **`R_j`'s roots split along F2's factors over `NF P`, seen at `ρ`.** -/
theorem sum_rootsZ_factorNF {M : Type*} [AddCommMonoid M] (F : FactorDeliverable) (Rj : PQ)
    (hRj : Rj ≠ 0) (g : Ck → M) :
    ∑ β ∈ rootsZ Ck Rj, g β =
      (((F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)).map fun fe => ∑ β ∈ rootsS P ρ hρ fe.1, g β).sum := by
  classical
  set L := (F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)
  have hlift : Risch.AlgC.F2.liftQ (P := P) Rj ≠ 0 := by
    intro h
    have := congrArg (fun q => (tp q).map (embAt P ρ hρ)) h
    simp only [map_liftQ, CPolynomial.toPoly_zero, Polynomial.map_zero] at this
    rw [Polynomial.map_eq_zero_iff (algebraMap ℚ Ck).injective] at this
    exact hRj (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))
  obtain ⟨hexp, hnd, hfac⟩ := ((F P).spec _ hlift)
  have hne : ∀ fe ∈ L, fe.1 ≠ 0 := fun fe hfe => by
    have := (hfac fe hfe).1
    rintro h0; rw [h0] at this
    rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at this
    exact zero_ne_one this
  -- membership
  have hmem : ∀ β, β ∈ rootsZ Ck Rj ↔ ∃ fe ∈ L, β ∈ rootsS P ρ hρ fe.1 := by
    intro β
    rw [mem_rootsZ hRj β, ← eval_map, ← map_liftQ P ρ hρ Rj]
    conv_lhs => rw [← hexp]
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.map_mul, Polynomial.map_C, eval_mul,
      eval_C, mul_eq_zero, ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map,
      Polynomial.map_list_prod, eval_list_prod, List.map_map, List.map_map, List.prod_eq_zero_iff]
    have hlc : embAt P ρ hρ (Risch.AlgC.F2.liftQ (P := P) Rj).leadingCoeff ≠ 0 := by
      rw [_root_.map_ne_zero]; intro h0
      exact hlift (CPolynomial.toPoly_injective (by
        rw [CPolynomial.toPoly_zero]
        exact leadingCoeff_eq_zero.1 (by rw [← CPolynomial.leadingCoeff_toPoly]; exact h0)))
    simp only [hlc, false_or, List.mem_map, Function.comp_apply, CPolynomial.ringEquiv_apply,
      CPolynomial.toPoly_pow, Polynomial.map_pow, eval_pow]
    constructor
    · rintro ⟨fe, hfe, h0⟩
      exact ⟨fe, hfe, (mem_rootsS P ρ hρ fe.1 (hne fe hfe) β).2
        (pow_eq_zero_iff (by have := (hfac fe hfe).2.2; omega) |>.1 h0)⟩
    · rintro ⟨fe, hfe, h0⟩
      exact ⟨fe, hfe, by rw [(mem_rootsS P ρ hρ fe.1 (hne fe hfe) β).1 h0,
        zero_pow (by have := (hfac fe hfe).2.2; omega)]⟩
  -- disjointness
  have hdisj : ∀ S ∈ L.map (·.1), ∀ S' ∈ L.map (·.1), S ≠ S' →
      Disjoint (rootsS P ρ hρ S) (rootsS P ρ hρ S') := by
    intro S hS S' hS' hSS'
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hS
    obtain ⟨fe', hfe', rfl⟩ := List.mem_map.1 hS'
    refine Finset.disjoint_left.2 fun β h1 h2 => hSS' ?_
    have e1 := minpoly_factor P ρ hρ fe.1 (hfac fe hfe).1 (hfac fe hfe).2.1 β
      ((mem_rootsS P ρ hρ _ (hne fe hfe) β).1 h1)
    have e2 := minpoly_factor P ρ hρ fe'.1 (hfac fe' hfe').1 (hfac fe' hfe').2.1 β
      ((mem_rootsS P ρ hρ _ (hne fe' hfe') β).1 h2)
    exact CPolynomial.toPoly_injective
      (Polynomial.map_injective _ (embAtE P ρ hρ).injective (e1.symm.trans e2))
  have hU : rootsZ Ck Rj = (L.map (·.1)).toFinset.biUnion (rootsS P ρ hρ) := by
    ext β
    rw [hmem, Finset.mem_biUnion]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨fe, hfe, h⟩; exact ⟨fe.1, ⟨fe, hfe, rfl⟩, h⟩
    · rintro ⟨S, ⟨fe, hfe, rfl⟩, h⟩; exact ⟨fe, hfe, h⟩
  rw [hU, Finset.sum_biUnion (fun S hS S' hS' h => hdisj S (by simpa using hS) S' (by simpa using hS') h),
    List.sum_toFinset _ hnd, List.map_map]
  rfl

end Risch.AlgC.M2
