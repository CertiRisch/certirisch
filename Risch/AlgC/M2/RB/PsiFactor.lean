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

end Risch.AlgC.M2
