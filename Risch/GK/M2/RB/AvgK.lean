import Risch.GK.M2.RB.PsiK
import Risch.AlgC.M2.RB.Galois

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the averaging maps relative to a base field

Port of `Risch/AlgC/M2/RB/Avg.lean` (M2-D8, M2-S8a/b, L-5) to `avgOverF F`, the averaging map over any base field
`F ⊆ Ck` of characteristic 0 (decision 6: the run takes `F = K`, so the map fixes `K`):

* `avgOverF_eq_trace` (through any finite `M ∋ v` over `F(ρ)`), `avgOverF_add`, `avgOverF_smul` (`F`-linearity on
  algebraic elements), `avgOverF_self` (fixes `F(ρ)`), `avgOverF_algebraMap` (fixes `F`);
* `avgOverF_map` (equivariance under automorphisms of `Ck` fixing `F`), `avgOverF_mem_adjoin`;
* `avgOverF_rat`: at `F = ℚ` it is M2-D8's `avgOver`.

Same proofs as ℚ's otherwise (`ℚ` replaced by `F`; automorphisms are `F`-algebra automorphisms).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial Module IntermediateField

variable {F : Type} [Field F] [CharZero F] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra F Ck]

/-- At `F = ℚ`, M2-D8's `avgOver`. -/
lemma avgOverF_rat (ρ v : Ck) : avgOverF ℚ ρ v = Risch.AlgC.M2.avgOver ρ v := rfl

/-- `π_ρ` through a finite `M ∋ v` over `F(ρ)`. -/
lemma avgOverF_eq_trace (ρ v : Ck) (M : IntermediateField (IntermediateField.adjoin F {ρ}) Ck)
    [FiniteDimensional (IntermediateField.adjoin F {ρ}) M] (hv : v ∈ M) :
    avgOverF F ρ v = algebraMap (IntermediateField.adjoin F {ρ}) Ck
      (Algebra.trace (IntermediateField.adjoin F {ρ}) M ⟨v, hv⟩) /
        (finrank (IntermediateField.adjoin F {ρ}) M : Ck) := by
  rw [← Risch.AlgC.M2.avg_eq_trace M v hv, avgOverF, map_neg]
  rfl

/-- `v` algebraic over `F` is integral over `F(ρ)`. -/
lemma isIntegral_over_adjoinF (ρ v : Ck) (hv : IsAlgebraic F v) :
    IsIntegral (IntermediateField.adjoin F {ρ}) v :=
  (hv.isIntegral).tower_top

/-- **M2-S8a over `F`.** `π_ρ` is additive on algebraic elements. -/
theorem avgOverF_add (ρ v w : Ck) (hv : IsAlgebraic F v) (hw : IsAlgebraic F w) :
    avgOverF F ρ (v + w) = avgOverF F ρ v + avgOverF F ρ w := by
  set E := IntermediateField.adjoin F {ρ}
  set M : IntermediateField E Ck := IntermediateField.adjoin E {v, w}
  have : FiniteDimensional E M := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact isIntegral_over_adjoinF ρ x hv
    · exact isIntegral_over_adjoinF ρ x hw)
  have hvM : v ∈ M := subset_adjoin E _ (by simp)
  have hwM : w ∈ M := subset_adjoin E _ (by simp)
  rw [avgOverF_eq_trace ρ v M hvM, avgOverF_eq_trace ρ w M hwM,
    avgOverF_eq_trace ρ (v + w) M (M.add_mem hvM hwM), ← add_div, ← map_add, ← map_add]
  rfl

/-- **M2-S8a over `F`.** `π_ρ` is `F`-homogeneous on algebraic elements. -/
theorem avgOverF_smul (ρ v : Ck) (q : F) (hv : IsAlgebraic F v) :
    avgOverF F ρ (algebraMap F Ck q * v) = algebraMap F Ck q * avgOverF F ρ v := by
  set E := IntermediateField.adjoin F {ρ}
  set M : IntermediateField E Ck := IntermediateField.adjoin E {v}
  have : FiniteDimensional E M := finiteDimensional_adjoin (by
    rintro x rfl; exact isIntegral_over_adjoinF ρ x hv)
  have hvM : v ∈ M := subset_adjoin E _ (by simp)
  have hq : algebraMap F Ck q = algebraMap E Ck (algebraMap F E q) := rfl
  have hqv : algebraMap F Ck q * v ∈ M := M.mul_mem (by rw [hq]; exact M.algebraMap_mem _) hvM
  rw [avgOverF_eq_trace ρ v M hvM, avgOverF_eq_trace ρ _ M hqv, mul_div_assoc']
  congr 1
  have : (⟨algebraMap F Ck q * v, hqv⟩ : M) = (algebraMap F E q) • (⟨v, hvM⟩ : M) := by
    apply Subtype.ext
    show algebraMap F Ck q * v = algebraMap E Ck (algebraMap F E q) * v
    rw [hq]
  rw [this, LinearMap.map_smul, smul_eq_mul, map_mul]
  rfl

/-- `π_ρ` is additive over a finite sum of algebraic elements. -/
theorem avgOverF_sum {ι : Type} (T : Finset ι) (ρ : Ck) (f : ι → Ck) (hf : ∀ i ∈ T, IsAlgebraic F (f i)) :
    avgOverF F ρ (∑ i ∈ T, f i) = ∑ i ∈ T, avgOverF F ρ (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := avgOverF_add (F := F) ρ 0 0 (isAlgebraic_zero) (isAlgebraic_zero)
    rw [add_zero] at h0
    exact left_eq_add.1 h0
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      avgOverF_add ρ _ _ (hf a (Finset.mem_insert_self a T))
        ((IsIntegral.sum _ fun i hi => (hf i (Finset.mem_insert_of_mem hi)).isIntegral).isAlgebraic),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **L-5 over `F`: `π_ρ` fixes `F(ρ)`.** -/
theorem avgOverF_self (ρ v : Ck) (hv : v ∈ IntermediateField.adjoin F {ρ}) : avgOverF F ρ v = v := by
  have h : v = algebraMap (IntermediateField.adjoin F {ρ}) Ck ⟨v, hv⟩ := rfl
  rw [avgOverF, h, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap (IntermediateField.adjoin F {ρ}) Ck).injective,
    nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

/-- **L-5 over `F`: `π_ρ` fixes `F`** (decision 6: the averaging map relative to `K` fixes `K`). -/
theorem avgOverF_algebraMap (ρ : Ck) (a : F) : avgOverF F ρ (algebraMap F Ck a) = algebraMap F Ck a :=
  avgOverF_self ρ _ (IntermediateField.algebraMap_mem _ a)

/-- An `F`-automorphism carries `F(ρ)` into `F(σρ)`. -/
lemma map_mem_adjoinF (σ : Ck ≃ₐ[F] Ck) (ρ a : Ck) (ha : a ∈ IntermediateField.adjoin F {ρ}) :
    σ a ∈ IntermediateField.adjoin F {σ ρ} := by
  have h := IntermediateField.adjoin_map (F := F) {ρ} σ.toAlgHom
  rw [Set.image_singleton] at h
  rw [← show σ.toAlgHom ρ = σ ρ from rfl, ← h]
  exact (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩

/-- `σ` restricted: `F(ρ) → F(σρ)`. -/
noncomputable def adjMapF (σ : Ck ≃ₐ[F] Ck) (ρ : Ck) :
    IntermediateField.adjoin F {ρ} →+* IntermediateField.adjoin F {σ ρ} :=
  ((σ : Ck →+* Ck).comp (algebraMap (IntermediateField.adjoin F {ρ}) Ck)).codRestrict
    (IntermediateField.adjoin F {σ ρ}) fun a => map_mem_adjoinF σ ρ a a.2

lemma adjMapF_coe (σ : Ck ≃ₐ[F] Ck) (ρ : Ck) (a : IntermediateField.adjoin F {ρ}) :
    ((adjMapF σ ρ a : IntermediateField.adjoin F {σ ρ}) : Ck) = σ a := rfl

lemma aeval_map_adjMapF (σ : Ck ≃ₐ[F] Ck) (ρ v : Ck) :
    aeval (σ v) ((minpoly (IntermediateField.adjoin F {ρ}) v).map (adjMapF σ ρ)) = 0 := by
  rw [aeval_def, eval₂_map]
  have hc : (algebraMap (IntermediateField.adjoin F {σ ρ}) Ck).comp (adjMapF σ ρ) =
      (σ : Ck →+* Ck).comp (algebraMap (IntermediateField.adjoin F {ρ}) Ck) := RingHom.ext fun a => rfl
  rw [hc, show σ v = (σ : Ck →+* Ck) v from rfl, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

lemma natDegree_minpoly_mapF_le (σ : Ck ≃ₐ[F] Ck) (ρ v : Ck) (hv : IsAlgebraic F v) :
    (minpoly (IntermediateField.adjoin F {σ ρ}) (σ v)).natDegree ≤
      (minpoly (IntermediateField.adjoin F {ρ}) v).natDegree := by
  have hm := minpoly.monic (isIntegral_over_adjoinF ρ v hv)
  have hne : (minpoly (IntermediateField.adjoin F {ρ}) v).map (adjMapF σ ρ) ≠ 0 := (hm.map _).ne_zero
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (IntermediateField.adjoin F {σ ρ}) (σ v) hne
    (aeval_map_adjMapF σ ρ v))
  rwa [natDegree_map_eq_of_injective (adjMapF σ ρ).injective] at this

lemma natDegree_minpoly_mapF_le' (σ : Ck ≃ₐ[F] Ck) (ρ ρ' v v' : Ck) (hv : IsAlgebraic F v)
    (hρ : σ ρ = ρ') (hv' : σ v = v') :
    (minpoly (IntermediateField.adjoin F {ρ'}) v').natDegree ≤
      (minpoly (IntermediateField.adjoin F {ρ}) v).natDegree := by
  subst hρ hv'; exact natDegree_minpoly_mapF_le σ ρ v hv

/-- **M2-S8b over `F` (equivariance `π_{σρ} ∘ σ = σ ∘ π_ρ`)** for an automorphism `σ` of `Ck` fixing `F`. -/
theorem avgOverF_map (σ : Ck ≃ₐ[F] Ck) (ρ v : Ck) (hv : IsAlgebraic F v) :
    avgOverF F (σ ρ) (σ v) = σ (avgOverF F ρ v) := by
  set p := minpoly (IntermediateField.adjoin F {ρ}) v
  set q := p.map (adjMapF σ ρ)
  have hpm : p.Monic := minpoly.monic (isIntegral_over_adjoinF ρ v hv)
  have hσv : IsAlgebraic F (σ v) := (hv.isIntegral.map σ.toAlgHom).isAlgebraic
  have hle₂ := natDegree_minpoly_mapF_le' σ.symm (σ ρ) ρ (σ v) v hσv (by simp) (by simp)
  have hq : minpoly (IntermediateField.adjoin F {σ ρ}) (σ v) = q := by
    refine (eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (isIntegral_over_adjoinF (σ ρ) (σ v) hσv)) (hpm.map _)
      (minpoly.dvd _ _ (aeval_map_adjMapF σ ρ v)) ?_).symm
    rw [natDegree_map_eq_of_injective (adjMapF σ ρ).injective]; exact hle₂
  rw [avgOverF, avgOverF, hq, nextCoeff_map (adjMapF σ ρ).injective,
    natDegree_map_eq_of_injective (adjMapF σ ρ).injective, adjMapF_coe, map_div₀, map_neg, map_natCast]

/-- `π_ρ(v) ∈ F(ρ)`. -/
lemma avgOverF_mem_adjoin (ρ v : Ck) : avgOverF F ρ v ∈ IntermediateField.adjoin F {ρ} :=
  (IntermediateField.adjoin F {ρ}).div_mem (neg_mem (Subtype.mem _)) (IntermediateField.natCast_mem _ _)

end Risch.GK.M2
