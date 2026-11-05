import Risch.Exp.Spec.BaseChange
import Risch.Run.Question

/-!
# P11b: the element-form question descends from the model (statements v4, review L-2)

`isExpLogDerivElt_emb_iff`: on a regular tower, `α = m·η + Dz/z` has a solution `z ≠ 0` in the
model `MO C n` iff it has one in `Lvl n`. The model solution solves the homogeneous equation
`Dz = (α − m·η)·z`; it is a finite sum `Σ cⱼ·aⱼ` (`inR_of_sol`), and a `ℚ`-linear functional
`λ : C → ℚ` that is nonzero on one coordinate (in a `ℚ`-basis of `Lvl n`) maps it to a **nonzero**
solution in `Lvl n` (`homog_descent`; the relation is respected by `sum_functional_eq_zero`).
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run
open scoped Differential

universe u

/-- **A nonzero model solution of `Dz = β·z` descends.** -/
theorem homog_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (β : Lvl n) {z : MO C n} (hz0 : z ≠ 0)
    (hz : MD C T z = emb C n β * z) : ∃ y : Lvl n, y ≠ 0 ∧ T.D y = β * y := by
  classical
  have hsol : MD C T z + emb C n (-β) * z = emb C n 0 := by rw [hz, map_neg, map_zero]; ring
  obtain ⟨m, a, c, hzrep⟩ := inR_of_sol T hreg C (-β) 0 hsol
  let B := lvlBasis n
  let S := Finset.univ.biUnion fun j => (B.repr (a j)).support
  have ha : ∀ j, a j = ∑ i ∈ S, (B.repr (a j) i) • B i := fun j => by
    conv_lhs => rw [← B.linearCombination_repr (a j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun j => (B.repr (a j)).support) (Finset.mem_univ j))
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])
  let d : _ → C := fun i => ∑ j, ((B.repr (a j) i : ℚ) : C) * c j
  have hzd : z = ∑ i ∈ S, algC C n (d i) * emb C n (B i) := by
    rw [hzrep]
    have e1 : ∀ j, algC C n (c j) * emb C n (a j) =
        ∑ i ∈ S, algC C n (((B.repr (a j) i : ℚ) : C) * c j) * emb C n (B i) := fun j => by
      conv_lhs => rw [ha j]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [emb_qsmul, Algebra.smul_def, algebraMap_MO, map_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
  obtain ⟨i0, hi0, hd0⟩ : ∃ i0 ∈ S, d i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (by rw [hzd]; exact Finset.sum_eq_zero fun i hi => by rw [h i hi, map_zero, zero_mul])
  obtain ⟨l, hl⟩ : ∃ l : C →ₗ[ℚ] ℚ, l (d i0) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hd0 ((Module.forall_dual_apply_eq_zero_iff ℚ (d i0)).mp hne)
  set y : Lvl n := ∑ j, ((l (c j) : ℚ) : Lvl n) * a j with hydef
  have hy : y = ∑ i ∈ S, (l (d i)) • B i := by
    rw [hydef]
    have e2 : ∀ j, ((l (c j) : ℚ) : Lvl n) * a j = ∑ i ∈ S, (l (c j) * B.repr (a j) i) • B i :=
      fun j => by
        conv_lhs => rw [ha j]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.smul_def, Rat.smul_def, Rat.cast_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [d, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨y, fun h0 => ?_, ?_⟩
  · have hr := congrArg (fun v => B.repr v i0) (hy.symm.trans h0)
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_smul, B.repr_self,
      Finsupp.smul_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply] at hr
    rw [Finset.sum_eq_single i0 (fun i _ hne => by simp [hne])
      (fun h => absurd hi0 h)] at hr
    simp at hr
    exact hl hr
  · -- the equation, through the functional
    have hrel : ∑ j, algC C n (c j) * emb C n (T.D (a j) + (-β) * a j) = 0 := by
      have : MD C T z + emb C n (-β) * z = 0 := by rw [hsol, map_zero]
      rw [hzrep, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, MD_algC, smul_zero, add_zero, smul_eq_mul, map_add, map_mul,
        emb_D]
      ring
    have h := sum_functional_eq_zero T hreg C l _ _ hrel
    have hD : ∀ j, T.D (((l (c j) : ℚ) : Lvl n) * a j) = ((l (c j) : ℚ) : Lvl n) * T.D (a j) :=
      fun j => by
        rw [Derivation.leibniz, derivation_ratCast, smul_zero, add_zero, smul_eq_mul]
    rw [hydef, map_sum, Finset.mul_sum]
    simp only [hD]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **L-2: the element-form question descends from the model.** -/
theorem isExpLogDerivElt_emb_iff {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (η α : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩; IsExpLogDerivElt (emb C n η) (emb C n α)) ↔
      (letI : Differential (Lvl n) := ⟨T.D⟩; IsExpLogDerivElt η α) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  let _ : Differential (Lvl n) := ⟨T.D⟩
  constructor
  · rintro ⟨m, z, hz0, hα⟩
    have hz : MD C T z = emb C n (α - (m : Lvl n) * η) * z := by
      rw [map_sub, map_mul, map_intCast, hα]
      change z′ = _
      field_simp
      ring
      all_goals rfl
    obtain ⟨y, hy0, hy⟩ := homog_descent T hreg C _ hz0 hz
    refine ⟨m, y, hy0, ?_⟩
    show α = (m : Lvl n) * η + T.D y / y
    rw [hy]; field_simp; ring
  · rintro ⟨m, z, hz0, hα⟩
    refine ⟨m, emb C n z, (map_ne_zero _).mpr hz0, ?_⟩
    show emb C n α = (m : MO C n) * emb C n η + MD C T (emb C n z) / emb C n z
    rw [← emb_D, ← map_intCast (emb C n), ← map_mul, ← map_div₀, ← map_add]
    exact congrArg _ hα

end Risch.P11b
