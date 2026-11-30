import Risch.AlgC.M2.RB.Galois

/-!
# ADR 0058 part B, stage B2: M2-S12's existence (the reconstruction maps exist)

The averaging projections `P_ρ` (`avgP`) inside the splitting field `Ω`, as averages over the stabilizer
`H_ρ ⊆ Gal(Ω/ℚ)` (`avgP_eq_stab`): ℚ-linear, idempotent, `g P_ρ g⁻¹ = P_{gρ}`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField CompPoly Risch.GC Risch.GCInt

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (Ω : IntermediateField ℚ Ck) [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]

/-- The stabilizer of `ρ` in `Gal(Ω/ℚ)`, as a finset. -/
noncomputable def stab (ρ : Ω) : Finset (Ω ≃ₐ[ℚ] Ω) := by
  classical exact Finset.univ.filter fun h => h ρ = ρ

lemma mem_stab (ρ : Ω) (h : Ω ≃ₐ[ℚ] Ω) : h ∈ stab Ω ρ ↔ h ρ = ρ := by
  classical simp [stab]

/-- `Gal(Ω/ℚ(ρ))` is the stabilizer. -/
noncomputable def galAtEquiv (ρ : Ω) : GalAt Ω ρ ≃ stab Ω ρ :=
  ((IntermediateField.adjoin ℚ {ρ}).fixingSubgroupEquiv.toEquiv.symm).trans
    { toFun := fun h => ⟨h.1, (mem_stab Ω ρ h.1).2 ((mem_fixingSubgroup_adjoin ρ h.1).1 h.2)⟩
      invFun := fun h => ⟨h.1, (mem_fixingSubgroup_adjoin ρ h.1).2 ((mem_stab Ω ρ h.1).1 h.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma galAtEquiv_apply (ρ : Ω) (σ : GalAt Ω ρ) (x : Ω) : ((galAtEquiv Ω ρ σ : stab Ω ρ) : Ω ≃ₐ[ℚ] Ω) x = σ x := by
  simp [galAtEquiv, IntermediateField.fixingSubgroupEquiv]

/-- `P_ρ` as the average over the stabilizer. -/
lemma avgP_eq_stab (ρ x : Ω) :
    avgP Ω ρ x = ((stab Ω ρ).card : ℚ)⁻¹ • ∑ h ∈ stab Ω ρ, h x := by
  rw [avgP]
  have hc : Fintype.card (GalAt Ω ρ) = (stab Ω ρ).card := by
    rw [Fintype.card_congr (galAtEquiv Ω ρ), Fintype.card_coe]
  rw [hc]
  congr 1
  rw [← Finset.sum_coe_sort (stab Ω ρ)]
  exact Fintype.sum_equiv (galAtEquiv Ω ρ) _ _ fun σ => (galAtEquiv_apply Ω ρ σ x).symm


lemma avgP_add (ρ x y : Ω) : avgP Ω ρ (x + y) = avgP Ω ρ x + avgP Ω ρ y := by
  simp only [avgP_eq_stab, map_add, Finset.sum_add_distrib, smul_add]

lemma avgP_smul (ρ : Ω) (q : ℚ) (x : Ω) : avgP Ω ρ (q • x) = q • avgP Ω ρ x := by
  simp only [avgP_eq_stab]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ => h.toLinearEquiv.map_smul q x

/-- A stabilizer element fixes `P_ρ x`. -/
lemma stab_avgP (ρ : Ω) (g : Ω ≃ₐ[ℚ] Ω) (hg : g ∈ stab Ω ρ) (x : Ω) : g (avgP Ω ρ x) = avgP Ω ρ x := by
  rw [avgP_eq_stab, show g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from g.toLinearEquiv.map_smul _ _, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun h => g * h) (fun h => g⁻¹ * h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [mem_stab] at hh ⊢
    rw [AlgEquiv.mul_apply, hh, (mem_stab Ω ρ g).1 hg]
  · intro h hh
    rw [mem_stab] at hh ⊢
    rw [AlgEquiv.mul_apply, hh, ← (mem_stab Ω ρ g).1 hg, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply, (mem_stab Ω ρ g).1 hg]
  · intro h _; simp
  · intro h _; simp
  · intro h _; rfl

lemma avgP_idem (ρ x : Ω) : avgP Ω ρ (avgP Ω ρ x) = avgP Ω ρ x := by
  rw [avgP_eq_stab Ω ρ (avgP Ω ρ x), Finset.sum_congr rfl (fun h hh => stab_avgP Ω ρ h hh x),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]
  have : 0 < (stab Ω ρ).card := Finset.card_pos.2 ⟨1, (mem_stab Ω ρ 1).2 rfl⟩
  exact_mod_cast this.ne'

/-- **Conjugation.** `g P_ρ = P_{gρ} g`. -/
lemma avgP_conj (g : Ω ≃ₐ[ℚ] Ω) (ρ x : Ω) : g (avgP Ω ρ x) = avgP Ω (g ρ) (g x) := by
  have hbij : ∀ h, h ∈ stab Ω ρ ↔ g * h * g⁻¹ ∈ stab Ω (g ρ) := fun h => by
    rw [mem_stab, mem_stab, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g⁻¹,
      inv_mul_cancel, AlgEquiv.one_apply]
    constructor
    · intro hh; rw [hh]
    · intro hh; simpa using congrArg g.symm hh
  have hcard : (stab Ω ρ).card = (stab Ω (g ρ)).card := by
    refine Finset.card_nbij' (fun h => g * h * g⁻¹) (fun h => g⁻¹ * h * g) ?_ ?_ ?_ ?_
    · intro h hh; exact (hbij h).1 hh
    · intro h hh
      have := (hbij (g⁻¹ * h * g)).2
      simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
      exact this hh
    · intro h _; simp [mul_assoc]
    · intro h _; simp [mul_assoc]
  rw [avgP_eq_stab, avgP_eq_stab, show g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from g.toLinearEquiv.map_smul _ _, map_sum, hcard]
  congr 1
  refine Finset.sum_nbij' (fun h => g * h * g⁻¹) (fun h => g⁻¹ * h * g) ?_ ?_ ?_ ?_ ?_
  · intro h hh; exact (hbij h).1 hh
  · intro h hh
    have := (hbij (g⁻¹ * h * g)).2
    simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
    exact this hh
  · intro h _; simp [mul_assoc]
  · intro h _; simp [mul_assoc]
  · intro h _
    simp only [AlgEquiv.mul_apply]
    rw [← AlgEquiv.mul_apply g⁻¹, inv_mul_cancel, AlgEquiv.one_apply]

end Risch.AlgC.M2
