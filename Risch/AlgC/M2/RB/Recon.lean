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

end Risch.AlgC.M2
