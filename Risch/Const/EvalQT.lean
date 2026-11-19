import Risch.Const.QT
import Risch.Const.UniqK

/-!
# ADR 0039 M4: S7, evaluating `ℚ(c₁, …, cₖ₊₁)` at algebraically independent constants

**S7** `evalQT_exists` (signed off, ADR 0039 Appendix A): algebraically independent `γ` in a field
`C ⊇ ℚ` give a ring map `QT k →+* C` with `cᵢ ↦ γᵢ`. Proof: `QT k`'s indeterminates are the level's
generators (`cvar_eq_gens`), algebraically independent over `ℚ` and generating it
(`LvlK.algebraicIndependent_gens`, `LvlK.mem_of_gens`), so `QT k ≃ₐ[ℚ] ℚ(γ)` (Mathlib's
`AlgebraicIndependent.aevalEquivField` on both sides), followed by `ℚ(γ) ⊆ C`. S8–S8c (in `QT.lean`)
show the hypothesis is needed.
-/

namespace Risch.S2

open Risch Risch.Run

/-- `QT k`'s indeterminates are the level's generators. -/
theorem cvar_eq_gens : (k : ℕ) → (i : Fin (k + 1)) → cvar k i = LvlK.gens (K := ℚ) k i
  | 0, _ => rfl
  | k + 1, i => by
    change Fin.lastCases (motive := fun _ => LvlK ℚ (k + 1)) (LvlK.t k)
        (fun j => LvlK.up (cvar k j)) i =
      Fin.lastCases (motive := fun _ => LvlK ℚ (k + 1)) (LvlK.t k)
        (fun j => LvlK.up (LvlK.gens (K := ℚ) k j)) i
    congr 1
    funext j
    rw [cvar_eq_gens k j]

/-- **S7 (proved, M4).** At algebraically independent constants `γ` of a field `C ⊇ ℚ`, there is a
ring map `ℚ(c) → C` with `cᵢ ↦ γᵢ` (so a tower over `ℚ(c)` realizes over `ℚ(γ)`: F5's transfer). -/
theorem evalQT_exists {C : Type} [Field C] [CharZero C] (k : ℕ) (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) : ∃ ρ : QT k →+* C, ∀ i, ρ (cvar k i) = γ i := by
  have hg : AlgebraicIndependent ℚ (LvlK.gens (K := ℚ) k) := by
    have h := LvlK.algebraicIndependent_gens (K₀ := ℚ) k
    have e : LvlK.algK (K₀ := ℚ) k = (inferInstance : Algebra ℚ (LvlK ℚ k)) :=
      Subsingleton.elim _ _
    rw [e] at h
    exact h
  have htop : IntermediateField.adjoin ℚ (Set.range (LvlK.gens (K := ℚ) k)) = ⊤ :=
    adjoin_range_comp_gensK (C := ℚ) (RingHom.id (LvlK ℚ k))
      (fun c => ⟨c, (eq_ratCast _ c).trans (eq_ratCast (LvlK.cst (K := ℚ) k) c).symm⟩)
      (by rw [RingHom.coe_id, Set.range_id]; exact IntermediateField.adjoin_univ ℚ _)
  let F := IntermediateField.adjoin ℚ (Set.range γ)
  let y : Fin (k + 1) → F := fun i => ⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hy : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp F.val hγ
  have hyt : IntermediateField.adjoin ℚ (Set.range y) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    let A := IntermediateField.adjoin ℚ (Set.range y)
    have hle : F ≤ A.map F.val := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩)
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have : w = z := Subtype.ext hwz
    exact this ▸ hw
  let e : LvlK ℚ k ≃ₐ[ℚ] F := algEquivOfIndep hg hy htop hyt
  refine ⟨F.val.toRingHom.comp e.toRingEquiv.toRingHom, fun i => ?_⟩
  change ((e (cvar k i) : F) : C) = γ i
  rw [cvar_eq_gens, algEquivOfIndep_apply hg hy htop hyt i]

/-- **(proved from S7 and `exists_realizationK`; v2 M-4)** over `QT k`, a realization exists over
any `C` with `k + 1` algebraically independent elements (transcendence degree `≥ k + 1`). Over
`C = ℚ̄` there is none (no `QT k →+* ℚ̄`: S8's `evalQT_none`), and S10 over `QT k` is vacuous there,
correctly. -/
theorem exists_realizationK_QT (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : IsRegularTowerK T)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (RealizationK T C L) := by
  obtain ⟨κ, -⟩ := evalQT_exists k γ hγ
  obtain ⟨L, i1, i2, i3, ρ, -⟩ := exists_realizationK T hT C κ
  exact ⟨L, i1, i2, i3, ⟨ρ⟩⟩

end Risch.S2
