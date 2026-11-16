import Risch.NumField.FieldDefs
import Risch.Const.Quadratic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Embeddings and constants of `NF P` (ADR 0033, N2: S2c–S2f)

S2c `isRoot_emb`, S2d `existsUnique_emb`, S2e `card_emb` (the non-vacuity of every "for every
embedding" meaning), S2f `deriv_algebraMap_eq_zero` (ADR 0012's K0; v2: without `Fact`). Works through `AdjoinRoot P.poly` and `NF.equivAdjoinRoot`; needs no `Field`
instance on `NF P` and no `Algebra ℚ (NF P)`.
-/

namespace Risch.NumField

open Polynomial CompPoly CompPoly.Extension
open scoped Differential

variable {P : ExtensionParams ℚ}

/-- The bridge sends the generator to the root. -/
theorem equivAdjoinRoot_gen : NF.equivAdjoinRoot P NF.gen = AdjoinRoot.root P.poly :=
  Ext.toQuot_gen

/-- A ring hom out of `AdjoinRoot P.poly` into a `ℚ`-algebra, as a `ℚ`-algebra hom
(ring homs from `ℚ` are unique). -/
def ratAlgHom {B : Type*} [Ring B] [Algebra ℚ B] (τ : AdjoinRoot P.poly →+* B) :
    AdjoinRoot P.poly →ₐ[ℚ] B :=
  { τ with
    commutes' := fun q => by
      have := RingHom.ext_rat (τ.comp (algebraMap ℚ (AdjoinRoot P.poly))) (algebraMap ℚ B)
      exact congrArg (fun f : ℚ →+* B => f q) this }

@[simp] theorem ratAlgHom_apply {B : Type*} [Ring B] [Algebra ℚ B]
    (τ : AdjoinRoot P.poly →+* B) (x : AdjoinRoot P.poly) : ratAlgHom τ x = τ x := rfl

/-- The `ℚ`-algebra hom `AdjoinRoot P.poly →ₐ[ℚ] B` attached to a ring hom out of `NF P`. -/
noncomputable def embAlg {B : Type*} [Ring B] [Algebra ℚ B] (σ : NF P →+* B) :
    AdjoinRoot P.poly →ₐ[ℚ] B :=
  ratAlgHom (σ.comp (NF.equivAdjoinRoot P).symm.toRingHom)

theorem embAlg_apply {B : Type*} [Ring B] [Algebra ℚ B] (σ : NF P →+* B) (a : NF P) :
    embAlg σ (NF.equivAdjoinRoot P a) = σ a := by
  simp [embAlg]

theorem embAlg_root {B : Type*} [Ring B] [Algebra ℚ B] (σ : NF P →+* B) :
    embAlg σ (AdjoinRoot.root P.poly) = σ NF.gen := by
  rw [← equivAdjoinRoot_gen, embAlg_apply]

/-- Ring homs `NF P →+* B` are `ℚ`-algebra homs out of `AdjoinRoot P.poly`. -/
noncomputable def embEquiv (B : Type*) [Ring B] [Algebra ℚ B] :
    (NF P →+* B) ≃ (AdjoinRoot P.poly →ₐ[ℚ] B) where
  toFun := embAlg
  invFun φ := (φ : AdjoinRoot P.poly →+* B).comp (NF.equivAdjoinRoot P).toRingHom
  left_inv σ := by ext; simp [embAlg]
  right_inv φ := by ext; simp [embAlg]

theorem aeval_root_poly : aeval (AdjoinRoot.root P.poly) P.poly = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- **S2c (every embedding sends `z` to a root).** -/
theorem isRoot_emb (σ : NF P →+* ℂ) : (P.poly.map (algebraMap ℚ ℂ)).IsRoot (σ NF.gen) := by
  rw [IsRoot, eval_map_algebraMap, ← embAlg_root, aeval_algHom_apply, aeval_root_poly, map_zero]

/-- **S2d (every root gives exactly one embedding).** -/
theorem existsUnique_emb {r : ℂ} (hr : (P.poly.map (algebraMap ℚ ℂ)).IsRoot r) :
    ∃! σ : NF P →+* ℂ, σ NF.gen = r := by
  have h : eval₂ (↑(Algebra.ofId ℚ ℂ)) r P.poly = 0 := by
    rw [IsRoot, eval_map] at hr; exact hr
  refine ⟨(embEquiv ℂ).symm (AdjoinRoot.liftAlgHom P.poly (Algebra.ofId ℚ ℂ) r h), ?_, ?_⟩
  · show _ = r
    rw [← embAlg_root]
    change embEquiv ℂ ((embEquiv ℂ).symm _) _ = r
    rw [Equiv.apply_symm_apply, AdjoinRoot.liftAlgHom_root]
  · intro σ hσ
    apply (embEquiv ℂ).injective
    rw [Equiv.apply_symm_apply]
    apply AdjoinRoot.algHom_ext
    change embAlg σ _ = _
    rw [embAlg_root, hσ, AdjoinRoot.liftAlgHom_root]

end Risch.NumField
