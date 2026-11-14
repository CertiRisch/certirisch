import Risch.ChangeGen
import Risch.Examples.Gaussian
import Risch.G0.Exists

/-!
# Tests for `Risch/ChangeGen.lean` (rule 9: sanity tests and negative controls)

**Sanity (non-vacuity), on non-trivial data:**
* P1: `identity_scale` and `hasLF_scale_iff` with a non-constant scale `s = (−2x)⁻¹` in the
  Gaussian model `G = C(x)(t)`, `t′ = −2x·t`, whose derivation is not zero.
* P2: the realization transfer on ADR 0020 milestone 2's real substitution `x ↦ x²`
  (`σ = (2x)⁻¹`), in the target form: the chain-rule hypothesis holds for every `ψ` with
  `(ψ x)′ = 1`, and such a `ψ` exists (`toR0` into `ℚ(x)`); then `imageHom` respects the
  derivation.
* P3: the algebraic-step builder on the same data: `x` is algebraic over the image field
  `ℚ⟮x²⟯` and generates `Scaled ℚ(x) σ` over it, so `towerOfAlgebraic` applies.

**Negative controls (each hypothesis is needed):**
* N1: `identity_scale` is false without `s ≠ 0` (at `s = 0`).
* N2: `hasLF_scale_iff` is false without `s ≠ 0`.
* N3: the factor `s` in `g = s·f` is needed: in `Scaled G (−2x)⁻¹`, `t` itself is a derivative,
  but `t` has no Liouville form in `G` (H6).
* N4: the tower hypothesis is needed: over `M = G(T)`, `T′ = t` (not an elementary extension of
  `G`), `t` has an elementary integral, but over `G` it has none (H6c). So the descent
  (`anyConstants_of_tower`, and with it `changeGen_tower`) fails without a tower.
-/

namespace Risch.ChangeGen.Test

open Polynomial Risch Risch.G0 Risch.Hyp Risch.ChangeGen
open scoped Differential Risch

universe u

set_option linter.unusedSectionVars false

section Gaussian

variable (C : Type u) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

/-- The Gaussian model `C(x)(t)`, `t′ = −2x·t`. -/
abbrev G := MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X)

/-- Its generator `t`. -/
noncomputable abbrev tG : G C := MonomialExt.t

/-- `a = −2x` in `G`. -/
noncomputable abbrev aG : G C := algebraMap (RatFunc C) (G C) (-2 * RatFunc.X)

lemma tG_deriv : (tG C)′ = aG C * tG C := MonomialExt.deriv_t_of_eq_C_mul_X rfl

lemma aG_ne_zero : aG C ≠ 0 := by
  rw [aG, map_ne_zero_iff _ (algebraMap (RatFunc C) (G C)).injective]
  exact mul_ne_zero (by norm_num) RatFunc.X_ne_zero

lemma tG_ne_zero : tG C ≠ 0 := (MonomialExt.transcendental_t _).ne_zero

/-- `t` has no Liouville form in `G` (H6, through H8). -/
lemma not_hasLF_tG : ¬ HasLF (G C) (tG C) := fun h =>
  gaussian_not_elementary_model C (hasElementaryIntegral_of_hasLF h)

/-! ### P1: the scaling lemmas on a non-zero derivation, with a non-constant scale -/

/-- P1a: `t′ = −2x·t` is a derivative in `G`, so `s·t′` is one in `Scaled G s` for
`s = (−2x)⁻¹` (through `identity_scale`, not by unfolding). -/
example : (Scaled.of ((aG C)⁻¹ * (tG C)′) : Scaled (G C) (aG C)⁻¹) =
    ∑ _i ∈ (∅ : Finset Unit), Scaled.of (0 : G C) *
      Differential.logDeriv (Scaled.of (0 : G C) : Scaled (G C) (aG C)⁻¹) +
    (Scaled.of (tG C) : Scaled (G C) (aG C)⁻¹)′ :=
  (identity_scale (inv_ne_zero (aG_ne_zero C)) ∅ (fun _ => 0) (fun _ => 0) (tG C) _).mpr
    (by simp)

/-- P1b: `hasLF_scale_iff` turns H6 into a statement about `Scaled G s`: `s·t` has no Liouville
form there, for the non-constant `s = (−2x)⁻¹`. -/
example : ¬ HasLF (Scaled (G C) (aG C)⁻¹) (Scaled.of ((aG C)⁻¹ * tG C)) := fun h =>
  not_hasLF_tG C ((hasLF_scale_iff (inv_ne_zero (aG_ne_zero C)) _).mp h)

/-! ### Negative controls N1–N3 -/

/-- N1: without `s ≠ 0`, `identity_scale` fails (at `s = 0`, `f = 1`, `v = 0`). -/
example : ¬ (((Scaled.of (0 * 1 : G C) : Scaled (G C) 0) =
      ∑ _i ∈ (∅ : Finset Unit), Scaled.of (0 : G C) *
        Differential.logDeriv (Scaled.of (0 : G C) : Scaled (G C) 0) +
      (Scaled.of (0 : G C) : Scaled (G C) 0)′) ↔
    (1 : G C) = ∑ _i ∈ (∅ : Finset Unit), (0 : G C) * Differential.logDeriv (0 : G C) +
      (0 : G C)′) := by
  intro h
  have : (1 : G C) = 0 := by
    have h1 := h.mp (Scaled.val_injective _ (by simp))
    simp at h1
  exact one_ne_zero this

/-- N2: without `s ≠ 0`, `hasLF_scale_iff` fails: at `s = 0`, `0·t = 0` has a Liouville form,
`t` has none. -/
example : ¬ (HasLF (Scaled (G C) 0) (Scaled.of (0 * tG C)) ↔ HasLF (G C) (tG C)) := by
  intro h
  apply not_hasLF_tG C
  refine h.mp ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, map_zero, zero_add]
  rfl

/-- N3: the factor `s` is needed. In `Scaled G s`, `s = (−2x)⁻¹`, the unscaled `t` is a
derivative (`(of t)′ = of (s·t′) = of t`), but `t` has no Liouville form in `G`. So
"`HasLF (Scaled L s) (of f) ↔ HasLF L f`" is false, and `g = s·f` cannot be weakened to
`g = f`. -/
example : HasLF (Scaled (G C) (aG C)⁻¹) (Scaled.of (tG C)) ∧ ¬ HasLF (G C) (tG C) := by
  refine ⟨⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim,
    Scaled.of (tG C), ?_⟩, not_hasLF_tG C⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  apply Scaled.val_injective
  rw [Scaled.val_deriv, tG_deriv, ← mul_assoc, inv_mul_cancel₀ (aG_ne_zero C), one_mul]

end Gaussian

/-! ### N4: the tower hypothesis is needed -/

section Tower

variable (C : Type u) [Field C] [CharZero C] [IsAlgClosed C] [Differential C]
  [Fact (∀ c : C, c′ = 0)]

/-- `M = G(T)`, `T′ = t`. -/
abbrev MT := MonomialExt (G C) (Polynomial.C (tG C))

/-- Every field is an elementary tower over itself (no generators). -/
noncomputable def selfTower (K : Type u) [Field K] [Differential K] : ElementaryTower K K where
  n := 0
  gen := Fin.elim0
  elementary := fun i => i.elim0
  top := by
    apply top_le_iff.mp
    intro z _
    exact IntermediateField.algebraMap_mem _ z

/-- N4: over `M = G(T)` the element `t` has an elementary integral (`T`; `M` itself, no
generators), while over `G` it has none, with or without new constants (H6c). Hence the descent
`HasElementaryIntegralAnyConstants M (t) → HasElementaryIntegralAnyConstants G t` needs its
tower hypothesis (`M / G` is not elementary), and so does `changeGen_tower`. -/
example : HasElementaryIntegralAnyConstants (MT C) (algebraMap (G C) (MT C) (tG C)) ∧
    ¬ HasElementaryIntegralAnyConstants (G C) (tG C) := by
  refine ⟨⟨MT C, inferInstance, inferInstance, inferInstance, ⟨fun _ => rfl⟩,
    ⟨selfTower (MT C)⟩, MonomialExt.t, ?_⟩, gaussian_not_elementary_model_anyConstants C⟩
  rw [MonomialExt.deriv_t_of_eq_C rfl]
  rfl

end Tower

/-! ### P2, P3: the realization transfer on `x ↦ x²` -/

section Square

lemma one_le_degX_sq : 1 ≤ degX (Lvl.x 0 ^ 2 : Lvl 0) := by decide +kernel

/-- `x ↦ x²` on level 0 (G0's `substHom`; the side condition by `decide +kernel`). -/
noncomputable def sqHom : Lvl 0 →+* Lvl 0 := substHom (Lvl.x 0 ^ 2) one_le_degX_sq

lemma sqHom_x : sqHom (Lvl.x 0) = Lvl.x 0 ^ 2 := subst_x _ one_le_degX_sq

variable {M : Type} [Field M] [CharZero M] [Differential M]

lemma constQ (c : ℚ) : (algebraMap ℚ M c)′ = 0 := by
  rw [eq_ratCast (algebraMap ℚ M) c]; exact derivation_ratCast _ c

/-- P2a: the chain-rule hypothesis of the realization transfer, for `Φ = ψ ∘ (x ↦ x²)` and
`σ = (2·ψ x)⁻¹`, in the target form (`A = M`, `ρ = id`). -/
lemma sq_intertwines (ψ : Lvl 0 →+* M) (hx : (ψ (Lvl.x 0))′ = 1) (hx0 : ψ (Lvl.x 0) ≠ 0)
    (a : Lvl 0) :
    (ψ.comp sqHom) (Tower.base.D a) =
      (2 * ψ (Lvl.x 0))⁻¹ * ((ψ.comp sqHom) a)′ := by
  rw [chain_rule0 (ψ.comp sqHom) a, RingHom.comp_apply, RingHom.comp_apply, sqHom_x, map_pow,
    Derivation.leibniz_pow, hx]
  field_simp
  ring

/-- P2b: hence `imageHom` (into `ℚ⟮ψ(x²)⟯`-generated image field of `Scaled M (2ψx)⁻¹`) respects
the derivation. -/
example (ψ : Lvl 0 →+* M) (hx : (ψ (Lvl.x 0))′ = 1) (hx0 : ψ (Lvl.x 0) ≠ 0) (a : Lvl 0) :
    letI := restrictDifferential _ (imageField_stable (C := ℚ) constQ (fun z : M => z′) Tower.base.D (RingHom.id M)
      (fun _ => rfl) (ψ.comp sqHom) (2 * ψ (Lvl.x 0))⁻¹ (sq_intertwines ψ hx hx0))
    imageHom (C := ℚ) (RingHom.id M) (ψ.comp sqHom) (2 * ψ (Lvl.x 0))⁻¹ (Tower.base.D a) =
      (imageHom (RingHom.id M) (ψ.comp sqHom) (2 * ψ (Lvl.x 0))⁻¹ a)′ :=
  imageHom_deriv constQ _ _ _ (fun _ => rfl) _ _ (sq_intertwines ψ hx hx0) a

/-- P2c: such a `ψ` exists: `toR0 : Lvl 0 →+* ℚ(x)` with `x′ = 1`, `x ≠ 0`. -/
example :
    letI : Differential ℚ := ⟨0⟩
    letI : Fact (∀ c : ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    (toR0 (Lvl.x 0))′ = 1 ∧ toR0 (Lvl.x 0) ≠ 0 := by
  let _ : Differential ℚ := ⟨0⟩
  have : Fact (∀ c : ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  rw [toR0_x]
  exact ⟨deriv_X, RatFunc.X_ne_zero⟩

/-- P3: on the same data, `x` (read in `Scaled M σ`) is algebraic over the image field, a root of
`Y² − x²` with `x² = ψ(sqHom x) ∈ B`; so `towerOfAlgebraic` applies to `[x]` once `x` generates
(`M = ℚ⟮ψ x⟯`). -/
example (ψ : Lvl 0 →+* M) (σ : M) (hgen : IntermediateField.adjoin ℚ {ψ (Lvl.x 0)} = ⊤) :
    Nonempty (ElementaryTower (imageField (C := ℚ) (RingHom.id M) (ψ.comp sqHom) σ)
      (Scaled M σ)) := by
  set B := imageField (C := ℚ) (RingHom.id M) (ψ.comp sqHom) σ
  set t : Scaled M σ := Scaled.of (ψ (Lvl.x 0)) with ht
  have hsq : t ^ 2 ∈ B := by
    have : t ^ 2 = Scaled.of ((ψ.comp sqHom) (Lvl.x 0)) := by
      apply Scaled.val_injective
      simp [t, sqHom_x, pow_two]
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨Lvl.x 0, rfl⟩
  have halg : IsAlgebraic B t := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨t ^ 2, hsq⟩, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
    · simp
  refine ⟨towerOfAlgebraic B [t] (by simpa using halg) ?_⟩
  -- `t` generates `Scaled M σ` over `B`: already over `ℚ`, from `hgen`
  apply top_le_iff.mp
  intro z _
  have hz := G0.adjoin_image (RingEquiv.refl ℚ) (Scaled.ringEquiv σ).symm (fun _ => rfl)
    {ψ (Lvl.x 0)}
  rw [hgen] at hz
  have hzmem : z ∈ (IntermediateField.adjoin ℚ ((Scaled.ringEquiv σ).symm ''
      {ψ (Lvl.x 0)}) : Set (Scaled M σ)) := by
    rw [hz]; exact ⟨z.val, trivial, rfl⟩
  have hle : IntermediateField.adjoin ℚ ((Scaled.ringEquiv σ).symm '' {ψ (Lvl.x 0)}) ≤
      (IntermediateField.adjoin B {z | z ∈ [t]}).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨y, rfl, rfl⟩
    exact IntermediateField.subset_adjoin B _ (by simp [t])
  exact hle hzmem

end Square

end Risch.ChangeGen.Test
