import Risch.DifferentialAlgebra.Basic

/-!
# The derivation on a `D`-stable intermediate field (ADR 0004, S6, T9)

`restrictDifferential B hB` restricts `L`'s derivation to an intermediate
field `B` closed under it. It is a **`@[reducible] def`, not an instance**:
Mathlib already has an instance on finite-dimensional intermediate fields
(`Differential.differentialFiniteDimensional`), and two instances would make
elaborations disagree. Use it through `letI`, and only on fields where
Mathlib's instance does not apply: split into algebraic and transcendental
cases *before* any `letI` (ADR 0004 D6, "the `letI` pitfall").
`restrictDifferential_eq_finiteDimensional` shows the two agree when both
apply.

`adjoin_deriv_mem`: `F⟮S⟯` is closed under `D` when every `s ∈ S` has
`s′ ∈ F⟮S⟯` (`F` is closed under `D` by `DifferentialAlgebra F L`).
-/

namespace Risch

open scoped Differential

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]

/-- **S6.** `L`'s derivation, restricted to a `D`-stable intermediate field. -/
@[reducible] noncomputable def restrictDifferential (B : IntermediateField F L)
    (hB : ∀ x ∈ B, x′ ∈ B) : Differential B :=
  ⟨@Derivation.mk ℤ B B _ _ _ (Ring.toIntAlgebra B) (Semiring.toModule)
    (AddCommGroup.toIntModule B)
    (AddMonoidHom.toIntLinearMap
      { toFun := fun x => ⟨(x : L)′, hB x x.2⟩
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp })
    (by ext; simp) (by
      intro x y
      ext
      simp [Derivation.leibniz, smul_eq_mul])⟩

/-- The restricted derivation agrees with `L`'s. -/
@[simp] lemma coe_restrictDifferential_deriv (B : IntermediateField F L)
    (hB : ∀ x ∈ B, x′ ∈ B) (x : B) :
    letI := restrictDifferential B hB
    ((x′ : B) : L) = (x : L)′ := rfl

/-- With the restricted derivation, `L` is a differential `B`-algebra. -/
lemma differentialAlgebra_restrict_top (B : IntermediateField F L) (hB : ∀ x ∈ B, x′ ∈ B) :
    letI := restrictDifferential B hB
    DifferentialAlgebra B L :=
  letI := restrictDifferential B hB
  ⟨fun _ => rfl⟩

variable [Differential F] [DifferentialAlgebra F L]

/-- With the restricted derivation, `B` is a differential `F`-algebra. -/
lemma differentialAlgebra_restrict (B : IntermediateField F L) (hB : ∀ x ∈ B, x′ ∈ B) :
    letI := restrictDifferential B hB
    DifferentialAlgebra F B :=
  letI := restrictDifferential B hB
  ⟨fun a => Subtype.ext (by
    change ((algebraMap F L a))′ = algebraMap F L a′
    exact DifferentialAlgebra.deriv_algebraMap a)⟩

/-- `F⟮S⟯` is closed under `D` if each `s ∈ S` has `s′ ∈ F⟮S⟯`. -/
lemma adjoin_deriv_mem (S : Set L) (hS : ∀ s ∈ S, s′ ∈ IntermediateField.adjoin F S) :
    ∀ x ∈ IntermediateField.adjoin F S, x′ ∈ IntermediateField.adjoin F S := by
  set B := IntermediateField.adjoin F S
  -- the elements of `B` whose derivative is in `B` form an intermediate field
  let C : IntermediateField F L :=
    { carrier := {x | x ∈ B ∧ x′ ∈ B}
      mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha hb') (mul_mem hb ha')⟩
      add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        rw [Derivation.map_add]
        exact add_mem ha' hb'⟩
      algebraMap_mem' := fun a => ⟨IntermediateField.algebraMap_mem _ a, by
        rw [DifferentialAlgebra.deriv_algebraMap]
        exact IntermediateField.algebraMap_mem _ _⟩
      inv_mem' := fun x ⟨hx, hx'⟩ => ⟨inv_mem hx, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) hx'⟩ }
  have hle : B ≤ C := IntermediateField.adjoin_le_iff.mpr fun s hs =>
    ⟨IntermediateField.subset_adjoin F S hs, hS s hs⟩
  exact fun x hx => (hle hx).2

/-- **Agreement with Mathlib** on a finite-dimensional `B` (the `letI`
pitfall cannot produce two different derivations). -/
theorem restrictDifferential_eq_finiteDimensional [CharZero F] (B : IntermediateField F L)
    [FiniteDimensional F B] (hB : ∀ x ∈ B, x′ ∈ B) :
    restrictDifferential B hB = Differential.differentialFiniteDimensional F B := by
  have h := (Differential.uniqueDifferentialAlgebraFiniteDimensional (F := F) (K := B)).uniq
    ⟨restrictDifferential B hB, differentialAlgebra_restrict B hB⟩
  exact congrArg Subtype.val h

end Risch
