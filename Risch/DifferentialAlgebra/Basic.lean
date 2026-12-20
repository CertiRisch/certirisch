import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.FieldTheory.Differential.Liouville
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Risch.Lint.DroppedHyp

/-!
# Differential fields: the first definitions

This file sets up the vocabulary used by the rest of the development:

* `Differential K`: Mathlib's typeclass for a derivation `K → K` over `ℤ`;
* `x′`: the derivation, as scoped notation (from Mathlib);
* `Constants K`: the subfield `ker D`.

We use Mathlib's `Differential` rather than a custom `Derivation K K K`.  The
latter is degenerate: `Derivation K K K` is `K`-linear and hence zero, because
the algebra map `K → K` is the identity.  The correct base ring for a
derivation on a field is `ℤ` (equivalently `ℚ` in characteristic zero), which
is exactly what `Differential` provides.

Everything else (monomials, towers, the Risch algorithm) is built on top of
these definitions.  Mathlib already supplies `Differential.logDeriv`,
`DifferentialAlgebra`, and the `IsLiouville` predicate; we reuse them.
-/

namespace Risch

open scoped Differential

variable {K : Type*} [Field K] [Differential K]

/-- The **constant field** of a differential field: the kernel of the
derivation. -/
def Constants (K : Type*) [Field K] [Differential K] : Subfield K where
  carrier := {x | x′ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  neg_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Derivation.leibniz]
    simp [hx, hy]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [Derivation.leibniz_inv]
    simp [hx]

@[simp]
lemma mem_constants_iff {x : K} : x ∈ Constants K ↔ x′ = 0 := Iff.rfl

/-- A constant is fixed by the derivation. -/
lemma Constants.deriv_eq_zero {x : K} (hx : x ∈ Constants K) : x′ = 0 := hx

/-- **S9.** The constant field is algebraically closed (ADR 0004). -/
def ConstantsAlgClosed (F : Type*) [Field F] [Differential F] : Prop :=
  IsAlgClosed (Risch.Constants F)

/-- The derivation kills integers. -/
@[simp]
lemma deriv_intCast (n : ℤ) : (n : K)′ = 0 := by
  simp

/-- The derivation kills natural-number constants. -/
@[simp]
lemma deriv_natCast (n : ℕ) : (n : K)′ = 0 := by
  simp

end Risch
