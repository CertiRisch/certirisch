import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Differential fields: the first definitions

This file sets up the vocabulary used by the rest of the development:

* `HasDerivation K`: a chosen derivation `K → K` on a field `K`;
* `D`: the derivation, as scoped notation;
* `Constants K`: the subfield `ker D`.

Everything else (monomials, towers, Liouville's theorem) is built on top of
these definitions. The file deliberately contains no mathematical content
beyond the closure of the constants under field operations.
-/

namespace Risch

variable {K : Type*} [Field K]

/-- A differential field: a field equipped with a derivation into itself.

Mathlib's `Derivation K K K` already provides additivity, the Leibniz rule,
and `K`-linearity. We only add the field-level packaging. -/
class HasDerivation (K : Type*) [Field K] where
  /-- The chosen derivation. -/
  deriv : Derivation K K K

/-- The derivation of a differential field. -/
scoped notation "D" => HasDerivation.deriv

namespace HasDerivation

variable [HasDerivation K]

/-- The derivation is additive. -/
lemma map_add (x y : K) : D (x + y) = D x + D y :=
  Derivation.map_add _ _ _

/-- The derivation kills zero. -/
@[simp]
lemma map_zero : D (0 : K) = 0 :=
  Derivation.map_zero _

/-- The derivation kills one. -/
@[simp]
lemma map_one : D (1 : K) = 0 :=
  Derivation.map_one_eq_zero _

/-- The Leibniz rule, in the orientation used throughout this development. -/
lemma leibniz (x y : K) : D (x * y) = D x * y + x * D y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivation kills natural-number constants. -/
lemma map_natCast (n : ℕ) : D (n : K) = 0 :=
  Derivation.map_natCast («D» := HasDerivation.deriv (K := K)) n

/-- The derivation kills numeral constants.  This is a separate lemma because
`Derivation.map_natCast` matches `Nat.cast n` and not the literal
`OfNat.ofNat n`. -/
@[simp]
lemma map_ofNat (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : K) = 0 := by
  rw [← Nat.cast_ofNat]
  exact map_natCast n

/-- The derivation kills integers. -/
lemma map_intCast (n : ℤ) : D (n : K) = 0 := by
  simp

end HasDerivation

open HasDerivation

/-- The **constant field** of a differential field: the kernel of the
derivation. -/
def Constants (K : Type*) [Field K] [HasDerivation K] : Subfield K where
  carrier := {x | D x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [HasDerivation.map_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [map_neg, hx, neg_zero]
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [leibniz, hx, hy, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp [Derivation.leibniz_inv, hx]

@[simp]
lemma mem_constants_iff {x : K} [HasDerivation K] :
    x ∈ Constants K ↔ D x = 0 := Iff.rfl

/-- A constant is fixed by the derivation. -/
lemma Constants.deriv_eq_zero {x : K} [HasDerivation K] (hx : x ∈ Constants K) :
    D x = 0 := hx

end Risch
