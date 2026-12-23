import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Algebraic.Generic.Hyp.Laurent

universe u

/-!
# Generic declarations from `Family`

The declarations of `Risch.GCInt.Family` (ADR 0032 stage GI2: residue-free Liouville over an abstract family of
places) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They
live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GCInt
open Risch Risch.Hyp Risch.Hyp.Laurent Polynomial HahnSeries
open scoped Differential
variable {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]

/-- **A place** of `L` over `Ck` (base-agnostic): a ring hom into `Ck⸨t⸩` fixing `Ck`, compatible with
the derivation through a nonzero factor `w`. -/
structure DPlace (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra Ck L] where
  φ : L →+* LaurentSeries Ck
  φ_C : ∀ k : Ck, φ (algebraMap Ck L k) = HahnSeries.C k
  w : LaurentSeries Ck
  w_ne : w ≠ 0
  deriv : ∀ z : L, ld (φ z) = φ (z′) * w

end Risch.GCInt

set_option linter.unusedSectionVars false
namespace Risch.GCInt
open Risch Risch.Hyp Risch.Hyp.Laurent Polynomial HahnSeries
open scoped Differential
variable {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
namespace DPlace
variable (p : DPlace Ck L)

/-- The residue of `z dx` at `p`: the coefficient of `t⁻¹` in `φ(z)·w`. -/
noncomputable def res (z : L) : Ck := Laurent.res (p.φ z * p.w)

lemma res_add (z z' : L) : p.res (z + z') = p.res z + p.res z' := by
  rw [res, res, res, map_add, add_mul, Laurent.res_add]

lemma res_const_mul (k : Ck) (z : L) : p.res (algebraMap Ck L k * z) = k * p.res z := by
  rw [res, res, map_mul, p.φ_C, mul_assoc, Laurent.res_smul]

lemma res_sum {ι : Type*} (s : Finset ι) (z : ι → L) : p.res (∑ i ∈ s, z i) = ∑ i ∈ s, p.res (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [res, map_zero, zero_mul]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]

/-- `res_p(v′ dx) = 0`. -/
lemma res_deriv (v : L) : p.res (v′) = 0 := by
  rw [res, ← p.deriv, Laurent.res_deriv]

/-- `res_p(u′/u dx) = ord_p(u)`. -/
lemma res_logDeriv {u : L} (hu : u ≠ 0) : p.res (u′ / u) = ((p.φ u).order : Ck) := by
  have hφ : p.φ u ≠ 0 := (_root_.map_ne_zero _).mpr hu
  rw [res, map_div₀, div_mul_eq_mul_div, ← p.deriv, Laurent.res_logDeriv hφ]

end DPlace
end Risch.GCInt

set_option linter.unusedSectionVars false
namespace Risch.GCInt
open Risch Risch.Hyp Risch.Hyp.Laurent Polynomial HahnSeries
open scoped Differential
variable {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]

/-- The constants of `L` are `Ck` (algebraically closed), so `L` has algebraically closed constants. -/
lemma constantsAlgClosed_of [IsAlgClosed Ck] (hk : ∀ k : Ck, (algebraMap Ck L k)′ = 0)
    (hc : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range) : ConstantsAlgClosed L := by
  have hmem : ∀ k : Ck, algebraMap Ck L k ∈ Constants L := fun k => by
    rw [mem_constants_iff]; exact hk k
  let φ : Ck →+* Constants L := (algebraMap Ck L).codRestrict (Constants L) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap Ck L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨k, hk⟩ := hc z.1 z.2
    exact ⟨k, Subtype.ext hk⟩
  exact IsAlgClosed.of_ringEquiv Ck (Constants L) (RingEquiv.ofBijective φ hbij)

end Risch.GCInt
