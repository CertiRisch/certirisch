import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Rational.Derivation
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Tower.Uniqueness

universe u

/-!
# Generic declarations from `EmbedFib`

The declarations of `Risch.GCInt.EmbedFib` (ADR 0032 stage GI3: the family's embeddings at a witnessed fibre (bad
fibres and `∞`)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they
use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC

/-- In characteristic `0`, an algebraically closed field has `e` distinct `e`-th roots of unity. -/
lemma card_nthRootsFinset_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {e : ℕ} (he : 0 < e) :
    (nthRootsFinset e (1 : K)).card = e := by
  classical
  have hsep : (X ^ e - C (1 : K)).Separable :=
    separable_X_pow_sub_C (1 : K) (by exact_mod_cast he.ne') one_ne_zero
  rw [nthRootsFinset, Multiset.toFinset_card_of_nodup (by
      rw [nthRoots]; exact nodup_roots hsep), nthRoots, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_X_pow_sub_C]

end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC
section Emb
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma zeta_ne {e : ℕ} {ζ : Ck} (hζ : ζ ∈ nthRootsFinset e (1 : Ck)) (he : 0 < e) : ζ ≠ 0 := by
  rw [mem_nthRootsFinset he] at hζ
  rintro rfl; rw [zero_pow he.ne'] at hζ; exact zero_ne_one hζ

end Emb
end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC
section Count

lemma all_eq_of_sum {β : Type*} (S : Finset β) (f : β → ℕ) (n : ℕ) (hle : ∀ b ∈ S, f b ≤ n)
    (hsum : ∑ b ∈ S, f b = S.card * n) : ∀ b ∈ S, f b = n := by
  intro b hb
  by_contra hne
  have hlt : ∑ b ∈ S, f b < ∑ _b ∈ S, n :=
    Finset.sum_lt_sum hle ⟨b, hb, lt_of_le_of_ne (hle b hb) hne⟩
  rw [Finset.sum_const, smul_eq_mul] at hlt
  omega

end Count
end Risch.GCInt
