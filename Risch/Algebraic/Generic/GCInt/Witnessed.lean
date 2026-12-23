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
import Risch.Algebraic.Generic.Hyp.Places

universe u

/-!
# Generic declarations from `Witnessed`

The declarations of `Risch.GCInt.Witnessed` (ADR 0032 stage GI2: the witnessed places (Decisions 4)) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly
namespace Risch.GCInt
open Risch.GC Risch.Hyp

/-- A ring hom on coefficients, as a ring hom of Laurent series. -/
noncomputable def lmap {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun z := HahnSeries.map z ρ
  map_one' := HahnSeries.map_one (ρ : R →*₀ S)
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* S)
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add (ρ : R →+ S)

lemma lmap_coeff {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (z : LaurentSeries R) (n : ℤ) :
    (lmap ρ z).coeff n = ρ (z.coeff n) := HahnSeries.map_coeff ..

/-- **Over an algebraically closed field, a non-constant Laurent series is transcendental.** -/
lemma isTransc_of_ne_C {Ck : Type u} [Field Ck] [IsAlgClosed Ck] {s : LaurentSeries Ck}
    (h : ∀ r : Ck, s ≠ algebraMap Ck _ r) : IsTransc s := by
  intro p hp
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree, map_mul,
    aeval_C, map_multiset_prod, Multiset.map_map]
  refine mul_ne_zero ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hp)) ?_
  intro h0
  rw [Multiset.prod_eq_zero_iff] at h0
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C] at hr
  exact h r (sub_eq_zero.1 hr)

end Risch.GCInt
