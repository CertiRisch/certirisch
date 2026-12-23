import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Risch.AlgC.Spec
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.Band
import Risch.GC.Div.Bridge
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4b
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.G4b
import Risch.GC.K.Ideal
import Risch.GC.K.InfLocal
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.RepExt
import Risch.GC.K.Series
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.Valuation
import Risch.JacK.DistRoots
import Risch.JacK.EvAt
import Risch.JacK.F8Spec
import Risch.JacK.Hensel
import Risch.JacK.LamPow
import Risch.JacK.LocalT6
import Risch.JacK.NewtonPoly
import Risch.JacK.RedPoly
import Risch.JacK.ResAlgClosed
import Risch.JacK.Residue
import Risch.JacK.Unram
import Risch.JacK.UnramPair
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Run.RootSum
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.AlgC.M4.P6.PlaceProdP

/-!
# Generic declarations from `SeriesInv`

The declarations of `Risch.GC.C2.SeriesInv` (ADR 0065 C2: the inverse of a truncated power series over `K[z]/(μ)`)
that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here
so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC CompPoly Polynomial
variable {K : Type} [Field K] [DecidableEq K]

/-- The next coefficient of the inverse, from the previous ones (`acc`, of length `k`). -/
def sinvNext (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) (acc : List (Poly K)) : Poly K :=
  let k := acc.length
  if k = 0 then b0 else
    nred μ (-(b0 * ((List.range k).map fun j => lget a (j + 1) * lget acc (k - 1 - j)).sum))

/-- The first `k` coefficients. -/
def sinvAux (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) : ℕ → List (Poly K)
  | 0 => []
  | k + 1 => sinvAux μ a b0 k ++ [sinvNext μ a b0 (sinvAux μ a b0 k)]

/-- **The truncated inverse.** -/
def sinvT (μ : Poly K) (T : ℕ) (a : List (Poly K)) : List (Poly K) :=
  sinvAux μ a (Risch.AlgC.M4.P6.invModK μ (lget a 0)) T

lemma length_sinvAux (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) (k : ℕ) : (sinvAux μ a b0 k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sinvAux, ih]

lemma lget_sinvAux_lt (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) {j k : ℕ} (h : j < k) :
    lget (sinvAux μ a b0 (k + 1)) j = lget (sinvAux μ a b0 k) j := by
  simp only [sinvAux, lget, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [length_sinvAux]; exact h)]

lemma lget_sinvAux_last (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) (k : ℕ) :
    lget (sinvAux μ a b0 (k + 1)) k = sinvNext μ a b0 (sinvAux μ a b0 k) := by
  simp only [sinvAux, lget, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [length_sinvAux]), length_sinvAux, Nat.sub_self]
  rfl

lemma lget_sinvAux_stable (μ : Poly K) (a : List (Poly K)) (b0 : Poly K) {j k k' : ℕ} (hj : j < k) (hk : k ≤ k') :
    lget (sinvAux μ a b0 k') j = lget (sinvAux μ a b0 k) j := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with h | h
    · rw [lget_sinvAux_lt _ _ _ (by omega), ih (by omega)]
    · rw [show k = k' + 1 by omega]

end Risch.GC.C2

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC CompPoly Polynomial
variable {K : Type} [Field K] [DecidableEq K]
section Approx
variable [CharZero K] {μ : Poly K} [Fact (Irreducible (CPolynomial.toPoly μ))] (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- **The truncated inverse approximates the inverse.** -/
lemma approx_sinvT {T : ℕ} {a : List (Poly K)} {A : PowerSeries (Risch.GC.K.Kμ μ)}
    (ha : Risch.GC.K.Approx μ T a A) (h0 : PowerSeries.constantCoeff A ≠ 0) (hT : 1 ≤ T) :
    Risch.GC.K.Approx μ T (sinvT μ T a) A⁻¹ := by
  classical
  set B := A⁻¹ with hB
  set b0 := Risch.AlgC.M4.P6.invModK μ (lget a 0)
  have hA0 : Risch.GC.K.ev μ (lget a 0) = PowerSeries.constantCoeff A := by
    rw [ha 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hb0 : Risch.GC.K.ev μ b0 = (PowerSeries.constantCoeff A)⁻¹ := by
    have h := Risch.AlgC.M4.P6.ev_invModK hμ Fact.out (a := lget a 0) (by rw [hA0]; exact h0)
    rw [hA0] at h
    exact eq_inv_of_mul_eq_one_left h
  have hAB : A * B = 1 := PowerSeries.mul_inv_cancel A h0
  -- the recursion of `B`'s coefficients
  have hrec : ∀ k, 1 ≤ k → PowerSeries.coeff k B =
      -(PowerSeries.constantCoeff A)⁻¹ * ∑ j ∈ Finset.range k, PowerSeries.coeff (j + 1) A * PowerSeries.coeff (k - 1 - j) B := by
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hAB
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      PowerSeries.coeff_one, if_neg (by omega)] at h
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    have h' : PowerSeries.constantCoeff A * PowerSeries.coeff k B =
        -∑ j ∈ Finset.range k, PowerSeries.coeff (j + 1) A * PowerSeries.coeff (k - 1 - j) B := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show k - (j + 1) = k - 1 - j by omega]
    field_simp
    rw [mul_comm, h']
  -- the induction
  have key : ∀ k, k ≤ T → ∀ j < k, Risch.GC.K.ev μ (lget (sinvAux μ a b0 k) j) = PowerSeries.coeff j B := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hkT j hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [lget_sinvAux_lt _ _ _ hjk]; exact ih (by omega) j hjk
      · obtain rfl : j = k := by omega
        rw [lget_sinvAux_last, sinvNext, length_sinvAux]
        split_ifs with hk0
        · subst hk0
          rw [hb0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hB, PowerSeries.constantCoeff_inv]
        · rw [Risch.GC.K.ev_nred hμ, map_neg, map_mul, hb0, map_list_sum, List.map_map, Risch.GC.list_sum_range,
            hrec j (by omega), neg_mul]
          congr 2
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          simp only [Function.comp_apply, map_mul]
          rw [ha (i + 1) (by omega), ih (by omega) _ (by omega)]
  intro k hk
  rw [sinvT]
  exact key T le_rfl k hk

include hμ in
/-- The same with a longer truncation. -/
lemma approx_sinvT' {T' T : ℕ} (hT : T' ≤ T) {a : List (Poly K)} {A : PowerSeries (Risch.GC.K.Kμ μ)}
    (ha : Risch.GC.K.Approx μ T' a A) (h0 : PowerSeries.constantCoeff A ≠ 0) (hT1 : 1 ≤ T') :
    Risch.GC.K.Approx μ T' (sinvT μ T a) A⁻¹ := by
  intro k hk
  rw [sinvT, lget_sinvAux_stable _ _ _ hk hT]
  exact approx_sinvT hμ ha h0 hT1 k hk

end Approx
end Risch.GC.C2
