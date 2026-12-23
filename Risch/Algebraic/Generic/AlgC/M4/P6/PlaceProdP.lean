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

/-!
# Generic declarations from `PlaceProdP`

The declarations of `Risch.AlgC.M4.P6.PlaceProdP` (ADR 0062 P6 (§2.27.26, A): the computable place producer of
`supportP`) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use.
They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
section Defs
variable {K : Type} [Field K] [DecidableEq K]

/-- `a⁻¹` mod `μ` (`0` when not invertible). -/
def invModK (μ a : Poly K) : Poly K :=
  let r := CPolynomial.normXgcd (a % μ) μ
  if r.1 == 1 then r.2.1 % μ else 0

end Defs
end Risch.AlgC.M4.P6

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
section Defs

/-- The precision: at least `N`, and at least `e + 1` (so `≥ 2` and `≥ e`). -/
def precP (e N : ℕ) : ℕ := max N (e + 1)

end Defs
end Risch.AlgC.M4.P6

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
section Values
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma ev_self' (μ : Poly K) : ev μ μ = 0 := by rw [Risch.GC.K.ev_apply]; exact AdjoinRoot.mk_self

end Values
end Risch.AlgC.M4.P6

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
section Values
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **`invModK` inverts** in `K[z]/(μ)`. -/
lemma ev_invModK {μ : Poly K} (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ)) {a : Poly K} (ha : ev μ a ≠ 0) :
    ev μ (invModK μ a) * ev μ a = 1 := by
  classical
  have hamod : ev μ (a % μ) = ev μ a := ev_nred hμ a
  unfold invModK
  generalize hbdef : a % μ = b at hamod ⊢
  have hb := CPolynomial.normXgcd_bezout b μ 0
  simp only [CPolynomial.Bezout] at hb
  have hg := CPolynomial.normXgcd_fst_toPoly b μ
  generalize CPolynomial.normXgcd b μ 0 = r at hb hg ⊢
  have hr1 : r.1 = 1 := by
    apply CPolynomial.toPoly_injective
    rw [hg, CPolynomial.toPoly_one]
    have hGμ : EuclideanDomain.gcd (tp b) (tp μ) ∣ tp μ := EuclideanDomain.gcd_dvd_right _ _
    rcases hirr.dvd_iff.1 hGμ with hu | hass
    · exact normalize_eq_one.2 hu
    · exfalso
      have h1 : tp μ ∣ tp b := hass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      apply ha
      rw [← hamod, Risch.GC.K.ev_apply]
      exact AdjoinRoot.mk_eq_zero.2 h1
  dsimp only
  rw [hr1, beq_self_eq_true, if_pos rfl]
  erw [ev_nred hμ]
  rw [← hamod]
  have h := congrArg (ev μ) hb
  rw [hr1, map_one, map_add, map_mul, map_mul, ev_self', mul_zero, add_zero] at h
  exact h.symm

end Values
end Risch.AlgC.M4.P6

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
section Values
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma lget_append_lt {l : List (Poly K)} {v : Poly K} {i : ℕ} (hi : i < l.length) : lget (l ++ [v]) i = lget l i := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end Values
end Risch.AlgC.M4.P6
