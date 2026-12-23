import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.Bridge
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.G4b
import Risch.GC.K.Ideal
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.RepExt
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.Valuation
import Risch.JacK.DistRoots
import Risch.JacK.EvAt
import Risch.JacK.Hensel
import Risch.JacK.RedPoly
import Risch.JacK.Residue
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# Generic declarations from `PlaceWit`

The declarations of `Risch.G5.K.PlaceWit` (ADR 0058 part A S2: a checked witness for every unramified place, over
`K` (G5 `PlaceWit`)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they
use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.G5.K
open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
open Polynomial Risch.GC CompPoly IsDedekindDomain IntermediateField
section SordRead
variable {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- `sord` reads the order of an approximated series, when it is visible. -/
lemma sord_eq_of_coeff {L T o : ℕ} {s : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} (hS : Risch.GC.K.Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (ho : PowerSeries.coeff o S ≠ 0) (hL : o < L)
    (hT : o < T) : sord μ T s = o := by
  obtain ⟨hs0, hso⟩ := Risch.GC.K.sord_approx hμ (T := T) hS
  rcases lt_trichotomy (sord μ T s) o with hlt | heq | hgt
  · exact absurd (h0 _ hlt) (hso (by omega) (by omega))
  · exact heq
  · exact absurd (hs0 o hgt hL) ho

include hμ in
/-- A lower bound for `sord` from vanishing coefficients. -/
lemma le_sord_of_coeff {L T o : ℕ} {s : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} (hS : Risch.GC.K.Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (hL : o ≤ L) (hT : o ≤ T) : o ≤ sord μ T s := by
  obtain ⟨-, hso⟩ := Risch.GC.K.sord_approx hμ (T := T) hS
  by_contra hlt
  exact hso (by omega) (by omega) (h0 _ (by omega))

end SordRead
end Risch.G5.K
