import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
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
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.DivDefs
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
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
# Generic declarations from `TopDefs`

The declarations of `Risch.AlgC.M4.TopDefs` (ADR 0062 §2.17: the definitions of milestone 4's top-level statements
(draft for sign-off)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations
they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain
namespace Risch.AlgC.M4
section Generic
variable {L : Type*} [Field L]

/-- **M4-D12 (top-level).** `F(x, y)` at a point (`F = Σᵢ Fᵢ(x)·yⁱ`, the outer variable is `y`). -/
noncomputable def evalAt (F : L[X][X]) (x y : L) : L := (F.map (evalRingHom x)).eval y

/-- **M4-D13 (top-level).** `∂F/∂x`, coefficientwise in `y` (M4-D10′ for any field). -/
noncomputable def dXL (F : L[X][X]) : L[X][X] := ∑ i ∈ F.support, monomial i (derivative (F.coeff i))

/-- **M4-D16 (top-level).** `a(X(v), Y(v))` over any field (M4-D8 for any field). -/
noncomputable def evalSerL (a : L[X][X]) (Xs Ys : PowerSeries L) : PowerSeries L :=
  (a.map (eval₂RingHom PowerSeries.C Xs)).eval Ys

end Generic
end Risch.AlgC.M4
