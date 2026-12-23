import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.DivDefs
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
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
# Generic declarations from `Defs`

The declarations of `Risch.G5.K.Defs` (ADR 0057 amendment D (K0-3): the degree-1-prime service and G5's executable
layer over `K`) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use.
They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.K
open CompPoly Risch.GC
open Risch.AlgC (IrrCertSystem)

/-- **K0-R1 (A.1, restated unchanged). Reduction at a degree-1 prime, computable.** -/
structure DegOnePrime (K : Type) where
  p : ℕ
  isInt : K → Bool
  res : K → ZMod p

/-- **K0-R1 (A.1, restated unchanged).** Its meaning: an embedding `σ_p : K →+* ℚ_p`. -/
structure DegOnePrime.Realizes {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) : Prop where
  isInt_iff : ∀ a, R.isInt a = true ↔ ‖σ a‖ ≤ 1
  res_eq : ∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a

/-- **K0-R2 (A.1, restated unchanged).** The service. -/
structure DegOnePrimeSystem (K : Type) [Field K] where
  find : ℕ → ℕ → DegOnePrime K
  prime : ∀ B n, (find B n).p.Prime
  gt : ∀ B n, B < (find B n).p
  cong : ∀ B n, 0 < n → (find B n).p % n = 1 % n
  realizes : ∀ B n, letI : Fact (find B n).p.Prime := ⟨prime B n⟩
    ∃ σ : K →+* ℚ_[(find B n).p], (find B n).Realizes σ
  cofinite : ∀ n (a : K), a ≠ 0 → ∃ B₀, ∀ B, B₀ ≤ B →
    (find B n).isInt a = true ∧ (find B n).res a ≠ 0
  /-- **New in amendment D (D-R4).** `find` returns the least service prime past `B`: G5's run
  tries `p = 1, 2, …` and keeps `p` only if `find (p − 1) n` is `p` (`atPrime`), so over `ℚ` it
  tries exactly the primes `≡ 1 (mod n)`, as `main`'s run does. -/
  least : ∀ B n p, B < p → p < (find B n).p → (find p n).p = (find B n).p

end Risch.GC.K

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.K
open CompPoly Risch.GC
open Risch.AlgC (IrrCertSystem)
section Exec
variable {K : Type} [Field K] [DecidableEq K]

def sgetK (a : List K) (k : ℕ) : K := a.getD k 0

def sMulK (N : ℕ) (a b : List K) : List K :=
  (List.range N).map fun k => ((List.range (k + 1)).map fun i => sgetK a i * sgetK b (k - i)).sum

def detK : List (List K) → K
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : K) else -1) * sgetK r j * detK (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

end Exec
end Risch.GC.K

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.K
open CompPoly Risch.GC
open Risch.AlgC (IrrCertSystem)
section Exec
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

def degEK (s : WSuppK K W) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

end Exec
end Risch.GC.K
