import Risch.Rational.Integrate

/-!
# Tests for `integrateRational`

Outcomes on hand-checked integrands.
-/

namespace Risch.IntegrateTest

open CompPoly CPolynomial

def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩

def isIntegral : RationalIntegral → Bool
  | .integral _ => true
  | _ => false

def needsExt : RationalIntegral → Option (Poly ℚ)
  | .needsAlgebraicExtension p => some p
  | _ => none

def isInternalError : RationalIntegral → Bool
  | .internalError => true
  | _ => false

def logsOf : RationalIntegral → List (ℚ × Poly ℚ)
  | .integral c => c.logs
  | _ => []

def vOf : RationalIntegral → RatFn ℚ
  | .integral c => c.v
  | _ => 0

-- `∫ 2x/(x² − 2) = log(x² − 2)`
#guard logsOf (integrateRational (mk (C 2 * X) (X ^ 2 - C 2))) = [(1, X ^ 2 - C 2)]
#guard (vOf (integrateRational (mk (C 2 * X) (X ^ 2 - C 2)))).Equiv 0
-- `∫ 1/(x² − 2)`: residues `±1/(2√2)`; `p = 1 − 8z²`
#guard needsExt (integrateRational (mk 1 (X ^ 2 - C 2))) = some (1 - C 8 * X ^ 2)
-- `∫ 1/(x² + 1)`: residues `±i/2`; `p = 1 + 4z²`
#guard needsExt (integrateRational (mk 1 (X ^ 2 + 1))) = some (1 + C 4 * X ^ 2)
-- `∫ (x³ + 1)/x = x³/3 + log x`
#guard logsOf (integrateRational (mk (X ^ 3 + 1) X)) = [(1, X)]
#guard (vOf (integrateRational (mk (X ^ 3 + 1) X))).Equiv (RatFn.ofPoly (C (1/3) * X ^ 3))
-- a polynomial: `∫ 3x² = x³`, no logarithms
#guard (vOf (integrateRational (mk (C 3 * X ^ 2) 1))).Equiv (RatFn.ofPoly (X ^ 3))
#guard logsOf (integrateRational (mk (C 3 * X ^ 2) 1)) = []

/-! ## Bronstein Example 2.2.1: `g` as printed (p.41) plus `log x` -/

def exF : RatFn ℚ := mk (X ^ 7 - C 24 * X ^ 4 - C 4 * X ^ 2 + C 8 * X - C 8)
  (X ^ 8 + C 6 * X ^ 6 + C 12 * X ^ 4 + C 8 * X ^ 2)
def exG : RatFn ℚ := mk ((X ^ 2 + C 2) ^ 2 + C 6 * X ^ 2 - (X - C 3) * X * (X ^ 2 + C 2))
  (X * (X ^ 2 + C 2) ^ 2)

#guard (vOf (integrateRational exF)).Equiv exG
#guard logsOf (integrateRational exF) = [(1, X)]

/-! ## The degree-29 certificate's integrand (ADR 0003 §6)

`f = v′ + 3/7·G₁′/G₁ − 2/5·G₂′/G₂` for the data of `Test/Checker.lean`; the
integrator recovers both logarithms. -/

def realA : Poly ℚ := ofArray #[(5:ℚ)/2, (-1931:ℚ)/135, (-24926:ℚ)/945, (-21689:ℚ)/270, (36677:ℚ)/378, (-2273:ℚ)/126, (-22489:ℚ)/630, (4147:ℚ)/945, (443:ℚ)/105, (71:ℚ)/70, (809:ℚ)/630, (-769:ℚ)/105, (99:ℚ)/35, (-1:ℚ)/3, (-11:ℚ)/35]
def realD : Poly ℚ := ofArray #[(-2695:ℚ)/54, (1120:ℚ)/27, (67:ℚ)/6, (-1601:ℚ)/54, (-416:ℚ)/27, (961:ℚ)/54, (425:ℚ)/27, (-163:ℚ)/9, (169:ℚ)/18, (-2:ℚ)/1, (13:ℚ)/3, (1:ℚ)/6, (3:ℚ)/1, (-1:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realVn : Poly ℚ := ofArray #[(-5:ℚ)/1, (2:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realVd : Poly ℚ := ofArray #[(7:ℚ)/1, (-1:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (3:ℚ)/1]
def realG1 : Poly ℚ := ofArray #[(11:ℚ)/3, (-2:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]
def realG2 : Poly ℚ := ofArray #[(-5:ℚ)/2, (0:ℚ)/1, (1:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1]

def realF : RatFn ℚ := mk realA realD

#guard isIntegral (integrateRational realF)
#guard ((logsOf (integrateRational realF)).map Prod.fst).toFinset = {3 / 7, -2 / 5}

/-! The 75-input family of `Test/HermiteReduce` is **not** run here. After the
reduction to the primitive squarefree part, the rational-root candidates still
come from integers of up to about 40 digits (the squarefree parts have degree
4–7), so trial division up to `√n` cannot finish; measured 2026-10-29, see the
performance note in `Risch/Rational/RationalRoots.lean`. -/

end Risch.IntegrateTest
