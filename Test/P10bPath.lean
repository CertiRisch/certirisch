import Risch

/-!
# P10b path tests through the real executable stages (ADR 0005 P10b merge conditions)

Every line runs P10b's definitions (`risch`, `runX`, `logStage`, `hermiteReduceM`,
`residueInputsX`, `rtResultantM`, `logPartX`, `ippEntryX`, `limitedIntegrateX`, `paramAns`,
`pipeline`) and the real S14′ check (`checkTowerIntegral`, inside `risch`). None of the P9 list
copies or the draft bodies is used.

1. **IPP's "no" exit**: `∫ log x/(x + 1)` (a dilogarithm). LimitedIntegrate(`1/(x+1)`, `1/x`) on
   `ℚ(x)` answers **no**, so `risch` answers `notElementary` (`ipp_no`). **Honest controls**:
   `∫ log x` (LimitedIntegrate(`1`, `1/x`) has a solution) and `∫ (log x)²` answer `integral`.
2. **M-1**: `∫ (1/(x((log x)² − 2)) + log x/(x + 1))`, with **Hermite reduction executed at
   level 1** (it returns `g = 0`, `r = 0`, `h = f`; the split `h = t/(x+1) + (1/x)/(t² − 2)` is then
   computed by `residueInputsX`), the resultant, the producer's root sum, the remainder `t/(x+1)`,
   and IPP's no.
   **Honest control**: `∫ 1/(x((log x)² − 2))` alone answers `integral`.
3. **Forced failures answer `internalError`, never `notElementary`** (H-1): a failing
   LimitedIntegrate, a broken oracle, a wrong oracle answer.
4. Degenerate rows: `f = 0`, `f ∈ k` at level 1 (`down`), `∫ 1/(x log x)` (rational log), an exp
   step (`notYetImplemented`, Q2).
-/

namespace Risch.Test.P10bPath

open Risch Risch.Run CompPoly CPolynomial Risch.Rde
open scoped Differential

def T0 : Tower 0 := Tower.base
abbrev k := Lvl 0
def x : k := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
abbrev k₁ := Lvl 1
def t : k₁ := Lvl.t 0
def up (a : k) : k₁ := Lvl.up a
/-- `Lvl 1` is `Frac (Lvl 0)`, `Lvl 0` is `Frac ℚ` (the casts for calling the generic stages). -/
def asF (a : k₁) : Frac k := a
def asQ (a : k) : Frac ℚ := a

/-- The answer's kind. -/
def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def liKind {K : Type} : LIAnswer K → String
  | .sol _ _ => "sol" | .no => "no" | .fail => "fail"

def runKind {F : Type} [Field F] [DecidableEq F] : RunResG F → String
  | .int _ _ _ => "int" | .no => "no" | .internalError => "internalError"
  | .notYetImplemented => "notYetImplemented"

/-! ## 1. `∫ log x/(x + 1)`: IPP's no exit -/

-- the LimitedIntegrate stage (level 0, through `paramAns` and the array-based `solve`)
#guard liKind (limitedIntegrateX T0 (1 / (x + 1)) (1 / x)) == "no"
#guard kind (risch T1 (t / up (x + 1))) == "notElementary"
-- honest controls
#guard liKind (limitedIntegrateX T0 1 (1 / x)) == "sol"
#guard (match limitedIntegrateX T0 1 (1 / x) with
  | .sol b c => letI : Differential k := ⟨T0.D⟩; (1 : k) == b′ + c * (1 / x) && c′ == 0
  | _ => false)
#guard kind (risch T1 t) == "integral"
#guard kind (risch T1 (t ^ 2)) == "integral"

/-! ## 2. M-1: `∫ (1/(x((log x)² − 2)) + log x/(x + 1))`, Hermite executed at level 1 -/

def f1 : k₁ := 1 / (up x * (t ^ 2 - 2)) + t / up (x + 1)
def η1 : Poly k := CPolynomial.C (1 / x)

section M1
variable [Differential k]

/-- Hermite reduction at level 1 (`Dx = 1` on `k`): `(g, h, r)`. -/
def m1Hermite : RatFn k × RatFn k × RatFn k := RatFn.hermiteReduceM η1 (asF f1).1
def m1Qad : Poly k × Poly k × Poly k := residueInputsX m1Hermite.2.1
def m1B : Poly k := Poly.polyDM η1 m1Qad.2.2
def m1R : Poly k := rtResultantM m1Qad.2.1 m1B m1Qad.2.2

end M1

section
local instance : Differential k := ⟨T0.D⟩
-- Hermite: `g = 0`, `r = 0`, and `h = f₁` is simple (denominator `t² − 2`, normal; the polynomial
-- part rides along in `h`)
#guard Frac.mk m1Hermite.1 == asF 0
#guard Frac.mk m1Hermite.2.1 == asF f1
#guard m1Hermite.2.1.den == CPolynomial.X ^ 2 - CPolynomial.C 2
#guard Frac.mk m1Hermite.2.2 == asF 0
-- the residue inputs: `h = q + a/d`, `q = t/(x + 1)`, `a = 1/x`, `d = t² − 2`
#guard m1Qad.1 == CPolynomial.C (1 / (x + 1)) * CPolynomial.X
#guard m1Qad.2.2 == CPolynomial.X ^ 2 - CPolynomial.C 2
#guard m1Qad.2.1 == CPolynomial.C (1 / x)
-- the resultant: monic part `z² − 1/8`, constant coefficients (the residue exit does not fire)
#guard m1R.natDegree == 2
#guard m1R.coeff 0 / m1R.leadingCoeff == -1 / 8
#guard m1R.coeff 1 == 0
#guard monicConstB m1R
-- the producer: no rational residue, one root sum, checked by the real `rootSumOk`, contributing `h`
#guard (match logPartX (1 / x) m1Qad.2.1 m1B m1Qad.2.2 m1R with
  | some ([], [rs]) => rootSumOk T1 rs && contrib T1 rs == 1 / (up x * (t ^ 2 - 2))
  | _ => false)
-- the stage's output: the remainder `t/(x + 1)`, a polynomial
#guard (match logStage (1 / x) (asF f1) with
  | .ok _ [] [_] p => p == CPolynomial.C (1 / (x + 1)) * CPolynomial.X
  | _ => false)
end

-- IPP's query, answered no at level 0
#guard liKind (limitedIntegrateX T0 (1 / (x + 1)) (1 / x)) == "no"
#guard kind (risch T1 f1) == "notElementary"
-- honest control: the log part alone is integrable, with a root sum certificate
#guard kind (risch T1 (1 / (up x * (t ^ 2 - 2)))) == "integral"
#guard (match risch T1 (1 / (up x * (t ^ 2 - 2))) with
  | .integral c _ => c.roots.length == 1 && c.logs.isEmpty
  | _ => false)

/-! ## 3. Forced failures answer `internalError` (H-1) -/

-- a failing LimitedIntegrate on the input that is otherwise `notElementary`
#guard
  letI : Differential k := ⟨T0.D⟩
  runKind (stepRunG (1 / x) (fun _ => .fail) (runX T0) (asF (t / up (x + 1)))) ==
    "internalError"
-- the same stage with the real LimitedIntegrate answers no (control)
#guard
  letI : Differential k := ⟨T0.D⟩
  runKind (stepRunG (1 / x) (fun lc => limitedIntegrateX T0 lc (1 / x)) (runX T0)
    (asF (t / up (x + 1)))) == "no"
-- a broken oracle (`none`) makes the pipeline fail
#guard
  letI : Differential ℚ := ⟨0⟩
  (pipeline (K := ℚ) 1 (fun _ _ => none) ![asQ (1 / (x + 1)), asQ (-(1 / x))]).isNone
-- a wrong oracle answer (`junkAns`, passes `Check` only for `g = 0`) is rejected by the round
-- check, so the pipeline fails. (LimitedIntegrate(`1`, `1/x`) queries `y = (1, 0, −1)`;
-- LimitedIntegrate(`1/(x+1)`, `1/x`) queries only `y = 0`, where `junkAns` is a correct answer.)
#guard
  letI : Differential ℚ := ⟨0⟩
  (pipeline (K := ℚ) 1 (fun M _ => some (junkAns ℚ M)) ![asQ 1, asQ (-(1 / x))]).isNone
#guard
  letI : Differential ℚ := ⟨0⟩
  (pipeline (K := ℚ) 1 (fun _ y => some (constFieldAns 0 y)) ![asQ 1, asQ (-(1 / x))]).isSome
-- control: the proved bottom oracle succeeds
#guard
  letI : Differential ℚ := ⟨0⟩
  (pipeline (K := ℚ) 1 (fun _ y => some (constFieldAns 0 y))
    ![asQ (1 / (x + 1)), asQ (-(1 / x))]).isSome
#guard ippFromLI (k := k) .fail matches .internalError

/-! ## 4. Degenerate rows -/

#guard kind (risch T0 0) == "integral"
#guard kind (risch T1 0) == "integral"
#guard kind (risch T0 (1 / (x ^ 2 - 2))) == "integral"   -- level 0, root sum
#guard kind (risch T0 (1 / x + x)) == "integral"
#guard kind (risch T1 (up (1 / x))) == "integral"         -- `f ∈ k`: straight to `down`
#guard kind (risch T1 (1 / (up x * t))) == "integral"     -- `∫ 1/(x log x) = log log x`
-- an exp step: before P11a's switch `notYetImplemented` (Q2); now `∫ eˣ = eˣ` (`integral`, the
-- certificate passes `checkTowerIntegral`; ADR 0005 "P11a status 6", switch table)
def Texp : Tower 1 := T0.snoc (.exp x)
#guard kind (risch Texp (Lvl.t 0)) == "integral"
#guard match risch Texp (Lvl.t 0) with | .integral c _ => decide (c.v = Lvl.t 0) | _ => false
-- a log step above an exp step: before P11b's switch `notYetImplemented` (U2); now (ADR 0005
-- "P11b status 4", switch table) `∫ log x = x·log x − x` on `ℚ(x)(eˣ)(log x)` (`integral`, no logs,
-- no root sums, the certificate passes `checkTowerIntegral`)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
#guard kind (risch Tel (Lvl.t 1)) == "integral"
#guard match risch Tel (Lvl.t 1) with
  | .integral c _ => decide (c.v = Lvl.up (Lvl.up x) * Lvl.t 1 - Lvl.up (Lvl.up x)) | _ => false

end Risch.Test.P10bPath
