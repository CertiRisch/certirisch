import Risch.Spec.Tower.P11bRefines
import Risch.Rational.LogDeriv

/-! # ADR 0036 M3: the end-to-end path test (CLAUDE.md checklist item 5)

`spec p11bLevel` under the library oracle (E5f's `specAnswer`, through a computable test-local copy
equal to it by `rfl`) on real inputs at `ℚ(x)(eˣ)`, `ℚ(x)(log x)` and `ℚ(x)(eˣ)(log x)`: the tower
check, the level question `int f`, flattened through every level's trees (`stepExpR` asking P11a's
`rdeE` at a P11a exp step, `stepLogW` asking `li` and `int`, level 0's library answers). The answer's
kind equals `risch`'s, and its certificate passes `checkTowerIntegral`. Near-honest negative
control: a forged lower `rdeE` solution, rejected by the checker, makes the step's certificate
fail. -/

namespace Risch.S1.TP

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev t2 : Lvl 2 := LvlK.t 1
abbrev B := Tower.base

theorem x0_ne : x0 ≠ 0 := by decide
theorem ux_ne : Lvl.up x0 ≠ (0 : Lvl 1) := (map_ne_zero _).mpr x0_ne

abbrev Texp : Tower 1 := B.snoc (.exp x0)
abbrev Tlog : Tower 1 := B.snoc (.log x0 x0_ne)
/-- `ℚ(x)(eˣ)(log x)`: a log step over an exp step (outside P11a's class). -/
abbrev Tel : Tower 2 := Texp.snoc (.log (Lvl.up x0) ux_ne)

/-- **E5f's test-local copy**: `report` of `spec p11bLevel` under the library oracle. -/
def specA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (spec p11bImpl.{0} T f)

theorem specA_eq {n : ℕ} (T : Tower n) (f : Lvl n) :
    specA T f = specAnswer p11bLevel.{0}.toLevelImpl T f := rfl

def ak {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower" | .refused _ => "refused"

def rk {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

/-- The answer's certificate, checked (`true` when there is none). -/
def certOk {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → Bool
  | .integral c => checkTowerIntegral T f c
  | _ => true

/-! ## Honest inputs: the specification's answer is `risch`'s -/

-- `ℚ(x)(eˣ)`, a P11a exp step: `∫ x·eˣ = (x − 1)·eˣ` (asks `rdeE`, then `int`, one level down)
#guard ak (specA Texp (u x0 * t1)) == "integral"
#guard ak (specA Texp (u x0 * t1)) == rk (risch Texp (u x0 * t1))
#guard certOk (specA Texp (u x0 * t1))
-- `∫ eˣ/x` (`Ei`): not elementary
#guard ak (specA Texp (u (1 / x0) * t1)) == "notElementary"
#guard ak (specA Texp (u (1 / x0) * t1)) == rk (risch Texp (u (1 / x0) * t1))
-- `ℚ(x)(log x)`: `∫ log x = x·log x − x` (`stepLogW`: `li`, `int`); `∫ 1/log x` (`li x`): no
#guard ak (specA Tlog t1) == "integral"
#guard certOk (specA Tlog t1)
#guard ak (specA Tlog t1) == rk (risch Tlog t1)
#guard ak (specA Tlog (1 / t1)) == rk (risch Tlog (1 / t1))
-- `ℚ(x)(eˣ)(log x)`: `∫ log x`, through a log step over the P11a exp level
#guard ak (specA Tel t2) == "integral"
#guard certOk (specA Tel t2)
#guard ak (specA Tel t2) == rk (risch Tel t2)

/-! ## Near-honest negative control: a forged lower `rdeE` solution -/

/-- The library's answers one level down, except `rdeE`, answered `y = x` (honest: `x − 1` for
`y′ + y = x`). -/
def σforge : Strategy (levelClass.{0} B) := fun q => match q with
  | .rdeE _ _ => some (some (.sol x0))
  | q => libS.{0} B q

-- the forged answer is rejected by the checker ...
#guard !LChk B (.rdeE 1 x0) (some (.sol x0))
#guard LChk B (.rdeE 1 x0) (some (.sol (x0 - 1)))

def stepCertOk (σ : Strategy (levelClass.{0} B)) : Bool :=
  match (stepImpl.{0} B (.exp x0) (.int (u x0 * t1))).eval σ with
  | .ans (some c) => checkTowerIntegral Texp (u x0 * t1) c
  | _ => false

-- ... and, consumed by the step's tree, gives a certificate that fails (the honest one passes)
#guard stepCertOk (libS.{0} B)
#guard !stepCertOk σforge

end Risch.S1.TP
