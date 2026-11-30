
/-! # ADR 0051 v1, routing conservativity (checklist item 11): `rischK₀E` on log towers answers as
`rischK₀` with ADR 0044's `PD` (the router's producer path), exp components stubbed (stand-in) -/

namespace Risch.S2b.TestsC
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF

abbrev F1 := FQ 0
def c0 : F1 := FQ.fvar 0 0
/-- `PD` with stub exp components (stand-in for `dyn`'s, item 6) -/
def PE : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .err, rdeE := fun _ _ _ _ => .err }
def kd {n : ℕ} {T : TowerK F1 n} {f : LvlK F1 n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def xK : LvlK F1 0 := LvlK.x 0
def cK (c : F1) : LvlK F1 0 := LvlK.cst 0 c
def TL : TowerK F1 1 := TowerK.base.snoc (.log xK (by decide))
/-- the generator `t = log x` (not `LvlK.x 1`, which is `x` lifted) -/
def t1 : LvlK F1 1 := LvlK.t 0
def x1 : LvlK F1 1 := LvlK.x 1
def up (a : LvlK F1 0) : LvlK F1 1 := Frac.C a

-- level 0: ∫ c₀·x, ∫ 1/(x − c₀)
#guard kd (rischK₀E PE checkTowerS TowerK.base (cK c0 * xK)) == kd (rischK₀ PD checkTowerS TowerK.base (cK c0 * xK))
#guard kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK - cK c0))) == "integral"
-- a log tower: ∫ log x (integral), ∫ 1/log x (notElementary), ∫ c₀/(x·log x) (integral), ∫ 1/x at level 1
#guard kd (rischK₀E PE checkTowerS TL t1) == kd (rischK₀ PD checkTowerS TL t1)
#guard kd (rischK₀E PE checkTowerS TL t1) == "integral"
#guard kd (rischK₀E PE checkTowerS TL (1 / t1)) == kd (rischK₀ PD checkTowerS TL (1 / t1))
#guard kd (rischK₀E PE checkTowerS TL (1 / t1)) == "notElementary"
#guard kd (rischK₀E PE checkTowerS TL (up (cK c0 / xK) / t1)) == "integral"
#guard kd (rischK₀E PE checkTowerS TL (1 / x1)) == "integral"
-- an exp tower: today's run refuses (`notYetImplemented` ⇒ `unknown`); the stub components give
-- `unknown` too (internal error), so nothing is claimed before `dyn` exists
def TE : TowerK F1 1 := TowerK.base.snoc (.exp xK)
#guard kd (rischK₀ PD checkTowerS TE (LvlK.t 0)) == "unknown"
#guard kd (rischK₀E PE checkTowerS TE (LvlK.t 0)) == "unknown"

-- end-to-end path tests through `runXE`'s exp step (stand-in components, item 6): the stage claims
-- no Hermite or log part; the RDE stub answers `g/fc` (right when that is a constant) or `no`
def PEs : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .ok 0 [] [], rdeE := fun _ _ fc g => .sol (g / fc) }
def PEn : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .ok 0 [] [], rdeE := fun _ _ _ _ => .no }
-- ∫ eˣ (y = 1), ∫ c₀·e^{c₀x} (y = 1), checked by `checkTowerIntegralK`
#guard kd (rischK₀E PEs checkTowerS TE (LvlK.t 0)) == "integral"
def TEc : TowerK F1 1 := TowerK.base.snoc (.exp (cK c0 * xK))
#guard kd (rischK₀E PEs checkTowerS TEc (up (cK c0) * (LvlK.t 0 : LvlK F1 1))) == "integral"
-- e^{x²}: the stub's `g/fc = 1/(2x)` fails `rdeCheckK` (an internal error ⇒ unknown); a `no` gives
-- `notElementary` (the claim's truth is `rdeE_no`'s, which `dyn` must meet)
def TE2 : TowerK F1 1 := TowerK.base.snoc (.exp (xK * xK))
#guard kd (rischK₀E PEs checkTowerS TE2 (LvlK.t 0)) == "unknown"
#guard kd (rischK₀E PEn checkTowerS TE2 (LvlK.t 0)) == "notElementary"
end Risch.S2b.TestsC
