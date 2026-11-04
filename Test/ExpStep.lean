import Risch

/-!
# P11a item 4: the exp step's stages (`expLogStage`)

On `ℚ(x)(θ)`, `θ = eˣ` (`η₀ = Dx = 1`):
* E5's integrand `θ/(θ+1) + θ/(θ+1)² + 1/θ`: `ok`, with the log `(1, θ + 1)` and the Laurent
  remainder `θ⁻¹` (`s = {−1}`, `a₋₁ = 1`, `a₀ = 0`); the assembled integral passes
  `checkTowerIntegral` (path test E5's answer, now computed by the stage).
* `1/(θ + x)`: the residue `1/(1 − x)` is not constant: **no** (`∫ 1/(eˣ + x)` is not elementary).
* `θ`: no log part; `s = {1}`, `a₁ = 1`.
* `x·θ + 3`: `s = {1}`, `a₁ = x`, `a₀ = 3` (the `a₀` that goes to `down`).
-/

namespace Risch.Test.ExpStep

open Risch Risch.Exp Risch.Run

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
instance : Differential (Lvl 0) := ⟨T0.D⟩
def η₀ : Lvl 0 := T0.D x

def summary (r : LogResE (Lvl 0)) : String := match r with
  | .ok _ logs roots s _ => s!"ok logs {logs.length} roots {roots.length} s {s.sort (· ≤ ·)}"
  | .no => "no"
  | .err => "err"

def fE5 : Lvl 1 := θ / (θ + 1) + θ / (θ + 1) ^ 2 + 1 / θ
#guard summary (expLogStage η₀ (fun R => [R]) fE5) = "ok logs 1 roots 0 s [-1]"
def toL (a : Frac (Lvl 0)) : Lvl 1 := a
def tail : Lvl 1 := Lvl.up (-1) * θ⁻¹
#guard match expLogStage η₀ (fun R => [R]) fE5 with
  | .ok v₀ logs [] _ a => decide (a (-1) = 1) && decide (a 0 = 0) &&
      checkTowerIntegral T1 fE5 (certOf (toL v₀ + tail) logs []) | _ => false
def fNo : Lvl 1 := 1 / (θ + Lvl.up x)
#guard summary (expLogStage η₀ (fun R => [R]) fNo) = "no"
#guard match expLogStage η₀ (fun R => [R]) θ with
  | .ok _ [] [] s a => decide (s = {1}) && decide (a 1 = 1) | _ => false
def f3 : Lvl 1 := Lvl.up x * θ + 3
#guard match expLogStage η₀ (fun R => [R]) f3 with
  | .ok _ [] [] s a => decide (s = {1}) && decide (a 1 = x) && decide (a 0 = 3) | _ => false

end Risch.Test.ExpStep
