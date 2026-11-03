import Risch

/-!
# The irregular log tower `ℚ(x)(log x)(log x²)` (v0.4 review L-1; a permanent test for P7)

`κ = t₂ − 2t₁` is a new constant (`D κ = 0`, and `κ` is not rational), so the tower is not
regular (`IsRegularTower` fails) and `risch_sound` says nothing about it. In the abstract field
`∫ κ/(x + 1) = κ·log(x + 1)` is elementary, but P10b's `risch` answers **`notElementary`**: a
confident wrong answer outside `risch_sound`'s hypothesis (P10.5 Q4: "on an irregular tower,
P10's `risch` may answer anything").

**P7 acceptance test.** P7's tower check must answer `invalidTower` on this input. The `risch` call
runs compiled, as the `irregular` check of `lake exe slowtests` (`Scripts/SlowTests.lean`;
interpreted it took about 11 min). When P7 lands, flip that check's expectation from
`"notElementary"` to `"invalidTower"`. This file keeps the checks that `κ` is a nonzero constant.
-/

namespace Risch.Test.IrregularTower

open Risch Risch.Run

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
def X2 : Lvl 1 := X ^ 2
theorem X2_ne : X2 ≠ 0 := pow_ne_zero _ ((map_ne_zero _).mpr (Lvl.x_ne_zero 0))
/-- `ℚ(x)(t₁ = log x)(t₂ = log x²)`: irregular. -/
def T2 : Tower 2 := T1.snoc (.log X2 X2_ne)
def t2 : Lvl 2 := Lvl.t 1
def U (a : Lvl 1) : Lvl 2 := Lvl.up a
/-- The new constant `κ = t₂ − 2t₁`. -/
def κ : Lvl 2 := t2 - 2 * U t

-- `κ` is a constant, and it is not zero
#guard decide (T2.D κ = 0)
#guard decide (κ ≠ 0)

end Risch.Test.IrregularTower
