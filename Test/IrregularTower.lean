import Risch

/-!
# The irregular log tower `ℚ(x)(log x)(log x²)` (v0.4 review L-1; a permanent test for P7)

`κ = t₂ − 2t₁` is a new constant (`D κ = 0`, and `κ` is not rational), so the tower is not
regular (`IsRegularTower` fails) and `risch_sound` says nothing about it. In the abstract field
`∫ κ/(x + 1) = κ·log(x + 1)` is elementary, but P10b's `risch` answers **`notElementary`**: a
confident wrong answer outside `risch_sound`'s hypothesis (P10.5 Q4: "on an irregular tower,
P10's `risch` may answer anything").

**P7 acceptance test: passed** (ADR 0006's switch, 2026-11-06). `risch` now runs the tower check
first and answers `invalidTower` here, with the new constant `t₂ − 2t₁` as its witness; the last
`#guard` below was flipped from `"notElementary"` (and the `irregular` check of
`Scripts/SlowTests.lean` with it), as ADR 0006 records under rule 14.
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

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

-- `κ` is a constant, and it is not zero
#guard decide (T2.D κ = 0)
#guard decide (κ ≠ 0)
-- the tower check (ADR 0006, switched 2026-11-06): `invalidTower`. Before the switch `risch`
-- answered `"notElementary"` here, a wrong answer on an irregular tower (rule 14: recorded in
-- ADR 0006, "Changed test expectations")
#guard kind (risch T2 (κ / (U X + 1))) == "invalidTower"

end Risch.Test.IrregularTower
