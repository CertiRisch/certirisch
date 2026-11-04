import Risch

/-!
# P10c totality: current behaviour and the tests the part-2 statements need

- **`notYetImplemented`** (Q2; `risch_ne_unknown_of_logTower` needs `T.IsLogTower`): on a tower
  with an exp step, at the top (`ℚ(x)(eˣ)`) or below a log step (`ℚ(x)(eˣ)(log x)`), `risch`
  answers `unknown .notYetImplemented`. **Control:** the log tower `ℚ(x)(log x)` answers
  `integral` on the same kind of input.
- **The rational reader on rationals** (`lvlToRat_ratCast`, part 2 item 1) at levels 0–2,
  with negative controls (`x`, `t` and `x + 1/2` are not read as rationals).
- **(b′) targets** (found by the P10c fuzz batch, ADR 0005 "P10c status 6"): three integrands
  whose non-rational residues have gcds of different degrees at the roots of one squarefree
  factor. The current producer meets a zero divisor modulo the reducible `R` and answers
  `unknown .internalError` before the (b′) producer; with it they answer `integral` (the
  certificate is checked by `risch`).
-/

namespace Risch.Test.P10cTotality

open Risch Risch.Run

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

-- `notYetImplemented` on exp towers
def Texp : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
#guard kind (risch Texp θ) == "notYetImplemented"
#guard kind (risch Texp (1 / θ)) == "notYetImplemented"
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
#guard kind (risch Tel (Lvl.t 1)) == "notYetImplemented"
-- control: the log tower is not `unknown`
#guard kind (risch T1 t) == "integral"
#guard kind (risch T1 (1 / t)) == "notElementary"

-- the rational reader on rationals, and on non-rationals
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 0 (q : Lvl 0) == some q
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 1 (q : Lvl 1) == some q
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 2 (q : Lvl 2) == some q
#guard lvlToRat 0 x == none
#guard lvlToRat 1 t == none
#guard lvlToRat 1 (X + 1 / 2) == none
#guard lvlToRat 0 (x / x) == some 1

-- (b′) targets: `internalError` before the (b′) producer; now `integral` (merge condition)
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2) + 1 / (x ^ 2 - 3))) ==
  "integral"
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2) + 1 / (x ^ 2 - 8))) ==
  "integral"
#guard kind (risch T1 ((1 / X) * (1 / (t ^ 2 - 2) + 1 / ((t - 1) ^ 2 - 2) + 1 / (t ^ 2 - 3)))) ==
  "integral"
-- controls: the same shapes without the mismatch answer `integral`
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2))) == "integral"
#guard kind (risch T1 ((1 / X) * (1 / (t ^ 2 - 2) + 1 / ((t - 1) ^ 2 - 2)))) == "integral"

end Risch.Test.P10cTotality
