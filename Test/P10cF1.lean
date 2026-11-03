import Risch

/-!
# P10c F-1: ConstantSystem on the LinearConstraints rows (`consRowsX`)

- **Degenerate rows** (pre-sign-off checklist): the row of `∫ log(log x)` becomes constant; constant
  rows, zero rows, the empty list and the zero derivation are unchanged.
- **The level-1 query of `∫ log(log x)`:** LimitedIntegrate(`1`, `1/(x log x)`) now answers `sol`
  (P10b: `fail`), and the solution is checked: `1 = Db + c/(x log x)` with `c′ = 0` (about 25 s
  with O3 and O4; 13 min before).
- **Negative control:** the raw rows (P10b's `innerRowsX`) are not constant on this input, which
  is why P10b's answer failed `Check`.
-/

namespace Risch.Test.P10cF1

open Risch Risch.Run CompPoly CPolynomial
open scoped Differential

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0

def L {K : Type} {m : ℕ} (l : List (Fin m → K)) : List (List K) := l.map fun v => List.ofFn v
def P (l : List (Lvl 0)) : Poly (Lvl 0) := CPolynomial.ofArray l.toArray

section
local instance : Differential (Lvl 0) := ⟨T0.D⟩
-- `r = (0, −1/x)` (the LinearConstraints remainder of the level-1 query): `(0, 1), (0, 0)`
#guard L (consRowsX ![0, P [-(1 / x)]] []) == [[0, 1], [0, 0]]
-- negative control: the raw row is not constant
#guard L (polyRowsX ![0, P [-(1 / x)]]) == [[0, -(1 / x)]]
#guard decide (T0.D (-(1 / x)) ≠ 0)
-- constant rows unchanged; `r = 0`; a divide-step cofactor
#guard L (consRowsX ![P [2], P [-3]] []) == [[2, -3]]
#guard L (consRowsX ![(0 : Poly (Lvl 0)), 0] []) == [[0, 0]]
#guard L (consRowsX ![P [x], P [1]] [.div ⟨1, 0, 0, 0, 0⟩ 0 ![P [1], P [x]]]) ==
  [[0, 1], [1, 0], [0, 0], [0, 0]]
end
section
local instance : Differential ℚ := ⟨0⟩
-- the zero derivation: identity
#guard L (consRowsX ![CPolynomial.C (1 : ℚ), CPolynomial.C 5] []) == [[1, 5]]
end

def liKind {K : Type} : LIAnswer K → String
  | .sol _ _ => "sol" | .no => "no" | .fail => "fail"

-- the level-1 query of `∫ log(log x)`, now answered and checked
#guard
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  match limitedIntegrateX T1 1 (1 / (Lvl.up x * t)) with
  | .sol b c => (1 : Lvl 1) == b′ + c * (1 / (Lvl.up x * t)) && c′ == 0
  | _ => false

end Risch.Test.P10cF1
