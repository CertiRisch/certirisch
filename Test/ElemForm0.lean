import Risch

/-!
# P11a item 3: the `j = 0` element-form decision (`elemForm0`)

At `ℚ(x)` (`D = d/dx`), for `η = Db`:
* `η = 1` (`θ = eˣ`):
  - `α = −1` **yes** (`m = −1`, Example 6.2.1);
  - `α = 1` **yes** (P7.5 §12);
  - `α = 3 + 1/x` **yes** (`m = 3`, `z = x`);
  - `α = 1 + 2x/(x² + 1)` **yes** (`z = x² + 1`);
  - **no:** `α = −1/2` (P7.5 §10), `α = −2x` (E2), `α = −1/x²` (a double pole, Example 6.3.3),
    `α = 1/(2x)` (residue `1/2`).
* `η = −1/x²` (`b = 1/x`): `α = 2/x²` **yes** (`m = −2`, review 1 M-1's control), `α = 1/x²` **yes**
  (`m = −1`), `α = 1/(2x²)` **no** (the forced `m = −1/2` is not an integer).
* Every `yes` passes the stages' own check `yesOkX`.
-/

namespace Risch.Test.ElemForm0

open Risch Risch.Exp

def x : Lvl 0 := Lvl.x 0
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

def isYes (a : ExpLogDerivAns (Lvl 0)) (m : ℤ) : Bool := match a with
  | .yes m' _ => m' == m | _ => false
def isNo (a : ExpLogDerivAns (Lvl 0)) : Bool := match a with | .no => true | _ => false

#guard isYes (elemForm0 1 (-1)) (-1)
#guard isYes (elemForm0 1 1) 1
#guard isYes (elemForm0 1 (3 + 1 / x)) 3
#guard isYes (elemForm0 1 (1 + 2 * x / (x ^ 2 + 1))) 1
#guard isNo (elemForm0 1 (-1 / 2))
#guard isNo (elemForm0 1 (-2 * x))
#guard isNo (elemForm0 1 (-1 / x ^ 2))
#guard isNo (elemForm0 1 (1 / (2 * x)))
#guard isYes (elemForm0 (-1 / x ^ 2) (2 / x ^ 2)) (-2)
#guard isYes (elemForm0 (-1 / x ^ 2) (1 / x ^ 2)) (-1)
#guard isNo (elemForm0 (-1 / x ^ 2) (1 / (2 * x ^ 2)))
-- every `yes` passes the stage check
#guard yesOkX 1 (3 + 1 / x) (elemForm0 1 (3 + 1 / x))
#guard yesOkX 1 (1 + 2 * x / (x ^ 2 + 1)) (elemForm0 1 (1 + 2 * x / (x ^ 2 + 1)))
#guard yesOkX (-1 / x ^ 2) (2 / x ^ 2) (elemForm0 (-1 / x ^ 2) (2 / x ^ 2))

end Risch.Test.ElemForm0
