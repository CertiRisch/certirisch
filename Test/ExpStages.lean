import Risch

/-!
# P11a: the executable exp-level stages (`Risch/Exp/Stages.lean`)

On `ℚ(x)(θ)`, `θ = eˣ` (`Lvl 1`, `Dθ = 1·θ`, `η₀ = Dx = 1`):
* **E1's data** (path test E1, ADR P11.10): `specialDenomExpX` on `(1, 1/2 − 1/θ, 1)` gives
  `(θ, θ/2 − 1, θ, 0)` (`ν_θ(b) = −1`, no question), and `boundExpX` on that gives `0`.
* **E3's data**: `specialDenomExpX` on `(1, 1, xθ)` with the honest `yes (−1) 1` gives
  `(1, 0, xθ², −1)`.
* **Forgeries (rule 9b):** a wrong `yes` (`m = 5`) and a zero witness are rejected (`none`) at both
  stages; `no` passes.
* `ordTX` on `θ⁻¹` is `−1`, on `xθ²` is `2`, on `1` is `0`.

The agreement lemmas `specialDenomExpX_agree`, `boundExpX_agree` (proved) tie these to the model
stages, which the path tests E1–E4 run.
-/

namespace Risch.Test.ExpStages

open Risch Risch.Exp CompPoly

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def θ : Lvl 1 := Lvl.t 0

instance : Differential (Lvl 0) := ⟨T0.D⟩

def η₀ : Lvl 0 := T0.D x

#guard η₀ = 1
#guard ordTX (θ⁻¹ : Lvl 1) = -1
#guard ordTX (Lvl.up x * θ ^ 2 : Lvl 1) = 2
#guard ordTX (1 : Lvl 1) = 0

-- E1: `b = 1/2 − 1/θ`, `c = 1`
def bE1 : Lvl 1 := 1 / 2 - 1 / θ
def sdE1 := specialDenomExpX η₀ (1 : Poly (Lvl 0)) bE1 1 .no
#guard sdE1.isSome
#guard (sdE1.map fun o => (o.1.natDegree, decide (o.2.1 = θ / 2 - 1), decide (o.2.2.1 = θ), o.2.2.2)) =
  some (1, true, true, 0)
-- `boundExpX` on `(θ, θ/2 − 1, θ)`: `deg a = deg b = 1`, question `−1/2`, answer `no`: bound 0
def pb : Poly (Lvl 0) := CPolynomial.C (1 / 2) * CPolynomial.X - 1
#guard boundExpX η₀ CPolynomial.X pb CPolynomial.X .no = some 0
-- the same with a forged `yes 3 1` (`−1/2 ≠ 3·1 + 0`): rejected
#guard boundExpX η₀ CPolynomial.X pb CPolynomial.X (.yes 3 1) = none

-- E3: `b = 1`, `c = xθ`, honest `yes (−1) 1`
def cE3 : Lvl 1 := Lvl.up x * θ
def sdE3 := specialDenomExpX η₀ (1 : Poly (Lvl 0)) 1 cE3 (.yes (-1) 1)
#guard (sdE3.map fun o => (o.1.natDegree, decide (o.2.1 = 0), decide (o.2.2.1 = Lvl.up x * θ ^ 2), o.2.2.2)) =
  some (0, true, true, -1)
-- forgeries at the special denominator: wrong `m`, and `z = 0`
#guard specialDenomExpX η₀ (1 : Poly (Lvl 0)) 1 cE3 (.yes 5 1) = none
#guard specialDenomExpX η₀ (1 : Poly (Lvl 0)) 1 cE3 (.yes (-1) 0) = none
-- control: `no` passes (`n = 0`)
#guard (specialDenomExpX η₀ (1 : Poly (Lvl 0)) 1 cE3 .no).map (·.2.2.2) = some 0

end Risch.Test.ExpStages
