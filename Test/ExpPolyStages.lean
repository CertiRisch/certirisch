import Risch

/-!
# P11a item 2: P8's polynomial stages at an exp level, executable (`Risch/Exp/PolyStages.lean`)

At `ℚ(x)(θ)`, `θ = eˣ` (`Dθ = θ`, `η₀ = 1`):
* **NoCancel1:** `Dq + θ·q = θ² + θ` has `q = θ` (`deg b = 1`); with bound `0` it answers no.
* **SPDE witness:** `spdeWit` on `(θ, θ/2 − 1, θ)` (E1's data) passes `SpdeEvX.check`; a forged
  witness (wrong `qc`) fails.
* **Normal denominator:** `ndWitExp` on E1's `b = 1/2 − 1/θ`, `c = 1` passes `check` with `h = 1`;
  on `Dy + y = 1/(θ+1)²` it finds `h = θ + 1` (and `h = 1` for the simple pole `1/(θ+1)`). A forged `h` fails.
* **Weak normalization:** `b = 1/2 − 1/θ` is weakly normalized (`q = 1`, the witness passes); for
  `f = 2·D(θ+1)/(θ+1)` (a positive integer residue `2` at the normal pole `θ + 1`) the producer
  finds `q = (θ+1)²` and the witness for `f − Dq/q` passes.
-/

namespace Risch.Test.ExpPolyStages

open Risch Risch.Exp Risch.Run CompPoly

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def θ : Lvl 1 := Lvl.t 0
instance : Differential (Lvl 0) := ⟨T0.D⟩
def η₀ : Lvl 0 := T0.D x
def η : Poly (Lvl 0) := CPolynomial.C η₀ * CPolynomial.X
def P (l : List (Lvl 0)) : Poly (Lvl 0) :=
  (l.zipIdx.map fun (c, i) => CPolynomial.C c * CPolynomial.X ^ i).sum

-- NoCancel1
#guard noCancel1X η₀ (P [0, 1]) (P [0, 1, 1]) 1 = some (P [0, 1])
#guard noCancel1X η₀ (P [0, 1]) (P [0, 1, 1]) 0 = none

-- SPDE witness on E1's polynomial problem
def a1 : Poly (Lvl 0) := P [0, 1]
def b1 : Poly (Lvl 0) := P [-1, 1 / 2]
#guard (spdeWit a1 b1 a1).check a1 b1 a1
#guard !({ spdeWit a1 b1 a1 with qc := 0 } : SpdeEvX (Lvl 0)).check a1 b1 a1

-- normal denominator
def bE1 : Lvl 1 := 1 / 2 - 1 / θ
#guard (ndWitExp η₀ bE1 1).check η bE1 1
#guard (ndWitExp η₀ bE1 1).h = 1
def g2 : Lvl 1 := 1 / (θ + 1) ^ 2
#guard (ndWitExp η₀ 1 g2).check η 1 g2
#guard (ndWitExp η₀ 1 g2).h = P [1, 1]
-- a simple normal pole needs no denominator (`h = 1`)
def g3 : Lvl 1 := 1 / (θ + 1)
#guard (ndWitExp η₀ 1 g3).h = 1
#guard !({ ndWitExp η₀ 1 g2 with h := 1 } : NormalDenomEvX (Lvl 0)).check η 1 g2

-- weak normalization
#guard (weakNormWit η₀ bE1).1 = 1
#guard (weakNormWit η₀ bE1).2.check η bE1
def f2 : Lvl 1 := 2 * (θ / (θ + 1))
#guard (weakNormWit η₀ f2).1 = P [1, 1] ^ 2
def q2 : Poly (Lvl 0) := P [1, 1] ^ 2
def toF (a : Lvl 1) : Frac (Lvl 0) := a
def f2' : Frac (Lvl 0) := toF f2 - ofP (Poly.polyDM η q2) / ofP q2
#guard (weakNormWit η₀ f2).2.check η f2'
-- negative control: `f2` itself is not weakly normalized, so its own witness fails
#guard !(weakNormEvFor η₀ f2).check η f2

end Risch.Test.ExpPolyStages
