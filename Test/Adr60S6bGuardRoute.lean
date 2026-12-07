import Risch

/-!
# ADR 0060 S6b (§11az): BodyV3 routes on the upper part's residues only

BodyV2 routed on `resZero3`/`resRational3`, which also read the `y`-free part's residues (`resPolyQ`), and
answered `notElementary` on `inpE`, which is elementary. BodyV3 (signed off 2026-12-07) routes as milestone 2 does: on
`resPoly` of the upper part and `R∞` only; the `y`-free part always goes to `ratPart2`.

On the Fermat cubic `y³ = 1 − x³`:
* `inpE`: `f = (x + y)′/(x + y) + 1/(x² − 2)`, elementary (`log(x + y)` plus logs over `ℚ(√2)`; checked numerically,
  §11az). Its upper residues are rational, its `y`-free residues `±1/(2√2)`: the rational path, not R-B.
* `inpU` (control): the first term alone.
* `inpZ`: `y′ + 1/(x² − 2)`, the residue-free analogue: its upper part is residue-free, its `y`-free residues
  irrational. BodyV3 takes the residue-free path (BodyV2 took R-B with a monomial joined list).
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6bGuardRoute

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def fermat : Curve := sup 3 (q [1, 0, 0, -1])
def inpE : AlgInput := ⟨fermat, [q [-1, 0, 0, 1], q [0, -2, 0, 1], q [2, 0, -1]], q [2, 0, -1, -2, 0, 1]⟩
def inpU : AlgInput := ⟨fermat, [0, q [0, -2, 0, 1], q [2, 0, -1]], q [2, 0, -1, -2, 0, 1]⟩
def inpZ : AlgInput := ⟨fermat, [q [1, 0, 0, -1], q [0, 0, 2, 0, -1]], q [-2, 0, 1, 2, 0, -1]⟩

def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"

-- the routing: `inpE` takes the rational path (`upRational3`, not `upZero3`); `inpZ` the residue-free path
#guard (upZero3 (red (normIn inpE)), upRational3 (red (normIn inpE))) == (false, true)
#guard (upZero3 (red (normIn inpZ)), resZero3 (red (normIn inpZ))) == (true, false)
-- the answers
#guard kind (integrateM3 inpE) == "integral"
#guard kind (integrateM3 inpU) == "integral"
#guard kind (integrateM3 inpZ) == "integral"

end Adr60S6bGuardRoute
