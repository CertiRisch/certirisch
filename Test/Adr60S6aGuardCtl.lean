import Risch

/-!
# ADR 0060 S6a: the negative controls of the 1.1.3.4:909 and 912 guards

Neighbouring entries on the Fermat cubic `y³ = 1 − x³`, which Rubi also gives as special functions, are
`notElementary`. This shows that the guards in `Test/Adr60S6aGuard909.lean` and `Test/Adr60S6aGuard912.lean` do not
pass on every input of the curve. See `notes/findings/2026-12-rubi-pseudo-elliptic.md`.

* 1.1.3.4:910: `f = x³·y/(1 − x⁶)`.
* 1.1.3.4:911: `f = y/(1 − x⁶)`.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6aGuardCtl

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def fermat : Curve := sup 3 (q [1, 0, 0, -1])
def ctl910 : AlgInput := ⟨fermat, [0, q [0, 0, 0, 1], 0], q [1, 0, 0, 0, 0, 0, -1]⟩
def ctl911 : AlgInput := ⟨fermat, [0, q [1], 0], q [1, 0, 0, 0, 0, 0, -1]⟩

def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"

#guard kind (integrateM3 ctl910) == "notElementary"
#guard kind (integrateM3 ctl911) == "notElementary"

end Adr60S6aGuardCtl
