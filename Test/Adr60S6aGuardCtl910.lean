import Risch

/-!
# ADR 0060 S6a: the negative control of the 1.1.3.4:909 guard (entry 910)

A neighbouring entry on the Fermat cubic `y³ = 1 − x³`, which Rubi also gives as special functions, is
`notElementary`. This shows that the guard in `Test/Adr60S6aGuard909.lean` does not pass on every input of the
curve. See `notes/findings/2026-12-rubi-pseudo-elliptic.md`.

* 1.1.3.4:910: `f = x³·y/(1 − x⁶)`.

One control per file (ADR 0060 §11ay): each is one interpreted run of the integrator, about 75 s solo; the two
together timed out in the gate's parallel phase (merge 78a42333).
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6aGuardCtl910

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def fermat : Curve := sup 3 (q [1, 0, 0, -1])
def ctl910 : AlgInput := ⟨fermat, [0, q [0, 0, 0, 1], 0], q [1, 0, 0, 0, 0, 0, -1]⟩

def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"

#guard kind (integrateM3 ctl910) == "notElementary"

end Adr60S6aGuardCtl910
