import Risch.GK.C6c7.TestData
import Risch.GC.C6c7.Run

/-! ## S-K3 (f): D-K3 against the ℚ run, and the `d = 1` fallback

**D-K3 agreement** (`integrateMCcQ = ofK ∘ integrateMCcK ∘ toK` against the signed `integrateMCc`; verdicts and
written forms, each checked non-trivial): (J1) `dx/x` on `y² = x` (rational, genus 0); (Q2) `6·dx/(x² − 3)` on
`y² = x` (root-block, genus 0); (J4) `dx/x` on `y² = x³ − 2` (rational, genus 1); (H1) `dx/x` on `y² = x³ + 1`
(genus 1; **the `d = 1` fallback**: the base-point search's first fibre factor is linear, `deg π · d = 1 < 2`, so
`K[z]/(z² + 1)` is presented, `Test/Adr65GKBase.lean`); (R1) `dx/y` on `y² = x³ − 2` (C4b, genus 1, `notElementary`).
All written forms agree (none differs).

Refusals and degenerate inputs: `SK3g.lean`.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def J1 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X⟩
def Q2 : AlgInput := ⟨⟨2, [-X, 0]⟩, [6], X ^ 2 - 3⟩
def J4 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [1, 0], X⟩
def H1 : AlgInput := ⟨⟨2, [-(X ^ 3) - 1, 0]⟩, [1, 0], X⟩
def R1 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [0, 1], X ^ 3 - 2⟩

#guard outQ (Risch.GC.C6c7.integrateMCc J1) == some ([[[0]], [[0]]], [([0, 1], [([2], [[[0]], [[1]]], [[1]])])])
#guard outQ (integrateMCcQ J1) == outQ (Risch.GC.C6c7.integrateMCc J1)
#guard (outQ (Risch.GC.C6c7.integrateMCc Q2)).isSome
#guard outQ (integrateMCcQ Q2) == outQ (Risch.GC.C6c7.integrateMCc Q2)
#guard outQ (Risch.GC.C6c7.integrateMCc J4) == some ([[[0]], [[0]]], [([0, 1], [([1], [[[0], [1]], [[0]]], [[1]])])])
#guard outQ (integrateMCcQ J4) == outQ (Risch.GC.C6c7.integrateMCc J4)
#guard (outQ (Risch.GC.C6c7.integrateMCc H1)).isSome
#guard outQ (integrateMCcQ H1) == outQ (Risch.GC.C6c7.integrateMCc H1)
#guard kindQ (Risch.GC.C6c7.integrateMCc R1) == 1
#guard kindQ (integrateMCcQ R1) == 1

end Adr65DK2T
