import Risch.GK.C6c7.TestData
import Risch.GC.C6c7.Run

/-! ## S-K3 (f): D-K3 against the ℚ run, and the `d = 1` fallback

**D-K3 agreement** (`integrateMCcQ = ofK ∘ integrateMCcK ∘ toK` against the signed `integrateMCc`, removed in ADR 0065 §28.59, so its answers are now literals; verdicts and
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

-- the old run's answers, as literals since its removal (ADR 0065 §28.59; computed on main 0dd3d31a1, where the
-- agreement `outQ (integrateMCcQ ·) == outQ (integrateMCc ·)` held on all five)
#guard outQ (integrateMCcQ J1) == some ([[[0]], [[0]]], [([0, 1], [([2], [[[0]], [[1]]], [[1]])])])
#guard outQ (integrateMCcQ Q2) == some ([[[0]], [[0]]], [([-3, 0, 1], [([0], [[[1]], [[0]]], [[1]]), ([0, 1 / 2], [[[0, -1], [1]], [[0]]], [[0, 1], [1]])])])
#guard outQ (integrateMCcQ J4) == some ([[[0]], [[0]]], [([0, 1], [([1], [[[0], [1]], [[0]]], [[1]])])])
#guard outQ (integrateMCcQ H1) == some ([[[0]], [[0]]], [([0, 1], [([1], [[[0], [1]], [[0]]], [[1]])])])
#guard kindQ (integrateMCcQ R1) == 1
#guard kindQ (integrateMCcQ R1) == 1

end Adr65DK2T
