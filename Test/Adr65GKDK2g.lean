import Risch.GK.C6c7.TestData
import Risch.GC.C6c7.Run

/-! ## S-K3 (g): refusals and degenerate inputs (checklist items 2–3)

Each refusal reason with one input over `ℚ(√2)`: a curve with `n = 1` (`invalidCurve`); `den = 0`
(`zeroDenominator`); `y² = x²` (reducible over `ℚ(x)`); `y² = 2x²` (irreducible over `ℚ(x)`, reducible over
`K(x) = ℚ(√2)(x)`); `y² = −2x²` (irreducible over `K(x)`, not absolutely irreducible): each `outOfScope` (`Valid`
fails, or `SCK` does). Over ℚ through D-K3, `y² = −x²` (irreducible over `ℚ(x)`, not absolutely irreducible):
`outOfScope`, as `integrateMCc`. Degenerate integrands on `y² = x` over `ℚ(√2)`: the empty numerator (`integral`,
`v = 0`, C4b) and the constant `√2` (`integral`).

The acceptance check over `K` (mutant M12; lead, 2026-12-22): `checkAccept` passes `absIrrDecide`'s own certificates on
`y² = x` and `y² = x³ − 2` over `ℚ(√2)` and rejects two forgeries of each (`δ₁ := 0`; `δ₁` raised by one, which only `Bi
= z^δ·B` can reject; the finite basis is no forgery here, since on these curves it equals the basis at infinity). No
forged certificate can reach the run's test: `absIrrDecide` takes no producer (only `[Field K] [DecidableEq K]`), so the
run's test is required by S-K1's proof (ADR 0065 §28.54), not by a guard.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

-- refusals over ℚ(√2)
def Cyf : Curve K2 := ⟨2, [pK [0, -1], 0]⟩
#guard whyK (integrateMCcK (⟨⟨1, [pK [0, -1]]⟩, [1], pK [0, 1]⟩ : AlgInputK K2)) == some .invalidCurve
#guard whyK (integrateMCcK (⟨Cyf, [1], 0⟩ : AlgInputK K2)) == some .zeroDenominator
#guard whyK (integrateMCcK (⟨⟨2, [pK [0, 0, -1], 0]⟩, [1], pK [0, 1]⟩ : AlgInputK K2)) == some .outOfScope
#guard whyK (integrateMCcK (⟨⟨2, [pK [0, 0, -2], 0]⟩, [1], pK [0, 1]⟩ : AlgInputK K2)) == some .outOfScope
#guard whyK (integrateMCcK (⟨⟨2, [pK [0, 0, 2], 0]⟩, [1], pK [0, 1]⟩ : AlgInputK K2)) == some .outOfScope
-- ℚ through D-K3: irreducible over ℚ(x), not absolutely irreducible
def Ni : AlgInput := ⟨⟨2, [X ^ 2, 0]⟩, [1], X⟩
#guard whyQ (integrateMCcQ Ni) == some .outOfScope
#guard whyQ (Risch.GC.C6c7.integrateMCc Ni) == some .outOfScope
-- degenerate integrands (C4b)
#guard routeK (⟨Cyf, [], 1⟩ : AlgInputK K2) == some (true, 0, true, true)
#guard outK (integrateMCcK (⟨Cyf, [], 1⟩ : AlgInputK K2)) == some ([[[[0, 0]]], [[[0, 0]]]], [])
#guard kindK (integrateMCcK (⟨Cyf, [pK [r2]], 1⟩ : AlgInputK K2)) == 0

-- the acceptance check over K: honest certificates pass, forgeries fail
def Cg1 : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
#guard accK Cyf
#guard !accBadδK Cyf
#guard !accBadδ1K Cyf
#guard accK Cg1
#guard !accBadδK Cg1
#guard !accBadδ1K Cg1

end Adr65DK2T
