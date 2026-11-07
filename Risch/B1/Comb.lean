import Risch.B1.Recursion

/-!
# B1 (ADR 0007, signed off 2026-11-07): D4c, the combined family, and S6, S7

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- **D4c. The combined family** (new in v2; review M-1): the shipped oracle's answer when it
decides, B1's otherwise. This is the family the switch uses (D5), so the switch never loses a
question the shipped oracle decides. B1's own recursion one level down (`b1Below`) is unchanged. -/
def combFam : ElemOracleFam := fun {j} T η α =>
  match expFam T η α with
  | .undecided => b1Fam T η α
  | a => a

end Risch.B1
