import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M2.RB.ResFactors

/-!
# ADR 0058 part B, B4: M2-D17 `logBlocks` (body S5's, for sign-off with B4)

As amended in §11i (2026-12-01): per nonlinear residue factor `Rᵢ`, the block
`(Rᵢ, [(g_{i,k}·ψᵢ(z^k)/(mᵢ·Nᵢ), u_{i,k})]_{k < deg Rᵢ})`; linear factors give no block (their maps are
`0`, M2-S12c). `ψᵢ(z^k)` is `cs[i][k]`, the scale `g_{i,k}` is `gs[i][k]` (`1` when missing), and
`u_{i,k}` is `us[i][k]`. The signed draft's `noncomputable` (its body was a placeholder) is dropped: the run
(`resBranch2`) evaluates it.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt CompPoly Risch.AlgC.M1

/-- One nonlinear factor's block entries `(g·ψᵢ(z^k)/(m·N), u_k)`, `k < d`. -/
def logEntries (d : ℕ) (c : List PQ) (m N : ℕ) (g : List ℕ) (u : List AElt) : List (PQ × AElt) :=
  (List.range d).map fun k =>
    (pC ((g.getD k 1 : ℚ) / ((m : ℚ) * (N : ℚ))) * c.getD k 0, u.getD k default)

/-- **M2-D17 (as amended in §11i; body S5's, for sign-off with B4). The log blocks.** -/
def logBlocks (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  (List.range (resFactors inp).length).filterMap fun i =>
    if 2 ≤ ((resFactors inp).getD i 0).natDegree then
      some ((resFactors inp).getD i 0, logEntries ((resFactors inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i []))
    else none

end Risch.AlgC.M2
