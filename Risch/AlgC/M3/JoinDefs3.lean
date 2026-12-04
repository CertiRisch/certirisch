import Risch.AlgC.M3.ResDivSpec3
import Risch.AlgC.M2.RB.Run2Total

/-!
# ADR 0060 stage S3: M3-D33 (the joined factor list), verbatim from ADR 0060 Appendix A (signed off, v3)
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

/-! ## The joined residue factors (v3, re-review M-1): the R-B chain on `R(Z)`'s and `R∞(Z)`'s factors -/

/-- **M3-D33a. The joined residue polynomial** `R(Z)·R∞(Z)`: its roots are the residues at the finite
places and at the places at infinity (M3-S5). -/
def resPoly3 (inp : AlgInput) : PQ := resPoly (upper (red inp)) * rInf (upper (red inp))

/-- **M3-D33b (M2-D7 on K1). The joined factor list:** the irreducible factors over `ℚ`, monic, of
`resPoly3`, i.e. `resPoly`'s factors together with `R∞`'s (each once). The R-B branch runs on its
factors of degree ≥ 2. -/
def resFactors3 (inp : AlgInput) : List PQ :=
  (factorQ (resPoly3 inp)).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1

/-- **M3-D33c (M2's `resField` on K1).** The number field `Kᵢ = ℚ[Z]/(Rᵢ)` of the joined list's `i`-th
factor. -/
def resField3 (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactors3 inp).getD i 0).natDegree then nfParams ((resFactors3 inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

/-- **M3-D33d (M2-D17's `logBlocks` on K1).** The log blocks, one per factor of degree ≥ 2 of the joined
list. -/
def logBlocks3 (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  (List.range (resFactors3 inp).length).filterMap fun i =>
    if 2 ≤ ((resFactors3 inp).getD i 0).natDegree then
      some ((resFactors3 inp).getD i 0, logEntries ((resFactors3 inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i []))
    else none

end Risch.AlgC.M3
