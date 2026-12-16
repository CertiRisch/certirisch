import Risch.AlgC.M4.P6.PlaceProdP

/-! ADR 0065 amendment D, **G2** (`ysP_eq_ysPF`): `ysPH` (Horner `coefFH`, cached `aᵢ(x(t))`) equals `ysP`'s body
  (`liftYs …`, written out, since the `@[csimp]` also rewrites `ysP` here) for monic `μ` of degrees 1 and 2, and gives
  the hand-computed branch `y = t − t³`. Control: for the non-monic `μ = 2z + 2` (the same field as `z + 1`) the
  unguarded `ysPH` differs from it, and `ysPF` falls back to it.
 Imports only the module under test and modules upstream of it, so that it can serve as a body of the
  mutation spec `notes/decisions/0065D-mutants-G2.json` (harness rule 10). -/

namespace Adr65AmendDG2Tests

open CompPoly Risch Risch.GC

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

/-! ## G2 -/

section G2
open Risch.AlgC.M4.P6

/-- `ysP`'s body, written out (the `@[csimp]` rewrites `ysP` itself to `ysPF`). -/
def ysSlow (C : Curve) (μ α η : CPolynomial ℚ) (e N : ℕ) : List (CPolynomial ℚ) :=
  liftYs C μ α (cwP C μ α η e).1 (dinvP C μ α η e) e (precP e N - 1) [nred μ η, (cwP C μ α η e).2]

/-- `y² = x³`; `y² = x²(x + 1)`; `y² = (x² + 1)(x + 3)`. -/
def cusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def nod : Curve := ⟨2, [oz [0, 0, -1, -1], 0]⟩
def q2 : Curve := ⟨2, [oz [-3, -1, -3, -1], 0]⟩

-- monic `μ`: the cusp over `x = 0`, the node's branch over `x = −1` (`e = 2`), and over `x² + 1` (`μ` of degree 2)
#guard ysPH cusp (oz [0, 1]) (oz [0, 1]) 0 2 8 == ysSlow cusp (oz [0, 1]) (oz [0, 1]) 0 2 8
#guard ysPH nod (oz [1, 1]) (oz [0, 1]) 0 2 6 == ysSlow nod (oz [1, 1]) (oz [0, 1]) 0 2 6
#guard ysPH q2 (oz [1, 0, 1]) (oz [0, 1]) 0 2 6 == ysSlow q2 (oz [1, 0, 1]) (oz [0, 1]) 0 2 6
#guard (ysSlow q2 (oz [1, 0, 1]) (oz [0, 1]) 0 2 6).length == 7
-- by hand: `x = −1 + t²` gives `y² = t²(1 − t²)²`, so `y = t − t³`
#guard ysPH nod (oz [1, 1]) (oz [0, 1]) 0 2 6 == [0, 1, 0, oz [-1], 0, 0, 0]
-- non-monic `μ = 2z + 2`: the unguarded fast path is wrong there, and `ysPF` takes the slow branch
#guard ysPH nod (oz [2, 2]) (oz [0, 1]) 0 2 6 != ysSlow nod (oz [2, 2]) (oz [0, 1]) 0 2 6
#guard ysPF nod (oz [2, 2]) (oz [0, 1]) 0 2 6 == ysSlow nod (oz [2, 2]) (oz [0, 1]) 0 2 6
#guard ysPF q2 (oz [2, 0, 2]) (oz [0, 1]) 0 2 6 == ysSlow q2 (oz [2, 0, 2]) (oz [0, 1]) 0 2 6

end G2

end Adr65AmendDG2Tests
