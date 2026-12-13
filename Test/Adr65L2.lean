import Risch.GC.K.MaximalRed
import Risch.GC.ChainProd

/-! ADR 0065 C1, L2 (D-C1-3): `checkMax` on a curve **reducible over `ℚ(x)`**, `F = (y² − x)(y − 1)`, where
`FF C = AdjoinRoot F` has zero divisors and no `Fact (Irreducible …)` instance can exist. The certificate is the C1
prototype's Round-2 output (`~/scratch/adr65/c1/o2/emitred.gp`; one enlargement by `x − 1`, then stop), untrusted:
the checker decides. `span_eq_integralClosure_red` applies with no irreducibility hypothesis. -/

namespace Risch.GC
open CompPoly

def C_red : Curve := ⟨3, [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]]⟩
def B_red : OrderBasis := ⟨[[ofList [(-72 : ℚ)], (0 : PQ), ofList [(72 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(-1 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_red : MaxCert := MaxCert.withChain { one := [ofList [(1/72 : ℚ), (-1/72 : ℚ)], (0 : PQ), ofList [(1 : ℚ)]], m := [[[ofList [(72 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(72 : ℚ)], ofList [(-72 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[ofList [(0 : ℚ), (1 : ℚ)], ofList [(72 : ℚ)], ofList [(-72 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-1/72 : ℚ), (1/72 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (-1 : ℚ)]]], [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(0 : ℚ), (-1/72 : ℚ), (1/72 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (-1 : ℚ)]], [ofList [(0 : ℚ), (-1/72 : ℚ), (1/72 : ℚ)], (0 : PQ), ofList [(1 : ℚ)]]]], p := ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(-1 : ℚ), (1 : ℚ)], w := ofList [(20736 : ℚ)], al' := ofList [(1/20736 : ℚ)], be' := (0 : PQ), s := ofList [(-4 : ℚ)], t := ofList [(-1 : ℚ), (2 : ℚ)], U := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(0 : ℚ), (-1/144 : ℚ)], ofList [(-1/2 : ℚ)], ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1/72 : ℚ)], ofList [(0 : ℚ), (1/72 : ℚ), (1/36 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(-1 : ℚ), (-2 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1/72 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ), (2 : ℚ)], ofList [(1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], d := [ofList [(10368 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1/10368 : ℚ)], ofList [(1 : ℚ)], ofList [(-1 : ℚ)]], k := 2, Cw := [[[ofList [(72 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (144 : ℚ)], ofList [(0 : ℚ), (72 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), ofList [(144 : ℚ)], ofList [(72 : ℚ)]], [ofList [(1/72 : ℚ)], ofList [(-2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (2 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]]], Psi := [[ofList [(1/72 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/72 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(72 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), ofList [(-72 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

-- the curve is `(y² − x)(y − 1) = y³ − y² − x·y + x`
#guard C_red.low == [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]]
#guard checkMax C_red B_red MC_red
-- negative controls
#guard !checkMax C_red B_red { MC_red with w := 0 }
#guard !checkMax C_red B_red { MC_red with k := 0 }
#guard !checkMax C_red B_red { MC_red with Psi := [] }
#guard !checkMax C_red ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 1, 1]⟩ MC_red

/-- L2 applies: no irreducibility instance is in scope (none exists for this `F`). -/
example (h : checkMax C_red B_red MC_red = true) :
    B_red.spanR C_red = (integralClosure (Polynomial ℚ) (FF C_red)).toSubmodule :=
  KR.span_eq_integralClosure_red C_red B_red MC_red h

#print axioms KR.span_eq_integralClosure_red
#print axioms KR.elemR_eq_elem

end Risch.GC
