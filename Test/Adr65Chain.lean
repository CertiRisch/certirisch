import Risch.GC.Defs

/-! ADR 0065 C1, D-C1-1 (signed off): the (c4′) chain check in the real `checkMaxAt`, on the cusp `y² = x³`
with `Test/GCChecks.lean`'s basis `(1, y/x)` and certificate, and the compact chain `I₂ = pO` (`k = 2`). The
honest certificate passes `checkMax`; the eight chain forgeries of ADR 0065 §11.6a (`~/scratch/adr65/c1/c4chain/C4.lean`)
are rejected. -/

namespace Risch.GC
open CompPoly

def o : PQ := ofList [(1 : ℚ)]
def z : PQ := 0
def xx : PQ := ofList [(0 : ℚ), (1 : ℚ)]
def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def C_cuspInf : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cuspInf : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
/-- the level `I₂ = (x, 0), (0, x)` (= `pO`) -/
def chC : List (List (List PQ)) := [[[xx, z], [z, xx]]]
/-- honest witnesses: `x·x = x·(x,0)`; `x·b₁ = (0,x)`; `b₁·x = (0,x)`; `b₁·b₁ = (x,0)` -/
def Wc : List (List (List (List PQ))) := [[[[xx, z], [z, o]], [[z, o], [o, z]]]]
def MC_cuspCh : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, ch := chC, chW := Wc, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

-- the generators are `G = (x, 0), (0, 1)`, as the witnesses assume
#guard checkMax C_cusp B_cusp MC_cuspCh
-- forgeries (each must be rejected)
#guard !checkMax C_cusp B_cusp { MC_cuspCh with ch := [[[o, z], [z, xx]]] }            -- last level not in pO
#guard !checkMax C_cusp B_cusp { MC_cuspCh with ch := [[[o, z], [z, xx]]], chW := [[[[o, z], [z, o]], [[z, o], [o, z]]]] } -- the same, witnesses matched to it
#guard !checkMax C_cusp B_cusp { MC_cuspCh with chW := [[[[xx, z], [z, o]], [[z, o], [z, o]]]] } -- wrong witness for b₁·b₁
#guard !checkMax C_cusp B_cusp { MC_cuspCh with k := 1, ch := [], chW := [] }           -- no chain: I ⊄ pO
#guard !checkMax C_cusp B_cusp { MC_cuspCh with k := 3 }                                -- level count mismatch
#guard !checkMax C_cusp B_cusp { MC_cuspCh with k := 0, ch := [], chW := [] }           -- k = 0
#guard !checkMax C_cusp B_cusp { MC_cuspCh with ch := [[[xx, z]]], chW := [[[[xx]], [[z]]], [[[z]], [[o]]]] } -- level too small
#guard !checkMax C_cusp B_cusp { MC_cuspCh with chW := [] }                              -- witnesses missing

end Risch.GC
