import Risch.GC.ChainSpec

/-! ADR 0065 C1, P4b (`Risch/GC/ChainSpec.lean`): numerical instances of what the theorems state, on the cusp
`y² = x³` certificate of `Test/Adr65Chain.lean` (chain removed, then rebuilt by `withChain`), and the axioms. -/

namespace Risch.GC
open CompPoly

def o' : PQ := ofList [(1 : ℚ)]
def z' : PQ := 0
def x' : PQ := ofList [(0 : ℚ), (1 : ℚ)]
/-- The cusp certificate's fields (`Test/Adr65Chain.lean`'s `MC_cuspCh`) with no chain. -/
def MC0 : MaxCert := { one := [o', z'], m := [[[o', z'], [z', o']], [[z', o'], [x', z']]], p := x', e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := o', al' := o', be' := z', s := z', t := o', U := [[ofList [(1/2 : ℚ)], z'], [z', ofList [(1/2 : ℚ)]]], V := [[o', z'], [z', o']], Vi := [[o', z'], [z', o']], d := [o', x'], g := [o', x'], h := [x', o'], al := [z', z'], be := [o', o'], k := 0, Cw := [[[o', z'], [z', x']], [[z', o'], [o', z']]], Psi := [[o', z', z', z'], [z', z', o', z']], R := [[z', z'], [z', z']] }

-- (H) at N = 1: every product of 2 generators (x, b₁) has coordinates divisible by x
#guard (List.range 2).all fun a => (List.range 2).all fun b =>
  (cmul MC0 2 ((chainGens MC0 2).getD a []) ((chainGens MC0 2).getD b [])).all fun t => t % x' == 0
-- withChain fills a chain that checkChain accepts, and only k, ch, chW change
#guard checkChain (MC0.withChain 2) (MC0.withChain 2).k (MC0.withChain 2).ch (MC0.withChain 2).chW 2
  (chainGens (MC0.withChain 2) 2)
#guard (MC0.withChain 2).k == 2 && (MC0.withChain 2).m == MC0.m && (MC0.withChain 2).Psi == MC0.Psi
-- spanBasis: coordinates of a member are exact (the theorem `spanBasis_coords`), on the level-2 products
#guard let P := chainProds MC0 2 (chainGens MC0 2) (chainGens MC0 2)
  let bc := spanBasis 2 P
  P.all fun v => (List.range 2).all fun t =>
    ((List.range bc.1.length).map fun u => lget (bc.2 v) u * lget (bc.1.getD u []) t).foldl (· + ·) 0 == lget v t
-- control: without the chain, checkChain rejects (k = 0)
#guard !checkChain MC0 MC0.k MC0.ch MC0.chW 2 (chainGens MC0 2)

#print axioms spanBasis_coords
#print axioms spanBasis_span
#print axioms mkChain_lev
#print axioms checkChain_lev
#print axioms withChain_checkChain

end Risch.GC
