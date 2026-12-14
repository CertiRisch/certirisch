import Risch

/-!
# ADR 0043's tests (Appendix B v2, verbatim, then the build's additions): GI5b's root terms and run

Lines 15–508 of `Test/Adr35Checks.lean` (on `main`, `e41e9424`) are copied unchanged below the
header: ADR 0035's curve data (`py/prod35.py`, untrusted), left inverses, untrusted Lean producers
(`qFin`, `mkRW`, `finishG`, `mk5`, …) and GI5a's corpus certificates on the Picard curve and
`x⁴ + y⁴ = 1`. GI5b's own tests follow ("ADR 0043").
-/

namespace Risch.GC

open CompPoly

def C_pic5 : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic5 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic5 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def Bi_pic5 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic5 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def PW_pic5_p01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic5_p0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic50 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5_p01, PW_pic5_p0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic5_p4 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/18432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11/10616832 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-19/84934656 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FW_pic51 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_pic5_p4], []⟩

def PW_pic5_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic5 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5_pinf], []⟩

def S_pic5 : WSupp := ⟨[FW_pic50, FW_pic51], FWi_pic5⟩

def IA_pic5 : ℚ := (1 : ℚ)
def IC_pic5 : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_fer : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩

def B_fer : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_fer : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4

def Bi_fer : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_fer : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-256 : ℚ)], al' := ofList [(1/256 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4

def PW_fer_f1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 4, c := ofList [(-1/4 : ℚ)], cinv := ofList [(-4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer0 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_fer_f1], []⟩

def PW_fer_fm1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(-1 : ℚ)], e := 4, c := ofList [(1/4 : ℚ)], cinv := ofList [(4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer1 : FibreW := ⟨ofList [(1 : ℚ), (1 : ℚ)], [PW_fer_fm1], []⟩

def PW_fer_fi : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer2 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_fer_fi], []⟩

def PW_fer_f01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-1463/65536 : ℚ)], dinv := ofList [(1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_fer_f0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(1463/65536 : ℚ)], dinv := ofList [(-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_fer_f0i : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)] }

def FW_fer3 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_fer_f01, PW_fer_f0m, PW_fer_f0i], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]]⟩

def PW_fer_finf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_fer : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_fer_finf], []⟩

def S_fer : WSupp := ⟨[FW_fer0, FW_fer1, FW_fer2, FW_fer3], FWi_fer⟩

def IA_fer : ℚ := (2 : ℚ)
def IC_fer : IrrCert := ⟨13, [([0, 0, 0, 10], [7])]⟩

def C_pic5c : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic5c : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic5c : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def Bi_pic5c : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic5c : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def PW_pic5c_p01c : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic5c_p0wc : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic5c0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5c_p01c, PW_pic5c_p0wc], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic5c_p4c : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/18432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11/10616832 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-19/84934656 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FW_pic5c1 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_pic5c_p4c], []⟩

def PW_pic5c_pinfc : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(8 : ℚ)], cinv := ofList [(1/8 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(16384/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/48 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic5c : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5c_pinfc], []⟩

def S_pic5c : WSupp := ⟨[FW_pic5c0, FW_pic5c1], FWi_pic5c⟩

def IA_pic5c : ℚ := (1 : ℚ)
def IC_pic5c : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MC_cusp : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def Bi_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_cusp : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def PW_cusp_c0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_c0], []⟩

def PW_cusp_c1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(3/128 : ℚ)], ofList [(-3/256 : ℚ)], ofList [(7/1024 : ℚ)], ofList [(-9/2048 : ℚ)], ofList [(99/32768 : ℚ)], ofList [(-143/65536 : ℚ)], ofList [(429/262144 : ℚ)], ofList [(-663/524288 : ℚ)], ofList [(4199/4194304 : ℚ)], ofList [(-6783/8388608 : ℚ)], ofList [(22287/33554432 : ℚ)], ofList [(-37145/67108864 : ℚ)], ofList [(1002915/2147483648 : ℚ)], ofList [(-1710855/4294967296 : ℚ)], ofList [(5892945/17179869184 : ℚ)], ofList [(-10235115/34359738368 : ℚ)], ofList [(71645805/274877906944 : ℚ)], ofList [(-126233085/549755813888 : ℚ)], ofList [(447553665/2199023255552 : ℚ)], ofList [(-797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(11435320455/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_c1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-3/128 : ℚ)], ofList [(3/256 : ℚ)], ofList [(-7/1024 : ℚ)], ofList [(9/2048 : ℚ)], ofList [(-99/32768 : ℚ)], ofList [(143/65536 : ℚ)], ofList [(-429/262144 : ℚ)], ofList [(663/524288 : ℚ)], ofList [(-4199/4194304 : ℚ)], ofList [(6783/8388608 : ℚ)], ofList [(-22287/33554432 : ℚ)], ofList [(37145/67108864 : ℚ)], ofList [(-1002915/2147483648 : ℚ)], ofList [(1710855/4294967296 : ℚ)], ofList [(-5892945/17179869184 : ℚ)], ofList [(10235115/34359738368 : ℚ)], ofList [(-71645805/274877906944 : ℚ)], ofList [(126233085/549755813888 : ℚ)], ofList [(-447553665/2199023255552 : ℚ)], ofList [(797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-11435320455/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_c1p, PW_cusp_c1m], [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]]⟩

def PW_cusp_c2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], ofList [(0 : ℚ), (-3/1024 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (7/8192 : ℚ)], ofList [(0 : ℚ), (-9/16384 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (99/524288 : ℚ)], ofList [(0 : ℚ), (-143/1048576 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (429/8388608 : ℚ)], ofList [(0 : ℚ), (-663/16777216 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4199/268435456 : ℚ)], ofList [(0 : ℚ), (-6783/536870912 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (22287/4294967296 : ℚ)], ofList [(0 : ℚ), (-37145/8589934592 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1002915/549755813888 : ℚ)], ofList [(0 : ℚ), (-1710855/1099511627776 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (5892945/8796093022208 : ℚ)], ofList [(0 : ℚ), (-10235115/17592186044416 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (71645805/281474976710656 : ℚ)], ofList [(0 : ℚ), (-126233085/562949953421312 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (447553665/4503599627370496 : ℚ)], ofList [(0 : ℚ), (-797813055/9007199254740992 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (11435320455/288230376151711744 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_cusp2 : FibreW := ⟨ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_cusp_c2], []⟩

def PW_cusp_cinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_cusp : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_cinf], []⟩

def PW_cusp_ct1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-1/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-5/128 : ℚ)], ofList [(7/256 : ℚ)], ofList [(-21/1024 : ℚ)], ofList [(33/2048 : ℚ)], ofList [(-429/32768 : ℚ)], ofList [(715/65536 : ℚ)], ofList [(-2431/262144 : ℚ)], ofList [(4199/524288 : ℚ)], ofList [(-29393/4194304 : ℚ)], ofList [(52003/8388608 : ℚ)], ofList [(-185725/33554432 : ℚ)], ofList [(334305/67108864 : ℚ)], ofList [(-9694845/2147483648 : ℚ)], ofList [(17678835/4294967296 : ℚ)], ofList [(-64822395/17179869184 : ℚ)], ofList [(119409675/34359738368 : ℚ)], ofList [(-883631595/274877906944 : ℚ)], ofList [(1641030105/549755813888 : ℚ)], ofList [(-6116566755/2199023255552 : ℚ)], ofList [(11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-171529806825/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_ct1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-1/2 : ℚ)], ofList [(1/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(5/128 : ℚ)], ofList [(-7/256 : ℚ)], ofList [(21/1024 : ℚ)], ofList [(-33/2048 : ℚ)], ofList [(429/32768 : ℚ)], ofList [(-715/65536 : ℚ)], ofList [(2431/262144 : ℚ)], ofList [(-4199/524288 : ℚ)], ofList [(29393/4194304 : ℚ)], ofList [(-52003/8388608 : ℚ)], ofList [(185725/33554432 : ℚ)], ofList [(-334305/67108864 : ℚ)], ofList [(9694845/2147483648 : ℚ)], ofList [(-17678835/4294967296 : ℚ)], ofList [(64822395/17179869184 : ℚ)], ofList [(-119409675/34359738368 : ℚ)], ofList [(883631595/274877906944 : ℚ)], ofList [(-1641030105/549755813888 : ℚ)], ofList [(6116566755/2199023255552 : ℚ)], ofList [(-11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(171529806825/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWt1_cusp : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_ct1p, PW_cusp_ct1m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_cusp : WSupp := ⟨[FW_cusp0, FW_cusp1, FW_cusp2], FWi_cusp⟩

def IA_cusp : ℚ := (2 : ℚ)
def IC_cusp : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_six2 : Curve := ⟨2, [ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six2 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/12 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def Bi_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six2 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (8 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def PW_six2_r6 : PlaceW := { πIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, μ := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(0 : ℚ), (-1/12 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), ofList [(-5/48 : ℚ)], (0 : PQ), ofList [(85/13824 : ℚ)], (0 : PQ), ofList [(-55/663552 : ℚ)], (0 : PQ), ofList [(-1309/382205952 : ℚ)], (0 : PQ), ofList [(-371/2038431744 : ℚ)], (0 : PQ), ofList [(-7055/5283615080448 : ℚ)], (0 : PQ), ofList [(176545/253613523861504 : ℚ)], (0 : PQ), ofList [(17463139/292162779488452608 : ℚ)], (0 : PQ), ofList [(16996793/14023813415445725184 : ℚ)], (0 : PQ), ofList [(-826787141/4038858263648368852992 : ℚ)], (0 : PQ), ofList [(-467012105/21540577406124633882624 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)] }

def FW_six20 : FibreW := ⟨ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_six2_r6], []⟩

def PW_six2_rinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/8 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six2_rinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/8 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six2 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six2_rinfp, PW_six2_rinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six2 : WSupp := ⟨[FW_six20], FWi_six2⟩

def IA_six2 : ℚ := (0 : ℚ)
def IC_six2 : IrrCert := ⟨3, [([0, 2], [1])]⟩

def M_p5_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p5_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p5_7inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(7 : ℤ)]⟩
def LC_p5_7inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_f_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ), (0 : ℤ), (0 : ℤ)]], [(0 : ℤ)]⟩
def LC_f_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0, 0], hexp := [0, 0, 0, 0], gexp := [0, 0, 0, 0], L := [[], [], [], []], Linf := [] }

def M_f_2inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ), (0 : ℤ), (0 : ℤ)]], [(2 : ℤ)]⟩
def LC_f_2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0, 0], hexp := [0, 0, 0, 0], gexp := [0, 0, 0, 0], L := [[], [], [], []], Linf := [] }

def M_p5c_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p5c_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_c5_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c5_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_s2_zero : Mults := ⟨[[(0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_s2_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_c5_3inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(3 : ℤ)]⟩
def LC_c5_3inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

end Risch.GC

namespace Risch.GC
open CompPoly
def LCL_p5_zero : LCert := { LC_p5_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p5_7inf : LCert := { LC_p5_7inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_f_zero : LCert := { LC_f_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_f_2inf : LCert := { LC_f_2inf with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_p5c_zero : LCert := { LC_p5c_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1/4096 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/16384 : ℚ)], [(0 : ℚ), (1/8192 : ℚ), (0 : ℚ)]] }
def LCL_c5_zero : LCert := { LC_c5_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_s2_zero : LCert := { LC_s2_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_c5_3inf : LCert := { LC_c5_3inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
end Risch.GC

/-! # ADR 0035 draft, Appendix B: tests (`#guard`s; curve data from `py/prod35.py`, untrusted) -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Untrusted producers (Lean, for the tests)

The quotient series at places over `∞` and the linear solve are ADR 0032's (`Test/Adr32Checks.lean`,
`qProd`, `solveLin`), copied. The finite-place quotient series `qFin` is new; it inverts `D̃(0)`
in `ℚ(θ)` by the extended Euclidean algorithm (`invMod`). -/

def qProd5 (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  let d0inv : ℚ := ((lget den 0).coeff 0)⁻¹
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget den (k - i)).sum
    q ++ [nred w.μ (pC d0inv * (lget num k - acc))]) []

/-- `a⁻¹ mod μ` by the extended Euclidean algorithm (untrusted; `0` if `a ≡ 0`). -/
def invMod (μ a : PQ) : PQ :=
  let rec go : ℕ → PQ → PQ → PQ → PQ → PQ
    | 0, _, _, _, _ => 0
    | k + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0.natDegree = 0 then nred μ (pC ((r0.coeff 0)⁻¹) * s0) else 0)
      else let q := r0 / r1; go k r1 (r0 - q * r1) s1 (s0 - q * s1)
  go (μ.natDegree + 3) μ (nred μ a) 0 1

def qFin (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  let d0 := nred w.μ (lget dsh 0)
  let inv : PQ := if d0.natDegree = 0 then pC ((d0.coeff 0)⁻¹) else invMod w.μ d0
  if K < 0 then [] else
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget dsh (k - i)).sum
    q ++ [nred w.μ (inv * (lget num k - acc))]) []

def solveLin5 (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let deg := (rhs ++ cols.flatten).foldl (fun a p => max a (p.natDegree + 1)) 1
  let rowsIdx := (List.range n).flatMap fun k => (List.range deg).map fun m => (k, m)
  let nr := rowsIdx.length
  let nc := cols.length
  let rows : List (List ℚ) := (List.range nr).map fun r =>
    let (k, m) := rowsIdx.getD r (0, 0)
    (cols.map fun col => (lget col k).coeff m) ++ [(lget rhs k).coeff m] ++
      (List.range nr).map fun r' => if r = r' then 1 else 0
  let step := fun (st : List (List ℚ) × List (ℕ × ℕ) × ℕ) (col : ℕ) =>
    let (rs, piv, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, piv, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, piv ++ [(r0, col)], r0 + 1)
  let (rs, piv, rk) := (List.range nc).foldl step (rows, [], 0)
  match (List.range rs.length).find? (fun i => rk ≤ i ∧ (rs.getD i []).getD nc 0 ≠ 0) with
  | some i =>
    let lamFlat := ((rs.getD i []).drop (nc + 1))
    .incons ((List.range n).map fun k => (List.range deg).map fun m => lamFlat.getD (k * deg + m) 0)
  | none =>
    .sol ((List.range nc).map fun col =>
      match piv.find? (fun pc => pc.2 = col) with
      | some (r, _) => (rs.getD r []).getD nc 0
      | none => 0)

/-- The residue witnesses for a certificate's remainder `c.hw.r`. -/
def mkRW (C : Curve) (c : GCert) : ResW :=
  ⟨c.s.fins.map (fun fw => fw.places.map (qFin C c.B c.hw.r)),
   c.s.inf.places.map (qProd5 C c.B c.hw.r)⟩

/-- Fill in a certificate's `qs` and linear witness (ADR 0032's `finish2`). -/
def finishG (C : Curve) (c : GCert) : GCert :=
  let c := { c with qs := c.s.inf.places.map fun w => qProd5 C c.B c.hw.r w }
  { c with lin := solveLin5 C.n c }

/-- The remainder's witnesses, finished against the remainder the run computes. -/
def finishRem (C : Curve) (c : GCert) (ts : List LogTerm) (w : RemW) : RemW :=
  let c1 := finishG C (c.withRem (remG C.n c ts) w)
  { w with qs := c1.qs, lin := c1.lin }

/-- A GI5a certificate whose base Hermite remainder is `g` itself (`h = 0`, Bézout pair `s, t`),
with computed residue witnesses and a finished remainder. -/
def mk5 (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm) (w : RemW) : GCert5 :=
  let c := finishG C { base with g := g, hw := ⟨⟨[], 1⟩, g, s, t⟩, k := 1, Q := [] }
  ⟨c, mkRW C c, ts, finishRem C c ts w⟩

/-- A result's tag (for the guards). -/
def tag5 {inp : GInput} : GResult5 inp → String
  | .integral _ ts => s!"integral/{ts.length}"
  | .notElementary _ ts => s!"notElementary/{ts.length}"
  | .refused (.base r) => s!"base {repr r}"
  | .refused .residueCheckFailed => "residueCheckFailed"
  | .refused (.residuesIrrational A) => s!"irrational {A}"
  | .refused (.logPartUnproved D) => s!"unproved {D.fin} {D.inf}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- The rational residues the run reads (for the guards). -/
def resRead (C : Curve) (c5 : GCert5) : Option (List (List ℚ) × List ℚ) :=
  (readRes C c5.base c5.rw).map fun v => let ρ := ratRes c5.base.s v; (ρ.fin, ρ.inf)

/-! ## Bézout pairs (sympy, untrusted) -/

def BZs_x : PQ := ofList [(0 : ℚ)]
def BZt_x : PQ := ofList [(1 : ℚ)]
def BZs_3xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/12 : ℚ)]
def BZt_3xEp : PQ := ofList [(1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/12 : ℚ)]
def BZs_xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEp : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_3Ep : PQ := ofList [(1/3 : ℚ)]
def BZt_3Ep : PQ := ofList [(0 : ℚ), (-1/12 : ℚ)]
def BZs_Ep : PQ := ofList [(1 : ℚ)]
def BZt_Ep : PQ := ofList [(0 : ℚ), (-1/4 : ℚ)]
def BZs_xEf : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEf : PQ := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_Ef : PQ := ofList [(-1 : ℚ)]
def BZt_Ef : PQ := ofList [(0 : ℚ), (1/4 : ℚ)]

/-! ## The Picard curve `y³ = x⁴ + 1` (fibres `x`, `x⁴ + 1`; the rational place at `∞`) -/

def Ep : PQ := ofList [(1 : ℚ), 0, 0, 0, 1]

/-- `E·bᵢ′ = Σ Mᵢₖ bₖ` on the power basis: `y′ = (4x³/3)·y/(x⁴ + 1)`. -/
def DWp : DerivW := ⟨Ep, [[0, 0, 0], [0, pC (4/3) * pX ^ 3, 0], [0, 0, pC (8/3) * pX ^ 3]]⟩

/-- `−f + (y/3)·f_y = x⁴ + 1` (fibres `[x, x⁴ + 1]`, exponents `[0, 1]`). -/
def COVp : CoverW := ⟨[0, 1], [pC (-1)], [0, pC (1/3)]⟩

def baseP : GCert :=
  { a := IA_pic5, irr := IC_pic5, B := B_pic5, mc := MC_pic5, Bi := Bi_pic5, mci := MCi_pic5,
    s := S_pic5, A := (true, 0, 0), cov := COVp, dw := DWp, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = p01 + p0w − 3·∞`: `u = x`, `u⁻¹ = 1/x`. -/
def PCx : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
def Mx : Mults := ⟨[[1, 1], [0]], [-3]⟩
/-- `(y − 1) = 4·p01 − 4·∞` (order 4 in `Pic⁰`): `u⁻¹ = (y² + y + 1)/x⁴`. -/
def PCy1 : PCert := ⟨[pC (-1), 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
def My1 : Mults := ⟨[[4, 0], [0]], [-4]⟩

def Tx : LogTerm := ⟨1, Mx, PCx⟩
def Ty1q : LogTerm := ⟨1/4, My1, PCy1⟩

/-- The remainder `0`: `h = 0`, `r = 0`, `L(0)`. -/
def RZp : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_p5_zero, .sol []⟩

/-- **P1.** `∫ dx/x = log x`. -/
def INp1 : GInput := ⟨C_pic5, [1], pX⟩
def Gp1 : BElt := ⟨[1, 0, 0], pX⟩
def CEp1 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [Tx] RZp

/-- **P2.** `∫ (1/4)·(y − 1)′/(y − 1) = (1/4)·log(y − 1)`: `g = (E + y + y²)/(3xE)`; the divisor
`p01 − ∞` has order 4 (its principal multiple `(y − 1)` is exhibited). -/
def INp2 : GInput := ⟨C_pic5, [Ep, 1, 1], pC 3 * pX * Ep⟩
def Gp2 : BElt := ⟨[Ep, 1, 1], pC 3 * pX * Ep⟩
def CEp2 : GCert5 := mk5 C_pic5 baseP Gp2 BZs_3xEp BZt_3xEp [Ty1q] RZp

/-- **P3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `(xy)′` goes through ADR 0032's linear system
(`D∞ = 7·∞`). -/
def G3c : PQ := ofList [3, 0, 0, 0, 7]
def INp3 : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3c], pC 3 * pX * Ep⟩
def Gp3 : BElt := ⟨[pC 3 * Ep, pX * G3c, 0], pC 3 * pX * Ep⟩
def RWp3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3c, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3c ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3 : GCert5 := mk5 C_pic5 baseP Gp3 BZs_3xEp BZt_3xEp [Tx] RWp3

/-- **P3b.** `1/x + y(7x⁴ + 6)/(3E) = 1/x + (xy)′ + 1/y²` (this draft's first P3, with the numerator
of `(xy)′` on `y³ = x⁴ + 2` copied by mistake): the remainder `(xy)′ + dx/y²` (`dx/y²` holomorphic)
fails the system, and the run answers `notElementary`, which is true. -/
def G3b : PQ := ofList [6, 0, 0, 0, 7]
def INp3b : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3b], pC 3 * pX * Ep⟩
def Gp3b : BElt := ⟨[pC 3 * Ep, pX * G3b, 0], pC 3 * pX * Ep⟩
def RWp3b : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3b, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3b ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3b : GCert5 := mk5 C_pic5 baseP Gp3b BZs_3xEp BZt_3xEp [Tx] RWp3b

/-- **P4.** `1/x + 1/y`: the log part `log x` is exhibited; the remainder `1/y = y²/E` (a
holomorphic differential) fails ADR 0032's system: `notElementary`. -/
def INp4 : GInput := ⟨C_pic5, [Ep, 0, pX], pX * Ep⟩
def Gp4 : BElt := ⟨[Ep, 0, pX], pX * Ep⟩
def RWp4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, 0, 1], Ep⟩, BZs_Ep, BZt_Ep⟩, 3, [Ep, 0, 0], [], LCL_p5_zero, .sol []⟩
def CEp4 : GCert5 := mk5 C_pic5 baseP Gp4 BZs_xEp BZt_xEp [Tx] RWp4

/-- **P5.** Two log terms: `∫ (2/x − (1/2)(y − 1)′/(y − 1)) = 2 log x − (1/2) log(y − 1)`;
`g = (4E − 2y − 2y²)/(3xE)`. Residues `0` at `p01`, `2` at `p0w`, `−4` at `∞`. -/
def INp5 : GInput := ⟨C_pic5, [pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Gp5 : BElt := ⟨[pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Ty1h : LogTerm := ⟨-1/2, My1, PCy1⟩
def Tx2 : LogTerm := ⟨2, Mx, PCx⟩
def CEp5 : GCert5 := mk5 C_pic5 baseP Gp5 BZs_3xEp BZt_3xEp [Tx2, Ty1h] RZp

/-- **P6.** `y/x`: residue `θ` (a cube root of unity) at `p0w`: `residuesIrrational` (GI5b). -/
def INp6 : GInput := ⟨C_pic5, [0, 1], pX⟩
def Gp6 : BElt := ⟨[0, 1, 0], pX⟩
def CEp6 : GCert5 := mk5 C_pic5 baseP Gp6 BZs_x BZt_x [] RZp

/-- **P7.** `1/x` with no log part: `logPartUnproved`, citing `D = p01 + p0w − 3·∞`. -/
def CEp7 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [] RZp

/-- **P8 (conservativity).** `1/y = y²/E`, residue-free: ADR 0032's run answers `notElementary`
through its producer; GI5a's answer is the same, with no log terms. -/
def INp8 : GInput := ⟨C_pic5, [0, 0, 1], Ep⟩
def Gp8 : BElt := ⟨[0, 0, 1], Ep⟩
def baseP8 : GCert := finishG C_pic5
  { baseP with g := Gp8, hw := ⟨⟨[], 1⟩, Gp8, BZs_Ep, BZt_Ep⟩, k := 3, Q := [Ep, 0, 0], lc := LCL_p5_zero }
def CEp8 : GCert5 := ⟨baseP8, default, [], default⟩

/-! ## `x⁴ + y⁴ = 1` (fibres `x − 1`, `x + 1`, `x² + 1`, `x`; `∞` with residue field `ℚ(ζ₈)`) -/

def Ef : PQ := ofList [(-1 : ℚ), 0, 0, 0, 1]

/-- `y′ = x³·y/(x⁴ − 1)`. -/
def DWf : DerivW := ⟨Ef, [[0, 0, 0, 0], [0, pX ^ 3, 0, 0], [0, 0, pC 2 * pX ^ 3, 0], [0, 0, 0, pC 3 * pX ^ 3]]⟩

/-- `f − (y/4)·f_y = x⁴ − 1 = (x − 1)(x + 1)(x² + 1)`. -/
def COVf : CoverW := ⟨[1, 1, 1, 0], [1], [0, pC (-1/4)]⟩

def baseF : GCert :=
  { a := IA_fer, irr := IC_fer, B := B_fer, mc := MC_fer, Bi := Bi_fer, mci := MCi_fer,
    s := S_fer, A := (false, 0, 0), cov := COVf, dw := DWf, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = f01 + f0m + f0i − ∞` (the place at `∞` has degree 4). -/
def PCxf : PCert := ⟨[pX, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]⟩
def Mxf : Mults := ⟨[[0], [0], [0], [1, 1, 1]], [-1]⟩
/-- `(y − 1) = 4·f01 − ∞`: `u⁻¹ = −(y³ + y² + y + 1)/x⁴`. -/
def PCy1f : PCert := ⟨[pC (-1), 1, 0, 0], [0, 0, 0, 0], [pC (-1), pC (-1), pC (-1), pC (-1)], [0, 0, 0, 4]⟩
def My1f : Mults := ⟨[[0], [0], [0], [4, 0, 0]], [-1]⟩

def RZf : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_f_zero, .sol []⟩

/-- **F1.** `∫ (y − 1)′/(y − 1) = log(y − 1)`: `g = (Ef − y − y² − y³)/(x·Ef)`. -/
def INf1 : GInput := ⟨C_fer, [Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def Gf1 : BElt := ⟨[Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def CEf1 : GCert5 := mk5 C_fer baseF Gf1 BZs_xEf BZt_xEf [⟨1, My1f, PCy1f⟩] RZf

/-- **F2.** `∫ dx/x = log x` (residue `1` at three places over `x = 0`, `−1` at `∞`). -/
def INf2 : GInput := ⟨C_fer, [1], pX⟩
def Gf2 : BElt := ⟨[1, 0, 0, 0], pX⟩
def CEf2 : GCert5 := mk5 C_fer baseF Gf2 BZs_x BZt_x [⟨1, Mxf, PCxf⟩] RZf

/-- **F3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `y(2x⁴ − 1)/Ef` (`D∞ = 2·∞`). -/
def G3f : PQ := ofList [-1, 0, 0, 0, 2]
def INf3 : GInput := ⟨C_fer, [Ef, pX * G3f], pX * Ef⟩
def Gf3 : BElt := ⟨[Ef, pX * G3f, 0, 0], pX * Ef⟩
def RWf3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3f, 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4,
  [-(G3f ^ 4), 0, 0, 0], [], LCL_f_2inf, .sol []⟩
def CEf3 : GCert5 := mk5 C_fer baseF Gf3 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf3

/-- **F4.** `1/x + 1/y³`: the remainder `−y/Ef` (`dx/y³`, holomorphic) fails the system:
`notElementary`. -/
def INf4 : GInput := ⟨C_fer, [Ef, -pX], pX * Ef⟩
def Gf4 : BElt := ⟨[Ef, -pX, 0, 0], pX * Ef⟩
def RWf4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, pC (-1), 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4, [pC (-1), 0, 0, 0], [],
  LCL_f_zero, .sol []⟩
def CEf4 : GCert5 := mk5 C_fer baseF Gf4 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf4

/-- **F5.** `∫ ((1/4)(y − 1)′/(y − 1) − 1/x) = (1/4) log(y − 1) − log x`: residue `3/4` at `∞`. -/
def INf5 : GInput := ⟨C_fer, [pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def Gf5 : BElt := ⟨[pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def CEf5 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [⟨1/4, My1f, PCy1f⟩, ⟨-1, Mxf, PCxf⟩] RZf

/-- **F6.** `y/x`: residue `θ` (`θ² = −1`) at `f0i`: `residuesIrrational`. -/
def INf6 : GInput := ⟨C_fer, [0, 1], pX⟩
def Gf6 : BElt := ⟨[0, 1, 0, 0], pX⟩
def CEf6 : GCert5 := mk5 C_fer baseF Gf6 BZs_x BZt_x [] RZf

/-- **F7.** F5's integrand with no log part: `logPartUnproved` cites `D = 4·ρ` (`N = 4`). -/
def CEf7 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [] RZf


/-! # ADR 0043 (GI5b): tests

Untrusted helpers first (`tag5b`, `mk5b`); then the sanity tests of the definitions, GI5a's corpus
cases with irrational residues (P6, F6), constructed root-sum cases on `x⁴ + y⁴ = 1` (Q7), the
conservativity guards, honest-input controls for every exit, and the forgeries (rule 9b). -/

/-- A GI5b result's tag (for the guards). -/
def tag5b {inp : GInput} : GResult5b inp → String
  | .gi5a r => s!"gi5a {tag5 r}"
  | .integral _ ts rts => s!"integral/{ts.length}/{rts.length}"
  | .notElementary _ ts rts => s!"notElementary/{ts.length}/{rts.length}"
  | .refused (.logPartUnproved A _) => s!"unproved {A}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- A GI5b certificate (untrusted): GI5a's (`mk5`), the root terms, the remainder's witnesses
finished against the remainder the run computes (`remGB`), and its residue witness (`mkRW`). -/
def mk5b (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm)
    (rts : List RootTerm) (w : RemW) : GCert5b :=
  let c5 := mk5 C base g s t ts w
  let c := c5.base
  let g₁ := remGB C.n c ts rts
  let c₁ := finishG C (c.withRem g₁ w)
  let rem : RemW := { w with qs := c₁.qs, lin := c₁.lin }
  ⟨c5, rts, rem, mkRW C (c.withRem g₁ rem)⟩

/-- GI5a's certificate alone (no root terms). -/
def only5 (c5 : GCert5) : GCert5b := ⟨c5, [], default, default⟩

/-! ## D1 sanity: reduction, power sums, trace -/

def Rz2 : PQ := ofList [1, 0, 1]                 -- z² + 1
#guard rzRed Rz2 [0, 0, 1] == [pC (-1), 0]        -- z² ≡ −1
#guard rzRed Rz2 [pX, pC (-1), 0, 0] == [pX, pC (-1)]   -- trailing zeros are dropped
#guard rzRed Rz2 [] == [0, 0]
#guard rzRed (ofList [2, 0, 2]) [0, 0, 1] == [pC (-1), 0]   -- non-monic R
#guard rzRed 1 [pX] == []                         -- deg R = 0: the zero ring
#guard rzRed 0 [pX] == []                         -- R = 0
#guard rzRed (ofList [1, 1, 1]) [0, 0, 0, 1] == [1, 0]   -- z³ ≡ 1 mod z² + z + 1 (reduction top-down)
#guard rzRed (ofList [1, 1, 1]) [0, 0, 0, 0, 1] == [0, 1] -- z⁴ ≡ z
#guard rzMul [pX, pC (-1)] [pX, 1] == [pX ^ 2, 0, pC (-1)]
#guard Risch.Run.powerSumsC Rz2 == [2, 0]
#guard trZ Rz2 [1] == 0                           -- Tr(z) = 0
#guard trZ Rz2 [0, 1] == pC (-2)                  -- Tr(z²) = −2
#guard trZ (ofList [-2, 1]) [pX] == pC 2 * pX     -- R = z − 2: Tr(z·x) = 2x

/-! ## Root terms on `x⁴ + y⁴ = 1` (fibres `x − 1`, `x + 1`, `x² + 1`, `x`)

`RTi`: `Σ_{α² = −1} α·log(x − α)`, `u = x − z`, `u⁻¹ = (x + z)/(x² + 1)` mod `z² + 1`. -/

def BZs_q : PQ := 1
def BZt_q : PQ := ofList [0, -1/2]
def RTi : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[pX, pC (-1)], [], [], []], [0, 0, 0, 0], [[pX, 1], [], [], []],
   [0, 0, 1, 0]⟩
#guard checkRoot C_fer baseF RTi
-- the root sum `Σ α/(x − α)` is `−2/(x² + 1)`: its trace in G1's basis
#guard (ldTrace 4 baseF RTi).c.map (fun p => p * ofList [1, 0, 1]) ==
  [pC (-2) * (ldTrace 4 baseF RTi).d, 0, 0, 0]

/-- **Q1.** `−2/(x² + 1) = Σ_{α²=−1} α·(x − α)′/(x − α)` (residues `±i·e` over `x² + 1`). -/
def INq1 : GInput := ⟨C_fer, [pC (-2)], ofList [1, 0, 1]⟩
def Gq1 : BElt := ⟨[pC (-2), 0, 0, 0], ofList [1, 0, 1]⟩
def CEq1 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi] RZf

/-- **Q2.** `∫ dx/(x² + 1) = −(1/2)·Σ_{α²=−1} α·log(x − α)` (`e = −2`). -/
def RTh : RootTerm := { RTi with e := -2 }
def INq2 : GInput := ⟨C_fer, [1], ofList [1, 0, 1]⟩
def Gq2 : BElt := ⟨[1, 0, 0, 0], ofList [1, 0, 1]⟩
def CEq2 : GCert5b := mk5b C_fer baseF Gq2 BZs_q BZt_q [] [RTh] RZf

/-- **Q3.** mixed residues: `1/x − 2/(x² + 1)`: GI5a's `log x` and `RTi`. -/
def INq3 : GInput := ⟨C_fer, [ofList [1, -2, 1]], ofList [0, 1, 0, 1]⟩
def Gq3 : BElt := ⟨[ofList [1, -2, 1], 0, 0, 0], ofList [0, 1, 0, 1]⟩
def BZs_q3 : PQ := ofList [0, -9/2]
def BZt_q3 : PQ := ofList [1, 0, 3/2]
def CEq3 : GCert5b := mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [⟨1, Mxf, PCxf⟩] [RTi] RZf

/-- **Q4.** `−2/(x² + 1) − y/(x⁴ − 1)`: the remainder `−y/(x⁴ − 1)` (`dx/y³` up to sign, F4's)
fails the system: `notElementary`. -/
def INq4 : GInput := ⟨C_fer, [ofList [2, 0, -2], pC (-1)], Ef⟩
def Gq4 : BElt := ⟨[ofList [2, 0, -2], pC (-1), 0, 0], Ef⟩
def CEq4 : GCert5b := mk5b C_fer baseF Gq4 BZs_Ef BZt_Ef [] [RTi] RWf4

/-- **Q5.** `RTi` encoded with trailing zeros and unreduced (`u = x − z + (z² + 1)`): the same answer. -/
def RTtz : RootTerm := { RTi with u := [[pX, pC (-1), 0, 0], [], [], []] }
def RTur : RootTerm := { RTi with u := [[pX + 1, pC (-1), 1], [], [], []] }
def CEq5a : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTtz] RZf
def CEq5b : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTur] RZf

/-- **Q6.** non-monic `R = 2z² + 2` (Bézout `(1/2)·R − (z/4)·R′ = 1`). -/
def RTnm : RootTerm := { RTi with R := ofList [2, 0, 2], s := pC (1/2), t := ofList [0, -1/4] }
def CEq6 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTnm] RZf


/-- **Q7.** a root term with a denominator: `u = (x − z)/x` (`δ = x`), `u⁻¹ = x(x + z)/(x² + 1)`;
`Σ α·(1/(x − α) − 1/x) = −2/(x² + 1)` since `Σ α = 0`. -/
def RTd : RootTerm := { RTi with aexp := [0, 0, 0, 1], u' := [[pX ^ 2, pX], [], [], []] }
def CEq7 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTd] RZf
#guard checkRoot C_fer baseF RTd

/-! ## GI5a's step on the constructed inputs: `residuesIrrational` -/

#guard tag5 (rischGC5 (fun _ => CEq1.c5) INq1) = "irrational (false, (2, 0))"
#guard tag5 (rischGC5 (fun _ => CEq2.c5) INq2) = "irrational (false, (2, 0))"
#guard tag5 (rischGC5 (fun _ => CEq4.c5) INq4) = "irrational (false, (2, 0))"

/-! ## Honest answers -/

#guard tag5b (rischGC5b (fun _ => CEq1) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq2) INq2) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq3) INq3) = "integral/1/1"
#guard tag5b (rischGC5b (fun _ => CEq4) INq4) = "notElementary/0/1"
#guard tag5b (rischGC5b (fun _ => CEq5a) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq5b) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq6) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq7) INq1) = "integral/0/1"
-- the computed remainder of Q1 is `0`
#guard (remGB 4 CEq1.c5.base [] [RTi]).c.all (· == 0)

/-! ## GI5a's corpus with irrational residues (P6, F6: `y/x`, residues `θ`): `logPartUnproved` -/

def CEp6b : GCert5b := mk5b C_pic5 baseP Gp6 BZs_x BZt_x [] [] RZp
def CEf6b : GCert5b := mk5b C_fer baseF Gf6 BZs_x BZt_x [] [] RZf
#guard tag5b (rischGC5b (fun _ => CEp6b) INp6) = "unproved (false, (0, 1))"
#guard tag5b (rischGC5b (fun _ => CEf6b) INf6) = "unproved (false, (3, 2))"
#guard tag5b (rischGC5b (fun _ => only5 CEp6) INp6) = "unproved (false, (0, 1))"
#guard tag5b (rischGC5b (fun _ => only5 CEf6) INf6) = "unproved (false, (3, 2))"
-- the cited readings are GI5a's (`readRes`): `θ` at P6's `p0w`
#guard (match rischGC5b (fun _ => CEp6b) INp6 with
  | .refused (.logPartUnproved A v) => some (nred (S_pic5.placeAt A).μ (v.at A))
  | _ => none) == some pX

/-! ## Conservativity over GI5a (GI5b-S4): every other GI5a result is passed through -/

#guard tag5b (rischGC5b (fun _ => only5 CEp1) INp1) = "gi5a integral/1"
#guard tag5b (rischGC5b (fun _ => only5 CEp3b) INp3b) = "gi5a notElementary/1"
#guard tag5b (rischGC5b (fun _ => only5 CEp7) INp1) = "gi5a unproved [[1, 1], [0]] [-3]"
#guard tag5b (rischGC5b (fun _ => only5 CEp8) INp8) = "gi5a notElementary/0"
#guard tag5b (rischGC5b (fun _ => only5 CEf5) INf5) = "gi5a integral/2"
#guard tag5b (rischGC5b (fun _ => only5 CEf7) INf5) = "gi5a unproved [[0], [0], [0], [0, -4, -4]] [3]"
-- root terms are ignored off GI5a's irrational exit
#guard tag5b (rischGC5b (fun _ => { only5 CEf2 with rts := [RTi] }) INf2) = "gi5a integral/1"

/-! ## The `remainder` exit and its controls (Q2(c))

`Q1L`: Q1 with a forged linear witness: the log part is complete (the remainder `0` reads `0`), and
ADR 0032's run refuses the remainder: `remainder linRejected`. -/

def CEq1L : GCert5b := { CEq1 with rem := { CEq1.rem with lin := .incons [] } }
#guard tag5b (rischGC5b (fun _ => CEq1L) INq1) = "remainder Risch.GCInt.GRefuse.linRejected"
-- evidence outside the read range: the second residue witness dropped
#guard tag5b (rischGC5b (fun _ => { CEq1L with rw2 := ⟨[], []⟩ }) INq1) = "unproved (false, (2, 0))"
#guard tag5b (rischGC5b (fun _ => { CEq1L with rw2 := { CEq1L.rw2 with inf := [] } }) INq1) =
  "unproved (false, (2, 0))"

/-- Half of Q1's log part (`e = 2`): the remainder `−1/(x² + 1)` with an honest Hermite witness
`r = −1/(x² + 1)`; its residues are not `0`. -/
def RThalf : RootTerm := { RTi with e := 2 }
def RWhalf : RemW := ⟨⟨⟨[], 1⟩, ⟨[pC (-1), 0, 0, 0], ofList [1, 0, 1]⟩, BZs_q, BZt_q⟩, 1, [], [],
  LCL_f_zero, .sol []⟩
def CEhalf : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RThalf] RWhalf
#guard checkHerm C_fer B_fer DWf (remGB 4 CEhalf.c5.base [] [RThalf]) RWhalf.hw
#guard tag5b (rischGC5b (fun _ => CEhalf) INq1) = "unproved (false, (2, 0))"
-- a forged second witness (zero quotient series) does not make the residues read `0`
def CEhalfZ : GCert5b :=
  { CEhalf with rw2 := ⟨CEhalf.rw2.fin.map (·.map fun q => q.map fun _ => 0),
                        CEhalf.rw2.inf.map fun q => q.map fun _ => 0⟩ }
#guard tag5b (rischGC5b (fun _ => CEhalfZ) INq1) = "unproved (false, (2, 0))"
-- a Hermite witness `r = 0` reads `0` but fails the Hermite check
def CEhalfH : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RThalf] RZf
#guard (match readRes C_fer (CEhalfH.c5.base.withRem (remGB 4 CEhalfH.c5.base [] [RThalf]) CEhalfH.rem)
    CEhalfH.rw2 with
  | some v => S_fer.idx.all fun A => nred (S_fer.placeAt A).μ (v.at A) == 0
  | none => false)
#guard tag5b (rischGC5b (fun _ => CEhalfH) INq1) = "unproved (false, (2, 0))"

/-! ## Forgeries of root terms (rule 9b), each beside the honest `RTi` -/

/-- `u = 0`. -/
def RT0 : RootTerm := { RTi with u := [[], [], [], []] }
#guard !checkRoot C_fer baseF RT0
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RT0] RZf) INq1) =
  "unproved (false, (2, 0))"

/-! ## Degenerate-witness rejections (not forgeries: `deg0_harmless`, `e0_harmless` show such a root
term contributes `0` to both the trace and the meaning, so accepting it would claim nothing false;
`checkRoot`'s `1 ≤ deg R` and `e ≠ 0` are a definitional choice, pinned by these guards) -/

/-- `deg R = 0` (`R = 1`, Bézout `1·1 + 0 = 1`): the zero ring, where every product check passes;
rejected as a degenerate witness. -/
def RTc : RootTerm := ⟨1, 1, 0, 1, [[pX], [], [], []], [0, 0, 0, 0], [[1], [], [], []], [0, 0, 0, 0]⟩
#guard (List.range 4).all fun k =>
  rzL (prodZ 4 MC_fer RTc.R RTc.u RTc.u') k == rzRed RTc.R [lget MC_fer.one k]
#guard !checkRoot C_fer baseF RTc
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RTc] RZf) INq1) =
  "unproved (false, (2, 0))"

/-- `e = 0`: rejected as a degenerate witness. -/
def RTe0 : RootTerm := { RTi with e := 0 }
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RTe0] RZf) INq1) =
  "unproved (false, (2, 0))"

-- `R = 0` (Bézout fails).
#guard !checkRoot C_fer baseF { RTi with R := 0 }

/-- **Non-squarefree `R = (z² + 1)²` with a fake Bézout pair**: `u = x − z` is invertible modulo
`R` (`u⁻¹ = (x + z)(x² + z² + 2)/(x² + 1)²`), and with `e = 2` the trace (counting each root twice)
removes the residues exactly, so without the Bézout check the run would answer `integral` with the
false meaning `g = (1/2)·Σ_{distinct α} α/(x − α) = −1/(x² + 1)`. -/
def Rsq : PQ := ofList [1, 0, 2, 0, 1]
def RTsq : RootTerm :=
  ⟨Rsq, 1, 0, 2, [[pX, pC (-1)], [], [], []], [0, 0, 0, 0],
   [[pX ^ 3 + pC 2 * pX, pX ^ 2 + 2, pX, 1], [], [], []], [0, 0, 2, 0]⟩
-- every conjunct but Bézout holds
#guard (List.range 4).all fun k =>
  rzL (prodZ 4 MC_fer Rsq RTsq.u RTsq.u') k ==
    rzRed Rsq [lget MC_fer.one k * piPow (S_fer.fins.map (·.π)) RTsq.aexp']
#guard !checkRoot C_fer baseF RTsq
#guard (remGB 4 CEq1.c5.base [] [RTsq]).c.all (· == 0)
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTsq] RZf) INq1) =
  "unproved (false, (2, 0))"

/-- `u` vanishing at one root: `R = (z² + 1)(z − 1)`, `u = z − 1`: no inverse modulo `R`. -/
def R3 : PQ := ofList [-1, 1, -1, 1]
def RTv : RootTerm :=
  ⟨R3, pC (1/4) * ofList [-1, 0, -1] , 0, 1, [[pC (-1), 1], [], [], []], [0, 0, 0, 0],
   [[1], [], [], []], [0, 0, 0, 0]⟩
#guard !checkRoot C_fer baseF RTv

/-- A GI5a log term with `u = 0` on GI5b's path (beside the honest mixed log part of Q3). -/
def PCzero : PCert := ⟨[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]⟩
#guard tag5b (rischGC5b (fun _ =>
  mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [⟨1, Mxf, PCxf⟩, ⟨1, Mxf, PCzero⟩] [RTi] RZf) INq3) =
  "unproved (false, (2, 0))"

-- Shapes: a root term with three basis coordinates on a degree-4 curve.
#guard !checkRoot C_fer baseF { RTi with u := [[pX, pC (-1)], [], []] }
#guard !checkRoot C_fer baseF { RTi with aexp' := [0, 0, 1] }

-- A wrong inverse (`u⁻¹ = x + z` with `δ' = 1`).
#guard !checkRoot C_fer baseF { RTi with aexp' := [0, 0, 0, 0] }

/-- Wrong sign of the root sum (`u = x + z`, the conjugate pairing): the remainder is `−4/(x² + 1)`,
the run refuses (never `integral`). -/
def RTneg : RootTerm := { RTi with u := [[pX, 1], [], [], []], u' := [[pX, pC (-1)], [], [], []] }
#guard checkRoot C_fer baseF RTneg
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTneg] RZf) INq1) =
  "unproved (false, (2, 0))"

end Risch.GCInt

/-! # The review's guards (ADR 0043 review M-1 and nits, `~/scratch/review-adr43/a/RevTail.lean`,
verbatim from its namespace line) -/

namespace Risch.GCInt
open Risch.GC CompPoly


/-- **A curve-level root term:** `u = y·(x − z)` (basis coordinate 1), `u⁻¹ = −y³(x + z)/δ'` with
`δ' = (x − 1)(x + 1)(x² + 1)²` (`y⁴ = 1 − x⁴`). `Σ_{α²=−1} α·log u(α) = (Σα)·log y + Σ α·log(x − α)`,
so it is Q1's answer again, through `m3 1 3 0 = 1 − x⁴` and `dcoord` on the `y`-coordinate. -/
def RTy : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[], [pX, pC (-1)], [], []], [0, 0, 0, 0],
   [[], [], [], [-pX, pC (-1)]], [1, 1, 2, 0]⟩
#guard checkRoot C_fer baseF RTy
#guard (remGB 4 baseF [] [RTy]).c.all (· == 0)
def CEqy : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTy] RZf
#guard tag5b (rischGC5b (fun _ => CEqy) INq1) = "integral/0/1"
-- its forged twin: an inverse with an extra `y` term (product off in coordinate 2 only)
#guard !checkRoot C_fer baseF { RTy with u' := [[], [1], [], [-pX, pC (-1)]] }
-- `u = y²·(x − z)`: `u⁻¹ = y²(x + z)/((x − 1)(x + 1)(x² + 1)²)` up to sign; `Σα·log y² = 0` again
def RTy2 : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[], [], [pX, pC (-1)], []], [0, 0, 0, 0],
   [[], [], [-pX, pC (-1)], []], [1, 1, 2, 0]⟩
#guard checkRoot C_fer baseF RTy2
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTy2] RZf) INq1) =
  "integral/0/1"
-- a curve-level root term with a genuinely `y`-dependent log derivative: `u = y − z·x`?
-- (not used: its inverse needs a norm computation; RTy/RTy2 already reach m3 with i, j ≥ 1)

/-! ## `deg R = 0` and `e = 0` root terms contribute nothing (the meaning agrees): M2, M3 -/

-- `R = 1` beside the honest term: the trace contributes `0` (empty power-sum range)
#guard (ldTrace 4 baseF RTc).c.all (· == 0)
#guard (ldTrace 4 baseF { RTi with e := 0 }).c.all (· == 0)

/-! ## D > deg R coefficient lists and degree-1 root terms -/

-- a degree-1 root term `R = z − 1`, `u = x` (GI5a's `log x` as a root term) on Q3
def RTlin : RootTerm :=
  ⟨ofList [-1, 1], 0, 1, 1, [[pX], [], [], []], [0, 0, 0, 0], [[1], [], [], []], [0, 0, 0, 1]⟩
#guard checkRoot C_fer baseF RTlin
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [] [RTlin, RTi] RZf) INq3) =
  "integral/0/2"

end Risch.GCInt

/-! # Build additions (ADR 0043 v2, the build)

**T9 (the lead, 2026-11-20, review M-1): a root term whose `Σ α·log u(α)` is genuinely
`y`-dependent.** `u = y − z` over `R = z² + 1` on `x⁴ + y⁴ = 1`:
`Σ_{α²=−1} α·log(y − α) = i·log((y − i)/(y + i))`, which is not a function of `x` alone. Its
inverse comes from the norm: `(y − z)(−y³ − z·y² + y + z) = 1 − y⁴ = x⁴` modulo `z² + 1`, so
`u⁻¹ = (−y³ − z·y² + y + z)/x⁴`, over the listed fibre `x`. The integrand is
`g = Σ α·(y − α)′/(y − α) = −2y′/(y² + 1) = 2x³/(y³(y² + 1)) = (2y³ − 2y)/(x·(x⁴ − 1))`; its only
poles with nonzero residue are the two places over `x = 0` with `y = ±i` (`f0i`, residues `±4i`),
so GI5a refuses `residuesIrrational`. -/

namespace Risch.GCInt
open Risch.GC CompPoly

def RTyd : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[0, pC (-1)], [1], [], []], [0, 0, 0, 0],
   [[0, 1], [1], [0, pC (-1)], [pC (-1)]], [0, 0, 0, 4]⟩
#guard checkRoot C_fer baseF RTyd
def INyd : GInput := ⟨C_fer, [0, pC (-2), 0, pC 2], pX * Ef⟩
def Gyd : BElt := ⟨[0, pC (-2), 0, pC 2], pX * Ef⟩
def CEyd : GCert5b := mk5b C_fer baseF Gyd BZs_xEf BZt_xEf [] [RTyd] RZf
-- GI5a alone refuses at the irrational place over `x = 0`
#guard tag5 (rischGC5 (fun _ => CEyd.c5) INyd) = "irrational (false, (3, 2))"
-- the remainder is exactly `0`, and GI5b answers `integral` with the root term
#guard (remGB 4 CEyd.c5.base [] [RTyd]).c.all (· == 0)
#guard tag5b (rischGC5b (fun _ => CEyd) INyd) = "integral/0/1"
-- controls: the conjugate pairing `u = y + z` (the sign of the log part flips) leaves `2g`
#guard checkRoot C_fer baseF { RTyd with u := [[0, 1], [1], [], []], u' := [[0, pC (-1)], [1], [0, 1], [pC (-1)]] }
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gyd BZs_xEf BZt_xEf []
  [{ RTyd with u := [[0, 1], [1], [], []], u' := [[0, pC (-1)], [1], [0, 1], [pC (-1)]] }] RZf) INyd) =
  "unproved (false, (3, 2))"
-- a forged inverse, wrong only in the `y²` coordinate's `z`-part
#guard !checkRoot C_fer baseF { RTyd with u' := [[0, 1], [1], [0, 1], [pC (-1)]] }
-- the `y`-coordinates carry the value: dropping `u`'s `y` (so `u = −z`, a constant) is refused
-- (its inverse no longer matches)
#guard !checkRoot C_fer baseF { RTyd with u := [[0, pC (-1)], [], [], []] }

end Risch.GCInt
