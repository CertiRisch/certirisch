import Risch.G5.Run

/-!
# ADR 0038 G5-S8: non-vacuity of `checkK5` (kernel)

The test curve `C_g5f` (`y³ = x⁴ − 7x³ + 1`, data from `prod/prod.py --g5 g5f`, ADR 0038 Appendix B)
with the support cut down to its rational fibres `x = 0`, `x = 7` and infinity (lead, 2026-11-18,
option (a): `cPA`'s degree-3 fibre made one `decide +kernel` exceed the kernel phase's 20,000 MB).
`D = P − A` with `P = (7, 1)`, `A = (0, 1)`, `E = P` (`d = 1`), `m = 1`, `a = 1`, `p = 7`:
`checkK5` accepts it, so `P − A` is non-torsion (G5-S1). Each expensive conjunct is its own kernel
declaration (memory accumulates within one `decide`): the whole check in one `decide +kernel` was
killed above 20,000 MB.
-/

namespace Risch.GC

open CompPoly

def C_g5f : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (7 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_g5f : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_g5f : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (378 : ℚ), (-54 : ℚ), (0 : ℚ), (-1323 : ℚ), (378 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ), (0 : ℚ), (-2352/64571 : ℚ)], t := ofList [(-112/64571 : ℚ), (-21545/64571 : ℚ), (-1029/64571 : ℚ), (588/64571 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, ch := [[[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)]]], chW := [[[[(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]]], [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]]]], Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_g5f : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_g5f : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (378 : ℚ), (-1323 : ℚ), (0 : ℚ), (-54 : ℚ), (378 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(14 : ℚ), (-49 : ℚ), (0 : ℚ), (-2 : ℚ), (14 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, ch := [[[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]]], chW := [[[[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]]], [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]]]], Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(7 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(7 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_g5f_q01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-7/3 : ℚ)], ofList [(1/3 : ℚ)], (0 : PQ), ofList [(-49/9 : ℚ)], ofList [(14/9 : ℚ)], ofList [(-1/9 : ℚ)], ofList [(-1715/81 : ℚ)], ofList [(245/27 : ℚ)], ofList [(-35/27 : ℚ)], ofList [(-23995/243 : ℚ)], ofList [(13720/243 : ℚ)], ofList [(-980/81 : ℚ)], ofList [(-368914/729 : ℚ)], ofList [(264080/729 : ℚ)], ofList [(-75460/729 : ℚ)], ofList [(-18020926/6561 : ℚ)], ofList [(5174246/2187 : ℚ)], ofList [(-1848704/2187 : ℚ)], ofList [(-304835762/19683 : ℚ)], ofList [(307665512/19683 : ℚ)], ofList [(-43994258/6561 : ℚ)]], M := 24, z0 := ofList [(-5295803051/59049 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_g5f_q0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/3 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-49/9 : ℚ)], ofList [(0 : ℚ), (14/9 : ℚ)], ofList [(0 : ℚ), (-1/9 : ℚ)], ofList [(0 : ℚ), (-1715/81 : ℚ)], ofList [(0 : ℚ), (245/27 : ℚ)], ofList [(0 : ℚ), (-35/27 : ℚ)], ofList [(0 : ℚ), (-23995/243 : ℚ)], ofList [(0 : ℚ), (13720/243 : ℚ)], ofList [(0 : ℚ), (-980/81 : ℚ)], ofList [(0 : ℚ), (-368914/729 : ℚ)], ofList [(0 : ℚ), (264080/729 : ℚ)], ofList [(0 : ℚ), (-75460/729 : ℚ)], ofList [(0 : ℚ), (-18020926/6561 : ℚ)], ofList [(0 : ℚ), (5174246/2187 : ℚ)], ofList [(0 : ℚ), (-1848704/2187 : ℚ)], ofList [(0 : ℚ), (-304835762/19683 : ℚ)], ofList [(0 : ℚ), (307665512/19683 : ℚ)], ofList [(0 : ℚ), (-43994258/6561 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (-5295803051/59049 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_g5f0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_g5f_q01, PW_g5f_q0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_g5f_q71 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(7 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(343/3 : ℚ)], ofList [(-117208/9 : ℚ)], ofList [(200861024/81 : ℚ)], ofList [(-137635596199/243 : ℚ)], ofList [(103735849175266/729 : ℚ)], ofList [(-248766401258901631/6561 : ℚ)], ofList [(206967633591969814172/19683 : ℚ)], ofList [(-177255422055395004685562/59049 : ℚ)], ofList [(1396634547953463004262413309/1594323 : ℚ)], ofList [(-1243971564579465211284205495658/4782969 : ℚ)], ofList [(1123490326169700133947139457199461/14348907 : ℚ)], ofList [(-3079018898358012399873458231073959314/129140163 : ℚ)], ofList [(2839812554415345610237146923572755161864/387420489 : ℚ)], ofList [(-2640569223774162762678728219643442715911223/1162261467 : ℚ)], ofList [(7417601394737489203995885564522190978241220338/10460353203 : ℚ)], ofList [(-6987922455270568882174723416409773467951571052876/31381059609 : ℚ)], ofList [(6618335077001459451062176972216278424496876749596133/94143178827 : ℚ)], ofList [(-56681374224219805090392483485049186016320019642213668532/2541865828329 : ℚ)], ofList [(54164426127084436415403600797882550513325398717129107308799/7625597484987 : ℚ)], ofList [(-51954551003721777311007391076543108353633775663491765133417618/22876792454961 : ℚ)], ofList [(150013005254683330968266936683031061668458272282669912349658708668/205891132094649 : ℚ)], ofList [(-144826888518464351044280263207537762273568558993293537292278938831239/617673396283947 : ℚ)], ofList [(140212246023974455572452110794125597211768561674308393144215776589909464/1853020188851841 : ℚ)]], M := 24, z0 := ofList [(-408278066634181101085511308034718542901740064288408390495794861362256178584/16677181699666569 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_g5f_q7w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := ofList [(7 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (343/3 : ℚ)], ofList [(0 : ℚ), (-117208/9 : ℚ)], ofList [(0 : ℚ), (200861024/81 : ℚ)], ofList [(0 : ℚ), (-137635596199/243 : ℚ)], ofList [(0 : ℚ), (103735849175266/729 : ℚ)], ofList [(0 : ℚ), (-248766401258901631/6561 : ℚ)], ofList [(0 : ℚ), (206967633591969814172/19683 : ℚ)], ofList [(0 : ℚ), (-177255422055395004685562/59049 : ℚ)], ofList [(0 : ℚ), (1396634547953463004262413309/1594323 : ℚ)], ofList [(0 : ℚ), (-1243971564579465211284205495658/4782969 : ℚ)], ofList [(0 : ℚ), (1123490326169700133947139457199461/14348907 : ℚ)], ofList [(0 : ℚ), (-3079018898358012399873458231073959314/129140163 : ℚ)], ofList [(0 : ℚ), (2839812554415345610237146923572755161864/387420489 : ℚ)], ofList [(0 : ℚ), (-2640569223774162762678728219643442715911223/1162261467 : ℚ)], ofList [(0 : ℚ), (7417601394737489203995885564522190978241220338/10460353203 : ℚ)], ofList [(0 : ℚ), (-6987922455270568882174723416409773467951571052876/31381059609 : ℚ)], ofList [(0 : ℚ), (6618335077001459451062176972216278424496876749596133/94143178827 : ℚ)], ofList [(0 : ℚ), (-56681374224219805090392483485049186016320019642213668532/2541865828329 : ℚ)], ofList [(0 : ℚ), (54164426127084436415403600797882550513325398717129107308799/7625597484987 : ℚ)], ofList [(0 : ℚ), (-51954551003721777311007391076543108353633775663491765133417618/22876792454961 : ℚ)], ofList [(0 : ℚ), (150013005254683330968266936683031061668458272282669912349658708668/205891132094649 : ℚ)], ofList [(0 : ℚ), (-144826888518464351044280263207537762273568558993293537292278938831239/617673396283947 : ℚ)], ofList [(0 : ℚ), (140212246023974455572452110794125597211768561674308393144215776589909464/1853020188851841 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (-408278066634181101085511308034718542901740064288408390495794861362256178584/16677181699666569 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(-7 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_g5f1 : FibreW := ⟨ofList [(-7 : ℚ), (1 : ℚ)], [PW_g5f_q71, PW_g5f_q7w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩




def PW_g5f_qinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-7/3 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-49/9 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1715/81 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-23929/243 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-368620/729 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-18058411/6561 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-306893762/19683 : ℚ)]], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_g5f : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_g5f_qinf], []⟩

end Risch.GC

namespace Risch.G5
open Risch.GC CompPoly
def GW_g5f : GoodW := ⟨ofList [(1 : ℚ), (0 : ℚ), (-2352/64571 : ℚ)], ofList [(-112/64571 : ℚ), (-21545/64571 : ℚ), (-1029/64571 : ℚ), (588/64571 : ℚ)]⟩
def mk (fin : List (List ℤ)) : Mults := ⟨fin, [0]⟩

def S_rat : WSupp := ⟨[FW_g5f0, FW_g5f1], FWi_g5f⟩
def iPR : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, S_rat, mk [[-1, 0], [1, 0]]⟩
def PC_1r : PCert := ⟨[1, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩
def cPR : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [1, 0]], PC_1r, GW_g5f, [[1, 0, 0]], default⟩

-- compiled controls: the honest certificate passes; `m = 0`, `E = d·A` and `p = 13` are refused
#guard checkK5 iPR cPR
#guard !checkK5 iPR { cPR with m := 0 }
#guard !checkK5 iPR { cPR with E := mk [[1, 0], [0, 0]] }
#guard !checkK5 iPR { cPR with p := 13 }

def fPR : PQ := -(iPR.C.low.getD 0 0)
abbrev sPR : WSupp := extS (repS iPR.s cPR.rep) cPR.ext
abbrev wPR : PlaceW := (sPR.fins.getD cPR.A.1 default).places.getD cPR.A.2 default
abbrev dPR : ℤ := degE sPR cPR.E
abbrev mDPR : Mults := scaleM cPR.m (extD iPR.D cPR.ext)
abbrev mEPR : Mults := xMults cPR.E cPR.A dPR

theorem pr_super : superF iPR.C = some fPR := by decide +kernel

theorem pr_k5_eq : checkK5 iPR cPR = (checkRepOld iPR.C iPR.B iPR.Bi iPR.s cPR.rep &&
    decide (1 ≤ cPR.m) && Nat.gcd iPR.C.n fPR.natDegree == 1 &&
    goodRed5 cPR.p iPR.C.n fPR cPR.gw && baseOK cPR.p sPR cPR.A &&
    checkMults sPR cPR.E && discAll cPR.p (ratPt wPR).1 (ratPt wPR).2 sPR cPR.E &&
    decide (1 ≤ dPR) && notDA cPR.E cPR.A &&
    checkPrin iPR.C iPR.B iPR.mc iPR.Bi iPR.mci sPR mDPR mEPR cPR.pc &&
    leftInvP cPR.p cPR.L (taylorM iPR.C.n fPR (ratPt wPR).1 (ratPt wPR).2 dPR.toNat) dPR.toNat) := by
  unfold checkK5; rw [pr_super]

set_option maxRecDepth 100000 in
theorem pr_max : checkMax iPR.C iPR.B iPR.mc = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pr_maxi : checkMaxAt iPR.C.atInf iPR.Bi iPR.mci = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pr_f0 : checkFibre iPR.C iPR.B FW_g5f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pr_f1 : checkFibre iPR.C iPR.B FW_g5f1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pr_fi : checkFibre iPR.C.atInf iPR.Bi sPR.inf = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr_supp : checkSupp iPR.C iPR.B iPR.mc iPR.Bi iPR.mci sPR = true := by
  have hfins : sPR.fins.all (checkFibre iPR.C iPR.B) = true := by
    show [FW_g5f0, FW_g5f1].all (checkFibre iPR.C iPR.B) = true
    simp only [List.all_cons, List.all_nil, pr_f0, pr_f1, Bool.and_true]
  unfold checkSupp
  dsimp only
  rw [pr_max, pr_maxi, hfins, pr_fi]
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr_prin : checkPrin iPR.C iPR.B iPR.mc iPR.Bi iPR.mci sPR mDPR mEPR cPR.pc = true := by
  unfold checkPrin
  dsimp only
  rw [pr_supp]
  decide +kernel

set_option maxRecDepth 100000 in
/-- **G5-S8 (non-vacuity of G5-S1/S3).** Some input and certificate pass `checkK5` (the test
curve `C_g5f`'s `P − A`; proof: `decide +kernel` on the certificate, risk S6). -/
theorem checkK5_nonvacuous : ∃ (inp : TorInput5) (c : KCert5), checkK5 inp c = true :=
  ⟨iPR, cPR, by rw [pr_k5_eq, pr_prin]; decide +kernel⟩

end Risch.G5
