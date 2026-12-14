import Risch.G5.Run

/-!
# ADR 0038 G5-S9: non-vacuity of `checkTor5` (kernel)

The test curve `C_e31` (`y² = x³ + 1`, data from `prod/prod.py --g5`, ADR 0038 Appendix B) and the
torsion certificate `3·D = (a)` for `D = (0, −1) − (0, 1)` (`iE3`, `PC_e3`; `3·D = div((y + 1)/(y − 1))`): `checkTor5` accepts
it, by `decide +kernel`. Kernel-only (sequential phase): about 1 min and 14.3 GB peak alone
(`scripts/run_tests.py`'s `TIMED` / `RSS_MB`; lead, 2026-11-18: the S8/S9 checks go in `Test/Kernel/`).
-/

namespace Risch.GC

open CompPoly

def C_e31 : Curve := ⟨2, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_e31 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_e31 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/3 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, ch := [[[(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], chW := [[[[(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]], [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]]]], Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_e31 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_e31 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, ch := [[[(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], chW := [[[[(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]], [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]]]], Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_e31_u01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-21/1024 : ℚ)], (0 : PQ), (0 : PQ), ofList [(33/2048 : ℚ)], (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-429/32768 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_e31_u0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/128 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-7/256 : ℚ)], (0 : PQ), (0 : PQ), ofList [(21/1024 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-33/2048 : ℚ)], (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(429/32768 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_e310 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_e31_u01, PW_e31_u0m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def PW_e31_u23 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(3 : ℚ)], ofList [(2 : ℚ)], ofList [(1/3 : ℚ)], ofList [(-1/18 : ℚ)], ofList [(1/54 : ℚ)], ofList [(-1/162 : ℚ)], ofList [(1/648 : ℚ)], (0 : PQ), ofList [(-1/2916 : ℚ)], ofList [(31/104976 : ℚ)], ofList [(-55/314928 : ℚ)], ofList [(19/236196 : ℚ)], ofList [(-613/22674816 : ℚ)], ofList [(113/34012224 : ℚ)], ofList [(845/204073344 : ℚ)], ofList [(-631/136048896 : ℚ)], ofList [(3791/1224440064 : ℚ)], ofList [(-635/408146688 : ℚ)], ofList [(25037/44079842304 : ℚ)], ofList [(-179/2066242608 : ℚ)], ofList [(-4019/49589822592 : ℚ)], ofList [(238645/2380311484416 : ℚ)], ofList [(-501607/7140934453248 : ℚ)], ofList [(392819/10711401679872 : ℚ)]], M := 24, z0 := ofList [(-4770149/342764853755904 : ℚ)], dinv := ofList [(1/6 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_e31_u2m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-3 : ℚ)], ofList [(-2 : ℚ)], ofList [(-1/3 : ℚ)], ofList [(1/18 : ℚ)], ofList [(-1/54 : ℚ)], ofList [(1/162 : ℚ)], ofList [(-1/648 : ℚ)], (0 : PQ), ofList [(1/2916 : ℚ)], ofList [(-31/104976 : ℚ)], ofList [(55/314928 : ℚ)], ofList [(-19/236196 : ℚ)], ofList [(613/22674816 : ℚ)], ofList [(-113/34012224 : ℚ)], ofList [(-845/204073344 : ℚ)], ofList [(631/136048896 : ℚ)], ofList [(-3791/1224440064 : ℚ)], ofList [(635/408146688 : ℚ)], ofList [(-25037/44079842304 : ℚ)], ofList [(179/2066242608 : ℚ)], ofList [(4019/49589822592 : ℚ)], ofList [(-238645/2380311484416 : ℚ)], ofList [(501607/7140934453248 : ℚ)], ofList [(-392819/10711401679872 : ℚ)]], M := 24, z0 := ofList [(4770149/342764853755904 : ℚ)], dinv := ofList [(-1/6 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_e311 : FibreW := ⟨ofList [(-2 : ℚ), (1 : ℚ)], [PW_e31_u23, PW_e31_u2m], [[ofList [(-3 : ℚ)], ofList [(1 : ℚ)]]]⟩

def PW_e31_uinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_e31 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_e31_uinf], []⟩

def S_e31 : WSupp := ⟨[FW_e310, FW_e311], FWi_e31⟩

end Risch.GC

namespace Risch.G5
open Risch.GC CompPoly
def PC_e3 : PCert := ⟨[ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)]], [3, 0], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2 : ℚ)]], [3, 0]⟩
def iE3 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 1], [0, 0]], [0]⟩⟩
def PC_1e : PCert := ⟨[1, 0], [0, 0], [1, 0], [0, 0]⟩
def iE0 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[0, 0], [0, 0]], [0]⟩⟩
/-- **G5-S9 (non-vacuity of G5-S4).** Some input and certificate pass `checkTor5`. -/
theorem checkTor5_nonvacuous : ∃ (inp : TorInput5) (c : TCert5), checkTor5 inp c = true :=
  ⟨iE3, ⟨3, [], PC_e3, default⟩, by
    set_option maxRecDepth 100000 in decide +kernel⟩

end Risch.G5
