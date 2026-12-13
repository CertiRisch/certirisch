import Risch.G5.Run
import Risch.GC.ChainProd

/-!
# ADR 0038 review H-1: witness precision bounds `checkPrin` (permanent test)

The reviewer's `RevPrec.lean` (`~/scratch/review-adr38/draft/`), verbatim below, as ADR 0038's
H-1 resolution says: on `y² = x³ + 1` (`C_e31`, its data `prod/E31Data.lean` from ADR 0029's
producer, verbatim) with `D = (2, 3) − (0, 1)` (`iE6`, verbatim from the reviewer's
`RevTests.lean`), `18·D = div(h³)` is certified and `24·D = div(h⁴)`, principal too, is refused:
its orders reach the place witnesses' precision `N = 24`. This is the incompleteness that G5c's C0
addresses; the refusal here is the expected answer until then (ADR 0038 §Completeness, T10).
-/

namespace Risch.GC

open CompPoly

def C_e31 : Curve := ⟨2, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_e31 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_e31 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/3 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def Bi_e31 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_e31 : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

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

/-! # Review tests (not the author's): genuinely torsion forgeries for check (i), on `y² = x³ + 1`
(genus 1, in scope; `E(ℚ) ≅ ℤ/6` generated by `(2, 3)`, `(0, 1) = 2·(2, 3)` of order 3). -/

namespace Risch.G5

open Risch.GC CompPoly
def iE6 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 0], [1, 0]], [0]⟩⟩

end Risch.G5

/-! # Review: the witness precision bounds checkPrin (completeness, S11/S12) -/
namespace Risch.G5
open Risch.GC CompPoly
def PC_h3 : PCert := ⟨[ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-165888 : ℚ), (207360 : ℚ), (-73728 : ℚ), (-208128 : ℚ), (391680 : ℚ), (-271872 : ℚ), (-30720 : ℚ), (208224 : ℚ), (-149760 : ℚ), (15432 : ℚ), (37512 : ℚ), (-18720 : ℚ), (-600 : ℚ), (1818 : ℚ), (144 : ℚ), (1 : ℚ)], ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-166912 : ℚ), (216576 : ℚ), (-110592 : ℚ), (-124416 : ℚ), (281088 : ℚ), (-207360 : ℚ), (10496 : ℚ), (95904 : ℚ), (-64512 : ℚ), (5144 : ℚ), (10440 : ℚ), (-2592 : ℚ), (-660 : ℚ), (-18 : ℚ)]], [18, 0], [ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-165888 : ℚ), (207360 : ℚ), (-73728 : ℚ), (-208128 : ℚ), (391680 : ℚ), (-271872 : ℚ), (-30720 : ℚ), (208224 : ℚ), (-149760 : ℚ), (15432 : ℚ), (37512 : ℚ), (-18720 : ℚ), (-600 : ℚ), (1818 : ℚ), (144 : ℚ), (1 : ℚ)], ofList [(-2048 : ℚ), (18432 : ℚ), (-73728 : ℚ), (166912 : ℚ), (-216576 : ℚ), (110592 : ℚ), (124416 : ℚ), (-281088 : ℚ), (207360 : ℚ), (-10496 : ℚ), (-95904 : ℚ), (64512 : ℚ), (-5144 : ℚ), (-10440 : ℚ), (2592 : ℚ), (660 : ℚ), (18 : ℚ)]], [0, 18]⟩
def PC_h4 : PCert := ⟨[ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7077888 : ℚ), (14745600 : ℚ), (-18382848 : ℚ), (7061504 : ℚ), (20496384 : ℚ), (-44740608 : ℚ), (39378944 : ℚ), (-3176448 : ℚ), (-32225280 : ℚ), (36162048 : ℚ), (-12856320 : ℚ), (-8956416 : ℚ), (12275712 : ℚ), (-4440960 : ℚ), (-1229568 : ℚ), (1534464 : ℚ), (-288000 : ℚ), (-126192 : ℚ), (36384 : ℚ), (7560 : ℚ), (264 : ℚ), (1 : ℚ)], ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7094272 : ℚ), (14942208 : ℚ), (-19464192 : ℚ), (10612736 : ℚ), (12976128 : ℚ), (-34738176 : ℚ), (33183744 : ℚ), (-7772160 : ℚ), (-17424384 : ℚ), (21341440 : ℚ), (-8297472 : ℚ), (-3285504 : ℚ), (4811648 : ℚ), (-1480320 : ℚ), (-413184 : ℚ), (331552 : ℚ), (-9024 : ℚ), (-21648 : ℚ), (-1744 : ℚ), (-24 : ℚ)]], [24, 0], [ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7077888 : ℚ), (14745600 : ℚ), (-18382848 : ℚ), (7061504 : ℚ), (20496384 : ℚ), (-44740608 : ℚ), (39378944 : ℚ), (-3176448 : ℚ), (-32225280 : ℚ), (36162048 : ℚ), (-12856320 : ℚ), (-8956416 : ℚ), (12275712 : ℚ), (-4440960 : ℚ), (-1229568 : ℚ), (1534464 : ℚ), (-288000 : ℚ), (-126192 : ℚ), (36384 : ℚ), (7560 : ℚ), (264 : ℚ), (1 : ℚ)], ofList [(-32768 : ℚ), (393216 : ℚ), (-2162688 : ℚ), (7094272 : ℚ), (-14942208 : ℚ), (19464192 : ℚ), (-10612736 : ℚ), (-12976128 : ℚ), (34738176 : ℚ), (-33183744 : ℚ), (7772160 : ℚ), (17424384 : ℚ), (-21341440 : ℚ), (8297472 : ℚ), (3285504 : ℚ), (-4811648 : ℚ), (1480320 : ℚ), (413184 : ℚ), (-331552 : ℚ), (9024 : ℚ), (21648 : ℚ), (1744 : ℚ), (24 : ℚ)]], [0, 24]⟩
#guard PW_e31_u01.ys.length == 24 && PW_e31_u0m.ys.length == 24
-- 18·D = div(h³) is certified; 24·D = div(h⁴) is principal too, but its orders (24 at (2,3), and the
-- denominator x²⁴'s order 24 at (0, ±1)) reach the witnesses' precision: refused
#guard checkTor5 iE6 ⟨18, [], PC_h3, default⟩
#guard !checkTor5 iE6 ⟨24, [], PC_h4, default⟩
end Risch.G5
