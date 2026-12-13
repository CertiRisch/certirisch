import Risch.K0.Compat
import Risch.GC.ChainProd
import Risch.AlgC.F2.Deliver

/-!
# ADR 0057 K0-2a: the generic checkers' tests (Appendix B)

ADR 0057's Appendix B (signed off 2026-11-24), on the library: Part 1 is `Test/GCChecks.lean`'s
data and checker guards, Part 1b `Test/Adr29Checks.lean`'s, each re-pointed at the generic checkers
`Risch.GC.K.checkPlaceK` … `checkRedK` at `K = ℚ`, `S = irrQZ`, through `Risch.K0.Compat`'s
conversions; Parts 2 and 2b the same honest data base-changed to `ℚ(√2)`, `ℚ(i)`, `ℚ(∛15)` with
`S = irrCertNF P` (F2), the splitting fibres refused, and the forgeries; Part 3 the degenerate rows.
The degree-1-prime guards of the draft's Part 3 are K0-3's and are not here.
-/

/-! # Appendix B (draft v2): tests of the generic stack (`#guard`s)

Part 1: `Test/GCChecks.lean` (ADR 0025's Appendix B; untrusted producer data), verbatim, with its
`checkMax`, `checkMaxAt`, `checkPlace`, `checkFibre` guards run through the generic checkers at
`K = ℚ`, `S = irrQZ` (A.8's conversions). Every honest input still passes and every forgery is still
refused. -/

namespace Risch.GC.K0W
open CompPoly
open Risch.GC.K (irrQZ checkPlaceK checkFibreK checkSuppK checkLK checkPrinK checkRedK PlaceWK FibreWK WSuppK)

def gMaxAt (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  checkMaxAt (C) (B) (c)
def gMax (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  checkMax (C) (B) (c)
def gPlace (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) : Bool :=
  checkPlaceK irrQZ (C) (B) π (K.PlaceW.toK w)
def gFibre (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) : Bool :=
  checkFibreK irrQZ (C) (B) (K.FibreW.toK fw)
def gSupp (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) : Bool :=
  checkSuppK irrQZ (C) (B) (mc)
    (Bi) (mci) (K.WSupp.toK s)
def gL (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (lc : GC.LCert) : Bool :=
  checkLK irrQZ (C) (B) (mc)
    (Bi) (mci) (K.WSupp.toK s) m (lc)
def gPrin (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) : Bool :=
  checkPrinK irrQZ (C) (B) (mc)
    (Bi) (mci) (K.WSupp.toK s) mD mE (pc)
def gRed (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : GC.LCert) : Bool :=
  checkRedK irrQZ (C) (B) (mc)
    (Bi) (mci) (K.WSupp.toK s) m A (lc)

end Risch.GC.K0W

namespace Risch.GC.K0T
open CompPoly Risch.GC.K0W
open Risch.GC.K (irrQZ checkPlaceK checkFibreK PlaceWK FibreWK)

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def MC_cusp : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2
def IA_cusp : ℚ := (2 : ℚ)
def IC_cusp : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_tri : Curve := ⟨3, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-6 : ℚ), (1 : ℚ), (10 : ℚ), (0 : ℚ), (-4 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def B_tri : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]]⟩
def MC_tri : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-972 : ℚ), (-1620 : ℚ), (945 : ℚ), (2970 : ℚ), (999 : ℚ), (-1080 : ℚ), (-945 : ℚ), (-270 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(125/144 : ℚ), (-25/72 : ℚ), (-175/96 : ℚ), (-175/288 : ℚ)], t := ofList [(-1/6 : ℚ), (-85/144 : ℚ), (55/288 : ℚ), (35/72 : ℚ), (35/288 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3
def IA_tri : ℚ := (2 : ℚ)
def IC_tri : IrrCert := ⟨13, [([0, 0, 3], [7])]⟩

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def B_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_quart : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4
def IA_quart : ℚ := (2 : ℚ)
def IC_quart : IrrCert := ⟨13, [([0, 0, 0, 10], [7])]⟩

def C_cuspInf : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cuspInf : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cuspInf : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2
def IA_cuspInf : ℚ := (2 : ℚ)
def IC_cuspInf : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_cub : Curve := ⟨3, [ofList [(0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)], (0 : PQ)]⟩
def B_cub : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cub : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]]]], p := ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1/4 : ℚ)], t := ofList [(0 : ℚ), (1/8 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [ofList [(4/27 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], ofList [(-2/9 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(-2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(27 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(-9/4 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [ofList [(-3/2 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(4/9 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3
def IA_cub : ℚ := (1 : ℚ)
def IC_cub : IrrCert := ⟨3, [([1], [0])]⟩


def Beq_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MCeq_cusp : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2
def MCforge_cusp : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [(0 : PQ), (0 : PQ)], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def C_six : Curve := ⟨6, [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def IA_six : ℚ := (1 : ℚ)
def IC_six : IrrCert := ⟨13, [([12, 7, 6, 4, 1, 4], [5, 7, 3, 10, 12]), ([11, 9, 12, 10, 1, 11], [9, 11, 6, 11, 7])]⟩

def PW_cusp0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], M := 7, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)]], M := 3, z0 := ofList [(-1/16 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)]], M := 3, z0 := ofList [(1/16 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_tri0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1/6 : ℚ)], cinv := ofList [(6 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/648 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-181/69984 : ℚ)], (0 : PQ), (0 : PQ)], M := 21, z0 := ofList [(-1085/22674816 : ℚ)], dinv := ofList [(12 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_tri2 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-15 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 10], [6])]⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (4 : ℚ)], ofList [(0 : ℚ), (287/45 : ℚ)], ofList [(0 : ℚ), (23831/8100 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (371303/874800 : ℚ)], dinv := ofList [(0 : ℚ), (1/720 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ)] }

def PW_cuspInf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)]], M := 3, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)]], M := 4, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def PW_cubm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cub0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), ofList [(-1 : ℚ)]], M := 4, z0 := (0 : PQ), dinv := ofList [(-1 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cubp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(-105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def IRRforge5 : PQ := ofList [-2, 0, -2, 1, 0, 1]
def ICforge5 : IrrCert := ⟨7, [([5, 5, 6, 1, 1], [5, 3, 4, 5])]⟩
def PW_forgeMu : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-64 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(4 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/8 : ℚ)], ofList [(0 : ℚ), (3/128 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (-1/1024 : ℚ)], dinv := ofList [(0 : ℚ), (1/128 : ℚ)], unif := [ofList [(-4 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]] }


/-! # Appendix B: tests (`#guard`s; data from `emit.py` and `places.py`, untrusted) -/

/-! ## Sanity: the definitions are not vacuous -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- f(2, y) for the cusp y² − x³ is y² − 8
#guard C_cusp.spec 2 == ofList [-8, 0, 1]
-- y² ≡ x³ mod f on the cusp; y³ ≡ x³·y
#guard yreduce 2 C_cusp.low [0, 0, 1] == [ofList [0, 0, 0, 1], 0]
#guard yreduce 2 C_cusp.low [0, 0, 0, 1] == [0, ofList [0, 0, 0, 1]]
-- the curve at infinity of the cusp is w² − t (E = 2); of the smooth quartic, w⁴ + 1 − t⁴ (E = 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_quart.infExp == 1 && C_quart.atInf.low == [ofList [1, 0, 0, 0, -1], 0, 0, 0]
-- a 2×2 determinant and the identity
#guard mdet [[ofList [1], ofList [2]], [ofList [3], ofList [4]]] 2 == ofList [-2]
#guard meq (mmul (mid 3 : Mat) (mid 3) 3 3 3) (mid 3) 3 3
-- Rabin over 𝔽_5: X² − 2 is irreducible (2 is not a square mod 5); X² − 4 is not
-- (X^5 − X ≡ 3X mod X² − 2, and X·3X + 2·(X² − 2) = 5X² − 4 ≡ 1 mod 5)
#guard checkIrrQ (ofList [-2, 0, 1]) ⟨5, [([0, 1], [2])]⟩
#guard (List.range 5).all fun s => (List.range 5).all fun t =>
  !checkIrrQ (ofList [-4, 0, 1]) ⟨5, [([s], [t])]⟩

/-! ## G1: curves and irreducibility (honest inputs pass; out-of-class inputs fail) -/

#guard C_cusp.Valid && C_tri.Valid && C_quart.Valid && C_cuspInf.Valid
-- degenerate curves: n = 1, n = 0, and a coefficient list of the wrong length
#guard !(Curve.mk 1 [ofList [0, 1]] : Curve).Valid && !(Curve.mk 0 [] : Curve).Valid && !(Curve.mk 2 [ofList [1]] : Curve).Valid
#guard checkIrr C_cusp IA_cusp IC_cusp
#guard checkIrr C_tri IA_tri IC_tri
#guard checkIrr C_quart IA_quart IC_quart
#guard checkIrr C_cuspInf IA_cuspInf IC_cuspInf
-- reducible y² − x² = (y − x)(y + x): no certificate at any small a, q, for any witness tried
#guard ((List.range 7).map (fun a => (a : ℚ) - 3)).all fun a => [3, 5, 7, 11].all fun q =>
  [([1], [0]), ([0], [1]), ([1], [1]), ([2, 1], [3])].all fun st =>
    !checkIrr ⟨2, [ofList [0, 0, -1], 0]⟩ a ⟨q, [st]⟩
-- Rabin forgery: y⁴ + 3y² + 2 = (y² + 1)(y² + 2), both factors irreducible mod 7; its Frobenius
-- condition X^(7⁴) ≡ X holds, so only the r = 2 Bézout condition rejects it
#guard frob 7 (redQ 7 (ofList [2, 0, 3, 0, 1])) 4 == CPolynomial.X % redQ 7 (ofList [2, 0, 3, 0, 1])
#guard (List.range 7).all fun s => (List.range 7).all fun t =>
  !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, [([s, 1], [t])]⟩
-- … and with the r = 2 witness omitted
#guard !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, []⟩
-- a non-prime q, a non-monic g, a q dividing a denominator
#guard !checkIrrQ (ofList [-2, 0, 1]) ⟨9, [([1], [0])]⟩
#guard !checkIrrQ (ofList [-2, 0, 2]) IC_cusp
#guard !checkIrrQ (ofList [-1/5, 0, 1]) ⟨5, [([1], [0])]⟩

/-! ## G1: maximality -/

#guard gMax C_cusp B_cusp MC_cusp
#guard gMax C_tri B_tri MC_tri
#guard gMax C_quart B_quart MC_quart
#guard gMax C_cuspInf B_cuspInf MC_cuspInf
-- the cusp's equation order (not maximal), with the producer's honest best certificate
#guard !gMax C_cusp Beq_cusp MCeq_cusp
-- adversarial (rule 9b): the g = 1 forgery (claimed trace radical pO) on the equation order
#guard !gMax C_cusp Beq_cusp MCforge_cusp
-- p missing the discriminant's prime; p = x², not squarefree (with a and a₂ kept consistent)
#guard !gMax C_cusp B_cusp { MC_cusp with p := 1 }
#guard !gMax C_cusp B_cusp { MC_cusp with p := ofList [0, 0, 1], a₂ := ofList [0, 0, 0, 1/4] }
-- degenerate witnesses: a zero denominator, a singular basis, k = 0, the empty certificate
#guard !gMax C_cusp { B_cusp with den := [1, 0] } MC_cusp
#guard !gMax C_cusp ⟨[[1], [1]], [1, 1]⟩ MC_cusp
#guard !gMax C_cusp B_cusp { MC_cusp with k := 0 }
#guard !gMax C_cusp B_cusp default
-- a basis that is not a ring: 1, y/x²
#guard !gMax C_cusp ⟨[[1], [0, 1]], [1, ofList [0, 0, 1]]⟩ MC_cusp
-- the quartic with k one too small
#guard !gMax C_quart B_quart { MC_quart with k := MC_quart.k - 1, ch := MC_quart.ch.dropLast, chW := MC_quart.chW.dropLast }
-- an inconsistent cofactor w
#guard !gMax C_cusp B_cusp { MC_cusp with w := ofList [1, 1] }


/-! ## G2: places and fibres -/

def FW_cusp0 : FibreW := ⟨ofList [0, 1], [PW_cusp0], []⟩
def FW_cusp1 : FibreW := ⟨ofList [-1, 1], [PW_cusp1p, PW_cusp1m], [[ofList [-1], ofList [0, 1]]]⟩
def FW_tri0 : FibreW := ⟨ofList [0, 1], [PW_tri0], []⟩
def FW_tri2 : FibreW := ⟨ofList [-2, 1], [PW_tri2], []⟩
def FW_cuspInf : FibreW := ⟨ofList [0, 1], [PW_cuspInf], []⟩

-- honest inputs: the cusp over x = 0 (e = 2), x = 1 (two places), ∞ (e = 2, on w² = t);
-- the trigonal genus-3 curve over x = 0 (e = 3) and x = 2 (f = 3: residue field ℚ(∛15))
#guard gPlace C_cusp B_cusp (ofList [0, 1]) PW_cusp0
#guard gPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard gPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1m
#guard gPlace C_tri B_tri (ofList [0, 1]) PW_tri0
#guard gPlace C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard gFibre C_cusp B_cusp FW_cusp0
#guard gFibre C_cusp B_cusp FW_cusp1
#guard gFibre C_tri B_tri FW_tri0
#guard gFibre C_tri B_tri FW_tri2
#guard C_cusp.atInf.low == C_cuspInf.low
#guard gFibre C_cuspInf B_cuspInf FW_cuspInf

-- wrong ramification, a zero c, no expansion terms, M < N, a wrong root, a wrong fibre
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 1 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 0 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with c := 0, cinv := 0 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [] }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with M := 2 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with z0 := 1 }
#guard !gPlace C_cusp B_cusp (ofList [-2, 1]) PW_cusp1p
-- the uniformizer witness must have order 1 (x has order 2 at the cusp's place over 0)
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with unif := [ofList [0, 1], 0] }
-- the residue generator must have value θ (ℚ(∛15): 0 is not θ)
#guard !gPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with resgen := [0, 0, 0] }
-- a residue field claimed of degree 3 whose μ is reducible (z³ − 8 = (z − 2)(z² + 2z + 4))
#guard !gPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with μ := ofList [-8, 0, 0, 1] }
-- a fibre missing a place (Σ e f = 1 ≠ 2), and the same place listed twice
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p], sep := [] }
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p] }
-- a separating element that does not separate (x − 1 vanishes at both places)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with sep := [[ofList [-1, 1], 0]] }
-- a fibre over a reducible π (x² − 1)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with π := ofList [-1, 0, 1] }


/-! ## Adversarial forgeries (rule 9b): each satisfies every conjunct but one, and claims something
false. Each is a permanent test; the mutation table records which conjunct it pins. -/

-- G1-E2, monic (M3): 25y² + 15y + 2 = (5y + 1)(5y + 2); mod 5 it is the constant 2, which passes
-- Rabin vacuously (degree drop)
#guard !checkIrrQ (ofList [2, 15, 25]) ⟨5, [([0], [3])]⟩
-- G1-E2, q-integrality (M5): y² − (51/5)y + 2 = (y − 1/5)(y − 10); reading 1/5 as 0 mod 5 gives the
-- irreducible y² + 2
#guard !checkIrrQ (ofList [2, -51/5, 1]) ⟨5, [([0, 4], [3])]⟩
-- G1-E2, Frobenius (M6): (y² + 1)(y³ − 2), factors irreducible mod 7 of degrees 2 and 3, so
-- X^7 − X is coprime to it; only X^(7⁵) ≢ X rejects it
#guard !checkIrrQ IRRforge5 ICforge5

/-- The cusp's equation order's structure constants (basis 1, y). -/
def mEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
/-- `Cw[j][m] = m[m][j]`: the coordinates when the generators are a multiple of the identity. -/
def CwEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
def xP : PQ := ofList [0, 1]

/-- A certificate claiming the cusp's equation order is maximal with `p = 1` (no prime at all). -/
def MCp1_raw : MaxCert :=
  { one := [1, 0], m := mEq, p := 1, e := 0, a := 1, a₂ := 1, w := 1, al' := 1, be' := 0,
    s := 1, t := 0, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [0, 0, 0, 2]],
    g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1, Cw := CwEq,
    Psi := [[0, 0, 0, 0], [0, 0, 0, 0]], R := [[-1, 0], [0, -1]] }
def MCp1 : MaxCert := MaxCert.withChain MCp1_raw 2
-- c2, disc = a·w (M14): disc = 4x³ but a·w = 1
#guard !gMax C_cusp Beq_cusp MCp1
-- c2, a·a₂ = p^e (M15): a := disc, but a·a₂ = 4x³ ≠ 1 = p⁰
#guard !gMax C_cusp Beq_cusp (MaxCert.withChain { MCp1 with a := ofList [0, 0, 0, 4] } 2)

/-- The `I = pO` family at `p = x` on the equation order (the claimed trace radical too small). -/
def MCpO_raw : MaxCert :=
  { one := [1, 0], m := mEq, p := xP, e := 3, a := ofList [0, 0, 0, 1], a₂ := 1, w := 4,
    al' := ofList [1/4], be' := 0, s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [xP, xP], al := [0, 0], be := [1, 1], k := 1, Cw := CwEq,
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
def MCpO : MaxCert := MaxCert.withChain MCpO_raw 2
-- c3, U T V = D (M18): D claimed to be the identity
#guard !gMax C_cusp Beq_cusp MCpO
-- c3, Vi V = 1 (M20): V = x·1 (not invertible), D = T·x, g = (x, x), h = (1, 1)
#guard !gMax C_cusp Beq_cusp (MaxCert.withChain { MCpO with V := [[xP, 0], [0, xP]], d := [ofList [0, 2], ofList [0, 0, 0, 0, 2]], g := [xP, xP], h := [1, 1], al := [1, 1], be := [0, 0] } 2)
-- c3, p = g h (M21): honest Smith data (g = (1, x)), h forged to (x, x) instead of (x, 1)
#guard !gMax C_cusp Beq_cusp (MaxCert.withChain { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], al := [0, 1], be := [1/2, 0] } 2)
-- c5, Cw (M25): honest trace radical (x, y), k = 2; Cw[0][1] forged to (0, 1) (claims y·x = y)
#guard !gMax C_cusp Beq_cusp (MaxCert.withChain { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], h := [xP, 1], al := [0, 1], be := [1/2, 0], k := 2, Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 1], 0]]] } 2)

-- c0, det (M11): the singular "basis" (1, 1) with the algebra ℚ[x] × ℚ[x] as structure: every
-- other conjunct passes with p = 1, on any curve with n = 2
#guard !gMax C_cusp ⟨[[1], [1]], [1, 1]⟩
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], p := 1, e := 0, a := 1, a₂ := 1,
    w := 1, al' := 1, be' := 0, s := 1, t := 0, U := [[1, -1], [-1, 2]], V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], Psi := [[0, 0, 0, 0], [0, 0, 0, 0]],
    R := [[-1, 0], [0, -1]] }

/-- `y² = x²(x − 1)²(x + 2)` with the order `ℚ[x][y/x]`: maximal at `x`, not at `x − 1`. -/
def C_two : Curve := ⟨2, [ofList [0, 0, -2, 3, 0, -1], 0]⟩
def B_two : OrderBasis := ⟨[[1], [0, 1]], [1, xP]⟩
def MC_two_raw : MaxCert :=
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]], p := xP, e := 0,
    a := 1, a₂ := 1, w := ofList [8, -12, 0, 4], al' := ofList [1/8], be' := ofList [3/2, 0, -1/2],
    s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [4, -6, 0, 2]],
    g := [1, 1], h := [xP, xP], al := [0, ofList [3/2, 0, -1/2]], be := [1/2, 1/4], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]],
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
def MC_two : MaxCert := MaxCert.withChain MC_two_raw 2
-- honest: the order is maximal at x
#guard gMaxAt C_two B_two MC_two
-- global (M27): the cofactor w = 4(x − 1)²(x + 2) is not a constant, so x − 1 is never checked
#guard !gMax C_two B_two MC_two

-- G2, μ irreducible (M28): the cusp over x = 4 has two rational places (y = ±8); one "place" with
-- the reducible μ = z² − 64 (claimed f = 2) passes every other check, and makes a one-place fibre
#guard !gPlace C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard !gFibre C_cusp B_cusp ⟨ofList [-4, 1], [PW_forgeMu], []⟩
-- G2, vanishing below M (M33): y = 2t³ is not on the cusp (t⁶ coefficient 3), h(Z) = 4Z
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] }

/-- `(y − x)² = x⁵`: at `x = 0` one place with `e = 2`; a forged `e = 1` expansion `y = t + t²Z`
has `h(Z) = Z²`, a double root, and no solution. -/
def C_tac : Curve := ⟨2, [ofList [0, 0, 1, 0, 0, -1], ofList [0, -2]]⟩
def B_eq2 : OrderBasis := ⟨[[1], [0, 1]], [1, 1]⟩
-- G2, simple root (M35)
#guard !gPlace C_tac B_eq2 (ofList [0, 1])
  { πIrr := default, μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,
    z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] }

-- G2, fibre: a bogus place (y = 5 at x = 1) in place of the true second place (M39)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
-- the same place twice, with no separating element (M42) and with one that is a unit at both (M43)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] }
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

-- Completeness gap of G1-E2 (refusal, not a soundness issue). ILLUSTRATIVE ONLY (review L-4): the
-- guard tries two fixed witnesses; the evidence that no certificate exists is v4check.py. f = y⁴ − 2(2x + 1)y² + 1, the
-- minimal polynomial of √x + √(x + 1), is irreducible over ℚ(x) with Galois group V₄ (no 4-cycle),
-- so f(a, y) is reducible mod every prime and Rabin's test never applies (v4check.py: 0 hits for
-- a ∈ [−10, 10], q < 300). The checker refuses; ADR 0025 "The irreducibility certificate's reach".
def C_v4 : Curve := ⟨4, [1, 0, ofList [-2, -4], 0]⟩
#guard ((List.range 5).map (fun a => (a : ℚ) - 2)).all fun a => [3, 5, 7, 11, 13].all fun q =>
  !checkIrr C_v4 a ⟨q, [([1], [0])]⟩ && !checkIrr C_v4 a ⟨q, [([0, 1], [1])]⟩


/-! ## v2 tests (review of draft v1) -/

-- H-1: the place check certifies π. The honest trigonal place over x = 2 with a reducible π
-- ((x − 2)³, (x − 2)(x − 3)(x − 5)) passed v1's gPlace; S7 would then claim f = 1 (true: 3)
#guard !gPlace C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard !gPlace C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2
#guard !gPlace C_tri B_tri (ofList [-8, 12, -6, 1]) { PW_tri2 with πIrr := ⟨5, [([1], [0])]⟩ }
-- honest control for the new conjunct: the cusp over the irreducible π = x² − 2: one place,
-- e = 1, residue field ℚ(2^(1/4)) (α = θ²), f = 4/2 = 2
#guard gPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard gFibre C_cusp B_cusp ⟨ofList [-2, 0, 1], [PW_cusp2], []⟩

-- M-1 (review X6): q-adic denominators read as num only: (y − 1/2)(y − 1) would pass
#guard !checkIrrQ (ofList [1/2, -3/2, 1]) ⟨3, [([0, 2], [1])]⟩
-- M-1 (review X8): n = 6 needs witnesses for r = 2 and r = 3; (y² + 1)(y² + y + 2)(y² + 2y + 2),
-- three irreducible quadratics mod 3, passes the r = 2 condition alone
#guard !checkIrrQ (ofList [4, 6, 10, 9, 7, 3, 1]) ⟨3, [([0, 1, 0, 2], [1])]⟩
-- honest control with two prime factors of n: y⁶ + x·y + 1
#guard C_six.Valid && checkIrr C_six IA_six IC_six

-- M-1: a fibre with three places (y³ − y − x over x = 0: y ≈ −1, 0, 1), and a non-transitive
-- forgery (review X12): places (−1, 0, −1) with separators valid for the pairs (0,1) and (1,2)
-- only; the true place y ≈ 1 is missing
#guard gMax C_cub B_cub MC_cub
#guard gFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp],
  [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩
#guard !gFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubm],
  [[1, 1, 0], [0, 1, 0], [0, 1, 0]]⟩


/-! ## Sign-off review of v2: L-1's forgeries (permanent guards)

Each makes a false fibre claim: one place over `x = 1` on the cusp, which has two. Each passes every
`gPlace` conjunct but one (verified by the reviewer against `gPlace` without that conjunct),
and is refused here for a grid of 75 witnesses. -/

def gridSO : List (List PQ) :=
  ([-2, -1, 0, 1, 2].flatMap fun a => [-2, -1, 0, 1, 2].flatMap fun b => [-1, 0, 1].map fun c =>
    [ofList [a, b], ofList [c]])
-- F1 (inflated e): x = 1 + t², y = 1 + (3/2)t² + (3/8)t⁴ + t⁵Z, h(Z) = 2Z, z0 = 0 (a valid Hensel
-- certificate); every computed series is even, so only the uniformizer conjunct refuses it
def PW_F1 : PlaceW := { PW_cusp1p with e := 2, ys := [1, 0, 3/2, 0, 3/8], M := 5, z0 := 0, dinv := ofList [1/2] }
#guard gridSO.all fun u => !gPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F1 with unif := u }
#guard gridSO.all fun u => !gFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F1 with unif := u }], []⟩
-- F2 (inflated f): the rational place over x = 1 written over ℚ(√2) (μ = z² − 2, certified), so
-- f = 2; every value is rational, so only the residue generator refuses it
def PW_F2 : PlaceW := { PW_cusp1p with μ := ofList [-2, 0, 1], μIrr := ⟨5, [([0, 1], [2])]⟩ }
#guard gridSO.all fun u => !gPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F2 with resgen := u }
#guard gridSO.all fun u => !gFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F2 with resgen := u }], []⟩


/-! ## Part 2: base change to number fields (`ℚ(√2)`, `ℚ(i)`, `ℚ(∛15)`), `S = irrCertNF`

Every check but irreducibility is a set of polynomial identities and non-vanishings, preserved by
the injective `ℚ → K`; so base-changed honest data pass over `K` exactly when the fibre polynomials
and residue polynomials stay irreducible over `K`. A fibre that splits over `K` is refused (its
place witnesses are not places over `K`): the splitting-fibre rows. -/

open Risch.NumField Risch.AlgC

def m2 : PQ := ofList [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def mi : PQ := ofList [1, 0, 1]
theorem mid' : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid'
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid' (zcertOf mi) (by native_decide)
def m15 : PQ := ofList [-15, 0, 0, 1]
theorem m15d : 2 ≤ m15.natDegree := by native_decide
abbrev P15 : CompPoly.Extension.ExtensionParams ℚ := nfParams m15 m15d
instance : Fact (Irreducible P15.poly) := fact_irreducible_of_checkIrrZ m15 m15d (zcertOf m15) (by native_decide)

section BC
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

def bc (a : PQ) : Poly (NF P) := CPolynomial.mapRingHom (Rat.castHom (NF P)) a
/-- Base change of a curve (test-local; A.10's `Curve.baseChange` is K0-2b's). -/
def bcC (C : GC.Curve) : Curve (NF P) := ⟨C.n, C.low.map (bc P)⟩
def bcL (u : List PQ) : List (Poly (NF P)) := u.map (bc P)
def bcLL (u : List (List PQ)) : List (List (Poly (NF P))) := u.map (bcL P)
def bcB (B : GC.OrderBasis) : OrderBasis (NF P) := ⟨bcLL P B.num, bcL P B.den⟩
def bcMC (c : GC.MaxCert) : MaxCert (NF P) :=
  ⟨bcL P c.one, c.m.map (bcLL P), bc P c.p, c.e, bc P c.a, bc P c.a₂, bc P c.w, bc P c.al',
   bc P c.be', bc P c.s, bc P c.t, bcLL P c.U, bcLL P c.V, bcLL P c.Vi, bcL P c.d, bcL P c.g,
   bcL P c.h, bcL P c.al, bcL P c.be, c.k, c.ch.map (bcLL P), c.chW.map (·.map (bcLL P)),
   c.Cw.map (bcLL P), bcLL P c.Psi, bcLL P c.R⟩
def bcW (w : GC.PlaceW) : PlaceWK (NF P) Unit :=
  ⟨(), bc P w.μ, (), bc P w.α, w.e, bc P w.c, bc P w.cinv, bcL P w.ys, w.M, bc P w.z0, bc P w.dinv,
   bcL P w.unif, bcL P w.resgen⟩
def bcF (fw : GC.FibreW) : FibreWK (NF P) Unit := ⟨bc P fw.π, fw.places.map (bcW P), bcLL P fw.sep⟩

def kMax (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  checkMax (bcC P C) (bcB P B) (bcMC P c)
def kMaxAt (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  checkMaxAt (bcC P C) (bcB P B) (bcMC P c)
def kPlace (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) : Bool :=
  checkPlaceK (F2.irrCertNF P) (bcC P C) (bcB P B) (bc P π) (bcW P w)
def kFibre (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) : Bool :=
  checkFibreK (F2.irrCertNF P) (bcC P C) (bcB P B) (bcF P fw)
end BC

-- honest maximality certificates stay valid over each field (identities and non-vanishings)
#guard [kMax P2 C_cusp B_cusp MC_cusp, kMax P2 C_tri B_tri MC_tri, kMax P2 C_cub B_cub MC_cub,
  kMax Pi C_cusp B_cusp MC_cusp, kMax Pi C_quart B_quart MC_quart, kMax P15 C_cuspInf B_cuspInf MC_cuspInf].all id
#guard kMaxAt P2 C_two B_two MC_two && !kMax P2 C_two B_two MC_two
-- maximality forgeries are refused over K too
#guard !kMax P2 C_cusp Beq_cusp MCforge_cusp && !kMax Pi C_cusp Beq_cusp MCp1 && !kMax P2 C_cusp Beq_cusp MCpO
-- honest places and fibres whose π and μ stay irreducible over K
#guard kPlace P2 C_cusp B_cusp (ofList [0, 1]) PW_cusp0 && kPlace P2 C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard kPlace Pi C_tri B_tri (ofList [-2, 1]) PW_tri2 && kPlace P2 C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard kFibre P2 C_cusp B_cusp FW_cusp1 && kFibre Pi C_cusp B_cusp FW_cusp0 && kFibre P2 C_tri B_tri FW_tri2
#guard kFibre P2 C_cuspInf B_cuspInf FW_cuspInf
#guard kFibre Pi C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp], [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩
-- splitting fibres (degenerate row): over ℚ(√2), π = x² − 2 splits, so ℚ's one place over it is
-- refused (accepted over ℚ and over ℚ(i), where π and μ = z⁴ − 2 stay irreducible)
#guard gPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2 && kPlace Pi C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard !kPlace P2 C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard !kFibre P2 C_cusp B_cusp ⟨ofList [-2, 0, 1], [PW_cusp2], []⟩
-- over ℚ(∛15), μ = z³ − 15 of the trigonal place over x = 2 splits (π = x − 2 does not): refused by
-- the μ check alone
#guard !kPlace P15 C_tri B_tri (ofList [-2, 1]) PW_tri2 && kPlace P15 C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
-- forgeries over K: reducible π (H-1's), reducible μ (M28), a bogus second place (M39)
#guard !kPlace P2 C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2 && !kPlace Pi C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard !kPlace P2 C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard !kFibre Pi C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
#guard !kFibre P2 C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

/-! ## Part 3: degenerate rows and the services -/

-- the factor-derived check refuses g = 0 and a non-monic irreducible g (B-D1's completeness is for
-- monic g only; the checkers' μ and π are monic by construction of the witnesses)
#guard !(F2.irrCertNF P2).check 0 () && !(F2.irrCertNF P2).check (CPolynomial.C 2 * (CPolynomial.X ^ 2 + 1)) ()
#guard (F2.irrCertNF P2).check (CPolynomial.X ^ 2 + 1) () && !(F2.irrCertNF P2).check (CPolynomial.X ^ 2 - 2) ()
-- ℚ's fast path: g = 0 refused; the producer's witness passes on monic irreducibles (completeness
-- rides on ZCert, the Rabin half is an accelerator)
#guard !irrQZ.check 0 (irrQZ.produce 0) && irrQZ.check (ofList [-2, 0, 1]) (irrQZ.produce (ofList [-2, 0, 1]))
#guard irrQZ.check (ofList [-15, 0, 0, 1]) (irrQZ.produce (ofList [-15, 0, 0, 1])) && !irrQZ.check (ofList [-64, 0, 1]) (irrQZ.produce (ofList [-64, 0, 1]))
-- a zero curve (y² = 0, valid shape) has no maximality certificate: the honest cusp data fail on it
#guard !checkMax (⟨2, [0, 0]⟩ : Curve (NF P2)) (bcB P2 B_cusp) (bcMC P2 MC_cusp)
-- base change keeps n and maps the coefficients
#guard (bcC P2 C_tri).n == 3 && (bcC P2 C_tri).low == bcL P2 C_tri.low
-- L-3: the generic names at ℚ
#guard (pXK : Poly ℚ) == GC.pX && pCK (3 : ℚ) == GC.pC 3


/-! ## ADR 0057 amendment A: the monicity conjuncts of `checkPlaceK`

`irrQZloose` is a test-only certificate system: `irrQZ`, plus it accepts `2x − 2`, which is
irreducible (degree 1) and not monic, so it is still sound. ℚ's honest rational place over `x = 1`
on the cusp, claimed over the non-monic fibre polynomial `π = 2x − 2` (it vanishes at `α = 1` as
`x − 1` does), passes every conjunct of `checkPlaceK irrQZloose` except monicity. So the guard
below catches the mutant that drops the conjunct. (A non-monic `μ` fails other conjuncts as well:
`CPolynomial`'s `%` is not the field remainder for a non-monic divisor, e.g. `1 % 2z ≠ 1`.) -/

def twoXm2 : PQ := ofList [-2, 2]

def irrQZloose : Risch.AlgC.IrrCertSystem ℚ (IrrCert × Option NumField.ZCert) where
  check g w := irrQZ.check g w || g == twoXm2
  produce := irrQZ.produce
  sound g w h := by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact irrQZ.sound g w h
    · rw [beq_iff_eq] at h; subst h
      exact Polynomial.irreducible_of_degree_eq_one (by
        rw [← CPolynomial.degree_toPoly]; native_decide)
  complete g hlc hi := by simp [irrQZ.complete g hlc hi]

-- the loose system certifies `2x − 2`; `irrQZ` does not (it requires monic)
#guard irrQZloose.check twoXm2 (⟨2, []⟩, none) && !irrQZ.check twoXm2 (⟨2, []⟩, none)
-- `1 % 2z ≠ 1`: a non-monic `μ` breaks `nred`'s meaning
#guard (ofList [1] % ofList [0, 2] : PQ) != 1
-- honest control: the place over `π = x − 1` passes through the loose system
#guard checkPlaceK irrQZloose C_cusp B_cusp (ofList [-1, 1]) (K.PlaceW.toK PW_cusp1p)
-- amendment A: over `π = 2x − 2` it is refused, by the monicity conjunct alone
#guard !checkPlaceK irrQZloose C_cusp B_cusp twoXm2 (K.PlaceW.toK PW_cusp1p)

end Risch.GC.K0T


/-! # Part 1b: `Test/Adr29Checks.lean` (ADR 0029 Appendix B and the review forgeries), its
checkers re-pointed at the generic ones at `K = ℚ` -/

/-!
# ADR 0029's tests (Appendix B, verbatim), with the review's forgeries (v2)

Copied from ADR 0029 (accepted 2026-11-14), Appendix B: `Data.lean` (from `~/scratch/adr29/prod.py`,
untrusted data), `LinvW.lean` (the left inverses, computed from the checker's own bands), `Tests.lean`
(sanity, guards, forgeries), and the review's forgeries and controls (v2: review M-1, M-2, M-3), each
block in the ADR's order. Every forgery is a permanent test (CLAUDE.md rule 9b).
-/

-- Generated by ~/scratch/adr29/prod.py (untrusted data for the checkers).

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly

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

def C_pic : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def Bi_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3

def PW_pic_p01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic_p0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_p01, PW_pic_p0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic_p1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 6], [3])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2/3 : ℚ)], ofList [(0 : ℚ), (5/9 : ℚ)], ofList [(0 : ℚ), (-14/81 : ℚ)], ofList [(0 : ℚ), (-77/486 : ℚ)], ofList [(0 : ℚ), (200/729 : ℚ)], ofList [(0 : ℚ), (-514/6561 : ℚ)], ofList [(0 : ℚ), (-4454/19683 : ℚ)], ofList [(0 : ℚ), (67525/236196 : ℚ)], ofList [(0 : ℚ), (69553/3188646 : ℚ)], ofList [(0 : ℚ), (-7211435/19131876 : ℚ)], ofList [(0 : ℚ), (8820149/28697814 : ℚ)], ofList [(0 : ℚ), (232061503/1033121304 : ℚ)], ofList [(0 : ℚ), (-240430520/387420489 : ℚ)], ofList [(0 : ℚ), (296461186/1162261467 : ℚ)], ofList [(0 : ℚ), (6668669362/10460353203 : ℚ)], ofList [(0 : ℚ), (-238609008671/251048476872 : ℚ)], ofList [(0 : ℚ), (-14272043959/376572715308 : ℚ)], ofList [(0 : ℚ), (28828197979093/20334926626632 : ℚ)], ofList [(0 : ℚ), (-38652569448425/30502389939948 : ℚ)], ofList [(0 : ℚ), (-333585850976279/366028679279376 : ℚ)], ofList [(0 : ℚ), (565112932692671/205891132094649 : ℚ)], ofList [(0 : ℚ), (-3007945995480725/2470693585135788 : ℚ)], ofList [(0 : ℚ), (-22186650788405231/7412080755407364 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (2497816708891220489/533669814389330208 : ℚ)], dinv := ofList [(0 : ℚ), (1/6 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_pic_p1], []⟩

def PW_pic_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_pinf], []⟩

def S_pic : WSupp := ⟨[FW_pic0, FW_pic1], FWi_pic⟩

def C_six : Curve := ⟨2, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/6 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def Bi_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def PW_six_s01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_s0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_six0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_s01, PW_six_s0m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def PW_six_sinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_sinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_sinfp, PW_six_sinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six : WSupp := ⟨[FW_six0], FWi_six⟩

def C_ell : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_ell : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def Bi_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_ell : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2

def PW_ell_e0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_ell0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_e0], []⟩

def PW_ell_e1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (1/32 : ℚ)], ofList [(0 : ℚ), (-3/128 : ℚ)], ofList [(0 : ℚ), (1/64 : ℚ)], ofList [(0 : ℚ), (-21/2048 : ℚ)], ofList [(0 : ℚ), (15/2048 : ℚ)], ofList [(0 : ℚ), (-49/8192 : ℚ)], ofList [(0 : ℚ), (11/2048 : ℚ)], ofList [(0 : ℚ), (-325/65536 : ℚ)], ofList [(0 : ℚ), (297/65536 : ℚ)], ofList [(0 : ℚ), (-1067/262144 : ℚ)], ofList [(0 : ℚ), (475/131072 : ℚ)], ofList [(0 : ℚ), (-27149/8388608 : ℚ)], ofList [(0 : ℚ), (24507/8388608 : ℚ)], ofList [(0 : ℚ), (-89573/33554432 : ℚ)], ofList [(0 : ℚ), (10327/4194304 : ℚ)], ofList [(0 : ℚ), (-612959/268435456 : ℚ)], ofList [(0 : ℚ), (570103/268435456 : ℚ)], ofList [(0 : ℚ), (-2125093/1073741824 : ℚ)], ofList [(0 : ℚ), (992307/536870912 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (-29734145/17179869184 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_ell1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_ell_e1], []⟩

def PW_ell_einf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_ell : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_einf], []⟩

def S_ell : WSupp := ⟨[FW_ell0, FW_ell1], FWi_ell⟩

def S_pic_nofib : WSupp := ⟨[], FWi_pic⟩

def M_c_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P0 : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_c_2inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_c_2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P1p_minf : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_P1p_minf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_negP0 : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_negP0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P2 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_c_mix : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_c_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_p_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_3inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(3 : ℤ)]⟩
def LC_p_3inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_4inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_p_4inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_8inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_p_8inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P0w : Mults := ⟨[[(0 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P0w : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-1 : ℤ), (-2 : ℤ), (0 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_P1 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_p_fib0_m : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_p_fib0_m : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_mix : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_p_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_p_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_red0 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_redP01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_redP01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_notred : Mults := ⟨[[(1 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_notred : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_c_redP1p : Mults := ⟨[[(-1 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_redP1p : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_c2 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1m_c2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (1 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1m_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_neg : Mults := ⟨[[(-1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_neg : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-2 : ℤ), (-3 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_c_neginf : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_neginf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-2 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_m2c0 : Mults := ⟨[[(-2 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_m2c0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_3inf_nofib : Mults := ⟨[], [(3 : ℤ)]⟩
def LC_p_3inf_nofib : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [], hexp := [], gexp := [], L := [], Linf := [] }

def M_s_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_s_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infs : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (1 : ℤ)]⟩
def LC_s_infs : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_3infp : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(3 : ℤ), (0 : ℤ)]⟩
def LC_s_3infp : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infp_minfm : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (-1 : ℤ)]⟩
def LC_s_infp_minfm : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_mix : Mults := ⟨[[(2 : ℤ), (0 : ℤ)]], [(2 : ℤ), (-1 : ℤ)]⟩
def LC_s_mix : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]], d := [(1 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2], hexp := [0], gexp := [2], L := [[]], Linf := [] }

def M_s_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(-1 : ℤ), (0 : ℤ)]⟩
def LC_s_red0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_e_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_e_3P0 : Mults := ⟨[[(3 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_3P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0], hexp := [0, 0], gexp := [2, 0], L := [[], []], Linf := [] }

def M_e_P0_minf : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_e_P0_minf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_2P0_m2inf : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ)]], [(-2 : ℤ)]⟩
def LC_e_2P0_m2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_P1 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_e_mix : Mults := ⟨[[(5 : ℤ)], [(-1 : ℤ)]], [(1 : ℤ)]⟩
def LC_e_mix : LCert := { N := [[ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [3, 0], hexp := [0, 1], gexp := [3, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_drop_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_extra_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_extra : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(3 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_move_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_move : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_divpi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_divpi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_P1_allpi1_dadj_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_p_P1_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [0, 2], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_F_c_mix_nonreduced_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_nonreduced : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_c_P2_drop_M : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P2_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_4inf_wrongD_M : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_F_p_4inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_F_c_2inf_wrongD_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_F_c_2inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_p_mix_timesrho_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timesrho : LCert := { N := [[ofList [(-2 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), (0 : PQ)], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_allpi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [0, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_fib0_m_allpi0_dadj_M : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_F_p_fib0_m_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_c_P0_allpi0_dadj_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P0_allpi0_dadj : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_c_mix_allpi1_dadj_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(2 : ℤ), (2 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 1, 1], hexp := [0, 0, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_mix_timespi1_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi1_dadj : LCert := { N := [[ofList [(-1 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

end Risch.GC.K0T29

namespace Risch.GC.K0T29
open Risch.GC.K0W
open CompPoly
def LCL_c_zero : LCert := { LC_c_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P0 : LCert := { LC_c_P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_2inf : LCert := { LC_c_2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P1p_minf : LCert := { LC_c_P1p_minf with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ)]] }
def LCL_c_negP0 : LCert := { LC_c_negP0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P2 : LCert := { LC_c_P2 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_mix : LCert := { LC_c_mix with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_zero : LCert := { LC_p_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_P01 : LCert := { LC_p_P01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]] }
def LCL_p_3inf : LCert := { LC_p_3inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_4inf : LCert := { LC_p_4inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_p_8inf : LCert := { LC_p_8inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P0w : LCert := { LC_p_P0w with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P1 : LCert := { LC_p_P1 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_fib0_m : LCert := { LC_p_fib0_m with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_mix : LCert := { LC_p_mix with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_red0 : LCert := { LC_p_red0 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_redP01 : LCert := { LC_p_redP01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)]] }
def LCL_p_notred : LCert := { LC_p_notred with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_c_redP1p : LCert := { LC_c_redP1p with L := [[[(0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ)]] }
def LCL_c_c1p_c2 : LCert := { LC_c_c1p_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ)]], [[(-1/4 : ℚ), (1 : ℚ)], [(1/4 : ℚ), (1 : ℚ)]], [[(-1/4 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1m_c2 : LCert := { LC_c_c1m_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (1/2 : ℚ)]], [[(1 : ℚ), (-1/4 : ℚ)], [(-1 : ℚ), (-1/4 : ℚ)]], [[(-1/4 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/4 : ℚ), (-1/4 : ℚ), (-1/4 : ℚ), (-1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (-1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_p_neg : LCert := { LC_p_neg with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_c_neginf : LCert := { LC_c_neginf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1p_m2c0 : LCert := { LC_c_c1p_m2c0 with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_3inf_nofib : LCert := { LC_p_3inf_nofib with L := [], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_s_zero : LCert := { LC_s_zero with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_infs : LCert := { LC_s_infs with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_3infp : LCert := { LC_s_3infp with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_infp_minfm : LCert := { LC_s_infp_minfm with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_mix : LCert := { LC_s_mix with L := [[[(1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ)]]], Linf := [[(1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (-1 : ℚ)]] }
def LCL_s_red0 : LCert := { LC_s_red0 with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ)]] }
def LCL_e_zero : LCert := { LC_e_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_3P0 : LCert := { LC_e_3P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P0_minf : LCert := { LC_e_P0_minf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_e_2P0_m2inf : LCert := { LC_e_2P0_m2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P1 : LCert := { LC_e_P1 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_mix : LCert := { LC_e_mix with L := [[[(0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_drop : LCert := { LC_F_p_8inf_drop with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_extra : LCert := { LC_F_p_8inf_extra with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_move : LCert := { LC_F_p_8inf_move with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0 : LCert := { LC_F_p_mix_timespi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_divpi0 : LCert := { LC_F_p_mix_divpi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0_dadj : LCert := { LC_F_p_mix_timespi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_P1_allpi1_dadj : LCert := { LC_F_p_P1_allpi1_dadj with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (3/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (3/4 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_mix_nonreduced : LCert := { LC_F_c_mix_nonreduced with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/2 : ℚ), (0 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-3 : ℚ)], [(1/2 : ℚ), (-3/2 : ℚ), (1 : ℚ), (-1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P2_drop : LCert := { LC_F_c_P2_drop with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_4inf_wrongD : LCert := { LC_F_p_4inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_2inf_wrongD : LCert := { LC_F_c_2inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_mix_timesrho : LCert := { LC_F_p_mix_timesrho with L := [[[(-1/6 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_allpi0_dadj : LCert := { LC_F_p_mix_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_fib0_m_allpi0_dadj : LCert := { LC_F_p_fib0_m_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P0_allpi0_dadj : LCert := { LC_F_c_P0_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_mix_allpi1_dadj : LCert := { LC_F_c_mix_allpi1_dadj with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(5/23 : ℚ), (-28/23 : ℚ)], [(-3/23 : ℚ), (-20/23 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi1_dadj : LCert := { LC_F_p_mix_timespi1_dadj with L := [[[(-1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
end Risch.GC.K0T29

/-! # Appendix B: tests (`#guard`s; data from `prod.py`, untrusted; L from the checker's own bands) -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly IsDedekindDomain

/-! ## Sanity: the definitions are not vacuous -/

section Sanity

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- `0 ∈ L(D)` for every `D`; `1 ∈ L(0)`
example (D : Divisor C) : (0 : FF C) ∈ LSpace C D := fun p => by
  cases p <;> simp [Place.val]
example : (1 : FF C) ∈ LSpace C 0 := fun p => by
  cases p <;> simp [Place.val]
-- `D = D + (1)`; `0` has no divisor
example (D : Divisor C) : PrincipalRel C D D 1 :=
  ⟨one_ne_zero, fun p => by cases p <;> simp [Place.val]⟩
example (D E : Divisor C) : ¬ PrincipalRel C D E 0 := fun h => h.1 rfl

end Sanity

-- the curves at infinity (E = 2 for the cusp, E = 2 for the Picard curve y³ = x⁴ + 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_pic.infExp == 2 && C_pic.atInf.low == [ofList [0, 0, -1, 0, 0, 0, -1], 0, 0]
-- `recip`, `piPow`, `iget`, `resCoords`
#guard recip (ofList [1, 2]) 3 == ofList [0, 0, 2, 1]
#guard piPow [pX, ofList [-1, 1]] [2, 1] == pX ^ 2 * ofList [-1, 1]
#guard iget ([1, 2] : List PQ) (-1) == 0 && iget ([1, 2] : List PQ) 1 == 2
#guard resCoords (ofList [1, 1, 1]) (ofList [0, 0, 1]) == [-1, -1]
#guard leftInv ([[1, 0], [0, 1]] : List (List ℚ)) [[1, 0], [0, 1]] && !leftInv ([[1, 0], [0, 1]] : List (List ℚ)) [[1, 0], [0, 0]]

/-! ## Supports (G1/G2 data: maximal orders, the local order at `t`, fibres) -/

#guard gSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp
#guard gSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic
-- a support with a fibre listed twice (not distinct) is refused
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨[FW_pic0, FW_pic0, FW_pic1], FWi_pic⟩
-- forgery: a checked fibre of `C.atInf` over `t − 1` (two finite places of `FF C`) passed off as
-- the fibre at infinity; only the `π = t` conjunct refuses it
#guard gFibre C_cusp.atInf Bi_cusp FWt1_cusp
#guard !gSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp ⟨S_cusp.fins, FWt1_cusp⟩
-- a finite fibre with a place missing; an empty fibre at infinity
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic
  ⟨[{ FW_pic0 with places := FW_pic0.places.take 1, sep := [] }, FW_pic1], FWi_pic⟩
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨S_pic.fins, { FWi_pic with places := [] }⟩

/-! ## G3b: honest `L(D)` certificates (ℓ = Σ max(0, dⱼ + 1); expected values from Riemann–Roch,
genus 0 (cusp) and 3 (Picard curve), or worked by hand) -/

def ellOf (lc : LCert) : ℕ := (lc.d.map fun dj => (dj + 1).toNat).sum

#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_zero LCL_c_zero && ellOf LCL_c_zero == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P0 LCL_c_P0 && ellOf LCL_c_P0 == 2
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_2inf LCL_c_2inf && ellOf LCL_c_2inf == 3
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P1p_minf LCL_c_P1p_minf && ellOf LCL_c_P1p_minf == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_negP0 LCL_c_negP0 && ellOf LCL_c_negP0 == 0
-- a place of degree 4 (over x² − 2, residue field ℚ(2^{1/4})): ℓ = 4 + 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P2 LCL_c_P2 && ellOf LCL_c_P2 == 5
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_mix LCL_c_mix && ellOf LCL_c_mix == 4
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_zero LCL_p_zero && ellOf LCL_p_zero == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P01 LCL_p_P01 && ellOf LCL_p_P01 == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_3inf LCL_p_3inf && ellOf LCL_p_3inf == 2
-- the canonical class 4∞ of the smooth plane quartic: ℓ = g = 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_4inf LCL_p_4inf && ellOf LCL_p_4inf == 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_8inf && ellOf LCL_p_8inf == 6
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P0w LCL_p_P0w && ellOf LCL_p_P0w == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P1 LCL_p_P1 && ellOf LCL_p_P1 == 2
-- 6∞ − (x)₀ ~ 3∞
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_fib0_m LCL_p_fib0_m && ellOf LCL_p_fib0_m == 2
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix LCL_p_mix && ellOf LCL_p_mix == 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_red0 LCL_p_red0 && ellOf LCL_p_red0 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_redP01 LCL_p_redP01 && ellOf LCL_p_redP01 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_notred LCL_p_notred && ellOf LCL_p_notred == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_redP1p LCL_c_redP1p && ellOf LCL_c_redP1p == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_c2 LCL_c_c1p_c2 && ellOf LCL_c_c1p_c2 == 0
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1m_c2 LCL_c_c1m_c2 && ellOf LCL_c_c1m_c2 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_neg LCL_p_neg && ellOf LCL_p_neg == 0
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_neginf LCL_c_neginf && ellOf LCL_c_neginf == 0

-- an empty finite support (D = 3∞ listed with no finite fibres; δ = h = g = 1)
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic_nofib M_p_3inf_nofib LCL_p_3inf_nofib &&
  ellOf LCL_p_3inf_nofib == 2
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_m2c0 LCL_c_c1p_m2c0 && ellOf LCL_c_c1p_m2c0 == 0

-- v2 (review L-2): y² = x⁶ + 1 (genus 2; two rational places at infinity, ∞₊ and ∞₋, with a
-- separator; its curve at infinity is itself) and y² = x³ + x (genus 1; a ramified rational place
-- at x = 0 whose expansion y = s(1 + s⁴)^{1/2} does not terminate; a place of degree 2 over x − 1)
#guard gSupp C_six B_six MC_six Bi_six MCi_six S_six && C_six.atInf.low == C_six.low
#guard gSupp C_ell B_ell MC_ell Bi_ell MCi_ell S_ell
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_zero LCL_s_zero && ellOf LCL_s_zero == 1
-- (x)_∞ = ∞₊ + ∞₋: ℓ = 2 (1, x)
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_infs LCL_s_infs && ellOf LCL_s_infs == 2
-- deg 3 > 2g − 2: ℓ = 3 − 2 + 1
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_3infp LCL_s_3infp && ellOf LCL_s_3infp == 2
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_infp_minfm LCL_s_infp_minfm && ellOf LCL_s_infp_minfm == 0
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_mix LCL_s_mix && ellOf LCL_s_mix == 2
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_red0 LCL_s_red0 && ellOf LCL_s_red0 == 0
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_zero LCL_e_zero && ellOf LCL_e_zero == 1
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_3P0 LCL_e_3P0 && ellOf LCL_e_3P0 == 3
-- P0 − ∞ is 2-torsion, not 0; 2P0 − 2∞ = (x)
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P0_minf LCL_e_P0_minf && ellOf LCL_e_P0_minf == 0
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_2P0_m2inf LCL_e_2P0_m2inf && ellOf LCL_e_2P0_m2inf == 1
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P1 LCL_e_P1 && ellOf LCL_e_P1 == 2
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_mix LCL_e_mix && ellOf LCL_e_mix == 4
-- (x) = 2·P0 − 2∞ on y² = x³ + x (the ramified place's order read from the non-terminating series)
#guard gPrin C_ell B_ell MC_ell Bi_ell MCi_ell S_ell ⟨[[2], [0]], [0]⟩ ⟨[[0], [0]], [2]⟩
  ⟨[pX, 0], [0, 0], [1, 0], [1, 0]⟩
-- (x) = P01 + P0m − ∞₊ − ∞₋ on y² = x⁶ + 1; 0 is reduced along ∞₊
#guard gPrin C_six B_six MC_six Bi_six MCi_six S_six ⟨[[1, 1]], [0, 0]⟩ ⟨[[0, 0]], [1, 1]⟩
  ⟨[pX, 0], [0], [1, 0], [1]⟩
#guard gRed C_six B_six MC_six Bi_six MCi_six S_six ⟨[[0, 0]], [0, 0]⟩ (true, 0, 0) LCL_s_red0
-- M-3's control: on y² = x⁶ + 1 one witness of the finite place (0, 1) passes as a place of
-- C.atInf = C too; D-S7 (v2) dispatches on A.1, so the place it names is on A's side
#guard gPlace C_six B_six pX PW_six_s01 && gPlace C_six.atInf Bi_six pX PW_six_s01

/-! ## G3b: forgeries (rule 9b; every witness rebuilt, L from the forged data's own bands) -/

-- a basis missing an element (dⱼ − 1), an extra element (dⱼ + 1), an element moved (Σ d kept)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_drop_M LCL_F_p_8inf_drop
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_extra_M LCL_F_p_8inf_extra
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_move_M LCL_F_p_8inf_move
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P2_drop_M LCL_F_c_P2_drop
-- v₀·π (not spanning at π), v₀/π (not in the ideal), v₀·π with d₀ − deg π (∞ kept consistent),
-- all vⱼ/π with d + deg π
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_M LCL_F_p_mix_timespi0
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_divpi0_M LCL_F_p_mix_divpi0
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_dadj_M LCL_F_p_mix_timespi0_dadj
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_P1_allpi1_dadj_M LCL_F_p_P1_allpi1_dadj
-- all vⱼ/π with d + deg π (the elements leave the ideal at π; ∞ consistent)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_allpi0_dadj_M LCL_F_p_mix_allpi0_dadj
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_fib0_m_allpi0_dadj_M LCL_F_p_fib0_m_allpi0_dadj
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P0_allpi0_dadj_M LCL_F_c_P0_allpi0_dadj
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_allpi1_dadj_M LCL_F_c_mix_allpi1_dadj
-- v₀·(x − 1), d₀ − 3, and the left inverse for the second fibre left out (so its K2 and K5 would
-- be skipped)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M
  { LCL_F_p_mix_timespi1_dadj with L := LCL_F_p_mix_timespi1_dadj.L.take 1 }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M LCL_F_p_mix_timespi1_dadj
-- v₀·(x − 2), d₀ − 1: a prime outside the support divides v₀; the infinite side stays consistent
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timesrho_M LCL_F_p_mix_timesrho
-- a non-reduced basis (v₀ += x^big v₁)
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_nonreduced_M LCL_F_c_mix_nonreduced
-- the certificate of D checked (with L rebuilt) for D + P
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_4inf_wrongD_M LCL_F_p_4inf_wrongD
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_2inf_wrongD_M LCL_F_c_2inf_wrongD
-- the honest certificate of D checked for another divisor (L not rebuilt)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_4inf
-- a perturbed left inverse; wrong shapes. `g = 1` for a divisor with a positive finite part: K4g is a
-- proof-route conjunct (D-S4 holds without it), guarded so the route's witness stays checked
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with Linf := (LCL_p_mix.Linf.modify 0 fun r => r.modify 0 (· + 1)) }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with L := LCL_p_mix.L.modify 0 fun M => M.modify 0 fun r => r.modify 0 (· + 1) }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with gexp := [0, 0] }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with d := [1, 0] }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0]], [0]⟩ LCL_p_P01
-- an empty left inverse
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with Linf := [] }
-- a zero column of N (the K4 relation fails)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with N := LCL_p_mix.N.map fun r => r.modify 0 fun _ => 0 }
-- δ one power too small (vⱼ's denominators not covered)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with dexp := LCL_p_mix.dexp.modify 0 (· - 1) }

/-! ## G4a: principal divisors (Picard curve: fibres [x: P01, P0w], [x − 1: P1]; ∞ rational, e = 3) -/

-- (x) = P01 + P0w − 3∞
def PC_x : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
-- (y − 1) = 4·P01 − 4∞; (y − 1)⁻¹ = (y² + y + 1)/x⁴
def PC_y1 : PCert := ⟨[-1, 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[4, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [4]⟩ PC_y1
-- ((y − 1)/x) = 3·P01 − P0w − ∞
def PC_y1x : PCert := ⟨[-1, 1, 0], [1, 0], [1, 1, 1], [3, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩ PC_y1x
-- wrong multiplicities (finite; infinite)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[2, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [2]⟩ PC_x
-- the wrong denominator (claims (y − 1)/x's divisor for y − 1)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩
  { PC_y1x with aexp := [0, 0] }
-- forgery: a = x − 2 has a zero off the listed fibres (over x = 2); every listed order is right
-- (0 at P01, P0w, P1; −3 at ∞), so only the inverse check refuses it
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩
  ⟨[ofList [-2, 1], 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩
-- an honest control: a nonzero constant has divisor 0
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 2], [5]], [-1]⟩ ⟨[[1, 2], [5]], [-1]⟩
  ⟨[2, 0, 0], [0, 0], [1/2, 0, 0], [0, 0]⟩
-- multiplicity lists shorter than the places: P0w (resp. ∞) dropped, so (x) = P01 + P0w (resp.
-- (x) = P01 + P0w with ∞ unlisted) would go unchecked there
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1], [0]], [0]⟩ ⟨[[0], [0]], [3]⟩ PC_x
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], []⟩ ⟨[[0, 0], [0]], []⟩ PC_x
-- an order beyond the precision: a = x³⁰ has order 30 at P01 and P0w (|ys| = 24); read as a lower
-- bound it would be "24"
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[24, 24], [0]], [0]⟩ ⟨[[0, 0], [0]], [90]⟩
  ⟨[pX ^ 30, 0, 0], [0, 0], [1, 0, 0], [30, 0]⟩
-- forgery: a = 0 (with any claimed inverse)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [0]⟩
  ⟨[0, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩

/-! ## G4b: reduced representatives -/

-- along A = ∞ (pic): 0 and P01 are reduced; P01 + P0w is not (ℓ(P01 + P0w − ∞) = ℓ(2∞) = 1)
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_redP01
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_notred
-- not effective (−P01; its L(D − A) = 0 certificate is honest)
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[-1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_neg
-- along A = c0 on the cusp (genus 0): 0 is reduced, c1p is not
#guard gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_negP0
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_redP1p
-- not effective at infinity (cusp, along c0: −∞; its L(D − A) = 0 certificate is honest)
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [-1]⟩ (false, 0, 0) LCL_c_neginf
-- a false claim with a certificate for another divisor (P01 + P0w is not reduced; L(−∞)'s certificate)
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
-- A out of range
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 1) LCL_p_red0

/-! ## Path test (G1 → G2 → G3 → G4 on the Picard curve): `4·P01 ~ 4∞` (via `(y − 1)⁻¹`), and `0` is
maximally reduced along `∞`: the class of `4·P01 − 4∞` in `Pic⁰` is `0`, represented by `0 + 4∞`. -/

def PC_y1inv : PCert := ⟨[1, 1, 1], [4, 0], [-1, 1, 0], [0, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [4]⟩ ⟨[[4, 0], [0]], [0]⟩ PC_y1inv
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0

/-! ## The statement-level control for D-S8's effectivity (`IsReducedAlong`'s `0 ≤ D`), machine-checked
pieces: on the cusp along `A = c0`, `D₂ = c1p − c0` has `L(D₂ − A) = 0` and `D₂ = 0 + (a)` with
`a = (y − x²)/(x·…)` given by coordinates, so `D₁ = 0` and `D₂` (both with `r = 0`) are equivalent and
distinct; only `D₂ ≥ 0` fails. -/

def PC_c0 : PCert := ⟨[pX, -1], [1, 0, 0], [pX, 1], [0, 1, 0]⟩
#guard gPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[-1], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 0], [0]], [0]⟩ PC_c0
#guard LCL_c_c1p_m2c0.d.all (· < 0)

/-! ## The statement-level control for D-S8's `hA` (machine-checked pieces): on the cusp (genus 0),
the degree-4 place `A = c2`: `D₁ = c1p` and `D₂ = c1m` are effective, `L(Dᵢ − A) = 0`, and
`D₁ = D₂ + (a)` with `a = (y − x)/(y + x)`, yet `D₁ ≠ D₂`. Only `A`'s rationality fails. -/

def PC_c : PCert := ⟨[ofList [1, 1], -2], [0, 1, 0], [ofList [1, 1], 2], [0, 1, 0]⟩
#guard gPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 1], [0]], [0]⟩ PC_c
#guard (LCL_c_c1p_c2.d.all (· < 0)) && (LCL_c_c1m_c2.d.all (· < 0))
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 2, 0) LCL_c_c1p_c2
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 1], [0]], [0]⟩ (false, 2, 0) LCL_c_c1m_c2

end Risch.GC.K0T29

/-! # v2: the review's forgeries and controls (`~/scratch/review-adr29/lean/Forge29.lean` and
`Extra29.lean`, verbatim; permanent tests, review M-1, M-2, M-3) -/

/-! # Review of ADR 0029 draft v1: forgeries for the "required" and "equivalent" survivors
(the reviewer's; appended to Appendices A and B). Each forged input is refused by the draft as
committed, and is refused by exactly one conjunct, named on each block. Every witness is the
forger's: supports and place witnesses (checked by G2's own `checkFibre`), multiplicities, `LCert`
or `PCert`. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly

/-! ## S1 (`checkMax`): reachable. The power basis `{1, y}` of the cusp spans `ℚ[x, y]`, which is not
maximal at `x = 0`. With no finite fibre listed, `B` is read only at infinity, and the certificate
`v = (1, y)`, `d = (0, −1)` claims `L(∞) = span{1}`. But `y/x` has no finite pole and `ord_∞ = −1`,
so `ℓ(∞) = 2` (the honest certificate below, on G1's maximal basis `{1, y/x}`). -/

def S_cusp_noF : WSupp := ⟨[], FWi_cusp⟩
def LC_c_inf1 : LCert := ⟨[[1, 0], [0, 1]], [0, 0], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_c_inf1 &&
  ellOf LC_c_inf1 == 2
def LC_F_c_inf1_powB : LCert :=
  ⟨[[1, 0], [0, 1]], [0, -1], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard ellOf LC_F_c_inf1_powB == 1
#guard !gMax C_cusp (powB 2) MC_cusp
#guard !gL C_cusp (powB 2) MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_F_c_inf1_powB

/-! ## B1 (the denominator's order exact): reachable. On the cusp at `c0` (`T = 28`), the honest
certificate of `L(10·c0)` (`v = (1/x⁵, (y/x)/x⁵)`, `d = (5, 4)`, `ℓ = 11`), with `N` and `δ` padded
by `x¹⁰` (the same elements: `δ = x¹⁵` has order 30 at `c0`), claimed for `8·c0` (`ℓ = 9`). A saturated
`sord` reads `δ`'s order as 28, so the band start is `22` instead of `24`: K2 and K5 then examine
the bands of `L(10·c0)`, and `1/x⁵` (order −10) is certified to lie in `L(8·c0)`. -/

def S_cusp_c0 : WSupp := ⟨[FW_cusp0], FWi_cusp⟩
def LC_c_10c0 : LCert := ⟨[[1, 0], [0, 1]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [5], [0], [5],
  [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[10]], [0]⟩ LC_c_10c0 &&
  ellOf LC_c_10c0 == 11
def LC_F_c_8c0_pad : LCert := ⟨[[pX ^ 10, 0], [0, pX ^ 10]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [15],
  [0], [4], [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard (finBand C_cusp B_cusp (pX ^ 15) PW_cusp_c0 8 [pX ^ 10, 0]).1 == 22
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[8]], [0]⟩ LC_F_c_8c0_pad

/-! ## P5 (the infinite order exact): reachable. A shorter witness of the Picard curve's place at
infinity, `|ys| = 5` (`w = s² + s⁵Z`, Hensel at `s⁹`: `h(Z) = 3Z`), passes G2's `checkFibre`. The
numerator of `x` at infinity is `t³ = s⁹`, beyond the precision, so `sord` saturates at 5: read as
exact, `ord_∞ x = 5 − 3·4 = −7`, and `(x) = P01 + P0w − 7∞` is certified (truly `−3∞`). -/

def PW_pic_pinf5 : PlaceW :=
  { PW_pic_pinf with ys := PW_pic_pinf.ys.take 5, M := 9, z0 := 0, dinv := ofList [(1/3 : ℚ)] }
def FWi_pic5 : FibreW := ⟨FWi_pic.π, [PW_pic_pinf5], []⟩
def S_pic5 : WSupp := ⟨S_pic.fins, FWi_pic5⟩
#guard gFibre C_pic.atInf Bi_pic FWi_pic5 && gSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5
#guard ordInf C_pic B_pic 1 PW_pic_pinf5 PC_x.u == none && ordInf C_pic B_pic 1 PW_pic_pinf PC_x.u == some (-3)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [7]⟩ PC_x

/-! ## L8a (the length of `d`): not equivalent. `checkRed` and D-S5 read `d` with `List.all`, not
through `getD`. The honest `L(0)` certificate of the cusp with its columns swapped (`v = (y/x, 1)`,
`d = (−1, 0)`), then `d` truncated to `[−1]`: the check reads the missing `d₁` as `0` (as `basisL`
does), so `1 ∈ L(0)` is in the certified basis, while `d.all (· < 0)` holds. Without the length
conjunct, `checkRed` accepts "`∞` is maximally reduced along `∞`" (false: `L(∞ − ∞) = L(0) ∋ 1`). -/

def LC_c_zero_sw : LCert := ⟨[[0, 1], [1, 0]], [-1, 0], [[0, 1], [1, 0]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_c_zero_sw &&
  ellOf LC_c_zero_sw == 1
def LC_F_c_zero_trunc : LCert := { LC_c_zero_sw with d := [-1] }
#guard LC_F_c_zero_trunc.d.all (· < 0)
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_F_c_zero_trunc
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ (true, 0, 0) LC_F_c_zero_trunc

/-! ## D-S7: one witness, two places. On `y² = x⁶ + 1` the curve at infinity is the curve itself, so
a witness of the finite place `(0, 1)` is also a valid witness of `C.atInf`'s place `(t, w) = (0, 1)`,
i.e. `∞₊`. D-S7 matches on `p`, not on `A.1`, so its `∃ p` may be `.inr ∞₊` when `A` names `(0, 1)`. -/

def C6 : Curve := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, -1], 0]⟩
def PW6 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], M := 8, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }
#guard C6.atInf.n == C6.n && C6.atInf.low == C6.low
#guard gPlace C6 (powB 2) pX PW6 && gPlace C6.atInf (powB 2) pX PW6

end Risch.GC.K0T29

/-! # Reviewer's extra control (appended after Forge29.lean): the "precision too short" degenerate
row machine-checked. With the short infinite witness of the Picard curve (`|ys| = 5`), the honest
relation `(x) = P01 + P0w − 3∞` is refused (sound, not complete), as the ADR's row argues. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W
open CompPoly

#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x

end Risch.GC.K0T29

/-! # Amendment 1 (stage G4c): honest-input controls for D-S11 and D-S12 (2026-11-15)

D-S11 applies to the cusp: its basis passes `checkMax`, its fibre over `x = 0` passes `checkFibre`
and has a place of residue degree 1. D-S12 applies too: the basis at infinity passes `checkMaxAt` on
`C.atInf`, and the fibre at infinity (over `t = 0`, `π = pX`) passes `checkFibre` with a place of
residue degree 1. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

#guard gMax C_cusp B_cusp MC_cusp && gFibre C_cusp B_cusp FW_cusp0 &&
  FW_cusp0.places.any (fun w => w.μ.natDegree == 1)
#guard gMaxAt C_cusp.atInf Bi_cusp MCi_cusp && FWi_cusp.π == pX &&
  gFibre C_cusp.atInf Bi_cusp FWi_cusp && FWi_cusp.places.any (fun w => w.μ.natDegree == 1)

end Risch.GC.K0T29


/-! ## Part 2b: the divisor layer over a number field (`ℚ(i)`): ADR 0029's honest certificates on
the cusp and the Picard curve, base-changed (all their fibre and residue polynomials stay irreducible
over `ℚ(i)`), and two of the review's forgeries -/

namespace Risch.GC.K0T29
open CompPoly Risch.GC.K0T Risch.NumField Risch.AlgC
open Risch.GC.K (checkSuppK checkLK checkPrinK checkRedK WSuppK)

section BC29
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
def bcS (s : GC.WSupp) : WSuppK (NF P) Unit := ⟨s.fins.map (bcF P), bcF P s.inf⟩
def bcLC (lc : GC.LCert) : LCert (NF P) :=
  ⟨bcLL P lc.N, lc.d, bcLL P lc.S, lc.dexp, lc.hexp, lc.gexp,
   lc.L.map (·.map (·.map (Rat.castHom (NF P)))), lc.Linf.map (·.map (Rat.castHom (NF P)))⟩
def bcPC (pc : GC.PCert) : PCert (NF P) := ⟨bcL P pc.u, pc.aexp, bcL P pc.u', pc.aexp'⟩
def kL (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (lc : GC.LCert) : Bool :=
  checkLK (F2.irrCertNF P) (bcC P C) (bcB P B) (bcMC P mc) (bcB P Bi)
    (bcMC P mci) (bcS P s) m (bcLC P lc)
def kPrin (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) : Bool :=
  checkPrinK (F2.irrCertNF P) (bcC P C) (bcB P B) (bcMC P mc) (bcB P Bi)
    (bcMC P mci) (bcS P s) mD mE (bcPC P pc)
end BC29

#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P0 LCL_c_P0
#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_mix LCL_c_mix
#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[10]], [0]⟩ LC_c_10c0
#guard kPrin Pi C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
-- forgeries refused over ℚ(i) too
#guard !kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[8]], [0]⟩ LC_F_c_8c0_pad
#guard !kPrin Pi C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [7]⟩ PC_x
-- generic atInf at ℚ and over ℚ(i) (`recip`'s padding: the quartic's constant term)
#guard (C_cusp).atInf.low == (C_cusp.atInf).low
#guard (bcC Pi Risch.GC.K0T.C_quart).atInf.low ==
  bcL Pi (ofList [1, 0, 0, 0, -1] :: [0, 0, 0])

end Risch.GC.K0T29
