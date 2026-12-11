import Risch.AlgC.M4.P7.PrimeCofP
import Risch.AlgC.M4.P6.SupportP
import Risch.K0.CompatPl
import Risch.K0.G5Compat

/-!
# ADR 0062 P7 (C): `primeTestsP` sanity tests and negative controls (§2.28.16, §2.28.19)

The cubic `F = y³ − x³ − 1` over `ℚ`, the base point `A = (0, 1)` (`F_y(A) = 3`), and the support computed by
`fibreQP` over `x = 0` (two unramified places, of degrees 1 and 2) and `x = −1` (`e = 3`: `F_y = 0`, `F_x ≠ 0` there) and at infinity.

Honest controls: the tests pass at `p = 5, 7, 11, 13`, the ramified fibre included, and the service search over
`degOnePrimeQ` finds `p = 5`. They fail at `p = 2` (`p ≠ 2`) and `p = 3` (`p ≥ n + 2`; `F_y(A) = 3`).

Negative controls (rule 9b; each must be rejected):
1. the cusp `y³ = x²` has no smoothness certificate (`goodTestP`);
2. a forged `e = 2` at a finite witness;
3. a forged `e = 2` at infinity;
4. a forged point `y₀ + 1` (off the curve);
5. `F_y(A)` not a unit (`p = 3`);
6. `sepTestK` on a square;
7. a degenerate witness `μ = 0`;
8. the ramified witness relabelled `e = 1` (needs `F̄_y ≠ 0`).
-/

open Risch.GC Risch.GC.K Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 CompPoly

namespace Adr62P7PrimeP

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
/-- `y³ − x³ − 1`. -/
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
/-- The cusp `y³ − x²`. -/
def Cs : Curve ℚ := ⟨3, [oz [0, 0, -1], 0, 0]⟩
abbrev S := Risch.GC.K.irrQZ
abbrev Wt := Risch.GC.IrrCert × Option Risch.NumField.ZCert
/-- Fibres `x = 0` and `x = −1`, and infinity. -/
def sX : WSuppK ℚ Wt := ⟨[fibreQP S CF (oz [0, 1]) 6, fibreQP S CF (oz [1, 1]) 6], fibreQP S CF.atInf pX 6⟩
def R (p : ℕ) : DegOnePrime ℚ := Risch.K0.G5C.Rp p

-- the ramified fibre is there
#guard (sX.fins.map fun fw => fw.places.map (·.e)) == [[1, 1], [3]]

-- honest
#guard ([2, 3, 5, 7, 11, 13].map fun p => primeTestsP (R p) CF sX 0 1) == [false, false, true, true, true, true]
#guard ((List.range 30).find? fun B => primeTestsP (degOnePrimeQ.find B 1) CF sX 0 1).map
  (fun B => (degOnePrimeQ.find B 1).p) == some 5

def mapPl (f : PlaceWK ℚ Wt → PlaceWK ℚ Wt) (s : WSuppK ℚ Wt) : WSuppK ℚ Wt :=
  ⟨s.fins.map fun fw => { fw with places := fw.places.map f }, s.inf⟩

-- 1
#guard !goodTestP (R 7) Cs
-- 2
#guard !finRowsP (R 7) CF (mapPl (fun w => { w with e := 2 }) sX)
-- 3
#guard !infRowsP (R 7) CF ⟨sX.fins, { sX.inf with places := sX.inf.places.map fun w => { w with e := 2 } }⟩
-- 4
#guard !finRowsP (R 7) CF (mapPl (fun w => { w with ys := (lget w.ys 0 + 1) :: w.ys.drop 1 }) sX)
-- 5
#guard !baseTestP (R 3) CF 0 1 && baseTestP (R 7) CF 0 1
-- 6
#guard !sepTestK (R 7) (oz [1, 2, 1]) && sepTestK (R 7) (oz [1, 0, 1])
-- 7
#guard !finRowsP (R 7) CF (mapPl (fun w => { w with μ := 0 }) sX)
-- 8
#guard !finRowsP (R 7) CF (mapPl (fun w => if w.e = 3 then { w with e := 1 } else w) sX)
#guard finRowsP (R 7) CF sX && infRowsP (R 7) CF sX

end Adr62P7PrimeP
