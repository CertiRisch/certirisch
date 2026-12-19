import Tool.Prod.HypB

/-!
# Known debt 2026-12-19-chebyshev-pell: Mazur's cap on the `hypB` producer's Pell search

On a quartic `P` with rational points at infinity, a Pell unit's degree is the order of `∞₊ − ∞₋`, at most 12 by
Mazur's theorem, so `pell` stops once a convergent's degree passes 12. Checks:
- units of degree 7, 9, 10 and 12 are still found: quartics built from Kubert's Tate normal forms at `s = 2`, whose
  points at infinity differ by a rational point of order 7, 9, 10, 12 (`~/scratch/pellcap/construct.py`);
- Chebyshev's radicand `x⁴ + 10x² − 96x − 71` still gives its degree-8 unit;
- the radicand with `−72`, which has no unit, now gives no offer at once (it ran past every time limit before).

**Negative control** (rule 9): a cap of 11 misses the degree-12 unit, so the degree-12 case tests the cap's bound.
-/

namespace Risch.Tool.TestPellCap

open Risch Risch.Tool.Prod Risch.Route CompPoly CPolynomial

def quartic (b c d : ℚ) : Lvl 0 := ofP (X ^ 4 + C b * X ^ 2 + C c * X + C d)

def unitDeg (P : Lvl 0) (cap : ℕ := 12) : Option ℕ := (pell P (cap := cap)).map (·.1.natDegree)

#guard unitDeg (quartic (15/2) 16 (97/16)) == some 7
#guard unitDeg (quartic (39/2) 48 (369/16)) == some 9
#guard unitDeg (quartic (71/2) 96 (1201/16)) == some 10
#guard unitDeg (quartic (-1009/2) 840 (1307041/16)) == some 12
#guard unitDeg (quartic 10 (-96) (-71)) == some 8
#guard unitDeg (quartic 10 (-96) (-72)) == none
#guard unitDeg (quartic 10 (-96) (-70)) == none
-- control: one below Mazur's bound misses the order-12 unit
#guard unitDeg (quartic (-1009/2) 840 (1307041/16)) (cap := 11) == none

end Risch.Tool.TestPellCap
