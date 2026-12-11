import Risch.AlgC.M4.P7.RunM41

/-!
# ADR 0062 P7: `integrateM41` with a torsion order `N = 3`

On the Fermat cubic `y³ + x³ − 1`, `div((y − 1)/(x + y)) = 3·(0, 1) − 3·∞₀`, so `(0, 1) − ∞₀` is `3`-torsion and
not principal (genus `1`). The integrand `(1/3)·((y − 1)/(x + y))′/((y − 1)/(x + y))` has residue divisor
`(0, 1) − ∞₀` (multiplicities `1` and `−1`, `m = g = 1`); `ordRedP` finds `N = 3`, and the answer is `integral` with
one log block of coefficient `c = g/(m·N) = 1/3`. This pins `c`'s `N` (on `N = 1` inputs `g/m` and `g/(m·N)` agree).
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P7

namespace Risch.AlgC.M4.P7.RunTorsTests

def C3 : Curve := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩
def e1 : Risch.GCInt.BElt := ldP C3 [-1, 1, 0] 1
def e2 : Risch.GCInt.BElt := ldP C3 [pX, 1, 0] 1
def d13 : Risch.GCInt.BElt := Risch.GCInt.bsub 3 e1 e2 1
def inpC : AlgInput := ⟨C3, d13.c, 3 * d13.d⟩

#guard classPB inpC.C && !P4.resZeroP inpC && P4.resRatP inpC

def rdC := resDivP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inpC 0
#guard rdC.1 == 1 && rdC.2.2.fin == [[1, 0], [0], [0]] && rdC.2.2.inf == [-1, 0]
#guard !degGateP rdC

-- `m = 1` and `g = 1` (above), so the coefficient `1/3 = g/(m·N)` pins `N = 3`
#guard match integrateM41 inpC with
  | .integral a => a.blocks.length == 1 && a.blocks.all (fun b => b.1 == pX && b.2.map (·.1) == [pC (1 / 3)])
  | _ => false

end Risch.AlgC.M4.P7.RunTorsTests
