import Risch.AlgC.M4.P7.RunM41

/-!
# ADR 0062 P7: the two branches of `ratBranchP` not reached on the Fermat cubic (the lead, after P7's merge)

**`x³ + y³ = 3`: the extension branch's prime (`primeExtP`).** The curve has no affine rational point. With
`X = 12A/(x + y)`, `Y = 36A(x − y)/(x + y)` it is `Y² = X³ − 432·9`, and PARI/GP's `ellrank` gives rank `0` and
`elltors` torsion `1` (`~/scratch/adr62/p7/curves.gp`), so its only rational point is `[1 : −1 : 0]` at infinity.
`basePtP` finds nothing (`3 − x³` is not a rational cube for `x = 0, ±1, ±2`); `xAP` takes `x_A = 0` with the irreducible
factor `Y³ − 3`, so `primeRatP` is `Rp p` for `primeExtP`'s prime over `ℚ(∛3)`. On `∫ (x + y)′/(x + y) dx` the answer
is `integral` with one log block.

**`x³ + y³ = 7`: a non-torsion residue divisor (`prinOfP = none`).** PARI/GP gives rank `1`, torsion `1`; `(2, −1)`
maps to `(84, 756)`, of height `0.298`, and `n·(84, 756) ≠ O` for `n ≤ 12`. So `(2, −1) − ∞₀` (`∞₀ = [1 : −1 : 0]`, the
origin) is not torsion. The integrand is the third-kind differential `(Y + 756)/(2Y(X − 84)) dX` pulled back
(`~/scratch/adr62/p7/third_kind.py`, checked numerically on the curve): residue `1` at `(2, −1)`, `−1` at `∞₀`, `0`
elsewhere. `ordRedP` finds `N` (every divisor is torsion mod `p`), `prinOfP` finds no function for `N·D`, and the answer
is `notElementary` (Trager's step: an elementary integral would make `D` torsion).
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P7

namespace Risch.AlgC.M4.P7.RunExtTests

def kindOf {inp : AlgInput} : Risch.AlgC.M2.AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ### `x³ + y³ = 3` -/

def C33 : Curve := ⟨3, [pXK ^ 3 - 3, 0, 0]⟩
def ldA3 : Risch.GCInt.BElt := ldP C33 [pXK, 1, 0] 1
def inp3 : AlgInput := ⟨C33, ldA3.c, ldA3.d⟩

#guard classPB inp3.C && !P4.resZeroP inp3 && P4.resRatP inp3
#guard (basePtP inp3.C).isNone
theorem hC3 : ClassP inp3.C := (classPB_iff _).1 (by decide +kernel)
-- the extension branch: `x_A = 0`, factor `Y³ − 3`
#guard xAPx inp3.C hC3 == 0
#guard baseFactorP inp3.C (xAPx inp3.C hC3) == pXK ^ 3 - 3
#guard (primeRatP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp3 hC3).p == 5
#guard kindOf (integrateM41 inp3) == "integral 1"

/-! ### `x³ + y³ = 7` -/

def C37 : Curve := ⟨3, [pXK ^ 3 - 7, 0, 0]⟩
def inp7 : AlgInput := ⟨C37, [pXK ^ 3 - 7, -pXK ^ 2 + 5 * pXK - 7, pXK - 1], 3 * (pXK - 2) * (pXK ^ 3 - 7)⟩

#guard classPB inp7.C && !P4.resZeroP inp7 && P4.resRatP inp7
#guard basePtP inp7.C == some (-1, 2)
def rd7 := resDivP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp7 0
-- the divisor `(2, −1) − ∞₀`: over `π = x − 2`, multiplicity `1` at the rational place; `−1` at `∞₀`
#guard rd7.1 == 1 && rd7.2.2.fin == [[1, 0], [0]] && rd7.2.2.inf == [-1, 0]
#guard rd7.2.1.fins.map (·.π) == [pXK - 2, pXK ^ 3 - 7]
#guard !degGateP rd7
theorem hC7 : ClassP inp7.C := (classPB_iff _).1 (by decide +kernel)
def R7 := primeRatP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp7 hC7
def m7 := M2.divMults (M2.scaleOf rd7.2.2) rd7.2.2
def N7 : Option ℕ := Risch.AlgC.M4.P6.ordRedP R7 inp7.C rd7.2.1 m7 (Risch.AlgC.M4.P6.ordFuelP R7.p inp7.C.n)
#guard N7.isSome
-- `prinOfP` finds no function for `N·D` on the support at `precNP`
#guard (Risch.AlgC.M4.P6.prinOfP inp7.C
  (Risch.AlgC.M4.P6.supportP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp7
    (precNP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp7 (M1.Mults.smul ((N7.getD 0 : ℕ) : ℤ) m7)))
  (M1.Mults.smul ((N7.getD 0 : ℕ) : ℤ) m7)).isNone
#guard kindOf (integrateM41 inp7) == "notElementary"

end Risch.AlgC.M4.P7.RunExtTests
