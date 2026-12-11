import Risch.AlgC.M4.P7.RunM41

/-!
# ADR 0062 P7: the partial-gate run `integrateM41` end to end, and the degree test (§2.28.25)

On the Fermat cubic `y³ + x³ − 1` (class P):
- **`∫ (x + y)′/(x + y) dx`**, built as `ldP`'s `a′/a` for `a = x + y`. Its residues are rational and not all zero.
  The residue divisor lies at infinity (multiplicities `2, −1` on places of degree `1, 2`); `degGateP` is `false`
  (degree `0`, the residue theorem). The prime is `5` at `basePtP`'s `(0, 1)`, `ordRedP` finds `N = 1`, and the
  answer is `integral` with one log block over `μ = x` with coefficient `1`.
- **`g + dx/y²`** (`dx/y² = y dx/(1 − x³)`, of the first kind): the same residues, and `ratTailP`'s remainder `dx/y²`
  has no elementary integral (P5's tests), so the answer is `notElementary`.
- **The degree test, forced** (the lead, §2.28.25): the same support with the multiplicities at infinity changed to
  `3, −1` (degree `1`) makes `degGateP` `true`. `degGateP` is `ratBranchP`'s first test; a mutant that removes it is
  in the mutation spec.
- **Routing:** a residue-free class P input takes P5's branch, a non-class-P input milestone 3's.
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P7

namespace Risch.AlgC.M4.P7.RunTests

def C3 : Curve := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩

def kindOf {inp : AlgInput} : Risch.AlgC.M2.AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ### `∫ (x + y)′/(x + y) dx` -/

def ldA : Risch.GCInt.BElt := ldP C3 [pX, 1, 0] 1
def inpA : AlgInput := ⟨C3, ldA.c, ldA.d⟩

#guard classPB inpA.C && inpA.den != 0
#guard !P4.resZeroP inpA
#guard P4.resRatP inpA

def rdA := resDivP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inpA 0
#guard rdA.2.2.inf == [2, -1]
#guard rdA.2.2.fin.all (·.all (· == 0))
-- the honest control: degree `0` (the residue theorem), the test does not fire
#guard !degGateP rdA
#guard basePtP inpA.C == some (0, 1)

#guard kindOf (integrateM41 inpA) == "integral 1"
-- the log block: `μ = x`, coefficient `1`
#guard match integrateM41 inpA with
  | .integral a => a.blocks.map (fun b => (b.1, b.2.map (·.1))) == [(pX, [pC 1])]
  | _ => false

/-! ### `(1/3)·(y − 1)′/(y − 1)`: `m = 3`, so `c = g/(m·N) = 1/3` -/

def e1 : Risch.GCInt.BElt := ldP C3 [-1, 1, 0] 1
def inpD : AlgInput := ⟨C3, e1.c, 3 * e1.d⟩
def rdD := resDivP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inpD 0
#guard rdD.1 == 3 && M2.scaleOf rdD.2.2 == 1
#guard match integrateM41 inpD with
  | .integral a => a.blocks.length == 1 && a.blocks.all (fun b => b.1 == pX && b.2.map (·.1) == [pC (1 / 3)])
  | _ => false

/-! ### The degree test, forced -/

def rdForced : ℕ × Risch.GC.K.WSuppK ℚ (IrrCert × Option Risch.NumField.ZCert) × Mults :=
  (rdA.1, rdA.2.1, ⟨rdA.2.2.fin, [3, -1]⟩)
#guard M2.degWK rdForced.2.1 (M2.divMults (M2.scaleOf rdForced.2.2) rdForced.2.2) == 1
#guard degGateP rdForced

/-! ### `g + dx/y²`: the remainder has no elementary integral -/

def gB : Risch.GCInt.BElt := Risch.GCInt.bsub 3 ldA ⟨[0, 1, 0], 1 - pXK ^ 3⟩ (-1)
def inpB : AlgInput := ⟨C3, gB.c, gB.d⟩

#guard classPB inpB.C && inpB.den != 0
#guard !P4.resZeroP inpB
#guard P4.resRatP inpB
#guard kindOf (integrateM41 inpB) == "notElementary"

/-! ### Routing -/

-- residue-free: `(xy)′` (P5's test) takes P5's branch, as in `integrateM40`
def iXY : AlgInput := ⟨C3, [0, 2 * pXK ^ 3 - 1], pXK ^ 3 - 1⟩
#guard P4.resZeroP iXY
#guard kindOf (integrateM41 iXY) == kindOf (P5.integrateM40 iXY)

-- not class P (`n = 2`): milestone 3's run, unchanged
def iN2 : AlgInput := ⟨⟨2, [-pXK, 0]⟩, [1], pXK⟩
#guard !classPB iN2.C
#guard kindOf (integrateM41 iN2) == kindOf (Risch.AlgC.M3.integrateM3 iN2)

end Risch.AlgC.M4.P7.RunTests
