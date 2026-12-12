import Risch.AlgC.M4.P8.RbBranchP

/-!
# ADR 0062 P8: the R-B path with non-rational residues, torsion and non-torsion (`rbFactorP`'s `prinOfP` exits)

- **`y dx/x` on `x³ + y³ = 8`** (integral, `N = 3`). The residues at `x = 0` are `y = 2, 2ω, 2ω²`; the two non-rational
  places are flexes, so their difference is 3-torsion: `ordRedP` finds `N = 3` and `prinOfP` the function.
- **`y dx/(x − 1)` on `x³ + y³ = 9`** (notElementary through `rbFactorP`'s `prinOfP = none`). The residues at `x = 1`
  are `y = 2, 2ω, 2ω²`; `(1, 2)` has infinite order on `x³ + y³ = 9` (its rational torsion is trivial, a standard
  fact not checked against a source here), and so has `(1, 2ω) − (1, 2ω²)`. Its reduction
  at `p = 7` has order `1`, but the divisor is not principal over `K`: `notPrin`, so `notElementary`.

The companion file `Adr62P8Rb.lean` has the `N = 1` example, the remainder exit and the degree test.
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P8 Risch.AlgC.M4.P7 Risch.NumField

namespace Risch.AlgC.M4.P8.RbTorsTests

def kindOf {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ### `y dx/x` on `x³ + y³ = 8`: the flexes, `N = 3` -/

def C8 : Curve := ⟨3, [pXK ^ 3 - 8, 0, 0]⟩
def inpG : AlgInput := ⟨C8, [0, 1], pXK⟩
theorem hCG : ClassP inpG.C := (classPB_iff _).1 (by decide +kernel)

#guard !P4.resZeroP inpG && !P4.resRatP inpG
#guard (resFactorsP inpG).map (·.val) == [#[-2, 1], #[4, 2, 1], #[0, 1]]
#guard let o := rbAtP inpG hCG 1
  o.NOf == 3 && o.mOf == 1 && o.gsOf == [2, 1] && !o.isNotPrin && !o.isNoOrder
-- `integral` with one block over `μ² + 2μ + 4 = 0`, coefficients `(2 + μ)/3` and `0`
#guard match integrateM4 inpG with
  | .integral a => a.blocks.map (·.1.val) == [#[4, 2, 1]] &&
      a.blocks.map (fun b => b.2.map (·.1.val)) == [[#[2/3, 1/3], #[]]]
  | _ => false

/-! ### `y dx/(x − 1)` on `x³ + y³ = 9`: not principal over `K` -/

def C9 : Curve := ⟨3, [pXK ^ 3 - 9, 0, 0]⟩
def inpF : AlgInput := ⟨C9, [0, 1], pXK - 1⟩
theorem hCF : ClassP inpF.C := (classPB_iff _).1 (by decide +kernel)

#guard !P4.resZeroP inpF && !P4.resRatP inpF
#guard (resFactorsP inpF).map (·.val) == [#[1, 1, 1], #[-1, 1], #[-2, 1], #[4, 2, 1], #[0, 1]]
-- both quadratic factors: the reduction has an order (`1`), the divisor is not principal; the linear ones `ok`
#guard ((List.range 5).map fun i => (rbAtP inpF hCF i).isNotPrin) == [true, false, false, true, false]
#guard kindOf (integrateM4 inpF) == "notElementary"

end Risch.AlgC.M4.P8.RbTorsTests
