import Risch.AlgC.M4.P8.RbBranchP

/-!
# ADR 0062 P8: the R-B path with non-rational residues (`rbFactorP`, `rbBranchP`, `integrateM4`) end to end

Every exit of `rbFactorP` and `rbBranchP` that runs in test time, on real class P inputs:
- **`dx/(x² − 2)` on `x³ + y³ = 7`** (integral, `N = 1`). The residues `±1/(2√2)` form the factor `z² − 1/8`; its
  divisor is `div((x − √2)/(x + √2))`, so `ordRedP` finds `N = 1` (at `p = 17`) and `prinOfP` finds the function. One
  log block over `μ² = 1/8`.
- **The same plus `dx/y²`** (notElementary through `rbBranchP`'s remainder): the residues are unchanged, and the
  remainder `dx/y²` is of the first kind (P5's tests).
- **Torsion and non-torsion** (`y dx/x` on `x³ + y³ = 8`, `y dx/(x − 1)` on `x³ + y³ = 9`): `Adr62P8RbTors.lean`.
- **The degree test, forced** (§2.28.25), as in P7's tests: on the computed support with one multiplicity at infinity
  raised, `degWK ≠ 0`.

The kept example `(x² − x + 1)/(3x − 6)` on `x³ + y³ = 7` is not here: its order is 21 and its precision 360
(§2.29.19).
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P8 Risch.AlgC.M4.P7 Risch.NumField

namespace Risch.AlgC.M4.P8.RbTests

def kindOf {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ### `dx/(x² − 2)` on `x³ + y³ = 7` -/

def C7 : Curve := ⟨3, [pXK ^ 3 - 7, 0, 0]⟩
def inpR : AlgInput := ⟨C7, [1, 0, 0], pXK ^ 2 - 2⟩
theorem hCR : ClassP inpR.C := (classPB_iff _).1 (by decide +kernel)

-- routing: not residue-free, residues not all rational, so `rbBranchP`
#guard classPB inpR.C && inpR.den != 0 && !P4.resZeroP inpR && !P4.resRatP inpR
#guard (resFactorsP inpR).map (·.val) == [#[-1/8, 0, 1], #[0, 1]]
-- the quadratic factor: `m = 1`, `N = 1`, scales `[1, 1]`, two functions; each value computed once
#guard let o := rbAtP inpR hCR 0; o.NOf == 1 && o.mOf == 1 && o.gsOf == [1, 1] && o.usOf.length == 2
-- the linear factor `z` (residue 0): an empty `ok`
#guard let o := rbAtP inpR hCR 1; o.NOf == 1 && o.usOf.isEmpty
-- `integral` with one block over `μ² = 1/8`, coefficients `0` and `μ/2`
#guard match integrateM4 inpR with
  | .integral a => a.blocks.map (·.1.val) == [#[-1/8, 0, 1]] &&
      a.blocks.map (fun b => b.2.map (·.1.val)) == [[#[], #[0, 1/2]]]
  | _ => false

/-! ### `dx/(x² − 2) + dx/y²`: the remainder has no elementary integral -/

def gR2 : Risch.GCInt.BElt := Risch.GCInt.bsub 3 ⟨[1, 0, 0], pXK ^ 2 - 2⟩ ⟨[0, 1, 0], 7 - pXK ^ 3⟩ (-1)
def inpR2 : AlgInput := ⟨C7, gR2.c, gR2.d⟩

#guard !P4.resZeroP inpR2 && !P4.resRatP inpR2
#guard resFactorsP inpR2 == resFactorsP inpR
#guard kindOf (integrateM4 inpR2) == "notElementary"

/-! ### The degree test, forced (§2.28.25) -/

def degR : Option (List ℤ × List ℤ) :=
  if h : 2 ≤ ((resFactorsP inpR).getD 0 0).natDegree ∧
      checkIrrZ ((resFactorsP inpR).getD 0 0) (zcertOf ((resFactorsP inpR).getD 0 0)) = true then
    haveI := factResFieldP inpR 0 h.1 h.2
    let r := resDivPK Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inpR 0 0
    let ds := r.2.2.map fun Δ => divMults (scaleOf Δ) Δ
    -- the honest degrees, and the same with the first multiplicity at infinity raised by one
    some (ds.map (degWK r.2.1), ds.map fun m => degWK r.2.1 ⟨m.fin, (m.inf.headD 0 + 1) :: m.inf.tail⟩)
  else none

#guard degR.map (·.1) == some [0, 0]
#guard degR.map (fun d => d.2.all (· != 0)) == some true

end Risch.AlgC.M4.P8.RbTests
