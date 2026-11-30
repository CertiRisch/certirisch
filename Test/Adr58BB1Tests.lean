import Risch.AlgC.M2.RB.Sanity
import Risch.AlgC.M2.RunA

/-! # ADR 0058 part B, stage B1: the guards of part B v3's Appendix B on the built definitions

Appendix B's guards that read only stage B1's definitions (`toR2`, `ratPart2`, `zPolyAElt`, `ratLd2`,
`solveRest2`, `addBlocks`), verbatim but for the import; the rest (`resFactors`, `ψ`, the R-B prime) come
with their stages. Then review 1's `RatPart.lean` guards (Appendix B's `RatPartB`). -/


namespace Risch.AlgC.M2.T58B
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
abbrev Tp : PQ := q [1, 0, 0, 1]
abbrev F2 : FactorDeliverable := Risch.AlgC.F2.factorSystemNF

/-! ## M-6: `toR2` on each constructor -/
def aM1 : AlgAntider := ⟨q [1, 0, 1], ⟨[], [1]⟩, [(pC 2, ⟨[[pX]], [1]⟩)]⟩
#guard match (toR2 (.integral aM1 : AlgResult inpSqrt2)) with
  | .integral a => a.blocks.length == 1 && (a.blocks.getD 0 default).1 == q [1, 0, 1] &&
      ((a.blocks.getD 0 default).2.map (·.1)) == [pC 2]
  | _ => false
#guard match (toR2 (.notElementary : AlgResult inpSqrt2)) with | .notElementary => true | _ => false
#guard match (toR2 (.refused .zeroDenominator : AlgResult inpSqrt2)) with
  | .refused .zeroDenominator => true | _ => false

/-! ## H-1: the rational part with irrational residues -/
-- `1/(x² − 2)` on `y² = x³ + 1`: the upper part is residue-free, `g₀` has residues `±√2/4`
#guard superM1 inpSqrt2.C
#guard isMonoZ (resPoly (upper (red inpSqrt2)))
#guard (ratCert (red inpSqrt2)).isNone
-- milestone 1 refuses it (the review's H-1) ...
#guard match integrateM1 inpSqrt2 with | .refused .outOfScope => true | _ => false
-- ... `ratPart2` gives the root-sum block over `ℚ(√2)` (`z² − 1/8`: residues `±1/(2√2)`) ...
#guard ((ratPart2 inpSqrt2).2.map (·.1)) == [pX, q [-1/8, 0, 1]]
#guard ((ratPart2 inpSqrt2).2.map (·.2.length)) == [0, 1]
#guard ((ratPart2 inpSqrt2).2.getD 1 default).2.map (·.1) == [pX]
-- review 2's M-4: the content. The root sum's argument is `x − 4z` (at `α = 1/(2√2)`, `4α = √2`)
#guard ((ratPart2 inpSqrt2).2.getD 1 default).2.map (fun cu => (cu.2.num, cu.2.den)) ==
  [([[q [0, -4], q [1]]], [q [1]])]
#guard ((ratPart2 inpSqrt2).2.getD 0 default).2.length == 0
-- `1/((x − 1)(x² − 2))`: a rational log and a root sum together (review 2's M-4): `v₀ = 0`, the
-- rational log `(−1, x − 1)`, and the block `z² − z + 1/8` with argument `x + 2 − 4z` (at
-- `α = (2 ± √2)/4` this is `x ∓ √2`)
def iL : AlgInput := ⟨sup 2 Tp, [q [1]], q [2, -2, -1, 1]⟩
#guard (ratCert (red iL)).isNone
#guard (ratPart2 iL).1 == (q [0], q [1])
#guard ((ratPart2 iL).2.map (·.1)) == [pX, q [1/8, -1, 1]]
#guard ((ratPart2 iL).2.getD 0 default).2.map (fun cu => (cu.1, cu.2.num, cu.2.den)) ==
  [(q [-1], [[q [-1], q [1]]], [q [1]])]
#guard ((ratPart2 iL).2.getD 1 default).2.map (fun cu => (cu.1, cu.2.num, cu.2.den)) ==
  [(pX, [[q [2, -4], q [1]]], [q [1]])]
#guard match solveRest2 iL (red iL) [] with
  | .integral a => (a.blocks.map (·.1)) == [pX, q [1/8, -1, 1]] | _ => false
-- ... and the branch answers `integral` (not refused)
#guard match solveRest2 inpSqrt2 (red inpSqrt2) [] with
  | .integral a => (a.blocks.map (·.1)) == [pX, q [-1/8, 0, 1]] | _ => false
-- the log-derivative part is `g₀` itself here (`v₀ = 0`)
#guard ratLd2 inpSqrt2 == (q [1], q [-2, 0, 1])
-- `v₀ ≠ 0`: `g₀ = 1/(x² − 2) + 1/x²`, `v₀ = −1/x`, the log-derivative part `1/(x² − 2)`
def iV : AlgInput := ⟨sup 2 Tp, [q [-2, 0, 2]], q [0, 0, -2, 0, 1]⟩
#guard (ratCert (red iV)).isNone
#guard (ratPart2 iV).1 == (q [-1], pX)
#guard ratLd2 iV == (q [1], q [-2, 0, 1])
-- the answer carries `v₀`: `(2x² − x⁴)/(x⁵ − 2x³) = −1/x`
#guard match solveRest2 iV (red iV) [] with
  | .integral a => a.v.den.length == 6 && (a.v.num.getD 0 []).length == 5 | _ => false
-- `zPolyAElt` clears `x`-denominators: `z/x + 1/(x + 1) = (x + (x + 1)·z)/(x² + x)`
def S1 : Poly (Lvl 0) := CPolynomial.C ((Lvl.x 0)⁻¹) * CPolynomial.X + CPolynomial.C ((Lvl.x 0 + 1)⁻¹)
#guard (zPolyAElt S1).num == [[pX, 1 + pX]]
#guard (zPolyAElt S1).den == [0, 1, 1]
-- honest control (rational residues, `1/x`): `solveRest2` is milestone 1's
def iX : AlgInput := ⟨sup 2 Tp, [1], pX⟩
#guard (ratCert (red iX)).isSome
#guard match solveRest2 iX (red iX) [], toR2 (solveRest iX (red iX) []) with
  | .integral a, .integral b => a.v.num == b.v.num && a.v.den == b.v.den &&
      (a.blocks.map (·.1)) == (b.blocks.map (·.1))
  | _, _ => false
-- review 2's L-3: `iB = 1/(x² − 2) + y/x` reaches the residue branch with rational residues (upper
-- factors all linear) and an irrational rational part: part A refuses it; `resBranch2`'s
-- rational-residue path (B4) answers it, its remainder by M2-S18 with the one block of its log
def iB : AlgInput := ⟨sup 2 Tp, [q [0, 1], q [-2, 0, 1]], q [0, -2, 0, 1]⟩
#guard !isMonoZ (resPoly (upper (red iB)))
#guard (factorQ (resPolyQ (red iB))).map (·.1.natDegree) == [2]
#guard (ratCert (red iB)).isNone
#guard match integrateA iB with | .refused .outOfScope => true | _ => false
#guard basePt iB.C == some (0, 1)
-- `addBlocks` appends to `integral` only
#guard match addBlocks (.notElementary : AlgResult2 iX) [(pX, [])] with | .notElementary => true | _ => false


end Risch.AlgC.M2.T58B


/-! ## The review's H-1 guard (`~/scratch/review-adr58/RatPart.lean`, verbatim but for its import and the three `#eval`s, which are `#guard`s here), with v2's answer -/
namespace Risch.AlgC.M2.RevTest
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1
def q (cs : List ℚ) : PQ := ofList cs
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
/-- g = 1/(x² − 2) on y² = x³ + 1: in S2 (superM1, den ≠ 0). -/
def i1 : AlgInput := ⟨C3, [q [1]], q [-2, 0, 1]⟩
def refused? {inp : AlgInput} : AlgResult inp → Bool
  | .refused .outOfScope => true
  | _ => false
#guard superM1 i1.C
#guard i1.den != 0
-- the y^{≥1} residue polynomial is a monomial: ADR 0058's integrateM2 takes the
-- `toR2 (solveRest inp (red inp) [])` branch, never reaching resBranch2
#guard isMonoZ (resPoly (upper (red i1)))
-- the rational part's residue polynomial has an irreducible quadratic factor
#guard (factorQ (resPolyQ (red i1))).any (fun fe => fe.1.natDegree == 2)
-- and solveRest refuses (ratCert = none: integrateRational needs an algebraic extension)
#guard (ratCert (red i1)).isNone
#guard refused? (solveRest i1 (red i1) [])
-- negative control: 1/x (rational residue) is not refused on the same branch
def i0 : AlgInput := ⟨C3, [q [1]], q [0, 1]⟩
#guard isMonoZ (resPoly (upper (red i0)))
#guard !(refused? (solveRest i0 (red i0) []))
-- mixed: y-part with rational residue (N = 1 example) plus rational part 1/(x²−2):
-- reaches resBranch2 in ADR 0058, but integrateM1's resBranch calls ratCert J and refuses
def i2 : AlgInput := ⟨C3, [q [3, 0, 0, 3] * q [-2,0,1] , q [3] * q [-2,0,1]], q [0, 2, 0, 0, 2] * q [-2, 0, 1]⟩
-- v2 finding: after `red`, `i2`'s rational part has rational residues only (the review `#eval`ed these)
#guard (factorQ (resPolyQ (red i2))).map (fun fe => fe.1.natDegree) == [1]
#guard (factorQ (resPoly (upper (red i2)))).map (fun fe => fe.1.natDegree) == [1, 1, 1]
#guard (ratCert (red i2)).isSome

-- v2 (H-1): the same input is answered, with the root-sum block over `ℚ(√2)`
#guard match solveRest2 i1 (red i1) [] with
  | .integral a => (a.blocks.map (·.1)) == [pX, q [-1/8, 0, 1]] | _ => false
end Risch.AlgC.M2.RevTest
