import Risch.AlgC.M4.P8.RbBranchP

/-!
# ADR 0062 P8-D1, D3, D5, D6 (pieces): the kept example's residue divisors, against §2.29.9's hand values

On `x³ + y³ = 7` with `(y² − y + 1)/(3(x − 2))`:
* `resFactorsP` is `z + 7/3`, `z − 1`, `z² − (4/3)z + 7/9`, `z` (the residues `1` at `(2, −1)`, `−7/3` at `∞₀`, and the
  quadratic's roots at the conjugate places at infinity);
* `resDivPK` on the quadratic's field: `m = 3`; coordinate 0 is `3` at `(2, −1)`, `−7` at `∞₀`, `4`, `0` at the two
  `Kᵢ`-places at infinity; coordinate 1 is `−3`, `3` there; both have degree `0`, and both pass `checkMults`;
* `rbAtP` on a linear factor is the empty `ok`;
* `primeRBP` on the quadratic's field gives `p = 13`.

`resPolyFinP` carries the ramification index: on a hand place `w` (`μ = z − 2`, `α = z`, `ys₀ = z + 1`) with `e = 3` it is
`3×` its value at `e = 1` (no finite place of the kept example is ramified).

Negative controls: another integrand (`2y²` for `y²`) changes the residue divisor; a perturbed expected value fails.
-/

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P8 Risch.NumField

namespace Risch.AlgC.M4.P8.ResDivTests

def C37 : Curve := ⟨3, [pXK ^ 3 - 7, 0, 0]⟩
def inpB : AlgInput := ⟨C37, [1, -1, 1], 3 * pXK - 6⟩
def inpB2 : AlgInput := ⟨C37, [1, -1, 2], 3 * pXK - 6⟩
theorem hCB : ClassP inpB.C := (classPB_iff _).1 (by decide +kernel)

def coeffsOf (q : PQ) : List ℚ := (List.range (q.natDegree + 1)).map q.coeff

#guard (resFactorsP inpB).map coeffsOf == [[7 / 3, 1], [-1, 1], [7 / 9, -4 / 3, 1], [0, 1]]
#guard resPolyP inpB == P4.resFinP inpB * P4.resInfP inpB

/-- `resDivPK` on factor `i`: the scale, each coordinate's multiplicities, degrees and `checkMults`. -/
def rdOf (inp : AlgInput) (i : ℕ) : Option (ℕ × List (List (List ℤ) × List ℤ) × List ℤ × List Bool) :=
  if h : 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true then
    haveI := factResFieldP inp i h.1 h.2
    let r := resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
    some (r.1, r.2.2.map (fun M => (M.fin, M.inf)), r.2.2.map (fun M => degWK r.2.1 (divMults (scaleOf M) M)),
      r.2.2.map fun M => Risch.GC.K.checkMults r.2.1 M)
  else none

def rdHonest : Option (ℕ × List (List (List ℤ) × List ℤ) × List ℤ × List Bool) :=
  some (3, [([[3, 0, 0], [0]], [-7, 4, 0]), ([[0, 0, 0], [0]], [0, -3, 3])], [0, 0], [true, true])

#guard rdOf inpB 2 == rdHonest
-- negative controls: another integrand; a perturbed expected value
#guard rdOf inpB2 2 != rdHonest
#guard rdOf inpB 2 != some (3, [([[3, 0, 0], [0]], [-7, 0, 4]), ([[0, 0, 0], [0]], [0, -3, 3])], [0, 0], [true, true])
-- a linear factor's run is the empty `ok`
#guard match rbAtP inpB hCB 0 with | .ok 1 1 [] [] => true | _ => false
#guard match rbAtP inpB hCB 3 with | .ok 1 1 [] [] => true | _ => false

/-- `primeRBP`'s prime on factor `i`'s field. -/
def pOf (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) : Option ℕ :=
  if h : 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true then
    haveI := factResFieldP inp i h.1 h.2
    some (primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC).p
  else none

#guard pOf inpB hCB 2 == some 13
#guard pOf inpB hCB 2 != some 11

/-- A hand finite place (`e = 1`). -/
def w1 : Risch.GC.K.PlaceWK ℚ Unit :=
  { (default : Risch.GC.K.PlaceWK ℚ Unit) with μ := pX - 2, α := pX, e := 1, ys := [pX + 1] }

#guard resPolyFinP inpB w1 != 0
#guard resPolyFinP inpB { w1 with e := 3 } == pC 3 * resPolyFinP inpB w1
-- negative control
#guard resPolyFinP inpB { w1 with e := 3 } != resPolyFinP inpB w1

end Risch.AlgC.M4.P8.ResDivTests
