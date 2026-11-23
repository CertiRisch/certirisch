import Risch.AlgC.M1.ResDivDefs
import Risch.AlgC.F2.Deliver
import Risch.G5.CompleteDefs

/-!
# ADR 0054 stage M1e: `resDivOf` (M1-D22) on `S₁` inputs (M1-S19's guards)

`y² = x³ + 1`. Each input below is in `S₁` (its residues are rational: `y = ±1` over `x = 0`,
`y = ±3` over `x = 2`, `y = 0` over the branch points). Guards: `m ≥ 1`, the support passes
`checkSuppP`, the multiplicities pass `checkMults`, `degW = 0` (M1-S19's first four conjuncts), and
the multiplicities are `m` times the residues (its fifth, read at the listed places). Also the
tests of the mutation spec `notes/decisions/0054-mutants-m1e-s19.json`.
-/

namespace Risch.AlgC.M1.T54R
open CompPoly Risch.GC Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs
def C3 : Curve := ⟨2, [q [-1, 0, 0, -1], 0]⟩

/-- The checked conjuncts and the read multiplicities of the fibres over the given `π`s. -/
def summary (inp : AlgInput) (πs : List PQ) : Bool × List (List ℤ) :=
  let r := resDivOf factorSystemNF inp
  (decide (1 ≤ r.1) && checkSuppP inp.C r.2.1 && checkMults r.2.1 r.2.2 && degW r.2.1 r.2.2 == 0,
    πs.map fun π => ((r.2.1.fins.zip r.2.2.fin).find? (·.1.π == π)).elim [] (·.2))

-- `∫ y/(x − 2) dx`: residues `±3` at `(2, ±3)`, `m = 1`
#guard (resDivOf factorSystemNF ⟨C3, [0, 1], q [-2, 1]⟩).1 == 1
#guard (summary ⟨C3, [0, 1], q [-2, 1]⟩ [q [-2, 1]]).1
#guard ((summary ⟨C3, [0, 1], q [-2, 1]⟩ [q [-2, 1]]).2.map (·.mergeSort (· ≤ ·))) == [[-3, 3]]
-- `∫ y/(x(x − 2)) dx`: residues `±1/(−2)` at `(0, ±1)`, `±3/2` at `(2, ±3)`: `m = 2`
#guard (resDivOf factorSystemNF ⟨C3, [0, 1], q [0, -2, 1]⟩).1 == 2
#guard (summary ⟨C3, [0, 1], q [0, -2, 1]⟩ []).1
#guard ((summary ⟨C3, [0, 1], q [0, -2, 1]⟩ [q [0, 1], q [-2, 1]]).2.map (·.mergeSort (· ≤ ·))) ==
  [[-1, 1], [-3, 3]]
-- `∫ y/(x + 1) dx`: only the branch fibre and Hermite's; every residue `0`
#guard (summary ⟨C3, [0, 1], q [1, 1]⟩ []).1
#guard (resDivOf factorSystemNF ⟨C3, [0, 1], q [1, 1]⟩).2.2.fin.all (·.all (· == 0))
-- `∫ 3y/(x − 2) dx`: the residues scale (`±9`)
#guard ((summary ⟨C3, [0, q [3]], q [-2, 1]⟩ [q [-2, 1]]).2.map (·.mergeSort (· ≤ ·))) == [[-9, 9]]
-- `∫ y/(x − 2)² dx`: a double pole; residue `y′/1` at `x = 2`: `y′ = 3x²/(2y) = ±2`
#guard (summary ⟨C3, [0, 1], q [4, -4, 1]⟩ []).1
#guard ((summary ⟨C3, [0, 1], q [4, -4, 1]⟩ [q [-2, 1]]).2.map (·.mergeSort (· ≤ ·))) == [[-2, 2]]

/-! ### The signs and the scaling, place by place (`y(0)` and the multiplicity) -/

/-- `(y(0), multiplicity)` at the places of the fibre over `π`. -/
def pairs (inp : AlgInput) (π : PQ) : List (ℚ × ℤ) :=
  let r := resDivOf factorSystemNF inp
  ((r.2.1.fins.zip r.2.2.fin).find? (·.1.π == π)).elim [] fun fm =>
    (fm.1.places.zip fm.2).map fun wk => ((wk.1.ys.headD 0).coeff 0, wk.2)

-- `∫ y/(x − 2) dx`: residue `y` at `(2, y)`
#guard pairs ⟨C3, [0, 1], q [-2, 1]⟩ (q [-2, 1]) == [(-3, -3), (3, 3)]
-- `∫ y/(3x(x − 2)) dx`: residues `−y/6` at `(0, y)`, `y/6` at `(2, y)`; `m = 6`
#guard (resDivOf factorSystemNF ⟨C3, [0, 1], q [0, -6, 3]⟩).1 == 6
#guard (summary ⟨C3, [0, 1], q [0, -6, 3]⟩ []).1
#guard pairs ⟨C3, [0, 1], q [0, -6, 3]⟩ (q [0, 1]) == [(1, -1), (-1, 1)]
#guard pairs ⟨C3, [0, 1], q [0, -6, 3]⟩ (q [-2, 1]) == [(-3, -3), (3, 3)]

/-! ### A degree-2 place with a rational residue: `y³ = x⁴ + 1`, `∫ (y + y²)/x dx`

Over `x = 0`: the place `y = 1` (residue `2`) and the degree-2 place `y² + y + 1 = 0` (residue
`θ + θ² = −1`, rational only after reduction mod `μ`). -/

def C4 : Curve := ⟨3, [q [-1, 0, 0, 0, -1], 0, 0]⟩

#guard (summary ⟨C4, [0, 1, 1], q [0, 1]⟩ []).1
#guard (resDivOf factorSystemNF ⟨C4, [0, 1, 1], q [0, 1]⟩).1 == 1
#guard ((resDivOf factorSystemNF ⟨C4, [0, 1, 1], q [0, 1]⟩).2.1.fins.zip
    (resDivOf factorSystemNF ⟨C4, [0, 1, 1], q [0, 1]⟩).2.2.fin).map
    (fun fm => (fm.1.places.zip fm.2).map fun wk => (wk.1.μ.natDegree, wk.2)) == [[(1, 2), (2, -1)], [(4, 0)]]

/-! ### An irrational `x` with a rational residue: over `π = x² − 4x − 4`, `y = ±(1 + 2α)`

`g = ((52 − 10x)/7)·y/π`: `c₁(α)·β/π′(α) = ±1` (built for it: `(52 − 10α)/7 = π′(α)/(1 + 2α)` in
`ℚ(α)`). The reading multiplies two elements of `ℚ[θ]/μ` that are not constants, so its reduction
mod `μ` matters. -/

#guard (summary ⟨C3, [0, q [52/7, -10/7]], q [-4, -4, 1]⟩ []).1
#guard ((resDivOf factorSystemNF ⟨C3, [0, q [52/7, -10/7]], q [-4, -4, 1]⟩).2.1.fins.zip
    (resDivOf factorSystemNF ⟨C3, [0, q [52/7, -10/7]], q [-4, -4, 1]⟩).2.2.fin).map
    (fun fm => (fm.1.places.zip fm.2).map fun wk => (wk.1.μ.natDegree, wk.2)) ==
  [[(2, 1), (2, -1)], [(1, 0)], [(2, 0)]]

end Risch.AlgC.M1.T54R
