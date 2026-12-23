import Risch.GK.C6c.MixedK
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 4: the mixed branch at genus 0 (decisions 5–6) — permanent guards (the lead's addition)

The log-part dispatch over `K` (`Risch.GK.C6c.logBranchC0K`) on the curve data the run produces (`R2.absIrrDecide`,
`checkAccept`, the genus, `resZeroC`, `resRatC`; every route flag is guarded). The generic run is not assembled yet
(group 5), so the guards call the dispatch directly on the accepted data, as the run would.

Over `K = ℚ(√2)` (`NF (z² − 2)`, power basis `1, √2`), on `y² = x`:

**(M0, integral)** `√2·dx/x + 6·dx/(x² − 3)`. The residue factors over `K` are `z + √2`, `z − √2` (linear over `K`,
residues in `K∖ℚ`) and `z² − 3` (nonlinear over `K`), so `resRatC = false` and the dispatch takes the root-block
branch. The **folding guard**: the answer has exactly one block, over `z² − 3` (no block over the linear factors), and
that block carries the `√2` residues: its entry `(k, j) = (0, √2)` has coefficient `√2` (coordinates `[0, 1]`) and log
argument `y` (summed over the two roots: `2√2·log y = √2·log x`); the entry `(1, 1)` has coefficient `z/2` and log
argument `(x − z)/(x + z)` (`Σ_{z²=3} (z/2)·log((x − z)/(x + z))`); the other two coordinates' divisors are `0`
(constant log arguments). The tail (`residueFreeC` on `g − Σ blocks`) answers `integral`, so the blocks carry every
residue (a wrong block leaves residues and the tail answers `notElementary`).

**ℚ regressions** (`K = ℚ`, `d = 1`, through `toK`): `dx/x + 6·dx/(x² − 3)` (mixed: rational residues on linear factors and `±√3`)
and `6·dx/(x² − 3)` (only a nonlinear factor) on `y² = x` give the ℚ run's answers (`integrateMC0`, whose root-block
branch is `rbBranchC0`), compared as data.

The not-elementary half (genus ≥ 1, the `√2` coordinate deciding) needs the root-block run at genus ≥ 1 over `K`
(after the base-change soundness; lead's step 5).
-/

set_option autoImplicit false

namespace Adr65GKMixed

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField

/-! ## Data -/

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `√2`. -/
def r2 : K2 := NF.gen
def cK (x : K2) : List ℚ := (List.finRange P2.d).map (NF.coord x)
def pqK (p : Poly K2) : List (List ℚ) := (List.range (p.natDegree + 1)).map fun i => cK (p.coeff i)
def pqQ (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- An `integral` answer over `K2` as data: `v`, and per block `(μ, [(c, (num, den))])`. -/
def outK {inp : AlgInputK K2} : AlgResult2K K2 inp →
    Option (List (List (List (List ℚ))) × List (List (List ℚ) × List (List (List ℚ) ×
      (List (List (List (List ℚ))) × List (List (List ℚ))))))
  | .integral a => some (a.v.num.map (·.map pqK), a.blocks.map fun b => (pqK b.1, b.2.map fun cu =>
      (pqK cu.1, (cu.2.num.map (·.map pqK), cu.2.den.map pqK))))
  | _ => none

/-- An `integral` answer over ℚ as data. -/
def outQ {inp : AlgInput} : AlgResult2 inp →
    Option (List (List (List ℚ)) × List (List ℚ × List (List ℚ × (List (List (List ℚ)) × List (List ℚ)))))
  | .integral a => some (a.v.num.map (·.map pqQ), a.blocks.map fun b => (pqQ b.1, b.2.map fun cu =>
      (pqQ cu.1, (cu.2.num.map (·.map pqQ), cu.2.den.map pqQ))))
  | _ => none

/-! ## The run's route and the dispatch, as the run computes them -/

/-- The route flags the run reads: `(checkAccept, genus, resZeroC, resRatC)`. -/
def routeK {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) :
    Option (Bool × ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    let r := Risch.GK.C6c.remC inp B mc
    some (AC.checkAccept inp.C B mc Bi mci δ, Risch.GC.C5c.genusC δ, Risch.GK.C4.resZeroC inp.C B mc r,
      Risch.GK.C4.resRatC inp.C B mc r)
  | _ => none

/-- The residue factors over `K` the run computes. -/
def factorsK (inp : AlgInputK K2) : List (List (List ℚ)) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ => (Risch.GK.C6a.resFactorsC inp.C B mc (Risch.GK.C6c.remC inp B mc)).map pqK
  | _ => []

/-- The dispatch at genus 0 on the run's accepted data. -/
def run0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) : AlgResult2K K inp :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ => Risch.GK.C6c.logBranchC0K inp B mc Bi δ
  | _ => .refused .outOfScope

/-! ## Inputs -/

/-- `y² = x` over `K2`. -/
def Cy : Curve K2 := ⟨2, [pK [0, -1], 0]⟩
/-- (M0) `√2·dx/x + 6·dx/(x² − 3) = (√2·(x² − 3) + 6x)/(x·(x² − 3))·dx` on `y² = x`. -/
def M0 : AlgInputK K2 := ⟨Cy, [pK [-3 * r2, 6, r2]], pK [0, -3, 0, 1]⟩

def X : PQ := CPolynomial.X
/-- (Q1) `dx/x + 6·dx/(x² − 3)` on `y² = x` over ℚ. -/
def Q1 : AlgInput := ⟨⟨2, [-X, 0]⟩, [X ^ 2 + 6 * X - 3], X ^ 3 - 3 * X⟩
/-- (Q2) `6·dx/(x² − 3)` on `y² = x` over ℚ. -/
def Q2 : AlgInput := ⟨⟨2, [-X, 0]⟩, [6], X ^ 2 - 3⟩

/-! ## (M0) over `ℚ(√2)`: the root-block branch folds the `K∖ℚ` residues into the nonlinear block -/

#guard routeK M0 == some (true, 0, false, false)
-- the residue factors: `z + √2`, `z − √2` (linear over `K`, residues `∓√2 ∈ K∖ℚ`), `z² − 3` (nonlinear over `K`)
#guard factorsK M0 == [[[0, 1], [1, 0]], [[0, -1], [1, 0]], [[-3, 0], [0, 0], [1, 0]]]
-- `integral`, `v = 0`, exactly one block, over `z² − 3`; its `(0, √2)` entry carries the `√2` residues
#guard outK (run0 M0) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[-3, 0], [0, 0], [1, 0]],
    [([[1/2, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])),
     ([[0, 1]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]])),
     ([[0, 0], [1/2, 0]], ([[[[0, 0], [-1, 0]], [[1, 0]]], [[[0, 0]]]], [[[0, 0], [1, 0]], [[1, 0]]])),
     ([[0, 0], [0, 1/2]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])
-- the folding, stated on its own: no block over a linear factor, and the `√2`-coordinate entry is `√2·log y`
#guard ((outK (run0 M0)).map fun a => a.2.map (·.1)) == some [[[-3, 0], [0, 0], [1, 0]]]
#guard ((outK (run0 M0)).bind fun a => (a.2.head?.bind fun b => b.2[1]?)) ==
  some ([[0, 1]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]]))

/-! ## ℚ regressions: the generic dispatch at `K = ℚ` gives the ℚ run's root-block answers -/

#guard routeK (toK Q1) == some (true, 0, false, false)
#guard (outQ (Risch.GC.C6c.integrateMC0 Q1)).isSome
#guard outQ (ofK (run0 (toK Q1))) == outQ (Risch.GC.C6c.integrateMC0 Q1)
#guard routeK (toK Q2) == some (true, 0, false, false)
#guard (outQ (Risch.GC.C6c.integrateMC0 Q2)).isSome
#guard outQ (ofK (run0 (toK Q2))) == outQ (Risch.GC.C6c.integrateMC0 Q2)

end Adr65GKMixed
