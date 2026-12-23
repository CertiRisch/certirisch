import Risch.GK.C6c5.RBK1Exits
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 4: the mixed branch at genus ≥ 1 (decisions 5–6) — permanent guards (the lead's addition, part 2)

The genus ≥ 1 log-part dispatch over `K` (`Risch.GK.C6c.logBranchC1K`) and its root-block run (`rbAtC1K`) on the curve
data the run produces (`R2.absIrrDecide`, `checkAccept`, the genus, `resZeroC`, `resRatC`; every route flag is guarded).
The generic run is not assembled yet (group 5), so the guards call the dispatch directly on the accepted data.

Over `K = ℚ(√2)` (`NF (z² − 2)`, power basis `1, √2`), on `y² = x³ − 2` (genus 1):

**(M1)** `(5√2/(x − 3) + 6/(x − 2))·dx/y`. The residues are `±√2` at `(3, ±5)` (on the factors `z ∓ √2`, linear over
`K`, residues in `K∖ℚ`) and `±√6` at `(2, ±√6)` (on `z² − 6`, nonlinear over `K`); `resRatC = false`, so the dispatch
takes the root-block run. Here (this file, within the default test limit): the route and the residue factors.

**(M2)**, the control without the `√2` term, `6·dx/((x − 2)·y)`: the factor `z² − 6`'s run answers `ok` with `N = 3`
(the divisor `(2, √6) − (2, −√6)` is `3`-torsion: `(2, 1)` on the twist `6y² = x³ − 2`, i.e. `(12, 36)` on
`Y² = X³ − 432`), and the factor `z` (the residue `0` at infinity) the empty `ok`.

**The `√2` coordinate deciding** is guarded cheaply, step by step as the run computes it, in
`Test/Adr65GKMixed1Sqrt2.lean` (the divisors: the `K∖ℚ` residues folded into `z² − 6`'s `(0, √2)` coordinate; `9·D`
not principal) and `Test/Adr65GKMixed1Ord.lean` (the order `9`). The full-run guards (M1's per-factor outcomes, `z² − 6`
answering `notPrin` and the linear factors the empty `ok`, 396 s; M1's `notElementary`, 347 s; interpreted) are kept in
`~/scratch/adr65/s1/grp4/run1/Adr65GKMixed1Slow.lean`, to be promoted once the run is tuned. The ℚ regressions are in
`Test/Adr65GKMixed1Q.lean`.
-/

set_option autoImplicit false

namespace Adr65GKMixed1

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

/-- A factor's outcome, as data. -/
def outKind : Risch.GK.M2.RBOut K2 → String
  | .ok m N gs _ => s!"ok {m} {N} {gs}"
  | .noOrder => "noOrder"
  | .notPrin => "notPrin"

/-- Every residue factor's outcome in the genus ≥ 1 root-block run, on the run's accepted data. -/
def coreOuts (inp : AlgInputK K2) : List String :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      (List.range (Risch.GK.C6a.resFactorsC inp.C B mc (Risch.GK.C6c.remC inp B mc)).length).map fun i =>
        outKind (Risch.GK.C6c.rbAtC1K inp B mc Bi mci δ hA hn hl hd i)
    else []
  | _ => []
  else [] else [] else []

/-! ## Inputs -/

/-- `y² = x³ − 2` over `K2`. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
/-- (M1) `(5√2/(x − 3) + 6/(x − 2))·dx/y = ((5√2 + 6)x − 10√2 − 18)·y/((x − 3)(x − 2)(x³ − 2))`. -/
def M1 : AlgInputK K2 := ⟨Cm, [0, pK [-10 * r2 - 18, 5 * r2 + 6]], pK [6, -5, 1] * pK [-2, 0, 0, 1]⟩
/-- (M2) `6·dx/((x − 2)·y)`. -/
def M2 : AlgInputK K2 := ⟨Cm, [0, pK [6]], pK [-2, 1] * pK [-2, 0, 0, 1]⟩

/-! ## (M1): the route and the residue factors -/

#guard routeK M1 == some (true, 1, false, false)
-- `z − √2`, `z + √2` (linear over `K`, residues in `K∖ℚ`), `z² − 6` (nonlinear over `K`), `z` (residue `0`)
#guard factorsK M1 == [[[0, -1], [1, 0]], [[0, 1], [1, 0]], [[-6, 0], [0, 0], [1, 0]], [[0, 0], [1, 0]]]

/-! ## (M2): without the `√2` term the nonlinear factor's run answers `ok` (`N = 3`) -/

#guard routeK M2 == some (true, 1, false, false)
#guard coreOuts M2 == ["ok 1 3 [1, 1, 1, 1]", "ok 1 1 []"]

end Adr65GKMixed1
