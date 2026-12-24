import Risch.GK.C6c7.Run
import Risch.GK.C6c5.RatK1
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 5: the generalized rational branch (decision 1, §28.52) — permanent guards (the lead's condition)

The Trager-style rational branch over `K` (`Risch.GK.C6c.ratBranchC0K`, `ratBranchC1K`) on the curve data the run
produces (`R2.absIrrDecide`, `checkAccept`, the genus, `resZeroC = false`, `resRatC = true`; every route flag is
guarded). The generic runs (`integrateMC0`/`integrateMC1` over `K`; the ℚ `integrateMC1` since removed in ADR 0065 §28.59) were not assembled yet (group 5's remaining parts),
so the guards call the branch functions directly, as the run would; they move to the full run when it lands.

Over `K = ℚ(√2)` (`NF (z² − 2)`, power basis `1, √2`):
1. genus 0, `y² = x`, `√2·dx/x` ↦ `integral`: one block over `z`, the `1`-coordinate divisor is `0` (skipped), the
   `√2`-coordinate divisor is `2·(0, 0) − 2·∞` (scale `2`), `u = y`, coefficient `√2·2/1 = 2√2`: `2√2·log y = √2·log x`.
2. genus 1, `y² = x³ − 2`, `5√2·dx/((x − 3)·y)` ↦ `notElementary`: the `√2`-coordinate divisor `(3, 5) − (3, −5)` is
   non-torsion (Nagell–Lutz); the base point `(3, 5)` over `K′ = K` (`ι = id`, `degOnePrimeNF`).
3. the same with `5(1 + √2)` ↦ `notElementary` (both coordinates carry the non-torsion divisor).
4. honest control at genus ≥ 1 (checklist item 3) on the same curve: `y² = x³ − 2`, `√2·dx/x` ↦ `integral`
   (`√2·log x`: the `√2`-coordinate divisor is `div x`, principal), base point `(3, 5)`.

ℚ regressions (`K = ℚ`, `d = 1`): the same integrands without `√2`, through the generic branch on `toK` (genus ≥ 1:
with the ℚ run's own base point, `xASearch` over `ℚ(i)`), give the ℚ run's answers (`integrateMC0`/`integrateMC1`, the latter removed in ADR 0065 §28.59),
compared as data (every block, coefficient and log argument).

Split in two files to keep each under the ~110 s test budget (interpreted `#eval`; at genus ≥ 1 the time goes to
`ordAtC` and to `prinOfC` on `N·m₁`, about 25–45 s per non-torsion input): **this file** has (1)–(4) and the ℚ
regressions of (1) and (4); `Test/Adr65GKRat1.lean` has the ℚ regression of (2) (the ℚ run and the generic branch,
about 40 s each).

Negative controls: each kind guard compares with one specific constructor, and the data guards with `some …`, so none
passes vacuously; the ℚ comparisons are also checked to be non-trivial (`integral` with a block, or `notElementary`).
-/

set_option autoImplicit false

namespace Adr65GKRat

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
/-- A `K2` element as its two ℚ-coordinates. -/
def cK (x : K2) : List ℚ := (List.finRange P2.d).map (NF.coord x)
def pqK (p : Poly K2) : List (List ℚ) := (List.range (p.natDegree + 1)).map fun i => cK (p.coeff i)
def pqQ (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- An answer's kind: `0` integral, `1` notElementary, `2` refused. -/
def kindK {K : Type} [Field K] {inp : AlgInputK K} : AlgResult2K K inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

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

def kindQ {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

/-! ## The run's route, as the run computes it -/

/-- The route flags the run reads: `(checkAccept, genus, resZeroC, resRatC)`. -/
def routeK {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) :
    Option (Bool × ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    let r := Risch.GK.C6c.remC inp B mc
    some (AC.checkAccept inp.C B mc Bi mci δ, Risch.GC.C5c.genusC δ, Risch.GK.C4.resZeroC inp.C B mc r,
      Risch.GK.C4.resRatC inp.C B mc r)
  | _ => none

/-- The generalized rational branch at genus 0 on the run's accepted data. -/
def run0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) : AlgResult2K K inp :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ => Risch.GK.C6c.ratBranchC0K inp B mc Bi δ
  | _ => .refused .outOfScope

/-- The generalized rational branch at genus ≥ 1 over `K2`, base point `(xA, yA)` over `K′ = K2` (`ι = id`). -/
def run1K (inp : AlgInputK K2) (xA yA : K2) : AlgResult2K K2 inp :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      Risch.GK.C6c.ratBranchC1K inp B mc Bi mci δ hA (Risch.GC.K.degOnePrimeNF P2) (RingHom.id K2) xA yA
    else .refused .outOfScope
  | _ => .refused .outOfScope

open Risch.GC.C6c.Srch in
/-- The generalized rational branch at genus ≥ 1 over ℚ (on `toK inp`) with the ℚ run's base point (`ratBranchC1`'s
search over `ℚ(i)`, verbatim). -/
def run1Q (inp : AlgInput) : AlgResult2K ℚ (toK inp) :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      haveI : Fact (Irreducible inp.C.toPolyK) := ⟨Risch.GC.C6c.irreducible_of_accept hA⟩
      let x := xASearch (P := Risch.GC.C6c.D5.Qi) inp.C hn hl hA
      let qq := fibFacNF (P := Risch.GC.C6c.D5.Qi) inp.C (x : ℚ)
      if hfl : Risch.GC.C6a.checkFlat qq (Risch.GC.C6a.flattenNF qq) = true then
        haveI := (Risch.GC.C6a.checkFlat_sound qq (Risch.GC.C6a.flattenNF qq) hfl).1
        let ι := (embOf qq (Risch.GC.C6a.flattenNF qq) hfl).comp (algebraMap ℚ (NF Risch.GC.C6c.D5.Qi))
        Risch.GK.C6c.ratBranchC1K (toK inp) B mc Bi mci δ hA
          (Risch.GC.K.degOnePrimeNF (Risch.GC.C6a.flatField (Risch.GC.C6a.flattenNF qq))) ι
          ((x : ℕ) : NF _) (NF.ofCPoly (Risch.GC.C6a.flattenNF qq).α)
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope
  else .refused .outOfScope else .refused .outOfScope

/-! ## Inputs -/

/-- `y² = x` over `K2`. -/
def Cy : Curve K2 := ⟨2, [pK [0, -1], 0]⟩
/-- `y² = x³ − 2` over `K2`. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩

/-- (1) `√2·dx/x` on `y² = x`. -/
def I1 : AlgInputK K2 := ⟨Cy, [pK [r2]], pK [0, 1]⟩
/-- (2)/(3) `c·dx/((x − 3)·y) = c·y/((x − 3)(x³ − 2))` on `y² = x³ − 2`. -/
def I2 (c : K2) : AlgInputK K2 := ⟨Cm, [0, pK [c]], pK [-3, 1] * pK [-2, 0, 0, 1]⟩
/-- (4) `√2·dx/x` on `y² = x³ − 2`. -/
def I4 : AlgInputK K2 := ⟨Cm, [pK [r2], 0], pK [0, 1]⟩

def X : PQ := CPolynomial.X
/-- The ℚ inputs: the same integrands without `√2`. -/
def J1 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X⟩
def J2 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [0, 5], (X - 3) * (X ^ 3 - 2)⟩
def J4 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [1, 0], X⟩

/-! ## (1) genus 0 over `ℚ(√2)`: `integral`, `√2·log x` -/

#guard routeK I1 == some (true, 0, false, true)
-- `v = 0`; one block over `z`, one entry: coefficient `2√2` (coordinates `[0, 2]`), log argument `y` (power-basis
-- coordinates: `y⁰ ↦ 0`, `y¹ ↦ 1`, over `1`): `2√2·log y = √2·log x`.
#guard outK (run0 I1) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 2]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]]))])])

/-! ## (2), (3) genus 1 over `ℚ(√2)`: `notElementary` (non-torsion coordinate divisor) -/

#guard routeK (I2 (5 * r2)) == some (true, 1, false, true)
#guard kindK (run1K (I2 (5 * r2)) 3 5) == 1
#guard routeK (I2 (5 * (1 + r2))) == some (true, 1, false, true)
#guard kindK (run1K (I2 (5 * (1 + r2))) 3 5) == 1

/-! ## (4) honest control at genus ≥ 1: `integral`, `√2·log x` -/

#guard routeK I4 == some (true, 1, false, true)
-- one block over `z`, one entry: coefficient `√2` (`[0, 1]`), log argument `x` (`y⁰ ↦ x`, `y¹ ↦ 0`, over `1`)
#guard outK (run1K I4 3 5) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 1]], ([[[[0, 0]], [[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

/-! ## ℚ regressions of (1) and (4): the generic branch at `K = ℚ` gives the ℚ run's answers -/

#guard routeK (toK J1) == some (true, 0, false, true)
#guard kindQ (Risch.GC.C6c.integrateMC0 J1) == 0
#guard outQ (ofK (run0 (toK J1))) == outQ (Risch.GC.C6c.integrateMC0 J1)
#guard routeK (toK J4) == some (true, 1, false, true)
#guard kindQ (integrateMCcQ J4) == 0  -- was `integrateMC1` (removed in ADR 0065 §28.59)
#guard outQ (ofK (run1Q J4)) == outQ (integrateMCcQ J4)

end Adr65GKRat
