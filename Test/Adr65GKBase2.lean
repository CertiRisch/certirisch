import Risch.GK.C6c5.BaseSearchK
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 5: the genus ≥ 1 base-point search over `K` — permanent guards, part 2

`ratBranchC1Ks` (the rational branch at `baseSearchK`'s base point, `K′ = NF (z⁴ + 16)` over `ℚ(√2)`, no fallback)
gives the answers of `Test/Adr65GKRat.lean`'s `√2` guards (there with the base point `(3, 5)` over `K′ = K`):

* (2) `5√2·dx/((x − 3)·y)` on `y² = x³ − 2` ↦ `notElementary`;
* (4) `√2·dx/x` on `y² = x³ − 2` ↦ `integral`, the same data (`√2·log x`).

Split from part 1 to keep each file under the ~110 s test budget. Negative controls: the kind guard compares with one
constructor, the data guard with `some …`.
-/

set_option autoImplicit false

namespace Adr65GKBase2

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
def pqQ (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- The search on an accepted curve: `(x, M, useFallbackK π, deg π)` at the found `x`. -/
def searchInfo {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] (C : Curve K) :
    Option (ℕ × List ℚ × Bool × ℕ) :=
  if hn : 2 ≤ C.n then if hl : C.low.length = C.n then
    match R2.absIrrDecide C with
    | .accept B mc Bi mci δ =>
      if hA : AC.checkAccept C B mc Bi mci δ = true then
        let x := xASearchK C hn hl hA
        some (x, pqQ (baseSearchK C hn hl hA).w.M, useFallbackK (fibFacK C (x : K)), (fibFacK C (x : K)).natDegree)
      else none
    | _ => none
  else none else none

/-- `baseOKK` at `x` on the run's accepted data (no `PresComplete` needed). -/
def okAt {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (C : Curve K) (x : ℕ) : Option Bool :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ δ => some (baseOKK C B mc δ x)
  | _ => none

/-- `ratBranchC1Ks` on the run's accepted data. -/
def runS {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] (inp : AlgInputK K) :
    AlgResult2K K inp :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then
    match R2.absIrrDecide inp.C with
    | .accept B mc Bi mci δ =>
      if hA : AC.checkAccept inp.C B mc Bi mci δ = true then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
      else .refused .outOfScope
    | _ => .refused .outOfScope
  else .refused .outOfScope else .refused .outOfScope

def outQ {inp : AlgInput} : AlgResult2 inp →
    Option (List (List (List ℚ)) × List (List ℚ × List (List ℚ × (List (List (List ℚ)) × List (List ℚ)))))
  | .integral a => some (a.v.num.map (·.map pqQ), a.blocks.map fun b => (pqQ b.1, b.2.map fun cu =>
      (pqQ cu.1, (cu.2.num.map (·.map pqQ), cu.2.den.map pqQ))))
  | _ => none

def X : PQ := CPolynomial.X

def r2 : K2 := NF.gen
def cK (x : K2) : List ℚ := (List.finRange P2.d).map (NF.coord x)
def pqK (p : Poly K2) : List (List ℚ) := (List.range (p.natDegree + 1)).map fun i => cK (p.coeff i)
def kindK {K : Type} [Field K] {inp : AlgInputK K} : AlgResult2K K inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
def outK {inp : AlgInputK K2} : AlgResult2K K2 inp →
    Option (List (List (List (List ℚ))) × List (List (List ℚ) × List (List (List ℚ) ×
      (List (List (List (List ℚ))) × List (List (List ℚ))))))
  | .integral a => some (a.v.num.map (·.map pqK), a.blocks.map fun b => (pqK b.1, b.2.map fun cu =>
      (pqK cu.1, (cu.2.num.map (·.map pqK), cu.2.den.map pqK))))
  | _ => none

def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def I2 (c : K2) : AlgInputK K2 := ⟨Cm, [0, pK [c]], pK [-3, 1] * pK [-2, 0, 0, 1]⟩
def I4 : AlgInputK K2 := ⟨Cm, [pK [r2], 0], pK [0, 1]⟩

-- (2) `notElementary`, as `Test/Adr65GKRat.lean` at the base point `(3, 5)`
#guard kindK (runS (I2 (5 * r2))) == 1
-- (4) `integral`, the same data as `Test/Adr65GKRat.lean`'s guard at `(3, 5)`
#guard outK (runS I4) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 1]], ([[[[0, 0]], [[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

end Adr65GKBase2
