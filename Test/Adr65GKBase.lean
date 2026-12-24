import Risch.GK.C6c5.BaseSearchK
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 5: the genus ≥ 1 base-point search over `K` — permanent guards, part 1

`Risch.GK.C6c.xASearchK` / `baseSearchK` (amendment A's port rule; item 17, option (a): the `z² + 1` fallback exactly
when `deg π · d < 2`), and `ratBranchC1Ks` (the rational branch at the search's base point).

1. **`d = 1`, linear first factor (the fallback):** over ℚ, `y² = x³ + 1`. At `x = 0` the fibre `y² − 1` has a linear
   first factor, `deg π · d = 1 < 2`, so the search presents `ℚ[z]/(z² + 1)` (guarded: `M = z² + 1`) and takes
   `y_A = ι(−π₀) = ±1`. With that base point `ratBranchC1Ks` on `dx/x` gives the ℚ run's answer (`integrateMC1`, removed in ADR 0065 §28.59; whose
   base point is over `ℚ(i)` by its own search), compared as data.
2. **`d = 2`, no fallback:** over `ℚ(√2)`, `y² = x³ − 2`. At `x = 0` the first factor is `y² + 2` (`deg π · d = 4`),
   presented by the producer itself (guarded: `M` is `pres π`'s modulus `z⁴ + 16`, not `pres (z² + 1)`'s). The runs at
   this base point are in part 2 (`Test/Adr65GKBase2.lean`).
3. **The fallback is never used when a presentation fails at `deg π · d ≥ 2`** (the mutant "fallback whenever `presOf`
   fails" is caught here): `K2b`, a copy of `ℚ(√2)` whose producer is deliberately broken on linear `π` (returns a
   witness `checkPres` rejects; it has no `PresComplete`). At `x = 3` the fibre `y² − 25` has the linear first factor
   `y − 5` or `y + 5` (`deg π · d = 2`): over honest `ℚ(√2)` the point passes `baseOKK`; over `K2b` it must be refused
   (`false`), where the mutant would present `z² + 1` and pass.

Negative controls: every guard compares with one specific value (`some …`, a specific `Bool` or modulus); the honest
control at `x = 3` shows that the `false` over `K2b` comes from the broken producer.
-/

set_option autoImplicit false

namespace Adr65GKBase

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

/-! ## (1) `d = 1`: the fallback through `z² + 1` -/

/-- `y² = x³ + 1` over ℚ. -/
def C1 : Curve ℚ := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `dx/x` on it. -/
def J1 : AlgInput := ⟨C1, [1, 0], X⟩

-- found `x = 0`, linear first factor, the fallback taken, `M = 1 + z²`
#guard searchInfo C1 == some (0, [1, 0, 1], true, 1)
-- the generic branch at that base point gives the ℚ run's answer (non-trivial: `integral` with one block, `log y`…)
-- the ℚ run's answer, a literal since `integrateMC1`'s removal (ADR 0065 §28.59)
#guard outQ (ofK (runS (toK J1))) == some ([[[0]], [[0]]], [([0, 1], [([1], [[[0], [1]], [[0]]], [[1]])])])

/-! ## (2) `d = 2`: the factor's own presentation, no fallback -/

/-- `y² = x³ − 2` over `ℚ(√2)`. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩

-- found `x = 0`, first factor `y² + 2` (degree 2), no fallback, `M = z⁴ + 16`
#guard searchInfo Cm == some (0, [16, 0, 0, 0, 1], false, 2)
-- `M` is the producer's presentation of the factor itself, not of `z² + 1`
#guard pqQ (ClassCBase.pres (fibFacK Cm ((0 : ℕ) : K2))).M == [16, 0, 0, 0, 1]
#guard pqQ (ClassCBase.pres (qiK : Poly K2)).M != [16, 0, 0, 0, 1]

/-! ## (3) a broken producer at `deg π · d ≥ 2`: refused, never the fallback -/

/-- A copy of `ℚ(√2)`. -/
def K2b : Type := K2
instance : Field K2b := inferInstanceAs (Field K2)
instance : DecidableEq K2b := inferInstanceAs (DecidableEq K2)
instance : CharZero K2b := inferInstanceAs (CharZero K2)
/-- `ℚ(√2)`'s `ClassCBase` with the producer broken on linear `π` (the default witness, which `checkPres` rejects:
`deg M = 0 < 2`). No `PresComplete` instance. -/
instance : ClassCBase K2b :=
  { (inferInstance : ClassCBase K2) with
    pres := fun π => if 2 ≤ π.natDegree then presNF (P := P2) π else default }

def Cmb : Curve K2b := Cm

-- at `x = 3` the first factor is linear and `deg π · d = 2`: no fallback is due
#guard (fibFacK Cm ((3 : ℕ) : K2)).natDegree == 1
#guard useFallbackK (fibFacK Cmb ((3 : ℕ) : K2b)) == false
-- the broken witness fails its check, the honest one passes
#guard checkPres (fibFacK Cmb ((3 : ℕ) : K2b)) (ClassCBase.pres (fibFacK Cmb ((3 : ℕ) : K2b))) == false
#guard checkPres (fibFacK Cm ((3 : ℕ) : K2)) (ClassCBase.pres (fibFacK Cm ((3 : ℕ) : K2))) == true
-- honest control: the point passes over `ℚ(√2)`
#guard okAt Cm 3 == some true
-- over `K2b` it is refused (the mutant "fallback whenever presOf fails" answers `some true` here)
#guard okAt Cmb 3 == some false

end Adr65GKBase
