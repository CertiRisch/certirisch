import Risch.GK.C6c5.RBK1Total
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 4: the mixed branch at genus ≥ 1 — the `√2` coordinate decides (cheap guard, part 1)

On `y² = x³ − 2` over `K = ℚ(√2)` (`Test/Adr65GKMixed1.lean`'s inputs), the steps of `rbFactorC1K` at the nonlinear
factor `z² − 6` (`Kᵢ = K[z]/(z² − 6)`, basis `1, θ`; coordinate `(k, j)` at index `k·2 + j`, `j` over `K`'s basis
`1, √2`), computed exactly as the run computes them:

* **the divisors** (`resDivCK`): for (M1) `(5√2/(x − 3) + 6/(x − 2))·dx/y`, scale `m = 1`, the `(0, √2)` coordinate
  is `(3, 5) − (3, −5)` (entries `±1` at the two places over `x = 3`: the `K∖ℚ` residues `±√2` of the linear factors
  `z ∓ √2`, folded into `z² − 6`'s divisors), the `(1, 1)·θ` coordinate is `(2, θ) − (2, −θ)` (the residues `±√6`), the
  other two are `0`; every coordinate has degree `0`. For the control (M2) `6·dx/((x − 2)·y)` the `(0, √2)` coordinate is
  `0` and the `θ` coordinate is the same;
* **the deciding step** (`prinOfC` on `N·D`, `N = 9` the run's lcm of the coordinates' orders `[1, 9, 3, 1]`, the
  support lifted by `precNC` as the run lifts it): for M1's `(0, √2)` coordinate it has no answer, so the factor answers
  `notPrin` and the dispatch `notElementary`; M2's factor answers `ok` with `N = 3` (`Test/Adr65GKMixed1.lean`).

Part 2 (`Test/Adr65GKMixed1Ord.lean`) guards the order step: the `(0, √2)` coordinate's order at the run's base point
is `9`. The full-run guards (M1's per-factor outcomes and its `notElementary`, 396 s and 347 s interpreted) are kept in
`~/scratch/adr65/s1/grp4/run1/Adr65GKMixed1Slow.lean`, to be promoted once the run is tuned.
-/

set_option autoImplicit false

namespace Adr65GKMixed1Sqrt2

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField
open Risch.GC.C6c (liftSuppC precNC prinOfC)

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `√2`. -/
def r2 : K2 := NF.gen

/-- `y² = x³ − 2` over `K2`. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
/-- (M1) `(5√2/(x − 3) + 6/(x − 2))·dx/y`. -/
def M1 : AlgInputK K2 := ⟨Cm, [0, pK [-10 * r2 - 18, 5 * r2 + 6]], pK [6, -5, 1] * pK [-2, 0, 0, 1]⟩
/-- (M2) `6·dx/((x − 2)·y)`. -/
def M2 : AlgInputK K2 := ⟨Cm, [0, pK [6]], pK [-2, 1] * pK [-2, 0, 0, 1]⟩

/-- `rbFactorC1K`'s steps at factor `i` (`resOkC`), on the run's accepted data, verbatim up to the step `k`. -/
def atFactor {α : Type} (dflt : α) (inp : AlgInputK K2) (i : ℕ)
    (k : (B : OrderBasis K2) → (mc : MaxCert K2) → (Bi : OrderBasis K2) → (mci : MaxCert K2) → (δ : List ℤ) →
      (hA : AC.checkAccept inp.C B mc Bi mci δ = true) → 2 ≤ inp.C.n → inp.C.low.length = inp.C.n → inp.den ≠ 0 →
      (w : PresW) → (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (Risch.GK.C6c.remC inp B mc)).getD i 0) w
        = true) → α) : α :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hc : Risch.GK.C6a.resOkC inp.C B mc (Risch.GK.C6c.remC inp B mc) i then
        k B mc Bi mci δ hA hn hl hd _ hc.2
      else dflt
    else dflt
  | _ => dflt
  else dflt else dflt else dflt

/-- Coordinate `c`'s divisor, divided by its scale (`rbFactorC1K`'s `ds`). -/
def dOf (mDs : List Mults) (c : ℕ) : Mults :=
  (fun Δ => Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ) (mDs.getD c default)

/-- The divisors as data: `(m, [(fin, inf)], degrees)`. -/
def divs (inp : AlgInputK K2) (i : ℕ) : Option (ℕ × List (List (List ℤ) × List ℤ) × List ℤ) :=
  atFactor none inp i fun B mc _ _ _ _ _ _ _ w h =>
    haveI := Risch.GK.M2.fact_presField _ w h
    match Risch.GK.C6a.resDivCK inp.C B mc (Risch.GK.C6c.remC inp B mc) i w h with
    | none => none
    | some (m, s, mDs) => some (m, mDs.map (fun Δ => (Δ.fin, Δ.inf)), (List.range mDs.length).map fun c =>
        Risch.AlgC.M2.degWK s (dOf mDs c))

/-- `prinOfC` on `N·D_c` over `C_{Kᵢ}`, the support lifted by `precNC` (as `rbFactorC1K`): does it answer? -/
def prinAt (inp : AlgInputK K2) (i c N : ℕ) : Option Bool :=
  atFactor none inp i fun B mc Bi _ δ hA _ _ _ w h =>
    haveI := Risch.GK.M2.fact_presField _ w h
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨Risch.GK.C6c.irr_of_accept hA⟩
    let ι := Risch.GK.M2.presHom _ w h
    haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨Risch.GK.C6c.irr_mapC_of_acceptK ι hA⟩
    match Risch.GK.C6a.resDivCK inp.C B mc (Risch.GK.C6c.remC inp B mc) i w h with
    | none => none
    | some (_, s, mDs) =>
      let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) (dOf mDs c)
      let s' := liftSuppC (CM.mapC ι inp.C) s (precNC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapB ι Bi) δ s mN)
      some (prinOfC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) δ s' mN).isSome

-- (M1) factor `z² − 6` (index 2): the `(0, √2)` coordinate carries the folded `K∖ℚ` residues
#guard divs M1 2 == some (1, [([[0, 0], [0, 0], [0]], [0]), ([[1, -1], [0, 0], [0]], [0]),
  ([[0, 0], [-1, 1], [0]], [0]), ([[0, 0], [0, 0], [0]], [0])], [0, 0, 0, 0])
-- (M2) factor `z² − 6` (index 0): no `√2` coordinate, the same `θ` coordinate
#guard divs M2 0 == some (1, [([[0, 0], [0]], [0]), ([[0, 0], [0]], [0]), ([[-1, 1], [0]], [0]),
  ([[0, 0], [0]], [0])], [0, 0, 0, 0])
-- the deciding step: `9·((3, 5) − (3, −5))` is not principal on `C_{Kᵢ}`
#guard prinAt M1 2 1 9 == some false

end Adr65GKMixed1Sqrt2
