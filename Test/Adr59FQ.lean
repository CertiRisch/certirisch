import Risch.Roots.FQ.Roots
import Risch.Roots.OfFactor
import Risch.Roots.Producer
import Risch.FF.Canon

/-!
# ADR 0059: the root finder's tests (from the signed-off draft v2's `Tests.lean`)

`FQ k`'s finder (`Risch.Roots.FQ.Roots`), with the representative the compiled `Quot.unquot`
(ADR 0055's `repT`, outside `Risch/`); the review's rows made permanent (L-4); the fast path's
input-derived bound (M-3) with the review's stalling `k = 1` input as a timing guard; `ℚ`, `ℚ(√2)`
and the producer through the interface.
-/

namespace Risch.Roots.T59
open CompPoly Risch Risch.GC Risch.FF Risch.Roots Risch.NumField Risch.AlgC Risch.AlgC.F2

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => Risch.FF.repCanon x

/-- The same elements, as sets (both lists duplicate-free). -/
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

/-! ## `FQ 0 = ℚ(c₀)` -/

abbrev F0 := FQ 0
def c0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def R0 (g : Poly F0) : List F0 := (rootFinderFQ repT).roots g

-- honest inputs: two roots, one with a denominator
-- two roots
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
-- the spike's distractor: `z² − c₀ − 2` has no root in `ℚ(c₀)`
-- distractor
#guard sameSet (R0 ((Z0 * Z0 - C0 (c0 + 2)) * (Z0 - C0 (c0 * c0)))) [c0 * c0]
-- a distractor whose lift passes the integer check: `√(1 + 4c₀) = 1 + 2c₀ − 2c₀² + …`, truncated at
-- `N = 2`, gives the candidate `±(1 + 2c₀)`, which only verification rejects (spike finding, §5.4)
#guard ((repsOf repT ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))).bind fun ps =>
  (fastPoint (clearQ ps)).map fun a => (liftAt (clearQ ps) a).length) == some 3
#guard sameSet (R0 ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))) [7]
-- degree-2 numerator over a linear denominator
-- rational function root
#guard sameSet (R0 (Z0 - C0 ((c0 * c0 + 3 * c0 - 1) / (c0 - 5)))) [(c0 * c0 + 3 * c0 - 1) / (c0 - 5)]
-- no root in `ℚ(c₀)`; and its honest twin `z² − c₀²`
-- no roots
#guard R0 (Z0 * Z0 - C0 c0) == []
-- ±c₀
#guard sameSet (R0 (Z0 * Z0 - C0 (c0 * c0))) [c0, -c0]

/-! ## Degenerate settings (checklist item 2) -/

-- the zero polynomial and a nonzero constant: no roots
-- g = 0
#guard R0 0 == []
-- constant
#guard R0 (C0 5) == []
-- the root `0` (a factor `z`): found, once
-- root 0
#guard sameSet (R0 (Z0 * (Z0 - C0 c0))) [0, c0]
-- z³
#guard sameSet (R0 (Z0 * Z0 * Z0)) [0]
-- repeated factors: each root once (Yun first)
-- repeated root
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))) [c0, -1]
-- a square factor has no lucky point anywhere (the fast path declines after its whole grid, so Yun's
-- slow path ran above)
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isNone
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isSome
-- the leading coefficient vanishes at the first enumerated point (`c₀ = 0`)
-- lc(0) = 0
#guard sameSet (R0 ((C0 c0 * Z0 - 1) * (Z0 - 2))) [1 / c0, 2]
-- the discriminant vanishes at small points: roots `c₀` and `c₀²` collide at `c₀ ∈ {0, 1}`
-- collisions at 0, 1
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (c0 * c0)))) [c0, c0 * c0]
-- constants only from `ℚ`
-- rational roots
#guard sameSet (R0 ((Z0 - C0 (1 / 2)) * (Z0 + 3))) [1 / 2, -3]
-- a non-monic input with a scaled leading coefficient
-- non-monic
#guard sameSet (R0 (C0 (c0 + 7) * (Z0 - C0 c0))) [c0]
-- a high-degree root (the bound `D` near its worst case: `lc` and the constant term both of degree 4)
-- degree bound
#guard sameSet (R0 (C0 (c0 ^ 4 + 1) * Z0 - C0 (c0 ^ 4 - c0))) [(c0 ^ 4 - c0) / (c0 ^ 4 + 1)]

/-! ### Degenerate witnesses: the representative -/

/-- An unlawful representative (every element read as `0`): every `rep?` check fails. -/
def repBad : Risch.TB.FQRep := fun _ => FQpair.zero
-- sound (nothing listed), and incomplete: `RepLawful` is needed for completeness (R-S14)
-- unlawful rep: nothing
#guard (rootFinderFQ repBad).roots (Z0 - C0 c0) == []
/-- A lawful representative with unreduced pairs (`2n / 2d`). -/
def rep2 : Risch.TB.FQRep := fun x =>
  let r := repTO x
  let n := FQpair.pmul (pconst 2) r.n
  let d := FQpair.pmul (pconst 2) r.d
  if h : d.val.isZero = false then ⟨n, d, h⟩ else r
-- unreduced pairs: same roots
#guard sameSet ((rootFinderFQ rep2).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1)))))
  [c0, 1 / (c0 + 1)]

/-! ## `FQ 1 = ℚ(c₀, c₁)` (the spike's `k = 2`) -/

abbrev F1 := FQ 1
def d0 : F1 := FQ.fvar 1 0
def d1 : F1 := FQ.fvar 1 1
def Z1 : Poly F1 := CPolynomial.X
def C1 (a : F1) : Poly F1 := CPolynomial.C a
def R1 (g : Poly F1) : List F1 := (rootFinderFQ repT).roots g

-- two variables
#guard sameSet (R1 ((Z1 - C1 (d0 * d1)) * (C1 d1 * Z1 - C1 (d0 + 1)))) [d0 * d1, (d0 + 1) / d1]
-- two variables, distractor
#guard sameSet (R1 ((Z1 * Z1 - C1 (d0 + 2)) * (Z1 - C1 (d0 - d1)) * (Z1 - C1 (1 / (d0 + d1)))))
  [d0 - d1, 1 / (d0 + d1)]
-- two variables, degree-2 roots
#guard sameSet (R1 ((Z1 - C1 (d0 * d0 - d1)) * (Z1 - C1 (d1 * d1 + d0)))) [d0 * d0 - d1, d1 * d1 + d0]

/-! ## `ℚ` and a number field (through the interface) -/

#guard sameSet (rootSystemQ.roots (CPolynomial.X * (CPolynomial.X - CPolynomial.C (1 / 3)) *
  (CPolynomial.X * CPolynomial.X + 1))) [0, 1 / 3]

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def r2 : NF P2 := NF.gen
def ZN : Poly (NF P2) := CPolynomial.X
def CN (a : NF P2) : Poly (NF P2) := CPolynomial.C a
-- `z² − 2` splits over `ℚ(√2)`; `z² − 3` has no root there
-- √2
#guard sameSet ((rootSystemNF P2).roots (ZN * ZN - CN 2)) [r2, -r2]
-- an asymmetric pair (a sign slip in `linRoots` would give `{−√2, −1}`, both rejected)
#guard sameSet ((rootSystemNF P2).roots ((ZN - CN r2) * (ZN - 1))) [r2, 1]
-- √3 ∉ ℚ(√2)
#guard (rootSystemNF P2).roots (ZN * ZN - CN 3) == []
-- NF: g = 0
#guard (rootSystemNF P2).roots 0 == []

/-! ## The producer (Part P) -/

-- `dynR`'s roots: the finder's, without `0`
-- dynR drops 0
#guard sameSet ((@FactorProducer.dynR F0 _ _ F0 _ _ (Risch.S2.selfConst F0) (rootFinderFQ repT)).roots
  (Z0 * (Z0 - C0 c0))) [c0]

/-! ## The review's rows, made permanent (L-4; `~/scratch/review-adr59/`) -/

-- A. structural zero coefficients: root 0 together with a high-degree root (low must skip zeros)
#guard sameSet (R0 (Z0 * (Z0 - C0 (c0 ^ 3 + 2)))) [0, c0 ^ 3 + 2]
#guard sameSet (R0 (Z0 * Z0 * (C0 (c0 ^ 2 + 1) * Z0 - C0 (c0 ^ 5 - 3)))) [0, (c0 ^ 5 - 3) / (c0 ^ 2 + 1)]
-- B. a factor lacking roots: irreducible quadratic and cubic with distractor roots
#guard sameSet (R0 ((Z0 * Z0 * Z0 - C0 c0) * (Z0 - C0 (c0 ^ 2)))) [c0 ^ 2]
#guard sameSet (R0 ((Z0 * Z0 + 1) * (Z0 * Z0 - C0 (c0 * c0 + 1)) * (Z0 - C0 (1 / c0)))) [1 / c0]
-- C. repeated roots, slow path, including a repeated factor with no roots
#guard sameSet (R0 ((Z0 - C0 c0) ^ 2 * (Z0 - C0 (1 / c0)) ^ 3)) [c0, 1 / c0]
#guard sameSet (R0 ((Z0 * Z0 - C0 c0) ^ 2 * (Z0 - 1))) [1]
#guard sameSet (R0 ((Z0 * Z0 - C0 c0) ^ 2)) []
#guard sameSet (R0 (C0 (c0 + 3) * (Z0 - C0 (c0 / (c0 - 1))) ^ 2 * (Z0 + C0 c0))) [c0 / (c0 - 1), -c0]
-- D. roots on the bad locus of the first points: lc and discriminant vanishing at 0, ±1, ±2, ±3
def bad : F0 := c0 * (c0 - 1) * (c0 + 1) * (c0 - 2) * (c0 + 2) * (c0 - 3) * (c0 + 3)
#guard sameSet (R0 ((C0 bad * Z0 - 1) * (Z0 - C0 (c0 + bad)))) [1 / bad, c0 + bad]
-- two roots that coincide at every one of c0 ∈ {0, ±1, ±2, ±3}
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (c0 + bad)))) [c0, c0 + bad]
-- ... and found on the fast path: the bound counts the discriminant's degree, not only `lc`'s (M-3)
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 - C0 (c0 + bad)))).bind fun ps => fastPoint (clearQ ps)).isSome
-- E. two variables: repeated, bad locus, distractors
#guard sameSet (R1 ((Z1 - C1 d0) ^ 2 * (Z1 - C1 (d1 / d0)))) [d0, d1 / d0]
#guard sameSet (R1 ((C1 (d0 * d1 - 1) * Z1 - C1 (d0 + d1)) * (Z1 * Z1 - C1 (d0 * d1)))) [(d0 + d1) / (d0 * d1 - 1)]
#guard sameSet (R1 ((Z1 - C1 (d0 ^ 2 * d1)) * (Z1 - C1 (d1 ^ 2 * d0)) * (Z1 - C1 (d0 * d1)))) [d0 ^ 2 * d1, d1 ^ 2 * d0, d0 * d1]
-- F. the degree bound tight in two variables: P = num·(lc/den) with both of full degree
#guard sameSet (R1 (C1 (d0 ^ 2 + d1 ^ 2 + 1) * Z1 - C1 (d0 ^ 3 * d1 - 5))) [(d0 ^ 3 * d1 - 5) / (d0 ^ 2 + d1 ^ 2 + 1)]
-- G. leading coefficient a non-reduced multiple: lc shares a factor with the root's denominator
#guard sameSet (R0 (C0 (c0 * (c0 + 1)) * (Z0 - C0 (1 / c0)) * (Z0 - C0 (c0 ^ 2 / (c0 + 1))))) [1 / c0, c0 ^ 2 / (c0 + 1)]
-- H. a lawful rep that is lawful only on non-polynomials (partly unlawful): still sound
def repHalf : Risch.TB.FQRep := fun {n} x => if (repTO x).d.val.isZero then FQpair.zero else
  if decide (FQ.mk (repTO x) = (0 : FQ n)) then FQpair.zero else repTO x
#guard ((rootFinderFQ repHalf).roots ((Z0 - C0 c0) * (Z0 + 1))).all fun r => decide (((Z0 - C0 c0) * (Z0 + 1)).eval r = 0)
/-- Lawful, unreduced, with a multiplier `c₀(c₀ − 1)` that vanishes at the first enumerated points. -/
def repZ : Risch.TB.FQRep := fun {n} x =>
  let r := repTO x
  let h : PolyK n := FQpair.pmul (pvar 0) (FQpair.padd (pvar 0) (pconst (-1)))
  let nn := FQpair.pmul h r.n
  let dd := FQpair.pmul h r.d
  if hd : dd.val.isZero = false then ⟨nn, dd, hd⟩ else r
/-- Lawful, with multiplier `−1`. -/
def repNeg : Risch.TB.FQRep := fun {n} x =>
  let r := repTO x
  let nn := FQpair.pmul (pconst (-1)) r.n
  let dd := FQpair.pmul (pconst (-1)) r.d
  if hd : dd.val.isZero = false then ⟨nn, dd, hd⟩ else r
-- zero multipliers: same roots
#guard sameSet ((rootFinderFQ repZ).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
#guard sameSet ((rootFinderFQ repZ).roots ((Z1 - C1 (d0 * d1)) * (C1 d1 * Z1 - C1 (d0 + 1)))) [d0 * d1, (d0 + 1) / d1]
#guard sameSet ((rootFinderFQ repZ).roots ((Z0 - C0 c0) ^ 2 * (Z0 + 1))) [c0, -1]
#guard sameSet ((rootFinderFQ repNeg).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
-- reparametrization: c₀ ↦ c₀ + 5, c₀ ↦ 1/c₀, and d₀ ↔ d₁
def e5 : F0 := c0 + 5
#guard sameSet (R0 ((Z0 - C0 e5) * (Z0 - C0 (1 / (e5 + 1))))) [e5, 1 / (e5 + 1)]
def ei : F0 := 1 / c0
#guard sameSet (R0 ((Z0 - C0 ei) * (Z0 - C0 (1 / (ei + 1))))) [ei, 1 / (ei + 1)]
#guard sameSet (R1 ((Z1 - C1 (d1 * d0)) * (C1 d0 * Z1 - C1 (d1 + 1)))) [d1 * d0, (d1 + 1) / d0]

/-! ### Order versus set (M-2): two lawful representatives, the same set -/

def gO : Poly F0 := (Z0 - C0 (c0 + 1)) * (Z0 + C0 (3 * c0)) * (Z0 + 2)
#guard sameSet ((rootFinderFQ repT).roots gO) ((rootFinderFQ repZ).roots gO)
#guard sameSet ((rootFinderFQ repT).roots gO) [c0 + 1, -3 * c0, -2]

/-! ### The fast path's input-derived bound (M-3) -/

-- the review's `k = 0` row: `lc` vanishes at `c₀ ∈ {−4, …, 4}`, every one of v1's 64 points for
-- `k = 0` among the first nine; the grid of side `D + 1` reaches past them
def L0 : F0 := ((List.range 9).map fun i => c0 - ((i : ℤ) - 4 : ℤ)).prod
def gS : Poly F0 := (C0 L0 * Z0 - 1) * (Z0 - C0 c0)
#guard ((repsOf repT gS).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R0 gS) [1 / L0, c0]
-- the review's stalling `k = 1` row (v1: the fast path declined, Yun did not finish in 600 s):
-- now a timing guard; the fast path finds a lucky point and Yun does not run
def L1 : F1 := ((List.range 9).map fun i => d0 - ((i : ℤ) - 4 : ℤ)).prod
def gS1 : Poly F1 := (C1 L1 * Z1 - C1 d1) * (Z1 - C1 (d0 * d1)) * (Z1 * Z1 - C1 (d0 + 2))
#guard ((repsOf repT gS1).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R1 gS1) [d1 / L1, d0 * d1]
-- `lc = d₀ − d₁` vanishes on the grid's diagonal: the fast path must use every coordinate's digit
-- (catches M20)
def gDiag : Poly F1 := (C1 (d0 - d1) * Z1 - 1) * (Z1 - C1 d0)
#guard ((repsOf repT gDiag).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R1 gDiag) [1 / (d0 - d1), d0]

/-! ### The interface's sanity test (L-4) -/

-- `Complete` is not trivial: `RootFinder.empty_not_complete` (R-S20, proved in the draft); and the
-- empty finder misses a root the complete one lists
#guard (RootFinder.empty ℚ).roots CPolynomial.X == [] && rootSystemQ.roots CPolynomial.X == [0]

/-! ## The path through the producer: the base log stage with explicit roots (§10.5, §10.11)

`logStageK` at the base (`D = 0` on `K₀`, `Dx = 1`), through `dynR` with the finder: residues in
`K₀` come back as explicit logs (`ok 2 0`: two logs, no root sum), and the run's check passes
(`checkOkK`). Conservativity (§10.11): where the residues are not in `K₀`, `dynR` answers as `dyn`
does, through one root sum. R-S16 (`logStageK_ok_genR`) is this stage's totality. -/

def okLogs0 {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (fp : Risch.S2.FactorProducer K₀ K₀)
    (f : LvlK K₀ 0) : String :=
  letI : Differential K₀ := ⟨0⟩
  match Risch.S2.logStageK (RingHom.id K₀) fp 1 (show Frac K₀ from f) with
  | .ok v₀ logs roots =>
    if (Risch.S2.checkOkK (RingHom.id K₀) 1 (show Frac K₀ from f) v₀ logs roots).isSome then
      s!"ok {logs.length} {roots.length}"
    else "ok-unchecked"
  | .no => "no"
  | .err => "err"

abbrev dynRFQ : Risch.S2.FactorProducer F0 F0 :=
  @FactorProducer.dynR F0 _ _ F0 _ _ (Risch.S2.selfConst F0) (rootFinderFQ repT)
abbrev dynFQ : Risch.S2.FactorProducer F0 F0 :=
  @Risch.S2.FactorProducer.dyn F0 _ _ F0 _ _ (Risch.S2.selfConst F0)
def xF : LvlK F0 0 := LvlK.x 0
def cF : LvlK F0 0 := LvlK.cst 0 c0

-- `∫ 1/(x² − c₀²)`: residues `±1/(2c₀) ∈ ℚ(c₀)`, two explicit logs with `dynR`; one root sum with `dyn`
#guard okLogs0 dynRFQ (1 / (xF ^ 2 - cF ^ 2)) == "ok 2 0"
#guard okLogs0 dynFQ (1 / (xF ^ 2 - cF ^ 2)) == "ok 0 1"
-- conservativity: `∫ 1/(x² − c₀)` has residues `±1/(2√c₀) ∉ ℚ(c₀)`; `dynR` answers as `dyn`
#guard okLogs0 dynRFQ (1 / (xF ^ 2 - cF)) == "ok 0 1"
#guard okLogs0 dynFQ (1 / (xF ^ 2 - cF)) == "ok 0 1"
-- over `ℚ` with `ℚ`'s finder: `∫ 1/(x² − 1)`
#guard okLogs0 (@FactorProducer.dynR ℚ _ _ ℚ _ _ (Risch.S2.selfConst ℚ) rootFinderQ)
  (1 / ((LvlK.x 0 : LvlK ℚ 0) ^ 2 - 1)) == "ok 2 0"

end Risch.Roots.T59
