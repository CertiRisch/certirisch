import Risch.AlgC.M1.PrimeB
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 amendment E: the prime search, the bounds and `hsep`, against the library

Amendment E's guards (`~/scratch/adr54/amendE/Tests.lean`, which tested the draft's copies), moved
here against `Risch/AlgC/M1/PrimeB.lean` (review of M1f, M-2; rule 9b: each forgery found is a
permanent test), with the library-side guards of the review's `ProbeM1f.lean`:

* `basePt`, `taylorInv` (pinned on a non-symmetric Taylor matrix), `primeOKB`, `primeOfB` (the
  search starts after `B`; a wrong left inverse, a non-unit `y₀`, a non-integral `x₀` refused);
* E7's curve `y⁵ = x² + 11x + 1` (`d = g` must be checked; review M-1 of amendment E);
* M1-S12ᵇ's computable hypotheses together (amendment E review L-3);
* `witBound` covers the witnesses; `sepBound` refuses the `hsep` collision on `x² + 13x − 1` at
  `p = 173` and the strengthened clause's collision `x − 3` at `p = 7`, and accepts honest primes.

This file imports only `PrimeB` and F2's factor system, so the mutation spec
`notes/decisions/0054-mutants-amendE.json` can list `PrimeB.lean` as its draft (harness rule 10).
-/

namespace Risch.AlgC.M1.TestE
open CompPoly Risch.GC Risch.G5 Risch.NumField Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
/-- The Bézout pair `s·f + t·f′ = 1` (CompPoly's normalized xgcd). -/
def gwOf (f : PQ) : GoodW :=
  let bz := CPolynomial.normXgcd f (CPolynomial.derivative f) 0
  ⟨bz.2.1, bz.2.2⟩
def T1 : PQ := q [1, 0, 0, 1]
def T2 : PQ := q [1, 0, 0, 0, 0, 1]
-- the Bézout pairs pass
#guard (gwOf T1).s * T1 + (gwOf T1).t * CPolynomial.derivative T1 == 1
#guard (gwOf T2).s * T2 + (gwOf T2).t * CPolynomial.derivative T2 == 1
-- `y² = x³ + 1` at `basePt = (0, 1)`: the Taylor matrix is `[[1]]`; every prime `p ∉ {2, 3}` passes
#guard basePt (sup 2 T1) == some (0, 1)
#guard taylorInv 2 T1 0 1 == [[1]]
#guard primeOfB (sup 2 T1) T1 (gwOf T1) 0 1 0 100 == some 5
#guard primeOfB (sup 2 T1) T1 (gwOf T1) 0 1 10 100 == some 11
#guard primeOfB (sup 2 T1) T1 (gwOf T1) 0 1 0 2 == none          -- 1, 2: no D5 prime
-- `y² = x⁵ + 1` (genus 2) at `(0, 1)`: the answer passes every condition
#guard basePt (sup 2 T2) == some (0, 1)
#guard (primeOfB (sup 2 T2) T2 (gwOf T2) 0 1 0 100).isSome
#guard ((primeOfB (sup 2 T2) T2 (gwOf T2) 0 1 0 100).map (primeOKB 2 T2 (gwOf T2) 0 1)) == some true
-- negative controls: a non-unit `y₀` and a non-integral `x₀` are refused at the prime in question
#guard !primeOKB 2 T1 (gwOf T1) 2 3 3
#guard !primeOKB 2 T1 (gwOf T1) (1/5) 1 5
-- a wrong left inverse is refused (`leftInvP` reads `L·M ≡ I`)
#guard !leftInvP 5 [[2]] (taylorM 2 T1 0 1 1) 1
-- `witBound` covers the witnesses: on `y² = x³ + 1`'s support over `x² + 1` every prime past it passes
#guard (let s : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) (q [1, 0, 1])],
    Risch.AlgC.M1.fibreInfOf (sup 2 T1)⟩
  ((List.range 20).map fun i => witBound s + 1 + i).all fun p =>
    s.fins.all fun fw => fw.places.all fun w => polyInt p w.μ && polyInt p w.α && polyInt p (lget w.ys 0))
-- `leftInvP` decides: on `y² = x⁵ + 7` at `(2, 3)` the Taylor inverse has `13` in its denominators, so
-- `p = 13` passes every other condition and is refused; the search from `12` goes past it
def T3 : PQ := q [7, 0, 0, 0, 0, 1]
#guard nonWeier5 2 T3 2 3
#guard goodRed5 13 2 T3 (gwOf T3) && pInt 13 2 && pUnit 13 3
#guard !primeOKB 2 T3 (gwOf T3) 2 3 13
#guard ((primeOfB (sup 2 T3) T3 (gwOf T3) 2 3 12 100).map fun p => (decide (13 < p), primeOKB 2 T3 (gwOf T3) 2 3 p)) == some (true, true)
-- `y₀` must be a `p`-unit: `p = 3` is otherwise good at `(2, 3)` on `y² = x⁵ + 7`
#guard goodRed5 3 2 T3 (gwOf T3) && pInt 3 2 && !primeOKB 2 T3 (gwOf T3) 2 3 3
-- the search starts after `B` (`5` itself is a D5 prime on `y² = x³ + 1`)
#guard primeOfB (sup 2 T1) T1 (gwOf T1) 0 1 5 100 == some 7
-- the Taylor inverse is a left inverse (`L·W = I`), pinned on a non-symmetric `W`
#guard taylorInv 2 T3 2 3 == [[-41/13, 40/13], [-6, 3]]
#guard leftInvP 17 (taylorInv 2 T3 2 3) (taylorM 2 T3 2 3 2) 2
-- review M-1 (`TestsE7.lean`, adopted): E7 (`d = g` not checked) is reachable for `n ≥ 3`.
-- `y⁵ = x² + 11x + 1` at (0, 1): 11 is good except that the 2 Taylor columns are dependent mod 11
def T5 : PQ := q [1, 11, 1]
#guard goodRed5 11 5 T5 (gwOf T5) && pInt 11 0 && pUnit 11 1
#guard leftInvP 11 ((taylorInv 5 T5 0 1).take 1) (taylorM 5 T5 0 1 1) 1
#guard !primeOKB 5 T5 (gwOf T5) 0 1 11
#guard primeOfB (sup 5 T5) T5 (gwOf T5) 0 1 10 100 == some 31
-- review L-3 (`ProbeE.lean`'s last block, adopted): M1-S12ᵇ's computable hypotheses hold together on
-- y² = x³ + 1, basePt (0, 1), p = 5, the run's support ⟨[], fibreInfOf⟩ with D = 0 (N = 1)
def s1 : WSupp := ⟨[], Risch.AlgC.M1.fibreInfOf (sup 2 T1)⟩
#guard Risch.AlgC.M1.superM1 (sup 2 T1) && Risch.AlgC.M1.basePt (sup 2 T1) == some (0, 1)
#guard Risch.AlgC.M1.checkSuppP (sup 2 T1) s1 && checkMults s1 ⟨[], [0]⟩ && degW s1 ⟨[], [0]⟩ == 0
#guard primeOKB 2 T1 (gwOf T1) 0 1 5
-- amendment E item 6 (`hsep`): a prime past `witBound` with `goodRed5` and `hint` whose reduction
-- collides is refused by `sepBound`; an honest prime is accepted.
-- y² = x(x² + 14x − 1) over π = x² + 13x − 1 (disc 173): T ≡ X² mod π, two places μ = π, y(0) = ±X.
def T7 : PQ := q [0, -1, 14, 1]
def π7 : PQ := q [-1, 13, 1]
def s7 : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T7) π7],
  Risch.AlgC.M1.fibreInfOf (sup 2 T7)⟩
#guard Risch.AlgC.M1.superM1 (sup 2 T7) && Risch.AlgC.M1.checkSuppP (sup 2 T7) s7
#guard witBound s7 == 48 && goodRed5 173 2 T7 (gwOf T7) &&
  s7.fins.all fun fw => fw.places.all fun w => polyInt 173 w.μ && polyInt 173 w.α && polyInt 173 (lget w.ys 0)
-- the collision: π̄ = (x + 93)² mod 173, so both points of each place coincide
#guard [93 * 93 % 173, 2 * 93 % 173, 1] == [(-1 : ℤ) % 173, 13, 1]
#guard !decide (sepBound s7 T7 < 173)
-- the ℚ-side Bézout identity that `sepRed_of_sepBound` reduces holds
#guard (let P := piProd s7; let bz := CPolynomial.normXgcd P (CPolynomial.derivative P) 0;
  bz.2.1 * P + bz.2.2 * CPolynomial.derivative P == 1)
-- an honest prime: 967 > sepBound (959), with goodRed5
#guard sepBound s7 T7 == 959 && goodRed5 967 2 T7 (gwOf T7)
-- π = x² + x + 5 (disc −19) on y² = x³ + 1: p = 19 is already below witBound (176; `ratBound` sums
-- over every witness coefficient) and below sepBound
def π5 : PQ := q [5, 1, 1]
def s5 : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) π5],
  Risch.AlgC.M1.fibreInfOf (sup 2 T1)⟩
#guard Risch.AlgC.M1.checkSuppP (sup 2 T1) s5 && 19 ≤ witBound s5 && 19 ≤ sepBound s5 T1
-- SepRed's strengthened clause (2026-11-23): the collision case. π = x − 3 is coprime to f = x³ + 1
-- over ℚ (f(3) = 28) but π̄ ∣ f̄ mod 7; the run refuses 7 (sepBound 141; witBound 39 refuses it too)
def sC : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) (q [-3, 1])],
  Risch.AlgC.M1.fibreInfOf (sup 2 T1)⟩
#guard Risch.AlgC.M1.checkSuppP (sup 2 T1) sC && T1.eval 3 == 28 && goodRed5 7 2 T1 (gwOf T1) &&
  sepBound sC T1 == 141
-- ProbeM1f (the M1f review), library side: the collision case's honest control, a prime past both
-- bounds with `goodRed5`; and the non-vacuity block's computable hypotheses at `p = 17` (its
-- `ordRed` line is in `Test/M1OrdRed.lean`, which may import the order search)
#guard goodRed5 149 2 T1 (gwOf T1) && decide (max (witBound sC) (sepBound sC T1) < 149)
#guard !decide (sepBound sC T1 < 7)
def sB : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) (q [1, 1])],
  Risch.AlgC.M1.fibreInfOf (sup 2 T1)⟩
def mB : Mults := ⟨[[1]], [-1]⟩
#guard Risch.AlgC.M1.checkSuppP (sup 2 T1) sB && checkMults sB mB && degW sB mB == 0
#guard decide (max (witBound sB) (sepBound sB T1) < 17) && goodRed5 17 2 T1 (gwOf T1)
#guard sB.fins.all fun fw => fw.places.all fun w => polyInt 17 w.μ && polyInt 17 w.α && polyInt 17 (lget w.ys 0)
#guard sB.fins.all fun fw => polyInt 17 fw.π

end Risch.AlgC.M1.TestE
