import Risch

/-!
# ADR 0060 §11as: F-D6 lazily (`recombineL`) and `minPolyQ` by `findSome?` (signed off 2026-12-06)

* `recombineL = recombine` (the lemma), and the two computed side by side on Zassenhaus inputs: `x⁸ − 1` (four factors
  over ℚ, more mod `p`), `x⁴ − 10x² + 1` (irreducible over ℚ, splitting mod every prime: the recombination finds
  nothing and the loop stops early), and a product of two quartics.
* `factorQ` on them: the factor counts and the product.
* **Pre-test controls:** with monic lifts, a subset whose constant term does not divide `f(0)` fails `preOK`; a
  true factor's subset passes; a non-monic lift disables the test (`preOK = true`).
* `minPolyQ = ` its signed body (`minPolyQ_eq_headD`).
-/

open Risch CompPoly Risch.GC Risch.AlgC Risch.NumField

namespace Adr60S6aFac

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

def f8 : PQ := qL [-1, 0, 0, 0, 0, 0, 0, 0, 1]                 -- x⁸ − 1
def sd : PQ := qL [1, 0, -10, 0, 1]                            -- x⁴ − 10x² + 1 (Swinnerton-Dyer)
def pq : PQ := qL [1, 0, -10, 0, 1] * qL [2, 0, 0, 0, 1]       -- (x⁴ − 10x² + 1)(x⁴ + 2)

/-- Both recombinations at `factorSqf`'s prime and precision, side by side. -/
def both (m : PQ) : Bool :=
  let fz := (scaled m (scaleD m)).map (·.num)
  if h : (goodPrime fz).Prime then
    have _ : Fact (goodPrime fz).Prime := ⟨h⟩
    let p := goodPrime fz
    let k := precision p m.natDegree fz
    if hN : 1 < p ^ k then
      have _ : Fact (1 < p ^ k) := ⟨hN⟩
      let gs := berlekamp p (toFp p fz)
      let ls := henselAll p k gs.length fz gs
      recombineL (p ^ k) fz ls == recombine (p ^ k) fz ls
    else false
  else false

/-- The number of modular factors at `factorSqf`'s prime (the fixtures must exercise recombination). -/
def modCount (m : PQ) : ℕ :=
  let fz := (scaled m (scaleD m)).map (·.num)
  if h : (goodPrime fz).Prime then
    have _ : Fact (goodPrime fz).Prime := ⟨h⟩
    (berlekamp (goodPrime fz) (toFp (goodPrime fz) fz)).length
  else 0

#guard modCount f8 ≥ 4
#guard modCount sd ≥ 2
#guard modCount pq ≥ 3
#guard both f8
#guard both sd
#guard both pq

#guard (factorQ f8).length == 4
#guard (factorQ sd).length == 1
#guard (factorQ pq).length == 2
#guard expandF 1 (factorQ pq) == pq

example (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) :
    recombineL N fz lifts = recombine N fz lifts := recombineL_eq N fz lifts

-- pre-test controls, mod 101: lifts x − 2 and x − 3, f = (x − 2)(x − 5) = x² − 7x + 10
instance : Fact (1 < 101) := ⟨by decide⟩
def l1 : Poly (ZMod 101) := CPolynomial.X - CPolynomial.C 2
def l2 : Poly (ZMod 101) := CPolynomial.X - CPolynomial.C 3
def l3 : Poly (ZMod 101) := CPolynomial.C 2 * CPolynomial.X - CPolynomial.C 3   -- not monic
def fz2 : List ℤ := [10, -7, 1]
#guard preOK 101 [l1, l2] fz2 [0] = true          -- 2 ∣ 10: a true factor passes
#guard preOK 101 [l1, l2] fz2 [1] = false         -- 3 ∤ 10: rejected without forming the candidate
#guard preOK 101 [l1, l2] [9, 0, 1] [0] = false   -- 2 ∤ 9
#guard preOK 101 [l3] fz2 [0] = true              -- a non-monic lift disables the test

example (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (πj : Poly (NF P)) :
    M2.minPolyQ P πj =
      ((List.range (πj.natDegree * P.d + 1)).filterMap fun d => M2.minPolyAt P πj (d + 1)).headD pX :=
  M2.minPolyQ_eq_headD P πj

end Adr60S6aFac
