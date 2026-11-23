import Risch.AlgC.M1.OrdRedComp
import Risch.AlgC.M1.PrimeB
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 M1f: `#guard`s on the real `ordRed` (M20 debt)

`ordRed` computes the order of a reduced degree-0 divisor class mod `p` (the fixed-denominator
linear system over `ZMod p`, `Risch/AlgC/M1/OrdRedComp.lean`). Its soundness on the real body is
`ordRed_sound` (`Risch/AlgC/M1/OrdRedFib.lean`). These guards check the computed values on
`y² = x³ + 1`, whose rational points `(−1, 0)`, `(0, ±1)`, `(2, ±3)` have orders 2, 3, 6, and the
negative controls: too little fuel answers `none`, and a divisor of nonzero degree answers `none`.

At the run's own primes and fuel (review of M1f, M-1 and L-1): past `witBound` and `sepBound`, with
`goodRed5`, and `fuel = ordFuel`, on `y² = x³ + 1` at `p = 17` and on the genus-2 curve
`y² = x⁵ + 1` at `p = 17` and `p = 101` (`ordFuel 101 2 5 ≈ 4.2·10⁸`, where the strict
`List.range` search ran out of memory; the lazy search stops at the order found).
-/
open CompPoly Risch.GC Risch.G5 Risch.AlgC.M1

namespace Risch.AlgC.M1.TestOrdRed

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def T1 : PQ := q [1, 0, 0, 1]
/-- `y² = x³ + 1`: the branch place over `x + 1` (the point `(−1, 0)`). -/
def sB : WSupp := ⟨[fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) (q [1, 1])], fibreInfOf (sup 2 T1)⟩
/-- `y² = x³ + 1`: the two unramified places over `x` (the points `(0, ±1)`). -/
def sU : WSupp := ⟨[fibreOf Risch.AlgC.F2.factorSystemNF (sup 2 T1) (q [0, 1])], fibreInfOf (sup 2 T1)⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! The data: one branch place (`e = 2`), two unramified places over `x`. -/
#guard sB.fins.map (fun fw => fw.places.map (·.e)) == [[2]]
#guard sU.fins.map (fun fw => fw.places.map (·.e)) == [[1, 1]]

/-! `(−1, 0) − ∞` has order 2, at several primes. -/
#guard ordRed 5 (sup 2 T1) sB ⟨[[1]], [-1]⟩ 20 == some 2
#guard ordRed 7 (sup 2 T1) sB ⟨[[1]], [-1]⟩ 20 == some 2
#guard ordRed 11 (sup 2 T1) sB ⟨[[1]], [-1]⟩ 20 == some 2

/-! `(0, ±1) − ∞` has order 3 (both places, whichever the factor system lists first). -/
#guard ordRed 5 (sup 2 T1) sU ⟨[[1, 0]], [-1]⟩ 20 == some 3
#guard ordRed 7 (sup 2 T1) sU ⟨[[0, 1]], [-1]⟩ 20 == some 3
/-! `(0, 1) − (0, −1)` has order 3. -/
#guard ordRed 7 (sup 2 T1) sU ⟨[[1, -1]], [0]⟩ 20 == some 3
/-! `(0, 1) + (0, −1) − 2∞ = div x` is principal: order 1. -/
#guard ordRed 7 (sup 2 T1) sU ⟨[[1, 1]], [-2]⟩ 20 == some 1
/-! `2·(−1, 0) − 2∞ = div (x + 1)`: order 1. -/
#guard ordRed 7 (sup 2 T1) sB ⟨[[2]], [-2]⟩ 20 == some 1

/-! Negative controls: fuel below the order answers `none` (the search does not stop early), and
a divisor of nonzero degree is never principal. -/
#guard ordRed 7 (sup 2 T1) sB ⟨[[1]], [-1]⟩ 1 == none
#guard ordRed 7 (sup 2 T1) sU ⟨[[1, 0]], [-1]⟩ 2 == none
#guard ordRed 7 (sup 2 T1) sU ⟨[[1, 0]], [-1]⟩ 3 == some 3
#guard ordRed 7 (sup 2 T1) sB ⟨[[1]], [0]⟩ 20 == none
#guard ordRed 7 (sup 2 T1) sU ⟨[[1, 0]], [0]⟩ 20 == none

/-! ### At the run's primes and fuel (review of M1f, M-1 and L-1) -/

def gwOf (f : PQ) : GoodW :=
  let bz := CPolynomial.normXgcd f (CPolynomial.derivative f) 0
  ⟨bz.2.1, bz.2.2⟩

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! L-1: `y² = x³ + 1`, `(−1, 0) − ∞`, at `p = 17 > max (witBound, sepBound) = 14`, with every
computable hypothesis of `ordRed_sound`/`ordRed_complete` (their non-vacuity). -/
def mB : Mults := ⟨[[1]], [-1]⟩
#guard checkSuppP (sup 2 T1) sB && checkMults sB mB && degW sB mB == 0
#guard witBound sB == 8 && sepBound sB T1 == 14 && goodRed5 17 2 T1 (gwOf T1)
#guard sB.fins.all fun fw => polyInt 17 fw.π &&
  fw.places.all fun w => polyInt 17 w.μ && polyInt 17 w.α && polyInt 17 (lget w.ys 0)
#guard ordFuel 17 2 3 == 38 && ordRed 17 (sup 2 T1) sB mB (ordFuel 17 2 3) == some 2

/-! M-1: genus 2, `y² = x⁵ + 1`. `(−1, 0) − ∞` has order 2, `(0, ±1) − ∞` order 5. -/
def T5 : PQ := q [1, 0, 0, 0, 0, 1]
def C5 : Curve := sup 2 T5
def s5 : WSupp := ⟨[fibreOf Risch.AlgC.F2.factorSystemNF C5 (q [1, 1])], fibreInfOf C5⟩
def s5u : WSupp := ⟨[fibreOf Risch.AlgC.F2.factorSystemNF C5 (q [0, 1])], fibreInfOf C5⟩
#guard superM1 C5 && supGenus 2 5 == 2
#guard checkSuppP C5 s5 && checkMults s5 mB && degW s5 mB == 0
#guard checkSuppP C5 s5u && checkMults s5u ⟨[[1, 0]], [-1]⟩ && degW s5u ⟨[[1, 0]], [-1]⟩ == 0
#guard witBound s5 == 8 && sepBound s5 T5 == 14 && witBound s5u == 12 && sepBound s5u T5 == 17
#guard goodRed5 17 2 T5 (gwOf T5) && goodRed5 101 2 T5 (gwOf T5)
#guard ordFuel 17 2 5 == 338724 && ordRed 17 C5 s5 mB (ordFuel 17 2 5) == some 2
#guard ordFuel 101 2 5 == 416404836 && ordRed 101 C5 s5 mB (ordFuel 101 2 5) == some 2
#guard ordRed 101 C5 s5u ⟨[[1, 0]], [-1]⟩ (ordFuel 101 2 5) == some 5
#guard ordRed 101 C5 s5u ⟨[[0, 1]], [-1]⟩ (ordFuel 101 2 5) == some 5
-- control: one step short of the order answers `none`
#guard ordRed 101 C5 s5u ⟨[[1, 0]], [-1]⟩ 4 == none

end Risch.AlgC.M1.TestOrdRed
