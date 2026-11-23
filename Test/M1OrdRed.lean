import Risch.AlgC.M1.OrdRedComp
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 M1f: `#guard`s on the real `ordRed` (M20 debt)

`ordRed` computes the order of a reduced degree-0 divisor class mod `p` (the fixed-denominator
linear system over `ZMod p`, `Risch/AlgC/M1/OrdRedComp.lean`). Its soundness on the real body is
`ordRed_sound` (`Risch/AlgC/M1/OrdRedFib.lean`). These guards check the computed values on
`y² = x³ + 1`, whose rational points `(−1, 0)`, `(0, ±1)`, `(2, ±3)` have orders 2, 3, 6, and the
negative controls: too little fuel answers `none`, and a divisor of nonzero degree answers `none`.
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

end Risch.AlgC.M1.TestOrdRed
