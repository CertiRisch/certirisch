import Risch.GC.C5.Defs

/-!
# ADR 0065 C5a: the prime search skips `2` (a curve with good reduction at `2`)

`y³ = x` has good reduction at `2` (`goodRedC 2 = true`) but not at `3`; `primeSearchC` must return `5`. Its
`badBound` is about `7.7·10⁸` (every `n = 3` curve's carries `3¹⁶`), so a mutant that makes every prime bad searches
for a long time: this guard is kept apart from `Test/Adr65C5a.lean`, whose guards catch such mutants by value (ADR §17
build, the mutation table).
-/

namespace Adr65C5aSearchTests

open CompPoly Risch.GC Risch.GC.C5

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

def Cy3 : Curve := ⟨3, [oz [0, -1], 0, 0]⟩

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

#guard match Risch.GC.R2.absIrrDecide Cy3 with
  | .accept B mc Bi mci δ => goodRedC 2 Cy3 B mc Bi mci δ && primeSearchC Cy3 B mc Bi mci δ == some 5
  | _ => false

end Adr65C5aSearchTests
