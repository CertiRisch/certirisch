import Risch.Jac.Defs

/-!
# ADR 0023's signed-off tests, part 1 (Appendix B): Cantor sanity, against the library

Appendix B part 1 of ADR 0023 (signed off 2026-11-12, v3 final; `~/scratch/adr23/TestsCantor.lean`),
verbatim except for this header; part 2 is `Test/JacSignedOff.lean`. Kept separate so that the
Cantor mutants (a wrong reduction step makes part 2's multiples explode) run against these cheap
guards alone (`notes/decisions/0023-mutants-cantor.json`). Split out of `Test/JacSignedOff.lean`
on 2026-11-19, with its import narrowed from `Risch.Jac.RunSpec` (equivalence-checked).
-/

namespace Risch.Jac.TestsCantor

open Risch Risch.Jac CompPoly

def cX : Poly ℚ := CPolynomial.X
def cC (q : ℚ) : Poly ℚ := CPolynomial.C q

/-! ## Cantor sanity over `ℚ` (PARI/GP: `exp/t4lib.gp`) -/

def P5 : Poly ℚ := cX ^ 5 - cX + 1
def D1 : MP ℚ := ⟨cX - 1, 1⟩
-- 2·((1,1) − ∞) = (x² − 2x + 1, 2x − 1)
#guard (cnsmul 2 P5 D1 2).u == cX ^ 2 - 2 * cX + 1
#guard (cnsmul 2 P5 D1 2).v == 2 * cX - 1
-- D1 + ι D1 = 0, and D1 − D1 = 0
#guard (cadd 2 P5 D1 D1.neg).u == 1
-- associativity on a sample: 3·D1 = D1 + 2·D1
#guard (cnsmul 2 P5 D1 3).u == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).u
#guard (cnsmul 2 P5 D1 3).v == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).v
-- validity of a computed multiple: `u ∣ P − v²`, `u` monic, `deg u ≤ g`
#guard ((P5 - (cnsmul 2 P5 D1 7).v * (cnsmul 2 P5 D1 7).v) % (cnsmul 2 P5 D1 7).u) == 0
#guard (cnsmul 2 P5 D1 7).u.leadingCoeff == 1
#guard decide ((cnsmul 2 P5 D1 7).u.natDegree ≤ 2)
-- KEEP (mutation M32): `n < 0` goes through `ι`: `(−2)·D1 = ι(2·D1)`
#guard (czsmul 2 P5 D1 (-2)).u == (cnsmul 2 P5 D1 2).u
#guard (czsmul 2 P5 D1 (-2)).v == -(cnsmul 2 P5 D1 2).v
-- the order mod 3 is 29 (t4)
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
def P5b : Poly (ZMod 3) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordMod 3 2 P5b ⟨CPolynomial.X - 1, 1⟩ 800 == some 29
-- v2, M-5: `ordMod` iterates (one `cadd` per step, early exit); at `p = 23`, v1's cap
-- `23^6 ≈ 1.5·10⁸` would have built that many list cells; the fuel is now the Weil-type bound
instance : Fact (Nat.Prime 23) := ⟨by decide⟩
def P5c : Poly (ZMod 23) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordFuel 23 2 == 1296
#guard (ordMod 23 2 P5c ⟨CPolynomial.X - 1, 1⟩ (ordFuel 23 2)).isSome
-- `citer` and `firstZero` agree with `cnsmul` on a sample, and `firstZero` finds the order
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u == (cnsmul 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 29).u == 1
#guard firstZero 2 P5b ⟨CPolynomial.X - 1, 1⟩ 28 0 MP.zero == none

end Risch.Jac.TestsCantor
