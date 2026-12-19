import Risch.GC.C6c4.Total
import Risch.GC.C6c3b.InfExp
import Risch.GC.C6c3b.FacProd

/-!
# ADR 0065 C6c-3b G1: `goodRedCK` and `infExp` (the 9-curve probe and its two controls; rules 9, 9b); A1: `facZp_prod`

`infExp_red_eq` (`Risch/GC/C6c3b/InfExp.lean`): behind `goodRedCK`, the reduced curve keeps `infExp`. The probe
(`~/scratch/adr65/c6c/d3b/g1/G1.lean`, output `G1.out`, unchanged here as `#guard`s) runs the accepting decision
`R2.absIrrDecide` on `yⁿ = T` and reports `(goodRedCK, C.infExp, C₀.infExp)` at `p`.

* Nine curves whose leading coefficient vanishes mod `p` (the degree of `T` drops on reduction): `goodRedCK` is false
  on every one (in six of them `infExp` also changes, so by the lemma it must be false there).
* Two controls with no drop (`y² = x³ + 1` at 5, `y⁴ = x² + 1` at 7): `goodRedCK` is true and `infExp` is unchanged,
  so the gate is not vacuous on these shapes.

Negative control (scratch, not committed): two guards flipped give exactly two `#guard` errors.
-/

set_option autoImplicit false

namespace C6c3bG1
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.GC.C6
open Risch.GC.K (DegOnePrime)

def X : CPolynomial ℚ := CPolynomial.X
def Rp (p : ℕ) : DegOnePrime ℚ := Risch.K0.G5C.Rp p

/-- For `yⁿ = T`, at prime `p`: `(goodRedCK?, infExp over ℚ, infExp of the reduced curve)`, when the decision
accepts. -/
def probe (n : ℕ) (T : CPolynomial ℚ) (p : ℕ) [hp : Fact p.Prime] : Option (Bool × ℕ × Option ℕ) :=
  letI : Fact (Rp p).p.Prime := hp
  let C : Curve ℚ := ⟨n, (-T) :: List.replicate (n - 1) 0⟩
  match R2.absIrrDecide C with
  | .accept B mc Bi mci δ =>
    some (goodRedCK (Rp p) C B mc Bi mci δ, C.infExp, (redCK (Rp p) C).map Curve.infExp)
  | _ => none

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ## The leading coefficient is divisible by `p`: the degree drops, `goodRedCK` is false -/

#guard probe 2 (3 * X ^ 5 + X ^ 3 + 1) 3 == some (false, 3, some 2)
#guard probe 2 (3 * X ^ 4 + X ^ 3 + 1) 3 == some (false, 2, some 2)
#guard probe 2 (5 * X ^ 6 + X ^ 4 + X + 1) 5 == some (false, 3, some 2)
#guard probe 3 (3 * X ^ 4 + X + 1) 3 == some (false, 2, some 1)
#guard probe 3 (7 * X ^ 5 + X ^ 4 + 1) 7 == some (false, 2, some 2)
#guard probe 4 (5 * X ^ 3 + X ^ 2 + 1) 5 == some (false, 1, some 1)
#guard probe 4 (3 * X ^ 2 + 2) 3 == some (false, 1, some 0)
#guard probe 2 (3 * X ^ 3 + X ^ 2 + 1) 3 == some (false, 2, some 1)
#guard probe 2 (3 * X ^ 3 + X + 1) 3 == some (false, 2, some 1)

/-! ## Controls: no drop, `goodRedCK` is true and `infExp` is unchanged -/

#guard probe 2 (X ^ 3 + 1) 5 == some (true, 2, some 2)
#guard probe 4 (X ^ 2 + 1) 7 == some (true, 1, some 1)

end C6c3bG1

/-! ## A1 `facZp_prod`: Berlekamp keeps the product on non-squarefree inputs

`facZp_prod` (`Risch/GC/C6c3b/FacProd.lean`) holds for every monic `g` of degree `≥ 1` over `𝔽_p`, squarefree or not.
On four non-squarefree inputs over `𝔽₅` and `𝔽₃` (one a cube with zero derivative) the factors multiply back to `g`,
are monic of positive degree, and are not all irreducible (`(x + 1)²` stays a factor of `g1`): so the product
invariant is the only thing that survives without squarefreeness, as the lemma says.

Negative control (scratch, not committed): replacing `g4` by `g1` on the right of its product guard gives exactly
one `#guard` error.
-/

namespace C6c3bA1
open CompPoly Risch Risch.GC

def X3 : Poly (ZMod 3) := CPolynomial.X
def X5 : Poly (ZMod 5) := CPolynomial.X

def g1 : Poly (ZMod 5) := (X5 + 1) ^ 2 * (X5 ^ 2 + 2) * (X5 + 3)
def g2 : Poly (ZMod 3) := (X3 ^ 3 - X3 + 1) ^ 3
def g3 : Poly (ZMod 3) := (X3 + 1) ^ 4 * (X3 ^ 2 + 1) ^ 2 * X3
def g4 : Poly (ZMod 5) := (X5 ^ 2 + 2) ^ 5 * (X5 + 4) ^ 3

/-- Monic factors of positive degree. -/
def good {p : ℕ} [Fact p.Prime] (L : List (Poly (ZMod p))) : Bool :=
  L.all fun g => g.leadingCoeff == 1 && decide (1 ≤ g.natDegree)

#guard (Risch.GC.C6c.Ord.facZp 5 g1).prod == g1
#guard (Risch.GC.C6c.Ord.facZp 3 g2).prod == g2
#guard (Risch.GC.C6c.Ord.facZp 3 g3).prod == g3
#guard (Risch.GC.C6c.Ord.facZp 5 g4).prod == g4
#guard good (Risch.GC.C6c.Ord.facZp 5 g1) && good (Risch.GC.C6c.Ord.facZp 3 g2) &&
  good (Risch.GC.C6c.Ord.facZp 3 g3) && good (Risch.GC.C6c.Ord.facZp 5 g4)
-- not a factorization into irreducibles: `(x + 1)²` is one factor of `g1`
#guard (Risch.GC.C6c.Ord.facZp 5 g1).contains ((X5 + 1) ^ 2)
#guard (Risch.GC.C6c.Ord.facZp 5 g1).length == 3

end C6c3bA1
