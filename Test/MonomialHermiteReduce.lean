import Risch

/-!
# Tests for the Hermite reduction in `k(t)` (ADR 0005, P4)

The statements are proved in the library (`hermiteReduceM_spec`, `hermite_exists`). Here:

* a **runtime validation harness** `valid η f (g, h, r)`, which recomputes
  `f − (Dg + h + r)` and checks that `h` is simple and `r` reduced, all with gcds and
  remainders, run by `#guard` on the reduction's output over `ℚ` (with a computable zero
  derivation, so `t` is a monomial over the constants);
* **negative controls**: perturbed or swapped outputs, the trivial decompositions
  `(0, f, 0)` and `(0, 0, f)`, and a wrong `η`, each rejected by the harness, so it is not
  vacuous.
-/

namespace Risch.MonomialHermiteReduceTest

open Risch CompPoly CPolynomial Poly

/-- A computable zero derivation on `ℚ` (the project's scoped instance is noncomputable). -/
def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

instance : Differential ℚ := ⟨zeroDer⟩

def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray

def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩

/-- `D f` on `ℚ(t)` with `Dt = η`, by the quotient rule. -/
def derivR (η : Poly ℚ) (f : RatFn ℚ) : RatFn ℚ :=
  mk (polyDM η f.num * f.den - f.num * polyDM η f.den) (f.den * f.den)

/-- The validation harness: `f = Dg + h + r`, `h` simple, `r` reduced, denominators of
`g, h, r` dividing that of `f`. Runs in compiled code. -/
def valid (η : Poly ℚ) (f : RatFn ℚ) (ghr : RatFn ℚ × RatFn ℚ × RatFn ℚ) : Bool :=
  let (g, h, r) := ghr
  let e := (f - (derivR η g + h + r)).normalize
  let fd := f.normalize.den
  let hd := h.normalize.den
  let rd := r.normalize.den
  e.num == 0 &&
    gcdMonic hd (polyDM η hd) == 1 &&
    polyDM η rd % rd == 0 &&
    fd % g.normalize.den == 0 && fd % hd == 0 && fd % rd == 0

def run (η : Poly ℚ) (f : RatFn ℚ) : Bool := valid η f (RatFn.hermiteReduceM η f)

/-! Positive tests: the reduction's output passes. -/
-- `t = x` (`Dt = 1`): `1/x²`, `(x+1)/(x³(x−1)²)`, `1/(x²+1)²`
#guard run (P [1]) (mk (P [1]) (P [0, 0, 1]))
#guard run (P [1]) (mk (P [1, 1]) (P [0, 0, 0, 1, -2, 1]))
#guard run (P [1]) (mk (P [1]) (P [1, 0, 2, 0, 1]))
-- `exp` (`Dt = t`): `1/t²` (reduced), `1/(t²(t+1)²)`, `(t³+1)/(t(t−2)³)`
#guard run (P [0, 1]) (mk (P [1]) (P [0, 0, 1]))
#guard run (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1]))
#guard run (P [0, 1]) (mk (P [1, 0, 0, 1]) (P [0, -8, 12, -6, 1]))
-- `tan` (`Dt = 1 + t²`): `(1 − t)/t²`, `1/((t²+1)² t³)`
#guard run (P [1, 0, 1]) (mk (P [1, -1]) (P [0, 0, 1]))
#guard run (P [1, 0, 1]) (mk (P [1]) (P [0, 0, 0, 1, 0, 2, 0, 1]))
-- polynomials and zero
#guard run (P [0, 1]) (mk (P [1, 2, 3]) (P [1]))
#guard run (P [1]) (mk (P []) (P [1]))

/-! Expected shapes: for `exp`, `1/t²` is already reduced (`g = h = 0`); for `t = x`,
`1/x²` is `D(−1/x)` (`h = r = 0`). -/
#guard (RatFn.hermiteReduceM (P [0, 1]) (mk (P [1]) (P [0, 0, 1]))).1.num == 0
#guard (RatFn.hermiteReduceM (P [0, 1]) (mk (P [1]) (P [0, 0, 1]))).2.1.num == 0
#guard (RatFn.hermiteReduceM (P [1]) (mk (P [1]) (P [0, 0, 1]))).2.1.num == 0
#guard (RatFn.hermiteReduceM (P [1]) (mk (P [1]) (P [0, 0, 1]))).2.2.num == 0

/-! Negative controls: the harness rejects wrong decompositions. -/
-- `1/x²` for `t = x`: the trivial decompositions (`x²` is neither normal nor special)
#guard !valid (P [1]) (mk (P [1]) (P [0, 0, 1])) (0, mk (P [1]) (P [0, 0, 1]), 0)
#guard !valid (P [1]) (mk (P [1]) (P [0, 0, 1])) (0, 0, mk (P [1]) (P [0, 0, 1]))
-- the right `g` with the wrong sign
#guard !valid (P [1]) (mk (P [1]) (P [0, 0, 1])) (mk (P [1]) (P [0, 1]), 0, 0)
-- for `exp`, `1/(t²(t+1)²)`: `h` and `r` swapped (`t+1` is not special, `t²` not normal)
#guard let o := RatFn.hermiteReduceM (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1]))
  !valid (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1])) (o.1, o.2.2, o.2.1)
-- `g` perturbed by `t`
#guard let o := RatFn.hermiteReduceM (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1]))
  !valid (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1])) (o.1 + mk (P [0, 1]) (P [1]), o.2.1, o.2.2)
-- the output for one `η` checked against another (`Dt = t` vs `Dt = 1`)
#guard !valid (P [1]) (mk (P [1]) (P [0, 0, 1, 2, 1]))
  (RatFn.hermiteReduceM (P [0, 1]) (mk (P [1]) (P [0, 0, 1, 2, 1])))
-- adversarial: `g` gains `1/(t−1)` and `h = −D(1/(t−1))` compensates, so the identity
-- holds; rejected (`h` has denominator `(t−1)²`, not normal, and `g`'s denominator does
-- not divide `f`'s)
#guard !valid (P [1]) (mk (P [1]) (P [0, 0, 1]))
  (let g := mk (P [1]) (P [-1, 1]); (g + (RatFn.hermiteReduceM (P [1]) (mk (P [1]) (P [0, 0, 1]))).1,
    -(derivR (P [1]) g), 0))

/-! The proved statements, instantiated. -/
example (η : Poly ℚ) (f : RatFn ℚ) := RatFn.hermiteReduceM_spec η f
example (f : RatFunc ℚ) := hermite_exists (k := ℚ) (Polynomial.X ^ 2 + 1) f

end Risch.MonomialHermiteReduceTest
