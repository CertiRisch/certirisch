import Risch

/-!
# The lawful fast resultant (lead's decision 1, 2026-11-04; ADR 0005 "P10c status 13")

`fracRes` (the `FastResultant (Frac K)` instance) evaluates in `x`, takes resultants over `K` and
interpolates. Its law `fracRes_eq` is proved; these tests check it on degenerate inputs, show the
checks reject forged denominators, and show the degree bound is needed.

* **Agreement** with `Poly.resultantMN` over `ℚ(x)` and over `ℚ(x)(t)` (level 1, where the inner
  resultant is itself `fracRes`), including zero, constant, and repeated-factor inputs, sizes
  above the degrees, and `m = n = 0`.
* **Negative controls (rule 9b):** `clearOk` rejects `L = 0`, an `L` missing a denominator factor,
  and an `L` that clears all but one coefficient. One point fewer than `D + 1` (the degree bound)
  gives a wrong value, so the bound is not slack.
* **Timing:** fuzz case 21's twelve evaluations (v0.5 review; about 40 minutes with the Euclidean
  resultant) in well under a second. `R(2) = 0` (2 is a residue) and `R(3) ≠ 0`. Timed in
  `scripts/run_tests.py` (budget 120 s).
-/

namespace Risch.Test.FastResultant

open Risch Risch.Run CompPoly

abbrev Q := Frac ℚ
def x : Q := Frac.X
def P (l : List Q) : Poly Q := (l.zipIdx.map fun (c, i) => CPolynomial.C c * CPolynomial.X ^ i).sum

/-- `fracRes` against the Euclidean resultant. -/
def agree (f g : Poly Q) (m n : ℕ) : Bool := fracRes f g m n == Poly.resultantMN f g m n

-- generic coefficients in `ℚ(x)`
def f₁ : Poly Q := P [x, 1 / (x + 1), x ^ 2 - 3]
def g₁ : Poly Q := P [1 / x, 2, (x - 1) / (x ^ 2 + 1)]
#guard agree f₁ g₁ 2 2
#guard agree f₁ g₁ 3 4          -- sizes above the degrees
#guard agree g₁ f₁ 2 2
-- the answer is a genuine rational function
#guard (fracRes f₁ g₁ 2 2).1.den.natDegree > 0
-- degenerate inputs
#guard agree 0 g₁ 2 2
#guard agree f₁ 0 2 2
#guard agree 0 0 0 0
#guard agree 0 0 1 1
#guard agree (P [x]) (P [1 / x]) 0 0
#guard agree (P [x]) g₁ 0 2
#guard agree f₁ (P [x + 1]) 2 0
#guard agree (P [x, 1]) (P [x, 1]) 1 1            -- common root: resultant 0
#guard fracRes (P [x, 1]) (P [x, 1]) 1 1 = 0
#guard agree (f₁ * f₁) (f₁ * g₁) 4 4              -- repeated factor, common factor
#guard fracRes (f₁ * f₁) (f₁ * g₁) 4 4 = 0
#guard agree (P [0, 0, x]) (P [1, x]) 2 1         -- zero coefficients
-- level 1: coefficients in `ℚ(x)(t)`, inner resultants by `fracRes` over `ℚ(x)`
abbrev Q1 := Frac Q
def t : Q1 := Frac.X
def X1 : Q1 := Frac.C x
def P1 (l : List Q1) : Poly Q1 :=
  (l.zipIdx.map fun (c, i) => CPolynomial.C c * CPolynomial.X ^ i).sum
def f₂ : Poly Q1 := P1 [t - X1, 1 / t, X1]
def g₂ : Poly Q1 := P1 [1 / (t + X1), t ^ 2]
#guard fracRes f₂ g₂ 2 1 == Poly.resultantMN f₂ g₂ 2 1
#guard fracRes g₂ f₂ 1 2 == Poly.resultantMN g₂ f₂ 1 2

/-! ## Negative controls: forged common denominators -/

#guard clearOk (commonDen f₁) f₁                          -- control: the computed one passes
#guard !clearOk 0 f₁                                       -- `L = 0`
#guard !clearOk (CPolynomial.X : Poly ℚ) f₁               -- misses `x + 1`
#guard !clearOk (CPolynomial.X : Poly ℚ) g₁               -- misses `x² + 1`
#guard !clearOk (CPolynomial.X ^ 2 + 1 : Poly ℚ) g₁       -- misses `x`
#guard !clearOk (CPolynomial.X * (CPolynomial.X + 1) : Poly ℚ) g₁   -- misses `x² + 1`
#guard clearOk (CPolynomial.X * (CPolynomial.X + 1) * 7 : Poly ℚ) f₁ -- a multiple is fine

/-- The routine with one evaluation point fewer than the degree bound requires. -/
def fracResShort (f g : Poly Q) (m n : ℕ) : Q :=
  let Lf := commonDen f
  let Lg := commonDen g
  let D := n * xDeg Lf f + m * xDeg Lg g
  let R : Poly ℚ := CPolynomial.CLagrange.interpolate (Finset.range D) (fun j : ℕ => (j : ℚ))
    (fun j : ℕ => FastResultant.res (evalCleared Lf f (j : ℚ)) (evalCleared Lg g (j : ℚ)) m n)
  ofP R / (ofP Lf ^ n * ofP Lg ^ m)

-- dense coefficients of `x`-degree 1: the cleared resultant has `x`-degree `D = 2·1 + 2·1 = 4`,
-- so the bound is attained: `D` points give a wrong value, `D + 1` (`fracRes`) the right one
def f₃ : Poly Q := P [x + 3, 2 * x - 1, x + 1]
def g₃ : Poly Q := P [x + 7, x - 5, 3 * x + 2]
#guard (fracRes f₃ g₃ 2 2).1.num.natDegree = 4
#guard agree f₃ g₃ 2 2
#guard fracResShort f₃ g₃ 2 2 != Poly.resultantMN f₃ g₃ 2 2

/-! ## Proved agreement (the law) -/

example (f g : Poly Q) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    FastResultant.res f g m n = Poly.resultantMN f g m n := FastResultant.res_eq f g m n hf hg

example (a B d : Poly Q) : rtResultantF a B d = rtResultantM a B d := rtResultantF_eq a B d

/-! ## Timing: fuzz case 21 (v0.5 review) -/

def T0 : Tower 0 := Tower.base
def xl : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log xl (Lvl.x_ne_zero 0))
def tl : Lvl 1 := Lvl.t 0
def Xl : Lvl 1 := Lvl.up xl
def η₀ : Lvl 0 := T0.D xl / xl

/-- Case 21: `−½·D(t − x)/(t − x) + 2·D(t² + x)/(t² + x) + ⅔·(1/x)·1/(t³ − 2)`. -/
def g21 : Lvl 1 :=
  (-1/2 : Lvl 1) * (T1.D (tl - Xl) / (tl - Xl)) + (2/1 : Lvl 1) * (T1.D (tl ^ 2 + Xl) / (tl ^ 2 + Xl))
    + (2/3 : Lvl 1) * ((1 / Xl) * (1 / (tl ^ 3 - 2)))

def R21 : Poly (Lvl 0) :=
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  (logInputs η₀ g21).2.2.2

#guard R21.natDegree ≤ 6
#guard R21.eval 2 = 0          -- 2 is a residue (of `2·Dlog(t² + x)`)
#guard R21.eval 3 ≠ 0

end Risch.Test.FastResultant
