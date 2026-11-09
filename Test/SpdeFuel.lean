import Risch

/-!
# Regression: SPDE's fuel in the RDE drivers (found while proving `rdeExp_spec`)

The drivers gave SPDE fuel `deg a + 2`. With `gcd(a, b) = 1` an SPDE step keeps `deg a` and lowers
the bound only by `deg a`, so a run can need about `B + 2` steps; the fuel ran out and the driver
answered `err` on solvable RDEs, at all three kinds of level. The fuel is now `B.toNat + 2` (each
non-terminal step lowers the bound by `deg qa ≥ 1`, and a negative bound exits without fuel).
-/

open Risch Risch.Exp Risch.Run

namespace Risch.Test.SpdeFuel

def x : Lvl 0 := Lvl.x 0
def tag {n : ℕ} {T : Tower n} : RdeOutX T → String
  | .sol _ => "sol" | .no => "no" | .undecided _ => "undecided" | .err => "err"

-- `ℚ(x)(eˣ)`: `y = θ⁸` solves `Dy + y/(2(θ − 1)) = g` (was `err`)
def TE : Tower 1 := Tower.base.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def f0 : Lvl 1 := 1 / (2 * (θ - 1))
def g0 : Lvl 1 := TE.D (θ ^ 8) + θ ^ 8 / (2 * (θ - 1))
#guard TE.D (θ ^ 8) + f0 * θ ^ 8 = g0
#guard match rdeX TE f0 g0 with | .sol y => decide (TE.D y + f0 * y = g0) | _ => false

-- `ℚ(x)`: `y = x¹⁰` (was `err`)
#guard match rdeX Tower.base (1 / (2 * x)) (Tower.base.D (x ^ 10) + x ^ 10 / (2 * x)) with
  | .sol y => decide (Tower.base.D y + 1 / (2 * x) * y = Tower.base.D (x ^ 10) + x ^ 10 / (2 * x))
  | _ => false

-- `ℚ(x)(log x)`: `y = t⁸` (was `err`)
def TL : Tower 1 := Tower.base.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
#guard tag (rdeX TL (1 / (2 * (t - 1))) (TL.D (t ^ 8) + t ^ 8 / (2 * (t - 1)))) = "sol"

-- controls: unsolvable RDEs stay `no` (`Dy = 1/x` over `ℚ(x)`; `Dy = eˣ/x` over `ℚ(x)(eˣ)`)
#guard tag (rdeX Tower.base 0 (1 / x)) = "no"
#guard tag (rdeX TE 0 (θ / Lvl.up x)) = "no"
-- and the same-shape RDE `Dy + y/(2(θ−1)) = 1/θ` is solvable: its answer passes substitution
#guard match rdeX TE f0 (1 / θ) with | .sol y => decide (TE.D y + f0 * y = 1 / θ) | _ => false

/-! ### Weak normalization's positive integer roots (found while proving `rdeLog_spec`)

The weak-normalization producer took the roots of `r₀` from the fast finder only. With residues
`1` and `1/P` (`P` the primorial of the finder's earlier primes) it found none, kept the first-pass
witness, whose check then failed: `err` at `ℚ(x)` and at a log level. It now adds the complete
`rationalRoots` on the deflated rest (fast inputs unchanged: the controls above). Since ADR 0007's
option 2 the fast finder is complete, so that fallback is not reached here. -/

def P : ℕ := ((List.range 2000).filter Nat.Prime).prod
def Pq : Lvl 1 := ((P : ℚ) : Lvl 1)
def X : Lvl 1 := Lvl.up x
def F : Lvl 1 := 1 / (X * t) + 1 / (Pq * X * (t - 1))
-- the earlier fast finder missed both roots of `(z − 1)(P·z − 1)` (it found them for `2`); since
-- ADR 0007's option 2 it is complete and finds both (was `= []`; rule 14, ADR 0007 option 2 record)
#guard (Poly.fastRationalRoots ((CompPoly.CPolynomial.X - 1) *
  (CompPoly.CPolynomial.C (P : ℚ) * CompPoly.CPolynomial.X - 1))).length = 2
#guard (Poly.fastRationalRoots ((CompPoly.CPolynomial.X - 1) *
  (CompPoly.CPolynomial.C (2 : ℚ) * CompPoly.CPolynomial.X - 1))).length = 2
-- The full driver run on `F` is not a test here (it was infeasible before option 2: the complete
-- finder had to factor the 843-digit `P`). Its correctness is the totality proof of the drivers
-- (`rdeX_ne_err`), not this file.

end Risch.Test.SpdeFuel
