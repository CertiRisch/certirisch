import Risch
/-!
# ADR 0066, stop trigger A6cd-S2: does `checkTowerIntegral` accept the vacuous conjugate pair?

The control certificate for A6c's forced θ-jump: the run's certificate on `e = x`, plus the root sum
`Σ_{α² + 1 = 0} α·log x` (`R = z² + 1`, `S = x`). Its contribution is `(Σα)·x′/x = 0`, and its
argument `x` has a real zero at `0`, where the integrand is analytic, with non-real `α = ±i`.
Field order of `RootSumG`: `R, S, u, v, A, B, Q, e, g, H`.
-/
open Risch Risch.Run Risch.Build CompPoly CPolynomial

def PQ (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def PL {n : ℕ} (l : List (Lvl n)) : Poly (Lvl n) := CPolynomial.ofArray l.toArray

/-- `R = z² + 1`, `S = x`; `1·R + (−z/2)·R′ = 1`; `S·1 − x = R·0`; `1·z·(dz S)·1 = z = g + R·0`. -/
def rsPair (n : ℕ) : RootSumX n :=
  ⟨PQ [1, 0, 1], PL [Lvl.x n], PQ [1], PQ [0, -1/2], PL [1], Lvl.x n, 0, 1, PL [0, 1], 0⟩

/-- Negative control: `R = z² − z + 1` (non-real roots, `Σα = 1`), honest evidence:
`(4/3)·R + (1/3 − 2z/3)·R′ = 1`. Contribution `1/x ≠ 0`. -/
def rsSum1 (n : ℕ) : RootSumX n :=
  ⟨PQ [1, -1, 1], PL [Lvl.x n], PQ [4/3], PQ [1/3, -2/3], PL [1], Lvl.x n, 0, 1, PL [0, 1], 0⟩

/-- Negative control (forgery): `rsPair` claiming `g = 0`, `H = 0` (zero contribution by fiat). -/
def rsForgedG (n : ℕ) : RootSumX n :=
  ⟨PQ [1, 0, 1], PL [Lvl.x n], PQ [1], PQ [0, -1/2], PL [1], Lvl.x n, 0, 1, 0, 0⟩

/-- The run's certificate on `x` with `rs n` prepended to its root sums, checked. -/
def ctlWith (rs : ∀ n, RootSumX n) : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      checkTowerIntegral o.T o.top ⟨c.v, c.logs, rs o.n :: c.roots⟩
  | _ => false

-- interpreted, at level 0, piece by piece
#guard rootSumOk Tower.base (rsPair 0)
#guard contrib Tower.base (rsPair 0) == 0
#guard rootSumOk Tower.base (rsSum1 0)                 -- evidence fine ...
#guard contrib Tower.base (rsSum1 0) == 1 / Lvl.x 0    -- ... contribution 1/x
#guard !rootSumOk Tower.base (rsForgedG 0)
-- the run's certificate with each added
#guard ctlWith rsPair
#guard !ctlWith rsSum1
#guard !ctlWith rsForgedG

/-- **A6cd-S2: accepted.** -/
theorem ctlConj_ok : ctlWith rsPair = true := by decide +kernel
/-- Negative control: the same shape with `Σα = 1` is refused (the identity fails). -/
theorem ctlSum1_rej : ctlWith rsSum1 = false := by decide +kernel
/-- Negative control: the pair with forged `g = 0` is refused (the evidence fails). -/
theorem ctlForgedG_rej : ctlWith rsForgedG = false := by decide +kernel

#print axioms ctlConj_ok
#print axioms ctlSum1_rej
#print axioms ctlForgedG_rej
