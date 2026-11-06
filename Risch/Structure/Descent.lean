import Risch.Structure.Check

/-!
# The descent stages for S1 (ADR 0006, the 9.3.1 timebox; signed off 2026-11-06)

The three stage statements of Appendix C, unchanged: `exp_step_descent` (T0),
`log_step_descent` (T1) and `combQ_snoc_theta` (T2). Proofs are added stage by stage.
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

namespace Risch

/-! ## Descent stages for S1 (the 9.3.1 timebox, T0–T2; v5, for sign-off before T0)

S1 is proved by induction on the top step. Each stage statement takes S1's hypothesis
`N·Dv = Du/u` at level `n+1`, over a regular `T.snoc s`, and returns the form of `v` (and of `u`
when `u ≠ 0`) one level down, with a descended equation in S1's own shape, so that the induction
hypothesis applies to it directly. -/

/-- **T0: the exp step** (open risk 3). Over a regular `T.snoc (exp b)`: `v` lies in the level
below, `u` is `w·tᵉ` up to the lift, and `v₀ − (e/N)·b` satisfies S1's hypothesis one level down
**with the same `N`** and `u₀ = w`. In S1's induction, `r_n = −e/N`.

Both hypotheses are needed: with `N = 0`, `v = t` on `ℚ(x)(eˣ)` satisfies `0·Dv = D1/1` but
`t ∉ up(ℚ(x))`; over the irregular `exp 0` (`t′ = 0`), `v = t`, `N = 1`, `u = 1` satisfies it too,
with the same failure. -/
theorem exp_step_descent {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.exp b)).D v = (T.snoc (.exp b)).D u / u) :
    ∃ (v₀ w : Lvl n) (e : ℤ), v = Lvl.up v₀ ∧ w ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up w * Lvl.t n ^ e) ∧
      (N : Lvl n) * T.D (v₀ - (((e : ℚ) / N : ℚ) : Lvl n) * b) = T.D w / w := sorry

/-- **T1: the log step, tracked** (open risk 1). Over a regular `T.snoc (log u0)`: `v = c·t + v₀`
with `c ∈ ℚ`, `u` lies in the level below, and `v₀` satisfies S1's hypothesis one level down
**with `N` multiplied by `c`'s denominator** (`M = c.den·N`) and `u₀ = u₁^{c.den}·u0^{−N·c.num}`.
In S1's induction, `r_n = −c`.

Both hypotheses are needed: with `N = 0`, `v = t²` on `ℚ(x)(log x)` satisfies `0·Dv = D1/1` but is
not `c·t + v₀`; over the irregular `log 1` (`t′ = 0`), `v = t²`, `N = 1`, `u = 1` satisfies it
too, with the same failure. -/
theorem log_step_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.log u0 hu0)).D v = (T.snoc (.log u0 hu0)).D u / u) :
    ∃ (c : ℚ) (v₀ u₁ : Lvl n), v = (c : Lvl (n + 1)) * Lvl.t n + Lvl.up v₀ ∧ u₁ ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up u₁) ∧
      ((((c.den : ℤ) * N : ℤ)) : Lvl n) * T.D v₀ =
        T.D (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) /
          (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) := sorry

/-- **T2: the θ bookkeeping** (open risk 2). The top sum splits into the lifted sum below and the
top step's term; `(T.snoc s).theta (Fin.last n)` is `t` for a log step and `up b` for an exp step
(by definition). -/
theorem combQ_snoc_theta {n : ℕ} (T : Tower n) (s : Step n) (r : Fin n → ℚ) (c : ℚ) :
    combQ (Fin.snoc r c : Fin (n + 1) → ℚ) (T.snoc s).theta =
      Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) := sorry

end Risch
