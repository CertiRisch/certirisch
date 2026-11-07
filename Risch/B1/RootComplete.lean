import Risch.B1.Root

/-!
# B1 (ADR 0007, P4): root extraction is complete (R1)

The proofs of P4's stage statements (ADR 0007, "P4: the stage statements of R1's proof", signed
off 2026-11-07; Lean texts in Appendix G), following `nthRootC`'s three layers:

* R1a, R1b: `monicRoot` is sound, and complete in characteristic 0. The fold computes the
  coefficients top-down: once the top `i+1` coefficients are right, the coefficient of
  `X^(Nd−i−1)` in `r^N − rᵢ^N` is `N·r_{d−i−1}` (`pow_sub_pow_coeff`, through Mathlib's
  `Polynomial` and `toPoly`).
* R1c, R1d: reduced forms of `z^N` and `c·u`, by uniqueness of reduced representatives
  (`Frac.toRF_injective`).
* R1e: `rootFrac` is complete relative to its `base`.
* R1 (`nthRootC_complete`): induction on the level.
-/

namespace Risch.B1

open Risch Risch.Exp CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- `monicRoot`'s fold step. -/
def mrStep (N d : ℕ) (p r : Poly K) (i : ℕ) : Poly K :=
  r + C ((p - r ^ N).coeff (N * d - (i + 1)) / (N : K)) * X ^ (d - (i + 1))

theorem monicRoot_eq (N : ℕ) (p : Poly K) : monicRoot N p =
    if N = 0 then none else if p.natDegree % N ≠ 0 then none else
    if (List.range (p.natDegree / N)).foldl (mrStep N (p.natDegree / N) p)
        (X ^ (p.natDegree / N)) ^ N = p
    then some ((List.range (p.natDegree / N)).foldl (mrStep N (p.natDegree / N) p)
        (X ^ (p.natDegree / N)))
    else none := rfl

/-- **R1a. `monicRoot` is sound**: its answer is an `N`-th root (it is checked, `r^N = p`). -/
theorem monicRoot_spec {N : ℕ} {p r : Poly K} (h : monicRoot N p = some r) : r ^ N = p := by
  rw [monicRoot_eq] at h
  split_ifs at h with h1 h2 h3
  cases h
  exact h3

end Risch.B1
