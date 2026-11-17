import Risch.Analytic.Real

/-!
# ADR 0037 stage A2: sanity tests for D-G and D-R, P2's controls, the `A ≠ L` test

The definitions' sanity tests (CLAUDE.md "Definitions need human sign-off"): `X′ = 1` over `ℝ` and
over `ℂ`, `c′ = 0`, a non-constant, constants exactly `𝕜`, `(e^z)′ = e^z`. The real structure's
honest control and negative controls 1–2 (non-vacuous: ADR 0037 checklist item 12). The review's
L-5: `A ≠ L` (`1/x` is not in `A` at `r = 0`, so `exp(1/x)` is undefined there).
-/

namespace Risch.Analytic.Tests

open Risch.Analytic
open scoped Differential

example : (X (2 : ℝ))′ = 1 := X_deriv _
example : (X (Complex.I))′ = 1 := X_deriv _
example (c : ℂ) : (algebraMap ℂ (M (0 : ℂ)) c)′ = 0 := const_deriv _ c
example : X (2 : ℝ) ∉ Set.range (algebraMap ℝ (M (2 : ℝ))) := X_not_const _
example (a : M (1 : ℂ)) (ha : a′ = 0) : a ∈ Set.range (algebraMap ℂ (M (1 : ℂ))) := constants _ a ha
/-- `(e^z)′ = e^z` (the derivation is not zero on a non-constant). -/
example (z₀ : ℂ) : (mk z₀ Complex.exp analyticAt_cexp.meromorphicAt)′ =
    mk z₀ Complex.exp analyticAt_cexp.meromorphicAt := by
  rw [deriv_mk]; simp only [Complex.deriv_exp]

/-- **`A ≠ L`** (review L-5; ADR 0008 D2's docstring as amended): `1/x` is not in `A` at `r = 0`.
If `X⁻¹ = mk f` with `f` analytic at `0`, then `t · f t = 1` off `0`, and continuity at `0` gives
`0 · f 0 = 1`. -/
theorem inv_X_not_mem_A : (X (0 : ℝ))⁻¹ ∉ (realS 0).A := by
  rintro ⟨f, hf, hfe⟩
  have hX0 : X (0 : ℝ) ≠ 0 := fun h => by
    have := X_deriv (0 : ℝ); rw [h, Derivation.map_zero] at this; exact zero_ne_one this
  have h1 : X (0 : ℝ) * (X 0)⁻¹ = 1 := mul_inv_cancel₀ hX0
  rw [hfe, X, mk_mul, mk_one, mk_eq_mk] at h1
  have := eq_of_punctured (0 : ℝ) (continuousAt_id.mul hf.continuousAt) continuousAt_const h1
  simp at this

end Risch.Analytic.Tests

/-! ## The real structure: the honest control and two negative controls -/

open scoped Differential

open Risch.Build Risch.Interval in
/-- Honest control: `∫ 1/x = log x` gives `HasDerivAt` at `r = 2`. -/
example : HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 2 (.inv .x)) 2 := by
  refine Risch.Analytic.hasDerivAt_of_formal 2 (.inv .x) (.log .x) ?_ ?_
  · intro L _ _ _ S X hX _ dG
    have hp : X ∈ S.P := dG.2
    simp only [Expr.eval]
    rw [S.deriv_Lg hp, hX, one_div]
  · intro c hc
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
    rcases hc with rfl | rfl <;> norm_num [Expr.Cond.RealHoldsAt, realValAt]

open Risch.Build Risch.Interval in
/-- Negative control 1 (the model is not degenerate): the formal hypothesis is **false** for the
wrong pair `e = x`, `G = log x`; the real germ model at `2` refutes it. -/
example : ¬ ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
    Expr.Defined S X .x → Expr.Defined S X (.log .x) →
    Expr.eval S X .x = (Expr.eval S X (.log .x))′ := by
  intro hK
  have h := Risch.Analytic.hasDerivAt_of_formal 2 .x (.log .x) hK (by
    intro c hc
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
    subst hc; norm_num [Expr.Cond.RealHoldsAt, realValAt])
  have h2 : HasDerivAt (fun t => realValAt t (.log .x)) (2 : ℝ)⁻¹ 2 := by
    simpa [realValAt] using Real.hasDerivAt_log (x := (2 : ℝ)) (by norm_num)
  have := h.unique h2
  norm_num [realValAt] at this

open Risch.Build Risch.Interval in
/-- Negative control 2 (the hypothesis is not vacuous): at `r = −2` the real reading of
`log x`'s condition fails, so the transfer claims nothing there. -/
example : ¬ ∀ c ∈ (Expr.inv .x).conditions ++ (Expr.log .x).conditions, c.RealHoldsAt (-2) := by
  intro h
  have := h (.logArg .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
  norm_num [Expr.Cond.RealHoldsAt, realValAt] at this

#print axioms Risch.Analytic.hasDerivAt_of_formal
#print axioms Risch.Analytic.constants
#print axioms Risch.Analytic.realS
#print axioms Risch.Analytic.integrateC_hasDerivAt
#print axioms Risch.Analytic.Tests.inv_X_not_mem_A
