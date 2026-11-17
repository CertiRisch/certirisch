
/-! # ADR 0037 tests (Appendix B): sanity tests for the definitions, P2's controls -/

namespace Spike.Tests

open Spike Risch
open scoped Differential

/-! ## The germ field (D-G): `X′ = 1`, `c′ = 0`, a non-constant, constants exactly `𝕜`, over ℝ and ℂ -/

example : (X (2 : ℝ))′ = 1 := X_deriv _
example : (X (Complex.I))′ = 1 := X_deriv _
example (c : ℂ) : (algebraMap ℂ (M (0 : ℂ)) c)′ = 0 := const_deriv _ c
example : X (2 : ℝ) ∉ Set.range (algebraMap ℝ (M (2 : ℝ))) := X_not_const _
example (a : M (1 : ℂ)) (ha : a′ = 0) : a ∈ Set.range (algebraMap ℂ (M (1 : ℂ))) := constants _ a ha
/-- `(e^z)′ = e^z` (not the zero derivation on a non-constant). -/
example (z₀ : ℂ) : (mk z₀ Complex.exp analyticAt_cexp.meromorphicAt)′ =
    mk z₀ Complex.exp analyticAt_cexp.meromorphicAt := by
  rw [deriv_mk]; simp only [Complex.deriv_exp]

/-! ## D2: elementary germs -/

theorem X_mem_ratZ (z₀ : ℂ) : X z₀ ∈ ratZ z₀ := IntermediateField.subset_adjoin _ _ rfl

/-- `z` is an elementary germ (no generators). -/
example (z₀ : ℂ) : IsElementaryGerm z₀ (X z₀) :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem (⟨X z₀, X_mem_ratZ z₀⟩ : ↥(ratZ z₀))⟩

/-- `e^z` is an elementary germ (one exponential step over `ℂ(z)`: `logDeriv t = z′`). -/
example (z₀ : ℂ) : IsElementaryGerm z₀ (mk z₀ Complex.exp analyticAt_cexp.meromorphicAt) := by
  set t := mk z₀ Complex.exp analyticAt_cexp.meromorphicAt
  have ht0 : t ≠ 0 := mk_ne_zero z₀ analyticAt_cexp (Complex.exp_ne_zero _)
  refine ⟨1, fun _ => t, fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  refine Or.inr (Or.inr ⟨ht0, ⟨X z₀, IntermediateField.algebraMap_mem _
    (⟨X z₀, X_mem_ratZ z₀⟩ : ratZ z₀)⟩, ?_⟩)
  show t′ / t = (X z₀)′
  rw [X_deriv, deriv_mk]; simp only [Complex.deriv_exp]; exact div_self ht0

/-- Degenerate base (condition (a)): over the whole germ field every germ is "elementary", so
D2's base `ℂ(z)` and T7's generated `K` are load-bearing (with Control C1). -/
example (z₀ : ℂ) (g : M z₀) : ElemOver z₀ ⊤ g :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem
      (⟨g, trivial⟩ : ↥(⊤ : IntermediateField ℂ (M z₀)))⟩

end Spike.Tests

/-! ## The real structure (P2): the honest control and two negative controls -/

open scoped Differential

open Risch.Build Risch.Interval in
/-- Honest control: `∫ 1/x = log x` gives `HasDerivAt` at `r = 2`. -/
example : HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 2 (.inv .x)) 2 := by
  refine Spike.hasDerivAt_of_formal 2 (.inv .x) (.log .x) ?_ ?_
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
  have h := Spike.hasDerivAt_of_formal 2 .x (.log .x) hK (by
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

#print axioms Spike.hasDerivAt_of_formal
#print axioms Spike.constants
#print axioms Spike.realS
