import Risch.Analytic.Glue

/-! # ADR 0049 (stage A6a): review L-2's control, `G`'s conditions are needed (kernel)

`integrateC 1 (exp (log x)) 2` by `decide +kernel`; moved from `Test/Adr49.lean` for its memory
(the draft's tests with it measured 9.13 GB). -/

noncomputable section

namespace Risch.Analytic.KernelA6aK1

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.Const
open Filter Topology

/-- Whether a run answers `integral`. -/
def isInt {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → Bool
  | .integral .. => true
  | .refused _ => false

/-! ## Review L-2: `G`'s conditions are needed (the reviewer's counterexample and proof, a
permanent control) -/

set_option maxRecDepth 100000 in
theorem k1_run : isInt (integrateC (.rat 1) (.exp (.log .x)) 2) = true := by decide +kernel

/-- **Negative control (review L-2).** At `−1` the integrand `1` has no conditions, `G = exp (log x)` reads as `|t|`, and
`(|t|)′ = −1 ≠ 1`. -/
theorem k1_false : (∀ cd ∈ (Expr.rat 1).conditions, cd.RealHoldsAt (-1)) ∧
    ¬ HasDerivAt (fun t => realValAt t (.exp (.log .x))) (realValAt (-1) (.rat 1)) (-1) := by
  refine ⟨by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins], fun h => ?_⟩
  have hf : (fun t : ℝ => -t) =ᶠ[𝓝 (-1)] fun t => realValAt t (Expr.exp (.log .x)) := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    simp only [realValAt]
    rw [Real.exp_log_of_neg ht]
  have h2 := (h.congr_of_eventuallyEq hf).unique ((hasDerivAt_id (-1 : ℝ)).neg)
  norm_num [realValAt] at h2

/-- **v1's mutant K1 (A6-C without `G`'s conditions) is false**: it would give `HasDerivAt` at `−1` for this run. -/
theorem k1_mutant_false
    (H : ∀ (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ} {hsample},
      integrateC e G x₀ = .integral c s hw hid hfam p hsample → ∀ r : ℝ,
      (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r) : False := by
  have h := k1_run
  revert h
  cases hr : integrateC (.rat 1) (.exp (.log .x)) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    exact k1_false.2 (H _ _ _ hr (-1) k1_false.1)
  | refused w => simp [isInt]

end Risch.Analytic.KernelA6aK1

#print axioms Risch.Analytic.KernelA6aK1.k1_mutant_false
