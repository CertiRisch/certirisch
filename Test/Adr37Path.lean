import Risch.Analytic.Real

/-!
# ADR 0037 stage A2: NV3 and the end-to-end path test

* **NV3** (non-vacuity of A2-H's hypothesis): `integrateC (1/x) (log x) 2` answers `integral`,
  by `decide +kernel` on the run itself (no `native_decide`). The proof is the ADR 0037 reviewer's
  (`~/scratch/review-adr37/lean/NV3b.lean`, `nv3_log`; the review report calls that file
  `NV3a.lean`).
* A negative control: the same pair at `x₀ = −2` is refused (`nv3_log_neg`).
* **The path test** (checklist item 5; replaces stand-in S-1): the same run, through A2-H, gives
  `(log x)′ = 1/x` as real functions on the run's certified interval around `2`. The pair
  `(1/x, log x)` exercises a condition (`log x`'s argument positive).
-/

namespace Risch.Analytic.Tests

open Risch.Build Risch.Const Risch.Interval

/-- Whether a run answers `integral`. -/
def isInt {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → Bool
  | .integral .. => true
  | .refused _ => false

set_option maxRecDepth 100000 in
/-- The run on `(1/x, log x)` at `x₀ = 2`, evaluated by the kernel. -/
theorem nv3_log : isInt (integrateC (.inv .x) (.log .x) 2) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Negative control (rule 9; the reviewer's adversarial run): at `x₀ = −2` the condition
`log x` fails, so the same pair is refused. NV3's `true` is not the kernel's default. -/
theorem nv3_log_neg : isInt (integrateC (.inv .x) (.log .x) (-2)) = false := by decide +kernel

/-- **NV3.** Some run answers `integral`. -/
theorem integrateC_integral_exists :
    ∃ (e G : Expr) (x₀ : ℚ), ∀ w, integrateC e G x₀ ≠ .refused w :=
  ⟨.inv .x, .log .x, 2, fun w h => by have := nv3_log; rw [h] at this; simp [isInt] at this⟩

/-- **The path test.** `integrateC` → `integral` → A2-H: `log` has derivative `1/r` at every `r` of
the certified interval around `2`. -/
theorem path_log_inv :
    ∃ p : ℕ, ∀ r : ℝ, |r - 2| ≤ 1 / 2 ^ p →
      HasDerivAt (fun t => realValAt t (.log .x)) (realValAt r (.inv .x)) r := by
  have h := nv3_log
  revert h
  cases hr : integrateC (.inv .x) (.log .x) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    exact ⟨p, fun r hr' => integrateC_hasDerivAt _ _ _ hr r (by exact_mod_cast hr')⟩
  | refused w => simp [isInt]

/-- The path test, read without `realValAt`: `Real.log` has derivative `r⁻¹` near `2`. -/
example : ∃ p : ℕ, ∀ r : ℝ, |r - 2| ≤ 1 / 2 ^ p → HasDerivAt Real.log r⁻¹ r := by
  obtain ⟨p, hp⟩ := path_log_inv
  exact ⟨p, fun r hr => by simpa [realValAt] using hp r hr⟩

end Risch.Analytic.Tests

#print axioms Risch.Analytic.Tests.integrateC_integral_exists
#print axioms Risch.Analytic.Tests.path_log_inv
