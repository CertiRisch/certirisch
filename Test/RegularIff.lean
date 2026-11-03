import Risch

/-!
# S13 tests for the regularity of one step (ADR 0005, P7; Bronstein Thms 5.1.1–5.1.2)

* Positive: `log x` is regular (`snoc_log_iff`, with `1/x` not a derivative in `ℚ(x)`).
* **`exp(log x)` is irregular**: `(log x)′ = 1/x = logDeriv x`, so `t₂/x` is a new constant.
* **`log(exp x)` is irregular**: `(exp x)′/exp x = 1 = x′`, so `t₂ − x` is a new constant.
* `log x, log x²` is irregular: `Test/Realization.lean` (`not_regular_logXlogX2`).
* `IsRegularTower.of_snoc` (a prefix of a regular tower is regular): it recovers the regularity
  of `ℚ(x)` from that of `ℚ(x)(log x)`, and, contrapositively, makes every extension of the
  irregular `exp(log x)` tower irregular. **Control:** the converse fails (`log x` is regular,
  its extension by `exp(log x)` is not; the second example above).
-/

namespace Risch.RegularIffTest

open Risch
open scoped Differential

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))
/-- `ℚ(x)(exp x)`. -/
def expX : Tower 1 := .snoc .base (.exp (Lvl.x 0))

/-- `log x` is regular, by Thm 5.1.1. -/
example : IsRegularTower logX :=
  (IsRegularTower.snoc_log_iff IsRegularTower.base (Lvl.x_ne_zero 0)).mpr fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- `exp(log x)` is irregular: `(log x)′ = x′/x` is a logarithmic derivative. -/
example : ¬ IsRegularTower (logX.snoc (.exp (Lvl.t 0))) := by
  apply not_isRegularTower_snoc_exp
  have hx : Lvl.up (Lvl.x 0) ≠ 0 := (map_ne_zero _).mpr (Lvl.x_ne_zero 0)
  refine ⟨1, Lvl.up (Lvl.x 0), one_ne_zero, hx, ?_⟩
  change ((1 : ℤ) : Lvl 1) * logX.D (Lvl.t 0) = logX.D (Lvl.up (Lvl.x 0)) / Lvl.up (Lvl.x 0)
  rw [logX, Tower.D_log_t, Tower.D_up, Tower.D_base_x, map_one, Int.cast_one, one_mul, map_div₀,
    map_one]

/-- `log(exp x)` is irregular: `(exp x)′/exp x = 1 = x′`. -/
example : ¬ IsRegularTower (expX.snoc (.log (Lvl.t 0) (Lvl.t_ne_zero 0))) := by
  apply not_isRegularTower_snoc_log (v := Lvl.up (Lvl.x 0))
  rw [expX, Tower.D_exp_t, Tower.D_up, Tower.D_base_x, map_one, mul_div_cancel_right₀ _
    (Lvl.t_ne_zero 0)]

theorem logX_regular : IsRegularTower logX :=
  (IsRegularTower.snoc_log_iff IsRegularTower.base (Lvl.x_ne_zero 0)).mpr fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- `of_snoc`, positive: the prefix `ℚ(x)` of the regular `ℚ(x)(log x)` is regular. -/
example : IsRegularTower Tower.base := IsRegularTower.of_snoc logX_regular

theorem expLog_irregular : ¬ IsRegularTower (logX.snoc (.exp (Lvl.t 0))) := by
  apply not_isRegularTower_snoc_exp
  have hx : Lvl.up (Lvl.x 0) ≠ 0 := (map_ne_zero _).mpr (Lvl.x_ne_zero 0)
  refine ⟨1, Lvl.up (Lvl.x 0), one_ne_zero, hx, ?_⟩
  change ((1 : ℤ) : Lvl 1) * logX.D (Lvl.t 0) = logX.D (Lvl.up (Lvl.x 0)) / Lvl.up (Lvl.x 0)
  rw [logX, Tower.D_log_t, Tower.D_up, Tower.D_base_x, map_one, Int.cast_one, one_mul, map_div₀,
    map_one]

/-- `of_snoc`, contrapositive: any step on top of the irregular `exp(log x)` tower is
irregular (here `exp x` at level 3). -/
example : ¬ IsRegularTower ((logX.snoc (.exp (Lvl.t 0))).snoc (.exp (Lvl.x 2))) :=
  fun h => expLog_irregular h.of_snoc

/-- **Control: the converse of `of_snoc` fails.** The prefix `ℚ(x)(log x)` is regular, the
extension by `exp(log x)` is not. -/
example : IsRegularTower logX ∧ ¬ IsRegularTower (logX.snoc (.exp (Lvl.t 0))) :=
  ⟨logX_regular, expLog_irregular⟩

end Risch.RegularIffTest
