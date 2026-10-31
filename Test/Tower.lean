import Risch.Tower.Model

/-!
# S11 sanity tests for the reference levels (ADR 0005, P2)

Proved through the value lemmas of `Tower.D` and through `Frac.toRF`, not by kernel
evaluation (evaluating reduced fractions would compute gcds). Negative controls are
proved inequalities.
-/

namespace Risch.TowerTest

open Risch

/-! The recursion unfolds definitionally, instances included. -/
example (n : ℕ) : Lvl (n + 1) = Frac (Lvl n) := rfl
example (n : ℕ) : (inferInstance : Field (Lvl (n + 1))) = (inferInstance : Field (Frac (Lvl n))) :=
  rfl
example (n : ℕ) : Model (n + 1) = RatFunc (Model n) := rfl

/-! Equality is semantic: `1/2 = 2/4`. -/
example : (1 : Lvl 1) / 2 = 2 / 4 := by norm_num

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))
/-- `ℚ(x)(exp(x²))`. -/
def gauss : Tower 1 := .snoc .base (.exp (Lvl.x 0 ^ 2))
/-- `ℚ(x)(log x)(log log x)`. -/
def logLogX : Tower 2 := .snoc logX (.log (Lvl.t 0) (Lvl.t_ne_zero 0))

/-! `x′ = 1`, at levels 0, 1 and 2. -/
example : Tower.base.D (Lvl.x 0) = 1 := Tower.D_base_x
example : logX.D (Lvl.x 1) = 1 := by
  simp [logX]
example : logLogX.D (Lvl.x 2) = 1 := by
  simp [logLogX, logX]

/-! `(log x)′ = 1/x`. -/
theorem logX_D_t : logX.D (Lvl.t 0) = 1 / Lvl.x 1 := by
  simp [logX]

/-! `(exp(x²))′ = 2x·exp(x²)`. -/
example : gauss.D (Lvl.t 0) = Lvl.up (2 * Lvl.x 0) * Lvl.t 0 := by
  simp only [gauss, Tower.D_exp_t, Derivation.leibniz_pow, Tower.D_base_x]
  congr 2
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! `(log log x)′ = 1/(x·log x)`. -/
example : logLogX.D (Lvl.t 1) = 1 / (Lvl.x 2 * Lvl.up (Lvl.t 0)) := by
  simp only [logLogX, Tower.D_log_t, logX_D_t, Lvl.x_succ, map_div₀, map_one]
  rw [div_div]

/-! Negative controls. -/
-- `(log x)′ ≠ 0`
example : logX.D (Lvl.t 0) ≠ 0 := by
  rw [logX_D_t, one_div]
  exact inv_ne_zero (Lvl.x_ne_zero 1)
-- `(log x)′ ≠ 1`: the derivation is not `d/dt`
example : logX.D (Lvl.t 0) ≠ 1 := by
  rw [logX_D_t, Lvl.x_succ, ← map_one (Lvl.up (n := 0)), ← map_div₀]
  refine Lvl.up_injective.ne fun h => ?_
  have hx : Lvl.x 0 = 1 := ((div_eq_one_iff_eq (Lvl.x_ne_zero 0)).mp h).symm
  exact Frac.X_ne_C (1 : ℚ) (hx.trans (map_one Frac.C).symm)
-- `x′ ≠ 0`: the base derivation is not zero
example : Tower.base.D (Lvl.x 0) ≠ 0 := by
  rw [Tower.D_base_x]; exact one_ne_zero
-- `t` is not a constant of the level below (transcendence)
example (a : Lvl 0) : Lvl.t 0 ≠ Lvl.up a := Lvl.t_ne_up a

/-! `toModel` commutes with `D` (deferred from P2; part of P3's exit). The model
derivation is defined independently (Phase 2's monomial derivation at each step). -/
example {n : ℕ} (T : Tower n) (a : Lvl n) : toModel n (T.D a) = Model.D T (toModel n a) :=
  toModel_D T a
-- On `log x`: the model derivation sends `toModel t` to `toModel (1/x)`.
example : Model.D logX (toModel 1 (Lvl.t 0)) = toModel 1 (1 / Lvl.x 1) := by
  rw [← toModel_D, logX_D_t]
-- Negative control: not to `toModel 1`.
example : Model.D logX (toModel 1 (Lvl.t 0)) ≠ toModel 1 1 := by
  rw [← toModel_D]
  exact (toModel 1).injective.ne (by
    rw [logX_D_t, Lvl.x_succ, ← map_one (Lvl.up (n := 0)), ← map_div₀]
    refine Lvl.up_injective.ne fun h => ?_
    have hx : Lvl.x 0 = 1 := ((div_eq_one_iff_eq (Lvl.x_ne_zero 0)).mp h).symm
    exact Frac.X_ne_C (1 : ℚ) (hx.trans (map_one Frac.C).symm))

end Risch.TowerTest
