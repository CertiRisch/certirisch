import Risch.Tower.Realization
import Risch.Tower.Regular

/-!
# S12 sanity tests for realizations (ADR 0005, P3)

Positive controls: `ℚ(x)` and `log x` are regular, and `log x` has a realization over
`Q̄` (`exists_realization`). Negative controls: no realization of `log x` sends `t`
to a constant; the irregular `log x, log(x²)` (a new constant `t₂ − 2t₁`) has no
realization over `Q̄` (`isRegularTower_of_realization`, review H-1).
-/

namespace Risch.RealizationTest

open Risch
open scoped Differential

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

theorem logX_D_t : logX.D (Lvl.t 0) = Lvl.up (1 / Lvl.x 0) := by
  simp [logX]

/-! Positive controls. -/
example : IsRegularTower Tower.base := IsRegularTower.base

theorem logX_regular : IsRegularTower logX :=
  IsRegularTower.base.snoc_log (Lvl.x_ne_zero 0) fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

example : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L),
    Nonempty (Realization logX (AlgebraicClosure ℚ) L) :=
  exists_realization logX logX_regular _

/-! Negative control: no realization of `log x` sends `t` to a constant. -/
example {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization logX C L) (c : C) : ρ.ρ (Lvl.t 0) ≠ algebraMap C L c := by
  intro h
  have hd := ρ.deriv (Lvl.t 0)
  rw [logX_D_t, h, ρ.const c, ← map_zero ρ.ρ] at hd
  have h0 := ρ.ρ.injective hd
  rw [← map_zero (Lvl.up (n := 0))] at h0
  exact one_div_ne_zero (Lvl.x_ne_zero 0) (Lvl.up_injective h0)

/-! `log x, log(x²)` is not regular: `t₂ − 2t₁` is a new constant. -/
theorem x_sq_ne_zero : Lvl.up (Lvl.x 0 ^ 2) ≠ 0 := by
  rw [map_pow]; exact pow_ne_zero 2 (by simpa using Lvl.x_ne_zero 1)

def logXlogX2 : Tower 2 := .snoc logX (.log (Lvl.up (Lvl.x 0 ^ 2)) x_sq_ne_zero)

theorem base_D_x_sq : Tower.base.D (Lvl.x 0 ^ 2) = 2 * Lvl.x 0 := by
  rw [Derivation.leibniz_pow, Tower.D_base_x]
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

theorem D_t2 : logXlogX2.D (Lvl.t 1) =
    Lvl.up (Lvl.up (2 * Lvl.x 0) / Lvl.up (Lvl.x 0 ^ 2)) := by
  rw [logXlogX2, Tower.D_log_t, logX, Tower.D_up, base_D_x_sq]

theorem D_up_t1 : logXlogX2.D (Lvl.up (Lvl.t 0)) = Lvl.up (Lvl.up (1 / Lvl.x 0)) := by
  rw [logXlogX2, Tower.D_up, logX_D_t]

theorem not_regular_logXlogX2 : ¬ IsRegularTower logXlogX2 := by
  intro hreg
  have hx : Lvl.x 0 ≠ 0 := Lvl.x_ne_zero 0
  have hD : logXlogX2.D (Lvl.t 1 - Lvl.up (Lvl.t 0) - Lvl.up (Lvl.t 0)) = 0 := by
    have hin : 2 * Lvl.x 0 / Lvl.x 0 ^ 2 - 1 / Lvl.x 0 - 1 / Lvl.x 0 = 0 := by
      field_simp
      ring
    rw [map_sub, map_sub, D_t2, D_up_t1]
    simp only [← map_div₀, ← map_sub, hin, map_zero]
  obtain ⟨q, hq⟩ := hreg _ hD
  have ht : Lvl.t 1 = Lvl.up (Lvl.t 0 + Lvl.t 0 + (q : Lvl 1)) := by
    rw [map_add, map_add, map_ratCast, ← hq]
    ring
  exact Lvl.t_ne_up _ ht

/-! Over `Q̄` the irregular tower has no realization (review H-1). -/
example (L : Type) [Field L] [Differential L] [Algebra (AlgebraicClosure ℚ) L] :
    IsEmpty (Realization logXlogX2 (AlgebraicClosure ℚ) L) :=
  ⟨fun ρ => not_regular_logXlogX2 (isRegularTower_of_realization ρ)⟩

end Risch.RealizationTest
