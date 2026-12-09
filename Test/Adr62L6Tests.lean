import Risch.AlgC.M4.L6Defs

/-! Sanity tests for Lemma 6′'s new definitions (ADR 0062 §2.15; CLAUDE.md "Definitions need human sign-off":
tests that would fail if a definition were vacuous or trivial). Fully proved. -/

open Polynomial Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- the line `y = x` -/
noncomputable def lineYX : Biv p := X - C X

/-- the double line `y² = 0` (singular at every point) -/
noncomputable def dblLine : Biv p := X ^ 2

/-- `ParAt` holds for the line at `(c, c)` with `X(v) = Y(v) = c + v`. -/
theorem parAt_line (c : ℂ_[p]) :
    ParAt (lineYX (p := p)) c c (PowerSeries.C c + PowerSeries.X) (PowerSeries.C c + PowerSeries.X) := by
  refine ⟨by simp, by simp, ?_, Or.inl (by simp)⟩
  simp [evalSer, lineYX]

/-- ... and fails with zero velocity (`X(v) = Y(v) = c + v²`): the condition is not vacuous. -/
theorem not_parAt_line_sq (c : ℂ_[p]) :
    ¬ ParAt (lineYX (p := p)) c c (PowerSeries.C c + PowerSeries.X ^ 2) (PowerSeries.C c + PowerSeries.X ^ 2) := by
  rintro ⟨-, -, -, h⟩
  simp [PowerSeries.coeff_X_pow] at h

/-- The line is smooth: `∂F/∂y = 1`. -/
theorem smoothCp_line : SmoothCp (lineYX (p := p)) := by
  intro x₀ η _
  right
  simp [evalPt, lineYX]

/-- The double line is not smooth: at `(0, 0)` both partials vanish (`SmoothCp` is not vacuous). -/
theorem not_smoothCp_dblLine : ¬ SmoothCp (dblLine (p := p)) := by
  intro h
  have hdx : derivX (dblLine (p := p)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dblLine, coeff_X_pow]
    split_ifs <;> simp
  have h0 : evalPt (dblLine (p := p)) 0 0 = 0 := by simp [evalPt, dblLine]
  rcases h 0 0 h0 with h1 | h1
  · exact h1 (by simp [hdx, evalPt])
  · exact h1 (by simp [evalPt, dblLine])

/-- Re-centring at `0` returns the coefficients. -/
theorem coeff_recentre_zero (f : PowerSeries ℤ_[p]) (k : ℕ) :
    PowerSeries.coeff k (recentre 0 f) = jz (PowerSeries.coeff k f) := by
  simp only [recentre, PowerSeries.coeff_mk]
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]

/-- So `orderAt 0 (X³) = 3`. -/
theorem orderAt_zero_X_pow : orderAt (0 : ℂ_[p]) (PowerSeries.X ^ 3) = 3 := by
  have : recentre (0 : ℂ_[p]) (PowerSeries.X ^ 3) = PowerSeries.X ^ 3 := by
    ext k
    rw [coeff_recentre_zero, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [orderAt, this, PowerSeries.order_X_pow]
  rfl
