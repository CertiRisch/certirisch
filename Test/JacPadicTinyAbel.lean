import Risch

-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/Tests.lean`).

/-!
# Tiny Abel: controls

* `ctl₁`: `φ₀ = (t - p) / t` on one disc, `ω = dt`, `F = t`. Every disc hypothesis holds
  (so `Disc.Hyp` is not vacuous), but the residue-theorem hypothesis fails at `j = 1`, and
  `λ = F(p) - F(0) = p ≠ 0`. So the residue hypothesis cannot be dropped.
* `ctl₂`: `φ₀ = t - p` (zero in the disc, pole outside it: degree 1 in the disc). The residue
  hypothesis holds (no poles in the disc), the specialization equation holds with
  `B = (t - p - 1) / p`, which is not integral; `λ = p ≠ 0`. So `B_int` cannot be dropped.
-/

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

lemma res_X (W : ℤ_[p][X]) : res W PowerSeries.X = cf W 1 := by
  rw [res, tsum_eq_single 1 (fun n hn => by rw [PowerSeries.coeff_X, if_neg hn, zero_mul])]
  rw [PowerSeries.coeff_X, if_pos rfl, one_mul]

lemma cf_X_sub_C_one (a : ℤ_[p]) : cf (X - C a) 1 = a := by
  rw [cf, resP_def, pow_one, modByMonic_X_sub_C_eq_C_eval, natDegree_X_sub_C, eval_X, coeff_C_zero]

lemma cf_X_one : cf (X : ℤ_[p][X]) 1 = 0 := by
  rw [cf, resP_def, pow_one, (modByMonic_eq_zero_iff_dvd monic_X).2 dvd_rfl, coeff_zero,
    PadicInt.coe_zero]

lemma dist_X : Dist (X : ℤ_[p][X]) := by
  simpa using dist_X_sub_C (p := p) (a := 0) (zero_mem _)

lemma p_mem : (p : ℤ_[p]) ∈ Ip p := Ideal.subset_span rfl

lemma growth_X : Growth (PowerSeries.X : PowerSeries ℚ_[p]) := by
  refine ⟨1, zero_le_one, fun n => ?_⟩
  rw [PowerSeries.coeff_X]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> simp <;> linarith

lemma ps_X_sub_C (a : ℤ_[p]) :
    ps (X - C a) = PowerSeries.X - PowerSeries.C (a : ℚ_[p]) := by
  ext n; rw [coeff_ps]; rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_C, Polynomial.coeff_X]

/-- Control 1. -/
noncomputable def ctl₁ (p : ℕ) [Fact p.Prime] : Disc p where
  ω := 1
  F := PowerSeries.X
  Z := X - C (p : ℤ_[p])
  D := X
  u := 1
  uinv := 1
  B := -1

lemma ctl₁_hyp : (ctl₁ p).Hyp where
  ω_int := integral_one
  F_deriv := by simp [ctl₁]
  Z_dist := dist_X_sub_C p_mem
  D_dist := dist_X
  u_int := integral_one
  uinv_int := integral_one
  u_mul := one_mul 1
  B_int := integral_one.neg
  spec := by
    simp only [ctl₁, one_mul, ps_X_sub_C]
    rw [show ps (X : ℤ_[p][X]) = PowerSeries.X by simpa using ps_X_sub_C (p := p) 0]
    rw [smul_neg, PowerSeries.smul_eq_C_mul, mul_one]; push_cast; ring

lemma ctl₁_lam : (ctl₁ p).lam = p := by
  simp only [Disc.lam, ctl₁, derivative_X, derivative_sub, derivative_C, sub_zero, map_one,
    mul_one, res_X, cf_X_sub_C_one, cf_X_one]
  push_cast; ring

/-- The residue hypothesis fails for `ctl₁` at `j = 1`. -/
lemma ctl₁_res : res ((ctl₁ p).D ^ 1) ((ctl₁ p).ω * (ctl₁ p).B ^ 1) = -1 := by
  simp only [ctl₁, pow_one, one_mul]
  rw [show (-1 : PowerSeries ℚ_[p]) = (-1 : ℚ_[p]) • 1 by simp, res_smul]
  rw [res, tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])]
  rw [PowerSeries.coeff_one, if_pos rfl, one_mul, cf, resP_def, pow_zero,
    (modByMonic_eq_self_iff monic_X).2 (by simp), natDegree_X]
  simp

/-- Dropping the residue hypothesis makes the theorem false. -/
theorem residue_hyp_needed : ¬ ∀ δ : Disc p, δ.Hyp → δ.lam = 0 := by
  intro h
  have := h _ ctl₁_hyp
  rw [ctl₁_lam] at this
  exact (Nat.cast_ne_zero.2 hp.out.ne_zero) (by exact_mod_cast this)

/-- Control 2. -/
noncomputable def ctl₂ (p : ℕ) [Fact p.Prime] : Disc p where
  ω := 1
  F := PowerSeries.X
  Z := X - C (p : ℤ_[p])
  D := 1
  u := 1
  uinv := 1
  B := (p : ℚ_[p])⁻¹ • (PowerSeries.X - PowerSeries.C ((p : ℚ_[p]) + 1))

lemma ctl₂_spec : (1 : PowerSeries ℚ_[p]) * ps (ctl₂ p).Z = ps (ctl₂ p).D + (p : ℚ_[p]) • (ctl₂ p).B := by
  simp only [ctl₂, one_mul, ps_X_sub_C, map_one, smul_smul]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [mul_inv_cancel₀ hp0, one_smul, map_add, map_one]; push_cast; ring

lemma ctl₂_lam : (ctl₂ p).lam = p := by
  have h1 : res (1 : ℤ_[p][X]) (PowerSeries.X * ps (derivative 1)) = 0 := by
    simp [res, cf, resP_one_left]
  simp only [Disc.lam, ctl₂, derivative_X, derivative_sub, derivative_C, sub_zero, map_one,
    mul_one, res_X, cf_X_sub_C_one]
  rw [h1]; push_cast; ring

/-- The residue hypothesis holds for `ctl₂` (`D = 1`: no poles in the disc). -/
lemma ctl₂_res (j : ℕ) : res ((ctl₂ p).D ^ j) ((ctl₂ p).ω * (ctl₂ p).B ^ j) = 0 := by
  simp [ctl₂, res, cf, resP_one_left]

/-- `B` is not integral in `ctl₂`: its constant coefficient is `-(p + 1) / p`. -/
lemma ctl₂_B_not_int : ¬ Integral (ctl₂ p).B := by
  intro h
  have h0 := h 0
  simp only [ctl₂, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_zero_X,
    PowerSeries.coeff_zero_C, zero_sub, smul_eq_mul, mul_neg, norm_neg, norm_mul, norm_inv,
    Padic.norm_p] at h0
  have h1 : ‖((p : ℚ_[p]) + 1)‖ = 1 := by
    have : ‖((p : ℚ_[p]) + 1)‖ = ‖(1 : ℚ_[p])‖ := by
      apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm _ |>.trans
      · rw [Padic.norm_p, norm_one, max_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))]
      · rw [Padic.norm_p, norm_one]; exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)).ne
    rw [this, norm_one]
  rw [h1, mul_one, inv_inv] at h0
  exact absurd h0 (by push_neg; exact_mod_cast hp.out.one_lt)

/-! ### Axiom audit -/
#print axioms tiny_abel
#print axioms tiny_abel_one
#print axioms residue_hyp_needed
#print axioms ctl₂_spec
#print axioms ctl₂_lam
#print axioms ctl₂_res
#print axioms ctl₂_B_not_int
