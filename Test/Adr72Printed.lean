import Risch.Printed.Semantics

/-!
# ADR 0072 (F1): tests of the printed-formula semantics

* Sanity facts: the definitions are not vacuous (values, domains, `hasX`, `algRoot` in and past range).
* **The root-sum control.** `Σ_{α²+1=0} σα·log(x − α)` (`R = α² + 1`, `A = σ·α`, `S = x − α`) is read on `ℝ` by the
  principal logarithms, and that reading has derivative `σ·(−2/(1 + x²))`. So with `σ = 1` it is an antiderivative of
  `−2/(1 + x²)` on `ℝ` (`probe_rootSum`), with `σ = −1` it is not (`ctl_rootSum_wrong_sign`: by F1-U every reading
  differs from this one by a constant), and with `σ = 0` (`A = 0`, a degenerate row) it reads `0`.
* **`WellFormed` is not vacuous.** A sum over the roots of `R = 0` reads `0` and differentiates to `0`, but is refused
  (`ctl_rootSum_zero_R`); so are an `R` mentioning `x` and an `S` coefficient undefined on the interval.
-/

namespace Adr72Test

open Risch.Printed Polynomial

/-! ## Sanity facts -/

namespace DExpr

open Risch.Printed.DExpr

example (env : ℕ → ℝ) : (sec .x).val env 0 = 1 := by simp [val]
example (env : ℕ → ℝ) : (sec .x).val env (Real.pi / 3) = 2 := by norm_num [val, Real.cos_pi_div_three]
example (env : ℕ → ℝ) : ¬ (tan .x).DefinedAt env (Real.pi / 2) := by simp [DefinedAt, val]
example (env : ℕ → ℝ) : (log (abs .x)).DefinedAt env (-1) := by simp [DefinedAt, val]
example (env : ℕ → ℝ) : ¬ (log .x).DefinedAt env (-1) := by simp [DefinedAt, val]
example (env : ℕ → ℝ) : (floor .x).val env (1 / 2) = 0 := by norm_num [val, Int.floor_eq_iff]
example (env : ℕ → ℝ) : ¬ (rpow .x (1 / 2)).DefinedAt env 0 := by simp [DefinedAt, val]
example (env : ℕ → ℝ) : (rpow .x (1 / 2)).DefinedAt env 4 := by norm_num [DefinedAt, val]
example : (param 0).val (fun _ => 3) 7 = 3 := rfl
example (env : ℕ → ℝ) : (arcsin .x).val env 0 = 0 := by simp [val]
example (env : ℕ → ℝ) : (arcsin .x).DefinedAt env (1 / 2) := by
  simp only [DefinedAt, val, true_and]; rw [abs_of_pos (by norm_num)]; norm_num
example (env : ℕ → ℝ) : ¬ (arcsin .x).DefinedAt env 1 := by simp [DefinedAt, val]
example (env : ℕ → ℝ) : ¬ (arcsin .x).DefinedAt env (-1) := by simp [DefinedAt, val]

#guard (DExpr.add (.rat 1) (.sin .x)).hasX
#guard !(DExpr.mul (.param 0) (.rpow (.rat 2) (1 / 2))).hasX
#guard !(DExpr.sin (.param 2)).hasX
example : (DExpr.algRoot X 1).hasX = false := rfl

theorem realRoots_X : realRoots X = [0] := by
  simp [realRoots, Polynomial.map_X, Polynomial.roots_X]

example (env : ℕ → ℝ) (t : ℝ) : (algRoot X 0).val env t = 0 := by simp [val, realRoots_X]
example (env : ℕ → ℝ) (t : ℝ) : (algRoot X 0).DefinedAt env t := by simp [DefinedAt, realRoots_X]
example (env : ℕ → ℝ) (t : ℝ) : ¬ (algRoot X 1).DefinedAt env t := by simp [DefinedAt, realRoots_X]
example (env : ℕ → ℝ) (t : ℝ) : ¬ (algRoot 0 0).DefinedAt env t := by simp [DefinedAt]

/-- Two real roots, in increasing order (`algRoot` indexing from `0`). -/
theorem realRoots_X_mul : realRoots (X * (X - 1)) = [0, 1] := by
  classical
  have hr : ((X * (X - 1) : ℚ[X]).map (algebraMap ℚ ℝ)).roots.toFinset = ([0, 1] : List ℝ).toFinset := by
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      ← C_1, roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X, roots_X_sub_C]
    ext z; simp
  rw [realRoots, hr]
  convert (List.toFinset_sort (α := ℝ) (· ≤ ·) (l := [0, 1]) (by norm_num)).2 (by norm_num)

example (env : ℕ → ℝ) (t : ℝ) : (algRoot (X * (X - 1)) 0).val env t = 0 := by simp [val, realRoots_X_mul]
example (env : ℕ → ℝ) (t : ℝ) : (algRoot (X * (X - 1)) 1).val env t = 1 := by simp [val, realRoots_X_mul]

end DExpr

/-! ## The root-sum control: `Σ_{α²+1=0} σα·log(x − α)` -/

/-- `Σ_{α²+1=0} σα·log(x − α)`. -/
noncomputable def rsI (σ : ℚ) : RootSum := ⟨[.rat 1, .rat 0, .rat 1], C σ * X, [.x, .rat (-1)]⟩

/-- The printed answer `Σ_{α²+1=0} σα·log(x − α)` (single-valued part `0`). -/
noncomputable def dI (σ : ℚ) : DForm := ⟨.rat 0, [rsI σ]⟩

theorem polyR_rsI (env : ℕ → ℝ) (σ : ℚ) : (rsI σ).polyR env = (X - C Complex.I) * (X - C (-Complex.I)) := by
  rw [rsI, RootSum.polyR_cons, RootSum.polyR_cons, RootSum.polyR_cons, RootSum.polyR_nil]
  simp only [DExpr.val, Rat.cast_one, Rat.cast_zero, Complex.ofReal_one, Complex.ofReal_zero, C_1, C_0]
  have hI : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  rw [C_neg]
  linear_combination hI

theorem roots_rsI (env : ℕ → ℝ) (σ : ℚ) : (rsI σ).roots env = {Complex.I, -Complex.I} := by
  rw [RootSum.roots, polyR_rsI, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  ext z; simp

theorem argAt_rsI (env : ℕ → ℝ) (σ : ℚ) (α : ℂ) (t : ℝ) : (rsI σ).argAt env α t = t - α := by
  rw [rsI, RootSum.argAt_cons, RootSum.argAt_cons, RootSum.argAt_nil]
  simp only [DExpr.val]
  push_cast
  ring

theorem coefAt_rsI (σ : ℚ) (α : ℂ) : (rsI σ).coefAt α = σ * α := by
  simp [RootSum.coefAt, rsI]

theorem I_ne_neg_I : Complex.I ≠ -Complex.I := by
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/-- `t − α` is in the slit plane for `α = ±i`. -/
theorem slit (t : ℝ) {α : ℂ} (hα : α ∈ ({Complex.I, -Complex.I} : Finset ℂ)) :
    (t : ℂ) - α ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl <;> simp

/-- The principal logarithms, `ℓ_α(t) = Log(t − α)`. -/
noncomputable def ℓI : ℕ → ℂ → ℝ → ℂ := fun _ α t => Complex.log (t - α)

/-- The reading by principal logarithms. -/
noncomputable def FI (σ : ℚ) (t : ℝ) : ℝ :=
  ((σ : ℂ) * Complex.I * Complex.log (t - Complex.I) + (σ : ℂ) * -Complex.I * Complex.log (t + Complex.I)).re

theorem readsOn_dI (env : ℕ → ℝ) (σ : ℚ) : (dI σ).ReadsOn env Set.univ (FI σ) := by
  refine ⟨ℓI, fun j α hα => ?_, fun t _ => ?_⟩
  · have hj : (dI σ).sums.get j = rsI σ := by
      obtain ⟨j, hj⟩ := j
      simp only [dI, List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      rfl
    rw [hj] at hα ⊢
    rw [roots_rsI] at hα
    refine ⟨fun t _ => ?_, fun t _ => ?_⟩
    · exact (ContinuousAt.clog (f := fun s : ℝ => (s : ℂ) - α) (by fun_prop) (slit t hα)).continuousWithinAt
    · rw [argAt_rsI, ℓI, Complex.exp_log]
      exact Complex.slitPlane_ne_zero (slit t hα)
  · rw [dI, DForm.sumsVal_cons, DForm.sumsVal_nil, roots_rsI, Finset.sum_pair I_ne_neg_I, coefAt_rsI,
      coefAt_rsI, FI]
    simp only [ℓI, DExpr.val, Rat.cast_zero, zero_add, add_zero, sub_neg_eq_add]

theorem hasDerivAt_FI (σ : ℚ) (t : ℝ) : HasDerivAt (FI σ) ((σ : ℝ) * (-2 / (1 + t ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) - Complex.I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const Complex.I
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) + Complex.I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const Complex.I
  have s1 : (t : ℂ) - Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp
  have s2 : (t : ℂ) + Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp
  have hG := (((h1.clog_real s1).const_mul ((σ : ℂ) * Complex.I)).add
    ((h2.clog_real s2).const_mul ((σ : ℂ) * -Complex.I)))
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG
  have hne1 : (t : ℂ) - Complex.I ≠ 0 := Complex.slitPlane_ne_zero s1
  have hne2 : (t : ℂ) + Complex.I ≠ 0 := Complex.slitPlane_ne_zero s2
  have hval : (σ : ℂ) * Complex.I * (1 / ((t : ℂ) - Complex.I)) +
      (σ : ℂ) * -Complex.I * (1 / ((t : ℂ) + Complex.I)) = (((σ : ℝ) * (-2 / (1 + t ^ 2)) : ℝ) : ℂ) := by
    have h3 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      have : (1 : ℂ) + (t : ℂ) ^ 2 = (((1 + t ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
    have hprod : ((t : ℂ) - Complex.I) * ((t : ℂ) + Complex.I) = 1 + (t : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    have hsum : (σ : ℂ) * Complex.I * (1 / ((t : ℂ) - Complex.I)) +
        (σ : ℂ) * -Complex.I * (1 / ((t : ℂ) + Complex.I)) =
        (σ : ℂ) * Complex.I * (((t : ℂ) + Complex.I) - ((t : ℂ) - Complex.I)) /
          (((t : ℂ) - Complex.I) * ((t : ℂ) + Complex.I)) := by
      field_simp; ring
    rw [hsum, hprod]
    push_cast
    rw [mul_div_assoc', show (σ : ℂ) * Complex.I * ((t : ℂ) + Complex.I - ((t : ℂ) - Complex.I)) =
      (σ : ℂ) * -2 by ring_nf; rw [Complex.I_sq]; ring]
  rw [hval] at hR
  have hF : FI σ = ⇑Complex.reCLM ∘ ((fun y : ℝ => (σ : ℂ) * Complex.I * Complex.log ((y : ℂ) - Complex.I)) +
      fun y : ℝ => (σ : ℂ) * -Complex.I * Complex.log ((y : ℂ) + Complex.I)) := by
    funext y; simp [FI]
  rw [hF]
  convert hR using 1
  rw [Complex.reCLM_apply, Complex.ofReal_re]

/-- **The root-sum probe.** `Σ_{α²+1=0} α·log(x − α)` is an antiderivative of `−2/(1 + x²)` on `ℝ`. -/
theorem probe_rootSum (env : ℕ → ℝ) : (dI 1).AntiderivOn env (fun t => -2 / (1 + t ^ 2)) Set.univ := by
  refine ⟨fun s hs => ?_, FI 1, readsOn_dI env 1, fun t _ => ⟨trivial, ?_⟩⟩
  · simp only [dI, List.mem_singleton] at hs; subst hs
    refine ⟨fun c hc => ?_, ?_, fun t _ c hc => ?_⟩
    · simp only [rsI, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨rfl, trivial⟩
    · rw [polyR_rsI]; exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    · simp only [rsI, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> trivial
  · simpa using hasDerivAt_FI 1 t

/-- `A = 0` (a degenerate row): the sum reads `0` up to a constant. -/
example (t : ℝ) : HasDerivAt (FI 0) 0 t := by simpa using hasDerivAt_FI 0 t

/-- **Negative control: the wrong sign.** `Σ_{α²+1=0} −α·log(x − α)` is not an antiderivative of `−2/(1 + x²)` on
`ℝ`: its readings all differ by constants (F1-U) from one with derivative `+2/(1 + x²)`. -/
theorem ctl_rootSum_wrong_sign (env : ℕ → ℝ) :
    ¬ (dI (-1)).AntiderivOn env (fun t => -2 / (1 + t ^ 2)) Set.univ := by
  rintro ⟨-, F, hF, hD⟩
  obtain ⟨c, hc⟩ := (dI (-1)).readsOn_sub_const env isPreconnected_univ hF (readsOn_dI env (-1))
  have hFe : F = fun t => FI (-1) t + c := by
    funext t; have := hc t trivial; linarith
  have h1 := (hD 0 trivial).2
  have h2 : HasDerivAt F (((-1 : ℚ) : ℝ) * (-2 / (1 + 0 ^ 2))) 0 := by
    rw [hFe]; exact (hasDerivAt_FI (-1) 0).add_const c
  have := h1.unique h2
  norm_num at this

/-- **Non-vanishing is required** (§7.8, the review's example): `x` has no continuous logarithm on `(−1, 1)`. -/
example (ℓ : ℝ → ℂ) : ¬ ContLog (fun t => (t : ℂ)) (Set.Ioo (-1) 1) ℓ := fun h =>
  h.ne_zero (t := 0) ⟨by norm_num, by norm_num⟩ (by simp)

/-! ## `WellFormed` is not vacuous -/

/-- A sum over the roots of `R = 0`. -/
noncomputable def dZero : DForm := ⟨.rat 0, [⟨[.rat 0], X, [.x]⟩]⟩

/-- **Negative control: `R = 0`.** The sum over the (no) roots of `0` reads `0`, which differentiates to `0`, but
the claim is refused: `WellFormed` requires `R ≠ 0`. -/
theorem ctl_rootSum_zero_R (env : ℕ → ℝ) :
    dZero.ReadsOn env Set.univ (fun _ => 0) ∧ (∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t) ∧
      ¬ dZero.AntiderivOn env (fun _ => 0) Set.univ := by
  have hR : ∀ s ∈ dZero.sums, s.polyR env = 0 := by
    intro s hs
    simp only [dZero, List.mem_singleton] at hs; subst hs
    rw [RootSum.polyR_cons, RootSum.polyR_nil]; simp [DExpr.val]
  have h0 : (⟨[.rat 0], X, [.x]⟩ : RootSum).roots env = ∅ := by
    rw [RootSum.roots, hR ⟨[.rat 0], X, [.x]⟩ (by simp [dZero])]; simp
  refine ⟨⟨fun _ _ _ => 0, fun j α hα => ?_, fun t _ => ?_⟩, fun t => hasDerivAt_const t 0, ?_⟩
  · have hj : dZero.sums.get j = ⟨[.rat 0], X, [.x]⟩ := by
      obtain ⟨j, hj⟩ := j
      simp only [dZero, List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      rfl
    rw [hj, h0] at hα
    simp at hα
  · rw [dZero, DForm.sumsVal_cons, DForm.sumsVal_nil, h0]
    simp [DExpr.val]
  · rintro ⟨hW, -⟩
    exact (hW ⟨[.rat 0], X, [.x]⟩ (by simp [dZero])).2.1 (hR ⟨[.rat 0], X, [.x]⟩ (by simp [dZero]))

/-- **Negative control: `R` mentions `x`.** -/
example (env : ℕ → ℝ) : ¬ (⟨[.x, .rat 1], X, [.x]⟩ : RootSum).WellFormed env Set.univ := by
  rintro ⟨h, -⟩
  simpa [DExpr.hasX] using (h .x (by simp)).1

/-- **Negative control: an `S` coefficient undefined on the interval** (`log x` at `−1`). -/
example (env : ℕ → ℝ) : ¬ (⟨[.rat 1, .rat 1], X, [.log .x, .rat 1]⟩ : RootSum).WellFormed env Set.univ := by
  rintro ⟨-, -, h⟩
  have := h (-1) trivial (.log .x) (by simp)
  norm_num [DExpr.DefinedAt, DExpr.val] at this

end Adr72Test
