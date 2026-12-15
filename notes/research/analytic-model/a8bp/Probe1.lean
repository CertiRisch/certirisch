import Mathlib

open scoped Topology ContDiff

/-- A one-dimensional continuous linear map with nonzero value at `1` is invertible. -/
theorem isInvertible_of_apply_one {L : ℂ →L[ℂ] ℂ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (L 1) h) |>.trans (ContinuousLinearEquiv.refl ℂ ℂ), ?_⟩
  ext; simp

/-- Risk 1 probe: the implicit function of an analytic equation is analytic (n = ω). -/
example : True := by
  let f : ℂ × ℂ → ℂ := fun p => p.2 ^ 2 - p.1
  have hf : AnalyticAt ℂ f ((1 : ℂ), (1 : ℂ)) := (analyticAt_snd.pow 2).sub analyticAt_fst
  have cdf : ContDiffAt ℂ ω f ((1 : ℂ), (1 : ℂ)) := hf.contDiffAt
  have hd : HasFDerivAt f ((2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ)
      ((1 : ℂ), (1 : ℂ)) := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) ((1 : ℂ), (1 : ℂ)) :=
      hasFDerivAt_snd
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) ((1 : ℂ), (1 : ℂ)) :=
      hasFDerivAt_fst
    convert (h2.pow 2).sub h1 using 1
    ext <;> simp
  have hinv : (fderiv ℂ f ((1 : ℂ), (1 : ℂ)) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hd.fderiv]; exact isInvertible_of_apply_one (by simp)
  have hψ : AnalyticAt ℂ (cdf.implicitFunction (by simp) hinv) 1 :=
    (cdf.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  have hroot : ∀ᶠ x in 𝓝 (1 : ℂ), f (x, cdf.implicitFunction (by simp) hinv x) = f (1, 1) :=
    cdf.eventually_apply_implicitFunction (by simp) hinv
  trivial
