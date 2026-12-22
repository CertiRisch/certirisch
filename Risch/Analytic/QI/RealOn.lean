import Risch.Analytic.QI.RealFormK
import Risch.Analytic.Coverage3b
import Risch.Analytic.RealForm

/-!
# ADR 0076 Q2: the real form's derivative on intervals (QI-RE's core, `realFormK_hasDerivAt`)

For any certificate that `checkTowerIntegralK` accepts and any family meeting `RealReadOn`, the real form
`realFormK` has the real integrand as derivative at every point of the open set. A6b's local step, generalized:
log terms with coefficients in `K` are handled like root-sum terms, by a local logarithm whose imaginary part differs
from the continuous argument by a constant (`ArgRep`). Proved first, in scratch (ADR 0076 §4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.S2 Risch.M2I Risch.Analytic Risch.Analytic.AC3 Risch.Analytic.A6b
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} {T : TowerK K n}

/-- A local logarithm `P` of `p` at `t` whose real part is `log‖U‖` and whose imaginary part differs from the
continuous argument `θ` by a constant, near `t`. -/
def ArgRep (t : ℝ) (p : M (t : ℂ)) (U : ℝ → ℂ) (θ : ℝ → ℝ) (P : ℂ → ℂ) : Prop :=
  ∃ hP : AnalyticAt ℂ P t, expAn (t : ℂ) (mk (t : ℂ) P hP.meromorphicAt) = p ∧
    (∀ᶠ s : ℝ in 𝓝 t, Real.log ‖U s‖ = (P s).re) ∧
    ∀ᶠ s : ℝ in 𝓝 t, θ s - (P s).im = θ t - (P t).im

theorem argRep_exists {t : ℝ} {p : M (t : ℂ)} {U : ℝ → ℂ} {θ : ℝ → ℝ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g t) (hp : p = mk (t : ℂ) g hg.meromorphicAt)
    (hU : ∀ᶠ s : ℝ in 𝓝 t, U s = g s) (hU0 : U t ≠ 0) (hθc : ContinuousAt θ t)
    (hθe : ∀ᶠ s : ℝ in 𝓝 t, U s = (‖U s‖ : ℂ) * Complex.exp (θ s * Complex.I)) :
    ∃ P, ArgRep t p U θ P := by
  have hg0 : g t ≠ 0 := by rw [← hU.self_of_nhds]; exact hU0
  obtain ⟨P, hP, hexp⟩ := local_log hg hg0
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · rw [expAn_mk hP, hp, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hexp] with z hz
    exact hz
  · filter_upwards [hU, ev_real hexp] with s h1 h2
    rw [h1, ← h2, Complex.norm_exp, Real.log_exp]
  · have hd : ∀ᶠ s : ℝ in 𝓝 t, ∃ n : ℤ, θ s - (P s).im = n * (2 * Real.pi) := by
      filter_upwards [hU, ev_real hexp, hθe] with s h1 h2 h3
      have hSe : U s = Complex.exp (P s) := by rw [h1, ← h2]
      have hn : ‖U s‖ ≠ 0 := by rw [hSe, Complex.norm_exp]; exact (Real.exp_pos _).ne'
      have hnC : (‖U s‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      have h4 : Complex.exp (θ s * Complex.I) = Complex.exp ((P s).im * Complex.I) := by
        have h5 : (‖U s‖ : ℂ) * Complex.exp (θ s * Complex.I) =
            (‖U s‖ : ℂ) * Complex.exp ((P s).im * Complex.I) := by
          rw [← h3, hSe, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          exact (Complex.re_add_im (P s)).symm
        exact mul_left_cancel₀ hnC h5
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn'
      simp at this
      linarith
    have hcont : ContinuousAt (fun s : ℝ => θ s - (P s).im) t :=
      hθc.sub (Complex.continuous_im.continuousAt.comp
        (hP.continuousAt.comp Complex.continuous_ofReal.continuousAt))
    exact eventually_eq_of_two_pi hcont hd

/-- With an `ArgRep`, `Re(β·P)` is the real form's term up to a constant near `t`, for every coefficient `β`. -/
theorem argRep_term {t : ℝ} {p : M (t : ℂ)} {U : ℝ → ℂ} {θ : ℝ → ℝ} {P : ℂ → ℂ} (h : ArgRep t p U θ P) (β : ℂ) :
    ∀ᶠ s : ℝ in 𝓝 t, β.re * Real.log ‖U s‖ - β.im * θ s - (β * P s).re =
      β.re * Real.log ‖U t‖ - β.im * θ t - (β * P t).re := by
  obtain ⟨-, -, hre, hd⟩ := h
  have hmul : ∀ s : ℝ, (β * P s).re = β.re * (P s).re - β.im * (P s).im := fun s => by
    simp [Complex.mul_re]
  filter_upwards [hre, hd] with s hs hds
  rw [hs, hre.self_of_nhds, hmul, hmul]
  linear_combination (-β.im) * hds

/-- **QI-RE's core.** For any checked certificate, on an open `J`, with `RealReadOn`: the real form has derivative
`F` at every point of `J`. -/
theorem realFormK_hasDerivAt (κ : K →+* ℂ) (top : LvlK K n) (c : TowerIntegralCertK T top)
    (hc : checkTowerIntegralK T top c = true) (J : Set ℝ) (hJ : IsOpen J) (F : ℝ → ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ)
    (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ)
    (hR : RealReadOn κ top c J F φ V U θU S θS) :
    ∀ t ∈ J, HasDerivAt (realFormK κ c V U θU S θS) (F t) t := by
  classical
  intro t ht
  obtain ⟨hφ, htopR, hVR, hUR, hSR⟩ := hR
  have hJt : J ∈ 𝓝 t := hJ.mem_nhds ht
  obtain ⟨hD, hcst⟩ := hφ t ht
  set ψ := φ t ht
  -- representatives at `t`
  obtain ⟨gV, hgV, hVe, hVev⟩ := hVR t ht
  obtain ⟨gT, hgT, hTe, hTev⟩ := htopR t ht
  have hVe' : ψ c.v = mk (t : ℂ) gV hgV.meromorphicAt := hVe
  have hTe' : ψ top = mk (t : ℂ) gT hgT.meromorphicAt := hTe
  -- local logarithms of the log arguments, keyed by the argument
  let Lf : LvlK K n → ℂ → ℂ := fun a =>
    if h : ∃ P, ArgRep t (ψ a) (U a) (θU a) P then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ P, ArgRep t (ψ a) (U a) (θU a) P
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, ArgRep t (ψ cu.2) (U cu.2) (θU cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨hrep, hU0, hθ⟩ := hUR cu hcu
    obtain ⟨g, hg, he, hev⟩ := hrep t ht
    have h : ∃ P, ArgRep t (ψ cu.2) (U cu.2) (θU cu.2) P :=
      argRep_exists hg he hev (hU0 t ht) (hθ.1.continuousAt hJt)
        (Filter.mem_of_superset hJt fun s hs => hθ.2 s hs)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  -- local logarithms of the root-sum terms
  let Pf : RootSumC K (LvlK K n) → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rootArgK (t : ℂ) ψ rs α) (S rs α) (θS rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rootArgK (t : ℂ) ψ rs α) (S rs α) (θS rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ rs,
      RootRep t (rootArgK (t : ℂ) ψ rs α) (S rs α) (θS rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨hrep, hS0, hθ⟩ := hSR rs hrs α hα
    obtain ⟨g, hg, he, hev⟩ := hrep t ht
    have h : ∃ P, RootRep t (rootArgK (t : ℂ) ψ rs α) (S rs α) (θS rs α) α P :=
      rootRep_exists α hg he hev (hS0 t ht) fun him =>
        ⟨(hθ him).1.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => (hθ him).2 s hs⟩
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  -- the branches
  let ℓ : LvlK K n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumC K (LvlK K n) → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : LogBrK (t : ℂ) ψ c ℓ := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : RootBrK (t : ℂ) κ ψ c ρ := fun rs hrs α hα =>
    ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  -- the certificate's identity (AC-3b's `certGerm_of` argument, at `ψ`)
  have hder : (antiGermK (t : ℂ) κ ψ c ℓ ρ)′ = ψ top := by
    rw [antiGermK_deriv (t : ℂ) κ ψ c ℓ ρ hℓ hρ,
      checkTowerIntegralK_sound_gen (C := ℂ) c hc κ ψ hD hcst (const_deriv (t : ℂ))]
    congr 2
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    rw [hcst]
  -- the complex antiderivative near `t`
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => κ cu.1 * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => κ cu.1 * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumC K (LvlK K n), ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ rootsCK κ rs, α * Pf rs α z) t,
      ∑ α ∈ rootsCK κ rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (rootsCK κ rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ rootsCK κ rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGermK (t : ℂ) κ ψ c ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => algebraMap ℂ (M (t : ℂ)) (κ cu.1) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => κ cu.1 * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt :=
      List.map_congr_left fun cu _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ rootsCK κ rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGermK]
    rw [l1, l2, e1, e3, hVe', mk_add, mk_add]
    rfl
  rw [hmk, deriv_mk, hTe', mk_eq_mk] at hder
  have hdt : deriv Gc t = gT t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hgT.continuousAt hder
  have hGd : HasDerivAt Gc (gT t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hreal : gT t = (F t : ℂ) := hTev.self_of_nhds.symm
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (F t) t := by
    have := hGd.real_of_complex
    rwa [hreal, Complex.ofReal_re] at this
  -- the real form is `Re Gc` plus a constant near `t`
  let C₁ : ℝ := (c.logs.map fun cu =>
    ((κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t - (κ cu.1 * Lf cu.2 t).re)).sum
  let C₂ : ℝ := (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs,
      (κ cu.1).re * Real.log ‖U cu.2 s‖ - (κ cu.1).im * θU cu.2 s - (κ cu.1 * Lf cu.2 s).re =
        (κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t - (κ cu.1 * Lf cu.2 t).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => argRep_term (hLrep cu hcu) (κ cu.1)
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θS rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsCK κ rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realFormK κ c V U θU S θS =ᶠ[𝓝 t] fun s => (Gc s).re + C₁ + C₂ := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realFormK, Gc, C₁, C₂, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 s‖ - (κ cu.1).im * θU cu.2 s) =
        c.logs.map fun cu => ((κ cu.1 * Lf cu.2 s).re +
          ((κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t - (κ cu.1 * Lf cu.2 t).re)) :=
      List.map_congr_left fun cu hcu => by have := hl cu hcu; linarith
    have er : (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θS rs α s)) =
        c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact ((hRe.add_const C₁).add_const C₂).congr_of_eventuallyEq hEq

end

end Risch.Analytic.QI
