import Risch.Analytic.Coverage3b
import Risch.Analytic.TrigCross

/-!
# ADR 0068 AC-3c: the real form across an interval, for `TowerIntegralCertK`

Signed off by the lead (2026-12-14) as ADR 0068 §13 (AC-3c-S generic in the certificate; the `runE`
corollary is a follow-up, §5).

* D-GK `realFormK` (signed off).
* A6d's generic layer with the certificate's coefficients read by a real `κ'` (copied from
  `Risch/Analytic/TrigCross.lean`, `RealForm.lean`, `Glue.lean`, `Antideriv.lean`, renamed `…K`):
  `realForm_hasDerivAt_genK`, `realForm_hasDerivAt_gen_onK`, `exclSetK`, `exclSet_discrete_genK`,
  `cross_reps_exist_genK`, with `logArgK_ne_zero`, `rootArgK_ne_zero`, `rootArgK_coherent`, `v_mem_AnGK`.
* **AC-3c-S** `realForm_cross_K`.
-/

open Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace Risch.Analytic.AC3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic Risch.S2b
open Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c
open Risch.Build (ExpLog)
open scoped Differential

section GK

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
  {f : LvlK K₀ n}

/-- **D-GK (for sign-off).** A6b's real form for `TowerIntegralCertK`, coefficients read by `κ'`
(real on `K₀`, `RealK κ'`, so `κ'(cᵢ)` is real):
`G_ℝ(t) = Re V(t) + Σ Re κ'(cᵢ)·log‖Uᵢ(t)‖ + Σ_rs Σ_α (Re α·log‖S_α(t)‖ − Im α·θ_α(t))`. -/
def realFormK (κ' : K₀ →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ)
    (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ) (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => (κ' cu.1).re * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum


open Classical

/-- A checked certificate's log arguments are nonzero, so `φ uᵢ ≠ 0` for every ring hom `φ`. -/
theorem logArgK_ne_zero {f₀ : LvlK K₀ n} (c : TowerIntegralCertK T f₀)
    (hc : checkTowerIntegralK T f₀ c = true) {L : Type*} [Field L]
    (φ : LvlK K₀ n →+* L) : ∀ cu ∈ c.logs, φ cu.2 ≠ 0 := by
  simp only [checkTowerIntegralK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro cu hcu
  exact (map_ne_zero φ).2 (hc.1.1 cu hcu).2

/-- A checked certificate's root-sum terms are nonzero at every root of `κ'(R)`: `rootOkC`'s
`S·A − B = R·Q` with `B ≠ 0`. -/
theorem rootArgK_ne_zero (z₀ : ℂ) (κ' : K₀ →+* ℂ) {f₀ : LvlK K₀ n} (c : TowerIntegralCertK T f₀)
    (hc : checkTowerIntegralK T f₀ c = true) (φ : LvlK K₀ n →+* M z₀)
    (hφc : ∀ c, φ (LvlK.cst n c) = algebraMap ℂ (M z₀) (κ' c)) :
    ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, rootArgK z₀ φ rs α ≠ 0 := by
  simp only [checkTowerIntegralK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro rs hrs α hα
  have h := hc.1.2 rs hrs
  simp only [rootOkC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, -⟩, -⟩, -⟩, hB⟩, -⟩, -⟩, hinv⟩, -⟩ := h
  set Rq := CompPoly.CPolynomial.toPoly rs.R with hRq
  have hRq0 : Rq ≠ 0 := by
    rw [hRq, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hR0
  have hcomp : φ.comp (LvlK.cst n) = (algebraMap ℂ (M z₀)).comp κ' := RingHom.ext fun c => hφc c
  have hα' : α ∈ (Rq.map κ').roots := by
    have := hα; simp only [rootsCK] at this; convert Multiset.mem_toFinset.1 this
  have hr : ((CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (LvlK.cst n) rs.R)).map φ).eval
      (algebraMap ℂ (M z₀) α) = 0 := by
    have hP : Rq.map κ' ≠ 0 := (Polynomial.map_ne_zero_iff κ'.injective).mpr hRq0
    have h0 : (Rq.map κ').eval α = 0 := ((Polynomial.mem_roots hP).mp hα').eq_zero
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map, hcomp, ← Polynomial.map_map,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, ← hRq, h0, map_zero]
  have h1 := congrArg (fun p => ((CompPoly.CPolynomial.toPoly p).map φ).eval (algebraMap ℂ (M z₀) α)) hinv
  simp only [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h1
  rw [hr, zero_mul] at h1
  have hSA := sub_eq_zero.mp h1
  intro h0
  apply (map_ne_zero φ).mpr hB
  rw [← hSA]
  have : ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α) = rootArgK z₀ φ rs α := rfl
  rw [this, h0, zero_mul]

/-- Root-sum terms of coherent maps are coherent. -/
theorem rootArgK_coherent (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (LvlK K₀ n →+* M (s : ℂ)))
    (hφ : ∀ a : LvlK K₀ n, CohF I fun s hs => φ s hs a) (rs : RootSumC K₀ (LvlK K₀ n))
    (α : ℂ) : CohF I fun s hs => rootArgK (s : ℂ) (φ s hs) rs α := by
  let P := CompPoly.CPolynomial.toPoly rs.S
  have hrw : ∀ s (hs : s ∈ I), rootArgK (s : ℂ) (φ s hs) rs α =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i := by
    intro s hs
    show (P.map (φ s hs)).eval _ = _
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp only [Polynomial.coeff_map]
  have := CohF.sum (I := I) (Finset.range (P.natDegree + 1))
    (p := fun i s hs => φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i)
    (fun i _ => (hφ _).mul ((CohF.const α).pow i))
  intro r hr
  obtain ⟨A, eA⟩ := this r hr
  refine ⟨A, ?_⟩
  filter_upwards [eA] with s e hs
  rw [hrw s hs]; exact e hs

/-- At a point with branches, `v`'s germ is analytic when the antiderivative germ is. -/
theorem v_mem_AnGK {z₀ : ℂ} (κ' : K₀ →+* ℂ) {f₀ : LvlK K₀ n} (c : TowerIntegralCertK T f₀)
    (φ : LvlK K₀ n →+* M z₀) (ℓ : LvlK K₀ n → M z₀) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀)
    (hℓ : LogBrK z₀ φ c ℓ) (hρ : RootBrK z₀ κ' φ c ρ)
    (hA : antiGermK z₀ κ' φ c ℓ ρ ∈ AnG z₀) : φ c.v ∈ AnG z₀ := by
  have hl : (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * ℓ cu.2).sum ∈ anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨cu, hcu, rfl⟩ := List.mem_map.1 hx
    exact const_mul_mem _ (hℓ cu hcu).1
  have hr : (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M z₀) α * ρ rs α).sum ∈
      anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hx
    exact (anSub z₀).sum_mem fun α hα => const_mul_mem _ (hρ rs hrs α hα).1
  have e : φ c.v = antiGermK z₀ κ' φ c ℓ ρ -
      (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ' cu.1) * ℓ cu.2).sum -
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := by
    simp only [antiGermK]; ring
  rw [e]
  exact (anSub z₀).sub_mem ((anSub z₀).sub_mem hA hl) hr

/-- The excluded set: the points of `J` where some log argument or root-sum term has no local
logarithm for the given map (A6c's D-Z with `κ'`). -/
def exclSetK (κ' : K₀ →+* ℂ) {f₀ : LvlK K₀ n} (J : Set ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ))) (c : TowerIntegralCertK T f₀) : Set ℝ :=
  {s | ∃ hs : s ∈ J,
    (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2) ∨
    (∃ rs ∈ c.roots, ∃ α ∈ rootsCK κ' rs,
      ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArgK (s : ℂ) (φ s hs) rs α)}

/-- **A6d-L (the local step, generic).** At a real `t`, for any ring hom `φ` of the tower into
`M t` and any function `Fc` analytic at `t` whose germ is the certificate's derivative read through
`φ` (`hid`), with representatives near `t` (values nonzero at `t`) and continuous arguments near `t`:
the real form has derivative `Re Fc(t)` at `t`. (ADR 0050's `realForm_hasDerivAt_at` with its run
replaced by `hid`.) -/
theorem realForm_hasDerivAt_genK {f₀ : LvlK K₀ n} (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f₀)
    (t : ℝ) (φ : LvlK K₀ n →+* M (t : ℂ)) (Fc : ℂ → ℂ) (hF : AnalyticAt ℂ Fc t)
    (hid : mk (t : ℂ) Fc hF.meromorphicAt = (φ c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M (t : ℂ)) (κ' cu.1) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        algebraMap ℂ (M (t : ℂ)) α * Differential.logDeriv (rootArgK (t : ℂ) φ rs α)).sum)
    (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
    (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rootArgK (t : ℂ) φ rs α = mk (t : ℂ) g hg.meromorphicAt ∧
        ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realFormK κ' c V U S θ) (Fc t).re t := by
  classical
  obtain ⟨gV, hgV, hVe, hVev⟩ := hV
  -- the chosen local logarithms, keyed by argument
  let Lf : LvlK K₀ n → ℂ → ℂ := fun a =>
    if h : ∃ L, LogRep t (φ a) (U a) L then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ L, LogRep t (φ a) (U a) L
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, LogRep t (φ cu.2) (U cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨g, hg, he, hev⟩ := hU cu hcu
    have h : ∃ L, LogRep t (φ cu.2) (U cu.2) L := logRep_exists hg he hev (hU0 cu hcu)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  let Pf : RootSumC K₀ (LvlK K₀ n) → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rootArgK (t : ℂ) φ rs α) (S rs α) (θ rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rootArgK (t : ℂ) φ rs α) (S rs α) (θ rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      RootRep t (rootArgK (t : ℂ) φ rs α) (S rs α) (θ rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨g, hg, he, hev⟩ := hS rs hrs α hα
    have h : ∃ P, RootRep t (rootArgK (t : ℂ) φ rs α) (S rs α) (θ rs α) α P :=
      rootRep_exists α hg he hev (hS0 rs hrs α hα) (hθ rs hrs α hα)
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  -- the branches they give
  let ℓ : LvlK K₀ n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : LogBrK (t : ℂ) φ c ℓ := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : RootBrK (t : ℂ) κ' φ c ρ := fun rs hrs α hα =>
    ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  -- the complex antiderivative near `t`
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => κ' cu.1 * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => κ' cu.1 * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumC K₀ (LvlK K₀ n), ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ rootsCK κ' rs, α * Pf rs α z) t,
      ∑ α ∈ rootsCK κ' rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (rootsCK κ' rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ rootsCK κ' rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGermK (t : ℂ) κ' φ c ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => algebraMap ℂ (M (t : ℂ)) (κ' cu.1) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => κ' cu.1 * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt := by
      refine List.map_congr_left fun cu _ => ?_
      exact mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ rootsCK κ' rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGermK]
    rw [l1, l2, e1, e3, hVe, mk_add, mk_add]
    rfl
  -- its derivative is `Fc` near `t`
  have hder : (antiGermK (t : ℂ) κ' φ c ℓ ρ)′ = mk (t : ℂ) Fc hF.meromorphicAt := by
    rw [antiGermK_deriv (t : ℂ) κ' φ c ℓ ρ hℓ hρ, hid]
  rw [hmk, deriv_mk, mk_eq_mk] at hder
  have hdt : deriv Gc t = Fc t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hF.continuousAt hder
  have hGd : HasDerivAt Gc (Fc t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (Fc t).re t := hGd.real_of_complex
  -- the real form is `Re Gc` plus a constant near `t`
  let K : ℝ := (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs, Real.log ‖U cu.2 s‖ = (Lf cu.2 s).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => (hLrep cu hcu).choose_spec.2
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsCK κ' rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realFormK κ' c V U S θ =ᶠ[𝓝 t] fun s => (Gc s).re + K := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realFormK, Gc, K, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => (κ' cu.1).re * Real.log ‖U cu.2 s‖) =
        c.logs.map fun cu => (κ' cu.1 * Lf cu.2 s).re :=
      List.map_congr_left fun cu hcu => by
        rw [hl cu hcu, Complex.mul_re, hκ' cu.1, zero_mul, sub_zero]
    have er : (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s)) =
        c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact (hRe.add_const K).congr_of_eventuallyEq hEq




/-- A6d-L on `J \ Z`: the generic local step at every point of the open set `J \ Z`. -/
theorem realForm_hasDerivAt_gen_onK {f₀ : LvlK K₀ n} (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f₀)
    (J : Set ℝ) (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ' cu.1) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArgK (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ)
    (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
    (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      RealRep (J \ Z) (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    (hJZo : IsOpen (J \ Z)) :
    ∀ t ∈ J \ Z, HasDerivAt (realFormK κ' c V U S θ) (Fc t).re t := by
  intro t ht
  have hJt : J \ Z ∈ 𝓝 t := hJZo.mem_nhds ht
  refine realForm_hasDerivAt_genK κ' hκ' c t (φ t ht.1) Fc (hF t ht.1) (hid t ht.1) V U S θ
    (hV t ht) (fun cu hcu => hU cu hcu t ht) (fun cu hcu => hU0 cu hcu t ht)
    (fun rs hrs α hα => hS rs hrs α hα t ht) (fun rs hrs α hα => hS0 rs hrs α hα t ht)
    (fun rs hrs α hα him => ?_)
  obtain ⟨hθc, hθe⟩ := hθ rs hrs α hα him
  exact ⟨hθc.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => hθe s hs⟩


/-- A6c-E1 for any coherent family: the excluded set is closed and discrete in `J`. -/
theorem exclSet_discrete_genK {f₀ : LvlK K₀ n} (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f₀)
    (hc : checkTowerIntegralK T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (hφc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ' c))
    (hcoh : ∀ a : LvlK K₀ n, CohF J fun s hs => φ s hs a) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSetK κ' J φ c := by
  have hlog : ∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin J := fun cu hcu =>
    branch_codiscrete J hJo (hcoh cu.2) (fun s hs => logArgK_ne_zero c hc (φ s hs) cu hcu)
  have hroot : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, {s : ℝ | ∀ hs : s ∈ J,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArgK (s : ℂ) (φ s hs) rs α} ∈ codiscreteWithin J :=
    fun rs hrs α hα => branch_codiscrete J hJo (rootArgK_coherent J φ hcoh rs α)
      (fun s hs => rootArgK_ne_zero (s : ℂ) κ' c hc (φ s hs) (hφc s hs) rs hrs α hα)
  intro x hx
  have hl : ∀ᶠ t in 𝓝[≠] x, ∀ cu ∈ c.logs.toFinset, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = φ t hs cu.2 := by
    refine (Filter.eventually_all_finset _).2 fun cu hcu => ?_
    have := (mem_codiscreteWithin.1 (hlog cu (List.mem_toFinset.1 hcu)) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  have hr : ∀ᶠ t in 𝓝[≠] x, ∀ rs ∈ c.roots.toFinset, ∀ α ∈ rootsCK κ' rs, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = rootArgK (t : ℂ) (φ t hs) rs α := by
    refine (Filter.eventually_all_finset _).2 fun rs hrs => ?_
    refine (Filter.eventually_all_finset _).2 fun α hα => ?_
    have := (mem_codiscreteWithin.1 (hroot rs (List.mem_toFinset.1 hrs) α hα) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  filter_upwards [hl, hr] with t hl hr
  rintro ⟨htJ, (⟨cu, hcu, hne⟩ | ⟨rs, hrs, α, hα, hne⟩)⟩
  · exact hne (hl cu (List.mem_toFinset.2 hcu) htJ htJ)
  · exact hne (hr rs (List.mem_toFinset.2 hrs) α hα htJ htJ)


/-- A6c-E for any coherent family with the certificate's identity: representatives and continuous
arguments on `J \ Z` exist, `Z` the excluded set. -/
theorem cross_reps_exist_genK {f₀ : LvlK K₀ n} (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f₀)
    (hc : checkTowerIntegralK T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (hφc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ' c))
    (hcoh : ∀ a : LvlK K₀ n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ' cu.1) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArgK (s : ℂ) (φ s hs) rs α)).sum) :
    ∃ (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
      (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ),
      RealRep (J \ exclSetK κ' J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSetK κ' J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, RealRep (J \ exclSetK κ' J φ c)
        (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ exclSetK κ' J φ c, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ∀ s ∈ J \ exclSetK κ' J φ c, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ContArg (J \ exclSetK κ' J φ c) (S rs α) (θ rs α)) := by
  classical
  set Z := exclSetK κ' J φ c
  have hJZ : IsOpen (J \ Z) := open_diff hJo (exclSet_discrete_genK κ' hκ' c hc J hJo φ hφc hcoh)
  -- off `Z` every term has a branch
  have hlb : ∀ s (hs : s ∈ J \ Z), ∀ cu ∈ c.logs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 cu.2 := fun s hs cu hcu => by
    by_contra hne; exact hs.2 ⟨hs.1, .inl ⟨cu, hcu, hne⟩⟩
  have hrb : ∀ s (hs : s ∈ J \ Z), ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArgK (s : ℂ) (φ s hs.1) rs α :=
    fun s hs rs hrs α hα => by
      by_contra hne; exact hs.2 ⟨hs.1, .inr ⟨rs, hrs, α, hα, hne⟩⟩
  have hfree : ∀ s (hs : s ∈ J \ Z), ∃ (ℓ : LvlK K₀ n → M (s : ℂ)) (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M (s : ℂ)),
      LogBrK (s : ℂ) (φ s hs.1) c ℓ ∧ RootBrK (s : ℂ) κ' (φ s hs.1) c ρ := fun s hs => by
    refine ⟨fun a => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 a then h.choose else 0,
      fun rs α => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArgK (s : ℂ) (φ s hs.1) rs α
        then h.choose else 0, fun cu hcu => ?_, fun rs hrs α hα => ?_⟩
    · have h := hlb s hs cu hcu
      simp only [h, ↓reduceDIte]; exact h.choose_spec
    · have h := hrb s hs rs hrs α hα
      simp only [h, ↓reduceDIte]; exact h.choose_spec
  have hvA : ∀ s (hs : s ∈ J \ Z), φ s hs.1 c.v ∈ AnG (s : ℂ) := fun s hs => by
    obtain ⟨ℓ, ρ, hℓ, hρ⟩ := hfree s hs
    have hd : (antiGermK (s : ℂ) κ' (φ s hs.1) c ℓ ρ)′ = mk (s : ℂ) Fc (hF s hs.1).meromorphicAt := by
      rw [antiGermK_deriv (s : ℂ) κ' (φ s hs.1) c ℓ ρ hℓ hρ, hid s hs.1]
    exact v_mem_AnGK κ' c (φ s hs.1) ℓ ρ hℓ hρ (anG_of_deriv _ (hF s hs.1) hd)
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J \ Z), φ s hs.1 cu.2 ∈ AnG (s : ℂ) :=
    fun cu hcu s hs => by
      obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hlb s hs cu hcu)
      exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ∀ s (hs : s ∈ J \ Z),
      rootArgK (s : ℂ) (φ s hs.1) rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hrb s hs rs hrs α hα)
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh c.v)) hvA
  let U : LvlK K₀ n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) U' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh cu.2)) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep (J \ Z) (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) S' then h.choose
    else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs,
      RealRep (J \ Z) (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α) := fun rs hrs α hα => by
    have h : ∃ S', RealRep (J \ Z) (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) S' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (rootArgK_coherent J φ hcoh rs α))
        (hrootA rs hrs α hα)
    simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0 := fun cu hcu s hs =>
    (hU cu hcu).ne_zero hs (hlb s hs cu hcu)
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ∀ s ∈ J \ Z, S rs α s ≠ 0 := fun rs hrs α hα s hs =>
    (hS rs hrs α hα).ne_zero hs (hrb s hs rs hrs α hα)
  let θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg (J \ Z) (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, ContArg (J \ Z) (S rs α) (θ rs α) :=
    fun rs hrs α hα => by
      have h : ∃ θ', ContArg (J \ Z) (S rs α) θ' :=
        contArg_exists_open _ hJZ _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
      simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩



/-- **AC-3c-S (generic in the certificate, A6d's `realForm_cross_gen` pattern, A6c-U's shape).** For a
checked certificate over `K₀`, a real `κ'`, a family of differential ring homs `φ s` on an open
interval `J` that read constants through `κ'` and every element coherently (`CohF`, A6a's `run_gens`
for the run's maps), and a function `Fc` analytic on `J` whose germ is `φ s f`: there is a closed
discrete `Z` in `J` and representatives and continuous arguments on `J \ Z` such that `Re Fc` has an
antiderivative `F` on all of `J` with `F − G_ℝ` locally constant on `J \ Z`. -/
theorem realForm_cross_K (κ' : K₀ →+* ℂ) (hκ' : RealK κ') (c : TowerIntegralCertK T f)
    (hc : checkTowerIntegralK T f c = true) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K₀ n →+* M (s : ℂ)))
    (hφD : ∀ s hs a, φ s hs (T.D a) = (φ s hs a)′)
    (hφc : ∀ s hs c, φ s hs (LvlK.cst n c) = algebraMap ℂ (M (s : ℂ)) (κ' c))
    (hcoh : ∀ a : LvlK K₀ n, A6.CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (htop : ∀ s (hs : s ∈ J), φ s hs f = mk (s : ℂ) Fc (hF s hs).meromorphicAt) :
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ)
        (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ),
        A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, A6b.RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, A6b.RealRep (J \ Z)
          (fun s hs => rootArgK (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ' rs, α.im ≠ 0 → A6b.ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormK κ' c V U S θ y = F t - realFormK κ' c V U S θ t := by
  classical
  -- the identity at every point (S14′ over `K₀`)
  have hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M (s : ℂ)) (κ' cu.1) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsCK κ' rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArgK (s : ℂ) (φ s hs) rs α)).sum := by
    intro s hs
    rw [← htop s hs, checkTowerIntegralK_sound_gen (C := ℂ) c hc κ' (φ s hs) (hφD s hs) (hφc s hs)
      (const_deriv (s : ℂ))]
    congr 2
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    rw [hφc]
  set Z := exclSetK κ' J φ c
  have hZd := exclSet_discrete_genK κ' hκ' c hc J hJo φ hφc hcoh
  have hJZo := open_diff hJo hZd
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ :=
    cross_reps_exist_genK κ' hκ' c hc J hJo φ hφc hcoh Fc hF hid
  have hR := realForm_hasDerivAt_gen_onK κ' hκ' c J φ Fc hF hid Z V U S θ hV hU hS hU0 hS0
    (fun rs hrs α hα _ => hθ rs hrs α hα) hJZo
  -- an antiderivative of `Re Fc` on `J` (the FTC)
  have hfc : ContinuousOn (fun t : ℝ => (Fc t).re) J := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hF t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℝ, ∀ t ∈ J, HasDerivAt F (Fc t).re t := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨b₀, hb₀⟩
    · exact ⟨0, fun t ht => by simp [hJe] at ht⟩
    have hoc : J.OrdConnected := hJc.ordConnected
    exact ⟨fun u => ∫ x in b₀..u, (Fc x).re, fun t ht =>
      intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono (hoc.uIcc_subset hb₀ ht)).intervalIntegrable)
        (hfc.stronglyMeasurableAtFilter hJo t ht) (hfc.continuousAt (hJo.mem_nhds ht))⟩
  refine ⟨Z, hZd, V, U, S, θ, hV, hU, hS, fun rs hrs α hα _ => hθ rs hrs α hα, F, hFd, fun t ht => ?_⟩
  exact const_near hJZo (fun y hy => by
    have := (hFd y hy.1).sub (hR y hy); rwa [sub_self] at this) ht

end GK

end Risch.Analytic.AC3
