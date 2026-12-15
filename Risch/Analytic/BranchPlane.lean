import Risch.Analytic.BranchSuper
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# ADR 0067, stage A8-B′: branches on plane curves (class P)

For an algebraic input's curve `f(x, y) = 0` (monic in `y`), D-FB `fibreC C z` is the fibre polynomial `f(z, ·) ∈ ℂ[y]`
and D-BA `BranchAlong C J Y` says `Y` is a branch of `y` continued along the real set `J`.

* **A8-B′-P** `branch_of_simple_root`: through a simple root `c` of `f(z₀, ·)`, an analytic `Y` with `Y z₀ = c` and
  `f(z, Y z) = 0` near `z₀`; its germ is a branch (D-Br). Mathlib's implicit function theorem at order `ω`
  (`ContDiffAt.contDiffAt_implicitFunction`, `ContDiffAt.analyticAt`).
* **A8-B′-Pn** `branches_of_separable`: at a point with a separable fibre, exactly `n` branches, pairwise distinct, and
  every branch is one of them (a meromorphic branch is bounded, so analytic by Riemann's removable singularity theorem,
  `Complex.differentiableOn_update_limUnder_of_bddAbove`; then local uniqueness of the implicit function).
* **A8-B′-R** `realization_of_separable`: a realization (`AlgReal`, via `germReal`) at every such point.
* **A8-B′-J** `branch_along`: on an open preconnected `J ⊆ ℝ` of separable fibres, through each root `c` of
  `f(t₀, ·)`, one function analytic at every point of `J` with `f(z, Y z) = 0` near each (a continuous root
  function on `J` by connectedness, then `Y z` the root of `f(z, ·)` nearest to it).

D-FB, D-BA and the statements signed off by the lead, 2026-12-15 (ADR 0067 §20.9). Statement check:
`Test/Adr67Statements.lean`, `scripts/test_adr67_statements.py`. Tests: `Test/Adr67Bp.lean`.
-/

open Polynomial Filter Topology
open scoped Differential ContDiff

noncomputable section

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.GC

/-- **D-FB.** The fibre polynomial `f(z, ·) ∈ ℂ[y]`: the curve's polynomial with `x ↦ z`. Monic of degree `C.n` (the
curve is monic in `y`). -/
def fibreC (C : Curve) (z : ℂ) : ℂ[X] :=
  C.toPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z)

/-- **D-BA.** `Y` is a branch of `y` continued along the real set `J`: analytic at every point of `J`,
and `f(z, Y z) = 0` near every point of `J`. -/
def BranchAlong (C : Curve) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), (fibreC C z).eval (Y z) = 0

/-! ## The fibre polynomial -/

theorem eval_fibreC (C : Curve) (z y : ℂ) :
    (fibreC C z).eval y = y ^ C.n + ∑ i ∈ Finset.range C.n, polyFn (C.low.getD i 0) z * y ^ i := by
  simp [fibreC, Curve.toPoly, eval₂_finsetSum, polyFn, eval_map]

theorem fibreC_monic (C : Curve) (z : ℂ) : (fibreC C z).Monic := (Risch.GC.toPoly_monic C).map _

theorem toPoly_natDegree (C : Curve) : C.toPoly.natDegree = C.n := by
  unfold Curve.toPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow, ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (CompPoly.CPolynomial.toPoly (C.low.getD i 0)) *
    Polynomial.X ^ i)]
  exact Polynomial.degree_sum_fin_lt _

theorem fibreC_natDegree (C : Curve) (z : ℂ) : (fibreC C z).natDegree = C.n := by
  rw [fibreC, (Risch.GC.toPoly_monic C).natDegree_map, toPoly_natDegree]

/-- `f(z, y)` as a function on `ℂ × ℂ`. -/
def fibreF (C : Curve) (p : ℂ × ℂ) : ℂ := (fibreC C p.1).eval p.2

theorem fibreF_analytic (C : Curve) (u : ℂ × ℂ) : AnalyticAt ℂ (fibreF C) u := by
  have : fibreF C = fun p : ℂ × ℂ => p.2 ^ C.n + ∑ i ∈ Finset.range C.n,
      polyFn (C.low.getD i 0) p.1 * p.2 ^ i := funext fun p => eval_fibreC C p.1 p.2
  rw [this]
  refine (analyticAt_snd.pow _).add ?_
  have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := u) (Finset.range C.n)
    (f := fun i (p : ℂ × ℂ) => polyFn (C.low.getD i 0) p.1 * p.2 ^ i)
    (fun i _ => ((polyFn_analytic _ _).comp analyticAt_fst).mul (analyticAt_snd.pow _))
  convert h using 1
  ext p; simp

theorem fibreF_continuous (C : Curve) : Continuous (fibreF C) :=
  continuous_iff_continuousAt.2 fun u => (fibreF_analytic C u).continuousAt

/-! ## The implicit function at a simple root -/

theorem isInvertible_of_apply_one {L : ℂ →L[ℂ] ℂ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (L 1) h) |>.trans (ContinuousLinearEquiv.refl ℂ ℂ), ?_⟩
  ext; simp

/-- The implicit function at a simple root `w` of `f(t, ·)`, with its uniqueness on a product neighbourhood. -/
theorem ift (C : Curve) {t w : ℂ} (hw : (fibreC C t).IsRoot w)
    (hs : (derivative (fibreC C t)).eval w ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ t ∧ ψ t = w ∧ (∀ᶠ z in 𝓝 t, (fibreC C z).eval (ψ z) = 0) ∧
      ∃ r > 0, ∀ z v, dist z t < r → dist v w < r → ((fibreC C z).eval v = 0 ↔ ψ z = v) := by
  set u : ℂ × ℂ := (t, w)
  have cdf : ContDiffAt ℂ ω (fibreF C) u := (fibreF_analytic C u).contDiffAt
  have h1 : HasFDerivAt (fibreF C) (fderiv ℂ (fibreF C) u) u :=
    ((fibreF_analytic C u).differentiableAt).hasFDerivAt
  have h2 := h1.comp w (hasFDerivAt_prodMk_right t w)
  have h3 : HasFDerivAt (fun y => (fibreC C t).eval y)
      ((1 : ℂ →L[ℂ] ℂ).smulRight ((derivative (fibreC C t)).eval w)) w :=
    (Polynomial.hasDerivAt _ w).hasFDerivAt
  have h4 := h2.unique h3
  have hinv : (fderiv ℂ (fibreF C) u ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine isInvertible_of_apply_one ?_
    rw [h4]; simpa using hs
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hF0 : fibreF C u = 0 := hw
  refine ⟨cdf.implicitFunction pn hinv, (cdf.contDiffAt_implicitFunction pn hinv).analyticAt,
    cdf.implicitFunction_apply_self pn hinv, ?_, ?_⟩
  · filter_upwards [cdf.eventually_apply_implicitFunction pn hinv] with z hz
    rw [← hF0]; exact hz
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (cdf.eventually_apply_eq_iff_implicitFunction pn hinv)
    refine ⟨r, hr, fun z v hz hv => ?_⟩
    have := hball (y := (z, v)) (by rw [Prod.dist_eq]; exact max_lt hz hv)
    rw [hF0] at this
    exact this

/-- Germ-level uniqueness: a continuous solution through `(t, w)` agrees with the implicit function near `t`. -/
theorem ift_unique (C : Curve) {t w : ℂ} {ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hu : ∀ z v, dist z t < r → dist v w < r → ((fibreC C z).eval v = 0 ↔ ψ z = v))
    {g : ℂ → ℂ} (hg : ContinuousAt g t) (hgt : g t = w) (hg0 : ∀ᶠ z in 𝓝 t, (fibreC C z).eval (g z) = 0) :
    g =ᶠ[𝓝 t] ψ := by
  have hb : ∀ᶠ z in 𝓝 t, dist (g z) w < r := by
    have := hg.eventually (Metric.ball_mem_nhds (g t) hr)
    rw [hgt] at this; exact this
  filter_upwards [hb, hg0, Metric.ball_mem_nhds t hr] with z hz1 hz2 hz3
  exact ((hu z (g z) hz3 hz1).1 hz2).symm

theorem deriv_ne_of_separable {p : ℂ[X]} (hsep : p.Separable) {c : ℂ} (hc : p.IsRoot c) :
    (derivative p).eval c ≠ 0 := by
  intro hd
  obtain ⟨a, b, h⟩ := hsep
  have := congrArg (eval c) h
  simp only [eval_add, eval_mul, hc.eq_zero, hd, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

variable (z₀ : ℂ)

/-! ## From `fibreC` to D-Br -/

theorem sum_mk {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z₀) :
    ∃ h, ∑ i ∈ s, mk z₀ (f i) (hf i) = mk z₀ (fun z => ∑ i ∈ s, f i z) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨MeromorphicAt.const 0 z₀, by simp; rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, hs⟩ := ih
    refine ⟨((hf a).add h).congr (Filter.Eventually.of_forall fun z => by simp [Finset.sum_insert ha]), ?_⟩
    rw [Finset.sum_insert ha, hs, mk_add, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp [Finset.sum_insert ha]

/-- `f(z, Y) = 0` in the germ field iff `f(z, Y z) = 0` on a punctured neighbourhood. -/
theorem curveEval_mk_eq_zero {C : Curve} {Y : ℂ → ℂ} (hY : MeromorphicAt Y z₀) :
    curveEval z₀ C (mk z₀ Y hY) = 0 ↔ ∀ᶠ z in 𝓝[≠] z₀, (fibreC C z).eval (Y z) = 0 := by
  have hE : curveEval z₀ C (mk z₀ Y hY) = mk z₀ Y hY ^ C.n + ∑ i ∈ Finset.range C.n,
      mk z₀ (polyFn (C.low.getD i 0)) (polyFn_analytic _ z₀).meromorphicAt * mk z₀ Y hY ^ i := by
    simp only [curveEval, Curve.toPoly, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
      coe_eval₂RingHom, mk_polyFn]
  obtain ⟨h, hs⟩ := sum_mk z₀ (Finset.range C.n)
    (fun i => polyFn (C.low.getD i 0) * Y ^ i) (fun i => (polyFn_analytic _ z₀).meromorphicAt.mul (hY.pow i))
  rw [hE]
  simp only [mk_pow, mk_mul]
  rw [hs, mk_add, show (0 : M z₀) = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀) from rfl, mk_eq_mk]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun z => ?_)
  simp [eval_fibreC]

/-- The germ of an analytic solution is a branch (the bridge from `fibreC` to D-Br's `curveEval`). -/
theorem curveBranch_of_eventually {inp : AlgInput} {Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y z₀)
    (h : ∀ᶠ z in 𝓝 z₀, (fibreC inp.C z).eval (Y z) = 0) :
    CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) :=
  (curveEval_mk_eq_zero z₀ hY.meromorphicAt).2 (h.filter_mono nhdsWithin_le_nhds)

/-- **A8-B′-P.** Through a simple root of the fibre, an analytic branch (the implicit function at order `ω`). -/
theorem branch_of_simple_root (inp : AlgInput) {c : ℂ} (hc : (fibreC inp.C z₀).IsRoot c)
    (hs : (derivative (fibreC inp.C z₀)).eval c ≠ 0) :
    ∃ Y : ℂ → ℂ, ∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧
      (∀ᶠ z in 𝓝 z₀, (fibreC inp.C z).eval (Y z) = 0) ∧ CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) := by
  obtain ⟨ψ, hψ, hψ0, hev, -⟩ := ift inp.C hc hs
  exact ⟨ψ, hψ, hψ0, hev, curveBranch_of_eventually z₀ hψ hev⟩


/-! ## Continuation along real points -/

theorem dist_ofReal (x y : ℝ) : dist (x : ℂ) (y : ℂ) = dist x y := Complex.isometry_ofReal.dist_eq x y

/-- Helper (no statement depends on it): `f` is a root function of the curve's fibres on `I`. -/
def RootOn (C : Curve) (I : Set ℝ) (f : ℝ → ℂ) : Prop := ∀ s ∈ I, (fibreC C s).eval (f s) = 0

/-- The implicit function at a simple root, with analyticity and the equation on a neighbourhood. -/
theorem ift_nhd (C : Curve) {t w : ℂ} (hsep : (fibreC C t).Separable) (hw : (fibreC C t).IsRoot w) :
    ∃ ψ : ℂ → ℂ, ψ t = w ∧ (∀ᶠ z in 𝓝 t, AnalyticAt ℂ ψ z ∧ (fibreC C z).eval (ψ z) = 0) ∧
      ∃ r > 0, ∀ z v, dist z t < r → dist v w < r → ((fibreC C z).eval v = 0 ↔ ψ z = v) := by
  obtain ⟨ψ, hψ, hψt, hev, hu⟩ := ift C hw (deriv_ne_of_separable hsep hw)
  exact ⟨ψ, hψt, hψ.eventually_analyticAt.and hev, hu⟩

/-- Two continuous root functions on a preconnected set of separable fibres that agree at one point agree. -/
theorem rootOn_unique (C : Curve) {I : Set ℝ} (hI : IsPreconnected I) (hsep : ∀ s ∈ I, (fibreC C s).Separable)
    {f g : ℝ → ℂ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) (hf0 : RootOn C I f) (hg0 : RootOn C I g)
    {a : ℝ} (ha : a ∈ I) (hfg : f a = g a) : ∀ s ∈ I, f s = g s := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  let S : Set I := {x | I.domRestrict f x = I.domRestrict g x}
  have hcl : IsClosed S := isClosed_eq hf.domRestrict hg.domRestrict
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ψ, -, -, -, r, hr, hu⟩ := ift C (t := ((x : ℝ) : ℂ)) (hf0 x x.2)
      (deriv_ne_of_separable (hsep x x.2) (hf0 x x.2))
    have h1 : ∀ᶠ y in 𝓝 x, dist (I.domRestrict f y) (I.domRestrict f x) < r :=
      hf.domRestrict.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
    have h2 : ∀ᶠ y in 𝓝 x, dist (I.domRestrict g y) (I.domRestrict f x) < r := by
      have := hg.domRestrict.continuousAt.eventually (Metric.ball_mem_nhds (I.domRestrict g x) hr)
      rwa [← show I.domRestrict f x = I.domRestrict g x from hx] at this
    have h3 : ∀ᶠ y : I in 𝓝 x, dist (y : ℝ) (x : ℝ) < r :=
      continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds (x : ℝ) hr)
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    have dz : dist ((y : ℝ) : ℂ) ((x : ℝ) : ℂ) < r := by rwa [dist_ofReal]
    exact ((hu _ _ dz hy1).1 (hf0 y y.2)).symm.trans ((hu _ _ dz hy2).1 (hg0 y y.2))
  have hS := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨a, ha⟩, hfg⟩
  intro s hs
  have : (⟨s, hs⟩ : I) ∈ S := hS ▸ Set.mem_univ _
  exact this

theorem uIcc_cases (t y x : ℝ) : x ∈ Set.uIcc t y ∨ t ∈ Set.uIcc y x ∨ y ∈ Set.uIcc t x := by
  simp only [Set.mem_uIcc]
  rcases le_total t y with h1 | h1 <;> rcases le_total y x with h2 | h2 <;> rcases le_total t x with h3 | h3 <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩) | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

theorem uIcc_inter_eq {t y x s : ℝ} (hy : y ∈ Set.uIcc t x) (h1 : s ∈ Set.uIcc t y) (h2 : s ∈ Set.uIcc y x) :
    s = y := by
  simp only [Set.mem_uIcc] at hy h1 h2
  rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Gluing: a root function on `[t₀, y]` and one on `[y, x]` (separable fibres) agreeing at `y` give one on
`[t₀, x]`. -/
theorem rootOn_ext (C : Curve) {t₀ y x : ℝ} {c : ℂ} {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.uIcc t₀ y))
    (hf0 : RootOn C (Set.uIcc t₀ y) f) (hft : f t₀ = c) (hg : ContinuousOn g (Set.uIcc y x))
    (hg0 : RootOn C (Set.uIcc y x) g) (hgy : g y = f y)
    (hsep : ∀ s ∈ Set.uIcc y x, (fibreC C s).Separable) :
    ∃ h : ℝ → ℂ, ContinuousOn h (Set.uIcc t₀ x) ∧ RootOn C (Set.uIcc t₀ x) h ∧ h t₀ = c := by
  classical
  rcases uIcc_cases t₀ y x with hx | ht | hy
  · have hsub := Set.uIcc_subset_uIcc Set.left_mem_uIcc hx
    exact ⟨f, hf.mono hsub, fun s hs => hf0 s (hsub hs), hft⟩
  · have hsub1 : Set.uIcc t₀ y ⊆ Set.uIcc y x := Set.uIcc_subset_uIcc ht Set.left_mem_uIcc
    have hsub2 : Set.uIcc t₀ x ⊆ Set.uIcc y x := Set.uIcc_subset_uIcc ht Set.right_mem_uIcc
    have hfg := rootOn_unique C isPreconnected_uIcc (fun s hs => hsep s (hsub1 hs)) hf (hg.mono hsub1) hf0
      (fun s hs => hg0 s (hsub1 hs)) Set.right_mem_uIcc hgy.symm t₀ Set.left_mem_uIcc
    exact ⟨g, hg.mono hsub2, fun s hs => hg0 s (hsub2 hs), hfg ▸ hft⟩
  · let h : ℝ → ℂ := fun s => if s ∈ Set.uIcc t₀ y then f s else g s
    refine ⟨h, ?_, ?_, by simp [h, Set.left_mem_uIcc, hft]⟩
    · refine (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc).mono
        (Set.uIcc_subset_uIcc_union_uIcc (b := y))
      · exact hf.congr fun s hs => if_pos hs
      · refine hg.congr fun s hs => ?_
        by_cases h' : s ∈ Set.uIcc t₀ y
        · simp only [h, if_pos h']; rw [uIcc_inter_eq hy h' hs, hgy]
        · simp only [h, if_neg h']
    · intro s hs
      by_cases h' : s ∈ Set.uIcc t₀ y
      · simp only [h, if_pos h']; exact hf0 s h'
      · rcases Set.uIcc_subset_uIcc_union_uIcc (b := y) hs with hs | hs
        · exact absurd hs h'
        · simp only [h, if_neg h']; exact hg0 s hs

/-- An analytic solution near the real point `x`, read on a real interval around `x`. -/
theorem rootOn_of_ball (C : Curve) {ψ : ℂ → ℂ} {x ε y : ℝ}
    (hb : ∀ s, dist s x < ε → AnalyticAt ℂ ψ s ∧ (fibreC C s).eval (ψ s) = 0) (hy : dist y x < ε) :
    Set.uIcc x y ⊆ Metric.ball x ε ∧
      ContinuousOn (fun s : ℝ => ψ s) (Set.uIcc x y) ∧ RootOn C (Set.uIcc x y) (fun s : ℝ => ψ s) := by
  have hsub : Set.uIcc x y ⊆ Metric.ball x ε := by
    rw [Real.ball_eq_Ioo]
    refine Set.ordConnected_Ioo.uIcc_subset ?_ ?_
    · rw [← Real.ball_eq_Ioo]; exact Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hy)
    · rw [← Real.ball_eq_Ioo]; exact hy
  refine ⟨hsub, fun s hs => ?_, fun s hs => (hb s (hsub hs)).2⟩
  exact ((hb s (hsub hs)).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem eventually_real {P : ℂ → Prop} {x : ℝ} (h : ∀ᶠ z in 𝓝 (x : ℂ), P z) : ∀ᶠ s : ℝ in 𝓝 x, P s :=
  (Complex.continuous_ofReal.tendsto x).eventually h

/-- The roots of a separable fibre: `n` of them. -/
theorem card_roots_of_separable (C : Curve) {z : ℂ} (hsep : (fibreC C z).Separable) :
    (fibreC C z).roots.toFinset.card = C.n := by
  classical
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    fibreC_natDegree]

/-- Continuation on `[t₀, s]` for every `s ∈ J`. -/
theorem exists_rootOn (C : Curve) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hsep : ∀ t ∈ J, (fibreC C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ} (hc : (fibreC C t₀).IsRoot c) :
    ∀ s ∈ J, ∃ f : ℝ → ℂ, ContinuousOn f (Set.uIcc t₀ s) ∧ RootOn C (Set.uIcc t₀ s) f ∧ f t₀ = c := by
  classical
  let A : Set ℝ := {s | s ∈ J ∧ ∃ f : ℝ → ℂ, ContinuousOn f (Set.uIcc t₀ s) ∧ RootOn C (Set.uIcc t₀ s) f ∧ f t₀ = c}
  have hA0 : t₀ ∈ A := ⟨ht₀, fun _ => c, continuousOn_const, fun s hs => by
    rw [Set.uIcc_self, Set.mem_singleton_iff] at hs; subst hs; exact hc, rfl⟩
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxJ, f, hf, hf0, hft⟩
    have hfx : (fibreC C x).IsRoot (f x) := hf0 x Set.right_mem_uIcc
    obtain ⟨ψ, hψx, hev, -⟩ := ift_nhd C (hsep x hxJ) hfx
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((eventually_real hev).and (hJo.mem_nhds hxJ))
    refine ⟨ε, hε, fun y hy => ⟨(hb hy).2, ?_⟩⟩
    have hy' : dist y x < ε := hy
    obtain ⟨hsub, hg, hg0⟩ := rootOn_of_ball C (fun s hs => (hb hs).1) hy'
    exact rootOn_ext C hf hf0 hft hg hg0 hψx (fun s hs => hsep s (hb (hsub hs)).2)
  have hAc : closure A ∩ J ⊆ A := by
    rintro x ⟨hxA, hxJ⟩
    set R := (fibreC C x).roots.toFinset
    have key : ∀ w : ℂ, ∃ ψ : ℂ → ℂ, w ∈ R → ψ x = w ∧
        ∀ᶠ z in 𝓝 (x : ℂ), AnalyticAt ℂ ψ z ∧ (fibreC C z).eval (ψ z) = 0 := by
      intro w
      by_cases hw : w ∈ R
      · have hwr : (fibreC C x).IsRoot w :=
          (mem_roots (fibreC_monic C x).ne_zero).1 (Multiset.mem_toFinset.1 hw)
        obtain ⟨ψ, h1, h2, -⟩ := ift_nhd C (hsep x hxJ) hwr
        exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose ψ hψ using key
    have hev : ∀ᶠ s : ℝ in 𝓝 x, s ∈ J ∧ (∀ w ∈ R, AnalyticAt ℂ (ψ w) s ∧ (fibreC C s).eval (ψ w s) = 0) ∧
        ∀ w ∈ R, ∀ w' ∈ R, w ≠ w' → ψ w s ≠ ψ w' s := by
      have hJev : ∀ᶠ s in 𝓝 x, s ∈ J := hJo.mem_nhds hxJ
      refine hJev.and (((Finset.eventually_all R).2 fun w hw => eventually_real (hψ w hw).2).and ?_)
      refine (Finset.eventually_all R).2 fun w hw => (Finset.eventually_all R).2 fun w' hw' => ?_
      by_cases hww : w = w'
      · exact Filter.Eventually.of_forall fun _ h => absurd hww h
      · have hc1 : ContinuousAt (fun s : ℝ => ψ w s - ψ w' s) x :=
          (((hψ w hw).2.self_of_nhds.1.continuousAt.comp Complex.continuous_ofReal.continuousAt).sub
            ((hψ w' hw').2.self_of_nhds.1.continuousAt.comp Complex.continuous_ofReal.continuousAt))
        have hne : (fun s : ℝ => ψ w s - ψ w' s) x ≠ 0 := by
          simp only [(hψ w hw).1, (hψ w' hw').1]; exact sub_ne_zero.2 hww
        filter_upwards [hc1.eventually_ne hne] with s hs _
        exact sub_ne_zero.1 hs
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨y, ⟨hyJ, f, hf, hf0, hft⟩, hxy⟩ := Metric.mem_closure_iff.1 hxA ε hε
    have hyx : dist y x < ε := by rw [dist_comm]; exact hxy
    obtain ⟨-, hbr, hbd⟩ := hb hyx
    -- the roots at `y` are the `ψ w y`
    have himg : (R.image fun w => ψ w y) = (fibreC C y).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        exact Multiset.mem_toFinset.2 ((mem_roots (fibreC_monic C y).ne_zero).2 (hbr w hw).2)
      · rw [Finset.card_image_of_injOn (fun w hw w' hw' h => by_contra fun hne => hbd w hw w' hw' hne h),
          card_roots_of_separable C (hsep x hxJ)]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [fibreC_natDegree]
    have hfy : f y ∈ (fibreC C y).roots.toFinset :=
      Multiset.mem_toFinset.2 ((mem_roots (fibreC_monic C y).ne_zero).2 (hf0 y Set.right_mem_uIcc))
    rw [← himg] at hfy
    obtain ⟨w, hw, hwy⟩ := Finset.mem_image.1 hfy
    obtain ⟨hsub, hg, hg0⟩ := rootOn_of_ball C (ψ := ψ w) (x := x) (ε := ε) (y := y)
      (fun s hs => (hb hs).2.1 w hw) hyx
    exact ⟨hxJ, rootOn_ext C hf hf0 hft (Set.uIcc_comm x y ▸ hg) (Set.uIcc_comm x y ▸ hg0) hwy
      (fun s hs => hsep s (hb (hsub (Set.uIcc_comm x y ▸ hs))).1)⟩
  exact fun s hs => (hJc.subset_of_closure_inter_subset hAo ⟨t₀, ht₀, hA0⟩ hAc hs).2

/-- Helper (no statement depends on it): a root of `p` nearest to `a` (`0` if `p` has no root). -/
def nearRoot (p : ℂ[X]) (a : ℂ) : ℂ :=
  if h : p.roots.toFinset.Nonempty then (Finset.exists_min_image _ (fun w => ‖w - a‖) h).choose else 0

theorem nearRoot_spec {p : ℂ[X]} (hp : p ≠ 0) {w : ℂ} (hw : p.IsRoot w) (a : ℂ) :
    p.IsRoot (nearRoot p a) ∧ ‖nearRoot p a - a‖ ≤ ‖w - a‖ := by
  classical
  have hmem : w ∈ p.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hp).2 hw)
  have hne : p.roots.toFinset.Nonempty := ⟨w, hmem⟩
  have hs := (Finset.exists_min_image _ (fun w => ‖w - a‖) hne).choose_spec
  rw [nearRoot, dif_pos hne]
  exact ⟨(mem_roots hp).1 (Multiset.mem_toFinset.1 hs.1), hs.2 w hmem⟩

/-- **A8-B′-J.** Along an open interval of real points with separable fibres, a branch through each root continues. -/
theorem branch_along (inp : AlgInput) (hv : inp.C.Valid = true) (J : Set ℝ) (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ}
    (hc : (fibreC inp.C t₀).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c := by
  have _hv := hv
  classical
  set C := inp.C
  have hex := exists_rootOn C hJo hJc hsep ht₀ hc
  choose F hF using hex
  let y : ℝ → ℂ := fun s => if h : s ∈ J then F s h s else 0
  have hord : J.OrdConnected := isPreconnected_iff_ordConnected.1 hJc
  -- `y` agrees with each `F s` on `[t₀, s]`
  have hyF : ∀ s (hs : s ∈ J), ∀ s' ∈ Set.uIcc t₀ s, y s' = F s hs s' := by
    intro s hs s' hs'
    have hsub : Set.uIcc t₀ s' ⊆ Set.uIcc t₀ s := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs'
    have hs'J : s' ∈ J := hord.uIcc_subset ht₀ hs hs'
    have hJs : Set.uIcc t₀ s' ⊆ J := hord.uIcc_subset ht₀ hs'J
    have := rootOn_unique C isPreconnected_uIcc (fun u hu => hsep u (hJs hu)) (hF s' hs'J).1
      ((hF s hs).1.mono hsub) (hF s' hs'J).2.1 (fun u hu => (hF s hs).2.1 u (hsub hu)) Set.left_mem_uIcc
      (((hF s' hs'J).2.2).trans ((hF s hs).2.2).symm) s' Set.right_mem_uIcc
    simp only [y, dif_pos hs'J]; exact this
  have hy0 : RootOn C J y := fun s hs => by
    rw [hyF s hs s Set.right_mem_uIcc]; exact (hF s hs).2.1 s Set.right_mem_uIcc
  have hyt : y t₀ = c := by rw [hyF t₀ ht₀ t₀ Set.left_mem_uIcc]; exact (hF t₀ ht₀).2.2
  have hyc : ∀ x ∈ J, ContinuousAt y x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo x hx
    have hp : x + ε / 2 ∈ J := hball (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hm : x - ε / 2 ∈ J := hball (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have h1 : ContinuousOn y (Set.uIcc t₀ (x + ε / 2)) :=
      (hF _ hp).1.congr fun s hs => hyF _ hp s hs
    have h2 : ContinuousOn y (Set.uIcc t₀ (x - ε / 2)) :=
      (hF _ hm).1.congr fun s hs => hyF _ hm s hs
    have h3 := (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).mono
      (show Set.Icc (x - ε / 2) (x + ε / 2) ⊆ Set.uIcc t₀ (x + ε / 2) ∪ Set.uIcc t₀ (x - ε / 2) by
        intro s ⟨hs1, hs2⟩
        simp only [Set.mem_union, Set.mem_uIcc]
        rcases le_total t₀ s with h | h
        · exact Or.inl (Or.inl ⟨h, hs2⟩)
        · exact Or.inr (Or.inr ⟨hs1, h⟩))
    exact h3.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- `Y z` is the root of `f(z, ·)` nearest to `y(Re z)`
  let Y : ℂ → ℂ := fun z => nearRoot (fibreC C z) (y z.re)
  have hloc : ∀ t ∈ J, ∃ ψ : ℂ → ℂ, ψ t = y t ∧ (∀ᶠ z in 𝓝 (t : ℂ), AnalyticAt ℂ ψ z ∧ (fibreC C z).eval (ψ z) = 0) ∧
      Y =ᶠ[𝓝 (t : ℂ)] ψ := by
    intro t ht
    obtain ⟨ψ, hψt, hev, r, hr, hu⟩ := ift_nhd C (hsep t ht) (hy0 t ht)
    refine ⟨ψ, hψt, hev, ?_⟩
    have hyre : ∀ᶠ z in 𝓝 (t : ℂ), dist (y z.re) (y t) < r / 3 := by
      have hc' : ContinuousAt (fun z : ℂ => y z.re) (t : ℂ) := by
        refine ContinuousAt.comp (g := y) ?_ Complex.continuous_re.continuousAt
        simpa using hyc t ht
      have := hc'.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < r / 3))
      simpa using this
    have hψc : ∀ᶠ z in 𝓝 (t : ℂ), dist (ψ z) (y t) < r / 3 := by
      have := hev.self_of_nhds.1.continuousAt.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < r / 3))
      rwa [hψt] at this
    filter_upwards [hyre, hψc, hev, Metric.ball_mem_nhds (t : ℂ) hr] with z h1 h2 h3 h4
    obtain ⟨hn1, hn2⟩ := nearRoot_spec (fibreC_monic C z).ne_zero (w := ψ z) h3.2 (y z.re)
    have hd : dist (Y z) (y t) < r := by
      calc dist (Y z) (y t) ≤ dist (Y z) (y z.re) + dist (y z.re) (y t) := dist_triangle _ _ _
        _ ≤ dist (ψ z) (y z.re) + dist (y z.re) (y t) := by
            gcongr; simpa [dist_eq_norm] using hn2
        _ ≤ (dist (ψ z) (y t) + dist (y t) (y z.re)) + dist (y z.re) (y t) := by
            gcongr; exact dist_triangle _ _ _
        _ < r := by rw [dist_comm (y t)]; linarith
    exact ((hu z (Y z) h4 hd).1 hn1).symm
  refine ⟨Y, fun t ht => ?_, ?_⟩
  · obtain ⟨ψ, -, hev, hYψ⟩ := hloc t ht
    refine ⟨hev.self_of_nhds.1.congr hYψ.symm, ?_⟩
    filter_upwards [hev, hYψ] with z h1 h2
    rw [h2]; exact h1.2
  · obtain ⟨ψ, hψt, -, hYψ⟩ := hloc t₀ ht₀
    rw [show Y t₀ = ψ t₀ from hYψ.self_of_nhds, hψt, hyt]


/-! ## At a separable point: every branch is analytic, and one of `n` -/

theorem norm_le_of_root (C : Curve) {z y : ℂ} (h : (fibreC C z).eval y = 0) :
    ‖y‖ ≤ max 1 (∑ i ∈ Finset.range C.n, ‖polyFn (C.low.getD i 0) z‖) := by
  rw [eval_fibreC] at h
  set S := ∑ i ∈ Finset.range C.n, ‖polyFn (C.low.getD i 0) z‖
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : S < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have hn : C.n ≠ 0 := by
    intro hn; rw [hn] at h; simp at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hyn : y ^ C.n = -∑ i ∈ Finset.range C.n, polyFn (C.low.getD i 0) z * y ^ i :=
    eq_neg_of_add_eq_zero_left h
  have hle : ‖y‖ ^ C.n ≤ S * ‖y‖ ^ m := by
    rw [← norm_pow, hyn, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hi') (norm_nonneg _)
  have hlt2 : S * ‖y‖ ^ m < ‖y‖ ^ C.n := by
    calc S * ‖y‖ ^ m < ‖y‖ * ‖y‖ ^ m := mul_lt_mul_of_pos_right h2 (pow_pos (by linarith) _)
      _ = ‖y‖ ^ C.n := by rw [hm, pow_succ, mul_comm]
  linarith

variable (z₀ : ℂ) in
/-- A meromorphic solution is analytic after redefinition at `z₀` (bounded: a root of a monic polynomial with
bounded coefficients; Riemann's removable singularity theorem). -/
theorem branch_analytic {C : Curve} {f : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (h0 : ∀ᶠ z in 𝓝[≠] z₀, (fibreC C z).eval (f z) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ f =ᶠ[𝓝[≠] z₀] g ∧ (fibreC C z₀).eval (g z₀) = 0 ∧
      ∀ᶠ z in 𝓝 z₀, (fibreC C z).eval (g z) = 0 := by
  set B := ∑ i ∈ Finset.range C.n, ‖polyFn (C.low.getD i 0) z₀‖ + 1
  have hpc : ∀ S, Continuous (polyFn S) := fun S => Polynomial.continuous _
  have hcont : ContinuousAt (fun z => ∑ i ∈ Finset.range C.n, ‖polyFn (C.low.getD i 0) z‖) z₀ :=
    (continuous_finsetSum _ fun i _ => (hpc _).norm).continuousAt
  have hB : ∀ᶠ z in 𝓝 z₀, ∑ i ∈ Finset.range C.n, ‖polyFn (C.low.getD i 0) z‖ < B :=
    hcont.eventually (Iio_mem_nhds (lt_add_one _))
  have hP : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f z ∧ ‖f z‖ ≤ max 1 B := by
    filter_upwards [hf.eventually_analyticAt, h0, nhdsWithin_le_nhds hB] with z ha hz hb
    exact ⟨ha, (norm_le_of_root C hz).trans (max_le_max le_rfl hb.le)⟩
  rw [eventually_nhdsWithin_iff] at hP
  set s := {z | z ∈ ({z₀}ᶜ : Set ℂ) → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ max 1 B}
  have hs : s ∈ 𝓝 z₀ := hP
  have hd : DifferentiableOn ℂ f (s \ {z₀}) := fun z hz =>
    (hz.1 hz.2).1.differentiableAt.differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (s \ {z₀})) := ⟨max 1 B, by rintro _ ⟨z, hz, rfl⟩; exact (hz.1 hz.2).2⟩
  set g := Function.update f z₀ (limUnder (𝓝[≠] z₀) f)
  have hg : AnalyticAt ℂ g z₀ :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb).analyticAt hs
  have hfg : f =ᶠ[𝓝[≠] z₀] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Function.update_of_ne hz _ _).symm
  have hg0' : ∀ᶠ z in 𝓝[≠] z₀, (fibreC C z).eval (g z) = 0 := by
    filter_upwards [h0, hfg] with z h1 h2
    rwa [← h2]
  have hcg : ContinuousAt (fun z => (fibreC C z).eval (g z)) z₀ :=
    (fibreF_continuous C).continuousAt.comp (f := fun z => (z, g z)) (continuousAt_id.prodMk hg.continuousAt)
  have hval : (fibreC C z₀).eval (g z₀) = 0 := eq_of_punctured z₀ hcg continuousAt_const hg0'
  refine ⟨g, hg, hfg, hval, ?_⟩
  rw [eventually_nhdsWithin_iff] at hg0'
  filter_upwards [hg0'] with z hz
  by_cases h : z = z₀
  · rw [h]; exact hval
  · exact hz h

/-- **A8-B′-Pn.** If the fibre at `z₀` is separable, there are exactly `n` branches at `z₀`: pairwise distinct, and every
branch is one of them. -/
theorem branches_of_separable (inp : AlgInput) (hv : inp.C.Valid = true) (hsep : (fibreC inp.C z₀).Separable) :
    ∃ Ys : Fin inp.C.n → M z₀, Function.Injective Ys ∧ (∀ i, CurveBranch z₀ inp (Ys i)) ∧
      ∀ W : M z₀, CurveBranch z₀ inp W → ∃ i, W = Ys i := by
  have _hv := hv
  classical
  set C := inp.C
  set R := (fibreC C z₀).roots.toFinset
  have hR : R.card = C.n := card_roots_of_separable C hsep
  have key : ∀ w : ℂ, ∃ ψ : ℂ → ℂ, w ∈ R → AnalyticAt ℂ ψ z₀ ∧ ψ z₀ = w ∧
      (∀ᶠ z in 𝓝 z₀, (fibreC C z).eval (ψ z) = 0) ∧
      ∃ r > 0, ∀ z v, dist z z₀ < r → dist v w < r → ((fibreC C z).eval v = 0 ↔ ψ z = v) := by
    intro w
    by_cases hw : w ∈ R
    · have hwr : (fibreC C z₀).IsRoot w :=
        (mem_roots (fibreC_monic C z₀).ne_zero).1 (Multiset.mem_toFinset.1 hw)
      obtain ⟨ψ, h1, h2, h3, h4⟩ := ift C hwr (deriv_ne_of_separable hsep hwr)
      exact ⟨ψ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose ψ hψ using key
  let e : Fin C.n ≃ R := (R.equivFin.trans (finCongr hR)).symm
  let Ys : Fin C.n → M z₀ := fun i => mk z₀ (ψ (e i)) (hψ _ (e i).2).1.meromorphicAt
  refine ⟨Ys, ?_, fun i => curveBranch_of_eventually z₀ (hψ _ (e i).2).1 (hψ _ (e i).2).2.2.1, ?_⟩
  · intro i j hij
    have h := (mk_eq_mk z₀ _ _).1 hij
    have := eq_of_punctured z₀ (hψ _ (e i).2).1.continuousAt (hψ _ (e j).2).1.continuousAt h
    rw [(hψ _ (e i).2).2.1, (hψ _ (e j).2).2.1] at this
    exact e.injective (Subtype.ext this)
  · intro W hW
    obtain ⟨f, hf, rfl⟩ := exists_mk z₀ W
    have h0 := (curveEval_mk_eq_zero z₀ hf).1 hW
    obtain ⟨g, hg, hfg, hval, hgev⟩ := branch_analytic z₀ hf h0
    have hmem : g z₀ ∈ R := Multiset.mem_toFinset.2 ((mem_roots (fibreC_monic C z₀).ne_zero).2 hval)
    refine ⟨e.symm ⟨g z₀, hmem⟩, ?_⟩
    simp only [Ys, Equiv.apply_symm_apply]
    obtain ⟨hψa, hψ0, -, r, hr, hu⟩ := hψ (g z₀) hmem
    have := ift_unique C hr hu hg.continuousAt rfl hgev
    rw [mk_eq_mk]
    exact hfg.trans (this.filter_mono nhdsWithin_le_nhds)

/-- **A8-B′-R.** A realization of the curve in the germ field at every point with a separable fibre. -/
theorem realization_of_separable (inp : AlgInput) (hv : inp.C.Valid = true) (hsep : (fibreC inp.C z₀).Separable) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) := by
  obtain ⟨Ys, -, hYs, -⟩ := branches_of_separable z₀ inp hv hsep
  have hn : 0 < inp.C.n := by
    have := hv; simp only [Curve.Valid, Bool.and_eq_true, decide_eq_true_eq] at this; omega
  have hY := hYs ⟨0, hn⟩
  let _ := branchDiff z₀ hY
  exact ⟨branchField z₀ (Ys ⟨0, hn⟩), inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨germReal z₀ inp _ hY⟩⟩
/-- Each point of a continued branch carries a branch germ (D-Br). -/
theorem curveBranch_of_along {inp : AlgInput} {J : Set ℝ} {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) {t : ℝ}
    (ht : t ∈ J) : CurveBranch (t : ℂ) inp (mk (t : ℂ) Y (hY t ht).1.meromorphicAt) :=
  curveBranch_of_eventually (t : ℂ) (hY t ht).1 (hY t ht).2

end Risch.Analytic.A8
