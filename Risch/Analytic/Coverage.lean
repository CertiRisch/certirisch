import Risch.Analytic.BranchSuper
import Risch.Analytic.Branch
import Risch.Analytic.BranchGerm
import Risch.Analytic.TrigTransfer
import Risch.Analytic.ComplexReal
import Risch.Analytic.Algebraic
import Risch.GCRoute.Sound
import Risch.Analytic.TrigGerm2
import Risch.M2I.Sound
import Risch.Analytic.Glue
import Risch.Analytic.Cross
import Risch.Analytic.Gaussian

/-!
# ADR 0068, stage AC-1: the analytic-coverage closure batch

Signed off by the lead, 2026-12-14 (ADR 0068 §2, §8), with D-RF `ratFnC` and D-EO `ElementaryOn`.

* **D-EO `ElementaryOn J F`**: `F` is analytic with an elementary germ at every point of a real set `J`.
  **AC-1-I** `not_elementaryOn_of_germ`: one point of nonexistence rules out an elementary antiderivative on any
  set containing it. Its instances: `integrateExpr_notElementary_on`, `routeTrig3_notElementary_on`,
  `routeExpr6_notElementary_on`, `risch_notElementary_on`, `algC_notElementary_on`.
  **Positive controls** (the lead's condition): `elementaryOn_inv` (`log` on `(0, 1)`), `elementaryOn_arctan`
  (`1/(1 + z²)` on `ℝ`), `elementaryOn_sqrt` (`z/√(1 + z²)` on `ℝ`, an algebraic integrand). **Negative control**:
  `gaussian_not_elementaryOn` (hypothesis form; instantiated with `gaussian_risch` in `Test/Kernel/ExitExamples.lean`).
* **AC-1-N** `notElementary_germ_of_generated`, `notElementary_real_of_generated`: any non-elementarity claim made
  in every generated exp/log structure transfers to germs; instances `routeExpr_notElementary_germ`, …,
  `routeExpr6_notElementary_germ`, `routeExpr6_notElementary_real` (with `GCRoute.verdict6_false_holds`).
* **AC-1-T** `risch_integral_germ`: `risch`'s `integral` answer as germs, for any differential hom into `M z₀`.
* **AC-1-K** `integrateK_germ`: `integrateK`'s `integral` answer on `ℚ(i)` as germs, through `kbridge`.
* **AC-1-R** `integrateRational_germ` (a), `integrateRational_real` (b): `integrateRational`'s `integral` answer
  as germs at any point off the integrand's poles, and on any open interval free of them as one antiderivative up
  to a single constant, the log arguments' real zeros (finitely many) excepted. D-RF `ratFnC`.

Statement check: `Test/Adr68Statements.lean`, `scripts/test_adr68_statements.py`.
-/

open scoped Differential Topology
open Filter

noncomputable section

namespace Risch.Analytic.AC1

open Risch Risch.Analytic

/-- **D-EO.** `F` is elementary on a real set `J`: analytic at every point of `J`, with an elementary germ there. -/
def ElementaryOn (J : Set ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ s ∈ J, ∃ h : AnalyticAt ℂ F s, IsElementaryGerm (s : ℂ) (mk (s : ℂ) F h.meromorphicAt)

/-- The germ of `deriv F` is the derivative of `F`'s germ. -/
theorem mk_deriv {z₀ : ℂ} {F f : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) (hf : AnalyticAt ℂ f z₀)
    (hd : ∀ᶠ z in 𝓝 z₀, deriv F z = f z) :
    (mk z₀ F hF.meromorphicAt)′ = mk z₀ f hf.meromorphicAt := by
  rw [deriv_mk, mk_eq_mk]
  exact hd.filter_mono nhdsWithin_le_nhds

/-- **AC-1-I.** One point of nonexistence rules out an elementary antiderivative on any set containing it. -/
theorem not_elementaryOn_of_germ {J : Set ℝ} {f : ℂ → ℂ} {s : ℝ} (hs : s ∈ J) (hf : AnalyticAt ℂ f s)
    (hno : ¬ ∃ g : M (s : ℂ), IsElementaryGerm (s : ℂ) g ∧ g′ = mk (s : ℂ) f hf.meromorphicAt) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  rintro ⟨F, hEO, hd⟩
  obtain ⟨hF, hel⟩ := hEO s hs
  exact hno ⟨_, hel, mk_deriv hF hf (hd s hs)⟩

/-! ## One-step elementary germs -/

/-- A germ whose derivative is the log-derivative of a nonzero element of `ℂ(z)` is elementary. -/
theorem isElementaryGerm_of_logDeriv {z₀ : ℂ} {g u : M z₀} (hu : u ∈ ratZ z₀) (hu0 : u ≠ 0)
    (hg : g′ = Differential.logDeriv u) : IsElementaryGerm z₀ g := by
  refine ⟨1, ![g], fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  fin_cases i
  refine Or.inr (Or.inl ⟨⟨u, IntermediateField.algebraMap_mem _ (⟨u, hu⟩ : ↥(ratZ z₀))⟩,
    fun h => hu0 (congrArg Subtype.val h), ?_⟩)
  exact hg

/-- A germ whose square lies in `ℂ(z)` is elementary (an algebraic step). -/
theorem isElementaryGerm_of_sq {z₀ : ℂ} {t : M z₀} (ht : t ^ 2 ∈ ratZ z₀) : IsElementaryGerm z₀ t := by
  refine ⟨1, ![t], fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  fin_cases i
  let F := IntermediateField.adjoin (↥(ratZ z₀)) ((![t] : Fin 1 → M z₀) '' Set.Iio (0 : Fin 1))
  let c : F := ⟨t ^ 2, IntermediateField.algebraMap_mem F (⟨t ^ 2, ht⟩ : ↥(ratZ z₀))⟩
  refine Or.inl ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.X_pow_sub_C_ne_zero (by norm_num) c, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  show t ^ 2 - t ^ 2 = 0
  rw [sub_self]

/-! ## Positive controls (the lead's condition): known elementary antiderivatives are `ElementaryOn` -/

/-- **Positive control 1.** `log` is an elementary antiderivative of `1/z` on `(0, 1)`. -/
theorem elementaryOn_inv :
    ∃ F : ℂ → ℂ, ElementaryOn (Set.Ioo 0 1) F ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = z⁻¹ := by
  have hslit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t : ℂ), z ∈ Complex.slitPlane := fun t ht =>
    Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff, ht.1])
  refine ⟨Complex.log, fun s hs => ?_, fun t ht => ?_⟩
  · have hsl : (s : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff, hs.1]
    have ha : AnalyticAt ℂ Complex.log s := analyticAt_clog hsl
    refine ⟨ha, isElementaryGerm_of_logDeriv (X_mem_ratZ (s : ℂ)) (X_ne_zero (s : ℂ)) ?_⟩
    have hinv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) s := analyticAt_inv (Complex.slitPlane_ne_zero hsl)
    have hs0 : (id : ℂ → ℂ) s ≠ 0 := Complex.slitPlane_ne_zero hsl
    rw [mk_deriv ha hinv ((hslit s hs).mono fun z hz => (Complex.hasDerivAt_log hz).deriv),
      Differential.logDeriv, X_deriv, X, one_div, mk_inv (s : ℂ) analyticAt_id hs0]
    rfl
  · exact (hslit t ht).mono fun z hz => (Complex.hasDerivAt_log hz).deriv

/-- `w(z) = (1 + iz)/(1 − iz)`; on the real line it lies in the slit plane. -/
def wArc (z : ℂ) : ℂ := (1 + Complex.I * z) / (1 - Complex.I * z)

theorem one_sub_I_mul_ne (t : ℝ) : (1 : ℂ) - Complex.I * t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem one_add_I_mul_ne (t : ℝ) : (1 : ℂ) + Complex.I * t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem wArc_eq (t : ℝ) : wArc t = ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ := by
  have hd := one_sub_I_mul_ne t
  have hp : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [wArc, div_eq_iff hd]
  apply Complex.ext <;> simp <;> field_simp <;> ring

theorem wArc_slit (t : ℝ) : wArc t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, wArc_eq]
  by_cases ht : t = 0
  · left; subst ht; norm_num
  · right
    exact div_ne_zero (mul_ne_zero two_ne_zero ht) (by positivity)

/-- **Positive control 2.** `log((1 + iz)/(1 − iz))/(2i)` (`arctan`) is an elementary antiderivative of
`1/(1 + z²)` on `ℝ`. -/
theorem elementaryOn_arctan :
    ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = 1 / (1 + z ^ 2) := by
  -- near a real point: `1 ± iz ≠ 0` and `w(z)` in the slit plane
  have hw : ∀ t : ℝ, AnalyticAt ℂ wArc t := fun t =>
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (one_sub_I_mul_ne t)
  have hnear : ∀ t : ℝ, ∀ᶠ z in 𝓝 (t : ℂ), wArc z ∈ Complex.slitPlane ∧ 1 - Complex.I * z ≠ 0 ∧
      1 + Complex.I * z ≠ 0 := fun t => by
    refine ((hw t).continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (wArc_slit t))).and
      (((show ContinuousAt (fun z : ℂ => 1 - Complex.I * z) t by fun_prop).eventually_ne
        (one_sub_I_mul_ne t)).and
      ((show ContinuousAt (fun z : ℂ => 1 + Complex.I * z) t by fun_prop).eventually_ne
        (one_add_I_mul_ne t)))
  have hderw : ∀ z : ℂ, 1 - Complex.I * z ≠ 0 →
      HasDerivAt wArc (2 * Complex.I / (1 - Complex.I * z) ^ 2) z := fun z hz => by
    have h1 : HasDerivAt (fun z : ℂ => 1 + Complex.I * z) Complex.I z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add 1
    have h2 : HasDerivAt (fun z : ℂ => 1 - Complex.I * z) (-Complex.I) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).const_sub 1
    convert h1.div h2 hz using 1
    · funext z; rfl
    · ring
  have hderL : ∀ z : ℂ, wArc z ∈ Complex.slitPlane → 1 - Complex.I * z ≠ 0 → 1 + Complex.I * z ≠ 0 →
      HasDerivAt (fun z => Complex.log (wArc z)) (2 * Complex.I / (1 + z ^ 2)) z := fun z hs h1 h2 => by
    convert (hderw z h1).clog hs using 1
    rw [wArc]
    have h3 : (1 : ℂ) + z ^ 2 = (1 - Complex.I * z) * (1 + Complex.I * z) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h3]
    field_simp
  set c : ℂ := 1 / (2 * Complex.I)
  have hc : c * (2 * Complex.I) = 1 := one_div_mul_cancel (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨fun z => c * Complex.log (wArc z), fun s _ => ?_, fun t _ => ?_⟩
  · have hL : AnalyticAt ℂ (fun z => Complex.log (wArc z)) s := (hw s).clog (wArc_slit s)
    refine ⟨analyticAt_const.mul hL, ?_⟩
    have hmk : mk (s : ℂ) (fun z => c * Complex.log (wArc z)) (analyticAt_const.mul hL).meromorphicAt =
        algebraMap ℂ (M (s : ℂ)) c * mk (s : ℂ) _ hL.meromorphicAt := by
      show _ = mk (s : ℂ) (fun _ => c) (MeromorphicAt.const c _) * _
      rw [mk_mul]; rfl
    rw [hmk]
    refine IsElementaryGerm.const_mul ?_ c
    -- `u = (1 + iX)/(1 − iX) ∈ ℂ(z)`, and the germ of `log w` has derivative `logDeriv u`
    have hw0 : wArc s ≠ 0 := Complex.slitPlane_ne_zero (wArc_slit s)
    have hd : AnalyticAt ℂ (fun z : ℂ => 1 - Complex.I * z) s :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hn : AnalyticAt ℂ (fun z : ℂ => 1 + Complex.I * z) s :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hu : mk (s : ℂ) wArc (hw s).meromorphicAt ∈ ratZ (s : ℂ) := by
      have e1 : (1 + algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ)) = mk (s : ℂ) _ hn.meromorphicAt := rfl
      have e2 : (1 - algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ)) = mk (s : ℂ) _ hd.meromorphicAt := rfl
      have : mk (s : ℂ) wArc (hw s).meromorphicAt =
          (1 + algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ)) *
            (1 - algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ))⁻¹ := by
        rw [e1, e2, mk_inv (s : ℂ) hd (one_sub_I_mul_ne s), mk_mul, mk_eq_mk]
        exact Filter.Eventually.of_forall fun z => by simp [wArc, div_eq_mul_inv]
      rw [this]
      exact mul_mem (add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _) (X_mem_ratZ _)))
        (inv_mem (sub_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _) (X_mem_ratZ _))))
    refine isElementaryGerm_of_logDeriv hu (mk_ne_zero _ (hw s) hw0) ?_
    have hq : AnalyticAt ℂ (fun z => 2 * Complex.I / (1 + z ^ 2)) s := by
      refine analyticAt_const.div (by fun_prop) ?_
      have : (1 : ℂ) + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + s ^ 2).ne'
    rw [mk_deriv hL hq ((hnear s).mono fun z hz => (hderL z hz.1 hz.2.1 hz.2.2).deriv),
      Differential.logDeriv, deriv_mk, div_eq_mul_inv, mk_inv (s : ℂ) (hw s) hw0, mk_mul, mk_eq_mk]
    refine ((hnear s).filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_
    obtain ⟨-, h1, h2⟩ := hz
    simp only [Pi.mul_apply, Pi.inv_apply, (hderw z h1).deriv, wArc]
    have h3 : (1 : ℂ) + z ^ 2 = (1 - Complex.I * z) * (1 + Complex.I * z) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h3]
    field_simp
  · exact (hnear t).mono fun z hz => by
      rw [((hderL z hz.1 hz.2.1 hz.2.2).const_mul c).deriv]
      rw [← mul_div_assoc, hc]

/-- `√(1 + z²)` (ADR 0037's `sqrtF`) is analytic at every real point. -/
theorem sqrtF_analytic_real (t : ℝ) : AnalyticAt ℂ sqrtF t := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 + z ^ 2) t := by fun_prop
  have hs : (fun z : ℂ => 1 + z ^ 2) t ∈ Complex.slitPlane := by
    left; simp only [Complex.add_re, Complex.one_re]; norm_cast; positivity
  exact ((h1.clog hs).mul analyticAt_const).cexp

/-- **Positive control 3 (an algebraic integrand).** `√(1 + z²)` is an elementary antiderivative of
`z/√(1 + z²)` on `ℝ`. -/
theorem elementaryOn_sqrt :
    ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = z / sqrtF z := by
  have hpos : ∀ t : ℝ, ∀ᶠ z in 𝓝 (t : ℂ), 1 + z ^ 2 ∈ Complex.slitPlane := fun t =>
    (show ContinuousAt (fun z : ℂ => 1 + z ^ 2) t by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by left; simp only [Complex.add_re, Complex.one_re]; norm_cast; positivity))
  have hsq : ∀ z : ℂ, 1 + z ^ 2 ∈ Complex.slitPlane → sqrtF z ^ 2 = 1 + z ^ 2 := fun z hz => by
    simp only [sqrtF]
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 + z ^ 2) * (1 / 2)) =
      Complex.log (1 + z ^ 2) by ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hder : ∀ z : ℂ, 1 + z ^ 2 ∈ Complex.slitPlane → HasDerivAt sqrtF (z / sqrtF z) z := fun z hz => by
    have h1 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    have h2 := ((h1.clog hz).mul_const (1 / 2 : ℂ)).cexp
    have hne : sqrtF z ≠ 0 := Complex.exp_ne_zero _
    convert h2 using 1
    · rfl
    rw [show Complex.exp (Complex.log (1 + z ^ 2) * (1 / 2)) = sqrtF z from rfl, ← hsq z hz]
    field_simp
  refine ⟨sqrtF, fun s _ => ⟨sqrtF_analytic_real s, isElementaryGerm_of_sq ?_⟩, fun t _ =>
    (hpos t).mono fun z hz => (hder z hz).deriv⟩
  have : mk (s : ℂ) sqrtF (sqrtF_analytic_real s).meromorphicAt ^ 2 = 1 + X (s : ℂ) ^ 2 := by
    rw [mk_pow, X, mk_pow, mk_one, mk_add, mk_eq_mk]
    exact ((hpos s).filter_mono nhdsWithin_le_nhds).mono fun z hz => by
      simp only [Pi.pow_apply, Pi.add_apply, id]; exact hsq z hz
  rw [this]
  exact add_mem (one_mem _) (pow_mem (X_mem_ratZ _) 2)

end Risch.Analytic.AC1

/-! ## AC-1-N: one transfer for routed `notElementary` answers -/

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Risch.Build Risch.Route Risch.Trig Risch.Interval

/-- **AC-1-N (generic).** Any claim of non-elementarity made in every generated structure transfers to germs. -/
theorem notElementary_germ_of_generated (e : Expr)
    (hall : ∀ (L C : Type) [Field L] [Differential L] [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
      [CharZero L] (S : ExpLog L) (X : L), (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → X′ = 1 →
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ →
      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) := by
  have hF := valField_stable (const_deriv z₀) S (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, hevF⟩ :=
    valField_model (const_deriv z₀) (constants_range z₀) S (X z₀) (X_deriv z₀) e hdef
  let _ := restrictDifferential (valField ℂ S (X z₀) e) hF
  have hnot := hall _ ℂ _ _ hcF hCF hXF hgenF hdefF
  rintro ⟨g, hg, hg'⟩
  refine not_elemOver_of_formal (valField ℂ S (X z₀) e) hF _ hnot ⟨g, ?_, ?_⟩
  · exact elemOver_mono (ratZ_le_of_deriv_one _ (mem_valField_X S (X z₀) e) (X_deriv z₀)) hg
  · rw [hg', hevF]

/-- **AC-1-Nr (generic, at real points).** In the shape of `integrateExpr_notElementary_real`. -/
theorem notElementary_real_of_generated (e : Expr)
    (hall : ∀ (L C : Type) [Field L] [Differential L] [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
      [CharZero L] (S : ExpLog L) (X : L), (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → X′ = 1 →
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ →
      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))
    (r : ℝ) (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ :=
    cbridge r e (fun s hs => (realLocal_of_conditions r hcond) s hs)
  refine ⟨⟨F₀, hF₀, hre⟩, fun F hF hF' => ?_⟩
  have hFF : mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) F₀ hF₀.meromorphicAt :=
    mk_eq_of_real hF hF₀ (by filter_upwards [hF', hre] with t h1 h2; rw [h1, h2])
  rw [hFF, ← hev]
  exact notElementary_germ_of_generated e hall r (cS r) hdef

end Risch.Analytic.AC1

universe u

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0F.Route

/-- `routeExpr6`'s `false` verdict is a non-elementarity claim (as `verdict5_false_holds`). -/
theorem verdict6_false_holds {L : Type u} [Field L] [Differential L] {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Algebra C L] [CharZero L] {e : Expr} {S : ExpLog L} {X : L} (r : Routed6 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict5_false_holds r h hH
  | gc p hp st r =>
    cases r with
    | gi5a r5 => cases r5 <;> simp_all [Routed6.verdict, Routed6.Holds]
    | _ => simp_all [Routed6.verdict, Routed6.Holds]

end Risch.GCRoute

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Risch.Build Risch.Route Risch.G0F.Route Risch.GCRoute Risch.Trig Risch.Interval

/-- **AC-1-N6.** `routeExpr6`'s `notElementary` as germs. -/
theorem routeExpr6_notElementary_germ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict6_false_holds _ hv (routeExpr6_sound C pr pr2 prF prG e hc hC S X hX hgen hdef)) z₀ S hdef

/-- **AC-1-N6r.** At real points. -/
theorem routeExpr6_notElementary_real (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt :=
  notElementary_real_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict6_false_holds _ hv (routeExpr6_sound C pr pr2 prF prG e hc hC S X hX hgen hdef)) r hcond

/-- **AC-1-N5.** -/
theorem routeExpr5_notElementary_germ (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (hv : (routeExpr5 pr pr2 prF e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict5_false_holds _ hv (routeExpr5_sound (C := C) pr pr2 prF e hc hC S X hX hgen hdef)) z₀ S hdef

/-- **AC-1-N4.** -/
theorem routeExpr4_notElementary_germ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr4 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict4_false_holds _ hv (routeExpr4_sound (C := C) pr pr2 e hc hC S X hX hgen hdef)) z₀ S hdef

/-- **AC-1-N3.** -/
theorem routeExpr3_notElementary_germ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr3 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict3_false_holds _ hv (routeExpr3_sound (C := C) pr pr2 e hc hC S X hX hgen hdef)) z₀ S hdef

/-- **AC-1-N2.** -/
theorem routeExpr2_notElementary_germ (pr : Producers) (pr2 : Producers2)
    (e : Expr) (hv : (routeExpr2 pr pr2 e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict2_false_holds _ hv (routeExpr2_sound (C := C) pr pr2 e hc hC S X hX hgen hdef)) z₀ S hdef

/-- **AC-1-N1.** -/
theorem routeExpr_notElementary_germ (pr : Producers)
    (e : Expr) (hv : (routeExpr pr e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  notElementary_germ_of_generated e (fun _ C _ _ _ _ _ _ _ S X hc hC hX hgen hdef =>
    verdict_false_holds _ hv (routeExpr_sound (C := C) pr e hc hC S X hX hgen hdef)) z₀ S hdef

end Risch.Analytic.AC1

/-! ## AC-1-T and AC-1-K: `risch`'s tower corollary (a); `integrateK` (a) -/

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Risch.M2I Risch.Trig Risch.Analytic.A5b

set_option linter.unusedVariables false in
/-- **AC-1-T.** `risch`'s `integral` answer as germs, for any differential hom of the tower into `M z₀` and any
local branches. -/
theorem risch_integral_germ {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (hr : risch T f = .integral c hc)
    (z₀ : ℂ) (ρ : Lvl n →+* M z₀) (hρ : ∀ a, ρ (T.D a) = (ρ a)′)
    (ℓ : Lvl n → M z₀) (ρr : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ ρ c ℓ) (hρr : RootBranches z₀ ρ c ρr) :
    (antiGerm z₀ ρ c ℓ ρr)′ = ρ f := by
  classical
  rw [antiGerm_deriv z₀ ρ c ℓ ρr hℓ hρr, checkTowerIntegral_sound_gen T c hc ρ hρ (C := ℂ) (const_deriv z₀)]
  rfl

/-- `KHypsK` passes to a summand. -/
theorem khypsK_add_left {e G : ExprK QI} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : KHypsK (ExprK.add e G) z₀ L D) : KHypsK e z₀ L D := by
  have hs : ∀ s, s ∈ e.subterms → s ∈ (ExprK.add e G).subterms := fun s hs =>
    ExprK.mem_subterms_add.2 (Or.inr (Or.inl hs))
  have hc : ∀ cd, cd ∈ e.conditions → cd ∈ (ExprK.add e G).conditions := fun cd hcd => by
    unfold ExprK.conditions at hcd ⊢
    obtain ⟨s, hs', hs''⟩ := List.mem_filterMap.1 hcd
    exact List.mem_filterMap.2 ⟨s, hs s hs', hs''⟩
  exact ⟨fun a ha => h.hL a (hs _ ha), fun a ha => h.hnz a (hc _ ha),
    fun a ha => h.hexp a (hs _ ha), fun a ha => h.hlogA a (hs _ ha)⟩

theorem khypsK_add_right {e G : ExprK QI} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : KHypsK (ExprK.add e G) z₀ L D) : KHypsK G z₀ L D := by
  have hs : ∀ s, s ∈ G.subterms → s ∈ (ExprK.add e G).subterms := fun s hs =>
    ExprK.mem_subterms_add.2 (Or.inr (Or.inr hs))
  have hc : ∀ cd, cd ∈ G.conditions → cd ∈ (ExprK.add e G).conditions := fun cd hcd => by
    unfold ExprK.conditions at hcd ⊢
    obtain ⟨s, hs', hs''⟩ := List.mem_filterMap.1 hcd
    exact List.mem_filterMap.2 ⟨s, hs s hs', hs''⟩
  exact ⟨fun a ha => h.hL a (hs _ ha), fun a ha => h.hnz a (hc _ ha),
    fun a ha => h.hexp a (hs _ ha), fun a ha => h.hlogA a (hs _ ha)⟩

/-- **AC-1-K.** `integrateK`'s `integral` answer on `ℚ(i)` as germs: with chosen branches meeting `kbridge`'s
hypotheses for `e + G`, the germ of `G`'s reading is an antiderivative of `e`'s. -/
theorem integrateK_germ (e G : ExprK QI) (c : RepCertK) (o : RepOutK QI)
    (hrep : repOfK (ExprK.add e G) c = .ok o)
    (hid : ∃ ve vG, o.get ((ExprK.add e G).subterms.idxOf e) = some ve ∧
      o.get ((ExprK.add e G).subterms.idxOf G) = some vG ∧ o.T.D vG = ve)
    (h : integrateK e G = .integral c o hrep hid) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hk : KHypsK (ExprK.add e G) z₀ L D) :
    ∃ (he : AnalyticAt ℂ (cvalL L e) z₀) (hG : AnalyticAt ℂ (cvalL L G) z₀),
      (mk z₀ (cvalL L G) hG.meromorphicAt)′ = mk z₀ (cvalL L e) he.meromorphicAt := by
  have ke := khypsK_add_left hk
  have kG := khypsK_add_right hk
  obtain ⟨hde, hFe, hve⟩ := kbridge z₀ L D e ke.hL ke.hnz ke.hexp ke.hlogA
  obtain ⟨hdG, hFG, hvG⟩ := kbridge z₀ L D G kG.hL kG.hnz kG.hexp kG.hlogA
  have hs := integrateK_sound (L := M z₀) e G (σZ z₀) D.toExpLog (X z₀) (X_deriv z₀) hde hdG
  rw [h] at hs
  refine ⟨hFe, hFG, ?_⟩
  rw [← hve, ← hvG]
  exact hs.symm

end Risch.Analytic.AC1

/-! ## AC-1-I: the interval corollary's instances -/

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Risch.Build Risch.Route Risch.G0F.Route Risch.GCRoute Risch.Trig Risch.Interval
  Risch.M2I Risch.AlgC Risch.AlgC.M2 Risch.Analytic.A8

/-- **AC-1-I-E.** `integrateExpr`'s `notElementary`: on any real set containing a point where the conditions hold,
no function elementary on it is an antiderivative of the integrand's analytic reading. -/
theorem integrateExpr_notElementary_on (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (hr : integrateExpr e = .ran c o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (realValAt t e : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  not_elementaryOn_of_germ hs hf ((integrateExpr_notElementary_real e c o h hr s hcond).2 f hf hfe)

/-- **AC-1-I-T.** The trig route's `notElementary`. -/
theorem routeTrig3_notElementary_on (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms → (∀ᶠ t : ℝ in 𝓝 s, (cval a t).im = 0) ∧ 0 < (cval a s).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a s ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = cval e z := by
  obtain ⟨hF, hno⟩ := routeTrig3_notElementary_real pr pr2 e hv s hlog hnz
  exact not_elementaryOn_of_germ hs hF hno

/-- **AC-1-I-R.** The routed algebraic `notElementary` (`routeExpr6`). -/
theorem routeExpr6_notElementary_on (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (realValAt t e : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  not_elementaryOn_of_germ hs hf ((routeExpr6_notElementary_real pr pr2 prF prG e hv s hcond).2 f hf hfe)

/-- **AC-1-I-W.** `risch`'s `notElementary`, through a differential hom of the tower into the germ field at a
point of `J` sending `f` to the germ of `fC`. -/
theorem risch_notElementary_on {n : ℕ} (T : Tower n) (f : Lvl n) (hr : risch T f = .notElementary)
    {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (ρ : Lvl n →+* M (s : ℂ)) (hρ : ∀ a, ρ (T.D a) = (ρ a)′)
    (fC : ℂ → ℂ) (hf : AnalyticAt ℂ fC s) (hρf : ρ f = mk (s : ℂ) fC hf.meromorphicAt) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = fC z :=
  not_elementaryOn_of_germ hs hf (hρf ▸ risch_notElementary_germ T f hr ρ hρ)

/-- **AC-1-I-A.** The algebraic integrator's `notElementary` (milestones 1–4: `germ_M1`…`germ_M4` give the
hypothesis), at a branch `Y` of `y` at a point of `J` with the integrand's germ that of `fC`. -/
theorem algC_notElementary_on {inp : AlgInput} {J : Set ℝ} {s : ℝ} (hs : s ∈ J) {Y : M (s : ℂ)}
    (hY : CurveBranch (s : ℂ) inp Y) (hG : GermHolds hY (.notElementary : AlgResult2 inp))
    (fC : ℂ → ℂ) (hf : AnalyticAt ℂ fC s) (hgf : gGerm hY = mk (s : ℂ) fC hf.meromorphicAt) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = fC z :=
  not_elementaryOn_of_germ hs hf (hgf ▸ hG)

/-- **D-EO's negative control (the Gaussian; ADR 0037 NV1's arrangement).** Given `risch`'s `notElementary` on
`e^{−x²}`, no function elementary on `ℝ` is an antiderivative of `e^{−z²}`. The hypothesis is discharged by the
kernel-proved `gaussian_risch` in `Test/Kernel/ExitExamples.lean` (`gaussian_not_elementaryOn_kernel`). -/
theorem gaussian_not_elementaryOn (hg : risch Tg37 (Lvl.t 0) = .notElementary) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-z ^ 2) := by
  obtain ⟨ρ, hρ, ht⟩ := gaussian_germ_realization (((0 : ℝ)) : ℂ)
  exact risch_notElementary_on Tg37 (Lvl.t 0) hg (Set.mem_univ 0) ρ hρ _ (by fun_prop) ht

end Risch.Analytic.AC1

/-! ## AC-1-R (a): `integrateRational` as germs -/

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Polynomial
open scoped Risch

/-- `p(z)` for `p ∈ ℚ[X]`, as a complex function. -/
def polyQ (p : ℚ[X]) (z : ℂ) : ℂ := (p.map (algebraMap ℚ ℂ)).eval z

theorem polyQ_analytic (p : ℚ[X]) (z₀ : ℂ) : AnalyticAt ℂ (polyQ p) z₀ :=
  (Polynomial.differentiable _).analyticAt z₀

/-- **D-RF.** `p`'s value at `z`: `p.toRatFunc`'s numerator over its denominator, mapped to `ℂ[z]`. -/
def ratFnC (p : RatFn ℚ) (z : ℂ) : ℂ := polyQ p.toRatFunc.num z / polyQ p.toRatFunc.denom z

theorem ratFnC_mero (p : RatFn ℚ) (z₀ : ℂ) : MeromorphicAt (ratFnC p) z₀ :=
  (polyQ_analytic _ z₀).meromorphicAt.div (polyQ_analytic _ z₀).meromorphicAt

variable (z₀ : ℂ)

/-- `ℚ[X] → M z₀`, `X ↦ z`. -/
def φQ : ℚ[X] →+* M z₀ := Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀)

theorem φQ_eq (p : ℚ[X]) : φQ z₀ p = mk z₀ (polyQ p) (polyQ_analytic p z₀).meromorphicAt :=
  (A8.mk_eval_map z₀ p).symm

theorem φQ_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : φQ z₀ p ≠ 0 := by
  rw [φQ_eq]
  intro h
  have h0 : polyQ p =ᶠ[𝓝[≠] z₀] fun _ => 0 :=
    (mk_eq_mk z₀ _ (MeromorphicAt.const 0 z₀)).1 h
  have hpm : p.map (algebraMap ℚ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hp
  rcases (polyQ_analytic p z₀).eventually_eq_zero_or_eventually_ne_zero with hz | hne
  · apply hpm
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    exact Set.Infinite.mono (fun z hz => hz) (infinite_of_mem_nhds z₀ hz)
  · obtain ⟨z, hz1, hz2⟩ := (h0.and hne).exists
    exact hz2 hz1

/-- `ℚ(X) → M z₀`, `X ↦ z`. -/
def Φ : RatFunc ℚ →+* M z₀ :=
  RatFunc.liftRingHom (φQ z₀) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact φQ_ne_zero z₀ (nonZeroDivisors.ne_zero hp)

theorem Φ_div (p q : ℚ[X]) :
    Φ z₀ (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = φQ z₀ p / φQ z₀ q :=
  RatFunc.liftRingHom_apply_div _ _ p q

theorem Φ_alg (p : ℚ[X]) : Φ z₀ (algebraMap ℚ[X] (RatFunc ℚ) p) = φQ z₀ p := by
  have := Φ_div z₀ p 1
  rwa [map_one, div_one, map_one, div_one] at this

/-- The germ of a polynomial differentiates as the polynomial. -/
theorem φQ_deriv (p : ℚ[X]) : (φQ z₀ p)′ = φQ z₀ (derivative p) := by
  rw [φQ_eq, φQ_eq, deriv_mk, mk_eq_mk]
  refine Filter.Eventually.of_forall fun z => ?_
  show deriv (fun z => (p.map (algebraMap ℚ ℂ)).eval z) z = _
  rw [Polynomial.deriv, Polynomial.derivative_map]
  rfl

/-- **`Φ` is differential.** -/
theorem Φ_deriv (r : RatFunc ℚ) : Φ z₀ (r′) = (Φ z₀ r)′ := by
  have hr : r′ = ratDeriv r := rfl
  conv_lhs => rw [hr, ← RatFunc.num_div_denom r, ← RatFunc.mk_eq_div, ratDeriv_mk _ _ (RatFunc.denom_ne_zero r)]
  conv_rhs => rw [← RatFunc.num_div_denom r, Φ_div]
  have hq := φQ_ne_zero z₀ (RatFunc.denom_ne_zero r)
  rw [ratDerivAux, map_div₀, map_sub, map_mul, map_mul, map_pow, Φ_alg, Φ_alg, Φ_alg, Φ_alg,
    Derivation.leibniz_div, φQ_deriv, φQ_deriv]
  simp only [smul_eq_mul]
  field_simp

/-- The germ of `ratFnC p` is `p` read in `M z₀`. -/
theorem mk_ratFnC (p : RatFn ℚ) : mk z₀ (ratFnC p) (ratFnC_mero p z₀) = Φ z₀ p.toRatFunc := by
  conv_rhs => rw [← RatFunc.num_div_denom p.toRatFunc, Φ_div, φQ_eq, φQ_eq, div_eq_mul_inv,
    A6.mk_inv' (polyQ_analytic _ z₀).meromorphicAt, mk_mul]
  rw [mk_eq_mk]
  exact Filter.Eventually.of_forall fun z => by simp [ratFnC, div_eq_mul_inv]

/-- `integrateRational`'s certificate identity, read in `M z₀`. -/
theorem integrateRational_identity (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c) :
    Φ z₀ f.toRatFunc = (Φ z₀ c.v.toRatFunc)′ +
      (c.logs.map fun aG => (aG.1 : M z₀) * Differential.logDeriv (φQ z₀ aG.2.toPoly)).sum := by
  have hs := integrateRational_sound f
  rw [h] at hs
  rw [hs.1, map_add, Φ_deriv, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun aG _ => ?_
  simp only [Function.comp_apply, map_mul, Differential.logDeriv, map_div₀, Φ_deriv, Φ_alg]
  congr 1
  rw [← RatFunc.algebraMap_C, Φ_alg, φQ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eq_ratCast]

/-- **AC-1-R (a).** -/
theorem integrateRational_germ (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (hpole : (f.toRatFunc.denom.map (algebraMap ℚ ℂ)).eval z₀ ≠ 0)
    (ℓ : Polynomial ℚ → M z₀)
    (hℓ : ∀ aG ∈ c.logs, ℓ aG.2.toPoly ∈ AnG z₀ ∧
      expAn z₀ (ℓ aG.2.toPoly) = (aG.2.toPoly.map (algebraMap ℚ ℂ)).eval₂ (algebraMap ℂ (M z₀)) (X z₀)) :
    ∃ hf : AnalyticAt ℂ (ratFnC f) z₀,
      (mk z₀ (ratFnC c.v) (ratFnC_mero c.v z₀) + (c.logs.map fun aG => (aG.1 : M z₀) * ℓ aG.2.toPoly).sum)′ =
        mk z₀ (ratFnC f) hf.meromorphicAt := by
  refine ⟨(polyQ_analytic _ z₀).div (polyQ_analytic _ z₀) hpole, ?_⟩
  rw [mk_ratFnC, mk_ratFnC, integrateRational_identity z₀ f c h, map_add, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun aG haG => ?_
  obtain ⟨hA, hE⟩ := hℓ aG haG
  have hcomp : (algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ) = algebraMap ℚ (M z₀) := RingHom.ext_rat _ _
  have hE' : expAn z₀ (ℓ aG.2.toPoly) = φQ z₀ aG.2.toPoly := by
    rw [hE, Polynomial.eval₂_map, hcomp]; rfl
  simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, ratCast_deriv, mul_zero, add_zero]
  rw [← hE', logDeriv_expAn z₀ hA, mul_comm]

end Risch.Analytic.AC1

/-! ## AC-1-R (b): `integrateRational` on intervals -/

namespace Risch.Analytic.AC1

open Risch Risch.Analytic Polynomial Filter Topology
open scoped Risch

theorem list_sum_fin {α β : Type*} [AddCommMonoid β] (l : List α) (g : α → β) :
    (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

theorem polyQ_ofReal (p : ℚ[X]) (t : ℝ) : polyQ p t = (((p.map (algebraMap ℚ ℝ)).eval t : ℝ) : ℂ) := by
  have h : algebraMap ℚ ℂ = Complex.ofRealHom.comp (algebraMap ℚ ℝ) := RingHom.ext_rat _ _
  rw [polyQ, h, ← Polynomial.map_map, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem toPoly_ne_zero_of_ne {G : Risch.Poly ℚ} (hG : G ≠ 0) : G.toPoly ≠ 0 := by
  intro h
  apply hG
  exact (CompPoly.CPolynomial.ringEquiv).injective (by rw [map_zero]; exact h)

theorem polyQ_not_eventually_zero {p : ℚ[X]} (hp : p ≠ 0) (z₀ : ℂ) :
    ¬ ∀ᶠ z in 𝓝[≠] z₀, polyQ p z = 0 := by
  intro h
  apply φQ_ne_zero z₀ hp
  rw [φQ_eq]
  exact (mk_eq_mk z₀ _ (MeromorphicAt.const 0 z₀)).2 h

section Interval

variable (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
include h

theorem logs_ne {aG : ℚ × Risch.Poly ℚ} (haG : aG ∈ c.logs) : aG.2.toPoly ≠ 0 := by
  have hs := integrateRational_sound f
  rw [h] at hs
  exact toPoly_ne_zero_of_ne (hs.2 aG haG)

/-- The certificate identity as functions near any point. -/
theorem hid_at (t₀ : ℂ) :
    ratFnC f =ᶠ[𝓝[≠] t₀] fun z => deriv (ratFnC c.v) z +
      ∑ i : Fin c.logs.length, (((c.logs.get i).1 : ℚ) : ℂ) * logDeriv (polyQ (c.logs.get i).2.toPoly) z := by
  have key := integrateRational_identity t₀ f c h
  have e1 : ∀ aG : ℚ × Risch.Poly ℚ, (aG.1 : M t₀) * Differential.logDeriv (φQ t₀ aG.2.toPoly) =
      mk t₀ (fun z => ((aG.1 : ℚ) : ℂ) * logDeriv (polyQ aG.2.toPoly) z)
        ((MeromorphicAt.const _ t₀).mul (polyQ_analytic _ t₀).meromorphicAt.logDeriv) := by
    intro aG
    rw [φQ_eq, A6c.logDeriv_mk]
    rw [show (aG.1 : M t₀) = mk t₀ (fun _ => ((aG.1 : ℚ) : ℂ)) (MeromorphicAt.const _ t₀) from by
      rw [← map_ratCast (algebraMap ℂ (M t₀))]; rfl, mk_mul]
    rfl
  rw [list_sum_fin] at key
  simp only [e1] at key
  rw [← mk_ratFnC, ← mk_ratFnC, deriv_mk, A6c.mk_sum_mero, mk_add, mk_eq_mk] at key
  exact key

/-- `v` has no pole where `f` has none. -/
theorem v_noPole {t : ℂ} (ht : polyQ f.toRatFunc.denom t ≠ 0) : polyQ c.v.toRatFunc.denom t ≠ 0 := by
  intro hden
  have hfA : AnalyticAt ℂ (ratFnC f) t := (polyQ_analytic _ t).div (polyQ_analytic _ t) ht
  have hU : ∀ i ∈ (Finset.univ : Finset (Fin c.logs.length)),
      MeromorphicAt (polyQ (c.logs.get i).2.toPoly) t ∧
        meromorphicOrderAt (polyQ (c.logs.get i).2.toPoly) t ≠ ⊤ := fun i _ =>
    ⟨(polyQ_analytic _ t).meromorphicAt, fun htop =>
      polyQ_not_eventually_zero (logs_ne f c h (List.get_mem c.logs i)) t (meromorphicOrderAt_eq_top_iff.1 htop)⟩
  have hloc := A6c.cross_local Finset.univ (fun i => (((c.logs.get i).1 : ℚ) : ℂ)) hfA (ratFnC_mero c.v t) hU
    (hid_at f c h t)
  have hnum : polyQ c.v.toRatFunc.num t ≠ 0 := by
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom c.v.toRatFunc
    have := congrArg (fun p => polyQ p t) hab
    simp only [polyQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one] at this
    intro h0
    simp only [polyQ] at h0 hden
    rw [h0, hden, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  have hV : ratFnC c.v = polyQ c.v.toRatFunc.num * (polyQ c.v.toRatFunc.denom)⁻¹ := by
    funext z; simp [ratFnC, div_eq_mul_inv]
  have hn0 : analyticOrderAt (polyQ c.v.toRatFunc.num) t = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr hnum)
  have hdtop : analyticOrderAt (polyQ c.v.toRatFunc.denom) t ≠ ⊤ := fun htop =>
    polyQ_not_eventually_zero (RatFunc.denom_ne_zero _) t
      ((analyticOrderAt_eq_top.1 htop).filter_mono nhdsWithin_le_nhds)
  have hd0 : analyticOrderAt (polyQ c.v.toRatFunc.denom) t ≠ 0 := fun h0 => by
    rcases analyticOrderAt_eq_zero.1 h0 with h1 | h1
    · exact h1 (polyQ_analytic _ t)
    · exact h1 hden
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hdtop
  have hm0 : m ≠ 0 := by rintro rfl; exact hd0 hm.symm
  have hord := hloc.1
  rw [hV, meromorphicOrderAt_mul (polyQ_analytic _ t).meromorphicAt (polyQ_analytic _ t).meromorphicAt.inv,
    meromorphicOrderAt_inv, (polyQ_analytic _ t).meromorphicOrderAt_eq,
    (polyQ_analytic _ t).meromorphicOrderAt_eq, hn0, ← hm] at hord
  simp only [ENat.map_zero, ENat.map_natCast] at hord
  have h3 : ((((0 : ℕ) : ℤ) : WithTop ℤ) + -(((m : ℕ) : ℤ) : WithTop ℤ)) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    push_cast; simp
  rw [h3] at hord
  have h2 : (0 : ℤ) ≤ -(m : ℤ) := by exact_mod_cast hord
  omega

end Interval


/-- Two functions continuous at a point and equal on a punctured neighbourhood are equal there. -/
theorem eq_of_punctured {g k : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z) (hk : ContinuousAt k z)
    (h : g =ᶠ[𝓝[≠] z] k) : g z = k z :=
  tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hk.tendsto.mono_left nhdsWithin_le_nhds)

theorem logDeriv_polyQ_real (p : ℚ[X]) (t : ℝ) :
    logDeriv (polyQ p) t = ((((derivative (p.map (algebraMap ℚ ℝ))).eval t /
      (p.map (algebraMap ℚ ℝ)).eval t : ℝ)) : ℂ) := by
  rw [logDeriv_apply]
  have hd : deriv (polyQ p) t = polyQ (derivative p) t := by
    show deriv (fun z => (p.map (algebraMap ℚ ℂ)).eval z) t = _
    rw [Polynomial.deriv, Polynomial.derivative_map]; rfl
  rw [hd, polyQ_ofReal, polyQ_ofReal, ← Polynomial.derivative_map]
  push_cast
  rfl

/-- `ℝ`'s finite subsets are punctured-discrete. -/
theorem finite_punct {Z : Set ℝ} (hZ : Z.Finite) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, t ∉ Z := by
  have hc : IsClosed (Z \ {x}) := (hZ.sdiff).isClosed
  have hx : x ∉ Z \ {x} := fun h => h.2 rfl
  have h1 : (Z \ {x})ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht htx htZ
  exact ht ⟨htZ, htx⟩

/-- **AC-1-R (b).** -/
theorem integrateRational_real (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    let Z := {t ∈ J | ∃ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t = 0}
    Z.Finite ∧ ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J \ Z,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  intro Z
  set n := c.logs.length
  let a : Fin n → ℚ := fun i => (c.logs.get i).1
  let G : Fin n → ℚ[X] := fun i => (c.logs.get i).2.toPoly
  let Gr : Fin n → ℝ[X] := fun i => (G i).map (algebraMap ℚ ℝ)
  have hpoleC : ∀ t ∈ J, polyQ f.toRatFunc.denom t ≠ 0 := fun t ht => by
    rw [polyQ_ofReal]; exact_mod_cast hpole t ht
  have hvC : ∀ t ∈ J, polyQ c.v.toRatFunc.denom t ≠ 0 := fun t ht => v_noPole f c h (hpoleC t ht)
  have hfA : ∀ t ∈ J, AnalyticAt ℂ (ratFnC f) t := fun t ht =>
    (polyQ_analytic _ _).div (polyQ_analytic _ _) (hpoleC t ht)
  have hvA : ∀ t ∈ J, AnalyticAt ℂ (ratFnC c.v) t := fun t ht =>
    (polyQ_analytic _ _).div (polyQ_analytic _ _) (hvC t ht)
  -- the excluded set is finite
  have hZfin : Z.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion c.logs.toFinset.finite_toSet fun aG haG =>
      Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2
        (logs_ne f c h (List.mem_toFinset.1 haG)))) ?_
    rintro t ⟨-, aG, haG, hz⟩
    exact Set.mem_biUnion (List.mem_toFinset.2 haG) hz
  -- the real form in `cross_real`'s shape (`θ = 0`: the coefficients are rational)
  let R : ℝ → ℝ := fun t => (ratFnC c.v t).re + ∑ i ∈ (Finset.univ : Finset (Fin n)),
    (((a i : ℚ) : ℂ).re * Real.log ‖polyQ (G i) t‖ - ((a i : ℚ) : ℂ).im * (fun _ _ => (0 : ℝ)) i t)
  have hGr : ∀ i (t : ℝ), t ∉ Z → t ∈ J → (Gr i).eval t ≠ 0 := fun i t htZ htJ h0 =>
    htZ ⟨htJ, c.logs.get i, List.get_mem _ _, h0⟩
  have hR : ∀ t ∈ J \ Z, HasDerivAt R (ratFnC f t).re t := by
    rintro t ⟨htJ, htZ⟩
    have hV' := ((hvA t htJ).differentiableAt.hasDerivAt).real_of_complex
    have hL : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
        (fun s : ℝ => ((a i : ℚ) : ℂ).re * Real.log ‖polyQ (G i) s‖ - ((a i : ℚ) : ℂ).im * (fun _ _ => (0 : ℝ)) i s)
        ((a i : ℝ) * ((derivative (Gr i)).eval t / (Gr i).eval t)) t := fun i _ => by
      have hlog := ((Gr i).hasDerivAt t).log (hGr i t htZ htJ)
      have heq : (fun s : ℝ => ((a i : ℚ) : ℂ).re * Real.log ‖polyQ (G i) s‖ -
          ((a i : ℚ) : ℂ).im * (fun _ _ => (0 : ℝ)) i s) = fun s => (a i : ℝ) * Real.log ((Gr i).eval s) := by
        funext s
        rw [polyQ_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
        simp [Gr, G]
      rw [heq]
      exact hlog.const_mul _
    convert hV'.add (HasDerivAt.fun_sum hL) using 1
    -- the value: the identity at `t` (both sides continuous there)
    have hcont : ContinuousAt (fun z => deriv (ratFnC c.v) z +
        ∑ i : Fin n, (((c.logs.get i).1 : ℚ) : ℂ) * logDeriv (polyQ (c.logs.get i).2.toPoly) z) t := by
      refine ((hvA t htJ).deriv.continuousAt).add ?_
      refine tendsto_finsetSum _ fun i _ => ?_
      refine (continuousAt_const.mul ?_).tendsto
      have hne : polyQ (G i) t ≠ 0 := by rw [polyQ_ofReal]; exact_mod_cast hGr i t htZ htJ
      exact (((polyQ_analytic _ t).deriv).div (polyQ_analytic _ t) hne).continuousAt
    have hval := eq_of_punctured (hfA t htJ).continuousAt hcont (hid_at f c h t)
    rw [hval]
    simp only [Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [logDeriv_polyQ_real]
    simp [a, Gr, G]
  have hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ (⊥ : AddSubgroup ℝ) := by
    intro z hzJ _
    have hU : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeromorphicAt (polyQ (G i)) z ∧
        meromorphicOrderAt (polyQ (G i)) z ≠ ⊤ := fun i _ =>
      ⟨(polyQ_analytic _ _).meromorphicAt, fun htop =>
        polyQ_not_eventually_zero (logs_ne f c h (List.get_mem c.logs i)) z (meromorphicOrderAt_eq_top_iff.1 htop)⟩
    obtain ⟨Lm, Lp, h1, h2, k, hk⟩ := A6c.cross_real Finset.univ (fun i => ((a i : ℚ) : ℂ)) (hfA z hzJ)
      (ratFnC_mero c.v z) hU (hid_at f c h z) (fun t => ratFnC c.v t) (Eventually.of_forall fun _ => rfl)
      (fun i t => polyQ (G i) t) (fun i _ => Eventually.of_forall fun _ => rfl) (fun _ _ => (0 : ℝ))
      (a := z - 1) (b := z + 1) (by linarith) (by linarith)
      (fun i _ him => absurd (by simp) him) (fun i _ him => absurd (by simp) him)
    refine ⟨Lm, Lp, h1, h2, ?_⟩
    rw [AddSubgroup.mem_bot, hk]
    simp
  have hfc : ContinuousOn (fun t : ℝ => (ratFnC f t).re) J := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hfA t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨F, hF, hFR⟩ := A6c.cross_global hJo hJc hfc (fun x _ => finite_punct hZfin x) hR ⊥ hjump
  have hRe : ∀ t, R t = (ratFnC c.v t).re +
      (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum := by
    intro t
    simp only [R]
    congr 1
    rw [list_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyQ_ofReal, Complex.norm_real, Real.norm_eq_abs]
    simp [a, G]
  refine ⟨hZfin, F, hF, ?_⟩
  by_cases hne : (J \ Z).Nonempty
  · obtain ⟨t₁, ht₁⟩ := hne
    refine ⟨F t₁ - R t₁, fun t ht => ?_⟩
    have := hFR t ht t₁ ht₁
    rw [AddSubgroup.mem_bot] at this
    rw [← hRe]
    linarith
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hne⟩

end Risch.Analytic.AC1
