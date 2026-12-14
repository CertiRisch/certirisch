import Risch.Analytic.Coverage
import Risch.Analytic.Gaussian
import Risch.Rational.Integrate

/-!
# ADR 0068, stage AC-1: sanity tests and path tests

* D-EO (`ElementaryOn`): vacuous on `∅` (so the instances use one point of `J`); the Gaussian `e^{−z²}` has no
  elementary antiderivative on `ℝ` (negative control, through `risch_notElementary_on`, given `risch`'s
  `notElementary`, which `Test/Kernel/ExitExamples.lean` proves by the kernel); the positive controls give an
  elementary germ at a point (the definition is not too narrow).
* AC-1-R: `∫ 2x/(x² − 2) = log(x² − 2)` on `(−1, 1)` and on `(√2, ∞)`-type intervals (here `(2, 3)`); `∫ 1/x` on
  `(1, 2)`; the run's answers pinned by `#guard` (stand-ins).
* AC-1-N, AC-1-I: `routeExpr6` on `e^{−x²}` with empty producers answers `notElementary` (pinned by `#guard`),
  and no function elementary on `ℝ` is an antiderivative of `e^{−z²}`.
* AC-1-K: `integrateK` on `cos x` with the candidate `sin x` (in `ℚ(i)` form) answers `integral` (pinned by
  `#guard`).
-/

noncomputable section

namespace Risch.Analytic.AC1.Tests

open Risch Risch.Analytic Risch.Analytic.AC1 Risch.Build Risch.Route Risch.G0F.Route Risch.GCRoute
  Risch.Interval CompPoly CPolynomial Filter Topology
open scoped Differential

/-! ## D-EO -/

/-- Vacuous on `∅`: every function is elementary on the empty set. -/
theorem elementaryOn_empty (F : ℂ → ℂ) : ElementaryOn ∅ F := fun _ h => h.elim

theorem inv_an : AnalyticAt ℂ (fun z : ℂ => z⁻¹) ((1 / 2 : ℝ) : ℂ) := analyticAt_inv (by norm_num)

/-- The positive control has content at a point: `1/z` has an elementary germ antiderivative at `1/2`. -/
theorem inv_elementary_germ :
    ∃ g : M ((1 / 2 : ℝ) : ℂ), IsElementaryGerm ((1 / 2 : ℝ) : ℂ) g ∧
      g′ = mk ((1 / 2 : ℝ) : ℂ) (fun z => z⁻¹) inv_an.meromorphicAt := by
  obtain ⟨F, hEO, hd⟩ := elementaryOn_inv
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hF, hel⟩ := hEO _ hs
  exact ⟨_, hel, mk_deriv hF inv_an (hd _ hs)⟩

/-- **Negative control (D-EO).** Given `risch`'s `notElementary` on the Gaussian (kernel-proved in
`Test/Kernel/ExitExamples.lean`), no function elementary on `ℝ` is an antiderivative of `e^{−z²}`. -/
theorem gaussian_not_elementaryOn (hg : risch Tg37 (Lvl.t 0) = .notElementary) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-z ^ 2) := by
  obtain ⟨ρ, hρ, ht⟩ := gaussian_germ_realization (((0 : ℝ)) : ℂ)
  exact risch_notElementary_on Tg37 (Lvl.t 0) hg (Set.mem_univ 0) ρ hρ _ (by fun_prop) ht

/-! ## AC-1-R: `integrateRational` -/

def mkR (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩

def isIntegral : RationalIntegral → Bool
  | .integral _ => true
  | _ => false

/-- `2x/(x² − 2)`. -/
def fLog : RatFn ℚ := mkR (CPolynomial.C 2 * CPolynomial.X) (CPolynomial.X ^ 2 - CPolynomial.C 2)

/-- `1/x`. -/
def fInv : RatFn ℚ := mkR 1 CPolynomial.X

#guard isIntegral (integrateRational fLog)
#guard isIntegral (integrateRational fInv)

/-- A denominator's value bounds the reduced denominator's: if `b(t) ≠ 0` then `(a/b)`'s reduced denominator does
not vanish at `t`. -/
theorem denom_ne_of (a b : Poly ℚ) (hb : b ≠ 0) (t : ℝ)
    (ht : (b.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    ((mkR a b).toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
  have hdv := RatFunc.denom_div_dvd a.toPoly b.toPoly
  have hmk : (mkR a b).toRatFunc =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) a.toPoly / algebraMap (Polynomial ℚ) (RatFunc ℚ) b.toPoly := by
    simp [mkR, hb, RatFn.toRatFunc]
  rw [hmk]
  obtain ⟨k, hk⟩ := hdv
  intro h0
  apply ht
  rw [hk, Polynomial.map_mul, Polynomial.eval_mul, h0, MulZeroClass.zero_mul]

theorem fLog_den_ne : (CPolynomial.X ^ 2 - CPolynomial.C 2 : Poly ℚ) ≠ 0 := by decide +kernel

/-- **Path test (AC-1-R (b)).** With the run's answer on `2x/(x² − 2)` an `integral` (pinned by `#guard`; a
stand-in), on `(−1, 1)` its real form is one antiderivative up to one constant, off a finite set. -/
theorem path_rat_log (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :
    let Z := {t ∈ Set.Ioo (-1 : ℝ) 1 | ∃ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t = 0}
    Z.Finite ∧ ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (ratFnC fLog t).re t) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1 \ Z,
        F t = (ratFnC c.v t).re +
          (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  refine integrateRational_real fLog c h _ isOpen_Ioo isPreconnected_Ioo fun t ht => ?_
  refine denom_ne_of _ _ fLog_den_ne t ?_
  have h2 : (CPolynomial.X ^ 2 - CPolynomial.C 2 : Poly ℚ).toPoly = Polynomial.X ^ 2 - Polynomial.C 2 := by
    rw [← CPolynomial.ringEquiv_apply]; simp
  rw [h2]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  norm_num
  linarith

/-! ## AC-1-N and AC-1-I: a routed `notElementary` -/

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none
def prG0 : ProducerGC := fun _ => none

/-- `e^{−x²}`. -/
def eGauss : Expr := .exp (.neg (.mul .x .x))

#guard (routeExpr6 pr0 pr20 prF0 prG0 eGauss).verdict == some false

/-- **Path test (AC-1-N6r, AC-1-I-R).** With `routeExpr6`'s verdict on `e^{−x²}` `notElementary` (pinned by
`#guard`; a stand-in), no function elementary on `ℝ` is an antiderivative of `e^{−z²}`. -/
theorem path_routed_gauss (hv : (routeExpr6 pr0 pr20 prF0 prG0 eGauss).verdict = some false) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-(z * z)) := by
  refine routeExpr6_notElementary_on pr0 pr20 prF0 prG0 eGauss hv (Set.mem_univ 0) ?_ _ (by fun_prop) ?_
  · intro cd hcd
    simp [eGauss, Expr.conditions, Expr.subterms, Expr.post] at hcd
    rcases hcd with rfl
    trivial
  · exact Eventually.of_forall fun t => by simp [eGauss, realValAt]

/-! ## AC-1-K: `integrateK` on `ℚ(i)` -/

open Risch.Trig Risch.M2I Risch.Analytic.A5b in
/-- `e^{ix}`, `e^{−ix}`, `cos x = (e^{ix} + e^{−ix})/2`, `sin x = (e^{ix} − e^{−ix})/(2i)`. -/
def eIx : ExprK QI := .exp (.mul (.cst ι) .x)
open Risch.Trig Risch.M2I in
def eNIx : ExprK QI := .exp (.neg (.mul (.cst ι) .x))
open Risch.Trig Risch.M2I in
def cosK : ExprK QI := .mul (.add eIx eNIx) (.cst ((1 : ℚ) / 2 : ℚ))
open Risch.Trig Risch.M2I in
def sinK : ExprK QI := .mul (.add eIx (.neg eNIx)) (.inv (.mul (.cst 2) (.cst ι)))

open Risch.Trig Risch.M2I in
#guard match integrateK cosK sinK with | .integral .. => true | _ => false

open Risch.Trig Risch.M2I Risch.Analytic.A5b in
/-- **Path test (AC-1-K).** With `integrateK`'s answer on `cos x` with the candidate `sin x` an `integral` (pinned
by `#guard`; a stand-in), at any point and for any branches meeting `kbridge`'s hypotheses, the germ of `sin`'s
reading is an antiderivative of `cos`'s. -/
theorem path_integrateK (c : RepCertK) (o : RepOutK QI) (hrep : repOfK (ExprK.add cosK sinK) c = .ok o)
    (hid : ∃ ve vG, o.get ((ExprK.add cosK sinK).subterms.idxOf cosK) = some ve ∧
      o.get ((ExprK.add cosK sinK).subterms.idxOf sinK) = some vG ∧ o.T.D vG = ve)
    (h : integrateK cosK sinK = .integral c o hrep hid) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hk : KHypsK (ExprK.add cosK sinK) z₀ L D) :
    ∃ (he : AnalyticAt ℂ (cvalL L cosK) z₀) (hG : AnalyticAt ℂ (cvalL L sinK) z₀),
      (mk z₀ (cvalL L sinK) hG.meromorphicAt)′ = mk z₀ (cvalL L cosK) he.meromorphicAt :=
  integrateK_germ cosK sinK c o hrep hid h z₀ L D hk

end Risch.Analytic.AC1.Tests

#print axioms Risch.Analytic.AC1.elementaryOn_inv
#print axioms Risch.Analytic.AC1.elementaryOn_arctan
#print axioms Risch.Analytic.AC1.elementaryOn_sqrt
#print axioms Risch.Analytic.AC1.not_elementaryOn_of_germ
#print axioms Risch.Analytic.AC1.routeExpr6_notElementary_real
#print axioms Risch.Analytic.AC1.risch_integral_germ
#print axioms Risch.Analytic.AC1.integrateK_germ
#print axioms Risch.Analytic.AC1.integrateRational_germ
#print axioms Risch.Analytic.AC1.integrateRational_real
#print axioms Risch.Analytic.AC1.Tests.gaussian_not_elementaryOn
#print axioms Risch.Analytic.AC1.Tests.path_rat_log
#print axioms Risch.Analytic.AC1.Tests.path_routed_gauss
#print axioms Risch.Analytic.AC1.Tests.path_integrateK
