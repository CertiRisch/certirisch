import Risch.Analytic.Coverage2b
import Risch.Analytic.Gaussian
import Risch.Rational.Integrate

/-!
# ADR 0068, stage AC-1: sanity tests and path tests

* D-EO (`ElementaryOn`): vacuous on `∅` (so the instances use one point of `J`); the positive controls give an
  elementary germ at a point (the definition is not too narrow). The negative control (the Gaussian) is in the
  library, instantiated with `gaussian_risch` in `Test/Kernel/ExitExamples.lean`.
* AC-1-R: `∫ 2x/(x² − 2) = log(x² − 2)` on `(−1, 1)` and on `(√2, ∞)`-type intervals (here `(2, 3)`); `∫ 1/x` on
  `(1, 2)`; the run's answers pinned by `#guard` (stand-ins).
* AC-1-N, AC-1-I: `routeExpr6` on `e^{−x²}` with empty producers answers `notElementary` (pinned by `#guard`),
  and no function elementary on `ℝ` is an antiderivative of `e^{−z²}`.
* AC-1-K: `integrateK` on `cos x` with the candidate `sin x` (in `ℚ(i)` form) answers `integral` (pinned by
  `#guard`).

ADR 0068, stage AC-2:
* AC-2c: `∫ 2x/(x² − 2)` on `(−1, 1)` and `(2, 3)` with no excluded points.
* AC-2a: D-YJ's sanity test (`branchFn` is A8-B's branch on `y² = 1 + x³`); the path test on milestone 3's
  `integral` answer on `inpI` (`3x²y/(2(1 + x³))` on `C3`), on `(−1/2, ∞)`, answer pinned by `#guard`.
* AC-2b: the lead's concrete test (§10.7): `routeExpr6` answers `(3/2)(1 + eˣ)·√(x + eˣ)` through G0X (pinned by
  `#guard`); at `0`, with the integrand read at the real point (`cbridge`), the route's realization sends the
  integrand to the germ of the **principal branch** `Fpos z = (3/2)(1 + eᶻ)·exp(½·log(z + eᶻ))`, positive on the real
  line, and **not** to the other branch `−Fpos` (`path_g0x_not_other`, the negative control).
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

/-- The negative control is in the library (`gaussian_not_elementaryOn`, hypothesis form), instantiated with the
kernel-proved `gaussian_risch` in `Test/Kernel/ExitExamples.lean` (`gaussian_not_elementaryOn_kernel`). Here: its
hypothesis is exactly `risch`'s answer, nothing more. -/
example (hg : risch Tg37 (Lvl.t 0) = .notElementary) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-z ^ 2) :=
  gaussian_not_elementaryOn hg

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

/-! ## AC-2c: `integrateRational` with no excluded points -/

theorem fLog_den_real (t : ℝ) : ((CPolynomial.X ^ 2 - CPolynomial.C 2 : Poly ℚ).toPoly.map (algebraMap ℚ ℝ)).eval t =
    t ^ 2 - 2 := by
  have h2 : (CPolynomial.X ^ 2 - CPolynomial.C 2 : Poly ℚ).toPoly = Polynomial.X ^ 2 - Polynomial.C 2 := by
    rw [← CPolynomial.ringEquiv_apply]; simp
  rw [h2]
  simp

/-- **Path test (AC-2c).** On `(−1, 1)`: no log argument vanishes, and the real form is one antiderivative on the
whole interval. -/
theorem path_rat_log_all (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (ratFnC fLog t).re t) ∧ ∃ C : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  refine Risch.Analytic.AC2.integrateRational_real_all fLog c h _ isOpen_Ioo isPreconnected_Ioo fun t ht => ?_
  refine denom_ne_of _ _ fLog_den_ne t ?_
  rw [fLog_den_real]
  nlinarith [ht.1, ht.2]

/-- **Path test (AC-2c).** On `(2, 3)`. -/
theorem path_rat_log_all' (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :
    (∀ t ∈ Set.Ioo (2 : ℝ) 3, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt F (ratFnC fLog t).re t) ∧ ∃ C : ℝ, ∀ t ∈ Set.Ioo (2 : ℝ) 3,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  refine Risch.Analytic.AC2.integrateRational_real_all fLog c h _ isOpen_Ioo isPreconnected_Ioo fun t ht => ?_
  refine denom_ne_of _ _ fLog_den_ne t ?_
  rw [fLog_den_real]
  nlinarith [ht.1, ht.2]

/-! ## AC-2a: A8-G form (b) -/

open Risch.Analytic.A8 Risch.Analytic.AC2 Risch.AlgC Risch.GC in
/-- **D-YJ's sanity test.** `branchFn` at `c = 1`, `a = 0` is a branch of `y² = 1 + x³` at `0` (A8-B's branch). -/
theorem branchFn_C3_branch :
    ∃ h : AnalyticAt ℂ (branchFn (-(ofList [-1, 0, 0, -1])) 2 0 1) 0,
      CurveBranch (0 : ℂ) inpN (mk (0 : ℂ) _ h.meromorphicAt) := by
  set T : PQ := -(ofList [-1, 0, 0, -1])
  have hT : Risch.G5.superF inpN.C = some T := rfl
  have hTJ : ∀ t ∈ (Set.univ : Set ℝ), polyFn T t ≠ 0 → True := fun _ _ _ => trivial
  have hval : ∀ z : ℂ, polyFn T z = 1 + z ^ 3 := fun z => by
    have hneg : CompPoly.CPolynomial.toPoly (-(ofList [-1, 0, 0, -1] : PQ)) =
        -CompPoly.CPolynomial.toPoly (ofList [-1, 0, 0, -1]) := by
      rw [← CompPoly.CPolynomial.ringEquiv_apply, map_neg, CompPoly.CPolynomial.ringEquiv_apply]
    simp only [T, polyFn, hneg, toPoly_ofList, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    simp
    ring
  have hJ : ∀ t ∈ Set.Ioi (-1 / 2 : ℝ), polyFn T t ≠ 0 := fun t ht => by
    rw [hval]
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.out]
    have h2 : (0 : ℝ) < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have : (0 : ℝ) < 1 + t ^ 3 := by
      rw [show (1 : ℝ) + t ^ 3 = (1 + t) * (1 - t + t ^ 2) by ring]; exact mul_pos h1 h2
    exact_mod_cast this.ne'
  have h0 : (0 : ℝ) ∈ Set.Ioi (-1 / 2 : ℝ) := by norm_num
  have hc : (1 : ℂ) ^ inpN.C.n = polyFn T (0 : ℝ) := by rw [hval]; norm_num
  exact ⟨branchFn_analytic isPreconnected_Ioi hJ inpN.C.n h0 1 h0, branchFn_branch hT isPreconnected_Ioi hJ h0 1 hc h0⟩

#guard match Risch.AlgC.M3.integrateM3 Risch.Analytic.A8.inpI with | .integral _ => true | _ => false

open Risch.Analytic.A8 Risch.Analytic.AC2 Risch.AlgC Risch.AlgC.M2 Risch.GC in
/-- **Path test (AC-2a, milestone 3).** With milestone 3's answer on `inpI` (`∫ 3x²y/(2(1 + x³)) dx` on
`y² = 1 + x³`) an `integral` (pinned by `#guard`; a stand-in), along the branch `y = √(1 + x³)` (positive at `0`)
continued on `(−1/2, ∞)`, the integrand has an antiderivative on the whole interval, differing from the answer's by
jumps in the answer's lattice across a closed discrete set. -/
theorem path_M3_interval (a : AlgAntider2) (h3 : Risch.AlgC.M3.integrateM3 inpI = .integral a) :
    let Y := branchFn (-(ofList [-1, 0, 0, -1])) inpI.C.n 0 1
    let Z := exclAlg a Y (Set.Ioi (-1 / 2))
    (∀ x ∈ Set.Ioi (-1 / 2 : ℝ), ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ Set.Ioi (-1 / 2 : ℝ), HasDerivAt F (gFn inpI Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y (Set.Ioi (-1 / 2)) Z ℓ →
        ∀ t₁ ∈ Set.Ioi (-1 / 2 : ℝ) \ Z, ∀ t₂ ∈ Set.Ioi (-1 / 2 : ℝ) \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  set T : PQ := -(ofList [-1, 0, 0, -1])
  have hT : Risch.G5.superF inpI.C = some T := rfl
  have hval : ∀ z : ℂ, polyFn T z = 1 + z ^ 3 := fun z => by
    have hneg : CompPoly.CPolynomial.toPoly (-(ofList [-1, 0, 0, -1] : PQ)) =
        -CompPoly.CPolynomial.toPoly (ofList [-1, 0, 0, -1]) := by
      rw [← CompPoly.CPolynomial.ringEquiv_apply, map_neg, CompPoly.CPolynomial.ringEquiv_apply]
    simp only [T, polyFn, hneg, toPoly_ofList, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    simp
    ring
  have hden : ∀ z : ℂ, polyFn inpI.den z = 2 + 2 * z ^ 3 := fun z => by
    simp only [inpI, polyFn, toPoly_ofList, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    simp
    try ring
  have hpos : ∀ t ∈ Set.Ioi (-1 / 2 : ℝ), (0 : ℝ) < 1 + t ^ 3 := fun t ht => by
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.out]
    have h2 : (0 : ℝ) < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rw [show (1 : ℝ) + t ^ 3 = (1 + t) * (1 - t + t ^ 2) by ring]; exact mul_pos h1 h2
  have hJ : ∀ t ∈ Set.Ioi (-1 / 2 : ℝ), polyFn T t ≠ 0 := fun t ht => by
    rw [hval]; exact_mod_cast (hpos t ht).ne'
  have hdJ : ∀ t ∈ Set.Ioi (-1 / 2 : ℝ), polyFn inpI.den t ≠ 0 := fun t ht => by
    rw [hden]
    have : (0 : ℝ) < 2 + 2 * t ^ 3 := by nlinarith [hpos t ht]
    exact_mod_cast this.ne'
  have h0 : (0 : ℝ) ∈ Set.Ioi (-1 / 2 : ℝ) := by norm_num
  have hc : (1 : ℂ) ^ inpI.C.n = polyFn T (0 : ℝ) := by rw [hval]; norm_num
  exact interval_M3 hT a h3 _ isOpen_Ioi isPreconnected_Ioi hJ hdJ h0 1 hc

/-! ## AC-2b: the lead's concrete test (a chosen branch, and a negative control) -/

open Risch.NLM in
def tag6 {e : Expr} : Routed6 e → String
  | .base (.base (.g0x (.integral ..))) => "g0x integral"
  | _ => "other"

/-- `(3/2)(1 + eˣ)·√(x + eˣ)`, `√A = exp(½·log A)`. Its antiderivative is `(x + eˣ)^{3/2}`. -/
def eG : Expr := .mul (.mul (.rat (3 / 2)) (.add (.rat 1) (.exp .x)))
  (.exp (.mul (.rat (1 / 2)) (.log (.add .x (.exp .x)))))

#guard tag6 (routeExpr6 pr0 pr20 prF0 prG0 eG) == "g0x integral"

/-- **The chosen branch:** the principal square root, `Fpos z = (3/2)(1 + eᶻ)·exp(½·log(z + eᶻ))`. -/
def Fpos (z : ℂ) : ℂ := 3 / 2 * (1 + Complex.exp z) * Complex.exp (1 / 2 * Complex.log (z + Complex.exp z))

theorem slit0 : (((0 : ℝ) : ℂ) + Complex.exp ((0 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
  simp [Complex.one_mem_slitPlane]

theorem Fpos_an : AnalyticAt ℂ Fpos ((0 : ℝ) : ℂ) := by
  unfold Fpos
  refine (analyticAt_const.mul (analyticAt_const.add analyticAt_cexp)).mul
    (analyticAt_const.mul ((analyticAt_id.add analyticAt_cexp).clog slit0)).cexp

theorem negFpos_an : AnalyticAt ℂ (fun z => -Fpos z) ((0 : ℝ) : ℂ) := Fpos_an.neg

theorem Fpos_zero : Fpos ((0 : ℝ) : ℂ) = 3 := by
  simp [Fpos]; norm_num

/-- `e`'s value at `0`, read at the real point (`cbridge`), is the germ of the principal branch. -/
theorem eG_germ : eG.Defined (cS 0) (X ((0 : ℝ) : ℂ)) ∧
    eG.eval (cS 0) (X ((0 : ℝ) : ℂ)) = mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt := by
  have hcond : ∀ cd ∈ eG.conditions, cd.RealHoldsAt 0 := by
    have hc : eG.conditions = [.expArg .x, .logArg (.add .x (.exp .x)),
        .expArg (.mul (.rat (1 / 2)) (.log (.add .x (.exp .x))))] := by decide +kernel
    intro cd hcd
    rw [hc] at hcd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcd
    rcases hcd with rfl | rfl | rfl <;> simp [Expr.Cond.RealHoldsAt, realValAt] <;> positivity
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ := cbridge 0 eG (fun s hs => realLocal_of_conditions 0 hcond s hs)
  refine ⟨hdef, hev.trans (mk_eq_of_real hF₀ Fpos_an ?_)⟩
  have hu : ∀ᶠ t : ℝ in 𝓝 0, 0 < t + Real.exp t :=
    ((continuous_id.add Real.continuous_exp).tendsto 0).eventually (lt_mem_nhds (by simp))
  filter_upwards [hre, hu] with t h1 h2
  rw [h1]
  simp only [eG, realValAt, Fpos]
  push_cast
  rw [← Complex.ofReal_exp, ← Complex.ofReal_add, ← Complex.ofReal_log h2.le]

/-- The two branches have different germs at `0` (`Fpos 0 = 3 ≠ −3`). -/
theorem Fpos_ne_neg : mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt ≠
    mk ((0 : ℝ) : ℂ) (fun z => -Fpos z) negFpos_an.meromorphicAt := by
  intro h
  have h1 := AC1.eq_of_punctured Fpos_an.continuousAt negFpos_an.continuousAt ((mk_eq_mk _ _ _).1 h)
  rw [Fpos_zero] at h1
  norm_num at h1

open Risch.NLM Risch.Analytic.AC2 in
/-- **The lead's concrete test (AC-2b-g0x, §10.7).** With `routeExpr6`'s answer on `(3/2)(1 + eˣ)·√(x + eˣ)` a G0X
`integral` (pinned by `#guard`; a stand-in), at `0` the route's realization sends the problem's integrand to the germ
of the principal branch `Fpos` and `x` to `z`, and the certificate's antiderivative germ differentiates to it. -/
theorem path_g0x_branch (P : G0XProblem) (hP : toG0X eG = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (hr : routeExpr6 pr0 pr20 prF0 prG0 eG = .base (.base (.g0x (.integral P hP v c₀ w)))) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ)),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ ρ : Lvl 1 →+* K,
        ι (ρ P.F) = mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt ∧ ι (ρ (Lvl.x 1)) = X ((0 : ℝ) : ℂ) ∧
        ∀ ℓ, LogBranchesK (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ →
          (logFormGerm (g0xValue (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩)
            (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ)′ =
            mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt := by
  obtain ⟨hdef, hev⟩ := eG_germ
  rw [← hev]
  exact g0x_germ6 pr0 pr20 prF0 prG0 eG P hP v c₀ w hr _ (cS 0) hdef

open Risch.NLM in
/-- **The negative control (§10.7).** The same realization does **not** send the integrand to the other branch
`−Fpos`: whatever realization the route gives, its image of the integrand is `Fpos`'s germ, not `−Fpos`'s. -/
theorem path_g0x_not_other (P : G0XProblem) (hP : toG0X eG = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (hr : routeExpr6 pr0 pr20 prF0 prG0 eG = .base (.base (.g0x (.integral P hP v c₀ w)))) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ))
      (ρ : Lvl 1 →+* K), ι (ρ P.F) ≠ mk ((0 : ℝ) : ℂ) (fun z => -Fpos z) negFpos_an.meromorphicAt := by
  obtain ⟨K, i1, i2, i3, ι, -, ρ, h1, -⟩ := path_g0x_branch P hP v c₀ w hr
  exact ⟨K, i1, i2, i3, ι, ρ, by rw [h1]; exact Fpos_ne_neg⟩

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
#print axioms Risch.Analytic.AC1.gaussian_not_elementaryOn
#print axioms Risch.Analytic.AC1.Tests.path_rat_log
#print axioms Risch.Analytic.AC1.Tests.path_routed_gauss
#print axioms Risch.Analytic.AC1.Tests.path_integrateK
#print axioms Risch.Analytic.AC2.integrateRational_real_all
#print axioms Risch.Analytic.AC2.algAnti_interval
#print axioms Risch.Analytic.AC2.algLogs_exist
#print axioms Risch.Analytic.AC2.g0x_germ6
#print axioms Risch.Analytic.AC1.Tests.path_rat_log_all
#print axioms Risch.Analytic.AC1.Tests.path_rat_log_all'
#print axioms Risch.Analytic.AC1.Tests.branchFn_C3_branch
#print axioms Risch.Analytic.AC1.Tests.path_M3_interval
#print axioms Risch.Analytic.AC1.Tests.path_g0x_branch
#print axioms Risch.Analytic.AC1.Tests.path_g0x_not_other
