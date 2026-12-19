import Risch.Analytic.Coverage2b
import Risch.Analytic.Coverage2P
import Risch.Analytic.SepWitProd
import Risch.Analytic.Coverage4b
import Risch.Analytic.Coverage3c
import Risch.TB.NL.NonVac
import Risch.FF.Canon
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

/-!
## ADR 0068 AC-3: sanity tests and path tests

* Sanity (D-US, D-NE, D-AGK, D-GK): `unitScalesB` on certificates with scales `1` and `2`;
  `isNotEl` on a refusal; `antiGermK` and `realFormK` of a certificate with no logs or roots.
* Path tests at `r = 3` over `FQ 0`, on in-class inputs (`S2bIn`, proved: defined in `cS 3`, its chain
  transcendental by `chainTrans_of_expFree`):
  - **AC-3a-U** on `1/log x`: `runE` answers `viaP notElementary` (`#guard`); no elementary germ at `3`
    has derivative the germ of `1/log z` (the conclusion read as the actual germ, `eLi_germ`).
  - **AC-3b-U** on `log x`: `runE` answers `viaP integral` (`#guard`); the answer's `IntGerm`.
  - **AC-3a-C** in use: a `ranGen` answer (`x·e^{(log 2)x}`) whose certificate is unit-scale (`#guard`).
  The answers are pinned by compiled evaluation (`#guard`), not kernel proofs: the kernel does not
  reduce `FQ` arithmetic (as `Test/Adr63NonVacuity.lean`). The theorems take the pinned facts as
  hypotheses (stand-ins, ADR 0068 §14).
-/

namespace Risch.Analytic.AC3.Tests

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Analytic
open Risch.Analytic.AC3 Risch.TB.NL
open Risch.Build (ExpLog)
open scoped Differential
open Filter Topology Complex

/-! ## Sanity -/

def cert1 : RepCertC ℚ ℚ := ⟨[(0, .genE 1 [] 0 []), (1, .plain)], [], none⟩
def cert2 : RepCertC ℚ ℚ := ⟨[(0, .genE 2 [] 0 []), (1, .plain)], [], none⟩
def cert0 : RepCertC ℚ ℚ := ⟨[(0, .plain), (1, .genL 0)], [], none⟩

#guard unitScalesB cert1
#guard !unitScalesB cert2
#guard unitScalesB cert0

theorem cert1_unit : UnitScales cert1 := (unitScalesB_spec cert1).1 (by decide)
theorem cert2_not_unit : ¬ UnitScales cert2 := fun h =>
  absurd ((unitScalesB_spec cert2).2 h) (by decide)

theorem isNotEl_refused {rep : FQRep} {e₀ : ExprK (FQ 0)} (w : RefuseE) :
    (ResultE.refused (rep := rep) (e₀ := e₀) w).isNotEl = false := rfl

theorem antiGermK_nil {z₀ : ℂ} {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    {T : TowerK K₀ n} {f : LvlK K₀ n} (κ' : K₀ →+* ℂ) (φ : LvlK K₀ n →+* M z₀) (v : LvlK K₀ n)
    (ℓ : LvlK K₀ n → M z₀) (ρ) :
    antiGermK z₀ κ' φ (⟨v, [], []⟩ : TowerIntegralCertK T f) ℓ ρ = φ v := by
  simp [antiGermK]

theorem realFormK_nil {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    {T : TowerK K₀ n} {f : LvlK K₀ n} (κ' : K₀ →+* ℂ) (v : LvlK K₀ n) (V : ℝ → ℂ) (U S θ) (t : ℝ) :
    realFormK κ' (⟨v, [], []⟩ : TowerIntegralCertK T f) V U S θ t = (V t).re := by
  simp [realFormK]

/-! ## Path tests -/

def repT : FQRep := fun x => Risch.FF.repCanon x

def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def runEKind (e : ExprK (FQ 0)) : String :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ _ _ r => "viaP " ++ kind r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r
  | .ranAbsW .. => "absW" | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused _ => "refused"

/-- `true` iff every certificate the answer carries is unit-scale. -/
def ansUnitB (e : ExprK (FQ 0)) : Bool :=
  (runE (towerBuilderFQ 0) repT true e).certs.all unitScalesB

def eLi : ExprK (FQ 0) := .inv (.log .x)
def eLog : ExprK (FQ 0) := .log .x
def eGen : ExprK (FQ 0) := .mul .x (.exp (.mul (.log (.cst 2)) .x))

#guard runEKind eLi == "viaP notElementary"
#guard (runE (towerBuilderFQ 0) repT true eLi).isNotEl
#guard runEKind eLog == "viaP integral"
#guard runEKind eGen == "gen integral"
#guard ansUnitB eGen
#guard sfIn eLi && sfIn eLog

theorem log3_ne : Complex.log ((3 : ℝ) : ℂ) ≠ 0 := by
  rw [← ofReal_log Risch.TB.NL.three_pos.le]; exact_mod_cast Risch.TB.NL.log_three_pos.ne'

theorem log_an3 : AnalyticAt ℂ Complex.log ((3 : ℝ) : ℂ) :=
  analyticAt_id.clog (by simp)

theorem eLog_defined (κ : FQ 0 →+* ℂ) :
    eLog.Defined ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) :=
  ⟨trivial, X_mem_Pc3.1⟩

theorem eLog_eval (κ : FQ 0 →+* ℂ) :
    eLog.eval ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) =
      mk ((3 : ℝ) : ℂ) Complex.log log_an3.meromorphicAt := X_mem_Pc3.2

theorem eLi_defined (κ : FQ 0 →+* ℂ) :
    eLi.Defined ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) :=
  ⟨eLog_defined κ, by
    show eLog.eval _ _ _ ≠ 0
    rw [eLog_eval]; exact mk_ne_zero _ log_an3 log3_ne⟩

/-- `1/log x`'s value in `cS 3` is the germ of `1/log z` at `3`. -/
theorem eLi_germ (κ : FQ 0 →+* ℂ) :
    eLi.eval ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) =
      mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by
  show (eLog.eval _ _ _)⁻¹ = _
  rw [eLog_eval, A6.mk_inv']
  rfl

theorem constRange3 (y : M ((3 : ℝ) : ℂ)) (hy : y′ = 0) :
    y ∈ (algebraMap ℂ (M ((3 : ℝ) : ℂ))).range := by
  obtain ⟨c, hc⟩ := constants _ y hy; exact ⟨c, hc⟩

theorem eLi_S2bIn : S2bIn eLi := by
  refine ⟨?_, by decide⟩
  obtain ⟨κ, hκ⟩ := exists_realK 0
  refine ⟨κ, 3, hκ, eLi_defined κ, chainTrans_of_expFree (C := ℂ) (X_deriv _) (const_deriv _)
    constRange3 (fun c => const_deriv _ (κ c)) (eLi_defined κ) ?_⟩
  intro a ha
  have : eLi.subterms = [.x, .log .x, .inv (.log .x)] := rfl
  rw [this] at ha; simp at ha

theorem eLog_S2bIn : S2bIn eLog := by
  refine ⟨?_, by decide⟩
  obtain ⟨κ, hκ⟩ := exists_realK 0
  refine ⟨κ, 3, hκ, eLog_defined κ, chainTrans_of_expFree (C := ℂ) (X_deriv _) (const_deriv _)
    constRange3 (fun c => const_deriv _ (κ c)) (eLog_defined κ) ?_⟩
  intro a ha
  have : eLog.subterms = [.x, .log .x] := rfl
  rw [this] at ha; simp at ha

/-- **Path test, AC-3a-U.** `runE`'s `viaP notElementary` on `1/log x` (pinned by `#guard`): at `3`, for
every real `κ`, no elementary germ has derivative the germ of `1/log z`. -/
theorem path_ac3a_li
    (hne : (runE (towerBuilderFQ 0) repT true eLi).isNotEl = true)
    (hcase : match runE (towerBuilderFQ 0) repT true eLi with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :
    ¬ ∃ g : M ((3 : ℝ) : ℂ), IsElementaryGerm ((3 : ℝ) : ℂ) g ∧
      g′ = mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by
  rw [← eLi_germ κ]
  exact runE_notElementary_germ_U repT eLi eLi_S2bIn hne
    (by revert hcase; generalize runE (towerBuilderFQ 0) repT true eLi = res; cases res <;> simp)
    κ 3 hκ (eLi_defined κ)

/-- **Path test, AC-3b-U.** `runE`'s `viaP integral` on `log x` (pinned by `#guard`): its `IntGerm` at
`3`, a realization sending the integrand to the germ of `log z` and an antiderivative germ for it. -/
theorem path_ac3b_log
    (hcase : match runE (towerBuilderFQ 0) repT true eLog with
      | .viaP .. | .ranAbs .. => True
      | _ => False)
    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :
    (runE (towerBuilderFQ 0) repT true eLog).IntGerm κ ((3 : ℝ) : ℂ) (cS 3) := by
  exact runE_integral_germ_U repT eLog eLog_S2bIn
    (by revert hcase; generalize runE (towerBuilderFQ 0) repT true eLog = res; cases res <;> simp)
    κ 3 hκ (eLog_defined κ)

end Risch.Analytic.AC3.Tests

#print axioms Risch.Analytic.AC3.integrateE_notElementary_germ
#print axioms Risch.Analytic.AC3.runE_unitScales
#print axioms Risch.Analytic.AC3.runE_notElementary_germ_U
#print axioms Risch.Analytic.AC3.runE_notElementary_germ_I
#print axioms Risch.Analytic.AC3.runE_notElementary_germ_N1
#print axioms Risch.Analytic.AC3.integrateE_integral_germ
#print axioms Risch.Analytic.AC3.runE_integral_germ_U
#print axioms Risch.Analytic.AC3.runE_integral_germ_I
#print axioms Risch.Analytic.AC3.realForm_cross_K
#print axioms Risch.Analytic.AC3.Tests.path_ac3a_li
#print axioms Risch.Analytic.AC3.Tests.path_ac3b_log

/-! ## Stage AC-2a-P (ADR 0068 §15): a non-superelliptic class-P path test

The lead (2026-12-15): `y³ + xy + x³ − 1` (ADR 0062's `C5`, with the cross term `xy`), integrand `y′ = −F_x/F_y`,
over all of `ℝ` (every real fibre is separable and `den ≠ 0` on `ℝ`), through `y = 1` at `x = 0`. Milestone 4's answer
enters as a hypothesis pinned by the `#guard` (`integral`, no log blocks): a stand-in, as in AC-3's path tests. -/

namespace Risch.Analytic.AC2.TestsP

open CompPoly Risch.GC Risch.AlgC Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC2 Risch.AlgC.M2
open Polynomial hiding X
local notation "Xp" => Polynomial.X

/-! `y³ + xy + x³ − 1` (ADR 0062's `C5`; class P, not superelliptic: it has the cross term `xy`), with
`∫ y′`, `y′ = −F_x/F_y = (−6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²)/E`, `E = 27x⁶ − 50x³ + 27` (ADR 0062's
sympy check, pinned there by `colP`'s `#guard`). The fibre discriminant is `−E` and `E > 0` on `ℝ`, so every real
fibre is separable and `den ≠ 0` on `ℝ`: `J = ℝ`. -/

/-- `y³ + xy + x³ − 1`. -/
def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
def inpY5 : AlgInput := ⟨C5, [-6 * pXK * (pXK ^ 3 + 1), pXK ^ 2 * (27 * pXK ^ 3 - 25), -9 * (pXK ^ 3 + 1)],
  27 * pXK ^ 6 - 50 * pXK ^ 3 + 27⟩

#guard Risch.AlgC.M4.classPB inpY5.C
#guard match Risch.AlgC.M4.P8.integrateM4 inpY5 with | .integral a => a.blocks.isEmpty | _ => false

theorem toPoly_pXK : CPolynomial.toPoly (pXK : PQ) = Polynomial.X := CPolynomial.X_toPoly

theorem polyFn_eq (S : PQ) (z : ℂ) : polyFn S z = (CPolynomial.toPoly S).eval₂ (algebraMap ℚ ℂ) z := by
  rw [polyFn, eval_map]

theorem toPoly_hom (p q : PQ) : CPolynomial.toPoly (p * q) = CPolynomial.toPoly p * CPolynomial.toPoly q ∧
    CPolynomial.toPoly (p + q) = CPolynomial.toPoly p + CPolynomial.toPoly q ∧
    CPolynomial.toPoly (p - q) = CPolynomial.toPoly p - CPolynomial.toPoly q := by
  simp only [← CPolynomial.ringEquiv_apply, map_mul, map_add, map_sub, and_self]

theorem ringEquiv_pX : CPolynomial.ringEquiv (Risch.GC.pX : PQ) = Polynomial.X := by
  rw [CPolynomial.ringEquiv_apply]; exact CPolynomial.X_toPoly

theorem fibreC_C5 (z : ℂ) : fibreC C5 z = Xp ^ 3 + C z * Xp + C (z ^ 3 - 1) := by
  refine Polynomial.funext fun y => ?_
  rw [eval_fibreC]
  simp [C5, polyFn_eq, Finset.sum_range_succ, ← CPolynomial.ringEquiv_apply, map_sub, map_pow, ringEquiv_pX]
  ring

theorem E_pos (t : ℝ) : 0 < 27 * t ^ 6 - 50 * t ^ 3 + 27 := by nlinarith [sq_nonneg (t ^ 3 - 25 / 27)]

theorem C5_sep (t : ℝ) : (fibreC C5 t).Separable := by
  rw [fibreC_C5]
  have hE : ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)) ≠ 0 := by exact_mod_cast (E_pos t).ne'
  refine ⟨C ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)⁻¹) * (-18 * C (t : ℂ) * Xp + C (27 * (t : ℂ) ^ 3 - 27)),
    C ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)⁻¹) *
      (6 * C (t : ℂ) * Xp ^ 2 - C (9 * (t : ℂ) ^ 3 - 9) * Xp + C (4 * (t : ℂ) ^ 2)), ?_⟩
  refine Polynomial.funext fun y => ?_
  simp [derivative_pow]
  have hE' : (27 - (t : ℂ) ^ 3 * 50 + (t : ℂ) ^ 6 * 27) ≠ 0 := by convert hE using 1; ring
  linear_combination mul_inv_cancel₀ hE'

theorem den_ne (t : ℝ) : polyFn inpY5.den t ≠ 0 := by
  simp [inpY5, polyFn_eq, ← CPolynomial.ringEquiv_apply, map_sub, map_pow, map_ofNat, ringEquiv_pX]
  have h := (E_pos t).ne'
  have h' : ((27 * t ^ 6 - 50 * t ^ 3 + 27 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  simpa using h'

theorem root0 : (fibreC inpY5.C ((0 : ℝ) : ℂ)).IsRoot 1 := by
  show (fibreC C5 ((0 : ℝ) : ℂ)).eval 1 = 0
  rw [fibreC_C5]; simp

/-- **Path (AC-2a-P-C) on a class-P curve that is not superelliptic, over all of `ℝ`,** through `y = 1` at `x = 0`.
The answer is a hypothesis pinned by the `#guard` above (`integral`, no log blocks; a stand-in, as AC-3's path
tests). -/
theorem path_M4_C5 (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) :
    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧
      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by
  obtain ⟨Y, hY, hY0, -, F, hF, -⟩ := interval_M4_sep (inp := inpY5) rfl a h4 Set.univ isOpen_univ
    isPreconnected_univ (fun t _ => C5_sep t) (fun t _ => den_ne t) (Set.mem_univ 0) root0
  exact ⟨Y, hY, hY0, F, fun t => hF t (Set.mem_univ t)⟩

/-- **Non-vacuity on the path (AC-2a-P-E):** along the branch through `y = 1` at `x = 0`, continuous logarithms exist
for every answer. -/
theorem path_logs_C5 (a : AlgAntider2) :
    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧
      ∃ ℓ, ContLogAlg a Y Set.univ (exclAlg a Y Set.univ) ℓ := by
  obtain ⟨Y, hY, hY0⟩ := branch_along inpY5 rfl Set.univ isOpen_univ isPreconnected_univ (fun t _ => C5_sep t)
    (Set.mem_univ 0) root0
  exact ⟨Y, hY, hY0, algLogs_exist_along Set.univ isOpen_univ a hY⟩

end Risch.Analytic.AC2.TestsP

#print axioms Risch.Analytic.AC2.TestsP.C5_sep
#print axioms Risch.Analytic.AC2.TestsP.den_ne
#print axioms Risch.Analytic.AC2.TestsP.path_M4_C5
#print axioms Risch.Analytic.AC2.TestsP.path_logs_C5

/-! ## Stage AC-4 part 1 (ADR 0068 §17): interval readings for class C's runs on computed gaps -/

namespace Risch.Analytic.AC4.Tests

open CompPoly Risch.GC Risch.AlgC Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.AlgC.M2 Risch.Sturm
open Risch.Analytic.AC2.TestsP (C5 inpY5 root0)
open Filter Topology

private def pX : PQ := CPolynomial.X
private def c (q : ℚ) : PQ := CPolynomial.C q

/-! ### The frozen draft's `#guard`s (ADR 0068 §17.2; `TestsAC4.lean`) -/

/-- `C5`'s Bézout pair (ADR 0068 §15.5): `A·f + B·f_y = 27x⁶ − 50x³ + 27`. -/
def w5 : SepWit := ⟨[c 27 * pX ^ 3 - c 27, c (-18) * pX], [c 4 * pX ^ 2, -(c 9 * pX ^ 3 - c 9), c 6 * pX]⟩
def D5 : PQ := c 27 * pX ^ 6 - c 50 * pX ^ 3 + c 27

-- the honest witness is accepted and gives exactly D5
#guard checkSep C5 w5 = some D5
-- the zero witness is refused (`A·f + B·f_y = 0`)
#guard checkSep C5 ⟨[], []⟩ = none
-- forgery (non-canonical zero): `A = [0]` gives a list of zero coefficients: refused (`D ≠ 0` required)
#guard checkSep C5 ⟨[0], []⟩ = none
-- forgery: `A = 1, B = 0` gives `f`, not a polynomial in `x` alone: refused
#guard checkSep C5 ⟨[1], []⟩ = none
-- `y² = x` (not separable at `x = 0`) with `A = −1, B = y/2`: `D = x`, accepted, and the gaps exclude `0`
def Csq : Curve := ⟨2, [-pX, 0]⟩
#guard checkSep Csq ⟨[-1], [0, c (1/2)]⟩ = some pX
-- the gaps of `x(x² − 2)`: four (−∞, −√2), (−√2, 0), (0, √2), (√2, ∞)
#guard (gapsOf (isolate (pX * (pX ^ 2 - c 2)))).length = 4
-- samples strictly between the neighbouring roots of `x(x − 1)(x + 1)` (rational roots: point cells)
#guard (gapsOf (isolate (pX * (pX - 1) * (pX + 1)))).map Gap.sample = [-2, -1/2, 1/2, 2]
-- with irrational roots (open cells around `±√2`): `−5/2 < −√2 < −3/8 < 0 < 3/8 < √2 < 5/2`
#guard (gapsOf (isolate (pX * (pX ^ 2 - c 2)))).map Gap.sample = [-5/2, -3/8, 3/8, 5/2]
-- an input on `C5` with `den = x − 3`: two gaps (`D5 > 0` has no real root; `den` adds `3`)
def inpT : AlgInput := ⟨C5, [1], pX - c 3⟩
#guard ((ac4Gaps inpT w5).map (·.2.length)) = some 2
-- `den = 0`: refused
def inp0 : AlgInput := ⟨C5, [1], 0⟩
#guard (ac4Gaps inp0 w5).isNone
-- a polynomial with no real root has one gap, `ℝ`
#guard gapsOf (isolate (pX ^ 2 + 1)) = [⟨none, none⟩]

/-! ### The producer (untrusted; ADR 0068 §17.4) -/

-- it finds an accepted witness for `C5`, `y² = x` and the path inputs below
#guard (sepWitOf C5 >>= checkSep C5).isSome
#guard (sepWitOf Csq >>= checkSep Csq).isSome
-- it refuses `y² = x²` (`f`, `f_y` share the factor `y`... over `ℚ(x)` it is `(y − x)(y + x)`, separable: accepted)
def Cxx : Curve := ⟨2, [-(pX ^ 2), 0]⟩
#guard (sepWitOf Cxx >>= checkSep Cxx).isSome
-- a curve with a repeated factor over `ℚ(x)`, `(y − x)²`: no witness exists, and the producer says so
def Crep : Curve := ⟨2, [pX ^ 2, -(c 2 * pX)]⟩
#guard sepWitOf Crep = none

/-! ### Path tests (checklist item 5); the runs' answers are hypotheses pinned by `#guard`s (stand-ins) -/

/-- `y² = x³ − x`, `∫ y/x dx` (ADR 0065 §29.1's `y/x`: `notElementary` by milestones 2–4). -/
def Cell2 : Curve := ⟨2, [pX - pX ^ 3, 0]⟩
def inpEll : AlgInput := ⟨Cell2, [0, 1], pX⟩
/-- Its witness: `−4·f + 2y·f_y = 4x³ − 4x`. -/
def wEll : SepWit := ⟨[c (-4)], [0, c 2]⟩
#guard checkSep Cell2 wEll = some (c 4 * pX ^ 3 - c 4 * pX)
#guard match Risch.AlgC.M3.integrateM3 inpEll with | .notElementary => true | _ => false
-- gaps of `(4x³ − 4x)·x`: `(−∞, −1), (−1, 0), (0, 1), (1, ∞)`
#guard (ac4Gaps inpEll wEll).map (·.2.map Gap.sample) = some [-2, -1/2, 1/2, 2]

/-- `y³ = x + 1`, `∫ x·y dx` (genus 0; `integrateMC0` answers `integral`). -/
def Ccub : Curve := ⟨3, [-pX - 1, 0, 0]⟩
def inpCub : AlgInput := ⟨Ccub, [0, pX], 1⟩
/-- Its witness: `−3·f + y·f_y = 3x + 3`. -/
def wCub : SepWit := ⟨[c (-3)], [0, 1]⟩
#guard checkSep Ccub wCub = some (c 3 * pX + c 3)
#guard match Risch.GC.C6c.integrateMC0 inpCub with | .integral _ => true | _ => false
-- `3x + 3` has its root `−1` in the open cell `(−2, 2)`: samples `−3 < −1 < 3`
#guard (ac4Gaps inpCub wCub).map (·.2.map Gap.sample) = some [-3, 3]

-- `C5` with its own `den`: one gap, `ℝ` (`D5 > 0` and `den = D5`)
#guard (ac4Gaps inpY5 w5).map (·.2) = some [⟨none, none⟩]

/-- **Path (AC4-M, milestone 4):** `C5` on its single gap `ℝ`, through `y = 1` at the sample `0`. -/
theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :
    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧
      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by
  have hs : (((⟨none, none⟩ : Gap).sample : ℚ) : ℝ) = 0 := by simp [Gap.sample]
  have hc : (fibreC inpY5.C ((((⟨none, none⟩ : Gap).sample : ℚ) : ℝ) : ℂ)).IsRoot 1 := by rw [hs]; exact root0
  obtain ⟨Y, hY, hY0, F, hF, -⟩ := interval_gap_M4 (inp := inpY5) rfl a h4 hw hg hc
  rw [set_nn] at hY hF
  exact ⟨Y, hY, by rw [← hs]; exact hY0, F, fun t => hF t (Set.mem_univ t)⟩

/-- **Path (AC4-N):** `y/x` on `y² = x³ − x` is not elementary on any computed gap, along any branch there. -/
theorem path_ell_gap (h3 : Risch.AlgC.M3.integrateM3 inpEll = .notElementary) {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inpEll wEll = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ}
    (hY : BranchAlong inpEll.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inpEll Y z :=
  notElementary_gap_runs (Or.inl h3) hw hg hY

/-- **Path (AC4-M, `integrateMC0`):** `x·y` on `y³ = x + 1`, on each gap through each root at its sample. -/
theorem path_cub_gap (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℂ}
    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot r) :
    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = r ∧
      ∃ F : ℝ → ℂ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t) t := by
  obtain ⟨Y, hY, hYs, F, hF, -⟩ := interval_gap_MC0 (inp := inpCub) rfl a h0 hw hg hr
  exact ⟨Y, hY, hYs, F, hF⟩


/-! ### Part 2 (ADR 0068 §17.6): the real form -/

-- the draft's sanity checks (`TestsAC4b.lean`), from the pins
example (v : AElt) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) :
    realAlgFn ⟨v, []⟩ Y θ t = (evalFn 0 v Y t).re := realAlgFn_nil v Y θ t
example (v : AElt) : realJumpLattice ⟨v, []⟩ = ⊥ := realJumpLattice_nil v

/-- **Path (AC4-RM, milestone 4):** `C5` on its gap `ℝ`, through the real root `y = 1` at the sample `0`: a real
branch on `ℝ`, the integrand real there, and a real antiderivative on all of `ℝ` agreeing with the real form up to
real jumps. -/
theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :
    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧ (∀ t : ℝ, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t).re t ∧ (gFn inpY5 Y t).im = 0 := by
  have hs : (((⟨none, none⟩ : Gap).sample : ℚ) : ℝ) = 0 := by simp [Gap.sample]
  have hc : (fibreC inpY5.C ((((⟨none, none⟩ : Gap).sample : ℚ) : ℝ) : ℂ)).IsRoot ((1 : ℝ) : ℂ) := by
    rw [hs]; simpa using root0
  obtain ⟨Y, hY, hYs, hre, F, hF, -⟩ := real_interval_gap_runs (inp := inpY5) rfl a (Or.inr (Or.inl h4)) hw hg hc
  rw [set_nn] at hY hre hF
  exact ⟨Y, hY, by rw [← hs]; simpa using hYs, fun t => hre t (Set.mem_univ t), F, fun t => hF t (Set.mem_univ t)⟩

/-- **Path (AC4-RM, `integrateMC0`):** `x·y` on `y³ = x + 1`: on each gap, through each real root at its sample, a
real branch with the real reading. -/
theorem path_cub_real (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℝ}
    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot (r : ℂ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t).re t ∧ (gFn inpCub Y t).im = 0 := by
  obtain ⟨Y, hY, -, hre, F, hF, -⟩ := real_interval_gap_runs (inp := inpCub) rfl a (Or.inr (Or.inr h0)) hw hg hr
  exact ⟨Y, hY, hre, F, hF⟩

end Risch.Analytic.AC4.Tests

#print axioms Risch.Analytic.AC4.checkSep_sound
#print axioms Risch.Analytic.AC4.gaps_spec
#print axioms Risch.Analytic.AC4.interval_gap
#print axioms Risch.Analytic.AC4.logs_exist_gap
#print axioms Risch.Analytic.AC4.notElementary_gap
#print axioms Risch.Analytic.AC4.interval_gap_M3
#print axioms Risch.Analytic.AC4.interval_gap_M4
#print axioms Risch.Analytic.AC4.interval_gap_MC0
#print axioms Risch.Analytic.AC4.notElementary_gap_runs
#print axioms Risch.Analytic.AC4.branchAlong_real
#print axioms Risch.Analytic.AC4.real_branch_exists
#print axioms Risch.Analytic.AC4.positive_root_along
#print axioms Risch.Analytic.AC4.Tests.path_C5_gap
#print axioms Risch.Analytic.AC4.Tests.path_ell_gap
#print axioms Risch.Analytic.AC4.Tests.path_cub_gap
#print axioms Risch.Analytic.AC4.realAlgFn_eq_re
#print axioms Risch.Analytic.AC4.re_mem_realJumpLattice
#print axioms Risch.Analytic.AC4.contArg_of_contLog
#print axioms Risch.Analytic.AC4.real_interval_gap
#print axioms Risch.Analytic.AC4.args_exist_gap
#print axioms Risch.Analytic.AC4.real_interval_gap_runs
#print axioms Risch.Analytic.AC4.Tests.path_C5_real
#print axioms Risch.Analytic.AC4.Tests.path_cub_real
