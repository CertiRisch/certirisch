/-! ADR 0040's mutation-spec test body (harness rule 10): `Test/Adr40.lean` and the NV-E section of
`Test/Kernel/ExitExamples.lean`, verbatim, without their `import` lines. -/

/-! # ADR 0040 A3a: sanity tests of D-C1 to D-C4 (Appendix A's `TestsA3.lean`) and the axiom audit

As signed off (ADR 0040 draft v3, `TestsA3.lean`), against `Risch/Analytic/Complex.lean`. The
sanity lemmas used by the library itself (`σC_ι`, `cval_eEll`, `eEll_hlog`, `eEll_hnz`,
`eEll_toTrig`, `real_mem`, `iqx_mem`, `piI_not_mem`, `twoPiI_not_mem`, `neg_not_mem_Pc`,
`mk_eq_of_real`) are in that file. `eEll_eq_eK205` ties `eEll` to `Test/RouteNorm03.lean`'s entry
205 through a verbatim copy, which `scripts/test_adr40_statements.py` checks line by line (L-3). -/

namespace Risch.Analytic.TestsA3

open Risch.Analytic Risch.Build Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Sanity: the domain hosts `e^{ix}` at every real point, including `r = π` -/

theorem σI_ι (r : ℝ) : σI r ι = algebraMap ℂ (M (r : ℂ)) Complex.I := by
  simp [σI, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]

/-- `i·X` in the domain at `r`, as a germ. -/
theorem iX_mem (r : ℝ) : algebraMap ℂ (M (r : ℂ)) Complex.I * X (r : ℂ) ∈ Cset r := by
  have h := iqx_mem (r := r) 1 0
  have e : algebraMap ℂ (M (r : ℂ)) Complex.I * X (r : ℂ) =
      mk (r : ℂ) (fun z => Complex.I * z) (analyticAt_const.mul analyticAt_id).meromorphicAt := rfl
  rw [e]
  convert h using 1
  rw [mk_eq_mk]; exact Eventually.of_forall fun z => by simp

/-- **Honest control (the lead's first task):** `e^{ix}` is defined in `cS π` at `X π`. In ADR
0008's documented complex model (`A` = germs with a real value at the point) it is not: `iπ` is
not real. -/
theorem exp_ix_defined_at_pi :
    (ExprK.exp (.mul (.cst ι) .x) : ExprK QI).Defined (σI Real.pi) (cS Real.pi) (X (Real.pi : ℂ)) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  change σI Real.pi ι * X (Real.pi : ℂ) ∈ Cset Real.pi
  rw [σI_ι]
  exact iX_mem Real.pi

/-- **Honest control:** a real germ is in the domain (the real structure embeds). -/
theorem cos_mem (r : ℝ) : mk (r : ℂ) Complex.cos Complex.analyticAt_cos.meromorphicAt ∈ Cset r :=
  real_mem Complex.analyticAt_cos (Eventually.of_forall fun t => by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_im _)

/-- **Honest control (M-3, real slope):** `e^{iπx}` is in the domain at every real point
(`q = π ∉ ℚ`; v1's D-C1 excluded it). -/
theorem iPiX_mem (r : ℝ) :
    mk (r : ℂ) (fun z => Complex.I * (Real.pi * z))
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).meromorphicAt ∈ Cset r :=
  ⟨_, analyticAt_const.mul (analyticAt_const.mul analyticAt_id), fun t => Real.pi * t + ((0 : ℚ) : ℝ),
    ImAdm.affine Real.pi 0, Eventually.of_forall fun t => by simp, rfl⟩

/-- **Honest control (M-3, non-affine):** `e^{ix²}` (Fresnel) is in the domain at every real point
(`Im = t²`, real-analytic on `ℝ`, `0` at `0`). -/
theorem iX2_mem (r : ℝ) :
    mk (r : ℂ) (fun z => Complex.I * z ^ 2)
      (analyticAt_const.mul (analyticAt_id.pow 2)).meromorphicAt ∈ Cset r :=
  ⟨_, analyticAt_const.mul (analyticAt_id.pow 2), fun t => t ^ 2,
    ⟨analyticOnNhd_id.pow 2, 0, by simp⟩, Eventually.of_forall fun t => by simp; norm_cast, rfl⟩

/-- **Honest control (re-review L-2, the anchor on `[0, r]`):** `i/(x − 5)` is in the domain at
every real `r < 5` (its imaginary part `1/(t − 5)` is analytic on `[0, r]`, rational at `0`; v2's
anchor on all of `ℝ` excluded it at every `r`). -/
theorem iInv5_ne {r : ℝ} (hr : r < 5) : (r : ℂ) - 5 ≠ 0 :=
  sub_ne_zero.mpr fun h => by have := congrArg Complex.re h; simp at this; linarith

theorem iInv5_mem {r : ℝ} (hr : r < 5) :
    mk (r : ℂ) (fun z => Complex.I / (z - 5))
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (iInv5_ne hr)).meromorphicAt
      ∈ Cset r := by
  have hu : ImAdm r (fun t => (t - 5)⁻¹) := by
    refine ⟨fun t ht => ?_, (-1/5 : ℚ), by norm_num⟩
    have : t - 5 ≠ 0 := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨-, h⟩ | ⟨-, h⟩ <;> intro h' <;> linarith
    exact (analyticAt_id.sub analyticAt_const).inv this
  refine ⟨fun z => Complex.I / (z - 5),
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (iInv5_ne hr),
    fun t => (t - 5)⁻¹, hu, Eventually.of_forall fun t => ?_, rfl⟩
  show (Complex.I / ((t : ℂ) - 5)).im = (t - 5)⁻¹
  have : (t : ℂ) - 5 = ((t - 5 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.div_ofReal_im]
  simp [div_eq_mul_inv]

/-- The brief's instance: `i/(x − 5)` at `r = 0`. -/
example : mk ((0 : ℝ) : ℂ) (fun z => Complex.I / (z - 5))
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (iInv5_ne (by norm_num : (0 : ℝ) < 5))).meromorphicAt ∈ Cset 0 :=
  iInv5_mem (by norm_num)

/-! ## D-C4 sanity (re-review M-1(a)) -/

/-- The sanity tests of `σC` and `cval` are in `Risch/Analytic/Complex.lean`, where `eEll_defined_eval` and NV-T use
them: `σC_ι` (`σC ι = I`), `cval_eEll` (`cval eEll = ellF`), and `eEll_hlog`, `eEll_hnz`
(`eEll` meets A3-D's hypotheses at every real `r`). -/
example : σC ι = Complex.I := σC_ι

-- **M-1(b).** `toTrig` accepts `eEll` (interpreted; `eEll_toTrig` is the kernel proof).
#guard (toTrig eEll).isSome

/-! ## Negative controls -/

/-- **Negative control 4 (H-1):** entry 192's radicand `−1 − cos² z` has no logarithm in `cS r`
at any real `r`. -/
theorem negRad_not_mem_Pc (r : ℝ) :
    mk (r : ℂ) (fun z => -1 - Complex.cos z ^ 2)
      (analyticAt_const.sub (Complex.analyticAt_cos.pow 2)).meromorphicAt ∉ Pc r := by
  refine neg_not_mem_Pc (analyticAt_const.sub (Complex.analyticAt_cos.pow 2)) (Eventually.of_forall fun t => ?_) ?_
  · simp only [Pi.sub_apply, Pi.pow_apply]; rw [← Complex.ofReal_cos]; norm_cast
  · simp only [Pi.sub_apply, Pi.pow_apply]; rw [← Complex.ofReal_cos]; norm_cast
    have : ((Int.negSucc 0 : ℤ) : ℝ) = -1 := by norm_num
    nlinarith [sq_nonneg (Real.cos r)]

/-- **Negative control 1:** `iπ` is not in the domain (so `log(−1)` stays undefined, as ADR 0008's
`neg_one_not_mem_P` requires). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := piI_not_mem

/-- **Negative control 2:** `2πi` is not in the domain (else `E 0 = E(2πi)` and `Lg_E` fails). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := twoPiI_not_mem

/-- **Negative control 3 (degenerate base, as A1):** T7's conclusion is false over the whole germ
field: every analytic germ, `ellF`'s included, has an antiderivative there (C1). -/
example (r : ℝ) : ∃ g : M (r : ℂ), g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  exists_primitive_germ _ (ellF_analytic r)

/-! ## L-1: `eEll` is `Test/RouteNorm03.lean`'s entry-205 `eK` (helpers and text copied verbatim
from that file, lines 116–119 and 213) -/

abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def eK205 : EK := (.exp (.mul (qK (-1/2)) (.log (.add (qK (1)) (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2))))))

theorem eEll_eq_eK205 : eEll = eK205 := rfl

end Risch.Analytic.TestsA3

#print axioms Risch.Analytic.cS
#print axioms Risch.Analytic.Ec_injOn
#print axioms Risch.Analytic.ran_notElementary_germ
#print axioms Risch.Analytic.integrateExpr_notElementary_germ
#print axioms Risch.Analytic.TestsA3.exp_ix_defined_at_pi
#print axioms Risch.Analytic.neg_not_mem_Pc
#print axioms Risch.Analytic.TestsA3.negRad_not_mem_Pc
#print axioms Risch.Analytic.TestsA3.iX2_mem
#print axioms Risch.Analytic.mk_eq_of_real
#print axioms Risch.Analytic.TestsA3.iInv5_mem
#print axioms Risch.Analytic.σC_ι
#print axioms Risch.Analytic.cval_eEll
#print axioms Risch.Analytic.eEll_toTrig
#print axioms Risch.Analytic.eEll_hlog
#print axioms Risch.Analytic.eEll_hnz
#print axioms Risch.Analytic.toTrig_defined
#print axioms Risch.Analytic.eEll_defined_eval
#print axioms Risch.Analytic.routeTrig3_notElementary_germ
#print axioms Risch.Analytic.routeTrig3_notElementary_real
#print axioms Risch.Analytic.ell_germ_not_elementary
#print axioms Risch.Analytic.cbridge
#print axioms Risch.Analytic.integrateExpr_notElementary_real
#print axioms Risch.Analytic.eEll_hmod
#print axioms Risch.Analytic.eEll_no_flip

/-! ## ADR 0040 A3: NV-E (signed off as draft v3's `KernelA3.lean`) -/

namespace Risch.Analytic.KernelA3

open Risch.Analytic Risch.Build
open scoped Differential
open Filter Topology

/-- `exp(−x²)`. -/
def eG : Expr := .exp (.neg (.zpow .x 2))

def isNE {e : Expr} : ExprResult e → Bool
  | .ran _ _ _ .notElementary => true
  | _ => false

theorem exists_of_isNE {e : Expr} (h : isNE (integrateExpr e) = true) :
    ∃ c o h, integrateExpr e = .ran c o h .notElementary := by
  revert h
  generalize integrateExpr e = r
  rcases r with ⟨c, o, h, r⟩ | _ | _ <;> simp [isNE]
  cases r <;> simp_all

-- **Item 2 (L-5), `e = 0`:** `integrateExpr` does not answer `notElementary` on `0`.
#guard isNE (integrateExpr (.rat 0)) == false

/-- `integrateExpr` answers `notElementary` on `exp(−x²)` (kernel). -/
theorem gauss_isNE : isNE (integrateExpr eG) = true := by decide +kernel

/-- **NV-E.** At **every** real `r`, `t ↦ e^{−t²}` near `r` is the restriction of a function `F`
analytic at `r`, and no elementary germ at `r` is an antiderivative of `F`: A3-H on a run. -/
theorem gauss_real_not_elementary (r : ℝ) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r),
      (∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨c, o, h, hr⟩ := exists_of_isNE gauss_isNE
  refine integrateExpr_notElementary_real eG c o h hr r ?_
  intro c hc
  simp [eG, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
  subst hc
  trivial

end Risch.Analytic.KernelA3
