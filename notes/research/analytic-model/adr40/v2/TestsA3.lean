
/-! # ADR 0040 draft v2: tests (compiled appended to `DraftA3.lean`) -/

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
