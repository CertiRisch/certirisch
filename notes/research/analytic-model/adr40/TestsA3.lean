
/-! # ADR 0040 draft v1: tests (compiled appended to `DraftA3.lean`) -/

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

/-! ## Negative controls -/

/-- **Negative control 1:** `iπ` is not in the domain (so `log(−1)` stays undefined, as ADR 0008's
`neg_one_not_mem_P` requires). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := piI_not_mem

/-- **Negative control 2:** `2πi` is not in the domain (else `E 0 = E(2πi)` and `Lg_E` fails). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := twoPiI_not_mem

/-- **Negative control 3 (degenerate base, as A1):** T7's conclusion is false over the whole germ
field: every analytic germ, `ellF`'s included, has an antiderivative there (C1). -/
example (r : ℝ) : ∃ g : M (r : ℂ), g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  exists_primitive_germ _ (ellF_analytic r)

end Risch.Analytic.TestsA3

#print axioms Risch.Analytic.cS
#print axioms Risch.Analytic.Ec_injOn
#print axioms Risch.Analytic.ran_notElementary_germ
#print axioms Risch.Analytic.integrateExpr_notElementary_germ
#print axioms Risch.Analytic.TestsA3.exp_ix_defined_at_pi
