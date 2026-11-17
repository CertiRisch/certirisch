import Risch.Analytic.Gaussian

/-! # ADR 0037 A1: D2's sanity tests (Appendix C.2) and the axiom audit of A1's declarations

The proved sanity tests themselves (H-1 `X_not_elemOver_bot`; M-2 `elem_exp_exp`, `elem_log_one`,
`elem_sqrt`; `elemOver_top`) are in `Risch/Analytic/Elementary.lean`, as in the signed-off draft.
NV1's instantiation by the kernel-proved `gaussian_risch` is in `Test/Kernel/ExitExamples.lean`. -/

namespace Risch.Analytic.TestsA1

open Risch.Analytic
open scoped Differential

/-- `z` is an elementary germ (no generators). -/
example (z₀ : ℂ) : IsElementaryGerm z₀ (X z₀) :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem (⟨X z₀, X_mem_ratZ z₀⟩ : ↥(ratZ z₀))⟩

/-- `z` is elementary over `ℂ(z)` but not over `ℂ` (H-1). -/
example : IsElementaryGerm 0 (X 0) ∧ ¬ ElemOver 0 ⊥ (X 0) :=
  ⟨⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem (⟨X 0, X_mem_ratZ 0⟩ : ↥(ratZ 0))⟩,
    X_not_elemOver_bot 0⟩

example (z₀ : ℂ) : IsElementaryGerm z₀ (expExpG z₀) := elem_exp_exp z₀
example : IsElementaryGerm 1 logG := elem_log_one
example : IsElementaryGerm 0 (mk 0 sqrtF sqrtF_analytic.meromorphicAt) := elem_sqrt

end Risch.Analytic.TestsA1

#print axioms Risch.Analytic.X_not_elemOver_bot
#print axioms Risch.Analytic.elem_exp_exp
#print axioms Risch.Analytic.elem_log_one
#print axioms Risch.Analytic.elem_sqrt
#print axioms Risch.Analytic.deriv_mem_adjoin_of_isAlgebraic
#print axioms Risch.Analytic.hasElemAny_of_elemOver
#print axioms Risch.Analytic.elemOver_closed
#print axioms Risch.Analytic.elemOver_mono
#print axioms Risch.Analytic.ratZ_le_of_deriv_one
#print axioms Risch.Analytic.risch_notElementary_germ_of_realization
#print axioms Risch.Analytic.risch_notElementary_germ
#print axioms Risch.Analytic.exists_primitive_germ
#print axioms Risch.Analytic.gaussian_germ_realization
#print axioms Risch.Analytic.gaussian_germ_not_elementary
