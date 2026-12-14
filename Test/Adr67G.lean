
import Risch.Analytic.BranchGerm

/-!
# ADR 0067, stage A8-G: tests

The integrand's germ on `∫ dx/y` at `Y3` is `Y3/(1 + z³)`; D-GH has teeth (the wrong answer `∫ dx/y = 0`
fails it); path tests for milestone 1 (`notElementary` on `inpN`, `integral` on `inpI`, each with the
answer pinned by `#guard` in `Test/Adr67.lean` as a stand-in) and milestones 2–4 on `inpN`.
-/

namespace Risch.Analytic.A8.TestsG

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.AlgC.M2 Risch.GC
open scoped Differential

theorem one_add_X3_ne : (1 : M (0 : ℂ)) + X 0 ^ 3 ≠ 0 := by
  have h1 : (1 : M (0 : ℂ)) + X 0 ^ 3 = mk (0 : ℂ) (fun z => 1 + z ^ 3) (by fun_prop) := by
    rw [X, mk_pow]; rfl
  rw [h1]
  exact mk_ne_zero (0 : ℂ) (by fun_prop) (by simp)

theorem Y3_ne : Y3 ≠ 0 := by
  intro h
  have h2 := Y3_branch inpN rfl
  rw [CurveBranch, show inpN.C = C3 from rfl, curveEval_C3, h, zero_pow two_ne_zero, zero_sub,
    neg_eq_zero] at h2
  exact one_add_X3_ne h2

/-- **The integrand's germ on `∫ dx/y`** at the branch `Y3`: `Y3/(1 + z³)` (that is, `1/Y3`). -/
theorem gGerm_inpN : gGerm (Y3_branch inpN rfl) = Y3 / (1 + X 0 ^ 3) := by
  simp only [gGerm, AlgReal.gVal, AlgReal.vx, inpN, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, toPoly_ofList, Finset.sum_range_succ]
  simp [germReal, map_zero, map_one, Polynomial.eval₂_add, Polynomial.eval₂_X_pow]

theorem gGerm_inpN_ne : gGerm (Y3_branch inpN rfl) ≠ 0 := by
  rw [gGerm_inpN]
  exact div_ne_zero Y3_ne one_add_X3_ne

/-- **D-GH has teeth (control).** The wrong answer "`∫ dx/y = 0`" does not hold as germs at `Y3`. -/
theorem wrong_answer_fails :
    ¬ GermHolds (Y3_branch inpN rfl) (.integral ⟨⟨[], [1]⟩, []⟩ : AlgResult2 inpN) := by
  intro h
  have h0 := h (fun _ _ _ => 0) (by simp [AlgLogBranches])
  have hv : germOf (Y3_branch inpN rfl) 0 ⟨[], [1]⟩ = 0 := by
    simp [germOf, AlgReal.eval]
  simp only [algAntiGerm, hv, List.map_nil, List.sum_nil, add_zero, Derivation.map_zero] at h0
  exact gGerm_inpN_ne h0.symm

/-- **Path test (milestone 1, `notElementary`).** With milestone 1's answer on `∫ dx/y` (pinned by
`#guard` in `Test/Adr67.lean`; a stand-in), no elementary germ at `0` is an antiderivative of
`Y3/(1 + z³) = 1/√(1 + z³)`. -/
theorem path_M1_notElementary (h : Risch.AlgC.M1.integrateM1 inpN = .notElementary) :
    ¬ ∃ G : M (0 : ℂ), IsElementaryGerm (0 : ℂ) G ∧ G′ = Y3 / (1 + X 0 ^ 3) := by
  have hg := germ_M1 (Y3_branch inpN rfl)
  rw [h] at hg
  rw [← gGerm_inpN]
  exact hg

/-- **Path test (milestone 1, `integral`).** With milestone 1's answer on `inpI` an `integral`
(pinned by `#guard`; a stand-in), its antiderivative germ at `Y3` has the integrand's germ as
derivative, for every choice of local logarithms. -/
theorem path_M1_integral (a : AlgAntider) (h : Risch.AlgC.M1.integrateM1 inpI = .integral a) :
    ∀ ℓ, AlgLogBranches (Y3_branch inpI rfl) ⟨a.v, [(a.μ, a.logs)]⟩ ℓ →
      (algAntiGerm (Y3_branch inpI rfl) ⟨a.v, [(a.μ, a.logs)]⟩ ℓ)′ = gGerm (Y3_branch inpI rfl) := by
  have hg := germ_M1 (Y3_branch inpI rfl)
  rw [h] at hg
  exact hg

/-- Milestones 2–4 on `C3`'s inputs: the reading holds for whatever they answer. -/
theorem path_M234 :
    GermHolds (Y3_branch inpN rfl) (integrateM2 inpN) ∧
    GermHolds (Y3_branch inpN rfl) (Risch.AlgC.M3.integrateM3 inpN) ∧
    GermHolds (Y3_branch inpN rfl) (Risch.AlgC.M4.P8.integrateM4 inpN) :=
  ⟨germ_M2 _, germ_M3 _, germ_M4 _⟩

end Risch.Analytic.A8.TestsG

#print axioms Risch.Analytic.A8.germ_holds
#print axioms Risch.Analytic.A8.integrateM1_mu
#print axioms Risch.Analytic.A8.germ_M1
#print axioms Risch.Analytic.A8.germ_M4
#print axioms Risch.Analytic.A8.TestsG.gGerm_inpN
#print axioms Risch.Analytic.A8.TestsG.wrong_answer_fails
#print axioms Risch.Analytic.A8.TestsG.path_M1_notElementary
#print axioms Risch.Analytic.A8.TestsG.path_M1_integral
