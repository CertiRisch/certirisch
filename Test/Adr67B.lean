import Risch.Analytic.BranchSuper

/-!
# ADR 0067, stage A8-B: tests

A8-B's hypothesis is satisfiable (`C3_branch_exists`) and needed (`hyp_needed`, `y² = x` at `0`); `n` distinct
branches (`two_branches`); a control on `ωⁿ = 1` (`I_mul_not_branch`); and A8-B-NV on milestone 1's input
(`inpN_realization`, with `superM1 C3` pinned by `#guard`).
-/

namespace Risch.Analytic.A8.TestsB

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC
open scoped Differential

theorem toPoly_neg' (q : PQ) : CompPoly.CPolynomial.toPoly (-q) = -CompPoly.CPolynomial.toPoly q := by
  rw [← CompPoly.CPolynomial.ringEquiv_apply, map_neg, CompPoly.CPolynomial.ringEquiv_apply]

/-- `C3` is superelliptic: `y² = 1 + x³`. -/
theorem superF_C3 : Risch.G5.superF C3 = some (-(ofList [-1, 0, 0, -1])) := rfl

theorem polyFn_C3 (z : ℂ) : polyFn (-(ofList [-1, 0, 0, -1])) z = 1 + z ^ 3 := by
  rw [polyFn, toPoly_neg', toPoly_ofList]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ]
  simp
  ring

/-- A8-B's hypothesis is satisfiable: `T(0) = 1 ≠ 0` on `C3`, so a branch exists (honest input). -/
theorem C3_branch_exists : ∃ Y : M (0 : ℂ), CurveBranch (0 : ℂ) inpN Y :=
  superF_branch (0 : ℂ) superF_C3 (by rw [polyFn_C3]; norm_num)

/-- `Csq` (`y² = x`) is superelliptic with `T(0) = 0`. -/
theorem superF_Csq : Risch.G5.superF Csq = some (-(ofList [0, -1])) := rfl

theorem polyFn_Csq (z : ℂ) : polyFn (-(ofList [0, -1])) z = z := by
  rw [polyFn, toPoly_neg', toPoly_ofList]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ]
  simp

/-- **Degenerate (`T(z₀) = 0`): A8-B's hypothesis is needed.** Without `T(z₀) ≠ 0` the statement is false
(`y² = x` at `0`, `no_branch_sq`). -/
theorem hyp_needed : ¬ ∀ (inp : AlgInput) (T : PQ) (z₀ : ℂ), Risch.G5.superF inp.C = some T →
    ∃ Y : M z₀, CurveBranch z₀ inp Y := by
  intro h
  obtain ⟨Y, hY⟩ := h ⟨Csq, [1], 1⟩ _ (0 : ℂ) superF_Csq
  exact no_branch_sq ⟨Csq, [1], 1⟩ rfl Y hY

/-- `n` distinct branches (`n = 2`): `Y3` and `−Y3` are branches, and differ. -/
theorem two_branches : CurveBranch (0 : ℂ) inpN Y3 ∧ CurveBranch (0 : ℂ) inpN (-Y3) ∧ Y3 ≠ -Y3 := by
  have hY := Y3_branch inpN rfl
  have hT0 : polyFn (-(ofList [-1, 0, 0, -1])) (0 : ℂ) ≠ 0 := by rw [polyFn_C3]; norm_num
  obtain ⟨hY0, hiff⟩ := superF_branches (0 : ℂ) superF_C3 hT0 hY (-Y3)
  refine ⟨hY, hiff.2 ⟨-1, by norm_num [show inpN.C.n = 2 from rfl], by simp⟩, fun h => hY0 ?_⟩
  have : (2 : M (0 : ℂ)) * Y3 = 0 := by rw [two_mul]; nth_rewrite 2 [h]; exact add_neg_cancel Y3
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- **Control on A8-B-all's `ωⁿ = 1`.** `i·Y3` is not a branch of `y² = 1 + x³` (`i² = −1`). -/
theorem I_mul_not_branch : ¬ CurveBranch (0 : ℂ) inpN (algebraMap ℂ (M (0 : ℂ)) Complex.I * Y3) := by
  have hY := Y3_branch inpN rfl
  have hT0 : polyFn (-(ofList [-1, 0, 0, -1])) (0 : ℂ) ≠ 0 := by rw [polyFn_C3]; norm_num
  obtain ⟨hY0, hiff⟩ := superF_branches (0 : ℂ) superF_C3 hT0 hY _
  rw [hiff]
  rintro ⟨ω, hω, h⟩
  have h2 : algebraMap ℂ (M (0 : ℂ)) Complex.I = algebraMap ℂ (M (0 : ℂ)) ω :=
    mul_right_cancel₀ hY0 h
  have h3 := (algebraMap ℂ (M (0 : ℂ))).injective h2
  rw [← h3, show inpN.C.n = 2 from rfl, Complex.I_sq] at hω
  norm_num at hω

/-- **Non-vacuity on the scopes (path).** `inpN` is in milestone 1's scope's curve class (`superM1`, `#guard` in
`Test/Adr67.lean`), so A8-B-NV gives it a realization, at a point found from `T ≠ 0` alone. -/
theorem inpN_realization (h : Risch.AlgC.M1.superM1 inpN.C = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inpN ℂ L) :=
  realization_superM1 inpN h

#guard Risch.AlgC.M1.superM1 C3
#guard Risch.AlgC.M3.kumIn C3

end Risch.Analytic.A8.TestsB

#print axioms Risch.Analytic.A8.superF_branch
#print axioms Risch.Analytic.A8.superF_branches
#print axioms Risch.Analytic.A8.realization_superM1
#print axioms Risch.Analytic.A8.realization_S3
#print axioms Risch.Analytic.A8.TestsB.hyp_needed
#print axioms Risch.Analytic.A8.TestsB.two_branches
#print axioms Risch.Analytic.A8.TestsB.I_mul_not_branch
