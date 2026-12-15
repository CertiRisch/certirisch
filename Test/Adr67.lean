
import Risch.Analytic.BranchReal

/-!
# ADR 0067, stage A8-R: sanity tests and path tests

D-Br (`CurveBranch`) is not vacuous: `0` is not a branch of `y² = x³ + 1` at `0`, and both square roots
are. The realization `germReal` reads `x` as `z` and `y` as the branch, and its `y` is not a constant.
The milestones' scopes contain `C3`'s inputs (`#guard`), and `sound_M1` at the concrete realization
says `1/Y3` has no elementary integral over `ℂ(z, Y3)`. Statements of the path tests are pinned by
`scripts/test_adr67_statements.py`.
-/

namespace Risch.Analytic.A8.Tests

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC
open scoped Differential

/-! ## D-Br is not vacuous -/

/-- `0` is not a branch of `y² = x³ + 1` at `0` (`0 − (1 + z³) ≠ 0`). -/
theorem zero_not_branch : ¬ CurveBranch (0 : ℂ) inpN 0 := by
  intro h
  rw [CurveBranch, show inpN.C = C3 from rfl, curveEval_C3, zero_pow two_ne_zero, zero_sub,
    neg_eq_zero] at h
  have h1 : (1 : M (0 : ℂ)) + X 0 ^ 3 = mk (0 : ℂ) (fun z => 1 + z ^ 3) (by fun_prop) := by
    rw [X, mk_pow]; rfl
  rw [h1] at h
  exact mk_ne_zero (0 : ℂ) (by fun_prop) (by simp) h

/-- `−Y3` is a branch too (both square roots): D-Br picks out a set, not one germ. -/
theorem neg_Y3_branch : CurveBranch (0 : ℂ) inpN (-Y3) := by
  have h := Y3_branch inpN rfl
  rw [CurveBranch, show inpN.C = C3 from rfl, curveEval_C3] at h ⊢
  rw [neg_sq]; exact h

/-- The realization reads `x` as `z` and `y` as the branch. -/
theorem germReal_xy :
    letI := branchDiff (0 : ℂ) (Y3_branch inpN rfl)
    ((germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).x : M (0 : ℂ)) = X 0 ∧
      ((germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).y : M (0 : ℂ)) = Y3 :=
  ⟨rfl, rfl⟩

/-- `y = Y3` is not a constant of the realization (`Y3′ ≠ 0`): the field is not `ℂ`. -/
theorem Y3_not_const : Y3′ ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := constants (0 : ℂ) Y3 h
  have h2 := Y3_branch inpN rfl
  rw [CurveBranch, show inpN.C = C3 from rfl, curveEval_C3, ← hc, sub_eq_zero] at h2
  have h3 := congrArg (fun a => a′) h2
  simp only [Derivation.leibniz_pow, const_deriv, map_add, Derivation.map_one_eq_zero,
    X_deriv, zero_add, smul_eq_mul, mul_one] at h3
  have h4 : (3 : M (0 : ℂ)) * X 0 ^ 2 = mk (0 : ℂ) (fun z => 3 * z ^ 2) (by fun_prop) := by
    rw [X, mk_pow]; rfl
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h3
  rw [h4] at h3
  have h5 := congrArg (fun a => a′) h3.symm
  have h6 : (mk (0 : ℂ) (fun z => 3 * z ^ 2) (by fun_prop))′ = mk (0 : ℂ) (fun z => 6 * z) (by fun_prop) := by
    rw [deriv_mk, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by
      have := ((hasDerivAt_pow 2 z).const_mul (3 : ℂ)).deriv
      simp only at this ⊢; rw [this]; push_cast; ring
  simp only [h6] at h5
  have h7 : (mk (0 : ℂ) (fun z => 6 * z) (by fun_prop))′ = 6 := by
    rw [deriv_mk, show (6 : M (0 : ℂ)) = mk (0 : ℂ) (fun _ => 6) (MeromorphicAt.const 6 0) from rfl, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by
      have := ((hasDerivAt_id z).const_mul (6 : ℂ)).deriv
      simp only [id] at this ⊢; rw [this, mul_one]
  have h8 := congrArg (fun a => a′) h5
  simp only [h7] at h8
  norm_num at h8

/-! ## The milestones' scopes contain `C3`'s inputs (R2 pins, compiled) -/

#guard Risch.AlgC.M1.superM1 C3
#guard (Risch.AlgC.M1.basePt C3).isSome
#guard Risch.AlgC.M3.kumIn C3
#guard match Risch.AlgC.M1.integrateM1 inpN with | .notElementary => true | _ => false
#guard match Risch.AlgC.M1.integrateM1 inpI with | .integral _ => true | _ => false

/-! ## The soundness instance has content -/

/-- With milestone 1's answer on `∫ dx/y` (`notElementary`, pinned by `#guard` above; a stand-in), the
concrete realization `ℂ(z, Y3)` has no elementary integral of `1/Y3` (`sound_M1`). -/
theorem inpN_not_elementary (h : Risch.AlgC.M1.integrateM1 inpN = .notElementary) :
    letI := branchDiff (0 : ℂ) (Y3_branch inpN rfl)
    ¬ HasElementaryIntegralAnyConstants (branchField (0 : ℂ) Y3)
      (germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).gVal := by
  have := sound_M1 inpN rfl
  rw [h] at this
  exact this

end Risch.Analytic.A8.Tests

#print axioms Risch.Analytic.A8.germReal
#print axioms Risch.Analytic.A8.deriv_branch_mem
#print axioms Risch.Analytic.A8.realization_exists
#print axioms Risch.Analytic.A8.sound_M1
#print axioms Risch.Analytic.A8.sound_M2
#print axioms Risch.Analytic.A8.sound_M3
#print axioms Risch.Analytic.A8.sound_M4
#print axioms Risch.Analytic.A8.no_branch_sq
#print axioms Risch.Analytic.A8.Tests.zero_not_branch
#print axioms Risch.Analytic.A8.Tests.Y3_not_const
#print axioms Risch.Analytic.A8.Tests.inpN_not_elementary
