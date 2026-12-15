import Risch.Analytic.BranchPlane

/-!
# ADR 0067, stage A8-B′: tests

`Ccub` = `y³ − 3y + x` (`Δ = 27(4 − x²)`): `fibreC_Ccub`, separable fibres on `(−2, 2)` (`Ccub_sep`, non-vacuity of J's
hypothesis), the control `Ccub_not_sep` at `x = 2`, and the path test `path_along` (A8-B′-J on `(−2, 2)` through the
root `0` of `f(0, ·)`). `Cfer` = `x³ + y³ = 1`, a class-P curve (`#guard classPB`), with A8-B′-R at `0`
(`path_realization`) and A8-B′-Pn there (`path_three_branches`). Controls: `no_branch_simple` (A8-B′-P without the
simple-root hypothesis is false: `y² = x` at `0`).
-/

namespace Risch.Analytic.A8.TestsBp

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC
open Polynomial hiding X

local notation "Xp" => Polynomial.X

/-- `y³ − 3y + x`. -/
def Ccub : Curve := ⟨3, [ofList [0, 1], ofList [-3], 0]⟩

def inpCub : AlgInput := ⟨Ccub, [1], 1⟩

theorem fibreC_Ccub (z : ℂ) : fibreC Ccub z = Xp ^ 3 - 3 * Xp + C z := by
  refine Polynomial.funext fun y => ?_
  rw [eval_fibreC]
  simp [Ccub, polyFn, toPoly_ofList, Finset.sum_range_succ]
  ring

theorem Ccub_sep {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) : (fibreC Ccub t).Separable := by
  rw [fibreC_Ccub]
  have hE : ((t : ℂ) ^ 2 - 4) ≠ 0 := by
    rw [Set.mem_Ioo] at ht
    have : (t ^ 2 - 4 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  refine ⟨C ((t ^ 2 - 4 : ℂ)⁻¹) * (2 * Xp + C (t : ℂ)),
    C ((3 * ((t : ℂ) ^ 2 - 4))⁻¹) * (4 - 2 * Xp ^ 2 - C (t : ℂ) * Xp), ?_⟩
  refine Polynomial.funext fun y => ?_
  simp
  field_simp
  ring

/-- Control: at `x = 2` the fibre `y³ − 3y + 2 = (y − 1)²(y + 2)` is not separable. -/
theorem Ccub_not_sep : ¬ (fibreC Ccub 2).Separable := by
  intro h
  have hsq := h.squarefree
  have hdvd : (Xp - C 1) * (Xp - C 1) ∣ fibreC Ccub 2 :=
    ⟨Xp + C 2, by rw [fibreC_Ccub]; simp only [map_one, map_ofNat]; ring⟩
  exact Polynomial.not_isUnit_X_sub_C 1 (hsq _ hdvd)

/-- **Path (A8-B′-J).** On `(−2, 2)`, the branch of `y³ − 3y + x` through `y = 0` at `x = 0` continues. -/
theorem path_along : ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (Set.Ioo (-2) 2) Y ∧ Y (0 : ℝ) = 0 :=
  branch_along inpCub rfl (Set.Ioo (-2) 2) isOpen_Ioo isPreconnected_Ioo (fun t ht => Ccub_sep ht)
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-2) 2) (by show (fibreC Ccub ((0 : ℝ) : ℂ)).eval 0 = 0; rw [fibreC_Ccub]; simp)

/-- `x³ + y³ = 1`: class P. -/
def Cfer : Curve := ⟨3, [ofList [-1, 0, 0, 1], 0, 0]⟩

def inpFer : AlgInput := ⟨Cfer, [1], 1⟩

#guard Risch.AlgC.M4.classPB inpFer.C && inpFer.den != 0

theorem fibreC_Cfer (z : ℂ) : fibreC Cfer z = Xp ^ 3 + C (z ^ 3 - 1) := by
  refine Polynomial.funext fun y => ?_
  rw [eval_fibreC]
  simp [Cfer, polyFn, toPoly_ofList, Finset.sum_range_succ]
  ring

theorem Cfer_sep0 : (fibreC Cfer 0).Separable := by
  rw [fibreC_Cfer]
  refine ⟨-1, C (1 / 3) * Xp, ?_⟩
  refine Polynomial.funext fun y => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_neg, eval_one, derivative_add, derivative_X_pow,
    derivative_C]
  norm_num
  ring

/-- **Path (A8-B′-R).** The class-P input `inpFer` (milestone 4's scope's class, `#guard` above) has a realization at
`0`. -/
theorem path_realization :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inpFer ℂ L) :=
  realization_of_separable 0 inpFer rfl Cfer_sep0

/-- **Path (A8-B′-Pn).** Three branches of `x³ + y³ = 1` at `0`, and no others. -/
theorem path_three_branches :
    ∃ Ys : Fin 3 → M (0 : ℂ), Function.Injective Ys ∧ (∀ i, CurveBranch (0 : ℂ) inpFer (Ys i)) ∧
      ∀ W : M (0 : ℂ), CurveBranch (0 : ℂ) inpFer W → ∃ i, W = Ys i :=
  branches_of_separable 0 inpFer rfl Cfer_sep0

/-- **Control on A8-B′-P's simple-root hypothesis.** Without it the statement is false: `y² = x` at `0`, `c = 0`. -/
theorem no_branch_simple : ¬ ∀ (z₀ : ℂ) (inp : AlgInput) (c : ℂ), (fibreC inp.C z₀).IsRoot c →
    ∃ Y : ℂ → ℂ, ∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧ CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) := by
  intro h
  have hroot : (fibreC Csq 0).IsRoot 0 := by
    rw [IsRoot, eval_fibreC]; simp [Csq, Finset.sum_range_succ, polyFn, toPoly_ofList]
  obtain ⟨Y, hY, -, hb⟩ := h 0 ⟨Csq, [1], 1⟩ 0 hroot
  exact no_branch_sq ⟨Csq, [1], 1⟩ rfl _ hb

/-- **Control on A8-B′-J's separability hypothesis.** Without it the statement is false: `y² = x` on `(−1, 1)` through
`y = 1/2` at `x = 1/4` would give a branch at `0`. -/
theorem no_along_sq : ¬ ∀ (inp : AlgInput) (J : Set ℝ), IsOpen J → IsPreconnected J → ∀ {t₀ : ℝ}, t₀ ∈ J →
    ∀ {c : ℂ}, (fibreC inp.C t₀).IsRoot c → ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c := by
  intro h
  have hroot : (fibreC Csq ((1 / 4 : ℝ) : ℂ)).IsRoot (1 / 2) := by
    rw [IsRoot, eval_fibreC]
    simp [Csq, Finset.sum_range_succ, polyFn, toPoly_ofList]
    norm_num
  obtain ⟨Y, hY, -⟩ := h ⟨Csq, [1], 1⟩ (Set.Ioo (-1) 1) isOpen_Ioo isPreconnected_Ioo
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (-1) 1) hroot
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have := curveBranch_of_along (inp := ⟨Csq, [1], 1⟩) hY h0
  exact no_branch_sq ⟨Csq, [1], 1⟩ rfl _ (by simpa using this)

end Risch.Analytic.A8.TestsBp

#print axioms Risch.Analytic.A8.branch_of_simple_root
#print axioms Risch.Analytic.A8.branches_of_separable
#print axioms Risch.Analytic.A8.realization_of_separable
#print axioms Risch.Analytic.A8.branch_along
#print axioms Risch.Analytic.A8.curveBranch_of_along
#print axioms Risch.Analytic.A8.TestsBp.path_along
#print axioms Risch.Analytic.A8.TestsBp.path_realization
#print axioms Risch.Analytic.A8.TestsBp.path_three_branches
#print axioms Risch.Analytic.A8.TestsBp.no_branch_simple
#print axioms Risch.Analytic.A8.TestsBp.no_along_sq
