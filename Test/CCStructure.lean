import Risch

/-!
# CC_9_3_1: sanity tests for the signed-off statements (`Risch/Structure/CC/`; ADR 0007)

Each hypothesis-dropped variant below is **false**, with `algebraMap F (RatFunc F)` written
`RatFunc.C` (what CC-B's generic `algebraMap` specializes to at `F = ℚ`; written directly, `algebraMap ℚ`
would pick `algebraRat`, the known diamond), shown on `ℚ(x)` (CC-B's setting, which is also
CC-1 (log) at `K = ℚ`, `a = 1`); plus one honest input whose hypothesis holds (non-vacuity).
-/

namespace Risch.CC.Tests

open Polynomial
open scoped Differential

local instance zeroD : Differential ℚ := ⟨0⟩

local notation "Δ" => monomialDerivation (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C 1))

/-- The base derivation fixes nothing but constants: `D x = 1`, `D c = 0`. -/
lemma dX : Δ RatFunc.X = 1 := by
  rw [monomialDerivation_X]; simp

lemma dC (c : ℚ) : Δ (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap]
  rw [show c′ = 0 from rfl, map_zero]

lemma X_ne_const (c : ℚ) : (RatFunc.X : RatFunc ℚ) ≠ RatFunc.C c := by
  intro h
  have := congrArg (fun y => Δ y) h
  rw [dX, dC] at this
  exact one_ne_zero this

/-- **CC-B needs `hγ` (ℚ-independence).** `γ = (1, −1)`, `U = (x, x)`, `v = 0`. -/
theorem base_needs_hγ : ¬ ∀ (s : ℕ) (γ : Fin s → ℚ) (U : Fin s → RatFunc ℚ), (∀ k, U k ≠ 0) →
    ∀ v : RatFunc ℚ, (Δ v = ∑ k, RatFunc.C (γ k) * (Δ (U k) / U k)) →
    ∀ k, ∃ c : ℚ, c ≠ 0 ∧ U k = RatFunc.C c := by
  intro H
  obtain ⟨c, -, hc⟩ := H 2 ![1, -1] ![RatFunc.X, RatFunc.X]
    (fun k => by fin_cases k <;> exact RatFunc.X_ne_zero) 0
    (by simp [Fin.sum_univ_two]) 0
  exact X_ne_const c hc

/-- **CC-B (and CC-1) need `hU`.** `U = (0)`: `D0/0 = 0`, but `0` is not `λ` with `λ ≠ 0`. -/
theorem base_needs_hU : ¬ ∀ (s : ℕ) (γ : Fin s → ℚ), LinearIndependent ℚ γ →
    ∀ (U : Fin s → RatFunc ℚ) (v : RatFunc ℚ), (Δ v = ∑ k, RatFunc.C (γ k) * (Δ (U k) / U k)) →
    ∀ k, ∃ c : ℚ, c ≠ 0 ∧ U k = RatFunc.C c := by
  intro H
  obtain ⟨c, hc0, hc⟩ := H 1 ![1] (linearIndependent_unique_iff.mpr (by simp)) ![0] 0
    (by simp) 0
  exact hc0 (by simpa using hc.symm)

/-- **Honest input (non-vacuity of CC-B's hypothesis):** `γ = (1)`, `U = (2)`, `v = 3`. -/
theorem base_honest : (Δ (RatFunc.C 3) = ∑ k : Fin 1, RatFunc.C (![1] k) *
      (Δ (![RatFunc.C 2] k) / ![RatFunc.C 2] k)) := by
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one]
  rw [dC, dC]; simp

/-- **The library's CC-B on the honest input**: `U = (2)` is a constant (the conclusion is
reachable, not only the hypothesis). -/
example : ∃ c : ℚ, c ≠ 0 ∧ (![RatFunc.C 2] : Fin 1 → RatFunc ℚ) 0 = RatFunc.C c := by
  simp only [← RatFunc.algebraMap_eq_C]
  have h := (Risch.CC.cc_base (F := ℚ) ![1] (linearIndependent_unique_iff.mpr (by simp))
    ![RatFunc.C 2] (fun k => by fin_cases k; simp) (RatFunc.C 3) base_honest).1 0
  exact h

end Risch.CC.Tests
