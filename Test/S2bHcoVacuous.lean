import Risch.TB.Guard
import Risch.FF.Field

/-!
# The `hco` hypothesis of E1's B1 theorems is unsatisfiable over `FQ 0 = ℚ(c₀)` (permanent guard)

E1's `sumLogsK_split`, `b1_systemK`, `b1_systemK_suff` and `b1_systemK_m_unique` (as signed in v3.4)
took `hco : ∀ c, c = ∑ l, (co c l : K) * γ l` for **every** `c ∈ K₀`, with finitely many `γ`. Over
`FQ 0`, an infinite-dimensional `ℚ`-space, no such `γ` exists (`hco_vacuous`): the powers
`c₀⁰, …, c₀^{s+1}` are `ℚ`-linearly independent (`c₀` is transcendental, through an evaluation at an
algebraically independent real, F-S5), and `s + 2` of them cannot lie in the span of `s + 1`
vectors. So those statements were vacuous over `FQ k`; the lead's decision (2026-12-02, S2b-E1b (1))
restricts `hco` to the logs' coefficients. This file keeps the fact checked.
-/

namespace Risch.S2b.HcoGuard

open Risch Risch.FF

/-- `c₀` is transcendental over `ℚ`. -/
theorem c0_transcendental : Transcendental ℚ (FQ.fvar 0 0) := by
  obtain ⟨γ, hγ⟩ := Risch.TB.exists_algIndep_reals 1
  obtain ⟨κ, hκ⟩ := evalFQ_exists 0 γ hγ
  intro halg
  have := halg.algHom κ.toRatAlgHom
  rw [RingHom.toRatAlgHom_apply, hκ] at this
  exact hγ.transcendental 0 this

/-- The powers of `c₀` are `ℚ`-linearly independent. -/
theorem pow_linearIndependent (N : ℕ) :
    LinearIndependent ℚ (fun j : Fin N => (FQ.fvar 0 0) ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set p : Polynomial ℚ := ∑ j : Fin N, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ) with hp
  have hroot : Polynomial.aeval (FQ.fvar 0 0) p = 0 := by
    rw [hp, map_sum]
    simpa [Polynomial.aeval_def, Algebra.smul_def] using hg
  have hp0 : p = 0 := by
    by_contra h
    exact c0_transcendental ⟨p, h, hroot⟩
  have := congrArg (fun q => q.coeff i) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]) (by simp), if_pos rfl, mul_one] at this
  exact this

/-- **`hco` is unsatisfiable over `FQ 0`** for every finite `γ`. -/
theorem hco_vacuous (s : ℕ) (γ : Fin (s + 1) → FQ 0) (co : FQ 0 → Fin (s + 1) → ℚ) :
    ¬ ∀ c, c = ∑ l, (co c l : FQ 0) * γ l := by
  classical
  intro hco
  have hsub : Set.range (fun j : Fin (s + 2) => (FQ.fvar 0 0) ^ (j : ℕ)) ⊆
      ↑(Submodule.span ℚ (Set.range γ)) := by
    rintro _ ⟨j, rfl⟩
    show (FQ.fvar 0 0) ^ (j : ℕ) ∈ _
    rw [hco ((FQ.fvar 0 0) ^ (j : ℕ))]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h := linearIndependent_le_span' _ (pow_linearIndependent (s + 2)) (Set.range γ) hsub
  rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at h
  have h2 : Fintype.card (Set.range γ) ≤ s + 1 := (Fintype.card_range_le γ).trans (by simp)
  omega

-- the guard, at a concrete size
example : ¬ ∃ (γ : Fin 3 → FQ 0) (co : FQ 0 → Fin 3 → ℚ), ∀ c, c = ∑ l, (co c l : FQ 0) * γ l :=
  fun ⟨γ, co, h⟩ => hco_vacuous 2 γ co h

end Risch.S2b.HcoGuard
