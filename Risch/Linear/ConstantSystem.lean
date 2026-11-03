import Risch.Linear.Solve
import Risch.DifferentialAlgebra.Basic

/-!
# ConstantSystem (ADR 0005, P6; Bronstein Lemma 7.1.2, pp.224–225)

For a differential field `K` (decidable equality, a computable derivation): from a system of
linear equations over `K`, compute one whose coefficients are constants and which has the same
**constant** solutions (`constantSystem_spec`). If one of its right-hand sides is not constant,
the system has no constant solution (`no_const_solution`).

The algorithm processes the columns from left to right. At column `j`, if some row has a
non-constant entry `aᵢⱼ`, it adds the row `D(Rᵢ)/D(aᵢⱼ)` (which has `1` in column `j` and `0`
in the earlier, constant, columns) and clears column `j` in the other rows with it. The
invariant "columns `< j` are constant" (`csStep_colsConst`) gives termination, which Bronstein
only asserts (p.225); no row-echelon form is needed first.
-/

namespace Risch.Linear

open Matrix
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- A linear equation `a·x = b` in `n` unknowns. -/
abbrev Eqn (K : Type*) (n : ℕ) := (Fin n → K) × K

/-- `x` satisfies every equation of `E`. -/
def Sat {n : ℕ} (E : List (Eqn K n)) (x : Fin n → K) : Prop := ∀ e ∈ E, e.1 ⬝ᵥ x = e.2

/-- One step of ConstantSystem at column `j`: if some row has a non-constant entry in column `j`,
add `R = D(row)/D(entry)` (which has `1` in column `j`) and clear column `j` in the other rows
with it. -/
def csStep {n : ℕ} (j : Fin n) (E : List (Eqn K n)) : List (Eqn K n) :=
  match E.find? (fun e => (e.1 j)′ ≠ 0) with
  | none => E
  | some e =>
    let R : Eqn K n := (fun k => (e.1 k)′ / (e.1 j)′, e.2′ / (e.1 j)′)
    R :: E.map fun f => (fun k => f.1 k - f.1 j * R.1 k, f.2 - f.1 j * R.2)

/-- Columns `0, …, j−1`, in order. -/
def csAux {n : ℕ} : ℕ → List (Eqn K n) → List (Eqn K n)
  | 0, E => E
  | j + 1, E => if h : j < n then csStep ⟨j, h⟩ (csAux j E) else csAux j E

/-- **ConstantSystem** (Bronstein Lemma 7.1.2): an equivalent system, for constant `x`, whose
coefficients are constants. -/
def constantSystem {n : ℕ} (E : List (Eqn K n)) : List (Eqn K n) := csAux n E

omit [DecidableEq K] in
theorem deriv_dotProduct_const {n : ℕ} (a x : Fin n → K) (hx : ∀ k, (x k)′ = 0) :
    (a ⬝ᵥ x)′ = (fun k => (a k)′) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, Derivation.leibniz, hx, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem csStep_sat {n : ℕ} (j : Fin n) (E : List (Eqn K n)) (x : Fin n → K)
    (hx : ∀ k, (x k)′ = 0) : Sat (csStep j E) x ↔ Sat E x := by
  unfold csStep
  split
  · rfl
  · rename_i e he
    have heE : e ∈ E := List.mem_of_find?_eq_some he
    have hd : (e.1 j)′ ≠ 0 := by simpa using List.find?_some he
    set R : Eqn K n := (fun k => (e.1 k)′ / (e.1 j)′, e.2′ / (e.1 j)′)
    have hR : ∀ y : Fin n → K, R.1 ⬝ᵥ y = ((fun k => (e.1 k)′) ⬝ᵥ y) / (e.1 j)′ := fun y => by
      simp only [R, dotProduct, div_mul_eq_mul_div, Finset.sum_div]
    constructor
    · intro h f hf
      have h1 := h R (List.mem_cons_self)
      have h2 := h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
      simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h2
      rw [← dotProduct, ← dotProduct, h1] at h2
      linear_combination h2
    · intro h f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [hR, ← deriv_dotProduct_const _ _ hx, h e heE]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        have hRx : R.1 ⬝ᵥ x = R.2 := by rw [hR, ← deriv_dotProduct_const _ _ hx, h e heE]
        simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← dotProduct, ← dotProduct, hRx, h g hg]

theorem csAux_sat {n : ℕ} (x : Fin n → K) (hx : ∀ k, (x k)′ = 0) :
    ∀ (j : ℕ) (E : List (Eqn K n)), Sat (csAux j E) x ↔ Sat E x
  | 0, E => Iff.rfl
  | j + 1, E => by
    simp only [csAux]
    split
    · rw [csStep_sat _ _ x hx, csAux_sat x hx j E]
    · exact csAux_sat x hx j E

/-- Columns below `j` are constant in every row. -/
def ColsConst {n : ℕ} (j : ℕ) (E : List (Eqn K n)) : Prop :=
  ∀ e ∈ E, ∀ k : Fin n, (k : ℕ) < j → (e.1 k)′ = 0

theorem csStep_colsConst {n : ℕ} (j : Fin n) (E : List (Eqn K n)) (h : ColsConst j E) :
    ColsConst (j + 1) (csStep j E) := by
  unfold csStep
  split
  · rename_i hn
    intro e he k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact h e he k hk
    · have := List.find?_eq_none.mp hn e he
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, not_not] at this
      rwa [show k = j from Fin.ext hk]
  · rename_i e he
    have heE : e ∈ E := List.mem_of_find?_eq_some he
    have hd : (e.1 j)′ ≠ 0 := by simpa using List.find?_some he
    intro f hf k hk
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · simp only
        rw [h e heE k hk, zero_div]
        exact Derivation.map_zero _
      · simp only
        rw [show k = j from Fin.ext hk, div_self hd]
        exact Derivation.map_one_eq_zero _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · simp only
        rw [h e heE k hk, zero_div, mul_zero, sub_zero]
        exact h g hg k hk
      · simp only
        rw [show k = j from Fin.ext hk, div_self hd, mul_one, sub_self]
        exact Derivation.map_zero _

theorem csAux_colsConst {n : ℕ} : ∀ (j : ℕ) (E : List (Eqn K n)), j ≤ n →
    ColsConst j (csAux j E)
  | 0, E, _ => fun _ _ k hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, E, hj => by
    simp only [csAux, show j < n from hj, ↓reduceDIte]
    exact csStep_colsConst ⟨j, hj⟩ _ (csAux_colsConst j E (Nat.le_of_succ_le hj))

/-- **Spec of ConstantSystem** (Bronstein Lemma 7.1.2): every coefficient is a constant, and
the constant solutions are those of the original system. -/
theorem constantSystem_spec {n : ℕ} (E : List (Eqn K n)) :
    (∀ e ∈ constantSystem E, ∀ k, (e.1 k)′ = 0) ∧
      ∀ x : Fin n → K, (∀ k, (x k)′ = 0) → (Sat (constantSystem E) x ↔ Sat E x) :=
  ⟨fun e he k => csAux_colsConst n E le_rfl e he k k.2, fun x hx => csAux_sat x hx n E⟩

theorem csStep_rhs_zero {n : ℕ} (j : Fin n) (E : List (Eqn K n)) (h : ∀ e ∈ E, e.2 = 0) :
    ∀ e ∈ csStep j E, e.2 = 0 := by
  unfold csStep
  split
  · exact h
  · rename_i e he
    have he0 : e.2 = 0 := h e (List.mem_of_find?_eq_some he)
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [he0]
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      simp [he0, h g hg]

theorem csAux_rhs_zero {n : ℕ} : ∀ (j : ℕ) (E : List (Eqn K n)), (∀ e ∈ E, e.2 = 0) →
    ∀ e ∈ csAux j E, e.2 = 0
  | 0, E, h => h
  | j + 1, E, h => by
    simp only [csAux]
    split
    · exact csStep_rhs_zero _ _ (csAux_rhs_zero j E h)
    · exact csAux_rhs_zero j E h

/-- **A homogeneous system stays homogeneous** (Lemma 7.1.2: "if `u = 0`, then `v = 0`"). -/
theorem constantSystem_rhs_zero {n : ℕ} (E : List (Eqn K n)) (h : ∀ e ∈ E, e.2 = 0) :
    ∀ e ∈ constantSystem E, e.2 = 0 :=
  csAux_rhs_zero n E h

/-- If some right-hand side is not constant, there is no constant solution (p.225). -/
theorem no_const_solution {n : ℕ} (E : List (Eqn K n)) {e : Eqn K n} (he : e ∈ constantSystem E)
    (hne : e.2′ ≠ 0) : ¬ ∃ x : Fin n → K, (∀ k, (x k)′ = 0) ∧ Sat E x := by
  rintro ⟨x, hx, hsat⟩
  have hs := ((constantSystem_spec E).2 x hx).mpr hsat e he
  apply hne
  rw [← hs, deriv_dotProduct_const _ _ hx]
  simp [dotProduct, (constantSystem_spec E).1 e he]

end Risch.Linear
