import Risch.Rde.Reencode

/-!
# `W` exists on honest data (ADR 0005 P10a, review M-1)

* `kernel_mem_subfield`: P6's `kernel` of a matrix over a subfield returns vectors over it.
* `findW_inl`, `exists_W`: if the constant matrix `A` and `vec` satisfy "`vec` vanishes on every
  constant kernel vector", then `solve` returns `W` with `Wᵀ·A = vec`.
-/
namespace Risch.Linear

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The kernel of a matrix over a subfield is spanned by vectors over that subfield**: the
elimination in `kernel` uses only field operations on the entries. -/
theorem kernel_mem_subfield (S : Subfield K) :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), (∀ i j, A i j ∈ S) →
      ∀ v ∈ kernel m n A, ∀ j, v j ∈ S
  | _, 0, _, _ => by simp [kernel]
  | 0, n + 1, A, _ => by
    intro v hv j
    simp only [kernel, List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    by_cases h : j = i
    · subst h; simp [S.one_mem]
    · simp [h, S.zero_mem]
  | m + 1, n + 1, A, hA => by
    intro v hv j
    unfold kernel at hv
    split at hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · by_cases h : j = 0
        · subst h; simp [S.one_mem]
        · simp [h, S.zero_mem]
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        have := kernel_mem_subfield S (m + 1) n (fun i j => A i j.succ) (fun i j => hA _ _) w hw
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [S.zero_mem]
        · simpa using this j
    · rename_i p _
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have hc : ∀ i, A (p.succAbove i) 0 / A p 0 ∈ S := fun i => S.div_mem (hA _ _) (hA _ _)
      have := kernel_mem_subfield S m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
        (fun i j => S.sub_mem (hA _ _) (S.mul_mem (hc i) (hA _ _))) w hw
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        exact S.div_mem (S.neg_mem (S.sum_mem fun j _ => S.mul_mem (hA _ _) (this j))) (hA _ _)
      · simpa using this j

end Risch.Linear

namespace Risch.Rde

open scoped Differential

/-- **`W` exists on honest data** (P10a, review M-1): a solution of `solve`'s transposed system
exists when `vec` vanishes on every constant kernel vector of the constant matrix `A`. -/
theorem findW_inl {k : Type*} [Field k] [DecidableEq k] [Differential k] {s N : ℕ}
    (A : Matrix (Fin s) (Fin N) k) (hA : ∀ l j, (A l j)′ = 0) (vec : Fin N → k)
    (hvec : ∀ x : Fin N → k, IsConstVec x → (∀ l, ∑ j, A l j * x j = 0) →
      ∑ j, vec j * x j = 0) :
    ∃ W, Risch.Linear.solve N s A.transpose vec = .inl W := by
  have hW := findW_spec A vec
  cases h : Risch.Linear.solve N s A.transpose vec with
  | inl W => exact ⟨W, rfl⟩
  | inr y =>
    rw [h] at hW
    obtain ⟨hy, hyv⟩ := hW
    exfalso
    apply hyv
    -- `x ↦ Σ vec j · x j` vanishes on the kernel, which constant kernel vectors span
    let L : (Fin N → k) →ₗ[k] k :=
      { toFun := fun x => ∑ j, vec j * x j
        map_add' := fun x x' => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
    have hker := (Risch.Linear.kernel_spec s N A)
    have hconst := Risch.Linear.kernel_mem_subfield (Constants k) s N A (fun l j => hA l j)
    have hL : ∀ x ∈ Submodule.span k {v | v ∈ Risch.Linear.kernel s N A}, L x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem v hv =>
        refine hvec v (fun j => hconst v hv j) fun l => ?_
        have := congrFun (hker.1 v hv) l
        simpa [Matrix.mulVec, dotProduct] using this
      | zero => exact map_zero L
      | add x x' _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul c x _ h1 => rw [map_smul, h1, smul_zero]
    have := hL y (hker.2 y hy)
    simpa [L, dotProduct, mul_comm] using this

/-- **`W` exists** (P10a, review M-1). -/
theorem exists_W {k : Type*} [Field k] [Differential k] {s N : ℕ} (A : Fin s → Fin N → k)
    (hA : ∀ l j, (A l j)′ = 0) (vec : Fin N → k)
    (hvec : ∀ x : Fin N → k, IsConstVec x → (∀ l, ∑ j, A l j * x j = 0) →
      ∑ j, vec j * x j = 0) :
    ∃ W : Fin s → k, ∀ j, ∑ l, W l * A l j = vec j := by
  classical
  obtain ⟨W, hW⟩ := findW_inl (A : Matrix (Fin s) (Fin N) k) hA vec hvec
  have := findW_spec (A : Matrix (Fin s) (Fin N) k) vec
  rw [hW] at this
  exact ⟨W, this⟩

end Risch.Rde
