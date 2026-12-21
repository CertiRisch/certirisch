import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Risch.Lint.DroppedHyp

/-!
# Exact linear algebra with certificates (ADR 0005, P6)

Over a field with decidable equality, by elimination on the first column (removing the pivot
row with `Fin.succAbove`):

* `solve m n A u`: a solution `x` of `A x = u` (`inl`), or an **inconsistency vector** `y` with
  `yᵀA = 0` and `y·u ≠ 0` (`inr`), which proves that `A x = u` has no solution
  (`solve_spec`). So exactly one of the two holds, for every input.
* `kernel m n A`: a list of vectors in the kernel of `A` that spans it (`kernel_spec`).

These are the "rank / inconsistency vector" tools of the RDE and limited-integration stages
(P8–P10); the certificate format that carries an inconsistency vector is part of P7.5.
-/

namespace Risch.Linear

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- The first index with `p i` true, if any. -/
def findFin : {m : ℕ} → (p : Fin m → Prop) → [DecidablePred p] → Option (Fin m)
  | 0, _, _ => none
  | _ + 1, p, _ => if p 0 then some 0 else (findFin fun i => p i.succ).map Fin.succ

theorem findFin_some : ∀ {m : ℕ} {p : Fin m → Prop} [DecidablePred p] {i : Fin m},
    findFin p = some i → p i
  | 0, _, _, _, h => by simp [findFin] at h
  | m + 1, p, _, i, h => by
    unfold findFin at h
    split_ifs at h with h0
    · cases h; exact h0
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      exact findFin_some (p := fun i => p i.succ) hj

theorem findFin_none : ∀ {m : ℕ} {p : Fin m → Prop} [DecidablePred p],
    findFin p = none → ∀ i, ¬ p i
  | 0, _, _, _, i => i.elim0
  | m + 1, p, _, h, i => by
    unfold findFin at h
    split_ifs at h with h0
    refine Fin.cases h0 (fun j => ?_) i
    exact findFin_none (Option.map_eq_none_iff.mp h) j

/-- **Exact solving.** For `A x = u`: a solution (`inl`) or an inconsistency vector (`inr y`,
with `yᵀA = 0` and `y·u ≠ 0`). Elimination on the first column, removing the pivot row. -/
def solve : (m n : ℕ) → Matrix (Fin m) (Fin n) K → (Fin m → K) → (Fin n → K) ⊕ (Fin m → K)
  | _, 0, _, u =>
    match findFin (fun i => u i ≠ 0) with
    | some i => .inr (Pi.single i 1)
    | none => .inl 0
  | 0, _ + 1, _, _ => .inl 0
  | m + 1, n + 1, A, u =>
    match findFin (fun i => A i 0 ≠ 0) with
    | none =>
      match solve (m + 1) n (fun i j => A i j.succ) u with
      | .inl x => .inl (Fin.cons 0 x)
      | .inr y => .inr y
    | some p =>
      let c : Fin m → K := fun i => A (p.succAbove i) 0 / A p 0
      let A' : Matrix (Fin m) (Fin n) K := fun i j => A (p.succAbove i) j.succ - c i * A p j.succ
      let u' : Fin m → K := fun i => u (p.succAbove i) - c i * u p
      match solve m n A' u' with
      | .inl x => .inl (Fin.cons ((u p - ∑ j, A p j.succ * x j) / A p 0) x)
      | .inr y => .inr (p.insertNth (-∑ i, y i * c i) y)

/-- **Spec.** -/
theorem solve_spec : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (u : Fin m → K),
    (match solve m n A u with
      | .inl x => A *ᵥ x = u
      | .inr y => y ᵥ* A = 0 ∧ y ⬝ᵥ u ≠ 0)
  | m, 0, A, u => by
    cases hf : findFin (fun i => u i ≠ 0) with
    | some i =>
      simp only [solve, hf]
      refine ⟨funext fun j => j.elim0, ?_⟩
      simpa [dotProduct, Pi.single_apply] using findFin_some hf
    | none =>
      simp only [solve, hf]
      funext i
      have := findFin_none hf i
      simp only [ne_eq, not_not] at this
      simp [mulVec, dotProduct, this]
  | 0, n + 1, A, u => by
    simp only [solve]
    funext i; exact i.elim0
  | m + 1, n + 1, A, u => by
    cases hf : findFin (fun i => A i 0 ≠ 0) with
    | none =>
      have h0 : ∀ i, A i 0 = 0 := fun i => by simpa using findFin_none hf i
      have ih := solve_spec (m + 1) n (fun i j => A i j.succ) u
      simp only [solve, hf]
      revert ih
      cases solve (m + 1) n (fun i j => A i j.succ) u with
      | inl x =>
        intro ih
        funext i
        rw [← congrFun ih i]
        simp [mulVec, dotProduct, Fin.sum_univ_succ, h0]
      | inr y =>
        rintro ⟨ih1, ih2⟩
        refine ⟨funext fun j => ?_, ih2⟩
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [vecMul, dotProduct, h0]
        · have := congrFun ih1 j
          simpa [vecMul, dotProduct] using this
    | some p =>
      have hp : A p 0 ≠ 0 := findFin_some hf
      set c : Fin m → K := fun i => A (p.succAbove i) 0 / A p 0
      set A' : Matrix (Fin m) (Fin n) K := fun i j => A (p.succAbove i) j.succ - c i * A p j.succ
      set u' : Fin m → K := fun i => u (p.succAbove i) - c i * u p
      have ih := solve_spec m n A' u'
      have hc : ∀ i, c i * A p 0 = A (p.succAbove i) 0 := fun i => div_mul_cancel₀ _ hp
      simp only [solve, hf]
      revert ih
      cases solve m n A' u' with
      | inl x =>
        intro ih
        funext r
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        refine p.succAboveCases ?_ (fun i => ?_) r
        · field_simp
          ring
        · have hi := congrFun ih i
          simp only [mulVec, dotProduct, A', u', sub_mul, Finset.sum_sub_distrib] at hi
          have hS : ∑ j, c i * A p j.succ * x j = c i * ∑ j, A p j.succ * x j := by
            rw [Finset.mul_sum]; simp only [mul_assoc]
          rw [hS] at hi
          calc A (p.succAbove i) 0 * ((u p - ∑ j, A p j.succ * x j) / A p 0) +
                ∑ j, A (p.succAbove i) j.succ * x j =
              c i * (u p - ∑ j, A p j.succ * x j) + ∑ j, A (p.succAbove i) j.succ * x j := by
                rw [← hc i]; field_simp
            _ = u (p.succAbove i) := by linear_combination hi
      | inr y =>
        rintro ⟨ih1, ih2⟩
        refine ⟨funext fun k => ?_, ?_⟩
        · simp only [vecMul, dotProduct, Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove, Pi.zero_apply]
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [← hc]
            rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
            exact Finset.sum_congr rfl fun i _ => by field_simp
          · have := congrFun ih1 j
            simp only [vecMul, dotProduct, A', mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at this
            rw [neg_mul, Finset.sum_mul]
            have e : ∑ i, y i * c i * A p j.succ = ∑ i, y i * (c i * A p j.succ) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [e]
            linear_combination this
        · simp only [dotProduct, Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove]
          convert ih2 using 1
          simp only [dotProduct, u', mul_sub, Finset.sum_sub_distrib]
          rw [neg_mul, Finset.sum_mul]
          have e : ∑ i, y i * c i * u p = ∑ i, y i * (c i * u p) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [e]
          ring

end Risch.Linear

namespace Risch.Linear

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- `v ↦ (g v, v)` as a linear map, for linear `g`. -/
def consLin {n : ℕ} (g : (Fin n → K) →ₗ[K] K) : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun v := Fin.cons (g v) v
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

omit [DecidableEq K] in
theorem mem_span_map {n n' : ℕ} (ψ : (Fin n → K) →ₗ[K] (Fin n' → K)) {L : List (Fin n → K)}
    {x : Fin n → K} (hx : x ∈ Submodule.span K {v | v ∈ L}) :
    ψ x ∈ Submodule.span K {v | v ∈ L.map ψ} := by
  have : {v | v ∈ L.map ψ} = ψ '' {v | v ∈ L} := by ext v; simp
  rw [this, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem hx

/-- A spanning list of the kernel of `A` (elimination as in `solve`). -/
def kernel : (m n : ℕ) → Matrix (Fin m) (Fin n) K → List (Fin n → K)
  | _, 0, _ => []
  | 0, n + 1, _ => (List.finRange (n + 1)).map fun j => Pi.single j 1
  | m + 1, n + 1, A =>
    match findFin (fun i => A i 0 ≠ 0) with
    | none => Pi.single 0 1 :: (kernel (m + 1) n (fun i j => A i j.succ)).map (Fin.cons 0)
    | some p =>
      let c : Fin m → K := fun i => A (p.succAbove i) 0 / A p 0
      let A' : Matrix (Fin m) (Fin n) K := fun i j => A (p.succAbove i) j.succ - c i * A p j.succ
      (kernel m n A').map fun v => Fin.cons (-(∑ j, A p j.succ * v j) / A p 0) v

/-- **Spec**: the list lies in the kernel and spans it. -/
theorem kernel_spec : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    (∀ v ∈ kernel m n A, A *ᵥ v = 0) ∧
      ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span K {v | v ∈ kernel m n A}
  | m, 0, A => ⟨by simp [kernel], fun x _ => by
      rw [show x = 0 from funext fun j => j.elim0]; exact Submodule.zero_mem _⟩
  | 0, n + 1, A => by
    refine ⟨fun v _ => funext fun i => i.elim0, fun x _ => ?_⟩
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [kernel, List.mem_map, List.mem_finRange, true_and, Set.mem_ofPred_eq]
    exact ⟨j, by ext i; simp [Pi.single_apply, eq_comm]⟩
  | m + 1, n + 1, A => by
    cases hf : findFin (fun i => A i 0 ≠ 0) with
    | none =>
      have h0 : ∀ i, A i 0 = 0 := fun i => by simpa using findFin_none hf i
      obtain ⟨ih1, ih2⟩ := kernel_spec (m + 1) n (fun i j => A i j.succ)
      let ψ := consLin (n := n) (0 : (Fin n → K) →ₗ[K] K)
      simp only [kernel, hf]
      refine ⟨fun v hv => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, h0]
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          funext i
          have := congrFun (ih1 w hw) i
          simpa [mulVec, dotProduct, Fin.sum_univ_succ, h0] using this
      · have htail : (fun i j => A i j.succ : Matrix (Fin (m + 1)) (Fin n) K) *ᵥ
            (fun j => x j.succ) = 0 := by
          funext i
          have := congrFun hx i
          simpa [mulVec, dotProduct, Fin.sum_univ_succ, h0] using this
        have hψ := mem_span_map ψ (ih2 _ htail)
        have hx' : x = x 0 • Pi.single 0 1 + ψ (fun j => x j.succ) := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [ψ, consLin]
        rw [hx']
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.span_mono (fun v hv => ?_) hψ)
        simp only [Set.mem_ofPred_eq] at hv ⊢
        exact List.mem_cons_of_mem _ (by simpa [ψ, consLin] using hv)
    | some p =>
      have hp : A p 0 ≠ 0 := findFin_some hf
      set c : Fin m → K := fun i => A (p.succAbove i) 0 / A p 0
      set A' : Matrix (Fin m) (Fin n) K := fun i j => A (p.succAbove i) j.succ - c i * A p j.succ
      have hc : ∀ i, c i * A p 0 = A (p.succAbove i) 0 := fun i => div_mul_cancel₀ _ hp
      obtain ⟨ih1, ih2⟩ := kernel_spec m n A'
      let g : (Fin n → K) →ₗ[K] K :=
        { toFun := fun v => -(∑ j, A p j.succ * v j) / A p 0
          map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun a v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [show ∑ j, A p j.succ * (a * v j) = a * ∑ j, A p j.succ * v j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
            ring }
      let ψ := consLin g
      simp only [kernel, hf]
      refine ⟨fun v hv => ?_, fun x hx => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        have hw0 := ih1 w hw
        funext r
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply]
        refine p.succAboveCases ?_ (fun i => ?_) r
        · field_simp; ring
        · have hi := congrFun hw0 i
          simp only [mulVec, dotProduct, A', sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hi
          have hS : ∑ j, c i * A p j.succ * w j = c i * ∑ j, A p j.succ * w j := by
            rw [Finset.mul_sum]; simp only [mul_assoc]
          rw [hS] at hi
          calc A (p.succAbove i) 0 * ((-∑ j, A p j.succ * w j) / A p 0) +
                ∑ j, A (p.succAbove i) j.succ * w j =
              c i * (-∑ j, A p j.succ * w j) + ∑ j, A (p.succAbove i) j.succ * w j := by
                rw [← hc i]; field_simp
            _ = 0 := by linear_combination hi
      · have hx0 : x 0 = g (fun j : Fin n => x j.succ) := by
          have := congrFun hx p
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at this
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
          field_simp
          linear_combination this
        have htail : A' *ᵥ (fun j : Fin n => x j.succ) = 0 := by
          funext i
          have h1 := congrFun hx (p.succAbove i)
          have h2 := congrFun hx p
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at h1 h2 ⊢
          simp only [A', sub_mul, Finset.sum_sub_distrib]
          have hS : ∑ j : Fin n, c i * A p j.succ * x j.succ =
              c i * ∑ j : Fin n, A p j.succ * x j.succ := by
            rw [Finset.mul_sum]; simp only [mul_assoc]
          rw [hS]
          rw [← hc i] at h1
          linear_combination h1 - c i * h2
        have hx' : x = ψ (fun j : Fin n => x j.succ) := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp [ψ, consLin, hx0]
          · simp [ψ, consLin]
        rw [hx']
        exact mem_span_map ψ (ih2 _ htail)

end Risch.Linear
