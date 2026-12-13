import Risch.GC.Diag
import Risch.GC.Defs

/-!
# D1 over `K[x]`, and the checker's list format (ADR 0065, C1)

`eucPoly : Euc (Poly K)`: size `natDegree + 1` (`0` at `0`) and quotient `/`. The remainder is
`a − (a / b)·b`, not CompPoly's `%`, which is scaled by `lc(b)⁻¹` (`CPolynomial.mod_toPoly_eq_smul_mod`).

`diagT` diagonalizes a square checker matrix `T : Mat K` and returns `(U, V, Vi, d)` in the checker's list
format; `diagT_spec` gives exactly `checkMaxAt`'s (c3) identities `U·T·V = diag d` and `Vi·V = 1` as
`meq … = true`.
-/

namespace Risch.GC
open CompPoly Risch.Diag

variable {K : Type} [Field K] [DecidableEq K]

/-- The size: `natDegree + 1`, and `0` at `0`. -/
def polySz (a : Poly K) : ℕ := if a = 0 then 0 else a.natDegree + 1

/-- Euclidean data on `K[x]`. -/
def eucPoly : Euc (Poly K) where
  sz := polySz
  dv a b := a / b
  sz_eq_zero a := by unfold polySz; split_ifs with h <;> simp [h]
  md_lt a b hb := by
    have hB : (b : Polynomial K) ≠ 0 := fun h => hb ((CPolynomial.toPoly_eq_zero_iff b).1 h)
    have hr : ((a - a / b * b : Poly K) : Polynomial K) = (a : Polynomial K) % (b : Polynomial K) := by
      rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
        show ((a / b : Poly K) : Polynomial K) = (a : Polynomial K) / (b : Polynomial K) from
          CPolynomial.div_toPoly_eq_div a b]
      have := EuclideanDomain.div_add_mod (a : Polynomial K) (b : Polynomial K)
      linear_combination (-1 : Polynomial K) * this
    unfold polySz
    rw [if_neg hb]
    split_ifs with h0
    · omega
    · have hr0 : ((a - a / b * b : Poly K) : Polynomial K) ≠ 0 :=
        fun h => h0 ((CPolynomial.toPoly_eq_zero_iff _).1 h)
      rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
      have := Polynomial.natDegree_lt_natDegree hr0 (by rw [hr]; exact Polynomial.degree_mod_lt _ hB)
      omega

/-! ## The list format -/

/-- A matrix as the checker's row lists. -/
def toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) : Mat K :=
  List.ofFn fun i => List.ofFn fun j => M i j

/-- A checker matrix as a matrix. -/
def ofL (A : Mat K) (r c : ℕ) : Matrix (Fin r) (Fin c) (Poly K) := Matrix.of fun i j => mget A i j

lemma mget_toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) (i j : ℕ) (hi : i < r) (hj : j < c) :
    mget (toL M) i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [toL, mget, hi, hj]

private lemma lsum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma mget_map_range (f : ℕ → ℕ → Poly K) {r c i j : ℕ} (hi : i < r) (hj : j < c) :
    mget ((List.range r).map fun i => (List.range c).map fun j => f i j) i j = f i j := by
  simp [mget, hi, hj]

/-- Entries of a list product, from entries of the factors. -/
lemma mget_mmul_of {r s c : ℕ} (A B : Mat K) (M : Matrix (Fin r) (Fin s) (Poly K))
    (N : Matrix (Fin s) (Fin c) (Poly K))
    (hA : ∀ (i : Fin r) (t : Fin s), mget A i t = M i t) (hB : ∀ (t : Fin s) (j : Fin c), mget B t j = N t j)
    (i : Fin r) (j : Fin c) : mget (mmul A B r s c) i j = (M * N) i j := by
  rw [mmul, mget_map_range _ i.2 j.2, lsum_range, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun t => mget A i t * mget B t j) s]
  exact Finset.sum_congr rfl fun t _ => by rw [hA, hB]

lemma meq_of {r c : ℕ} (A B : Mat K) (M : Matrix (Fin r) (Fin c) (Poly K))
    (hA : ∀ (i : Fin r) (j : Fin c), mget A i j = M i j) (hB : ∀ (i : Fin r) (j : Fin c), mget B i j = M i j) :
    meq A B r c = true := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi j hj
  rw [show mget A i j = M ⟨i, hi⟩ ⟨j, hj⟩ from hA ⟨i, hi⟩ ⟨j, hj⟩,
    show mget B i j = M ⟨i, hi⟩ ⟨j, hj⟩ from hB ⟨i, hi⟩ ⟨j, hj⟩]

/-- **D1 for the checker.** `(U, V, Vi, d)` for a square `T`. -/
def diagT (T : Mat K) (n : ℕ) : Mat K × Mat K × Mat K × List (Poly K) :=
  let s := diag eucPoly (ofL T n n)
  (toL s.U, toL s.V, toL s.Vi, List.ofFn fun i => s.A i i)

/-- **`diagT` meets (c3)'s Smith identities.** -/
theorem diagT_spec (T : Mat K) (n : ℕ) :
    meq (mmul (mmul (diagT T n).1 T n n n) (diagT T n).2.1 n n n)
        ((List.range n).map fun i => (List.range n).map fun j =>
          if i = j then lget (diagT T n).2.2.2 i else 0) n n = true ∧
      meq (mmul (diagT T n).2.2.1 (diagT T n).2.1 n n n) (mid n) n n = true := by
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly (ofL T n n)
  set s := diag eucPoly (ofL T n n)
  have hU : ∀ (i t : Fin n), mget (toL s.U) i t = s.U i t := fun i t => mget_toL _ _ _ i.2 t.2
  have hV : ∀ (i t : Fin n), mget (toL s.V) i t = s.V i t := fun i t => mget_toL _ _ _ i.2 t.2
  have hVi : ∀ (i t : Fin n), mget (toL s.Vi) i t = s.Vi i t := fun i t => mget_toL _ _ _ i.2 t.2
  have hT : ∀ (i t : Fin n), mget T i t = ofL T n n i t := fun _ _ => rfl
  refine ⟨meq_of _ _ s.A (fun i j => ?_) (fun i j => ?_), meq_of _ _ 1 (fun i j => ?_) (fun i j => ?_)⟩
  · show mget (mmul (mmul (toL s.U) T n n n) (toL s.V) n n n) i j = s.A i j
    rw [mget_mmul_of _ _ (s.U * ofL T n n) s.V (mget_mmul_of _ _ _ _ hU hT) hV, h1]
  · show mget ((List.range n).map fun i => (List.range n).map fun j =>
      if i = j then lget (List.ofFn fun i => s.A i i) i else 0) i j = s.A i j
    rw [mget_map_range (fun i j => if i = j then lget (List.ofFn fun i => s.A i i) i else 0) i.2 j.2]
    split_ifs with hij
    · have : i = j := Fin.ext hij
      subst this; simp [lget]
    · exact (h3 i j hij).symm
  · show mget (mmul (toL s.Vi) (toL s.V) n n n) i j = (1 : Matrix (Fin n) (Fin n) (Poly K)) i j
    rw [mget_mmul_of _ _ s.Vi s.V hVi hV, h2]
  · rw [mid, mget_map_range (fun i j => if i = j then (1 : Poly K) else 0) i.2 j.2]
    simp [Matrix.one_apply, Fin.ext_iff]

end Risch.GC
