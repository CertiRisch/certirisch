import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Risch.Lint.DroppedHyp

/-!
# D1: diagonalization over a Euclidean ring, with transforms (ADR 0065, C1)

For `A₀ : Matrix (Fin m) (Fin n) R` over a commutative ring with Euclidean data `E : Euc R`, `diag E A₀`
returns `(U, A, V, Vi)` with `U * A₀ * V = A`, `Vi * V = 1` and `A` rectangular-diagonal
(`diag_spec`). No divisibility chain (not a Smith form): C1's Round 2 needs only the diagonal (ADR 0065
§11.3 Step 1). Untrusted producer helper: the checker re-verifies the identities, but C1's totality
proof uses `diag_spec`.

Algorithm: stage `k` swaps a nonzero entry of least size in the submatrix (rows, columns `≥ k`) to
`(k, k)`, reduces the rows and columns beyond `k` by Euclidean division, and repeats while a remainder
in row or column `k` is nonzero (well-founded: the least size strictly drops).
-/

namespace Risch.Diag
open Matrix

/-- Euclidean data on a commutative ring. -/
structure Euc (R : Type*) [CommRing R] where
  sz : R → ℕ
  dv : R → R → R
  sz_eq_zero : ∀ a, sz a = 0 ↔ a = 0
  md_lt : ∀ a b, b ≠ 0 → sz (a - dv a b * b) < sz b

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Read an entry from row arrays. -/
def getA (a : Array (Array R)) (i : Fin m) (j : Fin n) : R := (a.getD i.1 #[]).getD j.1 0

/-- The row arrays of a matrix (an `Array`, not a function, so the compiler cannot eta-expand it). -/
@[noinline] def matA (A : Matrix (Fin m) (Fin n) R) : Array (Array R) :=
  Array.ofFn fun i => Array.ofFn fun j => A i j

/-- The matrix read from row arrays. -/
@[noinline] def toM (a : Array (Array R)) : Matrix (Fin m) (Fin n) R := Matrix.of (getA a)

@[simp] lemma toM_matA (A : Matrix (Fin m) (Fin n) R) : toM (matA A) = A := by
  ext i j; simp [toM, matA, getA, Array.getD_eq_getD_getElem?]

/-- The state of the elimination, stored as row arrays. Matrices are never stored as functions: the
compiler eta-expands function-valued definitions, which would recompute every earlier update at each
entry (measured: exponential in the number of updates). -/
structure St (R : Type*) (m n : ℕ) where
  aU : Array (Array R)
  aA : Array (Array R)
  aV : Array (Array R)
  aVi : Array (Array R)

def St.U (s : St R m n) : Matrix (Fin m) (Fin m) R := toM s.aU
def St.A (s : St R m n) : Matrix (Fin m) (Fin n) R := toM s.aA
def St.V (s : St R m n) : Matrix (Fin n) (Fin n) R := toM s.aV
def St.Vi (s : St R m n) : Matrix (Fin n) (Fin n) R := toM s.aVi

/-- The invariant: `U·A₀·V = A`, `Vi·V = 1`, and `U` has a left inverse (ADR 0065 C1, P2: the division by
`∏ dᵢ` in the solver needs `U` unimodular). -/
def St.Inv (A₀ : Matrix (Fin m) (Fin n) R) (s : St R m n) : Prop :=
  s.U * A₀ * s.V = s.A ∧ s.Vi * s.V = 1 ∧ ∃ Ui : Matrix (Fin m) (Fin m) R, Ui * s.U = 1

/-! ## Elementary operations -/

/-- The permutation matrix of `swap i k`. -/
def swapM {p : ℕ} (i k : Fin p) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun r s => if s = Equiv.swap i k r then 1 else 0

def rowSwap {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (i k : Fin p) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun r s => B (Equiv.swap i k r) s

def colSwap {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (j k : Fin q) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun r s => B r (Equiv.swap j k s)

lemma rowSwap_eq {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (i k : Fin p) :
    rowSwap B i k = swapM i k * B := by
  ext r s; simp [rowSwap, swapM, Matrix.mul_apply]

lemma colSwap_eq {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (j k : Fin q) :
    colSwap B j k = B * swapM j k := by
  ext r s
  simp only [colSwap, swapM, of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap j k s)]
  · simp [Equiv.swap_apply_self]
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; rw [h, Equiv.swap_apply_self]
  · simp

lemma swapM_sq {p : ℕ} (j k : Fin p) : (swapM j k : Matrix (Fin p) (Fin p) R) * swapM j k = 1 := by
  rw [← rowSwap_eq]; ext r s; simp [rowSwap, swapM, Matrix.one_apply, eq_comm]

/-- Rows `r > k` minus `q r` times row `k`. -/
def rowElim {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (k : Fin p) (c : Fin p → R) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun r s => if k < r then B r s - c r * B k s else B r s

/-- The matrix of `rowElim`. -/
def rowElimM {p : ℕ} (k : Fin p) (c : Fin p → R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun r s => (if r = s then 1 else 0) - (if k < r ∧ s = k then c r else 0)

lemma rowElimM_inv {p : ℕ} (k : Fin p) (c : Fin p → R) :
    rowElimM k (fun r => -c r) * rowElimM k c = 1 := by
  ext r t
  simp only [rowElimM, Matrix.mul_apply, of_apply, Matrix.one_apply]
  have key : ∀ x : Fin p, ((if r = x then (1 : R) else 0) - (if k < r ∧ x = k then -c r else 0)) *
      ((if x = t then 1 else 0) - (if k < x ∧ t = k then c x else 0)) =
      (if r = x then 1 else 0) * (if x = t then 1 else 0) - (if r = x then 1 else 0) * (if k < x ∧ t = k then c x else 0)
        + (if k < r ∧ x = k then c r else 0) * (if x = t then 1 else 0)
        - (if k < r ∧ x = k then c r else 0) * (if k < x ∧ t = k then c x else 0) := by
    intro x; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => key x]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h4 : ∑ x : Fin p, (if k < r ∧ x = k then c r else 0) * (if k < x ∧ t = k then c x else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by split_ifs with h1 h2 <;> simp_all [lt_irrefl]
  rw [h4]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h5 : (∑ x : Fin p, if k < x then (if k = x then c x else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by split_ifs with h1 h2 <;> simp_all [lt_irrefl]
  have h6 : k < r → (∑ x : Fin p, if k < x then (if r = x then c x else 0) else 0) = c r := fun hkr => by
    rw [Finset.sum_eq_single r (fun x _ hx => by simp [Ne.symm hx]) (by simp)]; simp [hkr]
  have h7 : ¬ k < r → (∑ x : Fin p, if k < x then (if r = x then c x else 0) else 0) = 0 := fun hkr =>
    Finset.sum_eq_zero fun x _ => by split_ifs with h1 h2 <;> [exact absurd (h2 ▸ h1) hkr; rfl; rfl]
  by_cases hrt : r = t <;> by_cases hk : k < r <;> by_cases htk : t = k <;> simp_all

lemma leftinv_aux {q : ℕ} (Ui U S N1 N2 : Matrix (Fin q) (Fin q) R) (h : Ui * U = 1) (hS : S * S = 1)
    (hN : N2 * N1 = 1) : (Ui * S * N2) * (N1 * (S * U)) = 1 := by
  calc (Ui * S * N2) * (N1 * (S * U)) = Ui * S * (N2 * N1) * S * U := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hN, Matrix.mul_one, Matrix.mul_assoc Ui, hS, Matrix.mul_one, h]

lemma rowElim_eq {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (k : Fin p) (c : Fin p → R) :
    rowElim B k c = rowElimM k c * B := by
  ext r s
  simp only [rowElim, rowElimM, of_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : k < r
  · rw [if_pos h, Finset.sum_eq_single k]
    · simp [h]
    · intro b _ hb; simp [hb]
    · simp
  · rw [if_neg h]; simp [h]

/-- Columns `c > k` minus `c' c` times column `k`. -/
def colElim {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (k : Fin q) (c : Fin q → R) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun r s => if k < s then B r s - c s * B r k else B r s

/-- The nilpotent part of the column-elimination matrix. -/
def colN {q : ℕ} (k : Fin q) (c : Fin q → R) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun r s => if k < s ∧ r = k then c s else 0

lemma mul_colN_apply {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (k : Fin q) (c : Fin q → R) (r : Fin p)
    (s : Fin q) : (B * colN k c) r s = if k < s then B r k * c s else 0 := by
  simp only [colN, Matrix.mul_apply, of_apply, mul_ite, mul_zero]
  by_cases h : k < s
  · simp only [h, true_and, ↓reduceIte]
    rw [Finset.sum_ite_eq']; simp
  · simp [h]

lemma colElim_eq {p q : ℕ} (B : Matrix (Fin p) (Fin q) R) (k : Fin q) (c : Fin q → R) :
    colElim B k c = B * (1 - colN k c) := by
  ext r s
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_colN_apply]
  by_cases h : k < s <;> simp [colElim, h, mul_comm]

lemma colN_sq {q : ℕ} (k : Fin q) (c : Fin q → R) : colN k c * colN k c = 0 := by
  ext r s
  simp only [colN, Matrix.mul_apply, of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h1 : k < t ∧ r = k
  · rw [if_pos h1, if_neg]; · simp
    rintro ⟨_, rfl⟩; exact lt_irrefl _ h1.1
  · rw [if_neg h1, zero_mul]

lemma colN_inv {q : ℕ} (k : Fin q) (c : Fin q → R) : (1 + colN k c) * (1 - colN k c) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, colN_sq, sub_zero, sub_add_cancel]

/-! ## The pivot search -/

/-- An element of least `f`-value. -/
def best {α : Type*} (f : α → ℕ) : List α → Option α
  | [] => none
  | a :: l => match best f l with
    | none => some a
    | some b => if f a ≤ f b then some a else some b

lemma best_eq_none {α : Type*} (f : α → ℕ) : ∀ l : List α, best f l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [best] at h
    cases hb : best f l with
    | none => rw [hb] at h; simp at h
    | some b => rw [hb] at h; dsimp only at h; split_ifs at h

lemma best_spec {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (b : α), best f l = some b → b ∈ l ∧ ∀ x ∈ l, f b ≤ f x
  | [], _, h => by simp [best] at h
  | a :: l, b, h => by
    simp only [best] at h
    cases hb : best f l with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq] at h; subst h
      have := best_eq_none f l hb; subst this; simp
    | some c =>
      rw [hb] at h
      obtain ⟨hc, hcl⟩ := best_spec f l c hb
      dsimp only at h
      split_ifs at h with hac
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact hac.trans (hcl x hx)
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨List.mem_cons_of_mem _ hc, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (lt_of_not_ge hac).le
        · exact hcl x hx

section Alg
variable [DecidableEq R] (E : Euc R)

/-- The nonzero entries with row and column `≥ k`. -/
def cands (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : List (Fin m × Fin n) :=
  ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j)).filter
    fun p => decide (k ≤ p.1.1) && decide (k ≤ p.2.1) && decide (A p.1 p.2 ≠ 0)

lemma mem_cands {A : Matrix (Fin m) (Fin n) R} {k : ℕ} {p : Fin m × Fin n} :
    p ∈ cands A k ↔ k ≤ p.1.1 ∧ k ≤ p.2.1 ∧ A p.1 p.2 ≠ 0 := by
  simp [cands, and_assoc]

/-- A nonzero entry of least size in the submatrix. -/
def pivot (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Option (Fin m × Fin n) :=
  best (fun p => E.sz (A p.1 p.2)) (cands A k)

lemma pivot_none {A : Matrix (Fin m) (Fin n) R} {k : ℕ} (h : pivot E A k = none) (i : Fin m) (j : Fin n)
    (hi : k ≤ i.1) (hj : k ≤ j.1) : A i j = 0 := by
  have := best_eq_none _ _ h
  by_contra hne
  have hm : (i, j) ∈ cands A k := mem_cands.2 ⟨hi, hj, hne⟩
  rw [this] at hm; simp at hm

lemma pivot_some {A : Matrix (Fin m) (Fin n) R} {k : ℕ} {p : Fin m × Fin n} (h : pivot E A k = some p) :
    (k ≤ p.1.1 ∧ k ≤ p.2.1 ∧ A p.1 p.2 ≠ 0) ∧
      ∀ i j, k ≤ i.1 → k ≤ j.1 → A i j ≠ 0 → E.sz (A p.1 p.2) ≤ E.sz (A i j) := by
  obtain ⟨hp, hle⟩ := best_spec _ _ _ h
  exact ⟨mem_cands.1 hp, fun i j hi hj hne => hle (i, j) (mem_cands.2 ⟨hi, hj, hne⟩)⟩

/-- `(1 + colN k c) * B`, as an explicit update of row `k`. -/
def rowAddN {q p : ℕ} (B : Matrix (Fin q) (Fin p) R) (k : Fin q) (c : Fin q → R) : Matrix (Fin q) (Fin p) R :=
  Matrix.of fun r s => if r = k then B r s + ∑ t, (if k < t then c t * B t s else 0) else B r s

omit [DecidableEq R] in
lemma rowAddN_eq {q p : ℕ} (B : Matrix (Fin q) (Fin p) R) (k : Fin q) (c : Fin q → R) :
    rowAddN B k c = (1 + colN k c) * B := by
  ext r s
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp only [rowAddN, colN, of_apply, ite_mul, zero_mul]
  by_cases h : r = k
  · subst h; simp
  · simp [h]

/-- One elimination step at stage `k` with pivot `p`. -/
def step (s : St R m n) (k : ℕ) (hm : k < m) (hn : k < n) (p : Fin m × Fin n) : St R m n :=
  let kr : Fin m := ⟨k, hm⟩
  let kc : Fin n := ⟨k, hn⟩
  let U1 := matA (rowSwap s.U kr p.1)
  let A1 := matA (colSwap (rowSwap s.A kr p.1) kc p.2)
  let V1 := matA (colSwap s.V kc p.2)
  let Vi1 := matA (rowSwap s.Vi kc p.2)
  let A1m : Matrix (Fin m) (Fin n) R := toM A1
  let piv := A1m kr kc
  let cr : Fin m → R := fun r => E.dv (A1m r kc) piv
  let A2 := matA (rowElim A1m kr cr)
  let A2m : Matrix (Fin m) (Fin n) R := toM A2
  let cc : Fin n → R := fun c => E.dv (A2m kr c) piv
  ⟨matA (rowElim (toM U1 : Matrix (Fin m) (Fin m) R) kr cr), matA (colElim A2m kc cc),
    matA (colElim (toM V1 : Matrix (Fin n) (Fin n) R) kc cc),
    matA (rowAddN (toM Vi1 : Matrix (Fin n) (Fin n) R) kc cc)⟩

/-- `step` with the multipliers `cr`, `cc` computed once into arrays (ADR 0065 amendment C, F3). In `step`,
`matA (rowElim … cr)` evaluates `cr r` (a Euclidean division) once per entry of row `r`, so `m·(m + n)` divisions
where `m` suffice; likewise `cc`. Equal to `step` (`step_eq_stepM`), so compiled code runs this one. -/
def stepM (s : St R m n) (k : ℕ) (hm : k < m) (hn : k < n) (p : Fin m × Fin n) : St R m n :=
  let kr : Fin m := ⟨k, hm⟩
  let kc : Fin n := ⟨k, hn⟩
  let U1 := matA (rowSwap s.U kr p.1)
  let A1 := matA (colSwap (rowSwap s.A kr p.1) kc p.2)
  let V1 := matA (colSwap s.V kc p.2)
  let Vi1 := matA (rowSwap s.Vi kc p.2)
  let A1m : Matrix (Fin m) (Fin n) R := toM A1
  let piv := A1m kr kc
  let crA : Array R := Array.ofFn fun r : Fin m => E.dv (A1m r kc) piv
  let cr : Fin m → R := fun r => crA.getD r.1 0
  let A2 := matA (rowElim A1m kr cr)
  let A2m : Matrix (Fin m) (Fin n) R := toM A2
  let ccA : Array R := Array.ofFn fun c : Fin n => E.dv (A2m kr c) piv
  let cc : Fin n → R := fun c => ccA.getD c.1 0
  ⟨matA (rowElim (toM U1 : Matrix (Fin m) (Fin m) R) kr cr), matA (colElim A2m kc cc),
    matA (colElim (toM V1 : Matrix (Fin n) (Fin n) R) kc cc),
    matA (rowAddN (toM Vi1 : Matrix (Fin n) (Fin n) R) kc cc)⟩

omit [DecidableEq R] in
private lemma getD_ofFn_fin {q : ℕ} (f : Fin q → R) (i : Fin q) : (Array.ofFn f).getD i.1 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, i.2]

/-- **F3.** `stepM` computes `step`. -/
@[csimp] theorem step_eq_stepM : @step = @stepM := by
  funext R _ m n E s k hm hn p
  simp only [step, stepM, getD_ofFn_fin]

omit [DecidableEq R] in
lemma inv_aux {q : ℕ} (Vi V S N : Matrix (Fin q) (Fin q) R) (h : Vi * V = 1) (hS : S * S = 1)
    (hN : (1 + N) * (1 - N) = 1) : (1 + N) * (S * Vi) * (V * S * (1 - N)) = 1 := by
  calc (1 + N) * (S * Vi) * (V * S * (1 - N)) = (1 + N) * (S * (Vi * V) * S) * (1 - N) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, hS, Matrix.mul_one, hN]

lemma step_inv {A₀ : Matrix (Fin m) (Fin n) R} {s : St R m n} (hs : s.Inv A₀) (k : ℕ) (hm : k < m)
    (hn : k < n) (p : Fin m × Fin n) : (step E s k hm hn p).Inv A₀ := by
  obtain ⟨h1, h2⟩ := hs
  simp only [St.U, St.A, St.V, St.Vi] at h1 h2
  simp only [St.Inv, step, St.U, St.A, St.V, St.Vi, toM_matA, rowElim_eq, colElim_eq, rowSwap_eq, colSwap_eq, rowAddN_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]; simp only [Matrix.mul_assoc]
  · exact inv_aux _ _ _ _ h2.1 (swapM_sq _ _) (colN_inv _ _)
  · obtain ⟨Ui, hUi⟩ := h2.2
    exact ⟨_, leftinv_aux Ui _ _ _ _ hUi (swapM_sq _ _) (rowElimM_inv _ _)⟩

def Done (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (hm : k < m) (hn : k < n) : Prop :=
  (∀ r : Fin m, k < r.1 → A r ⟨k, hn⟩ = 0) ∧ (∀ c : Fin n, k < c.1 → A ⟨k, hm⟩ c = 0)

instance (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (hm : k < m) (hn : k < n) : Decidable (Done A k hm hn) := by
  unfold Done; infer_instance

/-- The measure: the least size in the submatrix (`0` if it is zero). -/
def mu (k : ℕ) (s : St R m n) : ℕ :=
  match pivot E s.A k with
  | none => 0
  | some p => E.sz (s.A p.1 p.2)

/-- The entries of a step at the pivot's row and column. -/
lemma step_entries (s : St R m n) (k : ℕ) (hm : k < m) (hn : k < n) (p : Fin m × Fin n) :
    let piv := s.A p.1 p.2
    (∀ r : Fin m, k < r.1 → (step E s k hm hn p).A r ⟨k, hn⟩ =
        (s.A (Equiv.swap ⟨k, hm⟩ p.1 r) p.2 - E.dv (s.A (Equiv.swap ⟨k, hm⟩ p.1 r) p.2) piv * piv)) ∧
    (∀ c : Fin n, k < c.1 → ∃ a, (step E s k hm hn p).A ⟨k, hm⟩ c = a - E.dv a piv * piv) := by
  intro piv
  have hpiv : (colSwap (rowSwap s.A ⟨k, hm⟩ p.1) ⟨k, hn⟩ p.2) ⟨k, hm⟩ ⟨k, hn⟩ = piv := by
    simp [colSwap, rowSwap, piv]
  refine ⟨fun r hr => ?_, fun c hc => ?_⟩
  · have hr' : (⟨k, hm⟩ : Fin m) < r := hr
    simp only [step, St.U, St.A, St.V, St.Vi, toM_matA, colElim, rowElim, of_apply, lt_irrefl, if_false, hr', if_true, hpiv]
    simp [colSwap, rowSwap, Equiv.swap_apply_left, piv, St.A]
  · have hc' : (⟨k, hn⟩ : Fin n) < c := hc
    refine ⟨(rowElim (colSwap (rowSwap s.A ⟨k, hm⟩ p.1) ⟨k, hn⟩ p.2) ⟨k, hm⟩ fun r =>
      E.dv ((colSwap (rowSwap s.A ⟨k, hm⟩ p.1) ⟨k, hn⟩ p.2) r ⟨k, hn⟩) piv) ⟨k, hm⟩ c, ?_⟩
    simp only [step, St.U, St.A, St.V, St.Vi, toM_matA, colElim, of_apply, hc', if_true, hpiv]
    simp [rowElim, hpiv, piv, St.A, colSwap, rowSwap, Equiv.swap_apply_left]

lemma step_dec {s : St R m n} {k : ℕ} {hm : k < m} {hn : k < n} {p : Fin m × Fin n}
    (h : pivot E s.A k = some p) (hd : ¬ Done (step E s k hm hn p).A k hm hn) :
    mu E k (step E s k hm hn p) < mu E k s := by
  obtain ⟨⟨_, _, hp0⟩, _⟩ := pivot_some E h
  have hmu : mu E k s = E.sz (s.A p.1 p.2) := by simp [mu, h]
  rw [hmu]
  obtain ⟨hr, hc⟩ := step_entries E s k hm hn p
  -- a nonzero remainder in row or column `k`
  have : ∃ i j, k ≤ (i : Fin m).1 ∧ k ≤ (j : Fin n).1 ∧ (step E s k hm hn p).A i j ≠ 0 ∧
      E.sz ((step E s k hm hn p).A i j) < E.sz (s.A p.1 p.2) := by
    simp only [Done, not_and_or, not_forall] at hd
    rcases hd with ⟨r, hkr, hne⟩ | ⟨c, hkc, hne⟩
    · refine ⟨r, ⟨k, hn⟩, hkr.le, le_rfl, hne, ?_⟩
      rw [hr r hkr]; exact E.md_lt _ _ hp0
    · obtain ⟨a, ha⟩ := hc c hkc
      refine ⟨⟨k, hm⟩, c, le_rfl, hkc.le, hne, ?_⟩
      rw [ha]; exact E.md_lt _ _ hp0
  obtain ⟨i, j, hi, hj, hne, hlt⟩ := this
  unfold mu
  cases hq : pivot E (step E s k hm hn p).A k with
  | none => exact absurd (pivot_none E hq i j hi hj) hne
  | some q =>
    exact lt_of_le_of_lt ((pivot_some E hq).2 i j hi hj hne) hlt

/-- Stage `k`: eliminate until row and column `k` are clear beyond `k`. -/
def stage (k : ℕ) (hm : k < m) (hn : k < n) (s : St R m n) : St R m n :=
  match h : pivot E s.A k with
  | none => s
  | some p =>
    if hd : Done (step E s k hm hn p).A k hm hn then step E s k hm hn p
    else stage k hm hn (step E s k hm hn p)
termination_by mu E k s
decreasing_by exact step_dec E h hd

/-! ## Diagonality -/

/-- Rows and columns `< k` are clear off the diagonal. -/
def Cleared (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → (i.1 < k ∨ j.1 < k) → A i j = 0

omit [DecidableEq R] in
lemma swap_ge {q : ℕ} {k : ℕ} {a b x : Fin q} (ha : k ≤ a.1) (hb : k ≤ b.1) (hx : k ≤ x.1) :
    k ≤ (Equiv.swap a b x).1 := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

omit [DecidableEq R] in
lemma swap_lt {q : ℕ} {k : ℕ} {a b x : Fin q} (ha : k ≤ a.1) (hb : k ≤ b.1) (hx : x.1 < k) :
    Equiv.swap a b x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; subst h; omega
  · intro h; subst h; omega

omit [DecidableEq R] in
lemma cleared_rowSwap {A : Matrix (Fin m) (Fin n) R} {k : ℕ} (hA : Cleared A k) {a b : Fin m}
    (ha : k ≤ a.1) (hb : k ≤ b.1) : Cleared (rowSwap A a b) k := by
  intro i j hij hk
  simp only [rowSwap, of_apply]
  rcases hk with hi | hj
  · rw [swap_lt ha hb hi]; exact hA i j hij (Or.inl hi)
  · by_cases hi : i.1 < k
    · rw [swap_lt ha hb hi]; exact hA i j hij (Or.inl hi)
    · have := swap_ge ha hb (x := i) (by omega)
      exact hA _ j (by omega) (Or.inr hj)

omit [DecidableEq R] in
lemma cleared_colSwap {A : Matrix (Fin m) (Fin n) R} {k : ℕ} (hA : Cleared A k) {a b : Fin n}
    (ha : k ≤ a.1) (hb : k ≤ b.1) : Cleared (colSwap A a b) k := by
  intro i j hij hk
  simp only [colSwap, of_apply]
  rcases hk with hi | hj
  · by_cases hj : j.1 < k
    · rw [swap_lt ha hb hj]; exact hA i j hij (Or.inl hi)
    · have := swap_ge ha hb (x := j) (by omega)
      exact hA i _ (by omega) (Or.inl hi)
  · rw [swap_lt ha hb hj]; exact hA i j hij (Or.inr hj)

omit [DecidableEq R] in
lemma cleared_rowElim {A : Matrix (Fin m) (Fin n) R} {k : ℕ} (hA : Cleared A k) {kr : Fin m}
    (hkr : kr.1 = k) (c : Fin m → R) : Cleared (rowElim A kr c) k := by
  intro i j hij hk
  simp only [rowElim, of_apply]
  split_ifs with h
  · have hi : ¬ i.1 < k := by have : kr.1 < i.1 := h; omega
    have hj : j.1 < k := hk.resolve_left hi
    rw [hA i j hij (Or.inr hj), hA kr j (by omega) (Or.inr hj), mul_zero, sub_zero]
  · exact hA i j hij hk

omit [DecidableEq R] in
lemma cleared_colElim {A : Matrix (Fin m) (Fin n) R} {k : ℕ} (hA : Cleared A k) {kc : Fin n}
    (hkc : kc.1 = k) (c : Fin n → R) : Cleared (colElim A kc c) k := by
  intro i j hij hk
  simp only [colElim, of_apply]
  split_ifs with h
  · have hj : ¬ j.1 < k := by have : kc.1 < j.1 := h; omega
    have hi : i.1 < k := hk.resolve_right hj
    rw [hA i j hij (Or.inl hi), hA i kc (by omega) (Or.inl hi), mul_zero, sub_zero]
  · exact hA i j hij hk

lemma cleared_step {s : St R m n} {k : ℕ} (hA : Cleared s.A k) (hm : k < m) (hn : k < n)
    {p : Fin m × Fin n} (hp1 : k ≤ p.1.1) (hp2 : k ≤ p.2.1) : Cleared (step E s k hm hn p).A k := by
  simp only [step, St.A, toM_matA]
  exact cleared_colElim (cleared_rowElim (cleared_colSwap (cleared_rowSwap hA le_rfl hp1) le_rfl hp2) rfl _) rfl _

omit [DecidableEq R] in
lemma cleared_succ {A : Matrix (Fin m) (Fin n) R} {k : ℕ} {hm : k < m} {hn : k < n} (hA : Cleared A k)
    (hd : Done A k hm hn) : Cleared A (k + 1) := by
  intro i j hij hk
  by_cases h : i.1 < k ∨ j.1 < k
  · exact hA i j hij h
  · push_neg at h
    by_cases hi : i.1 = k
    · have : i = ⟨k, hm⟩ := Fin.ext hi
      subst this; exact hd.2 j (by omega)
    · have hj : j.1 = k := by omega
      have : j = ⟨k, hn⟩ := Fin.ext hj
      subst this; exact hd.1 i (by omega)

lemma stage_spec {A₀ : Matrix (Fin m) (Fin n) R} (k : ℕ) (hm : k < m) (hn : k < n) :
    ∀ (s : St R m n), s.Inv A₀ → Cleared s.A k →
      (stage E k hm hn s).Inv A₀ ∧ Cleared (stage E k hm hn s).A (k + 1) := by
  intro s
  induction hμ : mu E k s using Nat.strong_induction_on generalizing s with
  | _ μ ih =>
  intro hs hc
  unfold stage
  split
  · rename_i h
    refine ⟨hs, cleared_succ (hm := hm) (hn := hn) hc ⟨fun r hr => pivot_none E h r _ hr.le le_rfl,
      fun c hc' => pivot_none E h _ c le_rfl hc'.le⟩⟩
  · rename_i p h
    obtain ⟨⟨hp1, hp2, _⟩, _⟩ := pivot_some E h
    have hs' := step_inv E hs k hm hn p
    have hc' := cleared_step E hc hm hn hp1 hp2
    split
    · rename_i hd; exact ⟨hs', cleared_succ hc' hd⟩
    · rename_i hd
      exact ih _ (hμ ▸ step_dec E h hd) _ rfl hs' hc'

/-- All stages `k, k + 1, …` while `k < m` and `k < n`. -/
def run (k : ℕ) (s : St R m n) : St R m n :=
  if h : k < m ∧ k < n then run (k + 1) (stage E k h.1 h.2 s) else s
termination_by m - k

lemma run_spec {A₀ : Matrix (Fin m) (Fin n) R} (k : ℕ) (s : St R m n) (hs : s.Inv A₀) (hc : Cleared s.A k) :
    (run E k s).Inv A₀ ∧ ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → (run E k s).A i j = 0 := by
  induction k, s using run.induct E with
  | case1 k s h ih =>
    rw [run, dif_pos h]
    obtain ⟨h1, h2⟩ := stage_spec E k h.1 h.2 s hs hc
    exact ih h1 h2
  | case2 k s h =>
    rw [run, dif_neg h]
    refine ⟨hs, fun i j hij => hc i j hij ?_⟩
    by_contra hk; push_neg at hk; apply h; constructor <;> omega

/-- **D1.** Diagonalize `A₀`: `(U, A, V, Vi)` with `U * A₀ * V = A`, `Vi * V = 1`, `A` diagonal. -/
def diag (A₀ : Matrix (Fin m) (Fin n) R) : St R m n := run E 0 ⟨matA (1 : Matrix (Fin m) (Fin m) R), matA A₀, matA (1 : Matrix (Fin n) (Fin n) R),
    matA (1 : Matrix (Fin n) (Fin n) R)⟩

theorem diag_spec (A₀ : Matrix (Fin m) (Fin n) R) :
    (diag E A₀).U * A₀ * (diag E A₀).V = (diag E A₀).A ∧ (diag E A₀).Vi * (diag E A₀).V = 1 ∧
      ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → (diag E A₀).A i j = 0 := by
  have h0 : (⟨matA (1 : Matrix (Fin m) (Fin m) R), matA A₀, matA (1 : Matrix (Fin n) (Fin n) R),
    matA (1 : Matrix (Fin n) (Fin n) R)⟩ : St R m n).Inv A₀ := by
    simp only [St.Inv, St.U, St.A, St.V, St.Vi, toM_matA, Matrix.one_mul, Matrix.mul_one, true_and]
    exact ⟨1, rfl⟩
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := run_spec E 0 (⟨matA (1 : Matrix (Fin m) (Fin m) R), matA A₀, matA (1 : Matrix (Fin n) (Fin n) R),
    matA (1 : Matrix (Fin n) (Fin n) R)⟩ : St R m n) h0 (fun _ _ _ h => by omega)
  exact ⟨h1, h2, h3⟩

/-- `U` is unimodular: it has a left inverse (ADR 0065 C1, P2). -/
theorem diag_U_inv (A₀ : Matrix (Fin m) (Fin n) R) : ∃ Ui : Matrix (Fin m) (Fin m) R, Ui * (diag E A₀).U = 1 := by
  have h0 : (⟨matA (1 : Matrix (Fin m) (Fin m) R), matA A₀, matA (1 : Matrix (Fin n) (Fin n) R),
    matA (1 : Matrix (Fin n) (Fin n) R)⟩ : St R m n).Inv A₀ := by
    simp only [St.Inv, St.U, St.A, St.V, St.Vi, toM_matA, Matrix.one_mul, Matrix.mul_one, true_and]
    exact ⟨1, rfl⟩
  exact (run_spec E 0 _ h0 (fun _ _ _ h => by omega)).1.2.2

end Alg

end Risch.Diag

