import Risch.AlgC.M1.ResFree
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Rational.NoInternalError

/-!
# ADR 0054 stage P4 (M1⁰): the rational part's linear system (M1-D17, M1-S15)

`linOf` expands `checkLinG`'s polynomial identities coefficientwise (rows `(k, m)`: coordinate `k`,
coefficient of `xᵐ`, `m < linBound`), solves the system over `ℚ` with `Risch/Linear`'s `solve`, and
returns its solution or its inconsistency vector; `checkLinG_linOf` (M1-S15, verbatim) shows the
check passes on any certificate (`solve_spec`, and the degree bound `linBound`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt

/-- The coefficient bound of the system: `1 +` the largest degree of a column entry or of `rhs`. -/
def linBound (cols : List (List PQ)) (rhs : List PQ) : ℕ :=
  ((cols.flatMap id ++ rhs).map (·.natDegree)).foldl max 0 + 1

/-- The coefficient matrix: row `(k, m)` is the `xᵐ`-coefficient of coordinate `k`. -/
def linMat (n M : ℕ) (cols : List (List PQ)) : Matrix (Fin (n * M)) (Fin cols.length) ℚ :=
  fun r j => (lget (cols.getD j []) (finProdFinEquiv.symm r).1).coeff (finProdFinEquiv.symm r).2

def linVec (n M : ℕ) (rhs : List PQ) : Fin (n * M) → ℚ :=
  fun r => (lget rhs (finProdFinEquiv.symm r).1).coeff (finProdFinEquiv.symm r).2

/-- **M1-D17. The rational part's linear system, decided** (ADR 0032's `LinW`), from
`Risch/Linear`'s `solve` on the run-computed `linCols`/`linRhs`. -/
def linOf (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let M := linBound cols rhs
  match Risch.Linear.solveF (n * M) cols.length (linMat n M cols) (linVec n M rhs) with
  | .inl x => .sol ((List.finRange cols.length).map x)
  | .inr y => .incons ((List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0)

lemma le_foldl_max (l : List ℕ) : ∀ (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

lemma natDegree_lt_linBound {cols : List (List PQ)} {rhs : List PQ} {q : PQ}
    (hq : q ∈ cols.flatMap id ++ rhs) : q.natDegree < linBound cols rhs := by
  have := (le_foldl_max ((cols.flatMap id ++ rhs).map (·.natDegree)) 0).2 _ (List.mem_map_of_mem hq)
  unfold linBound; omega

lemma lget_natDegree_lt {cols : List (List PQ)} {rhs : List PQ} {u : List PQ}
    (hu : u ∈ cols ∨ u = rhs) (k : ℕ) : (lget u k).natDegree < linBound cols rhs := by
  by_cases hk : k < u.length
  · have hmem : lget u k ∈ u := by
      rw [lget, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    apply natDegree_lt_linBound
    rcases hu with hu | rfl
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, hmem⟩)
    · exact List.mem_append_right _ hmem
  · rw [lget_eq_zero (by omega)]
    have : (0 : PQ).natDegree = 0 := by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero]
    rw [this]; unfold linBound; omega

lemma coeff_pC_mul (a : ℚ) (q : PQ) (m : ℕ) : (pC a * q).coeff m = a * q.coeff m := by
  rw [← CPolynomial.toPoly_coeff, ← CPolynomial.toPoly_coeff, CPolynomial.toPoly_mul, pC,
    CPolynomial.C_toPoly, Polynomial.coeff_C_mul]

lemma zip_finRange_map {α β : Type*} (l : List α) (f : Fin l.length → β) :
    ((List.finRange l.length).map f).zip l = List.ofFn fun j => (f j, l.get j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zip]

lemma sum_fin_prod {n M : ℕ} (f : Fin (n * M) → ℚ) :
    ∑ r, f r = ∑ k : Fin n, ∑ m : Fin M, f (finProdFinEquiv (k, m)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]

/-- **M1-S15 (the linear-system witness is complete).** -/
theorem checkLinG_linOf (n : ℕ) (c : GCert) : checkLinG n { c with lin := linOf n c } = true := by
  have hcols : linCols n { c with lin := linOf n c } = linCols n c := rfl
  have hrhs : linRhs n { c with lin := linOf n c } = linRhs n c := rfl
  unfold checkLinG
  rw [hcols, hrhs]
  set cols := linCols n c with hcd
  set rhs := linRhs n c with hrd
  set M := linBound cols rhs with hM
  have spec := Risch.Linear.solve_spec (n * M) cols.length (linMat n M cols) (linVec n M rhs)
  rw [← Risch.Linear.solveF_eq] at spec
  show (match linOf n c with
    | .sol cs => _
    | .incons lam => _) = true
  unfold linOf
  simp only [← hcd, ← hrd, ← hM]
  generalize Risch.Linear.solveF (n * M) cols.length (linMat n M cols) (linVec n M rhs) = res at spec ⊢
  rcases res with x | y
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨by simp [hcd], fun k hk => ?_⟩
    apply CPolynomial.toPoly_injective
    ext m
    rw [Risch.toPoly_list_sum, zip_finRange_map, List.map_ofFn, List.map_ofFn, List.sum_ofFn,
      Polynomial.finset_sum_coeff]
    have hterm : ∀ j : Fin cols.length, (CPolynomial.toPoly (pC (x j) * lget (cols.get j) k)).coeff m =
        x j * (lget (cols.getD j []) k).coeff m := by
      intro j
      rw [CPolynomial.toPoly_coeff, coeff_pC_mul, List.getD_eq_getElem _ _ j.2]; rfl
    simp only [Function.comp_apply, hterm]
    by_cases hm : m < M
    · have := congrFun spec (finProdFinEquiv (⟨k, hk⟩, ⟨m, hm⟩))
      simp only [Matrix.mulVec, dotProduct, linMat, linVec, Equiv.symm_apply_apply] at this
      rw [CPolynomial.toPoly_coeff, ← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · have hz : ∀ q : PQ, q.natDegree < M → q.coeff m = 0 := fun q hq => by
        rw [← CPolynomial.toPoly_coeff]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [← CPolynomial.natDegree_toPoly]; omega
      rw [CPolynomial.toPoly_coeff, hz _ (lget_natDegree_lt (Or.inr rfl) k)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hz _ (lget_natDegree_lt (Or.inl (by rw [List.getD_eq_getElem _ _ j.2]; exact List.getElem_mem j.2)) k),
        mul_zero]
  · obtain ⟨hyA, hyu⟩ := spec
    set lam : List (List ℚ) := (List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0 with hlam
    have hform : ∀ u : List PQ, ((List.range n).map fun k => ((List.range (lam.getD k []).length).map
        fun m => (lam.getD k []).getD m 0 * (lget u k).coeff m).sum).sum =
        ∑ r : Fin (n * M), y r * (lget u (finProdFinEquiv.symm r).1).coeff (finProdFinEquiv.symm r).2 := by
      intro u
      rw [sum_fin_prod, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : lam.getD k [] = (List.range M).map fun m =>
          if h : (k : ℕ) < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0 := by
        rw [hlam, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      rw [hk, List.length_map, List.length_range, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
        dif_pos ⟨k.2, m.2⟩, Equiv.symm_apply_apply]
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨fun col hcol => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
      rw [hform]
      have := congrFun hyA ⟨j, hj⟩
      simp only [Matrix.vecMul, dotProduct, linMat, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [List.getD_eq_getElem _ _ hj]
    · rw [hform]
      simpa [dotProduct, linVec] using hyu

end Risch.AlgC.M1
