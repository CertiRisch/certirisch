import Risch.AlgC.M2.RB.PsiRowQ

/-!
# ADR 0058 part B, stage B2: `psiSystem`'s rows against `psiVec`

* `psiSystem_eq`: the system is the rows `sysRow j l` with right sides `sysRhs j l`, `(j, l)` in order;
* `checkPsi_rows`: a passing `cs` satisfies every row `(j, l)`, `l < d_j`;
* `sysRow_dot`: a row against `psiVec` is `Σᵢ blockRow (psiBlock Rᵢ R_j) cᵢ dᵢ l`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch.NumField Risch.GC

/-- Row `(j, l)` of the trace equations. -/
def sysRow (F : FactorDeliverable) (Rs : List PQ) (j l : ℕ) : Array ℚ :=
  let ds := Rs.map (·.natDegree)
  let n := Rs.length
  let colOff := (List.range n).map fun i => ((ds.take i).map fun d => d * d).sum
  let nc := (ds.map fun d => d * d).sum
  let blks := (List.range n).map fun i => psiBlock F (Rs.getD i 0) (Rs.getD j 0)
  (List.range' 0 n).foldl (fun row i =>
    (List.range' 0 (ds.getD i 0 * ds.getD i 0)).foldl (fun row mk =>
      row.set! (colOff.getD i 0 + mk) ((((blks.getD i #[])[mk]?).getD #[])[l]?.getD 0)) row)
    (Array.replicate nc 0)

/-- Its right side `p_{l+1}(R_j)`. -/
def sysRhs (Rs : List PQ) (j l : ℕ) : ℚ :=
  let Rj := Rs.getD j 0
  let dj := Rj.natDegree
  (psGen id ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray dj (dj + 1))[l + 1]!

theorem psiSystem_eq (F : FactorDeliverable) (Rs : List PQ) :
    psiSystem F Rs = (List.range' 0 Rs.length).foldl (fun acc j =>
      (List.range' 0 (Rs.getD j 0).natDegree).foldl (fun acc l =>
        (acc.1.push (sysRow F Rs j l), acc.2.push (sysRhs Rs j l))) acc) (#[], #[]) := by
  unfold psiSystem
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

lemma foldl_push2 {α β γ : Type*} (L : List α) (f : α → β) (g : α → γ) :
    ∀ acc : Array β × Array γ, L.foldl (fun acc x => (acc.1.push (f x), acc.2.push (g x))) acc =
      (acc.1 ++ (L.map f).toArray, acc.2 ++ (L.map g).toArray) := by
  induction L with
  | nil => intro acc; simp
  | cons x L ih =>
    intro acc
    rw [List.foldl_cons, ih]
    refine Prod.ext ?_ ?_ <;> apply Array.ext' <;> simp

/-- The pairs `(row, right side)` in order. -/
def sysPairs (F : FactorDeliverable) (Rs : List PQ) : List (Array ℚ × ℚ) :=
  (List.range' 0 Rs.length).flatMap fun j =>
    (List.range' 0 (Rs.getD j 0).natDegree).map fun l => (sysRow F Rs j l, sysRhs Rs j l)

lemma psiSystem_pairs (F : FactorDeliverable) (Rs : List PQ) :
    psiSystem F Rs = (((sysPairs F Rs).map (·.1)).toArray, ((sysPairs F Rs).map (·.2)).toArray) := by
  rw [psiSystem_eq]
  have hstep : ∀ (J : List ℕ) (acc : Array (Array ℚ) × Array ℚ),
      J.foldl (fun acc j => (List.range' 0 (Rs.getD j 0).natDegree).foldl (fun acc l =>
        (acc.1.push (sysRow F Rs j l), acc.2.push (sysRhs Rs j l))) acc) acc =
      (acc.1 ++ ((J.flatMap fun j => (List.range' 0 (Rs.getD j 0).natDegree).map fun l =>
          (sysRow F Rs j l, sysRhs Rs j l)).map (·.1)).toArray,
       acc.2 ++ ((J.flatMap fun j => (List.range' 0 (Rs.getD j 0).natDegree).map fun l =>
          (sysRow F Rs j l, sysRhs Rs j l)).map (·.2)).toArray) := by
    intro J
    induction J with
    | nil => intro acc; simp
    | cons j J ih =>
      intro acc
      rw [List.foldl_cons, foldl_push2 _ (sysRow F Rs j) (sysRhs Rs j), ih]
      refine Prod.ext ?_ ?_ <;> apply Array.ext' <;> simp [List.flatMap_cons, List.map_append]
  rw [hstep]
  refine Prod.ext ?_ ?_ <;> apply Array.ext' <;> simp [sysPairs]


/-- A row against `x`, as `checkPsi` computes it. -/
def rowDot (row x : Array ℚ) : ℚ := ((List.range x.size).map fun c => row.getD c 0 * x.getD c 0).sum

/-- **A passing `cs` satisfies every row.** -/
theorem checkPsi_rows (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ))
    (hc : checkPsi F Rs cs = true) (j : ℕ) (hj : j < Rs.length) (l : ℕ) (hl : l < (Rs.getD j 0).natDegree) :
    rowDot (sysRow F Rs j l) (psiVec Rs cs) = sysRhs Rs j l := by
  simp only [checkPsi, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  obtain ⟨-, hrows⟩ := hc
  rw [psiSystem_pairs] at hrows
  have hmem : (sysRow F Rs j l, sysRhs Rs j l) ∈ sysPairs F Rs := by
    simp only [sysPairs, List.mem_flatMap, List.mem_range'_1, List.mem_map]
    exact ⟨j, ⟨by omega, by omega⟩, l, ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨r, hr, hrp⟩ := List.mem_iff_getElem.1 hmem
  have h := hrows r (by simpa using hr)
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hr, hrp, Option.map_some, Option.getD_some] at h
  simpa [rowDot, Array.getD_eq_getD_getElem?] using h


/-- Writing a block into the zeros after a prefix. -/
lemma inner_fold (A : List ℚ) (f : ℕ → ℚ) (z : ℕ) :
    ∀ m ≤ z, (List.range' 0 m).foldl (fun row mk => row.set! (A.length + mk) (f mk))
        (A ++ List.replicate z 0).toArray = (A ++ (List.range m).map f ++ List.replicate (z - m) 0).toArray := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range'_concat, List.foldl_append, ih (by omega)]
    simp only [zero_add, one_mul, List.foldl_cons, List.foldl_nil]
    apply Array.ext'
    rw [Array.toList_set!]
    obtain ⟨k, hk⟩ : ∃ k, z - m = k + 1 := ⟨z - m - 1, by omega⟩
    rw [hk, show z - (m + 1) = k by omega, List.replicate_succ, List.range_succ, List.map_append,
      List.map_singleton]
    have hlen : A.length + m = (A ++ List.map f (List.range m)).length := by simp
    rw [hlen, List.append_assoc, ← List.append_assoc A, List.set_append_right _ _ (le_refl _), Nat.sub_self,
      List.set_cons_zero]
    simp


/-- Row `(j, l)`'s entries for block `i`. -/
def rowBlock (F : FactorDeliverable) (Rs : List PQ) (j l i : ℕ) : List ℚ :=
  let ds := Rs.map (·.natDegree)
  (List.range (ds.getD i 0 * ds.getD i 0)).map fun mk =>
    ((((List.range Rs.length).map fun i => psiBlock F (Rs.getD i 0) (Rs.getD j 0)).getD i #[])[mk]?.getD #[])[l]?.getD 0

lemma sum_take_sq (ds : List ℕ) : ∀ t ≤ ds.length,
    ((ds.take t).map fun d => d * d).sum = ∑ i ∈ Finset.range t, ds.getD i 0 * ds.getD i 0 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [List.take_add_one, List.map_append, List.sum_append, ih (by omega), Finset.sum_range_succ,
      List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < ds.length by omega)]

/-- **Row `(j, l)` is its blocks, concatenated.** -/
theorem sysRow_eq (F : FactorDeliverable) (Rs : List PQ) (j l : ℕ) :
    sysRow F Rs j l = ((List.range Rs.length).flatMap (rowBlock F Rs j l)).toArray := by
  set ds := Rs.map (·.natDegree)
  set n := Rs.length
  have hdsn : ds.length = n := by simp [ds, n]
  have hlenB : ∀ i, (rowBlock F Rs j l i).length = ds.getD i 0 * ds.getD i 0 := fun i => by
    simp [rowBlock, ds]
  have hlenP : ∀ t, ((List.range t).flatMap (rowBlock F Rs j l)).length =
      ∑ i ∈ Finset.range t, ds.getD i 0 * ds.getD i 0 := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]; simp [hlenB]
  have hnc : (ds.map fun d => d * d).sum = ∑ i ∈ Finset.range n, ds.getD i 0 * ds.getD i 0 := by
    rw [← sum_take_sq ds n (by omega), List.take_of_length_le (by omega)]
  have hoff : ∀ t < n, ((List.range n).map fun i => ((ds.take i).map fun d => d * d).sum).getD t 0 =
      ((List.range t).flatMap (rowBlock F Rs j l)).length := by
    intro t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.getD_some, sum_take_sq ds t (by omega), hlenP]
  have key : ∀ t ≤ n, (List.range' 0 t).foldl (fun row i =>
      (List.range' 0 (ds.getD i 0 * ds.getD i 0)).foldl (fun row mk =>
        row.set! (((List.range n).map fun i => ((ds.take i).map fun d => d * d).sum).getD i 0 + mk)
          ((((((List.range n).map fun i => psiBlock F (Rs.getD i 0) (Rs.getD j 0)).getD i #[])[mk]?).getD #[])[l]?.getD 0)) row)
      (Array.replicate (ds.map fun d => d * d).sum 0) =
      ((List.range t).flatMap (rowBlock F Rs j l) ++
        List.replicate ((ds.map fun d => d * d).sum - ((List.range t).flatMap (rowBlock F Rs j l)).length) 0).toArray := by
    intro t
    induction t with
    | zero => intro _; apply Array.ext'; simp
    | succ t ih =>
      intro ht
      rw [List.range'_concat, List.foldl_append, ih (by omega)]
      simp only [zero_add, one_mul, List.foldl_cons, List.foldl_nil]
      rw [hoff t (by omega)]
      have hle : ∑ i ∈ Finset.range (t + 1), ds.getD i 0 * ds.getD i 0 ≤
          ∑ i ∈ Finset.range n, ds.getD i 0 * ds.getD i 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ht)
      rw [Finset.sum_range_succ] at hle
      rw [inner_fold _ _ _ _ (by rw [hlenP, hnc]; omega)]
      apply Array.ext'
      simp only [List.toList_toArray]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      congr 1
      congr 1
      rw [List.length_append, hlenB, hlenP]; omega
  have hfin := key n le_rfl
  rw [hlenP, ← hnc, Nat.sub_self, List.replicate_zero, List.append_nil] at hfin
  rw [← hfin]
  rfl

end Risch.AlgC.M2
