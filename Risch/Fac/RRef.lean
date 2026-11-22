import Risch.Fac.Hensel

/-!
# F1a: reduced row echelon form and the null space over `𝔽_p` (for ADR 0052 F-S1)

`rref` (F-D1) keeps an invariant (`RInv`): the null space is unchanged, each pivot row has `1` at
its pivot and every other row `0` there, and the rows below the pivots vanish on the processed
columns. From it, `nullspace` (F-D1) returns vectors in the null space (`nullspace_mem`) that span
it (`nullspace_span`). GCL Algorithm 8.5 (p. 353) computes the same basis.

Vectors are functions `ℕ → ZMod p` read on `[0, n)`; a row `row` acts by
`dotR row n v = Σ_{k<n} row[k] v k`.
-/

open Polynomial CompPoly Risch.GC Risch.NumField

namespace Risch.AlgC

theorem getD_set {α : Type*} (l : List α) (i j : ℕ) (a d : α) :
    (l.set i a).getD j d = if i = j ∧ i < l.length then a else l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hij : i = j
  · subst hij
    by_cases hl : i < l.length
    · rw [List.getElem?_set_self hl, iteP ⟨rfl, hl⟩]; rfl
    · rw [iteN (fun h => hl h.2), List.getElem?_set, iteP rfl, iteN hl,
        List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_set_ne hij, iteN (fun h => hij h.1)]

theorem getD_range_map_gen {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (i : ℕ) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · rw [List.getD_eq_default]; simpa using hi

section RRef

variable (p : ℕ) [Fact p.Prime]

/-- Entry `(i, k)` of a list matrix (`0` outside). -/
def ent (M : List (List (ZMod p))) (i k : ℕ) : ZMod p := (M.getD i []).getD k 0

/-- A row against a vector, on columns `[0, n)`. -/
def dotR (row : List (ZMod p)) (n : ℕ) (v : ℕ → ZMod p) : ZMod p :=
  ∑ k ∈ Finset.range n, row.getD k 0 * v k

/-- `v` is in the null space of `M` (columns `[0, n)`). -/
def NullEq (M : List (List (ZMod p))) (n : ℕ) (v : ℕ → ZMod p) : Prop :=
  ∀ i < M.length, dotR p (M.getD i []) n v = 0

/-- `rref`'s step, verbatim (F-D1). -/
def rrefStep (ncols : ℕ) (st : List (List (ZMod p)) × List ℕ) (c : ℕ) :
    List (List (ZMod p)) × List ℕ :=
  let (M, piv) := st
  let r := piv.length
  match ((List.range M.length).filter (r ≤ ·)).find? (fun i => (M.getD i []).getD c 0 != 0) with
  | none => (M, piv)
  | some i =>
    let rowI := M.getD i []
    let inv := (rowI.getD c 0)⁻¹
    let rowN := rowI.map (inv * ·)
    let M1 := (M.set i (M.getD r [])).set r rowN
    let M2 := (List.range M1.length).map fun j =>
      if j = r then rowN else
        let rj := M1.getD j []
        let f := rj.getD c 0
        (List.range ncols).map fun k => rj.getD k 0 - f * rowN.getD k 0
    (M2, piv ++ [c])

theorem rref_eq (A : List (List (ZMod p))) (ncols : ℕ) :
    rref p A ncols = (List.range ncols).foldl (rrefStep p ncols) (A, []) := rfl

/-- The invariant of `rref` after the columns `[0, c)`. -/
structure RInv (A : List (List (ZMod p))) (n c : ℕ) (st : List (List (ZMod p)) × List ℕ) :
    Prop where
  null : ∀ v, NullEq p st.1 n v ↔ NullEq p A n v
  len : st.1.length = A.length
  rle : st.2.length ≤ st.1.length
  pivlt : ∀ q ∈ st.2, q < c
  nodup : st.2.Nodup
  unit : ∀ i < st.2.length, ∀ i' < st.1.length,
    ent p st.1 i' (st.2.getD i 0) = if i' = i then 1 else 0
  zero : ∀ i', st.2.length ≤ i' → i' < st.1.length → ∀ c' < c, ent p st.1 i' c' = 0

theorem rinv_init (A : List (List (ZMod p))) (n : ℕ) : RInv p A n 0 (A, []) where
  null _ := Iff.rfl
  len := rfl
  rle := by simp
  pivlt := by simp
  nodup := List.nodup_nil
  unit := by simp
  zero := by simp

theorem getD_map_mul (l : List (ZMod p)) (a : ZMod p) (k : ℕ) :
    (l.map (a * ·)).getD k 0 = a * l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp

theorem dotR_map_sub (x y : List (ZMod p)) (f : ZMod p) (n : ℕ) (v : ℕ → ZMod p) :
    dotR p ((List.range n).map fun k => x.getD k 0 - f * y.getD k 0) n v =
      dotR p x n v - f * dotR p y n v := by
  simp only [dotR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_range_map_gen, iteP (Finset.mem_range.1 hk)]; ring

theorem dotR_map_mul (x : List (ZMod p)) (a : ZMod p) (n : ℕ) (v : ℕ → ZMod p) :
    dotR p (x.map (a * ·)) n v = a * dotR p x n v := by
  simp only [dotR, Finset.mul_sum, getD_map_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **`rref`'s step keeps the invariant.** -/
theorem rinv_step (A : List (List (ZMod p))) (n c : ℕ) (hc : c < n)
    (st : List (List (ZMod p)) × List ℕ) (h : RInv p A n c st) :
    RInv p A n (c + 1) (rrefStep p n st c) := by
  obtain ⟨M, piv⟩ := st
  simp only [rrefStep]
  split
  · rename_i hnone
    have hz : ∀ i, piv.length ≤ i → i < M.length → ent p M i c = 0 := by
      intro i h1 h2
      have := List.find?_eq_none.1 hnone i (by simp [List.mem_filter, h1, h2])
      simpa [ent] using this
    exact { null := h.null, len := h.len, rle := h.rle,
            pivlt := fun q hq => Nat.lt_succ_of_lt (h.pivlt q hq), nodup := h.nodup,
            unit := h.unit,
            zero := fun i' h1 h2 c' hc' => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h3 | rfl
              · exact h.zero i' h1 h2 c' h3
              · exact hz i' h1 h2 }
  · rename_i i hi
    obtain ⟨hpred, hmem⟩ := List.find?_some hi, List.mem_of_find?_eq_some hi
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    obtain ⟨hiM, hri⟩ := hmem
    simp only [bne_iff_ne, ne_eq] at hpred
    set r := piv.length with hr
    set rowI := M.getD i [] with hrowI
    set inv := (rowI.getD c 0)⁻¹ with hinv
    set rowN := rowI.map (inv * ·) with hrowN
    set M1 := (M.set i (M.getD r [])).set r rowN with hM1
    have hrM : r < M.length := lt_of_le_of_lt hri hiM
    have hM1l : M1.length = M.length := by simp [hM1]
    have hM1g : ∀ j, M1.getD j [] =
        if j = r then rowN else if j = i then M.getD r [] else M.getD j [] := by
      intro j
      rw [hM1, getD_set, getD_set, List.length_set]
      by_cases hjr : j = r
      · rw [iteP ⟨hjr.symm, hrM⟩, iteP hjr]
      · rw [iteN (fun h' => hjr h'.1.symm), iteN hjr]
        by_cases hji : j = i
        · rw [iteP ⟨hji.symm, hiM⟩, iteP hji]
        · rw [iteN (fun h' => hji h'.1.symm), iteN hji]
    have hN : ∀ k, rowN.getD k 0 = inv * ent p M i k := fun k => getD_map_mul p _ _ _
    have hNc : rowN.getD c 0 = 1 := by
      rw [hN, hinv]; exact inv_mul_cancel₀ hpred
    have hinv0 : inv ≠ 0 := inv_ne_zero hpred
    set M2 := (List.range M1.length).map fun j =>
      if j = r then rowN else
        (List.range n).map fun k => (M1.getD j []).getD k 0 - (M1.getD j []).getD c 0 * rowN.getD k 0
      with hM2
    show RInv p A n (c + 1) (M2, piv ++ [c])
    have hM2l : M2.length = M.length := by simp [hM2, hM1l]
    have hM2g : ∀ j < M.length, M2.getD j [] = if j = r then rowN else
        (List.range n).map fun k => ent p M1 j k - ent p M1 j c * rowN.getD k 0 := by
      intro j hj; rw [hM2, getD_range_map_gen, iteP (by rwa [hM1l])]; rfl
    have hent1 : ∀ j k, ent p M1 j k =
        if j = r then rowN.getD k 0 else if j = i then ent p M r k else ent p M j k := by
      intro j k; unfold ent; rw [hM1g]; split_ifs <;> rfl
    have hent2 : ∀ j < M.length, ∀ k < n, ent p M2 j k =
        if j = r then rowN.getD k 0 else ent p M1 j k - ent p M1 j c * rowN.getD k 0 := by
      intro j hj k hk
      show (M2.getD j []).getD k 0 = _
      rw [hM2g j hj]
      split_ifs
      · rfl
      · rw [getD_range_map_gen, iteP hk]
    -- the zero facts below the old pivots
    have hzi : ∀ c' < c, ent p M i c' = 0 := fun c' hc' => h.zero i hri hiM c' hc'
    have hNz : ∀ c' < c, rowN.getD c' 0 = 0 := fun c' hc' => by rw [hN, hzi c' hc', mul_zero]
    refine ⟨?_, by rw [hM2l, h.len], ?_, ?_, ?_, ?_, ?_⟩
    · -- the null space
      intro v
      rw [← h.null v]
      have hd2 : ∀ j < M.length, dotR p (M2.getD j []) n v = if j = r then
          inv * dotR p (M.getD i []) n v else
          dotR p (M1.getD j []) n v - ent p M1 j c * (inv * dotR p (M.getD i []) n v) := by
        intro j hj
        rw [hM2g j hj]
        split_ifs
        · exact dotR_map_mul p _ _ _ _
        · rw [show (fun k => ent p M1 j k - ent p M1 j c * rowN.getD k 0) =
              fun k => (M1.getD j []).getD k 0 - ent p M1 j c * rowN.getD k 0 from rfl,
            dotR_map_sub, hrowN, dotR_map_mul]
      have hd1 : ∀ j, dotR p (M1.getD j []) n v = if j = r then inv * dotR p (M.getD i []) n v
          else if j = i then dotR p (M.getD r []) n v else dotR p (M.getD j []) n v := by
        intro j; rw [hM1g]; split_ifs
        · exact dotR_map_mul p _ _ _ _
        · rfl
        · rfl
      constructor
      · intro hz0 j hj
        have hz : ∀ j < M.length, dotR p (M2.getD j []) n v = 0 :=
          fun j hj => hz0 j (hM2l ▸ hj)
        have hdi : dotR p (M.getD i []) n v = 0 := by
          have := hz r hrM; rw [hd2 r hrM, iteP rfl] at this
          exact (mul_eq_zero.1 this).resolve_left hinv0
        by_cases hjr : j = r
        · subst hjr
          by_cases hir : i = r
          · rw [← hir]; exact hdi
          · have := hz i hiM
            rw [hd2 i hiM, iteN hir, hd1, iteN hir, iteP rfl, hdi, mul_zero, mul_zero,
              sub_zero] at this
            exact this
        · by_cases hji : j = i
          · rw [hji]; exact hdi
          · have := hz j hj
            rw [hd2 j hj, iteN hjr, hd1, iteN hjr, iteN hji, hdi, mul_zero, mul_zero,
              sub_zero] at this
            exact this
      · intro hz j hj0
        have hj : j < M.length := hM2l ▸ hj0
        show dotR p (M2.getD j []) n v = 0
        rw [hd2 j hj, hd1, hz i hiM, hz r hrM, hz j hj]
        split_ifs <;> simp
    · simp only [List.length_append, List.length_singleton, hM2l]; omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact Nat.lt_succ_of_lt (h.pivlt q hq)
      · rw [List.mem_singleton.1 hq]; exact Nat.lt_succ_self c
    · refine List.nodup_append.2 ⟨h.nodup, List.nodup_singleton c, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.1 hb]
      exact (Nat.ne_of_lt (h.pivlt a ha))
    · -- the unit property
      intro i0 hi0 j hj0
      have hj : j < M.length := hM2l ▸ hj0
      show ent p M2 j _ = _
      simp only [List.length_append, List.length_singleton] at hi0
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi0 with hi0 | rfl
      · have hq : (piv ++ [c]).getD i0 0 = piv.getD i0 0 := by
          rw [List.getD_append _ _ _ _ hi0]
        rw [hq]
        set q := piv.getD i0 0 with hqd
        have hqm : q ∈ piv := by
          rw [hqd, List.getD_eq_getElem _ _ hi0]; exact List.getElem_mem hi0
        have hqc : q < c := h.pivlt q hqm
        rw [hent2 j hj q (by omega), hNz q hqc]
        have hri0 : r ≠ i0 := by omega
        have hii0 : i ≠ i0 := by omega
        by_cases hjr : j = r
        · rw [iteP hjr, iteN (by rw [hjr]; exact hri0)]
        · rw [iteN hjr, mul_zero, sub_zero, hent1, iteN hjr]
          by_cases hjI : j = i
          · rw [iteP hjI, h.unit i0 hi0 r hrM, iteN hri0, iteN (by rw [hjI]; exact hii0)]
          · rw [iteN hjI, h.unit i0 hi0 j hj]
      · have hq : (piv ++ [c]).getD piv.length 0 = c := by
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
        rw [hq, hent2 j hj c hc, hNc]
        by_cases hjr : j = r
        · rw [iteP hjr, iteP hjr]
        · rw [iteN hjr, iteN hjr, mul_one, sub_self]
    · -- the zero property
      intro i' h1 h20 c' hc'
      have h2 : i' < M.length := hM2l ▸ h20
      have h1' : r + 1 ≤ i' := by simpa [hr] using h1
      have hi'r : i' ≠ r := by omega
      show ent p M2 i' c' = 0
      rw [hent2 i' h2 c' (by omega), iteN hi'r]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
      · rw [hNz c' hc', mul_zero, sub_zero, hent1, iteN hi'r]
        split_ifs
        · exact h.zero r le_rfl hrM c' hc'
        · exact h.zero i' (by show piv.length ≤ i'; omega) h2 c' hc'
      · rw [hNc, mul_one, sub_self]

end RRef

end Risch.AlgC
