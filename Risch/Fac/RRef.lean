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

/-- After all `n` columns, the invariant holds with every column processed. -/
theorem rinv_rref (A : List (List (ZMod p))) (n : ℕ) : RInv p A n n (rref p A n) := by
  rw [rref_eq]
  suffices ∀ m ≤ n, RInv p A n m ((List.range m).foldl (rrefStep p n) (A, [])) from this n le_rfl
  intro m
  induction m with
  | zero => intro _; exact rinv_init p A n
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rinv_step p A n m (by omega) _ (ih (by omega))

/-- A list sum over a filtered range is a sum of `if`s. -/
theorem sum_filter_range {M : Type*} [AddCommMonoid M] (q : ℕ → Bool) (f : ℕ → M) (n : ℕ) :
    (((List.range n).filter q).map f).sum = ∑ k ∈ Finset.range n, if q k then f k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases hq : q n <;> simp [List.filter, hq]

/-- `nullspace`'s vector for the free column `j` (F-D1's body). -/
def nsVec (M : List (List (ZMod p))) (piv : List ℕ) (ncols j : ℕ) : List (ZMod p) :=
  (List.range ncols).map fun k =>
    if k = j then 1 else
    match piv.idxOf? k with
    | some i => -((M.getD i []).getD j 0)
    | none => 0

/-- The free columns. -/
def nsFree (piv : List ℕ) (ncols : ℕ) : List ℕ :=
  (List.range ncols).filter (fun j => !piv.contains j)

theorem nullspace_eq (A : List (List (ZMod p))) (n : ℕ) :
    nullspace p A n = (nsFree (rref p A n).2 n).map (nsVec p (rref p A n).1 (rref p A n).2 n) := by
  unfold nullspace nsFree nsVec
  rcases rref p A n with ⟨M, piv⟩
  rfl

theorem pivot_facts (piv : List ℕ) (hnd : piv.Nodup) :
    (∀ k i, piv.idxOf? k = some i → i < piv.length ∧ piv.getD i 0 = k) ∧
    (∀ i < piv.length, piv.idxOf? (piv.getD i 0) = some i) ∧
    (∀ k ∈ piv, ∃ i < piv.length, piv.getD i 0 = k) ∧
    (∀ i < piv.length, ∀ i' < piv.length, piv.getD i 0 = piv.getD i' 0 → i = i') := by
  refine ⟨fun k i h => ?_, fun i hi => ?_, fun k hk => ?_, fun i hi i' hi' h => ?_⟩
  · obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 h
    exact ⟨hl, by rw [List.getD_eq_getElem _ _ hl]; exact he⟩
  · rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, by rw [List.getD_eq_getElem _ _ hi], fun j hj h' => ?_⟩
    rw [List.getD_eq_getElem _ _ hi] at h'
    exact absurd ((List.Nodup.getElem_inj_iff hnd).1 h') (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
    exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h

/-- The entries of `nsVec` on `[0, n)`. -/
theorem nsVec_getD (M : List (List (ZMod p))) (piv : List ℕ) (hnd : piv.Nodup) (n j k : ℕ)
    (hk : k < n) :
    (nsVec p M piv n j).getD k 0 = if k = j then 1 else
      if k ∈ piv then -ent p M (piv.idxOf k) j else 0 := by
  rw [nsVec, getD_range_map_gen, iteP hk]
  split_ifs with hkj hkp
  · rfl
  · have : piv.idxOf? k = some (piv.idxOf k) := by
      rw [List.idxOf?_eq_some_iff]
      have hl := List.idxOf_lt_length_iff.2 hkp
      exact ⟨hl, List.getElem_idxOf hl, fun j hj h' => by
        have := (List.Nodup.getElem_inj_iff hnd (hi := by omega) (hj := hl)).1
          (h'.trans (List.getElem_idxOf hl).symm)
        omega⟩
    rw [this]; rfl
  · rw [(List.idxOf?_eq_none_iff).2 hkp]

/-- In a pivot row, the entries at pivot columns: `1` at its own pivot, `0` at the others. -/
theorem ent_piv (A : List (List (ZMod p))) (n : ℕ) (I : RInv p A n n (rref p A n)) (i0 : ℕ)
    (hi0 : i0 < (rref p A n).2.length) (k : ℕ) (hk : k ∈ (rref p A n).2) :
    ent p (rref p A n).1 i0 k = if k = (rref p A n).2.getD i0 0 then 1 else 0 := by
  obtain ⟨-, -, hmem, hinj⟩ := pivot_facts (rref p A n).2 I.nodup
  obtain ⟨i, hi, rfl⟩ := hmem k hk
  rw [I.unit i hi i0 (by have := I.rle; omega)]
  by_cases h : i0 = i
  · rw [iteP h, iteP (by rw [h])]
  · rw [iteN h, iteN (fun h' => h (hinj i0 hi0 i hi h'.symm))]

/-- **`nullspace` is sound:** its vectors lie in the null space. -/
theorem nullspace_mem (A : List (List (ZMod p))) (n : ℕ) :
    ∀ w ∈ nullspace p A n, NullEq p A n (fun k => w.getD k 0) := by
  intro w hw
  have I := rinv_rref p A n
  rw [nullspace_eq, List.mem_map] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  rw [nsFree, List.mem_filter, List.mem_range] at hj
  obtain ⟨hjn, hjc⟩ := hj
  set M := (rref p A n).1 with hM
  set piv := (rref p A n).2 with hpiv
  have hjp : j ∉ piv := by simpa using hjc
  have hmem0 : ∀ i0 < piv.length, piv.getD i0 0 ∈ piv ∧ piv.getD i0 0 < n := fun i0 hi0 => by
    have hm : piv.getD i0 0 ∈ piv := by rw [List.getD_eq_getElem _ _ hi0]; exact List.getElem_mem hi0
    exact ⟨hm, I.pivlt _ hm⟩
  have hidx : ∀ i0 < piv.length, piv.idxOf (piv.getD i0 0) = i0 := fun i0 hi0 => by
    rw [List.getD_eq_getElem _ _ hi0]; exact List.Nodup.idxOf_getElem I.nodup i0 hi0
  rw [← I.null]
  intro i0 hi0
  unfold dotR
  by_cases hr : i0 < piv.length
  · obtain ⟨hpm, hpn⟩ := hmem0 i0 hr
    have hterm : ∀ k ∈ Finset.range n, (M.getD i0 []).getD k 0 * (nsVec p M piv n j).getD k 0 =
        (if k = j then ent p M i0 j else 0) + (if k = piv.getD i0 0 then -ent p M i0 j else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [nsVec_getD p M piv I.nodup n j k hk]
      change ent p M i0 k * _ = _
      by_cases hkj : k = j
      · have hk0 : k ≠ piv.getD i0 0 := fun h => hjp (hkj ▸ h ▸ hpm)
        rw [iteP hkj, iteP hkj, iteN hk0, mul_one, add_zero, hkj]
      · rw [iteN hkj, iteN hkj, zero_add]
        by_cases hkp : k ∈ piv
        · rw [iteP hkp, ent_piv p A n I i0 hr k hkp]
          by_cases hk0 : k = piv.getD i0 0
          · rw [iteP hk0, iteP hk0, one_mul, hk0, hidx i0 hr]
          · rw [iteN hk0, iteN hk0, zero_mul]
        · rw [iteN hkp, iteN (fun h => hkp (by rw [h]; exact hpm)), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      iteP (Finset.mem_range.2 hjn), iteP (Finset.mem_range.2 hpn), add_neg_cancel]
  · apply Finset.sum_eq_zero
    intro k hk
    have : ent p M i0 k = 0 := I.zero i0 (Nat.le_of_not_lt hr) hi0 k (Finset.mem_range.1 hk)
    change ent p M i0 k * _ = 0
    rw [this, zero_mul]

/-- **`nullspace` spans:** every vector in the null space is the combination, with its own
free coordinates as coefficients, of `nullspace`'s vectors (on `[0, n)`). -/
theorem nullspace_span (A : List (List (ZMod p))) (n : ℕ) (v : ℕ → ZMod p) (hv : NullEq p A n v) :
    ∀ k < n, v k = ((nsFree (rref p A n).2 n).map fun j =>
      v j * (nsVec p (rref p A n).1 (rref p A n).2 n j).getD k 0).sum := by
  intro k hk
  have I := rinv_rref p A n
  set M := (rref p A n).1 with hM
  set piv := (rref p A n).2 with hpiv
  have hv' : NullEq p M n v := (I.null v).2 hv
  rw [nsFree, sum_filter_range]
  have hc : ∀ j, ((!piv.contains j) = true) ↔ j ∉ piv := fun j => by simp
  by_cases hkp : k ∈ piv
  · obtain ⟨-, -, hmem, -⟩ := pivot_facts piv I.nodup
    obtain ⟨i0, hi0, hk0⟩ := hmem k hkp
    have hidx : piv.idxOf k = i0 := by
      rw [← hk0, List.getD_eq_getElem _ _ hi0]; exact List.Nodup.idxOf_getElem I.nodup i0 hi0
    have hrow := hv' i0 (lt_of_lt_of_le hi0 I.rle)
    unfold dotR at hrow
    have hsplit : ∀ k' ∈ Finset.range n, (M.getD i0 []).getD k' 0 * v k' =
        (if (!piv.contains k') = true then ent p M i0 k' * v k' else 0) +
          (if k' = k then v k' else 0) := by
      intro k' _
      change ent p M i0 k' * v k' = _
      by_cases hk'p : k' ∈ piv
      · rw [iteN (by rw [hc]; exact not_not.2 hk'p), zero_add, ent_piv p A n I i0 hi0 k' hk'p, ← hk0]
        by_cases h' : k' = piv.getD i0 0
        · rw [iteP h', iteP h', one_mul]
        · rw [iteN h', iteN h', zero_mul]
      · rw [iteP ((hc k').2 hk'p), iteN (fun h => hk'p (by rw [h]; exact hkp)), add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      iteP (Finset.mem_range.2 hk)] at hrow
    have hterm : ∀ j ∈ Finset.range n, (if (!piv.contains j) = true then
        v j * (nsVec p M piv n j).getD k 0 else 0) =
        -(if (!piv.contains j) = true then ent p M i0 j * v j else 0) := by
      intro j _
      by_cases hj : (!piv.contains j) = true
      · have hjp := (hc j).1 hj
        rw [iteP hj, iteP hj, nsVec_getD p M piv I.nodup n j k hk,
          iteN (fun h => hjp (by rw [← h]; exact hkp)), iteP hkp, hidx]
        ring
      · rw [iteN hj, iteN hj, neg_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    linear_combination hrow
  · have hterm : ∀ j ∈ Finset.range n, (if (!piv.contains j) = true then
        v j * (nsVec p M piv n j).getD k 0 else 0) = if k = j then v j else 0 := by
      intro j _
      rw [nsVec_getD p M piv I.nodup n j k hk, iteN hkp]
      by_cases hkj : k = j
      · rw [iteP hkj, iteP hkj, iteP ((hc j).2 (by rw [← hkj]; exact hkp)), mul_one]
      · rw [iteN hkj, iteN hkj]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, iteP (Finset.mem_range.2 hk)]

end RRef

end Risch.AlgC
