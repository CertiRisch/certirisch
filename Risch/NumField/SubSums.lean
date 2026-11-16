import Risch.NumField.Defs


/-!
# ADR 0033 N1: `subSums` as sub-list sums (proof helpers for S1b)
-/

namespace Risch.NumField

theorem mem_foldl_subSums_step (l : List ℕ) (acc : List ℕ) (x : ℕ) :
    x ∈ l.foldl (fun s d => (s ++ s.map (· + d)).dedup) acc ↔
      ∃ a ∈ acc, ∃ l' : List ℕ, l'.Sublist l ∧ x = a + l'.sum := by
  induction l generalizing acc with
  | nil => simp [List.sublist_nil]
  | cons d l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mem_dedup, List.mem_append, List.mem_map, List.sublist_cons_iff]
    constructor
    · rintro ⟨b, hb | ⟨a, ha, rfl⟩, l', hl', rfl⟩
      · exact ⟨b, hb, l', Or.inl hl', rfl⟩
      · exact ⟨a, ha, d :: l', Or.inr ⟨l', rfl, hl'⟩, by simp; omega⟩
    · rintro ⟨a, ha, l', hl' | ⟨r, rfl, hr⟩, rfl⟩
      · exact ⟨a, Or.inl ha, l', hl', rfl⟩
      · exact ⟨a + d, Or.inr ⟨a, ha, rfl⟩, r, hr, by simp; omega⟩

theorem mem_subSums_iff (l : List ℕ) (x : ℕ) :
    x ∈ subSums l ↔ ∃ l' : List ℕ, l'.Sublist l ∧ l'.sum = x := by
  unfold subSums
  rw [mem_foldl_subSums_step]
  simp [eq_comm]

theorem sum_map_filter_eq {α : Type*} (L : List α) (f : α → ℕ) (p : α → Bool) :
    ((L.filter p).map f).sum = (L.map (fun i => if p i then f i else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih]

theorem sum_mem_subSums (l : List ℕ) (s : Finset (Fin l.length)) :
    (∑ i ∈ s, l.get i) ∈ subSums l := by
  rw [mem_subSums_iff]
  refine ⟨((List.finRange l.length).filter (fun i => decide (i ∈ s))).map l.get, ?_, ?_⟩
  · have h := (List.filter_sublist (p := fun i => decide (i ∈ s))
      (l := List.finRange l.length)).map l.get
    rwa [List.map_get_finRange] at h
  · rw [sum_map_filter_eq, ← Fin.sum_univ_def, ← Finset.sum_filter]
    simp

end Risch.NumField
