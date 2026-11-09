import Risch.Build.Builder

/-!
# ADR 0008, S5: the visiting order

Facts about `e.subterms` and `visitOrder e` that totality needs: the subterms are distinct and
listed children first; `visitOrder e` lists every position exactly once, children first. Untrusted
helpers of the order (`dedupKeep`) get their membership and order lemmas here.
-/

namespace Risch.Build

open Risch

/-! ## Children first -/

/-- Every listed expression's children are listed before it. -/
def ChildrenFirstE (l : List Expr) : Prop :=
  ∀ i (hi : i < l.length), ∀ c ∈ l[i].children, c ∈ l.take i

theorem ChildrenFirstE.ins {l : List Expr} (h : ChildrenFirstE l) {e : Expr}
    (hc : ∀ c ∈ e.children, c ∈ l) : ChildrenFirstE (Expr.ins e l) := by
  unfold Expr.ins
  split_ifs with he
  · exact h
  · intro i hi c hci
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [List.getElem_append_left hi'] at hci
      rw [List.take_append_of_le_length hi'.le]
      exact h i hi' c hci
    · rw [List.getElem_append_right (le_refl _)] at hci
      simp only [Nat.sub_self, List.getElem_cons_zero] at hci
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
      exact hc c hci

theorem Expr.nodup_ins {l : List Expr} (h : l.Nodup) (e : Expr) : (Expr.ins e l).Nodup := by
  unfold Expr.ins
  split_ifs with he
  · exact h
  · exact List.nodup_append.mpr ⟨h, List.nodup_singleton e, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; rintro rfl; exact he ha⟩

theorem Expr.nodup_post (e : Expr) : ∀ acc : List Expr, acc.Nodup → (e.post acc).Nodup := by
  induction e with
  | x | rat _ => intro acc h; exact Expr.nodup_ins h _
  | add a b iha ihb | mul a b iha ihb => intro acc h; exact Expr.nodup_ins (ihb _ (iha _ h)) _
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h; exact Expr.nodup_ins (ih _ h) _

theorem Expr.nodup_subterms (e : Expr) : e.subterms.Nodup :=
  Expr.nodup_post e [] List.nodup_nil

theorem Expr.childrenFirst_post (e : Expr) :
    ∀ acc : List Expr, ChildrenFirstE acc → ChildrenFirstE (e.post acc) := by
  induction e with
  | x | rat _ => intro acc h; exact h.ins (by simp [Expr.children])
  | add a b iha ihb | mul a b iha ihb =>
    intro acc h
    refine (ihb _ (iha _ h)).ins ?_
    simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · rw [Expr.mem_post]; exact .inl ((Expr.mem_post _ _).mpr (.inr (Expr.mem_allSub_self _)))
    · rw [Expr.mem_post]; exact .inr (Expr.mem_allSub_self _)
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h
    refine (ih _ h).ins ?_
    simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    rw [Expr.mem_post]; exact .inr (Expr.mem_allSub_self _)

theorem Expr.childrenFirst_subterms (e : Expr) : ChildrenFirstE e.subterms :=
  Expr.childrenFirst_post e [] (fun i hi => absurd hi (Nat.not_lt_zero _))

/-- In the subterm list, a child's position is smaller than its parent's. -/
theorem posOf_child_lt {e : Expr} {p : ℕ} (hp : p < e.subterms.length) {c : Expr}
    (hc : c ∈ e.subterms[p].children) : posOf e.subterms c < p := by
  have hm := Expr.childrenFirst_subterms e p hp c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  unfold posOf
  rw [(Expr.nodup_subterms e).idxOf_getElem]
  exact lt_of_lt_of_le hj (Nat.min_le_left _ _)

/-! ## Positions in children-first order -/

/-- A list of positions is **children first** if each listed position's children (by `posOf`)
are listed before it. -/
def ChildrenFirst (sub : List Expr) (l : List ℕ) : Prop :=
  ∀ i (hi : i < l.length), ∀ c ∈ (sub.getD l[i] .x).children, posOf sub c ∈ l.take i

theorem ChildrenFirst.append {sub : List Expr} {l₁ l₂ : List ℕ} (h₁ : ChildrenFirst sub l₁)
    (h₂ : ChildrenFirst sub l₂) : ChildrenFirst sub (l₁ ++ l₂) := by
  intro i hi c hc
  by_cases hi1 : i < l₁.length
  · rw [List.getElem_append_left hi1] at hc
    rw [List.take_append_of_le_length hi1.le]
    exact h₁ i hi1 c hc
  · push_neg at hi1
    rw [List.length_append] at hi
    rw [List.getElem_append_right hi1] at hc
    have := h₂ (i - l₁.length) (by omega) c hc
    rw [List.take_append, List.mem_append]
    right
    have hmin : i - l₁.length = i - l₁.length := rfl
    simpa [Nat.sub_eq_iff_eq_add] using this

theorem ChildrenFirst.flatMap {sub : List Expr} {α : Type} (l : List α) (f : α → List ℕ)
    (h : ∀ a ∈ l, ChildrenFirst sub (f a)) : ChildrenFirst sub (l.flatMap f) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The range of positions, in index order, is children first. -/
theorem childrenFirst_range (e : Expr) :
    ChildrenFirst e.subterms (List.range e.subterms.length) := by
  intro i hi c hc
  rw [List.length_range] at hi
  rw [List.getElem_range] at hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hc
  rw [List.take_range, List.mem_range]
  exact lt_min (posOf_child_lt hi hc) ((posOf_child_lt hi hc).trans hi)

/-- A subterm's own subterms, as positions of `e.subterms`, are children first. -/
theorem childrenFirst_sub_subterms {e s : Expr} (hs : s ∈ e.subterms) :
    ChildrenFirst e.subterms (s.subterms.map (posOf e.subterms)) := by
  intro i hi c hc
  rw [List.length_map] at hi
  rw [List.getElem_map] at hc
  have hmem : s.subterms[i] ∈ e.subterms := by
    rw [Expr.mem_subterms] at hs ⊢
    exact Expr.allSub_trans (Expr.mem_subterms.mp (List.getElem_mem hi)) hs
  rw [List.getD_eq_getElem?_getD, getElem?_posOf hmem, Option.getD_some] at hc
  rw [← List.map_take]
  exact List.mem_map_of_mem (Expr.childrenFirst_subterms s i hi c hc)

/-! ## `dedupKeep` -/

theorem dedupKeep_foldl_mem (l acc : List ℕ) (x : ℕ) :
    x ∈ l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    split_ifs with ha
    · simp only [List.mem_cons]; constructor
      · rintro (h | h); exact .inl h; exact .inr (.inr h)
      · rintro (h | rfl | h); exact .inl h; exact .inl ha; exact .inr h
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]; tauto

theorem mem_dedupKeep {l : List ℕ} {x : ℕ} : x ∈ dedupKeep l ↔ x ∈ l := by
  unfold dedupKeep; rw [dedupKeep_foldl_mem]; simp

theorem dedupKeep_foldl_nodup (l acc : List ℕ) (h : acc.Nodup) :
    (l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    split_ifs with ha
    · exact h
    · exact List.nodup_append.mpr ⟨h, List.nodup_singleton a, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; rintro rfl; exact ha hx⟩

theorem nodup_dedupKeep (l : List ℕ) : (dedupKeep l).Nodup :=
  dedupKeep_foldl_nodup l [] List.nodup_nil

theorem dedupKeep_foldl_cf {sub : List Expr} (l acc : List ℕ) (hacc : ChildrenFirst sub acc)
    (hl : ∀ i (hi : i < l.length), ∀ c ∈ (sub.getD l[i] .x).children,
      posOf sub c ∈ acc ∨ posOf sub c ∈ l.take i) :
    ChildrenFirst sub (l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    rw [List.foldl_cons]
    have ha0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.not_mem_nil, or_false] at ha0
    apply ih
    · split_ifs with ha
      · exact hacc
      · intro i hi c hc
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [List.getElem_append_left hi'] at hc
          rw [List.take_append_of_le_length hi'.le]
          exact hacc i hi' c hc
        · rw [List.getElem_append_right (le_refl _)] at hc
          simp only [Nat.sub_self, List.getElem_cons_zero] at hc
          rw [List.take_append_of_le_length (le_refl _), List.take_length]
          exact ha0 c hc
    · intro i hi c hc
      have := hl (i + 1) (by simp; omega) c (by simpa using hc)
      simp only [List.take_succ_cons, List.mem_cons] at this
      split_ifs with ha
      · rcases this with h | rfl | h
        · exact .inl h
        · exact .inl ha
        · exact .inr h
      · rcases this with h | rfl | h
        · exact .inl (List.mem_append_left _ h)
        · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact .inr h

/-- `dedupKeep` keeps a children-first list children first. -/
theorem ChildrenFirst.dedupKeep {sub : List Expr} {l : List ℕ} (h : ChildrenFirst sub l) :
    ChildrenFirst sub (dedupKeep l) :=
  dedupKeep_foldl_cf l [] (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i hi c hc => .inr (h i hi c hc))

/-! ## `visitOrder` -/

theorem visitOrder_mem (e : Expr) (baseFirst : Bool) (p : ℕ) :
    p ∈ visitOrder e baseFirst ↔ p < e.subterms.length := by
  unfold visitOrder
  cases baseFirst
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [mem_dedupKeep, List.mem_append, List.mem_range]
    constructor
    · rintro (h | h)
      · obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp h
        split at hb
        · rename_i s hs
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hb
          have hmem : s' ∈ e.subterms := by
            rw [Expr.mem_subterms] at hs' ⊢
            exact Expr.allSub_trans hs' (Expr.mem_subterms.mp (List.mem_of_getElem? hs))
          exact List.idxOf_lt_length_of_mem hmem
        · cases hb
      · exact h
    · exact .inr

theorem visitOrder_nodup (e : Expr) (baseFirst : Bool) : (visitOrder e baseFirst).Nodup := by
  unfold visitOrder
  cases baseFirst
  · exact List.nodup_range
  · exact nodup_dedupKeep _

theorem visitOrder_childrenFirst (e : Expr) (baseFirst : Bool) :
    ChildrenFirst e.subterms (visitOrder e baseFirst) := by
  unfold visitOrder
  cases baseFirst
  · exact childrenFirst_range e
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine ChildrenFirst.dedupKeep (ChildrenFirst.append ?_ (childrenFirst_range e))
    refine ChildrenFirst.flatMap _ _ fun p _ => ?_
    split
    · rename_i s hs
      exact childrenFirst_sub_subterms (List.mem_of_getElem? hs)
    · intro i hi; simp at hi

theorem visitOrder_length (e : Expr) (baseFirst : Bool) :
    (visitOrder e baseFirst).length = e.subterms.length := by
  have h1 := visitOrder_nodup e baseFirst
  have : (visitOrder e baseFirst).toFinset = Finset.range e.subterms.length := by
    ext p; simp [visitOrder_mem]
  rw [← List.toFinset_card_of_nodup h1, this, Finset.card_range]

end Risch.Build
