import Risch.Route.XYSound

/-!
# ADR 0014, R2: step arguments mention only earlier generators ((W), for K2/K3)

In a problem `toXY` computes, step `i`'s argument mentions only generators `< i`. The order
comes from `Expr.subterms` (children before parents), kept by `stepNodes`' filter; `tr` reaches
only the subterms visible from the argument, stopping at the table's keys.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub

/-! ## `subterms` lists children first, each once -/

/-- Every entry's proper subterms occur earlier. -/
def Closed (l : List Expr) : Prop :=
  ∀ (j : ℕ) (hj : j < l.length), ∀ s ∈ l[j].allSub, s = l[j] ∨ ∃ i < j, ∃ hi : i < l.length, l[i] = s

theorem closed_ins {acc : List Expr} (h : Closed acc) (z : Expr)
    (hx : ∀ s ∈ z.allSub, s = z ∨ s ∈ acc) : Closed (Expr.ins z acc) := by
  unfold Expr.ins
  split_ifs with hm
  · exact h
  · intro j hj s hs
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < acc.length
    · rw [List.getElem_append_left hjl] at hs ⊢
      rcases h j hjl s hs with h1 | ⟨i, hi, hil, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, hi, by simp; omega, by rw [List.getElem_append_left hil]⟩
    · have hje : j = acc.length := by omega
      subst hje
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hs ⊢
      rcases hx s hs with h1 | h1
      · exact Or.inl h1
      · obtain ⟨i, hil, rfl⟩ := List.getElem_of_mem h1
        exact Or.inr ⟨i, hil, by simp; omega, by rw [List.getElem_append_left hil]⟩

theorem nodup_ins {acc : List Expr} (h : acc.Nodup) (z : Expr) : (Expr.ins z acc).Nodup := by
  unfold Expr.ins; split_ifs with hm
  · exact h
  · exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, fun a ha b hb => by
      simp at hb; subst hb; exact fun h' => hm (h' ▸ ha)⟩

theorem closed_post : ∀ (e : Expr) (acc : List Expr), Closed acc → acc.Nodup →
    Closed (e.post acc) ∧ (e.post acc).Nodup := by
  intro e
  induction e with
  | x => intro acc h hn; exact ⟨closed_ins h _ (by simp [Expr.allSub]), nodup_ins hn _⟩
  | rat q => intro acc h hn; exact ⟨closed_ins h _ (by simp [Expr.allSub]), nodup_ins hn _⟩
  | add a b iha ihb =>
    intro acc h hn
    obtain ⟨h1, hn1⟩ := iha acc h hn
    obtain ⟨h2, hn2⟩ := ihb _ h1 hn1
    refine ⟨closed_ins h2 _ ?_, nodup_ins hn2 _⟩
    intro s hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact Or.inr ((Expr.mem_post b _).mpr (Or.inl ((Expr.mem_post a _).mpr (Or.inr hs))))
    · exact Or.inr ((Expr.mem_post b _).mpr (Or.inr hs))
    · exact Or.inl rfl
  | mul a b iha ihb =>
    intro acc h hn
    obtain ⟨h1, hn1⟩ := iha acc h hn
    obtain ⟨h2, hn2⟩ := ihb _ h1 hn1
    refine ⟨closed_ins h2 _ ?_, nodup_ins hn2 _⟩
    intro s hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact Or.inr ((Expr.mem_post b _).mpr (Or.inl ((Expr.mem_post a _).mpr (Or.inr hs))))
    · exact Or.inr ((Expr.mem_post b _).mpr (Or.inr hs))
    · exact Or.inl rfl
  | neg a iha => intro acc h hn; obtain ⟨h1, hn1⟩ := iha acc h hn
                 refine ⟨closed_ins h1 _ ?_, nodup_ins hn1 _⟩
                 intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · exact Or.inr ((Expr.mem_post a _).mpr (Or.inr hs))
                 · exact Or.inl rfl
  | inv a iha => intro acc h hn; obtain ⟨h1, hn1⟩ := iha acc h hn
                 refine ⟨closed_ins h1 _ ?_, nodup_ins hn1 _⟩
                 intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · exact Or.inr ((Expr.mem_post a _).mpr (Or.inr hs))
                 · exact Or.inl rfl
  | zpow a k iha => intro acc h hn; obtain ⟨h1, hn1⟩ := iha acc h hn
                    refine ⟨closed_ins h1 _ ?_, nodup_ins hn1 _⟩
                    intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                    rcases hs with hs | rfl
                    · exact Or.inr ((Expr.mem_post a _).mpr (Or.inr hs))
                    · exact Or.inl rfl
  | exp a iha => intro acc h hn; obtain ⟨h1, hn1⟩ := iha acc h hn
                 refine ⟨closed_ins h1 _ ?_, nodup_ins hn1 _⟩
                 intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · exact Or.inr ((Expr.mem_post a _).mpr (Or.inr hs))
                 · exact Or.inl rfl
  | log a iha => intro acc h hn; obtain ⟨h1, hn1⟩ := iha acc h hn
                 refine ⟨closed_ins h1 _ ?_, nodup_ins hn1 _⟩
                 intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · exact Or.inr ((Expr.mem_post a _).mpr (Or.inr hs))
                 · exact Or.inl rfl

theorem closed_subterms (e : Expr) : Closed e.subterms ∧ e.subterms.Nodup :=
  closed_post e [] (by intro j hj; simp at hj) List.nodup_nil

/-- `Closed`, for the subterms satisfying `p`. -/
def ClosedP (p : Expr → Bool) (l : List Expr) : Prop :=
  ∀ (j : ℕ) (hj : j < l.length), ∀ s ∈ l[j].allSub, p s = true →
    s = l[j] ∨ ∃ i < j, ∃ hi : i < l.length, l[i] = s

theorem closedP_of_closed (p : Expr → Bool) {l : List Expr} (h : Closed l) : ClosedP p l :=
  fun j hj s hs _ => h j hj s hs

theorem closedP_filter (p : Expr → Bool) : ∀ l : List Expr, ClosedP p l → ClosedP p (l.filter p) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [ClosedP]
  | append_singleton l z ih =>
    intro h
    have hl : ClosedP p l := by
      intro j hj s hs hp
      have := h j (by simp; omega) s (by rwa [List.getElem_append_left hj]) hp
      rcases this with h1 | ⟨i, hi, hil, h2⟩
      · exact Or.inl (by rwa [List.getElem_append_left hj] at h1)
      · exact Or.inr ⟨i, hi, by omega, by rwa [List.getElem_append_left (by omega)] at h2⟩
    have ihl := ih hl
    rw [List.filter_append]
    by_cases hz : p z = true
    · have hfz : [z].filter p = [z] := by simp [hz]
      rw [hfz]
      intro j hj s hs hp
      rw [List.length_append, List.length_singleton] at hj
      by_cases hjl : j < (l.filter p).length
      · rw [List.getElem_append_left hjl] at hs ⊢
        rcases ihl j hjl s hs hp with h1 | ⟨i, hi, hil, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, hi, by simp; omega, by rw [List.getElem_append_left hil]; exact h2⟩
      · have hje : j = (l.filter p).length := by omega
        subst hje
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton] at hs ⊢
        have hzl := h l.length (by simp) s (by simpa using hs) hp
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton] at hzl
        rcases hzl with h1 | ⟨i, hi, hil, h2⟩
        · exact Or.inl h1
        · right
          rw [List.getElem_append_left (by simpa using hi)] at h2
          have hmem : s ∈ l.filter p := List.mem_filter.mpr ⟨h2 ▸ List.getElem_mem _, hp⟩
          obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem
          exact ⟨i', hi', by simp; omega, by rw [List.getElem_append_left hi']⟩
    · have hfz : [z].filter p = [] := by simp [hz]
      rw [hfz, List.append_nil]
      exact ihl

/-! ## Generators mentioned by a translation -/

/-- `v` mentions the generator `gen g`. -/
def _root_.Risch.G0.XYExpr.Mentions (g : ℕ) : XYExpr → Prop
  | .x | .y | .rat _ => False
  | .gen i => i = g
  | .add a b | .mul a b => a.Mentions g ∨ b.Mentions g
  | .neg a | .inv a | .pow a _ => a.Mentions g

theorem zpowXY_mentions {v : XYExpr} {k : ℤ} {g : ℕ} :
    (zpowXY v k).Mentions g ↔ v.Mentions g := by
  unfold zpowXY; split_ifs <;> simp [XYExpr.Mentions]

/-- `tr` reaches only the subterms visible from its argument (stopping at the table's keys), and
every generator of its output comes from a reached entry. -/
theorem tr_mentions (env : List (Expr × XYExpr)) {g : ℕ} :
    ∀ (b : Expr) (v : XYExpr), tr env b = some v → v.Mentions g →
      ∃ q ∈ env, q.1 ∈ visible (fun s => (env.lookup s).isSome) b ∧ q.2.Mentions g := by
  intro b
  induction b with
  | x => intro v h hm; unfold tr at h; split at h
         · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
         · cases h; simp [XYExpr.Mentions] at hm
  | rat q => intro v h hm; unfold tr at h; split at h
             · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
             · cases h; simp [XYExpr.Mentions] at hm
  | add a b iha ihb =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · next hw =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have hna : (env.lookup (.add a b)).isSome = false := by simp [hw]
      rcases hm with hm | hm
      · obtain ⟨q, hq, hv, hqm⟩ := iha va ha hm
        exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
      · obtain ⟨q, hq, hv, hqm⟩ := ihb vb hb hm
        exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
  | mul a b iha ihb =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · next hw =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have hna : (env.lookup (.mul a b)).isSome = false := by simp [hw]
      rcases hm with hm | hm
      · obtain ⟨q, hq, hv, hqm⟩ := iha va ha hm
        exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
      · obtain ⟨q, hq, hv, hqm⟩ := ihb vb hb hm
        exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
  | neg a iha =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · next hw =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      have hna : (env.lookup (.neg a)).isSome = false := by simp [hw]
      obtain ⟨q, hq, hv, hqm⟩ := iha va ha hm
      exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
  | inv a iha =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · next hw =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      have hna : (env.lookup (.inv a)).isSome = false := by simp [hw]
      obtain ⟨q, hq, hv, hqm⟩ := iha va ha hm
      exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
  | zpow a k iha =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · next hw =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      have hna : (env.lookup (.zpow a k)).isSome = false := by simp [hw]
      obtain ⟨q, hq, hv, hqm⟩ := iha va ha (zpowXY_mentions.mp hm)
      exact ⟨q, hq, by simp only [visible, hna]; simp [hv], hqm⟩
  | exp a _ =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · cases h
  | log a _ =>
    intro v h hm; unfold tr at h; split at h
    · next w hw => cases h; exact ⟨_, lookup_mem hw, mem_visible_self _ _, hm⟩
    · cases h

/-! ## Visibility: monotone in the keys, and down visible non-keys -/

theorem visible_anti {k₁ k₂ : Expr → Bool} (hk : ∀ s, k₁ s = true → k₂ s = true) :
    ∀ b : Expr, visible k₂ b ⊆ visible k₁ b := by
  intro b
  induction b with
  | x => intro s hs; simpa [visible] using hs
  | rat q => intro s hs; simpa [visible] using hs
  | add a c iha ihc =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.add a c) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.add a c) = false := by simpa using h2
      have h1' : k₁ (.add a c) = false := by
        cases h : k₁ (.add a c)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hs ⊢
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (iha h))
      · exact Or.inr (Or.inr (ihc h))
  | mul a c iha ihc =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.mul a c) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.mul a c) = false := by simpa using h2
      have h1' : k₁ (.mul a c) = false := by
        cases h : k₁ (.mul a c)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hs ⊢
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (iha h))
      · exact Or.inr (Or.inr (ihc h))
  | neg a iha =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.neg a) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.neg a) = false := by simpa using h2
      have h1' : k₁ (.neg a) = false := by
        cases h : k₁ (.neg a)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (iha h)
  | inv a iha =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.inv a) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.inv a) = false := by simpa using h2
      have h1' : k₁ (.inv a) = false := by
        cases h : k₁ (.inv a)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (iha h)
  | zpow a n iha =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.zpow a n) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.zpow a n) = false := by simpa using h2
      have h1' : k₁ (.zpow a n) = false := by
        cases h : k₁ (.zpow a n)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (iha h)
  | exp a iha =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.exp a) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.exp a) = false := by simpa using h2
      have h1' : k₁ (.exp a) = false := by
        cases h : k₁ (.exp a)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (iha h)
  | log a iha =>
    intro s hs; simp only [visible] at hs ⊢
    by_cases h2 : k₂ (.log a) = true
    · simp [h2] at hs; subst hs; split_ifs <;> simp
    · have h2' : k₂ (.log a) = false := by simpa using h2
      have h1' : k₁ (.log a) = false := by
        cases h : k₁ (.log a)
        · rfl
        · exact absurd (hk _ h) h2
      simp only [h2', h1', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (iha h)

/-- Below a visible non-key, a child's visible subterms are visible. -/
theorem visible_child {k : Expr → Bool} : ∀ (e s : Expr), s ∈ visible k e → k s = false →
    ∀ c ∈ s.children, visible k c ⊆ visible k e := by
  intro e
  induction e with
  | x => intro s hs _ c hc; simp [visible] at hs; subst hs; simp [Expr.children] at hc
  | rat q => intro s hs _ c hc; simp [visible] at hs; subst hs; simp [Expr.children] at hc
  | add a b iha ihb =>
    intro s hs hks c hc
    simp only [visible] at hs
    split_ifs at hs with hk
    · simp at hs; subst hs; rw [hk] at hks; cases hks
    · simp only [visible, hk]
      simp only [List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · simp [Expr.children] at hc
        rcases hc with rfl | rfl <;> intro t ht <;> simp [ht]
      · intro t ht; simp [iha s hs hks c hc ht]
      · intro t ht; simp [ihb s hs hks c hc ht]
  | mul a b iha ihb =>
    intro s hs hks c hc
    simp only [visible] at hs
    split_ifs at hs with hk
    · simp at hs; subst hs; rw [hk] at hks; cases hks
    · simp only [visible, hk]
      simp only [List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · simp [Expr.children] at hc
        rcases hc with rfl | rfl <;> intro t ht <;> simp [ht]
      · intro t ht; simp [iha s hs hks c hc ht]
      · intro t ht; simp [ihb s hs hks c hc ht]
  | neg a iha => intro s hs hks c hc; simp only [visible] at hs; split_ifs at hs with hk
                 · simp at hs; subst hs; rw [hk] at hks; cases hks
                 · simp only [visible, hk]; simp only [List.mem_cons] at hs
                   rcases hs with rfl | hs
                   · simp [Expr.children] at hc; subst hc; intro t ht; simp [ht]
                   · intro t ht; simp [iha s hs hks c hc ht]
  | inv a iha => intro s hs hks c hc; simp only [visible] at hs; split_ifs at hs with hk
                 · simp at hs; subst hs; rw [hk] at hks; cases hks
                 · simp only [visible, hk]; simp only [List.mem_cons] at hs
                   rcases hs with rfl | hs
                   · simp [Expr.children] at hc; subst hc; intro t ht; simp [ht]
                   · intro t ht; simp [iha s hs hks c hc ht]
  | zpow a n iha => intro s hs hks c hc; simp only [visible] at hs; split_ifs at hs with hk
                    · simp at hs; subst hs; rw [hk] at hks; cases hks
                    · simp only [visible, hk]; simp only [List.mem_cons] at hs
                      rcases hs with rfl | hs
                      · simp [Expr.children] at hc; subst hc; intro t ht; simp [ht]
                      · intro t ht; simp [iha s hs hks c hc ht]
  | exp a iha => intro s hs hks c hc; simp only [visible] at hs; split_ifs at hs with hk
                 · simp at hs; subst hs; rw [hk] at hks; cases hks
                 · simp only [visible, hk]; simp only [List.mem_cons] at hs
                   rcases hs with rfl | hs
                   · simp [Expr.children] at hc; subst hc; intro t ht; simp [ht]
                   · intro t ht; simp [iha s hs hks c hc ht]
  | log a iha => intro s hs hks c hc; simp only [visible] at hs; split_ifs at hs with hk
                 · simp at hs; subst hs; rw [hk] at hks; cases hks
                 · simp only [visible, hk]; simp only [List.mem_cons] at hs
                   rcases hs with rfl | hs
                   · simp [Expr.children] at hc; subst hc; intro t ht; simp [ht]
                   · intro t ht; simp [iha s hs hks c hc ht]

/-- A subterm is no larger than the term. -/
theorem sizeOf_le_of_mem : ∀ (t s : Expr), s ∈ t.allSub → sizeOf s ≤ sizeOf t := by
  intro t
  induction t with
  | x => intro s hs; simp [Expr.allSub] at hs; subst hs; exact le_rfl
  | rat q => intro s hs; simp [Expr.allSub] at hs; subst hs; exact le_rfl
  | add a b iha ihb =>
    intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · have := iha s hs; simp; omega
    · have := ihb s hs; simp; omega
    · exact le_rfl
  | mul a b iha ihb =>
    intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · have := iha s hs; simp; omega
    · have := ihb s hs; simp; omega
    · exact le_rfl
  | neg a iha => intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · have := iha s hs; simp; omega
                 · exact le_rfl
  | inv a iha => intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · have := iha s hs; simp; omega
                 · exact le_rfl
  | zpow a n iha => intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                    rcases hs with hs | rfl
                    · have := iha s hs; simp; omega
                    · exact le_rfl
  | exp a iha => intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · have := iha s hs; simp; omega
                 · exact le_rfl
  | log a iha => intro s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
                 rcases hs with hs | rfl
                 · have := iha s hs; simp; omega
                 · exact le_rfl

/-! ## (W) for `assemble` -/

theorem lookup_isSome_append {l₁ l₂ : List (Expr × XYExpr)} {s : Expr}
    (h : (l₁.lookup s).isSome = true) : ((l₁ ++ l₂).lookup s).isSome = true := by
  obtain ⟨v, hv⟩ := mem_of_lookup_isSome h
  exact lookup_isSome_of_mem (List.mem_append_left _ hv)

/-- Among the step nodes, a node reached from a node's argument comes earlier. -/
theorem node_lt {e : Expr} {atoms : List (Expr × XYExpr)} {extra : Option Expr}
    (env : List (Expr × XYExpr)) (henv : ∀ s, (atoms.lookup s).isSome = true →
      (env.lookup s).isSome = true)
    (hexA : ∀ l, extra = some l → (atoms.lookup l).isSome = false)
    (hexEL : ∀ l, extra = some l → isExpLog l = true)
    (hexS : ∀ l, extra = some l → l ∈ e.subterms)
    {j l : ℕ} (hj : j < (stepNodes e atoms extra).length) (hl : l < (stepNodes e atoms extra).length)
    {b : Expr} (hb : b ∈ (stepNodes e atoms extra)[j].children)
    (hreach : (stepNodes e atoms extra)[l] ∈ visible (fun s => (env.lookup s).isSome) b) : l < j := by
  set isAtom : Expr → Bool := fun s => (atoms.lookup s).isSome
  set P : Expr → Bool := fun s => isExpLog s && !isAtom s && (visible isAtom e).contains s
  set ss := e.subterms.filter P with hss
  set nodes := stepNodes e atoms extra with hnodes
  have hsub : nodes[l] ∈ b.allSub := Expr.mem_subterms.mp (visible_sub _ b _ hreach)
  have hbj : b ∈ nodes[j].allSub := Expr.mem_subterms.mp (ExprSub.child_mem hb)
  have hlj : nodes[l] ∈ nodes[j].allSub := ExprSub.trans hbj hsub
  have hne : nodes[l] ≠ nodes[j] := by
    intro h
    have h1 := sizeOf_le_of_mem b _ hsub
    rw [h] at h1
    have : sizeOf b < sizeOf nodes[j] := by
      revert hb; generalize nodes[j] = t; intro hb
      cases t <;> simp [Expr.children] at hb <;> (try rcases hb with rfl | rfl) <;>
        simp <;> omega
    omega
  have hcl := closedP_filter P e.subterms (closedP_of_closed P (closed_subterms e).1)
  have hnd : ss.Nodup := (closed_subterms e).2.filter P
  -- both in `ss`
  have both : ∀ (hj' : j < ss.length) (hl' : l < ss.length), nodes[j] = ss[j] → nodes[l] = ss[l] →
      l < j := by
    intro hj' hl' ej el
    have hP : P ss[l] = true := (List.mem_filter.mp (List.getElem_mem hl')).2
    rcases hcl j hj' ss[l] (by rw [← ej, ← el]; exact hlj) hP with h | ⟨i, hi, hil, h⟩
    · exact absurd (el.trans (h.trans ej.symm)) hne
    · have := (List.Nodup.getElem_inj_iff hnd).mp h
      omega
  rcases hex : extra with _ | l0
  · have hn : nodes = ss := by
      have : stepNodes e atoms none = ss := rfl
      rw [hnodes, hex, this]
    have hj' : j < ss.length := by rw [← hn]; exact hj
    have hl' : l < ss.length := by rw [← hn]; exact hl
    exact both hj' hl' (by simp [hn]) (by simp [hn])
  · by_cases hc : ss.contains l0 = true
    · have hn : nodes = ss := by
        have : stepNodes e atoms (some l0) = if ss.contains l0 then ss else ss ++ [l0] := rfl
        rw [hnodes, hex, this]; simp only [hc, ↓reduceIte]
      have hj' : j < ss.length := by rw [← hn]; exact hj
      have hl' : l < ss.length := by rw [← hn]; exact hl
      exact both hj' hl' (by simp [hn]) (by simp [hn])
    · have hn : nodes = ss ++ [l0] := by
        have : stepNodes e atoms (some l0) = if ss.contains l0 then ss else ss ++ [l0] := rfl
        rw [hnodes, hex, this]
        simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hlen : nodes.length = ss.length + 1 := by rw [hn]; simp
      by_cases hj' : j < ss.length
      · by_cases hl' : l < ss.length
        · exact both hj' hl' (by simp [hn, List.getElem_append_left hj'])
            (by simp [hn, List.getElem_append_left hl'])
        · -- `nodes[l]` is the appended extra step: it would be visible, so in `ss`
          exfalso
          have hle : l = ss.length := by omega
          have hl0 : nodes[l] = l0 := by simp [hn, hle]
          have hnj : nodes[j] = ss[j] := by simp [hn, List.getElem_append_left hj']
          have hjP := (List.mem_filter.mp (List.getElem_mem hj')).2
          simp only [P, Bool.and_eq_true, Bool.not_eq_true'] at hjP
          obtain ⟨⟨-, hjA⟩, hjV⟩ := hjP
          have hvis : l0 ∈ visible isAtom e := by
            have h1 := visible_anti (k₁ := isAtom) (k₂ := fun s => (env.lookup s).isSome)
              (fun s h => henv s h) b (hl0 ▸ hreach)
            exact visible_child e ss[j] (List.contains_iff_mem.mp hjV) hjA b (hnj ▸ hb) h1
          apply hc
          apply List.contains_iff_mem.mpr
          refine List.mem_filter.mpr ⟨hexS l0 hex, ?_⟩
          simp only [P, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨hexEL l0 hex, hexA l0 hex⟩, List.contains_iff_mem.mpr hvis⟩
      · have hje : j = ss.length := by omega
        by_cases hle : l = ss.length
        · exfalso; apply hne; simp [hle, hje]
        · omega

/-- **(W) for `assemble`.** Step `i`'s argument mentions only generators `< i`, given that
`θ₀`'s argument mentions none, the atoms mention only `gen 0` and only when `θ₀` is present, and
the extra step is an `exp`/`log` subterm that is not an atom. -/
theorem assemble_mentions {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0}
    {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p)
    (hθ₀ : ∀ st, θ₀ = some st → ∀ g, ¬ st.arg.Mentions g)
    (hatom : ∀ q ∈ atoms, ∀ g, q.2.Mentions g → g = 0 ∧ θ₀.isSome = true)
    (hexA : ∀ l, extra = some l → (atoms.lookup l).isSome = false)
    (hexEL : ∀ l, extra = some l → isExpLog l = true)
    (hexS : ∀ l, extra = some l → l ∈ e.subterms) :
    ∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st → ∀ g, st.arg.Mentions g → g < i := by
  set nodes := stepNodes e atoms extra with hnodes
  set off := if θ₀.isSome then 1 else 0 with hoff
  set env := atoms ++ nodes.zipIdx.map fun p => (p.1, XYExpr.gen (p.2 + off)) with henv_def
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, -, rfl⟩ := hp
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ nodes steps hsteps
  have henvK : ∀ s, (atoms.lookup s).isSome = true → (env.lookup s).isSome = true :=
    fun s h => lookup_isSome_append h
  -- a node step
  have hnode : ∀ (j : ℕ) (st : SrcStep), steps[j]? = some st → ∀ g, st.arg.Mentions g →
      g < j + off := by
    intro j st hj g hg
    rw [hget j] at hj
    rcases hn : nodes[j]? with _ | node
    · simp [hn] at hj
    · simp only [hn, Option.bind_some] at hj
      obtain ⟨hjl, hnj⟩ := List.getElem?_eq_some_iff.mp hn
      obtain ⟨b, hb, harg⟩ : ∃ b, b ∈ node.children ∧ tr env b = some st.arg := by
        cases node with
        | exp b =>
          simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hj
          obtain ⟨arg, harg, rfl⟩ := hj
          exact ⟨b, by simp [Expr.children], harg⟩
        | log b =>
          simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hj
          obtain ⟨arg, harg, rfl⟩ := hj
          exact ⟨b, by simp [Expr.children], harg⟩
        | _ => simp [srcStep] at hj
      obtain ⟨q, hq, hqv, hqm⟩ := tr_mentions env b st.arg harg hg
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨rfl, hs⟩ := hatom q hq g hqm
        have : off = 1 := by simp [hoff, hs]
        omega
      · obtain ⟨⟨s, l⟩, hsl, rfl⟩ := List.mem_map.mp hq
        have hl := List.mem_zipIdx_iff_getElem?.mp hsl
        obtain ⟨hll, hls⟩ := List.getElem?_eq_some_iff.mp hl
        simp only [XYExpr.Mentions] at hqm
        subst hqm
        have := node_lt env henvK hexA hexEL hexS hjl hll (b := b) (by rw [hnj]; exact hb)
          (by rw [hls]; exact hqv)
        omega
  intro i st hi g hg
  cases θ₀ with
  | none =>
    simp only [Option.toList, List.nil_append] at hi
    have := hnode i st hi g hg
    simpa [hoff] using this
  | some st0 =>
    simp only [Option.toList, List.cons_append, List.nil_append] at hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; exact absurd hg (hθ₀ _ rfl g)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      have := hnode j st hi g hg
      simpa [hoff] using this

theorem log_mem_of_radicand {e a : Expr} {n : ℕ} (hrad : radicand e = some (some (a, n))) :
    Expr.log a ∈ e.subterms := by
  obtain ⟨-, -, -, s0, hs0, c0, hr0, -⟩ := radicand_spec hrad
  refine ExprSub.mem_trans hs0 ?_
  rw [radNode?_eq hr0, Expr.mem_subterms]; simp [Expr.allSub]

theorem radAtoms_noMention {e a : Expr} {n : ℕ} :
    ∀ q ∈ radAtoms e a n, ∀ g, ¬ q.2.Mentions g := by
  intro q hq g
  obtain ⟨t, -, c, -, rfl⟩ := mem_radAtoms hq
  rw [zpowXY_mentions]; simp [XYExpr.Mentions]

theorem expAtoms_mention {e : Expr} {q₀ : ℚ} :
    ∀ q ∈ expAtoms e q₀, ∀ g, q.2.Mentions g → g = 0 := by
  intro q hq g hg
  obtain ⟨t, -, r, -, rfl⟩ := mem_expAtoms hq
  rw [zpowXY_mentions] at hg; simpa [XYExpr.Mentions] using hg.symm

theorem log_not_radAtom {e a l : Expr} {n : ℕ} : ((radAtoms e a n).lookup (.log l)).isSome = false := by
  cases h : ((radAtoms e a n).lookup (.log l)).isSome
  · rfl
  · obtain ⟨v, hv⟩ := mem_of_lookup_isSome h
    obtain ⟨t, -, c, hr, hq⟩ := mem_radAtoms hv
    have ht : t = .log l := (Prod.mk.inj hq).1.symm
    subst ht; simp [radNode?] at hr

theorem log_not_expAtom {e l : Expr} {q₀ : ℚ} : ((expAtoms e q₀).lookup (.log l)).isSome = false := by
  cases h : ((expAtoms e q₀).lookup (.log l)).isSome
  · rfl
  · obtain ⟨v, hv⟩ := mem_of_lookup_isSome h
    obtain ⟨t, -, r, hr, hq⟩ := mem_expAtoms hv
    cases hq; simp [linExp?] at hr

/-- **(W).** In a problem `toXY` computes, step `i`'s argument mentions only generators `< i`. -/
theorem toXY_mentions {e : Expr} {p : XYProblem} (hp : toXY e = some p) :
    ∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st → ∀ g, st.arg.Mentions g → g < i := by
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    exact assemble_mentions hp (by rintro st ⟨⟩ g; simp [XYExpr.Mentions])
      (fun q hq g hg => ⟨expAtoms_mention q hq g hg, rfl⟩) (by rintro l ⟨⟩) (by rintro l ⟨⟩)
      (by rintro l ⟨⟩)
  · simp only [hr, bind, Option.bind_some] at hp
    have hlog := log_mem_of_radicand hr
    split_ifs at hp with h1 h2 h3
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      exact assemble_mentions hp (by rintro st ⟨⟩) (fun q hq g hg => absurd hg (radAtoms_noMention q hq g))
        (by rintro l ⟨⟩; exact log_not_radAtom) (by rintro l ⟨⟩; rfl) (by rintro l ⟨⟩; exact hlog)
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      refine assemble_mentions hp (by rintro st ⟨⟩ g; simp [XYExpr.Mentions]) ?_ ?_
        (by rintro l ⟨⟩; rfl) (by rintro l ⟨⟩; exact hlog)
      · intro q hq g hg
        rcases List.mem_append.mp hq with hq | hq
        · exact absurd hg (radAtoms_noMention q hq g)
        · exact ⟨expAtoms_mention q hq g hg, rfl⟩
      · rintro l ⟨⟩
        cases h : ((radAtoms e a n ++ expAtoms e (ratGcd (e.subterms.filterMap linExp?))).lookup
          (.log a)).isSome
        · rfl
        · obtain ⟨v, hv⟩ := mem_of_lookup_isSome h
          rcases List.mem_append.mp hv with hv | hv
          · have := log_not_radAtom (e := e) (a := a) (n := n) (l := a)
            rw [lookup_isSome_of_mem hv] at this; cases this
          · have := log_not_expAtom (e := e) (l := a) (q₀ := ratGcd (e.subterms.filterMap linExp?))
            rw [lookup_isSome_of_mem hv] at this; cases this
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      refine assemble_mentions hp (by rintro st ⟨⟩ g; simp [XYExpr.Mentions]) ?_ ?_
        (by rintro l ⟨⟩; rfl) (by rintro l ⟨⟩; exact hlog)
      · intro q hq g hg
        rcases List.mem_append.mp hq with hq | hq
        · exact absurd hg (radAtoms_noMention q hq g)
        · simp at hq; subst hq; simp [XYExpr.Mentions] at hg; exact ⟨hg.symm, rfl⟩
      · rintro l ⟨⟩
        have hax : a ≠ .x := by
          rintro rfl; simp [Expr.subterms, Expr.post, Expr.ins, isExpLog] at h3
        cases h : ((radAtoms e a n ++ [(Expr.log .x, XYExpr.gen 0)]).lookup (.log a)).isSome
        · rfl
        · obtain ⟨v, hv⟩ := mem_of_lookup_isSome h
          rcases List.mem_append.mp hv with hv | hv
          · have := log_not_radAtom (e := e) (a := a) (n := n) (l := a)
            rw [lookup_isSome_of_mem hv] at this; cases this
          · simp at hv; exact absurd hv.1 hax

end Risch.Route
