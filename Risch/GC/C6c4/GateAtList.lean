import Risch.GC.C6c4.FibreAlg

/-!
# ADR 0065 C6c-4b, list helpers for `redGate_of_at` (L4-1)

Generic facts about the lists `redFibre` builds: the zip of a list with its own map, the pairs of the
fibre check, sums of quotients, the double sum over a unique-assignment filter, and the order of the
reduced places (`pl`) by `K`-place index.
-/

set_option autoImplicit false

namespace Risch.GC.C6c.Gate.GateD

open CompPoly Risch Risch.GC

theorem zip_map_self {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem mem_fibrePairs {r a b : ℕ} : (a, b) ∈ Risch.GC.K.fibrePairs r ↔ a < b ∧ b < r := by
  simp only [Risch.GC.K.fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, -, j, ⟨hj, hij⟩, rfl, rfl⟩; exact ⟨hij, hj⟩
  · rintro ⟨hab, hb⟩; exact ⟨a, by omega, b, ⟨hb, hab⟩, rfl, rfl⟩

theorem length_fibrePairs_eq {r r' : ℕ} (h : r = r') :
    (Risch.GC.K.fibrePairs r).length = (Risch.GC.K.fibrePairs r').length := by rw [h]

/-- A sum of exact quotients. -/
theorem sum_div_mul (d : ℕ) : ∀ L : List ℕ, (∀ x ∈ L, d ∣ x) → (L.map (· / d)).sum * d = L.sum
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [Nat.div_mul_cancel (h x (by simp)), sum_div_mul d L fun y hy => h y (by simp [hy])]

theorem sum_ite_unique {α M : Type*} [DecidableEq α] [AddCommMonoid M] (Lp : List α) (hLp : Lp.Nodup)
    (P : α → Prop) [DecidablePred P] (c : M) (h : ∃! y, y ∈ Lp ∧ P y) :
    (Lp.map fun y => if P y then c else 0).sum = c := by
  obtain ⟨y0, ⟨hy0, hP⟩, hu⟩ := h
  rw [← List.sum_toFinset _ hLp, Finset.sum_eq_single_of_mem y0 (List.mem_toFinset.2 hy0)]
  · simp [hP]
  · intro b hb hne
    simp only [ite_eq_right_iff]
    exact fun hPb => absurd (hu b ⟨List.mem_toFinset.1 hb, hPb⟩) hne

/-- **The double sum over a unique assignment**: if every `x ∈ L` is assigned (`p x y`) to exactly one `y` of the
duplicate-free `Lp`, the sums over the filters add up to the sum over `L`. -/
theorem sum_filter_swap {α M : Type*} [DecidableEq α] [AddCommMonoid M] (Lp : List α) (hLp : Lp.Nodup)
    (p : α → α → Bool) (g : α → M) :
    ∀ L : List α, (∀ x ∈ L, ∃! y, y ∈ Lp ∧ p x y = true) →
      (Lp.map fun y => ((L.filter fun x => p x y).map g).sum).sum = (L.map g).sum
  | [], _ => by simp
  | x :: L, h => by
    have e : ∀ y, ((List.filter (fun x => p x y) (x :: L)).map g).sum =
        (if p x y = true then g x else 0) + ((L.filter fun x => p x y).map g).sum := by
      intro y
      rw [List.filter_cons]
      split_ifs <;> simp
    simp only [e, List.sum_map_add, List.map_cons, List.sum_cons]
    rw [sum_ite_unique Lp hLp _ _ (h x (by simp)),
      sum_filter_swap Lp hLp p g L fun y hy => h y (by simp [hy])]

theorem pairwise_zipIdx_lt {α : Type*} (l : List α) : (l.zipIdx).Pairwise fun a b => a.2 < b.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_zipIdx, List.getElem_zipIdx]
  simpa using hij

/-- **The reduced places are ordered by `K`-place index**, and distinct within one `K`-place. -/
theorem pairwise_pl {β γ δ : Type*} (l : List β) (F : β → List γ) (d : β → δ)
    (hF : ∀ b ∈ l, (F b).Nodup) :
    (l.zipIdx.flatMap fun pr => (F pr.1).map fun c => (pr.2, c, d pr.1)).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≠ b.2.1)) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun pr hpr => ?_, ?_⟩
  · rw [List.pairwise_map]
    have hn := hF pr.1 (by
      have := List.mem_zipIdx_iff_getElem?.1 hpr
      exact List.mem_of_getElem? this)
    exact hn.imp fun hne => Or.inr ⟨rfl, hne⟩
  · refine (pairwise_zipIdx_lt l).imp fun {a b} hab => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨c, -, rfl⟩ := hx
    obtain ⟨c', -, rfl⟩ := hy
    exact Or.inl hab

theorem mem_pl {β γ δ : Type*} {l : List β} {F : β → List γ} {d : β → δ} {a : ℕ × γ × δ}
    (ha : a ∈ l.zipIdx.flatMap fun pr => (F pr.1).map fun c => (pr.2, c, d pr.1)) :
    ∃ b, l[a.1]? = some b ∧ a.2.1 ∈ F b ∧ a.2.2 = d b := by
  rw [List.mem_flatMap] at ha
  obtain ⟨pr, hpr, hm⟩ := ha
  rw [List.mem_map] at hm
  obtain ⟨c, hc, rfl⟩ := hm
  exact ⟨pr.1, List.mem_zipIdx_iff_getElem?.1 hpr, hc, rfl⟩

theorem sum_flatMap' {α β M : Type*} [AddCommMonoid M] (f : α → List β) (g : β → M) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, sum_flatMap' f g l]

/-- Sums over `pl`, block by block. -/
theorem sum_pl {β γ δ M : Type*} [AddCommMonoid M] (l : List β) (F : β → List γ) (d : β → δ)
    (G : ℕ × γ × δ → M) (H : β → M)
    (hG : ∀ b ∈ l, ∀ i, l[i]? = some b → ((F b).map fun c => G (i, c, d b)).sum = H b) :
    ((l.zipIdx.flatMap fun pr => (F pr.1).map fun c => (pr.2, c, d pr.1)).map G).sum = (l.map H).sum := by
  rw [sum_flatMap']
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  congr 1
  refine List.map_congr_left fun pr hpr => ?_
  have h := List.mem_zipIdx_iff_getElem?.1 hpr
  rw [List.map_map]
  exact hG pr.1 (List.mem_of_getElem? h) pr.2 h

end Risch.GC.C6c.Gate.GateD
