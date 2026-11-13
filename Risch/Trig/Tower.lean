import Risch.Trig.Model
import Risch.BuildK.Walk

/-!
# Trig descent: the field is an elementary tower over the values field (ADR 0022, stage S3
helpers; review L-3 (c))

`Good B l`: each element of the list `l` is elementary (Bronstein Def. 5.1.3) over `B` adjoined
the earlier ones; a good list generating `N` over `B` is an `ElementaryTower B N` (`towerOfGood`).
`good_exprK`: an `ExprK` expression's subterm values extend any good list whose field holds `X`
and the constants: `exp` nodes are exponentials, `log` nodes logarithms, the rest is arithmetic.
Elementary towers compose through ADR 0014's `anyConstants_of_tower` (an elementary integral over
the top is one over the bottom), which is the transitivity S4 uses.
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

section Good

variable {N : Type u} [Field N] [Differential N] {C : Type u} [Field C] [Algebra C N]
  (B : IntermediateField C N)

/-- Every element of `l` is elementary over `B` adjoined the earlier elements. -/
def Good (l : List N) : Prop :=
  ∀ i (h : i < l.length), IsElementaryOver (IntermediateField.adjoin B {z | z ∈ l.take i}) l[i]

variable {B}

lemma good_nil : Good B [] := fun i h => absurd h (Nat.not_lt_zero i)

lemma good_snoc {l : List N} {t : N} (hl : Good B l)
    (ht : IsElementaryOver (IntermediateField.adjoin B {z | z ∈ l}) t) : Good B (l ++ [t]) := by
  intro i h
  rw [List.length_append, List.length_singleton] at h
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with hi | rfl
  · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
    exact hl i hi
  · rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [List.take_append_of_le_length (le_refl _), List.take_length]
    exact ht

omit [Differential N] in
lemma adjoin_list_mono {l l' : List N} (h : ∀ z ∈ l, z ∈ l') :
    IntermediateField.adjoin B {z | z ∈ l} ≤ IntermediateField.adjoin B {z | z ∈ l'} :=
  IntermediateField.adjoin.mono B _ _ fun z hz => h z hz

omit [Differential N] in
lemma adjoin_append_left {l l' : List N} :
    IntermediateField.adjoin B {z | z ∈ l} ≤ IntermediateField.adjoin B {z | z ∈ l ++ l'} :=
  adjoin_list_mono fun _ hz => List.mem_append_left _ hz

omit [Differential N] in
lemma mem_adjoin_list {l : List N} {z : N} (h : z ∈ l) :
    z ∈ IntermediateField.adjoin B {z | z ∈ l} :=
  IntermediateField.subset_adjoin B _ h

omit [Differential N] in
lemma base_mem_adjoin (l : List N) {z : N} (h : z ∈ B) :
    z ∈ IntermediateField.adjoin B {z | z ∈ l} :=
  IntermediateField.algebraMap_mem _ (⟨z, h⟩ : B)

/-- A good list generating `N` over `B` is an elementary tower. -/
def towerOfGood (l : List N) (hl : Good B l)
    (htop : IntermediateField.adjoin B {z | z ∈ l} = ⊤) : ElementaryTower B N where
  n := l.length
  gen := fun i => l[i]
  elementary := fun i => by
    have hset : (fun i : Fin l.length => l[i]) '' Set.Iio i = {z | z ∈ l.take i} := by
      ext z
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, lt_min (Fin.lt_def.mp hj) j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, (lt_min_iff.mp hj).2⟩, Fin.lt_def.mpr (lt_min_iff.mp hj).1, rfl⟩
    rw [hset]
    exact hl i i.2
  top := by
    have hset : Set.range (fun i : Fin l.length => l[i]) = {z | z ∈ l} := by
      ext z
      simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    rw [hset]; exact htop

/-- **An expression's subterm values extend a good list.** If the field of `P` holds `X` and
`B` holds the constants, appending (children first) the values of `e`'s `exp` and `log` nodes
keeps the list good, and its field holds every subterm value. -/
theorem good_exprK {K : Type} [Field K] [DecidableEq K] (σ : K →+* N) (S : ExpLog N) (X : N)
    (hσ : ∀ c, σ c ∈ B) : ∀ e : ExprK K, e.Defined σ S X → ∀ P : List N, Good B P →
      X ∈ IntermediateField.adjoin B {z | z ∈ P} →
      ∃ l : List N, Good B (P ++ l) ∧
        e.eval σ S X ∈ IntermediateField.adjoin B {z | z ∈ P ++ l} ∧
        ∀ s ∈ e.allSub, s.eval σ S X ∈ IntermediateField.adjoin B {z | z ∈ P ++ l} := by
  intro e
  induction e with
  | x =>
    intro _ P hP hX
    refine ⟨[], by rwa [List.append_nil], by rwa [List.append_nil], ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_singleton] at hs
    subst hs; rwa [List.append_nil]
  | cst c =>
    intro _ P hP _
    refine ⟨[], by rwa [List.append_nil], base_mem_adjoin _ (hσ c), ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_singleton] at hs
    subst hs; exact base_mem_adjoin _ (hσ c)
  | add a b iha ihb =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := iha hd.1 P hP hX
    obtain ⟨l₂, hg₂, hv₂, hs₂⟩ := ihb hd.2 (P ++ l₁) hg₁ (adjoin_append_left hX)
    refine ⟨l₁ ++ l₂, by rwa [← List.append_assoc], ?_, ?_⟩
    · rw [← List.append_assoc]
      exact add_mem (adjoin_append_left hv₁) hv₂
    · intro s hs
      rw [← List.append_assoc]
      simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
      rcases hs with (hs | hs) | rfl
      · exact adjoin_append_left (hs₁ s hs)
      · exact hs₂ s hs
      · exact add_mem (adjoin_append_left hv₁) hv₂
  | mul a b iha ihb =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := iha hd.1 P hP hX
    obtain ⟨l₂, hg₂, hv₂, hs₂⟩ := ihb hd.2 (P ++ l₁) hg₁ (adjoin_append_left hX)
    refine ⟨l₁ ++ l₂, by rwa [← List.append_assoc], ?_, ?_⟩
    · rw [← List.append_assoc]
      exact mul_mem (adjoin_append_left hv₁) hv₂
    · intro s hs
      rw [← List.append_assoc]
      simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
      rcases hs with (hs | hs) | rfl
      · exact adjoin_append_left (hs₁ s hs)
      · exact hs₂ s hs
      · exact mul_mem (adjoin_append_left hv₁) hv₂
  | neg a ih =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := ih hd P hP hX
    refine ⟨l₁, hg₁, neg_mem hv₁, ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hs₁ s hs
    · exact neg_mem hv₁
  | inv a ih =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := ih hd.1 P hP hX
    refine ⟨l₁, hg₁, inv_mem hv₁, ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hs₁ s hs
    · exact inv_mem hv₁
  | zpow a k ih =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := ih hd.1 P hP hX
    refine ⟨l₁, hg₁, zpow_mem hv₁ k, ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hs₁ s hs
    · exact zpow_mem hv₁ k
  | exp a ih =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := ih hd.1 P hP hX
    set v := a.eval σ S X
    have hE0 : S.E v ≠ 0 := S.P_ne_zero _ (S.E_mem _ hd.2)
    have hgood : Good B (P ++ (l₁ ++ [S.E v])) := by
      rw [← List.append_assoc]
      refine good_snoc hg₁ (Or.inr (Or.inr ⟨hE0, ⟨v, hv₁⟩, ?_⟩))
      rw [Differential.logDeriv, S.deriv_E _ hd.2, mul_div_cancel_right₀ _ hE0]
    have hmem : S.E v ∈ IntermediateField.adjoin B {z | z ∈ P ++ (l₁ ++ [S.E v])} :=
      mem_adjoin_list (by simp)
    refine ⟨l₁ ++ [S.E v], hgood, hmem, ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · rw [← List.append_assoc]; exact adjoin_append_left (hs₁ s hs)
    · exact hmem
  | log a ih =>
    intro hd P hP hX
    obtain ⟨l₁, hg₁, hv₁, hs₁⟩ := ih hd.1 P hP hX
    set v := a.eval σ S X
    have hv0 : v ≠ 0 := S.P_ne_zero _ hd.2
    have hgood : Good B (P ++ (l₁ ++ [S.Lg v])) := by
      rw [← List.append_assoc]
      refine good_snoc hg₁ (Or.inr (Or.inl ⟨⟨v, hv₁⟩, fun h => hv0 (congrArg Subtype.val h), ?_⟩))
      rw [S.deriv_Lg hd.2]; rfl
    have hmem : S.Lg v ∈ IntermediateField.adjoin B {z | z ∈ P ++ (l₁ ++ [S.Lg v])} :=
      mem_adjoin_list (by simp)
    refine ⟨l₁ ++ [S.Lg v], hgood, hmem, ?_⟩
    intro s hs
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · rw [← List.append_assoc]; exact adjoin_append_left (hs₁ s hs)
    · exact hmem

end Good

end Risch.Trig
