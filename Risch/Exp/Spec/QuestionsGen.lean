import Risch.Exp.Driver

/-!
# Where a stage's questions come from (generic; P11-iff)

For a predicate `P` on questions: every question of an `undecided` output of the generic stages
(`Ans3.all`, `map`, `finishWith`, `spdeLoop`, `cancelExpLoopX`, `cancelExpStageX`, `intExpX`,
`cancelExpZeroX`) satisfies `P` if those of their inputs do (and, for `cancelExpStageX`, its own
`ask b` when `ansb` is `undecided`). Used for `CitedBy` (`Risch/Run/CitedUndecided.lean`) and for
the local corollary's site analysis (`Risch/Exp/Spec/ExpLevelSpec.lean`).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

set_option linter.unusedSectionVars false

/-! ## Questions come from the inputs (generic stages) -/

section Gen
variable {A Q : Type*} (P : Q → Prop)

/-- Every question of an `undecided` answer satisfies `P`. -/
def AllQ (o : Ans3 A Q) : Prop := ∀ qs, o = .undecided qs → ∀ q ∈ qs, P q

theorem all_Q : ∀ (l : List (Ans3 A Q)), (∀ x ∈ l, AllQ P x) → AllQ P (Ans3.all l)
  | [], _, qs, h => by simp [Ans3.all] at h
  | x :: l, hl, qs, h => by
    have ih := all_Q l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x List.mem_cons_self
    cases x <;> cases hal : Ans3.all l <;> simp [Ans3.all, hal] at h
    · subst h; exact ih _ hal
    · subst h; exact hx _ rfl
    · subst h; rename_i q₁ q₂
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hx _ rfl q hq
      · exact ih _ hal q hq

theorem map_Q {B : Type*} (g : A → B) (x : Ans3 A Q) (hx : AllQ P x) : AllQ P (x.map g) := by
  intro qs h; cases x <;> simp [Ans3.map] at h; subst h; exact hx _ rfl

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q' : Type} (P' : Q' → Prop)

/-- Every question of an `undecided` stage output satisfies `P'`. -/
def AllS (o : SolOutU (Poly K) Q') : Prop := ∀ qs, o = .undecided qs → ∀ q ∈ qs, P' q

theorem finishWith_Q (pend : List Q') (hp : ∀ q ∈ pend, P' q) (o : SolOutU (Poly K) Q')
    (ho : AllS P' o) : AllS P' (finishWith pend o) := by
  intro qs h
  cases o with
  | no => simp only [finishWith] at h; split_ifs at h; cases h; exact hp
  | undecided qs' =>
    simp only [finishWith] at h; cases h
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hp q hq
    · exact ho qs' rfl q hq
  | sol q => simp [finishWith] at h
  | reject => simp [finishWith] at h

theorem spdeLoop_Q (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q')
    (ht : ∀ b c m, AllS P' (term b c m)) :
    ∀ fuel a b c n, AllS P' (spdeLoop tp term fuel a b c n)
  | 0, a, b, c, n, qs, h => by simp [spdeLoop] at h
  | fuel + 1, a, b, c, n, qs, h => by
    unfold spdeLoop at h
    dsimp only at h
    split_ifs at h
    all_goals first
      | (simp at h; done)
      | exact ht _ _ _ _ h
      | (split at h <;> first
         | exact SolOutU.noConfusion h
         | (simp at h; done)
         | exact spdeLoop_Q tp term ht fuel _ _ _ _ _ h)

theorem cancelExpLoopX_Q (η₀ b : K) (rde : K → K → Ans3 K Q') (hr : ∀ x y, AllQ P' (rde x y)) :
    ∀ fuel c n acc, AllS P' (cancelExpLoopX η₀ b rde fuel c n acc)
  | 0, c, n, acc, qs, h => by simp [cancelExpLoopX] at h
  | fuel + 1, c, n, acc, qs, h => by
    unfold cancelExpLoopX at h
    split_ifs at h
    split at h
    · split_ifs at h
      exact cancelExpLoopX_Q η₀ b rde hr fuel _ _ _ _ h
    · cases h
    · cases h; exact hr _ _ _ ‹_›

theorem cancelExpStageX_Q (ask : K → Q') (η₀ b : K) (ansb : ExpLogDerivAns K)
    (hb : ansb = .undecided → P' (ask b))
    (intAns : Ans3 (Poly K) Q') (rde : K → K → Ans3 K Q') (c : Poly K) (n : ℤ)
    (hi : AllQ P' intAns) (hr : ∀ x y, AllQ P' (rde x y)) :
    AllS P' (cancelExpStageX ask η₀ b ansb intAns rde c n) := by
  intro qs h
  unfold cancelExpStageX at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h
    · cases h
    · cases h; exact hi _ rfl
  · exact cancelExpLoopX_Q P' η₀ b rde hr _ _ _ _ _ h
  · have hl := cancelExpLoopX_Q P' η₀ b rde hr (c.natDegree + 2) c n 0
    generalize cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0 = o at h hl
    cases o with
    | no => cases h; intro q hq; rw [List.mem_singleton] at hq; subst hq; exact hb rfl
    | undecided qs' =>
      cases h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hb rfl
      · exact hl _ rfl q hq
    | sol q => cases h
    | reject => cases h

theorem intExpX_Q (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q') (deriv : K → Ans3 K Q')
    (c : Poly K) (n : ℤ) (hr : ∀ x y, AllQ P' (rde x y)) (hd : ∀ x, AllQ P' (deriv x)) :
    AllQ P' (intExpX η₀ b m z rde deriv c n) := by
  intro qs h
  unfold intExpX at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_Q P' _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

theorem cancelExpZeroX_Q (η₀ : K) (rde : K → K → Ans3 K Q') (deriv : K → Ans3 K Q')
    (c : Poly K) (n : ℤ) (hr : ∀ x y, AllQ P' (rde x y)) (hd : ∀ x, AllQ P' (deriv x)) :
    AllS P' (cancelExpZeroX η₀ rde deriv c n) := by
  intro qs h
  unfold cancelExpZeroX at h
  split_ifs at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_Q P' _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

end Gen

end Risch.Exp
