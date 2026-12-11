import Risch.TB.SatW

/-!
# ADR 0063 step 2: (Sat) by generator index, for pieces at any level

`SatW`'s `SatI`/`satI_snoc` with the pieces and the points abstract (`Pc`, `α`): for the empty-ledger
class the split radicals are pieces at any level (and exp generators, with the piece `X`), and their
points are tagged irreducible factors.
-/

namespace Risch.TB.NL

open Risch.TB.Sat

variable {Pc α : Type*} [DecidableEq α]

/-- A generator's term in a point sum. -/
noncomputable def tmG (rs : Pc → Finset α) (o : Option Pc) (r : ℚ) (a : α) : ℚ :=
  match o with | some x => r * ind (rs x) a | none => 0

/-- **(Sat) by generator index.** -/
def SatIG (rs : Pc → Finset α) (cls : List (Option Pc)) : Prop :=
  ∀ r : ℕ → ℚ, (∀ a : α, ∃ z : ℤ, ∑ j ∈ Finset.range cls.length, tmG rs (cls.getD j none) (r j) a = z) →
    ∀ j x, cls.getD j none = some x → ∃ z : ℤ, r j = z

theorem satIG_nil (rs : Pc → Finset α) : SatIG rs [] := fun _ _ j x h => by simp at h

theorem getD_snoc_lt' {β : Type*} {l : List β} {x d : β} {j : ℕ} (h : j < l.length) :
    (l ++ [x]).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq' {β : Type*} {l : List β} {x d : β} : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp

theorem chi_tmG (rs : Pc → Finset α) (L : List (α × ℤ)) (o : Option Pc) (r : ℚ) :
    (L.map fun ac => (ac.2 : ℚ) * tmG rs o r ac.1).sum =
      (match o with | some x => r * chi L (rs x) | none => 0) := by
  cases o with
  | none => simp [tmG]
  | some x =>
    simp only [tmG, chi]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun ac _ => ?_
    ring

theorem satIG_snoc {rs : Pc → Finset α} {cls : List (Option Pc)} (h : SatIG rs cls)
    (x : Option Pc) (hx : ∀ y, x = some y → Sep (cls.filterMap (Option.map rs)) (rs y)) :
    SatIG rs (cls ++ [x]) := by
  intro r hr
  set n := cls.length
  have hsplit : ∀ a, ∑ j ∈ Finset.range (cls ++ [x]).length, tmG rs ((cls ++ [x]).getD j none) (r j) a =
      ∑ j ∈ Finset.range n, tmG rs (cls.getD j none) (r j) a + tmG rs x (r n) a := by
    intro a
    rw [show (cls ++ [x]).length = n + 1 by simp [n], Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [getD_snoc_lt' (Finset.mem_range.mp hj)]
    · rw [getD_snoc_eq']
  have hnew : ∀ y, x = some y → ∃ z : ℤ, r n = z := by
    intro y hxy
    obtain ⟨L, h0, h1⟩ := hx y hxy
    obtain ⟨z, hz⟩ := isInt_sum_mul (L := L) (f := fun a => ∑ j ∈ Finset.range (cls ++ [x]).length,
      tmG rs ((cls ++ [x]).getD j none) (r j) a) hr
    refine ⟨z, ?_⟩
    rw [← hz]
    simp only [hsplit, mul_add, List.sum_map_add, ← Finset.mul_sum]
    rw [show (L.map fun ac => (ac.2 : ℚ) * ∑ j ∈ Finset.range n, tmG rs (cls.getD j none) (r j) ac.1) =
      L.map fun ac => ∑ j ∈ Finset.range n, (ac.2 : ℚ) * tmG rs (cls.getD j none) (r j) ac.1 by
        simp only [Finset.mul_sum], Risch.TB.Sat.list_sum_comm]
    rw [Finset.sum_eq_zero fun j hj => ?_, zero_add, chi_tmG, hxy]
    · simp [h1]
    · rw [chi_tmG]
      cases hc : cls.getD j none with
      | none => rfl
      | some y' =>
        simp only
        rw [h0 (rs y') (List.mem_filterMap.mpr ⟨some y', ?_, rfl⟩), mul_zero]
        rw [List.getD_eq_getElem?_getD] at hc
        cases hj' : cls[j]? with
        | none => rw [hj'] at hc; cases hc
        | some y'' => rw [hj'] at hc; simp at hc; subst hc; exact List.mem_of_getElem? hj'
  refine fun j y hjy => ?_
  by_cases hjn : j < n
  · refine h r (fun a => ?_) j y (by rwa [getD_snoc_lt' hjn] at hjy)
    obtain ⟨z, hz⟩ := hr a
    cases hx' : x with
    | none => exact ⟨z, by rw [← hz, hsplit, hx']; simp only [tmG, add_zero]; rfl⟩
    | some y' =>
      obtain ⟨w, hw⟩ := hnew y' hx'
      refine ⟨z - w * (if a ∈ rs y' then 1 else 0), ?_⟩
      rw [hsplit, hx'] at hz
      push_cast
      rw [← hz, ← hw]
      simp [tmG, ind]
      rfl
  · have hjn' : j = n := by
      have : j < (cls ++ [x]).length := by
        by_contra hc; rw [List.getD_eq_default _ _ (by omega)] at hjy; cases hjy
      simp [n] at this ⊢; omega
    subst hjn'
    rw [getD_snoc_eq'] at hjy
    exact hnew y hjy

/-- A functional restricted to the points satisfying `P`. -/
theorem chi_filter (P : α → Prop) [DecidablePred P] (L : List (α × ℤ)) (S : Finset α)
    (hS : ∀ a ∈ S, P a) : chi (L.filter fun ac => P ac.1) S = chi L S := by
  induction L with
  | nil => rfl
  | cons ac L ih =>
    by_cases h : P ac.1
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, chi, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, chi, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih, ind, if_neg (fun hm => h (hS _ hm))]; simp

theorem chi_filter_out (P : α → Prop) [DecidablePred P] (L : List (α × ℤ)) (T : Finset α)
    (hT : ∀ a ∈ T, ¬ P a) : chi (L.filter fun ac => P ac.1) T = 0 := by
  induction L with
  | nil => rfl
  | cons ac L ih =>
    by_cases h : P ac.1
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, chi, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, ind, if_neg (fun hm => hT _ hm h)]; simp
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte] ; exact ih

/-- **A separation within one class of points extends to sets outside it.** -/
theorem sep_extend (P : α → Prop) [DecidablePred P] {R R' : List (Finset α)} {S : Finset α}
    (h : Sep R S) (hS : ∀ a ∈ S, P a)
    (hR' : ∀ T ∈ R', (∀ a ∈ T, P a) ∧ T ∈ R ∨ ∀ a ∈ T, ¬ P a) : Sep R' S := by
  obtain ⟨L, h0, h1⟩ := h
  refine ⟨L.filter fun ac => P ac.1, fun T hT => ?_, by rw [chi_filter P L S hS, h1]⟩
  rcases hR' T hT with ⟨hP, hm⟩ | hn
  · rw [chi_filter P L T hP, h0 T hm]
  · exact chi_filter_out P L T hn

end Risch.TB.NL
