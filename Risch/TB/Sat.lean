import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Basic

/-!
# ADR 0055 stage 2b-ii-a′: the saturation invariant (Sat), abstract form

The split radicals are recorded by their root sets (over `ℂ`, after `κ`; level-0 squarefree pieces,
so a radical's order at a root is `0` or `1`). **(Sat)** for a list `R` of root sets: a rational
vector whose point sums `Σᵢ rᵢ·[a ∈ Rᵢ]` are integral at every point is integral (`SatF`).

A new radical `S` keeps (Sat) when it has a **separating functional** (`Sep`): an integral
combination `χ` of point indicators vanishing on every earlier radical and `1` on `S`
(`satF_snoc`). The builder provides `χ = [α]` (an uncovered part) or `[α] − [β]` (a split part of a
covered atom), ADR 0055 "2b-ii-a: L5's purity step needs a new invariant" and its review.
-/

namespace Risch.TB.Sat

variable {α : Type*} [DecidableEq α]

/-- The indicator of `a ∈ S`, as a rational. -/
def ind (S : Finset α) (a : α) : ℚ := if a ∈ S then 1 else 0

/-- An integral combination of point indicators, evaluated on a set. -/
def chi (L : List (α × ℤ)) (S : Finset α) : ℚ := (L.map fun ac => (ac.2 : ℚ) * ind S ac.1).sum

/-- **(Sat)** for a list of root sets. -/
def SatF (R : List (Finset α)) : Prop :=
  ∀ r : Fin R.length → ℚ, (∀ a : α, ∃ z : ℤ, ∑ i, r i * ind (R.get i) a = z) → ∀ i, ∃ z : ℤ, r i = z

/-- A separating functional for a new set `S` against the list `R`. -/
def Sep (R : List (Finset α)) (S : Finset α) : Prop :=
  ∃ L : List (α × ℤ), (∀ T ∈ R, chi L T = 0) ∧ chi L S = 1

theorem satF_nil : SatF ([] : List (Finset α)) := fun _ _ i => Fin.elim0 i

theorem isInt_sum_mul {L : List (α × ℤ)} {f : α → ℚ} (hf : ∀ a, ∃ z : ℤ, f a = z) :
    ∃ z : ℤ, (L.map fun ac => (ac.2 : ℚ) * f ac.1).sum = z := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons ac L ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hf ac.1
    exact ⟨ac.2 * w + z, by simp [hz, hw]⟩

theorem chi_swap {n : ℕ} (L : List (α × ℤ)) (r : Fin n → ℚ) (R : Fin n → Finset α) :
    (L.map fun ac => (ac.2 : ℚ) * ∑ i, r i * ind (R i) ac.1).sum = ∑ i, r i * chi L (R i) := by
  induction L with
  | nil => simp [chi]
  | cons ac L ih =>
    simp only [chi] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **(Sat) is kept by a separated new radical.** -/
theorem satF_snoc {R : List (Finset α)} {S : Finset α} (hR : SatF R) (hS : Sep R S) :
    SatF (R ++ [S]) := by
  obtain ⟨L, h0, h1⟩ := hS
  intro r hr
  set n := R.length
  have hlen : (R ++ [S]).length = n + 1 := by simp [n]
  -- the last coordinate
  let r' : Fin (n + 1) → ℚ := fun i => r (Fin.cast hlen.symm i)
  have hget : ∀ i : Fin (n + 1), (R ++ [S]).get (Fin.cast hlen.symm i) =
      Fin.lastCases S (fun j => R.get j) i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [List.getElem_append_right, n]
    · simp [List.getElem_append_left, n]
  have hsum : ∀ a, ∑ i, r i * ind ((R ++ [S]).get i) a =
      ∑ i : Fin (n + 1), r' i * ind (Fin.lastCases S (fun j => R.get j) i) a := by
    intro a
    rw [← (Fin.castOrderIso hlen.symm).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r', RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    rw [hget]
  have hlast : ∃ z : ℤ, r' (Fin.last n) = z := by
    obtain ⟨z, hz⟩ := isInt_sum_mul (L := L) (f := fun a =>
      ∑ i : Fin (n + 1), r' i * ind (Fin.lastCases S (fun j => R.get j) i) a)
      (fun a => by obtain ⟨z, hz⟩ := hr a; exact ⟨z, by rw [← hsum, hz]⟩)
    refine ⟨z, ?_⟩
    rw [chi_swap, Fin.sum_univ_castSucc] at hz
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, h1, mul_one] at hz
    rw [Finset.sum_eq_zero (fun i _ => by rw [h0 _ (List.get_mem R i), mul_zero]), zero_add] at hz
    exact hz
  obtain ⟨zl, hzl⟩ := hlast
  have hold : ∀ j : Fin n, ∃ z : ℤ, r' j.castSucc = z := by
    refine hR (fun j => r' j.castSucc) fun a => ?_
    obtain ⟨z, hz⟩ := hr a
    refine ⟨z - zl * (if a ∈ S then 1 else 0), ?_⟩
    rw [hsum, Fin.sum_univ_castSucc] at hz
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hz
    rw [hzl] at hz
    push_cast
    rw [← hz]
    simp [ind]
    rfl
  intro i
  have := Fin.lastCases (motive := fun k => ∃ z : ℤ, r' k = z) ⟨zl, hzl⟩ hold (Fin.cast hlen i)
  simpa [r'] using this

end Risch.TB.Sat
