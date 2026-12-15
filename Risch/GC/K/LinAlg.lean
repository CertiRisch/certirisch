import Risch.GC.K.DivDefs
import Risch.GC.K.Sep

/-!
# Divisors: the left-inverse check, as injectivity (ADR 0029, stage G3b)

`leftInv L cols = true` (`L·Ψ = I`, `Ψ` given by its columns) makes `Ψ` injective: a coefficient
vector `c` with `Σ_b c_b · Ψ[b][r] = 0` for every row `r` is zero (`leftInv_inj`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Finset

/-- The checker's dot product, as a sum over the first list's indices. -/
lemma zip_dot_eq (l m : List K) :
    ((l.zip m).map fun p => p.1 * p.2).sum = ∑ r ∈ range l.length, l.getD r 0 * m.getD r 0 := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil =>
      simp only [List.zip_nil_right, List.map_nil, List.sum_nil]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      simp
    | cons b m =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ']
      simp [add_comm]

/-- **Injectivity from a left inverse.** -/
lemma leftInv_inj {L cols : List (List K)} (h : leftInv L cols = true) (c : ℕ → K)
    (hc : ∀ r, ∑ b ∈ range cols.length, c b * (cols.getD b []).getD r 0 = 0) :
    ∀ a < cols.length, c a = 0 := by
  simp only [leftInv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨-, hI⟩ := h
  intro a ha
  have key : c a = ∑ b ∈ range cols.length, c b *
      ∑ r ∈ range (L.getD a []).length, (L.getD a []).getD r 0 * (cols.getD b []).getD r 0 := by
    rw [Finset.sum_eq_single_of_mem a (mem_range.2 ha)]
    · rw [← zip_dot_eq, hI a ha a ha, if_pos rfl, mul_one]
    · intro b hb hba
      rw [← zip_dot_eq, hI a ha b (mem_range.1 hb), if_neg (Ne.symm hba), mul_zero]
  rw [key]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  rw [show (∑ b ∈ range cols.length, c b * ((L.getD a []).getD r 0 * (cols.getD b []).getD r 0)) =
      (L.getD a []).getD r 0 * ∑ b ∈ range cols.length, c b * (cols.getD b []).getD r 0 by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring, hc r, mul_zero]

/-- Columns built from fixed-length blocks: if `c` kills every row of every block, it kills every
row of the concatenation. -/
lemma rows_zero_of_blocks {ι : Type*} (ps : List ι) (g : ι → ℕ → List K) (ℓ : ι → ℕ)
    (hℓ : ∀ p ∈ ps, ∀ b, (g p b).length = ℓ p) (c : ℕ → K) (S : Finset ℕ)
    (h : ∀ p ∈ ps, ∀ q, ∑ b ∈ S, c b * (g p b).getD q 0 = 0) :
    ∀ q, ∑ b ∈ S, c b * (ps.flatMap fun p => g p b).getD q 0 = 0 := by
  induction ps with
  | nil => intro q; simp
  | cons p ps ih =>
    intro q
    have hp := hℓ p (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hq : q < ℓ p
    · rw [show (∑ b ∈ S, c b * (g p b ++ ps.flatMap fun p => g p b).getD q 0) =
          ∑ b ∈ S, c b * (g p b).getD q 0 from
        sum_congr rfl fun b _ => by rw [List.getD_append _ _ _ _ (by rw [hp b]; exact hq)]]
      exact h p (List.mem_cons_self ..) q
    · rw [show (∑ b ∈ S, c b * (g p b ++ ps.flatMap fun p => g p b).getD q 0) =
          ∑ b ∈ S, c b * (ps.flatMap fun p => g p b).getD (q - ℓ p) 0 from
        sum_congr rfl fun b _ => by
          rw [List.getD_append_right _ _ _ _ (by rw [hp b]; omega), hp b]]
      exact ih (fun p' hp' => hℓ p' (List.mem_cons_of_mem _ hp'))
        (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')) _

end Risch.GC.K
