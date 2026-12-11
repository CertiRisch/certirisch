import Risch.AlgC.M4.P6.Model

/-!
# ADR 0062 P6: Riemann's inequality on P, the monomials of weight `≤ M`

`idxP n M = {(j, i) : j < n, i + j ≤ M}` (`xⁱyʲ`), `monoP` the vector with `Xⁱ` at slot `j`:
- `card_idxP`: `2·|idxP n M| = n·(2M + 3 − n)` for `n ≤ M + 1`;
- `monoP_linIndep`; `weight_of_span`: every `b` in the span has `deg bⱼ + j ≤ M`;
- `genusP_two`: `2·genusP n = (n − 1)(n − 2)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial

/-- The monomials `xⁱyʲ` of weight `i + j ≤ M`, as pairs `(j, i)` with `j < n`. -/
def idxP (n M : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).biUnion fun j => (Finset.range (M + 1 - j)).image fun i => (j, i)

lemma mem_idxP (n M : ℕ) (x : ℕ × ℕ) : x ∈ idxP n M ↔ x.1 < n ∧ x.2 + x.1 ≤ M := by
  simp only [idxP, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨hj, by simp; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, by omega, rfl⟩

lemma card_idxP_aux (n M : ℕ) : (idxP n M).card = ∑ j ∈ Finset.range n, (M + 1 - j) := by
  rw [idxP, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i', -, h⟩ := Finset.mem_image.1 h2
    exact hab (congrArg Prod.fst h).symm

/-- **The count of monomials**: `2·|idxP n M| = n·(2M + 3 − n)` (`= n(M + 1) − n(n − 1)/2`, doubled). -/
theorem card_idxP (n M : ℕ) (hn : n ≤ M + 1) : 2 * ((idxP n M).card : ℤ) = n * (2 * M + 3 - n) := by
  rw [card_idxP_aux]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- `2·genus = (n − 1)(n − 2)`. -/
theorem genusP_two (n : ℕ) : 2 * (genusP n : ℤ) = ((n - 1) * (n - 2) : ℕ) := by
  rw [genusP]
  have h : 2 ∣ (n - 1) * (n - 2) := by
    rw [show n - 2 = n - 1 - 1 by omega]
    exact even_iff_two_dvd.1 (Nat.even_mul_pred_self (n - 1))
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' h]

section Mono

variable {k : Type} [Field k]

/-- The monomial `xⁱyʲ` as a vector. -/
noncomputable def monoP (n : ℕ) (x : ℕ × ℕ) : Fin n → k[X] := fun j => if (j : ℕ) = x.1 then X ^ x.2 else 0

theorem monoP_linIndep (n M : ℕ) :
    LinearIndependent k (fun x : idxP n M => monoP (k := k) n x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha x
  have hx := (mem_idxP n M x.1).1 x.2
  have h := congrArg (fun b : Fin n → k[X] => (b ⟨x.1.1, hx.1⟩).coeff x.1.2) ha
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, finsetSum_coeff, coeff_smul, smul_eq_mul,
    coeff_zero] at h
  rw [Finset.sum_eq_single x] at h
  · simpa [monoP] using h
  · intro y _ hyx
    simp only [monoP]
    split_ifs with h1
    · rw [coeff_X_pow, if_neg, mul_zero]
      intro h2
      exact hyx (Subtype.ext (Prod.ext h1.symm h2.symm))
    · simp
  · simp

/-- Every vector in the span of the monomials has weight `≤ M`. -/
theorem weight_of_span (n M : ℕ) (hnM : n ≤ M + 1) (b : Fin n → k[X])
    (hb : b ∈ Submodule.span k (Set.range fun x : idxP n M => monoP (k := k) n x.1)) (j : Fin n) :
    (b j).natDegree + j ≤ M := by
  suffices ∀ i, (b j).coeff i ≠ 0 → i + j ≤ M by
    by_cases h0 : b j = 0
    · rw [h0, natDegree_zero, zero_add]; have := j.2; omega
    · exact this _ (by rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 h0)
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    intro i hi
    have hy := (mem_idxP n M y.1).1 y.2
    simp only [monoP] at hi
    split_ifs at hi with h1
    · rw [coeff_X_pow] at hi
      split_ifs at hi with h2
      · rw [h2, h1]; exact hy.2
      · exact absurd rfl hi
    · exact absurd (coeff_zero i) hi
  | zero => intro i h; simp at h
  | add x y _ _ hx hy =>
    intro i h
    simp only [Pi.add_apply, coeff_add] at h
    by_cases hx0 : (x j).coeff i = 0
    · exact hy i (by simpa [hx0] using h)
    · exact hx i hx0
  | smul a x _ hx =>
    intro i h
    simp only [Pi.smul_apply, coeff_smul, smul_eq_mul] at h
    exact hx i (right_ne_zero_of_mul h)

end Mono

end Risch.AlgC.M4.P6
