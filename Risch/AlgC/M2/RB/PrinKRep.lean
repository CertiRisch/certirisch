import Risch.AlgC.M2.RB.PrinKOrd
import Risch.AlgC.M1.PrinRep

/-!
# ADR 0058 part B, B3: coefficients of `combUK` over `unknowns` (M2-S11K completeness)

Milestone 1's `PrinRep` over `K`: the `xʲ`-coefficient of coordinate `i` of `combUK us v` is `v` at the
index of `(i, j)` in `unknowns`, zero for unlisted pairs; so `combUK` stays within the bounds, and
every coordinate vector within the bounds is some `combUK` (`combUK_coeffs`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

lemma lget_monoUK (n i j i0 : ℕ) (hi0 : i0 < n) :
    tp (lget (monoUK (K := K) n i j) i0) = if i0 = i then X ^ j else 0 := by
  simp only [monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi0,
    Option.map_some, Option.getD_some]
  split_ifs <;> simp [CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, CPolynomial.toPoly_zero]

variable [CharZero K]

omit [CharZero K] in
lemma coeff_combUK (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → K) (i j : ℕ) (hi : i < n) :
    (tp (lget (combUK n us v) i)).coeff j =
      ∑ c ∈ Finset.range us.length, if us.getD c (0, 0) = (i, j) then v c else 0 := by
  rw [lget_combUK]
  have htp : ∀ (f : ℕ → Poly K) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := K)) f S
  rw [htp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, show tp (pCK (v c)) = Polynomial.C (v c) from CPolynomial.C_toPoly _,
    lget_monoUK _ _ _ _ hi]
  obtain ⟨i', j'⟩ := us.getD c (0, 0)
  by_cases h1 : i = i'
  · subst h1
    simp only [ite_true, coeff_C_mul_X_pow, Prod.mk.injEq, true_and]
    by_cases h2 : j = j' <;> simp [h2, eq_comm]
  · have h3 : ¬ (i', j') = (i, j) := fun h => h1 (congrArg Prod.fst h).symm
    simp [h1, h3]

variable {n m dδ : ℕ} {dinf : ℤ}

lemma coeff_combUK_getElem (v : ℕ → K) (c0 : ℕ) (hc0 : c0 < (M1.unknowns n m dδ dinf).length) :
    (tp (lget (combUK n (M1.unknowns n m dδ dinf) v) (M1.unknowns n m dδ dinf)[c0].1)).coeff
      (M1.unknowns n m dδ dinf)[c0].2 = v c0 := by
  set us := M1.unknowns n m dδ dinf
  have hi := ((M1.mem_unknowns n m dδ dinf _).1 (List.getElem_mem hc0)).1
  rw [coeff_combUK n us v _ _ hi, Finset.sum_eq_single c0]
  · rw [List.getD_eq_getElem _ _ hc0, if_pos rfl]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [List.getD_eq_getElem _ _ hb, if_neg]
    intro h
    exact hne ((M1.nodup_unknowns n m dδ dinf).getElem_inj_iff.1 (by rw [h]))
  · intro h; exact absurd (Finset.mem_range.2 hc0) h

lemma coeff_combUK_not_mem (v : ℕ → K) (i j : ℕ) (hi : i < n) (hp : (i, j) ∉ M1.unknowns n m dδ dinf) :
    (tp (lget (combUK n (M1.unknowns n m dδ dinf) v) i)).coeff j = 0 := by
  rw [coeff_combUK n _ v _ _ hi]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [List.getD_eq_getElem _ _ hc, if_neg]
  intro h; exact hp (h ▸ List.getElem_mem hc)

lemma deg_combUK_le (v : ℕ → K) (i : ℕ) (hi : i < n)
    (h0 : tp (lget (combUK n (M1.unknowns n m dδ dinf) v) i) ≠ 0) :
    ((tp (lget (combUK n (M1.unknowns n m dδ dinf) v) i)).natDegree : ℤ) ≤ M1.degBnd n m dδ dinf i := by
  by_contra hc
  apply h0
  apply Polynomial.leadingCoeff_eq_zero.1
  exact coeff_combUK_not_mem v i _ hi fun hm => hc ((M1.mem_unknowns n m dδ dinf _).1 hm).2

lemma combUK_coeffs (u : List (Poly K))
    (hu : ∀ k < n, tp (lget u k) ≠ 0 → ((tp (lget u k)).natDegree : ℤ) ≤ M1.degBnd n m dδ dinf k)
    (i : ℕ) (hi : i < n) :
    tp (lget (combUK n (M1.unknowns n m dδ dinf) fun c =>
      (tp (lget u ((M1.unknowns n m dδ dinf).getD c (0, 0)).1)).coeff
        ((M1.unknowns n m dδ dinf).getD c (0, 0)).2) i) = tp (lget u i) := by
  set us := M1.unknowns n m dδ dinf
  ext j
  by_cases hp : (i, j) ∈ us
  · obtain ⟨c0, hc0, hc0e⟩ := List.getElem_of_mem hp
    have := coeff_combUK_getElem (n := n) (m := m) (dδ := dδ) (dinf := dinf)
      (fun c => (tp (lget u (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2) c0 hc0
    rw [hc0e] at this
    rw [this, List.getD_eq_getElem _ _ hc0, hc0e]
  · rw [coeff_combUK_not_mem _ i j hi hp]
    symm
    by_cases h0 : tp (lget u i) = 0
    · rw [h0, coeff_zero]
    · apply coeff_eq_zero_of_natDegree_lt
      have := hu i hi h0
      by_contra hc
      exact hp ((M1.mem_unknowns n m dδ dinf _).2 ⟨hi, by dsimp only; omega⟩)

end Risch.AlgC.M2
