import Risch.AlgC.M1.PrinVal

/-!
# ADR 0054 stage M1e: coefficients of `combU` over `unknowns` (M1-S11 completeness)

`unknowns` lists each `(i, j)` with `j ≤ degBnd i` once, so the `xʲ`-coefficient of coordinate
`i` of `combU us v` is `v` at the index of `(i, j)` (`coeff_combU_getElem`), and zero for pairs not
listed. Hence `combU` stays within the bounds (`deg_combU_le`), is nonzero for `v ≠ 0`, and
every coordinate vector within the bounds is some `combU` (`combU_coeffs`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

lemma lget_monoU (n i j i0 : ℕ) (hi0 : i0 < n) :
    tp (lget (monoU n i j) i0) = if i0 = i then X ^ j else 0 := by
  simp only [monoU, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi0,
    Option.map_some, Option.getD_some]
  split_ifs <;> simp [CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly, CPolynomial.toPoly_zero]

lemma mem_unknowns (n m dδ : ℕ) (dinf : ℤ) (p : ℕ × ℕ) :
    p ∈ unknowns n m dδ dinf ↔ p.1 < n ∧ (p.2 : ℤ) ≤ degBnd n m dδ dinf p.1 := by
  obtain ⟨i, j⟩ := p
  simp only [unknowns, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩
    exact ⟨hi', by omega⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, by omega, rfl, rfl⟩

lemma nodup_unknowns (n m dδ : ℕ) (dinf : ℤ) : (unknowns n m dδ dinf).Nodup := by
  unfold unknowns
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun a b h => by simpa using h, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
  intro a b _ _ hab x hxa hxb
  simp only [List.mem_map] at hxa hxb
  obtain ⟨_, _, rfl⟩ := hxa
  obtain ⟨_, _, h⟩ := hxb
  exact hab (by simpa using (congrArg Prod.fst h).symm)

/-- The coefficients of a coordinate of `combU`. -/
lemma coeff_combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) (i j : ℕ) (hi : i < n) :
    (tp (lget (combU n us v) i)).coeff j =
      ∑ c ∈ Finset.range us.length, if us.getD c (0, 0) = (i, j) then v c else 0 := by
  rw [lget_combU]
  have htp : ∀ (f : ℕ → PQ) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := ℚ)) f S
  rw [htp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pC, lget_monoU _ _ _ _ hi]
  obtain ⟨i', j'⟩ := us.getD c (0, 0)
  by_cases h1 : i = i'
  · subst h1
    simp only [ite_true, coeff_C_mul_X_pow, Prod.mk.injEq, true_and]
    by_cases h2 : j = j' <;> simp [h2, eq_comm]
  · have h3 : ¬ (i', j') = (i, j) := fun h => h1 (congrArg Prod.fst h).symm
    simp [h1, h3]

variable {n m dδ : ℕ} {dinf : ℤ}

/-- **Extraction:** the coefficient at a listed pair is the vector's entry there. -/
lemma coeff_combU_getElem (v : ℕ → ℚ) (c0 : ℕ) (hc0 : c0 < (unknowns n m dδ dinf).length) :
    (tp (lget (combU n (unknowns n m dδ dinf) v) (unknowns n m dδ dinf)[c0].1)).coeff
      (unknowns n m dδ dinf)[c0].2 = v c0 := by
  set us := unknowns n m dδ dinf
  have hi := ((mem_unknowns n m dδ dinf _).1 (List.getElem_mem hc0)).1
  rw [coeff_combU n us v _ _ hi, Finset.sum_eq_single c0]
  · rw [List.getD_eq_getElem _ _ hc0, if_pos rfl]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [List.getD_eq_getElem _ _ hb, if_neg]
    intro h
    exact hne ((nodup_unknowns n m dδ dinf).getElem_inj_iff.1 (by rw [h]))
  · intro h; exact absurd (Finset.mem_range.2 hc0) h

/-- An unlisted pair has coefficient zero. -/
lemma coeff_combU_not_mem (v : ℕ → ℚ) (i j : ℕ) (hi : i < n) (hp : (i, j) ∉ unknowns n m dδ dinf) :
    (tp (lget (combU n (unknowns n m dδ dinf) v) i)).coeff j = 0 := by
  rw [coeff_combU n _ v _ _ hi]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [List.getD_eq_getElem _ _ hc, if_neg]
  intro h; exact hp (h ▸ List.getElem_mem hc)

/-- **`combU` stays within the bounds.** -/
lemma deg_combU_le (v : ℕ → ℚ) (i : ℕ) (hi : i < n)
    (h0 : tp (lget (combU n (unknowns n m dδ dinf) v) i) ≠ 0) :
    ((tp (lget (combU n (unknowns n m dδ dinf) v) i)).natDegree : ℤ) ≤ degBnd n m dδ dinf i := by
  by_contra hc
  apply h0
  apply Polynomial.leadingCoeff_eq_zero.1
  exact coeff_combU_not_mem v i _ hi fun hm => hc ((mem_unknowns n m dδ dinf _).1 hm).2

/-- **Every coordinate vector within the bounds is a `combU`.** -/
lemma combU_coeffs (u : List PQ)
    (hu : ∀ k < n, tp (lget u k) ≠ 0 → ((tp (lget u k)).natDegree : ℤ) ≤ degBnd n m dδ dinf k)
    (i : ℕ) (hi : i < n) :
    tp (lget (combU n (unknowns n m dδ dinf) fun c =>
      (tp (lget u ((unknowns n m dδ dinf).getD c (0, 0)).1)).coeff ((unknowns n m dδ dinf).getD c (0, 0)).2) i) =
      tp (lget u i) := by
  set us := unknowns n m dδ dinf
  ext j
  by_cases hp : (i, j) ∈ us
  · obtain ⟨c0, hc0, hc0e⟩ := List.getElem_of_mem hp
    have := coeff_combU_getElem (n := n) (m := m) (dδ := dδ) (dinf := dinf)
      (fun c => (tp (lget u (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2) c0 hc0
    rw [hc0e] at this
    rw [this, List.getD_eq_getElem _ _ hc0, hc0e]
  · rw [coeff_combU_not_mem _ i j hi hp]
    symm
    by_cases h0 : tp (lget u i) = 0
    · rw [h0, coeff_zero]
    · apply coeff_eq_zero_of_natDegree_lt
      have := hu i hi h0
      by_contra hc
      exact hp ((mem_unknowns n m dδ dinf _).2 ⟨hi, by dsimp only; omega⟩)

end Risch.AlgC.M1
