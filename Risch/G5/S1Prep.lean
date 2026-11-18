import Risch.G5.BaseDisc

/-!
# ADR 0038 S1, part 1: small facts for Theorem K′'s assembly

* `mem_holoIdx`: a row `(i, j)` of the Taylor matrix has `1 ≤ j < n` and `n·i + n + 1 ≤ j·d`.
* `dist_of_isDist`: Mathlib's distinguished polynomials are ADR 0023's `Dist`.
* `ps_eq_map`: ADR 0023's `ps` is `PowerSeries.map ι`.
* `coords_ofFn`: the coordinates of `Σ_j b_j Yʲ` are `b`.
* `notDA_contra`: if every place of `E` is `A`'s, `notDA` fails.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma mem_holoIdx {n d i j : ℕ} (h : (i, j) ∈ holoIdx n d) :
    1 ≤ j ∧ j < n ∧ n * i + n + 1 ≤ j * d := by
  unfold holoIdx at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨j', hj', i', -, hcond, rfl, rfl⟩ := h
  exact ⟨by omega, by omega, hcond⟩

lemma dist_of_isDist {W : ℤ_[p][X]} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    Risch.Jac.Padic.Dist W := by
  refine ⟨hW.monic, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro i
  rw [coeff_sub, coeff_X_pow]
  show _ ∈ Ideal.span {(p : ℤ_[p])}
  rw [← PadicInt.maximalIdeal_eq_span_p]
  split_ifs with h
  · subst h; rw [hW.monic.coeff_natDegree, sub_self]; exact zero_mem _
  · rw [sub_zero]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact hW.mem h
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _

lemma ps_eq_map (Q : ℤ_[p][X]) :
    Risch.Jac.Padic.ps Q = PowerSeries.map ι (Q : PowerSeries ℤ_[p]) := by
  ext k
  rw [Risch.Jac.Padic.coeff_ps, PowerSeries.coeff_map, Polynomial.coeff_coe]
  rfl

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
/-- **The coordinates of `Σ_j b_j Yʲ` are `b`.** -/
lemma coords_ofFn (f : PQ) (hf : superF C = some f) (b : Fin C.n → ℚ[X]) :
    coords C (∑ j : Fin C.n, Polynomial.C (b j) * X ^ (j : ℕ)) = b := by
  have hdeg : (∑ j : Fin C.n, Polynomial.C (b j) * X ^ (j : ℕ)).natDegree < C.n := by
    have hn : 2 ≤ C.n := two_le_n_of_superF hf
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := C.n - 1) fun j _ => ?_) (by omega)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.2; omega
  funext j
  rw [coords, (modByMonic_eq_self_iff (toPoly_monic C)).2 (by
    rw [degree_eq_natDegree (toPoly_monic C).ne_zero, natDegree_toPoly]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hdeg)), finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow]; simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow]
    simp only [show ¬ ((j : ℕ) = k) from fun h => hk (Fin.ext h.symm), ite_false]
  · simp

/-- **`notDA` fails if every place of `E` is `A`'s.** -/
lemma notDA_contra (s : WSupp) (E : Mults) (hE : checkMults s E = true) (A : ℕ × ℕ)
    (hall : ∀ x : LPlace s, multAt s E x ≠ 0 → ((x.1 : ℕ), (x.2 : ℕ)) = A)
    (hDA : notDA E A = true) : False := by
  simp only [notDA, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hDA
  obtain ⟨i, hi, j, hj, hne, hpos⟩ := hDA
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hE
  have hi' : i < s.fins.length := by omega
  have hj' : j < s.fins[i].places.length := by
    have := hl2 i hi'; omega
  have := hall ⟨⟨i, hi'⟩, ⟨j, hj'⟩⟩ (by simp only [multAt]; omega)
  exact hne this

end Risch.G5
