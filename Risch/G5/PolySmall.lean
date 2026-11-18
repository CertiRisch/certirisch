import Risch.G5.ShiftSmall

/-!
# ADR 0038 P4, part 17: `b(x_A + t) ≡ 0 mod tᴷ` ⇒ `b ≡ b_K·(x − x_A)ᴷ mod p`

`poly_small`: for `b ∈ ℚ[x]` with `p`-integral coefficients, `deg b ≤ K`, `x_A` `p`-integral, if the
first `K` coefficients of `b(x_A + t)` lie in `p·ℤ_p` then every coefficient of
`b − b_K·(x − x_A)ᴷ` does (over `ℤ_p`: `b(x_A + t) − b_K tᴷ` has all coefficients in `p`, and so does
its composition with `t = x − x_A`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

/-- Composition preserves "all coefficients in `I`". -/
lemma comp_mem_map_C {R : Type*} [CommRing R] (I : Ideal R) {H : R[X]} (hH : H ∈ Ideal.map C I)
    (q : R[X]) : H.comp q ∈ Ideal.map C I := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  exact Ideal.mem_map_C_iff.1 hH e

/-- The top coefficient survives the shift. -/
lemma coeff_comp_X_add_C_top {R : Type*} [CommRing R] [IsDomain R] (P : R[X]) (a : R) (K : ℕ)
    (h : P.natDegree ≤ K) : (P.comp (X + C a)).coeff K = P.coeff K := by
  have hq : (X + C a : R[X]).natDegree = 1 := natDegree_X_add_C a
  have hdeg : (P.comp (X + C a)).natDegree = P.natDegree := by rw [natDegree_comp, hq, mul_one]
  rcases h.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hlt)]
  · subst heq
    have := leadingCoeff_comp (p := P) (by rw [hq]; exact one_ne_zero)
    rw [leadingCoeff, leadingCoeff, hdeg, (monic_X_add_C a).leadingCoeff, one_pow, mul_one] at this
    exact this

/-- **The polynomial step.** -/
theorem poly_small (b : ℚ[X]) (hb : ∀ i, ‖((b.coeff i : ℚ) : ℚ_[p])‖ ≤ 1) (a : ℚ)
    (ha : ‖((a : ℚ) : ℚ_[p])‖ ≤ 1) (K : ℕ) (hdeg : b.natDegree ≤ K)
    (hs : ∀ i < K, ‖((b.map (algebraMap ℚ ℚ_[p])).comp (X + C ((a : ℚ) : ℚ_[p]))).coeff i‖ < 1) :
    ∀ i, ‖(((b - C (b.coeff K) * (X - C a) ^ K).coeff i : ℚ) : ℚ_[p])‖ < 1 := by
  classical
  set m := IsLocalRing.maximalIdeal ℤ_[p]
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hbI : ∀ i, ‖(b.map (algebraMap ℚ ℚ_[p])).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map, eq_ratCast]; exact hb i
  set P : ℤ_[p][X] := liftZP _ hbI with hPdef
  set a' : ℤ_[p] := toZp _ ha with ha'
  have hPmap : P.map ι = b.map (algebraMap ℚ ℚ_[p]) := map_liftZP _ _
  have hPdeg : P.natDegree ≤ K := by
    rw [← natDegree_map_eq_of_injective hinj, hPmap,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℚ_[p])]
    exact hdeg
  set G : ℤ_[p][X] := P.comp (X + C a') with hG
  have hGmap : G.map ι = (b.map (algebraMap ℚ ℚ_[p])).comp (X + C ((a : ℚ) : ℚ_[p])) := by
    rw [hG, map_comp, hPmap, Polynomial.map_add, map_X, map_C, algebraMap_toZp]
  have hGdeg : G.natDegree ≤ K := by
    rw [hG, natDegree_comp, natDegree_X_add_C, mul_one]; exact hPdeg
  -- `G − G_K·Xᴷ` has all coefficients in `m`
  have hH : G - C (G.coeff K) * X ^ K ∈ Ideal.map C m := by
    rw [Ideal.mem_map_C_iff]
    intro i
    rw [coeff_sub, coeff_C_mul, coeff_X_pow]
    split_ifs with hiK
    · subst hiK; rw [mul_one, sub_self]; exact zero_mem _
    rw [mul_zero, sub_zero]
    rcases Nat.lt_or_gt_of_ne hiK with hi | hi
    · rw [mem_max_iff, ← norm_ι, ← coeff_map, hGmap]
      exact hs i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
  have hcomp := comp_mem_map_C m hH (X - C a')
  have hback : G.comp (X - C a') = P := by
    rw [hG, comp_assoc]; simp
  rw [sub_comp, hback, mul_comp, C_comp, X_pow_comp, hG, coeff_comp_X_add_C_top P a' K hPdeg] at hcomp
  intro i
  have hi := Ideal.mem_map_C_iff.1 hcomp i
  rw [mem_max_iff, ← norm_ι, ← coeff_map] at hi
  convert hi using 2
  rw [← eq_ratCast (algebraMap ℚ ℚ_[p]), ← coeff_map]
  congr 1
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eq_ratCast]
  rw [← coeff_map, hPmap, coeff_map, eq_ratCast, ha', algebraMap_toZp]

end Risch.G5
