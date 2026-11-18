import Risch.G5.InfBound

/-!
# ADR 0038 P4, part 15: separating the sheets

`sheets_sep`: over a domain `R` with `n` a unit and `ζ` a primitive `n`-th root of unity, if
`Σ_j ζ^{rj}·F_j` has its first `K` coefficients in an ideal `I` for every `r < n`, so does every `F_j`
(`Σ_r ζ^{r(n−k)}·S_r = n·F_k`: the Vandermonde system in `ζʳ` is inverted by the character sums).
`coeff_mul_mem`: the first `K` coefficients of `F·G` lie in `I` when those of `F` do.
-/

namespace Risch.G5

open PowerSeries

/-- The character sum: `Σ_{r<n} ζ^{r e}` is `n` if `n ∣ e`, else `0`. -/
lemma geom_prim {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (e : ℕ) : ∑ r ∈ Finset.range n, (ζ ^ e) ^ r = if n ∣ e then (n : R) else 0 := by
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd e).2 h]; simp
  · have hne : ζ ^ e - 1 ≠ 0 := sub_ne_zero.2 fun h1 => h ((hζ.pow_eq_one_iff_dvd e).1 h1)
    have := geom_sum_mul (ζ ^ e) n
    rw [← pow_mul, mul_comm e n, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hne

/-- **Separating the sheets.** -/
theorem sheets_sep {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) {n : ℕ} (hn : IsUnit (n : R))
    {ζ : R} (hζ : IsPrimitiveRoot ζ n) (F : Fin n → PowerSeries R) (K : ℕ)
    (h : ∀ r < n, ∀ i < K, coeff i (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) ∈ I) :
    ∀ k : Fin n, ∀ i < K, coeff i (F k) ∈ I := by
  classical
  intro k i hi
  have hsum : ∑ r ∈ Finset.range n, ζ ^ (r * (n - (k : ℕ))) *
      coeff i (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) = (n : R) * coeff i (F k) := by
    simp only [map_sum, PowerSeries.coeff_C_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin n, ∑ r ∈ Finset.range n, ζ ^ (r * (n - (k : ℕ))) * (ζ ^ (r * (j : ℕ)) *
        coeff i (F j)) = (if j = k then (n : R) else 0) * coeff i (F j) := by
      intro j
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      · simp_rw [← pow_add, ← mul_add, mul_comm _ (n - (k : ℕ) + (j : ℕ)), pow_mul]
        rw [geom_prim hζ]
        congr 1
        apply propext
        constructor
        · intro hd
          have hk := k.2
          have hj := j.2
          obtain ⟨c, hc⟩ := hd
          have : c = 1 := by
            rcases Nat.lt_or_ge c 1 with h0 | h0
            · have : c = 0 := by omega
              subst this; omega
            · rcases Nat.lt_or_ge c 2 with h1 | h1
              · omega
              · have := Nat.mul_le_mul_left n h1; omega
          subst this
          exact Fin.ext (by omega)
        · intro hjk
          rw [hjk]
          exact ⟨1, by omega⟩
    rw [Finset.sum_congr rfl fun j _ => hj j]
    simp
  have hmem : (n : R) * coeff i (F k) ∈ I := by
    rw [← hsum]
    exact Ideal.sum_mem _ fun r hr => Ideal.mul_mem_left _ _ (h r (Finset.mem_range.1 hr) i hi)
  have := Ideal.mul_mem_left I (hn.unit⁻¹ : Rˣ) hmem
  rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this

/-- The first `K` coefficients of `F·G` lie in `I` when those of `F` do. -/
lemma coeff_mul_mem {R : Type*} [CommRing R] (I : Ideal R) (F G : PowerSeries R) (K : ℕ)
    (hF : ∀ i < K, coeff i F ∈ I) : ∀ i < K, coeff i (F * G) ∈ I := by
  intro i hi
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun ab hab => Ideal.mul_mem_right _ _ (hF _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  omega

end Risch.G5
