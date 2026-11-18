import Risch.G5.NilDisc

/-!
# ADR 0038 P3c, part 3: separating `n`-th roots

* `eq_of_pow_eq_of_isUnit`: `Uⁿ = Vⁿ` and `Σ_{i<n} Uⁱ V^{n−1−i}` a unit give `U = V`.
* `eq_of_pow_eq_of_norm_sub_lt`: in `ℚ̄_p` with `p ∤ n`, two `n`-th roots of the same unit that are
  close (`‖u − w‖ < 1`) are equal (the `n`-th roots of unity are distinct mod `p`).
* `eq_of_pow_eq_trunc`: the same in `𝕂⟦t⟧⧸(tᵏ)` for equal nonzero constant coefficients.
* `evQ_comp`: `evQ` composed with an algebra hom is `evQ` at the image point.
-/

namespace Risch.G5

open Polynomial

lemma eq_of_pow_eq_of_isUnit {R : Type*} [CommRing R] (n : ℕ) (U V : R) (h : U ^ n = V ^ n)
    (hu : IsUnit (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i))) : U = V := by
  have hg := Commute.geom_sum₂_mul (Commute.all U V) n
  rw [h, sub_self] at hg
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 hg)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- Close `n`-th roots of the same unit coincide (`p ∤ n`). -/
theorem eq_of_pow_eq_of_norm_sub_lt (n : ℕ) (hn : ‖(n : 𝕂)‖ = 1) (u w : 𝕂) (h : u ^ n = w ^ n)
    (hu : ‖u‖ = 1) (huw : ‖u - w‖ < 1) : u = w := by
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, norm_zero] at hn; exact absurd hn zero_ne_one
    · exact h0
  have hw : ‖w‖ = 1 := by
    rw [← hu]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hu, ← norm_neg, neg_sub]; exact huw)
  refine eq_of_pow_eq_of_isUnit n u w h (Ne.isUnit ?_)
  -- each term is `u^{n−1}` up to something small
  have hterm : ∀ i < n, ‖u ^ i * w ^ (n - 1 - i) - u ^ (n - 1)‖ < 1 := by
    intro i hi
    have hsplit : u ^ (n - 1) = u ^ i * u ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
    rw [hsplit, ← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul]
    -- `wʲ − uʲ = (w − u)·Σ`
    have hg := Commute.geom_sum₂_mul (Commute.all w u) (n - 1 - i)
    rw [← hg, norm_mul]
    have hs : ‖∑ k ∈ Finset.range (n - 1 - i), w ^ k * u ^ (n - 1 - i - 1 - k)‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
        rw [norm_mul, norm_pow, norm_pow, hw, hu, one_pow, one_pow, one_mul]
    calc ‖∑ k ∈ Finset.range (n - 1 - i), w ^ k * u ^ (n - 1 - i - 1 - k)‖ * ‖w - u‖
        ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ < 1 := by rw [one_mul, ← norm_neg, neg_sub]; exact huw
  have hsum : ‖(∑ i ∈ Finset.range n, u ^ i * w ^ (n - 1 - i)) - (n : 𝕂) * u ^ (n - 1)‖ < 1 := by
    have : (∑ i ∈ Finset.range n, u ^ i * w ^ (n - 1 - i)) - (n : 𝕂) * u ^ (n - 1) =
        ∑ i ∈ Finset.range n, (u ^ i * w ^ (n - 1 - i) - u ^ (n - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range n) ⟨0, Finset.mem_range.2 hn0⟩
      (fun i => u ^ i * w ^ (n - 1 - i) - u ^ (n - 1))
    exact lt_of_le_of_lt hmax (hterm i (Finset.mem_range.1 hi))
  have hnu : ‖(n : 𝕂) * u ^ (n - 1)‖ = 1 := by rw [norm_mul, norm_pow, hn, hu, one_pow, one_mul]
  intro h0
  rw [h0, zero_sub, norm_neg, hnu] at hsum
  exact lt_irrefl _ hsum

section Trunc

variable {K : Type*} [Field K]

/-- The constant coefficient on `K⟦t⟧⧸(tᵏ)`, `k ≥ 1`. -/
noncomputable def resT (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k} →+* K :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero])

lemma resT_mk (k : ℕ) (hk : 1 ≤ k) (F : PowerSeries K) :
    resT k hk (Ideal.Quotient.mk _ F) = PowerSeries.constantCoeff F := rfl

lemma isUnit_of_resT_ne_zero (k : ℕ) (hk : 1 ≤ k)
    (U : PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) (h : resT k hk U ≠ 0) :
    IsUnit U := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective U
  rw [resT_mk] at h
  exact (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit h)).map _

/-- `n`-th roots in `K⟦t⟧⧸(tᵏ)` with the same nonzero constant coefficient coincide (`n ≠ 0` in
`K`). -/
theorem eq_of_pow_eq_trunc (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : (n : K) ≠ 0)
    (U V : PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) (h : U ^ n = V ^ n)
    (h0 : resT k hk U = resT k hk V) (hne : resT k hk U ≠ 0) : U = V := by
  refine eq_of_pow_eq_of_isUnit n U V h (isUnit_of_resT_ne_zero k hk _ ?_)
  rw [map_sum]
  simp only [map_mul, map_pow, ← h0]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_ne_zero hn (pow_ne_zero _ hne)

end Trunc

/-- `evQ` composed with an algebra hom is `evQ` at the image point. -/
lemma evQ_comp (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {A B : Type*} [CommRing A] [Algebra ℤ_[p] A] [CommRing B] [Algebra ℤ_[p] B]
    (a : A) (ha : aeval a m = 0) (φ : A →ₐ[ℤ_[p]] B) (G : PowerSeries ℤ_[p]) :
    φ (evQ m hm a ha G) = evQ m hm (φ a) (by rw [aeval_algHom_apply, ha, map_zero]) G := by
  obtain ⟨q, r, -, hqr⟩ := exists_div_dist m hm G
  rw [hqr]
  simp only [map_add, map_mul, evQ_coe, ha, aeval_algHom_apply, map_zero, zero_mul, zero_add]

end Risch.G5
