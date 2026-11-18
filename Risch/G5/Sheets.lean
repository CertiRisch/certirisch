import Risch.G5.OrderBranch
import Risch.JacK.Hensel

/-!
# ADR 0038 P1: the `n` sheets over `A`'s `x`-disc

* `exists_branch_n`: the branch `Y ∈ R⟦t⟧`, `Yⁿ = F`, `Y(0) = η`, when `F(0) = ηⁿ` and `n·η^{n−1}`
  is a unit (Hensel in `R⟦t⟧`; ADR 0027's `exists_branch_gen` for `n = 2`).
* `exists_primitiveRoot_padic`: for `p ≡ 1 (mod n)`, `ℤ_p` has a primitive `n`-th root of unity
  `ζ` (a primitive root mod `p`, lifted by Hensel).
The sheets over `A`'s disc are `ζʳ·Y₀`.
-/

namespace Risch.G5

open Polynomial

/-- **The branch** `Y ∈ R⟦t⟧`, `Yⁿ = F`, `Y(0) = η`, when `F(0) = ηⁿ` and `n·η^{n−1}` is a unit. -/
theorem exists_branch_n {R : Type*} [CommRing R] (n : ℕ) (F : PowerSeries R) (η : R)
    (h0 : PowerSeries.constantCoeff F = η ^ n) (hu : IsUnit ((n : R) * η ^ (n - 1))) :
    ∃ Y : PowerSeries R, Y ^ n = F ∧ PowerSeries.constantCoeff Y = η := by
  have hI : ∀ s : PowerSeries R, s ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} ↔
      PowerSeries.constantCoeff s = 0 := fun s => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  obtain ⟨Y, hY, hY0⟩ := Risch.GC.exists_isRoot_of_isAdicComplete
    (Ideal.span {PowerSeries.X}) (X ^ n - C F) (PowerSeries.C η)
    ((hI _).2 (by simp [h0])) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
        eval_pow, eval_X, map_mul, map_pow, PowerSeries.constantCoeff_C, map_natCast]
      exact hu)
  refine ⟨Y, ?_, ?_⟩
  · have := hY; simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  · have := (hI _).1 hY0
    rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- A primitive `n`-th root of unity mod `p` when `n ∣ p − 1`. -/
lemma exists_primitiveRoot_zmod (n : ℕ) (hnp : n ∣ p - 1) :
    ∃ ζ₀ : ZMod p, IsPrimitiveRoot ζ₀ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [hcard] at hg
  obtain ⟨m, hm⟩ := hnp
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; have := hp.out.two_le; omega
    · exact h
  refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have : orderOf (g ^ m) = n := by
    rw [orderOf_pow' g (by omega), hg, hm, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hm0]
  rw [← this]
  exact IsPrimitiveRoot.orderOf _

/-- **A primitive `n`-th root of unity in `ℤ_p`** for `p ≡ 1 (mod n)`, `n ≥ 1`. -/
theorem exists_primitiveRoot_padic (n : ℕ) (hn : 0 < n) (hnp : p % n = 1) :
    ∃ ζ : ℤ_[p], IsPrimitiveRoot ζ n := by
  have hp2 := hp.out.two_le
  have hdvd : n ∣ p - 1 := by
    have := Nat.div_add_mod p n
    exact ⟨p / n, by omega⟩
  have hnlt : n < p := by
    have := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot_zmod n hdvd
  set a : ℤ_[p] := ((ζ₀.val : ℕ) : ℤ_[p])
  have ha : red a = ζ₀ := by simp [a]
  have hζ0 : ζ₀ ≠ 0 := hζ₀.ne_zero (by omega)
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hn h) (by omega)
  obtain ⟨z, hz, hza, -⟩ := Risch.JacK.hensel_simple (F := X ^ n - 1) (a := a)
    (by simp [ha, hζ₀.pow_eq_one]) (by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow,
        eval_X, map_mul, map_natCast, map_pow, ha]
      exact mul_ne_zero hn0 (pow_ne_zero _ hζ0))
  have hzn : z ^ n = 1 := by simpa [sub_eq_zero] using hz
  refine ⟨z, hzn, fun l hl => hζ₀.dvd_of_pow_eq_one l ?_⟩
  rw [← ha, ← hza, ← map_pow, hl, map_one]

end Risch.G5
