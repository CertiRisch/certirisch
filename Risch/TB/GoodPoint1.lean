import Risch.TB.PointBase
import Risch.NumField.Schur

/-!
# ADR 0051 S2b-P1, part P5: one variable

A nonconstant `Q ∈ ℤ[X]` with a cleared Bézout identity `a·Q + b·Q′ = D₀` (`D₀ ≠ 0`) has, past any
bound, a prime `q` and an integer `m` with `q` dividing `Q(m)` exactly once. Schur (K0-P1,
`exists_prime_gt_dvd_eval`) gives `q > max(B, |D₀|)` dividing some `Q(m)`; if `q² ∣ Q(m)`, one Taylor
step (`Q(m + q) ≡ Q(m) + q·Q′(m) mod q²`) moves to `m + q`, since `q ∤ Q′(m)` (else `q ∣ D₀`).
-/

namespace Risch.TB.FQOps

open Polynomial

/-- `q` divides `z` exactly once. -/
theorem padicValInt_eq_one {q : ℕ} [Fact q.Prime] {z : ℤ} (h1 : (q : ℤ) ∣ z) (h2 : ¬ (q : ℤ) ^ 2 ∣ z) :
    padicValInt q z = 1 := by
  have hz : z ≠ 0 := fun h => h2 (h ▸ dvd_zero _)
  have hle : 1 ≤ padicValInt q z := by
    rcases (padicValInt_dvd_iff 1 z).1 (by simpa using h1) with h | h
    · exact absurd h hz
    · exact h
  have hlt : ¬ 2 ≤ padicValInt q z := fun h => h2 ((padicValInt_dvd_iff 2 z).2 (.inr h))
  omega

/-- **(P5) One variable.** -/
theorem exists_prime_val_one (Q : ℤ[X]) (hQ : 0 < Q.natDegree) (a b : ℤ[X]) (D₀ : ℤ) (hD₀ : D₀ ≠ 0)
    (hab : a * Q + b * derivative Q = C D₀) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ D₀.natAbs < q ∧ q.Prime ∧ ∃ m : ℤ, padicValInt q (Q.eval m) = 1 := by
  obtain ⟨q, hqB, hq, m, hm⟩ := Risch.NumField.Schur.exists_prime_gt_dvd_eval Q hQ (max B D₀.natAbs)
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hqB, lt_of_le_of_lt (le_max_right _ _) hqB, hq, ?_⟩
  -- `q ∤ Q′(m)`: otherwise `q ∣ D₀`
  have hD : ¬ (q : ℤ) ∣ (derivative Q).eval m := by
    intro hd
    have h := congrArg (eval m) hab
    simp only [eval_add, eval_mul, eval_C] at h
    have : (q : ℤ) ∣ D₀ := h ▸ dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hd _)
    have hle := Int.natAbs_le_of_dvd_ne_zero this hD₀
    simp only [Int.natAbs_natCast] at hle
    have := lt_of_le_of_lt (le_max_right B D₀.natAbs) hqB
    omega
  by_cases h2 : (q : ℤ) ^ 2 ∣ Q.eval m
  · refine ⟨m + q, padicValInt_eq_one ?_ ?_⟩
    · obtain ⟨k, hk⟩ := binomExpansion Q m q
      rw [hk]
      exact dvd_add (dvd_add hm (dvd_mul_left _ _)) (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
    · obtain ⟨k, hk⟩ := binomExpansion Q m q
      rw [hk]
      intro h
      apply hD
      have h' : (q : ℤ) ^ 2 ∣ (derivative Q).eval m * q :=
        (dvd_add_left (dvd_mul_left _ _)).1 ((dvd_add_right h2).1 (by rwa [add_assoc] at h))
      rw [pow_two] at h'
      exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hq.ne_zero) h'
  · exact ⟨m, padicValInt_eq_one hm h2⟩

end Risch.TB.FQOps
