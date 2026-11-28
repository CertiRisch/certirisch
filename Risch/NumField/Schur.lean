import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# ADR 0058 part A, S1: Schur's lemmas (ADR 0057 Appendix D.6 = A.11's K0-P1–K0-P3)

ADR 0057's signed texts, verbatim, with their proofs (deferred to milestone 2 by the lead,
2026-11-26; built in ADR 0058 part A's S1).

* **K0-P1** `exists_prime_gt_dvd_eval` (Schur): a nonconstant `F ∈ ℤ[X]` has a value divisible by a
  prime past any bound. Proof: `c = F(0)`; at `m = c·B!·k`, `m ∣ F(m) − c`, so `F(m) = c·g` with
  `g ≡ 1 (mod B!)`; choosing `m` off the finitely many roots of `F ∓ c` makes `g ≠ ±1`, and a prime
  factor of `g` exceeds `B`.
-/

namespace Risch.NumField.Schur

open Polynomial

/-- **K0-P1 (review M-4). Schur's lemma for a general polynomial:** a nonconstant `F ∈ ℤ[X]` has a
value divisible by a prime past any bound. -/
theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
  set c := F.eval 0 with hc
  -- every prime past `B` divides `0`
  have hzero : ∀ m : ℤ, F.eval m = 0 → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
    intro m hm
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, by omega, hpr, m, by rw [hm]; exact dvd_zero _⟩
  by_cases hc0 : c = 0
  · exact hzero 0 hc0
  have hN0 : ((B.factorial : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.factorial_ne_zero B)
  set N : ℤ := ((B.factorial : ℕ) : ℤ) with hNdef
  -- `F ∓ c` are nonzero, so `F(m) = ±c` at finitely many `m`
  have hne : ∀ e : ℤ, F - C e ≠ 0 := by
    intro e h
    have : F = C e := sub_eq_zero.1 h
    rw [this, natDegree_C] at hF; omega
  have hfin : {m : ℤ | F.eval m = c ∨ F.eval m = -c}.Finite := by
    refine ((finite_setOfPred_isRoot (hne c)).union (finite_setOfPred_isRoot (hne (-c)))).subset ?_
    intro m hm
    rcases hm with h | h
    · left; simp [IsRoot, h]
    · right; simp [IsRoot, h]
  have hinj : Function.Injective fun k : ℕ => c * N * (k : ℤ) := by
    intro a b h
    have : (a : ℤ) = b := mul_left_cancel₀ (mul_ne_zero hc0 hN0) h
    exact_mod_cast this
  obtain ⟨k, -, hk⟩ := Set.infinite_univ.exists_notMem_finset
    ((hfin.preimage hinj.injOn).toFinset)
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_or] at hk
  set m : ℤ := c * N * (k : ℤ)
  -- `F(m) = c·g`, `g = 1 + N·k·t`
  obtain ⟨t, ht⟩ : m ∣ F.eval m - c := by
    simpa [hc] using sub_dvd_eval_sub m 0 F
  set g : ℤ := 1 + N * (k * t)
  have hFg : F.eval m = c * g := by
    have : F.eval m = c + m * t := by linarith
    rw [this]; simp only [g, m]; ring
  by_cases hg0 : g = 0
  · exact hzero m (by rw [hFg, hg0, mul_zero])
  have hg1 : g.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact hk.1 (by rw [hFg, h]; ring)
    · exact hk.2 (by rw [hFg, h]; push_cast; ring)
  obtain ⟨q, hq, hqg⟩ := Int.exists_prime_and_dvd hg1
  have hpr : q.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hq
  refine ⟨q.natAbs, ?_, hpr, m, ?_⟩
  · by_contra hle
    push Not at hle
    have hqN : q ∣ N := by
      have : (q.natAbs : ℤ) ∣ N := Int.natCast_dvd_natCast.2 ((Nat.Prime.dvd_factorial hpr).2 hle)
      exact (Int.natAbs_dvd.1 this)
    have h1 : q ∣ (1 : ℤ) := by
      have : q ∣ g - N * (k * t) := dvd_sub hqg (dvd_mul_of_dvd_left hqN _)
      simpa [g] using this
    exact hq.not_dvd_one h1
  · rw [hFg]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd.2 hqg) c

end Risch.NumField.Schur
