import Risch.B1.System

/-!
# B1 (ADR 0007, signed off 2026-11-07): R2: no root found is a correct no, given R1

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

namespace R2P

theorem den_dvd_denList : ∀ (qs : List ℚ) (q : ℚ), q ∈ qs → q.den ∣ denList qs
  | [], q, h => by cases h
  | a :: qs, q, h => by
    show q.den ∣ Nat.lcm a.den (denList qs)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (den_dvd_denList qs q h).trans (Nat.dvd_lcm_right _ _)

theorem denList_pos : ∀ (qs : List ℚ), 0 < denList qs
  | [] => Nat.one_pos
  | a :: qs => by
    show 0 < Nat.lcm a.den (denList qs)
    exact Nat.lcm_pos a.den_pos (denList_pos qs)

theorem e_cast {N : ℕ} {q : ℚ} (h : q.den ∣ N) : ((((N : ℚ) * q).num : ℤ) : ℚ) = (N : ℚ) * q := by
  obtain ⟨k, rfl⟩ := h
  have : ((q.den * k : ℕ) : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  rw [this, Rat.num_intCast]

theorem logD_zpow {n : ℕ} (T : Tower n) (a : Lvl n) (k : ℤ) (ha : a ≠ 0) :
    T.D (a ^ k) / a ^ k = (k : Lvl n) * (T.D a / a) := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  show Differential.logDeriv (a ^ k) = (k : Lvl n) * Differential.logDeriv a
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, Differential.logDeriv_pow]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, Risch.Exp.OracleSpec.logDeriv_inv', Differential.logDeriv_pow]
    push_cast; ring

theorem logProd_spec {n : ℕ} (T : Tower n) : ∀ ls : List (ℤ × Lvl n), (∀ p ∈ ls, p.2 ≠ 0) →
    logProd ls ≠ 0 ∧
      T.D (logProd ls) / logProd ls = (ls.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum
  | [], _ => by
    refine ⟨by simp [logProd], ?_⟩
    simp [logProd, show T.D (1 : Lvl n) = 0 from T.D.map_one_eq_zero]
  | p :: ls, h => by
    letI : Differential (Lvl n) := ⟨T.D⟩
    obtain ⟨h0, h1⟩ := logProd_spec T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hpk : p.2 ^ p.1 ≠ 0 := zpow_ne_zero _ hp
    have he : logProd (p :: ls) = p.2 ^ p.1 * logProd ls := by
      simp [logProd]
    rw [he]
    refine ⟨mul_ne_zero hpk h0, ?_⟩
    have hmul : T.D (p.2 ^ p.1 * logProd ls) / (p.2 ^ p.1 * logProd ls) =
        T.D (p.2 ^ p.1) / p.2 ^ p.1 + T.D (logProd ls) / logProd ls :=
      Differential.logDeriv_mul _ _ hpk h0
    rw [hmul, h1, logD_zpow T _ _ hp]
    simp

theorem sum_e {n : ℕ} (T : Tower n) (N : ℕ) : ∀ (ls : List (ℚ × Lvl n)), (∀ p ∈ ls, p.1.den ∣ N) →
    ((ls.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)).map
      fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum = (N : Lvl n) * sumLogs T ls
  | [], _ => by simp [sumLogs]
  | p :: ls, h => by
    have ih := sum_e T N ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hc : (((((N : ℚ) * p.1).num : ℤ)) : Lvl n) = (((N : ℚ) * p.1 : ℚ) : Lvl n) := by
      rw [show ((((N : ℚ) * p.1).num : ℤ) : Lvl n) = (((((N : ℚ) * p.1).num : ℤ) : ℚ) : Lvl n) from
        (Rat.cast_intCast _).symm, e_cast (h p List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hc]
    simp only [sumLogs, List.map_cons, List.sum_cons]
    push_cast; ring

end R2P

end Risch.B1
