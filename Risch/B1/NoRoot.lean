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

open R2P in
/-- **R2 (follow-up, gated on a proof of R1):** with R1, B1's "no root found" may answer `no`.
The statement the upgrade needs: if `b1Target` gives `(m, N, u)` and no root is found, the
question is unsolvable, **at an `η` that is not a radical's log-derivative** (`hηr`, added in v2:
review H-1; without it the statement implies `¬ NthRootComplete`, `R2Refute.lean`).
**Proved from R1 (v3), by the proof adopted from the ADR 0007 re-review** (forked agent of the
re-review session, `R2Proof.lean`, verbatim; helpers in `R2P` above). So R2 depends only on R1.
The definition change it enables (D3's last branch to `no`) is a separate sign-off. -/
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  letI : Differential (Lvl j) := ⟨T.D⟩
  rintro ⟨m', z, hz, hsol⟩
  obtain ⟨hLη, hη⟩ := cert_eq hcη hrη
  obtain ⟨hLα, hα⟩ := cert_eq hcα hrα
  cases hs : spanQ (Fin.cons cη.v (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) cα.v with
  | none => simp [b1Target, hs] at ht
  | some c =>
    by_cases hm : (c 0).den = 1
    swap
    · simp [b1Target, hs, hm] at ht
    simp only [b1Target, hs, hm, ne_eq, not_true_eq_false, if_false, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨hm1, hN, hu⟩ := ht
    rw [hN] at hu
    have hc0 := (spanQ_spec _ _).1 c hs
    have hc := hc0
    rw [combQ_cons_snoc] at hc
    -- `m' = c 0`, by uniqueness (needs `hηr`)
    have h2 : cα.v - ((c 0 : ℚ) : Lvl j) * cη.v + combQ (fun i => -c i.castSucc.succ) T.theta =
        ((c (Fin.last _) : ℚ) : Lvl j) := by
      rw [← hc0, combQ_cons_snoc, show (fun i => -c i.castSucc.succ) =
        -(fun i : Fin j => c i.castSucc.succ) from rfl, combQ_neg]
      ring
    obtain ⟨r', q', hrq⟩ := b1_system T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα m' z hz hsol
    have hmm := b1_m_unique T η cη.v cη.logs hLη hη hηr cα.v (m' : ℚ) (c 0) r' _ q' _
      (by push_cast; exact hrq) h2
    have hmc : ((m' : ℤ) : Lvl j) = ((c 0 : ℚ) : Lvl j) := by rw [← hmm, Rat.cast_intCast]
    -- `α − (c 0)·η` as a ℚ-combination of log-derivatives
    let A0 : List (ℚ × Lvl j) := List.ofFn fun i => (c i.castSucc.succ, T.rad i)
    let LL : List (ℚ × Lvl j) := A0 ++ cα.logs ++ cη.logs.map (fun p => (-(c 0 * p.1), p.2))
    have hDv : T.D cα.v = ((c 0 : ℚ) : Lvl j) * T.D cη.v + sumLogs T A0 := by
      rw [← hc, map_add, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show T.D ((c 0 : ℚ) : Lvl j) = 0 from Run.deriv_ratCast (L := Lvl j) _,
        show T.D ((c (Fin.last _) : ℚ) : Lvl j) = 0 from Run.deriv_ratCast (L := Lvl j) _,
        D_combQ_theta_eq_sumLogs]
      ring
    have hkey : α - ((c 0 : ℚ) : Lvl j) * η = sumLogs T LL := by
      have hs' : cη.logs.map (fun p => (-(c 0 * p.1), p.2)) =
          cη.logs.map (fun p => ((-(c 0)) * p.1, p.2)) := by simp [neg_mul]
      simp only [LL, sumLogs_append]
      rw [hs', sumLogs_scale]
      push_cast
      linear_combination hα - ((c 0 : ℚ) : Lvl j) * hη + hDv
    have hdiv : ∀ p ∈ LL, p.1.den ∣ N := by
      intro p hp
      rw [← hN]
      simp only [LL, A0, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact den_dvd_denList _ _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      · exact den_dvd_denList _ _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        show (-(c 0 * q.1)).den ∣ _
        rw [Rat.neg_den]
        exact den_dvd_denList _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hLL : ∀ p ∈ LL, p.2 ≠ 0 := by
      intro p hp
      simp only [LL, A0, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (Tower.rad_spec T i).1
      · exact hLα p hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hLη q hq
    have hulist : logProd (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) = u := by
      rw [← hu]
      simp only [LL, A0, List.map_append, List.map_ofFn, List.map_map]
      rfl
    have hE : ∀ p ∈ LL.map (fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)), p.2 ≠ 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLL q hq
    obtain ⟨hu0, hDu⟩ := logProd_spec T _ hE
    rw [hulist, sum_e T N LL hdiv, ← hkey] at hDu
    rw [hulist] at hu0
    have hzD : T.D z / z = α - ((c 0 : ℚ) : Lvl j) * η := by
      rw [hsol, hmc]; ring
    -- `z^N / u` is a constant, hence rational
    have hw0 : z ^ N / u ≠ 0 := div_ne_zero (pow_ne_zero _ hz) hu0
    have hl : Differential.logDeriv (z ^ N / u) = 0 := by
      rw [Differential.logDeriv_div _ _ (pow_ne_zero _ hz) hu0, Differential.logDeriv_pow]
      change (N : Lvl j) * (T.D z / z) - T.D u / u = 0
      rw [hDu, hzD]; ring
    have hw : T.D (z ^ N / u) = 0 := by
      unfold Differential.logDeriv at hl
      exact (div_eq_zero_iff.mp hl).resolve_right hw0
    obtain ⟨q, hq⟩ := hreg _ hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [hq]; simp)
    have hzq : z ^ N = (q : Lvl j) * u := by
      rw [← hq]; field_simp
    have hNpos : 0 < N := hN ▸ denList_pos _
    obtain ⟨z', hz', -⟩ := hR j N u hNpos hu0 ⟨z, q, hq0, hzq⟩
    rw [hn] at hz'
    cases hz'

end Risch.B1
