import Risch.AlgC.M4.P7.CoordP
import Risch.AlgC.M4.P4.BranchInf
import Risch.AlgC.M4.P6.RedDivInfP

/-!
# ADR 0062 P8 (§2.29.2 step 7): an element of `L` without poles is a constant (class P)

M2's `const_of_noPoles`/M3's `const_of_noPoles3` on class P, for the descent over `K` (M3's `principal_descentK_core3`
ends with it; P7's descent over `ℚ` used a degree argument instead). `t = Σ_{k<n} b_k(x)·yᵏ` (`coord_poly_P`); with
`M = max (deg b_k + k)`, at the place at infinity over each root `β` of `F_n(1, Y)` (`exists_place_inf`: `φ(x) = T⁻¹`,
`φ(y)·T = Y₀` with `Y₀(0) = β`), `T^M·φ(t)` has constant coefficient `P_M(β) = Σ_{deg b_k + k = M} lc(b_k)·βᵏ`. If
`M ≥ 1` it vanishes at all `n` roots (distinct: `F_n(1, Y)` is separable), but `deg P_M < n`; so `M = 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.AlgC.M4.P4 Risch.Hyp

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma T_ne_zero' : (T : LaurentSeries Ck) ≠ 0 := by
  rw [T]; exact HahnSeries.single_ne_zero one_ne_zero

lemma coeff0_T_pow (j : ℕ) : ((T : LaurentSeries Ck) ^ j).coeff 0 = if j = 0 then 1 else 0 := by
  rw [T, HahnSeries.single_pow, one_pow]
  split_ifs with h
  · subst h; simp
  · rw [HahnSeries.coeff_single_of_ne]; simp; omega

lemma orderTop_T_pow (j : ℕ) : (0 : WithTop ℤ) ≤ ((T : LaurentSeries Ck) ^ j).orderTop := by
  rw [T, HahnSeries.single_pow, one_pow, HahnSeries.orderTop_single one_ne_zero]
  exact_mod_cast (show (0 : ℤ) ≤ (j : ℤ) • 1 by simp)

/-- `b(T⁻¹)·T^{deg b}` is `rev b (T)`: nonnegative, constant coefficient `lc b`. -/
lemma aeval_inv_T (b : Ck[X]) :
    aeval (T⁻¹ : LaurentSeries Ck) b = aeval (T : LaurentSeries Ck) b.reverse * (T⁻¹) ^ b.natDegree ∧
      (0 : WithTop ℤ) ≤ (aeval (T : LaurentSeries Ck) b.reverse).orderTop ∧
      (aeval (T : LaurentSeries Ck) b.reverse).coeff 0 = b.leadingCoeff := by
  haveI : Invertible (T⁻¹ : LaurentSeries Ck) := invertibleOfNonzero (inv_ne_zero T_ne_zero')
  have h := eval₂_reverse_mul_pow (algebraMap Ck (LaurentSeries Ck)) (T⁻¹ : LaurentSeries Ck) b
  rw [invOf_eq_inv, inv_inv] at h
  have hc := Risch.AlgC.M1.coeff_zero_eval₂ (RingHom.id Ck) (T : LaurentSeries Ck) orderTop_T b.reverse
  rw [RingHom.comp_id] at hc
  have e : ∀ q : Ck[X], aeval (T : LaurentSeries Ck) q = q.eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) T := fun q => by
    rw [aeval_def]; congr 1; ext c : 1; exact (Risch.GCInt.C_eq_algebraMap c).symm
  refine ⟨by rw [aeval_def, aeval_def, ← h], by rw [e]; exact hc.1, ?_⟩
  rw [e, hc.2, coeff0_T, eval₂_at_zero, RingHom.id_apply, coeff_zero_reverse]

/-- `T^M·(b(T⁻¹)·(Y₀T⁻¹)ᵏ)` for `deg b + k ≤ M`: nonnegative, constant coefficient `lc b·Y₀(0)ᵏ` if `deg b + k = M`,
else `0`. -/
lemma term_shift (b : Ck[X]) (k M : ℕ) (hkM : b.natDegree + k ≤ M) (Y₀ : LaurentSeries Ck)
    (hY : (0 : WithTop ℤ) ≤ Y₀.orderTop) :
    (0 : WithTop ℤ) ≤ ((T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) b * (Y₀ * T⁻¹) ^ k)).orderTop ∧
      ((T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) b * (Y₀ * T⁻¹) ^ k)).coeff 0 =
        (if b.natDegree + k = M then b.leadingCoeff else 0) * Y₀.coeff 0 ^ k := by
  classical
  obtain ⟨hrev, hnn, hc0⟩ := aeval_inv_T b
  have hT0 : (T : LaurentSeries Ck) ≠ 0 := T_ne_zero'
  have heq : (T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) b * (Y₀ * T⁻¹) ^ k) =
      aeval (T : LaurentSeries Ck) b.reverse * (T ^ (M - (b.natDegree + k)) * Y₀ ^ k) := by
    rw [hrev, mul_pow, inv_pow, inv_pow]
    have hM : (T : LaurentSeries Ck) ^ M = T ^ (M - (b.natDegree + k)) * T ^ b.natDegree * T ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hM]
    field_simp
  rw [heq]
  have h1 := orderTop_T_pow (Ck := Ck) (M - (b.natDegree + k))
  have h2 := coeff_zero_pow hY k
  have h12 := nonneg_mul h1 h2.1
  refine ⟨nonneg_mul hnn h12, ?_⟩
  rw [coeff_zero_mul hnn h12, coeff_zero_mul h1 h2.1, hc0, coeff0_T_pow, h2.2]
  by_cases hk : b.natDegree + k = M
  · rw [if_pos (by omega), if_pos hk]; ring
  · rw [if_neg (by omega), if_neg hk]; ring

/-- **An element of `L` without poles is a constant** (class P). -/
theorem const_of_noPoles_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (t : L)
    (ht : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order) : ∃ c : Ck, t = algebraMap Ck L c := by
  classical
  obtain ⟨hCs, hsq, -⟩ := id hC
  obtain ⟨b, hb⟩ := coord_poly_P hC R t fun q _ _ _ _ => by
    by_cases h0 : q.φ t = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast ht q
  obtain ⟨n, hn⟩ : ∃ n, n = inp.C.n := ⟨_, rfl⟩
  rw [← hn] at hb
  have hn1 : 1 ≤ n := by have := hCs.1; omega
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range n).filter (fun k => b k ≠ 0) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = S.sup (fun k => (b k).natDegree + k) := ⟨_, rfl⟩
  have hle : ∀ k ∈ S, (b k).natDegree + k ≤ M := fun k hk =>
    hM ▸ Finset.le_sup (f := fun k => (b k).natDegree + k) hk
  have hzero : ∀ k ∈ Finset.range n, k ∉ S → b k = 0 := fun k hk hkS => by
    by_contra h; exact hkS (by rw [hS]; exact Finset.mem_filter.2 ⟨hk, h⟩)
  have hSr : ∀ k ∈ S, k < n ∧ b k ≠ 0 := fun k hk => by
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk; exact hk
  -- `M = 0`
  have hM0 : M = 0 := by
    by_contra hMne
    have hS0 : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hM, hne, Finset.sup_empty] at hMne; exact hMne rfl
    obtain ⟨k0, hk0S, hk0M⟩ := Finset.exists_mem_eq_sup S hS0 (fun k => (b k).natDegree + k)
    rw [← hM] at hk0M
    obtain ⟨PM, hPM⟩ : ∃ PM : Ck[X], PM = ∑ k ∈ S,
        Polynomial.C (if (b k).natDegree + k = M then (b k).leadingCoeff else 0) * X ^ k := ⟨_, rfl⟩
    have hPMeval : ∀ β : Ck, ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β → PM.eval β = 0 := by
      intro β hβ
      obtain ⟨p, hpx, hpy⟩ := exists_place_inf (toGP R hC) hC β hβ
      have hpx' : p.φ R.x = T⁻¹ := hpx
      have hpy' : (p.φ R.y).coeff (-1) = β := hpy
      have hxo : (p.φ R.x).orderTop = ((-(1 : ℤ) : ℤ) : WithTop ℤ) := by
        rw [hpx', ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, HahnSeries.orderTop_single one_ne_zero]; rfl
      obtain ⟨-, -, hY, -, -⟩ := res_inf R hC p (e := 1) one_pos hxo
      rw [hpx', inv_inv] at hY
      have hYc : (p.φ R.y * T).coeff 0 = β := by
        rw [T, HahnSeries.coeff_mul_single, mul_one, zero_sub]; exact hpy'
      have hy : p.φ R.y = (p.φ R.y * T) * T⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ T_ne_zero', mul_one]
      have hφt : (T : LaurentSeries Ck) ^ M * p.φ t = ∑ k ∈ Finset.range n,
          (T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) (b k) * ((p.φ R.y * T) * T⁻¹) ^ k) := by
        rw [hb, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, ← hy, aeval_def, aeval_def, Polynomial.hom_eval₂, hpx']
        congr 3
        ext c : 1
        simp only [RingHom.comp_apply, p.φ_C, Risch.GCInt.C_eq_algebraMap]
      have hterm : ∀ k ∈ Finset.range n,
          (0 : WithTop ℤ) ≤ ((T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) (b k) *
            ((p.φ R.y * T) * T⁻¹) ^ k)).orderTop ∧
          ((T : LaurentSeries Ck) ^ M * (aeval (T⁻¹ : LaurentSeries Ck) (b k) *
            ((p.φ R.y * T) * T⁻¹) ^ k)).coeff 0 =
            (if k ∈ S then (if (b k).natDegree + k = M then (b k).leadingCoeff else 0) * β ^ k else 0) := by
        intro k hk
        by_cases hkS : k ∈ S
        · rw [if_pos hkS, ← hYc]; exact term_shift (b k) k M (hle k hkS) _ hY
        · rw [if_neg hkS, hzero k hk hkS, map_zero, zero_mul, mul_zero, HahnSeries.orderTop_zero]
          exact ⟨le_top, rfl⟩
      have hs := nn_sum (Finset.range n) _ fun k hk => (hterm k hk).1
      have hc0 : ((T : LaurentSeries Ck) ^ M * p.φ t).coeff 0 = 0 := by
        by_cases h0 : p.φ t = 0
        · rw [h0, mul_zero]; rfl
        apply HahnSeries.coeff_eq_zero_of_lt_order
        have hTM : (T : LaurentSeries Ck) ^ M ≠ 0 := pow_ne_zero _ T_ne_zero'
        rw [HahnSeries.order_mul hTM h0, T, HahnSeries.single_pow, one_pow, HahnSeries.order_single one_ne_zero]
        have := ht p
        simp only [nsmul_eq_mul, mul_one]
        omega
      rw [hφt, hs.2, Finset.sum_congr rfl fun k hk => (hterm k hk).2, ← Finset.sum_filter] at hc0
      have hfilt : (Finset.range n).filter (fun k => k ∈ S) = S := by
        ext k; constructor
        · intro hk; exact (Finset.mem_filter.1 hk).2
        · intro hk; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hSr k hk).1, hk⟩
      rw [hfilt] at hc0
      rw [hPM, eval_finset_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hc0
      rw [eval_mul, eval_C, eval_pow, eval_X]
    -- the `n` distinct roots
    have hsepC : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).Separable := hsq.map
    have hmonC : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).Monic := (topF_monic inp.C hCs).map _
    have hdegT : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).natDegree = n := by
      rw [(topF_monic inp.C hCs).natDegree_map, hn]
      refine topF_natDegree _ _ ?_
      have h1 := (Risch.GC.K.toPoly_monic inp.C).coeff_natDegree
      rwa [Risch.GC.K.natDegree_curve inp.C hCs.2.1] at h1
    have hcard : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsepC), IsAlgClosed.card_roots_eq_natDegree, hdegT]
    have hPMdeg : PM.natDegree < n := by
      have : PM.natDegree ≤ n - 1 := by
        rw [hPM]
        refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := (hSr k hk).1; omega)
      omega
    have hPM0 : PM = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' PM _
      (fun β hβ => hPMeval β ((mem_roots hmonC.ne_zero).1 (Multiset.mem_toFinset.1 hβ))) (by rw [hcard]; exact hPMdeg)
    have hcoef : PM.coeff k0 = (b k0).leadingCoeff := by
      rw [hPM, finset_sum_coeff]
      rw [Finset.sum_eq_single k0]
      · rw [coeff_C_mul_X_pow, if_pos rfl, if_pos hk0M.symm]
      · intro k _ hk; rw [coeff_C_mul_X_pow, if_neg (Ne.symm hk)]
      · intro h; exact absurd hk0S h
    rw [hPM0, coeff_zero] at hcoef
    exact (hSr k0 hk0S).2 (leadingCoeff_eq_zero.1 hcoef.symm)
  -- `t` is `b₀`, a constant
  have h0n : 0 ∈ Finset.range n := Finset.mem_range.2 (by omega)
  refine ⟨(b 0).coeff 0, ?_⟩
  rw [hb, Finset.sum_eq_single 0]
  · by_cases hb0 : b 0 = 0
    · rw [hb0]; simp
    · have h0S : 0 ∈ S := by rw [hS]; exact Finset.mem_filter.2 ⟨h0n, hb0⟩
      have hd : (b 0).natDegree = 0 := by have := hle 0 h0S; omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, aeval_C, pow_zero, mul_one, coeff_C_zero]
  · intro k hk hk0
    by_cases hkS : k ∈ S
    · have := hle k hkS; omega
    · rw [hzero k hk hkS, map_zero, zero_mul]
  · intro h; exact absurd h0n h

end Risch.AlgC.M4.P8
