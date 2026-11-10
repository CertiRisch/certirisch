import Risch.QLog.Drv
import Risch.Exp.Spec.ExpStepSpec
import Risch.Exp.Spec.LogLevelDriverSpec
import Risch.Exp.Spec.OracleNo
import Risch.Exp.Spec.DerivExpSpec
import Risch.Run.IntCheck
import Risch.Run.SqfreeSpec
import Risch.Run.SideSpec
import Risch.Run.ResultantSide
import Risch.Rational.HenselRoots
import Risch.B1.Headlines

/-!
# K1-B1 (ADR 0007, K1 restated on option 2; signed off 2026-11-10)

`b1Core_ne_undecided`: on root-sum-free certificates, `b1Core` never answers `undecided`. The
"found root fails the final check" exit is unreachable: `nthRootC` is sound (`nthRootC_sound`, new:
the library had its completeness), and `b1Target`'s `some` gives `Du/u = N·(α − m·η)`
(`b1Target_some_spec`, the computation of `noRoot_no`'s proof).
-/

namespace Risch.QLog

section

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1 Risch.B1.R2P CompPoly.CPolynomial
open scoped Differential

section Sound
variable {K : Type} [Field K] [DecidableEq K]

/-- `rootFrac` is sound relative to its `base` (the converse of `rootFrac_complete`). -/
theorem rootFrac_sound (N : ℕ) (base : K → Option K) (A : K → Prop)
    (hbase : ∀ a y : K, a ≠ 0 → base a = some y → ∃ c, A c ∧ c ≠ 0 ∧ y ^ N = c * a)
    (u z : Frac K) (h : rootFrac N base u = some z) :
    ∃ c, A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u := by
  unfold rootFrac at h
  simp only at h
  split_ifs at h with hu0
  set lc := u.1.num.leadingCoeff with hlc_def
  have hU0 : u.1.num.toPoly ≠ 0 := fun h0 => hu0 ((toPoly_eq_zero_iff _).mp h0)
  have hlc : lc ≠ 0 := by
    rw [hlc_def, leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hU0
  split at h
  · rename_i rd rn s hd hn hs
    cases h
    obtain ⟨c', hAc', hc', hsN⟩ := hbase lc s hlc hs
    have hrd := monicRoot_spec hd
    have hrn := monicRoot_spec hn
    refine ⟨c', hAc', hc', ?_⟩
    apply Frac.toRF_injective
    have hval : Frac.toRF u = algebraMap (Polynomial K) (RatFunc K) u.1.num.toPoly /
        algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly := rfl
    have hLC : RatFunc.C lc * RatFunc.C lc⁻¹ = (1 : RatFunc K) := by
      rw [← map_mul, mul_inv_cancel₀ hlc, map_one]
    have hP1 : algebraMap (Polynomial K) (RatFunc K) rn.toPoly ^ N =
        algebraMap (Polynomial K) (RatFunc K) (C lc⁻¹ * u.1.num).toPoly := by
      rw [← map_pow, ← toPoly_pow, hrn]
    have hP2 : algebraMap (Polynomial K) (RatFunc K) rd.toPoly ^ N =
        algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly := by
      rw [← map_pow, ← toPoly_pow, hrd]
    have hS : RatFunc.C s ^ N = RatFunc.C c' * RatFunc.C lc := by
      rw [← map_pow, hsN, map_mul]
    rw [← Frac.toRFHom_apply, map_pow, Frac.toRFHom_apply, Frac.toRF_div, Frac.toRF_mul,
      Frac.toRF_cst, Run.toRF_ofP, Run.toRF_ofP, div_pow, mul_pow, hP1, hP2, hS, Frac.toRF_mul,
      Frac.toRF_cst, hval, toPoly_mul, C_toPoly, map_mul, RatFunc.algebraMap_C]
    linear_combination (RatFunc.C c' * algebraMap (Polynomial K) (RatFunc K) u.1.num.toPoly /
      algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly) * hLC
  · cases h

end Sound

/-- **`nthRootC` is sound**: a returned `z` has `z^N = c·u` for a nonzero rational `c`. -/
theorem nthRootC_sound : ∀ (k N : ℕ) (u z : Lvl k), u ≠ 0 → nthRootC k N u = some z →
    ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl k) * u
  | 0, N, u, z, _, h => by
    change (rootFrac N (fun _ => some 1) (ofL0 u)).map toL0 = some z at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c, -, hc, hw'⟩ := rootFrac_sound N (fun _ => some 1) (fun _ => True)
      (fun a y ha hy => by
        cases hy
        exact ⟨a⁻¹, trivial, inv_ne_zero ha, by simp [inv_mul_cancel₀ ha]⟩) (ofL0 u) w hw
    refine ⟨c, hc, ?_⟩
    change ofL0 (toL0 w ^ N) = ofL0 ((c : Lvl 0) * u)
    rw [ofL0_mul', ofL0_ratCast']
    exact hw'
  | k + 1, N, u, z, _, h => by
    change (rootFrac N (nthRootC k N) (ofL u)).map toL = some z at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, ⟨q, hq, rfl⟩, -, hw'⟩ := rootFrac_sound N (nthRootC k N)
      (fun c : Lvl k => ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c)
      (fun a y ha hy => by
        obtain ⟨q, hq, hy'⟩ := nthRootC_sound k N a y ha hy
        exact ⟨q, ⟨q, hq, rfl⟩, Rat.cast_ne_zero.mpr hq, hy'⟩) (ofL u) w hw
    refine ⟨q, hq, ?_⟩
    change ofL (toL w ^ N) = ofL ((q : Lvl (k + 1)) * u)
    rw [ofL_mul', ofL_ratCast']
    exact hw'

/-- **`b1Target`'s `some`** (from root-free checked certificates): `N > 0`, `u ≠ 0` and
`Du/u = N·(α − m·η)` (the computation in `noRoot_no`'s proof, without its uniqueness step). -/
theorem b1Target_some_spec {j : ℕ} (T : Tower j) (η α : Lvl j)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) :
    0 < N ∧ u ≠ 0 ∧ T.D u / u = (N : Lvl j) * (α - (m : Lvl j) * η) := by
  letI : Differential (Lvl j) := ⟨T.D⟩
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
    have hmc : ((m : ℤ) : Lvl j) = ((c 0 : ℚ) : Lvl j) := by
      have : ((c 0).num : ℚ) = c 0 := by
        have := Rat.num_div_den (c 0); rw [hm, Nat.cast_one, div_one] at this; exact this
      rw [← hm1, ← Rat.cast_intCast, this]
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
    refine ⟨hN ▸ denList_pos _, hu0, ?_⟩
    rw [hDu, hmc]

/-- **K1-B1. `b1Core` decides on root-sum-free certificates** (both "undecided" exits for
root-free data are excluded: `no` when no root is found (D3), and the final check of a found
root always passes, since `z^N = u` and `N·(α − m·η) = Du/u`). -/
theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (cη : TowerIntegralCert T η) (hcη : checkTowerIntegral T η cη = true) (hrη : cη.roots = [])
    (iα : IntOut T α)
    (hα : iα = .no ∨ ∃ cα, iα = .int cα ∧ checkTowerIntegral T α cα = true ∧ cα.roots = []) :
    b1Core T η α (.int cη) iα ≠ .undecided := by
  unfold b1Core
  split_ifs with h0
  · exact fun h => by cases h
  simp only [hrη, ne_eq, not_true_eq_false, if_false]
  rcases hα with rfl | ⟨cα, rfl, hcα, hrα⟩
  · exact fun h => by cases h
  simp only [hrα, ne_eq, not_true_eq_false, if_false]
  cases ht : b1Target T cη cα with
  | none => exact fun h => by cases h
  | some t =>
    obtain ⟨m, N, u⟩ := t
    simp only
    cases hz : nthRootC j N u with
    | none => exact fun h => by cases h
    | some z =>
      simp only
      obtain ⟨hN, hu0, hDu⟩ := b1Target_some_spec T η α cη cα hcη hcα hrη hrα m N u ht
      obtain ⟨c, hc, hzN⟩ := nthRootC_sound j N u z hu0 hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hN.ne', eq_comm] at hzN
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc) hu0 hzN
      letI : Differential (Lvl j) := ⟨T.D⟩
      have hlog : (N : Lvl j) * (T.D z / z) = (N : Lvl j) * (α - (m : Lvl j) * η) := by
        have h1 := congrArg Differential.logDeriv hzN
        rw [Differential.logDeriv_pow, Differential.logDeriv_mul _ _
          (Rat.cast_ne_zero.mpr hc) hu0] at h1
        have hc' : Differential.logDeriv ((c : ℚ) : Lvl j) = 0 := by
          unfold Differential.logDeriv
          rw [show ((c : ℚ) : Lvl j)′ = 0 from Run.deriv_ratCast (L := Lvl j) _, zero_div]
        rw [hc', zero_add] at h1
        change (N : Lvl j) * (T.D z / z) = T.D u / u at h1
        rw [h1, hDu]
      have hN0 : (N : Lvl j) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have := mul_left_cancel₀ hN0 hlog
      rw [if_pos ⟨hz0, by rw [this]; ring⟩]
      exact fun h => by cases h


end

end Risch.QLog
