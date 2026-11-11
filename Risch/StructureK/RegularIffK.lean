import Risch.Tower.RegularIff
import Risch.StructureK.RegularK

namespace Risch
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open scoped Differential

/-- **Converse of H2a**: if `u′/u = v′` in the level below, `t − v` is a new constant. -/
theorem not_isRegularTower_snoc_logK {n : ℕ} {T : TowerK K n} {u : LvlK K n} (hu : u ≠ 0) {v : LvlK K n}
    (hv : T.D v = T.D u / u) : ¬ IsRegularTowerK (T.snoc (.log u hu)) := fun hreg => by
  have hD : (T.snoc (.log u hu)).D (LvlK.t n - LvlK.up v) = 0 := by
    rw [map_sub, TowerK.D_log_t, TowerK.D_up, hv, sub_self]
  obtain ⟨q, hq⟩ := hreg _ hD
  exact LvlK.t_ne_up (v + LvlK.cst n q) (by rw [map_add, LvlK.up_cst, ← hq]; ring)

/-- **Thm 5.1.1, p.130, on towers**: a log step keeps a regular tower regular iff `u′/u` is
not a derivative in the level below. -/
theorem IsRegularTowerK.snoc_log_iffK {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {u : LvlK K n}
    (hu : u ≠ 0) :
    IsRegularTowerK (T.snoc (.log u hu)) ↔ ∀ v : LvlK K n, T.D v ≠ T.D u / u :=
  ⟨fun hreg _ hv => not_isRegularTower_snoc_logK hu hv hreg, hT.snoc_log hu⟩

/-- **H2b on towers**: adjoining `exp b` keeps a regular tower regular when `b′` is not the
logarithmic derivative of a radical of the level below. -/
theorem IsRegularTowerK.snoc_expK {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {b : LvlK K n}
    (hβ : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical (T.D b)) :
    IsRegularTowerK (T.snoc (.exp b)) := by
  intro a ha
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hD : Frac.toRF ((T.snoc (.exp b)).D a) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X))
        (Frac.toRF a) :=
    Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial (LvlK K n)) (RatFunc (LvlK K n))
      (Polynomial.C (T.D b) * Polynomial.X)) (Frac.toRF a) = 0 := by
    have e : algebraMap (Polynomial (LvlK K n)) (RatFunc (LvlK K n))
        (Polynomial.C (T.D b) * Polynomial.X) = RatFunc.C (T.D b) * RatFunc.X := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X]
    exact hD.symm
  obtain ⟨c, hc⟩ := modelNoNewConstants_of_hyperexp (T.D b) hβ _ hz
  have hac : a = LvlK.up c := Frac.toRF_injective (by
    change Frac.toRF a = Frac.toRF (Frac.C c)
    rw [← hc, Frac.toRF_C, RatFunc.algebraMap_eq_C])
  have hc0 : T.D c = 0 := by
    apply LvlK.up_injective
    rw [map_zero, ← TowerK.D_up T (.exp b), ← hac, ha]
  obtain ⟨q, hq⟩ := hT c hc0
  exact ⟨q, by rw [hac, hq, LvlK.up_cst]⟩

/-- **Converse of H2b**: if `m·b′ = v′/v` in the level below (`m ≠ 0`), then `tᵏ/w` is a new
constant for suitable `k > 0` and `w`. -/
theorem not_isRegularTower_snoc_expK {n : ℕ} {T : TowerK K n} {b : LvlK K n}
    (hrad : letI : Differential (LvlK K n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) :
    ¬ IsRegularTowerK (T.snoc (.exp b)) := by
  intro hreg
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  obtain ⟨m, v, hm, hv, hmv⟩ := hrad
  -- reduce to a positive exponent: `k·b′ = w′/w`
  obtain ⟨k, w, hk, hw, hkw⟩ : ∃ (k : ℕ) (w : LvlK K n), 0 < k ∧ w ≠ 0 ∧
      (k : LvlK K n) * T.D b = T.D w / w := by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · refine ⟨k, v, by omega, hv, ?_⟩
      simpa [Differential.logDeriv] using hmv
    · refine ⟨k, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h2 : T.D v⁻¹ / v⁻¹ = -(T.D v / v) := by
        rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
      have hl : Differential.logDeriv v = T.D v / v := rfl
      rw [h2, ← hl, ← hmv]
      push_cast; ring
  -- `tᵏ / w` is a new constant
  have hw' : LvlK.up w ≠ 0 := (map_ne_zero _).mpr hw
  have ht0 : LvlK.t n ≠ 0 := LvlK.t_ne_zero (K := K) n
  have hD : (T.snoc (.exp b)).D (LvlK.t n ^ k / LvlK.up w) = 0 := by
    have hpow : (T.snoc (.exp b)).D (LvlK.t n ^ k) =
        LvlK.up ((k : LvlK K n) * T.D b) * LvlK.t n ^ k := by
      rw [Derivation.leibniz_pow, TowerK.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show 0 + k' + 1 - 1 = k' by omega, pow_succ]
      ring
    rw [Derivation.leibniz_div, hpow, TowerK.D_up, hkw, smul_eq_mul, smul_eq_mul, map_div₀]
    field_simp
    ring
  obtain ⟨q, hq⟩ := hreg _ hD
  apply t_zpow_ne_upK (m := (k : ℤ)) (by exact_mod_cast hk.ne') (LvlK.cst n q * w)
  rw [zpow_natCast, map_mul, LvlK.up_cst, ← hq, div_mul_cancel₀ _ hw']

/-- **Thm 5.1.2, p.130, on towers**: an exp step keeps a regular tower regular iff `b′` is not
the logarithmic derivative of a radical of the level below. -/
theorem IsRegularTowerK.snoc_exp_iffK {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {b : LvlK K n} :
    IsRegularTowerK (T.snoc (.exp b)) ↔
      (letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical (T.D b)) :=
  ⟨fun hreg hrad => not_isRegularTower_snoc_expK hrad hreg, hT.snoc_expK⟩

end Risch
