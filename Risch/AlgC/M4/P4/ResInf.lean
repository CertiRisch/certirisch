import Risch.AlgC.M4.P4.ResFin

/-!
# ADR 0062 P4, L7 (infinity): the residue at an arbitrary place over `x = ∞`

At a `DPlace` `p` with `ord φ(x) = −e`, `u = φ(1/x)` is a power series of order `e`, and `φ = Ψ̃_u ∘ φ₀`, where `φ₀` is the
normalized place at the root `β = φ(y/x)(0)` of `topF` and `Ψ̃_u` substitutes `u` for the parameter (Hensel uniqueness
identifies `φ(y/x)` with the substituted branch). The residue chain rule `res(Ψ̃_u(g)·u′) = e·res(g)` then gives
`res_p = e·res_{φ₀}`.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent

section Subst

variable {Ck : Type} [Field Ck] (u₀ : PowerSeries Ck) (hu : PowerSeries.constantCoeff u₀ = 0)

/-- `F(U) ↦ F(u₀)` on power series. -/
noncomputable def psub : PowerSeries Ck →+* PowerSeries Ck :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hu) : PowerSeries Ck →ₐ[Ck] PowerSeries Ck)

theorem psub_X : psub u₀ hu PowerSeries.X = u₀ :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.of_constantCoeff_zero' hu)

theorem psub_C (c : Ck) : psub u₀ hu (PowerSeries.C c) = PowerSeries.C c := by
  rw [psub, RingHom.coe_coe, ← PowerSeries.algebraMap_eq (R := Ck), AlgHom.commutes]

variable (hu0 : u₀ ≠ 0)

/-- `g(U) ↦ g(u₀)` on Laurent series (`u₀ ≠ 0`, so `U` goes to a unit). -/
noncomputable def lsubst : LaurentSeries Ck →+* LaurentSeries Ck :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries Ck)) (S := LaurentSeries Ck)
    (g := (HahnSeries.ofPowerSeries ℤ Ck).comp (psub u₀ hu)) (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      rw [RingHom.comp_apply, map_pow, map_pow, psub_X]
      exact pow_ne_zero _ (fun h => hu0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))))

theorem lsubst_coe (F : PowerSeries Ck) :
    lsubst u₀ hu hu0 (HahnSeries.ofPowerSeries ℤ Ck F) = HahnSeries.ofPowerSeries ℤ Ck (psub u₀ hu F) := by
  rw [← LaurentSeries.coe_algebraMap, lsubst, IsLocalization.lift_eq]; rfl

theorem lsubst_C (c : Ck) : lsubst u₀ hu hu0 (HahnSeries.C c) = HahnSeries.C c := by
  rw [← HahnSeries.ofPowerSeries_C, lsubst_coe, psub_C, HahnSeries.ofPowerSeries_C]

theorem lsubst_T : lsubst u₀ hu hu0 (T : LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck u₀ := by
  rw [T, ← HahnSeries.ofPowerSeries_X, lsubst_coe, psub_X]

theorem single_eq_zpow (m : ℤ) : (HahnSeries.single m (1 : Ck) : LaurentSeries Ck) = (T : LaurentSeries Ck) ^ m := by
  have hnat : ∀ k : ℕ, (HahnSeries.single (k : ℤ) (1 : Ck) : LaurentSeries Ck) = (T : LaurentSeries Ck) ^ k :=
    fun k => by rw [T, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zpow_natCast, hnat]
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hm.le
    rw [hk, zpow_neg, zpow_natCast, ← hnat]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]

theorem lsubst_single (m : ℤ) (c : Ck) :
    lsubst u₀ hu hu0 (HahnSeries.single m c) = HahnSeries.C c * HahnSeries.ofPowerSeries ℤ Ck u₀ ^ m := by
  have h1 : (HahnSeries.single m c : LaurentSeries Ck) = HahnSeries.C c * HahnSeries.single m (1 : Ck) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [h1, map_mul, single_eq_zpow, map_zpow₀, lsubst_C, lsubst_T]

end Subst

section Chain

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `(uⁿ⁺¹)′ = (n + 1)·uⁿ·u′`. -/
theorem ld_pow_succ (u : LaurentSeries Ck) (n : ℕ) : ld (u ^ (n + 1)) = ((n + 1 : ℕ) : LaurentSeries Ck) * u ^ n * ld u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ld_mul, ih]; push_cast; ring

/-- `res(uᵐ·u′) = 0` for `m ≠ −1` and `u` a power series of positive order. -/
theorem res_zpow_ld (u₀ : PowerSeries Ck) (hu0 : (HahnSeries.ofPowerSeries ℤ Ck u₀) ≠ 0) (m : ℤ) (hm : m ≠ -1) :
    res (HahnSeries.ofPowerSeries ℤ Ck u₀ ^ m * ld (HahnSeries.ofPowerSeries ℤ Ck u₀)) = 0 := by
  haveI : CharZero (LaurentSeries Ck) :=
    charZero_of_injective_algebraMap (algebraMap Ck (LaurentSeries Ck)).injective
  set u := HahnSeries.ofPowerSeries ℤ Ck u₀ with hudef
  rcases le_or_gt 0 m with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hld : ld u = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.derivative (R := Ck) u₀) :=
      Risch.Hyp.Laurent.derivative_coe u₀
    rw [zpow_natCast, hld, hudef, ← map_pow, ← map_mul]
    exact res_coe _
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h0.le
    have hk2 : 2 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    -- `u^{−(j+2)}·u′ = −(1/(j+1))·((u^{j+1})⁻¹)′`
    have hd := ld_inv (pow_ne_zero (j + 1) hu0)
    rw [ld_pow_succ] at hd
    have hj : ((j + 1 : ℕ) : LaurentSeries Ck) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have heq : u ^ m * ld u = -(((j + 1 : ℕ) : LaurentSeries Ck))⁻¹ * ld ((u ^ (j + 1))⁻¹) := by
      rw [hd, hk, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [heq, show -(((j + 1 : ℕ) : LaurentSeries Ck))⁻¹ = HahnSeries.C (-((j + 1 : ℕ) : Ck)⁻¹) by
      rw [map_neg, map_inv₀, map_natCast], res_smul, res_deriv, mul_zero]

theorem res_finsetSum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries Ck) : res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]

/-- **The residue chain rule.** For `u` a power series with `u(0) = 0`, `u ≠ 0`:
`res(g(u)·u′) = ord(u)·res(g)`. -/
theorem res_lsubst (u₀ : PowerSeries Ck) (hu : PowerSeries.constantCoeff u₀ = 0) (hu0 : u₀ ≠ 0)
    (g : LaurentSeries Ck) :
    res (lsubst u₀ hu hu0 g * ld (HahnSeries.ofPowerSeries ℤ Ck u₀)) =
      ((HahnSeries.ofPowerSeries ℤ Ck u₀).order : Ck) * res g := by
  set u := HahnSeries.ofPowerSeries ℤ Ck u₀ with hudef
  have hune : u ≠ 0 := fun h => hu0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
  -- the principal part
  set M : ℕ := (-g.order).toNat
  set P : LaurentSeries Ck := ∑ m ∈ Finset.Ico (-(M : ℤ)) 0, HahnSeries.single m (g.coeff m)
  have hPc : ∀ k : ℤ, P.coeff k = if k ∈ Finset.Ico (-(M : ℤ)) 0 then g.coeff k else 0 := fun k => by
    simp only [P, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    by_cases hk : k ∈ Finset.Ico (-(M : ℤ)) 0
    · rw [if_pos hk, Finset.sum_eq_single_of_mem k hk (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun b hb => by
        have : k ≠ b := fun h => hk (h ▸ hb)
        simp [this]
  have hrest : (0 : WithTop ℤ) ≤ (g - P).orderTop := by
    show ((0 : ℤ) : WithTop ℤ) ≤ _
    rw [Risch.GC.le_orderTop_iff_coeff]
    intro k hk
    rw [HahnSeries.coeff_sub, hPc]
    split_ifs with hkI
    · exact sub_self _
    · rw [sub_zero]
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkI
      rcases hkI with h1 | h1
      · by_cases hg : g = 0
        · rw [hg, HahnSeries.coeff_zero]
        · apply HahnSeries.coeff_eq_zero_of_lt_order
          have : g.order ≥ -(M : ℤ) := by simp only [M]; omega
          omega
      · exact absurd hk (by push_cast; omega)
  obtain ⟨gp, hgp⟩ := exists_ofPS hrest
  have hg : g = P + HahnSeries.ofPowerSeries ℤ Ck gp := by rw [hgp]; ring
  -- the power-series part contributes nothing
  have hpow : res (lsubst u₀ hu hu0 (HahnSeries.ofPowerSeries ℤ Ck gp) * ld u) = 0 := by
    rw [lsubst_coe, show ld u = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.derivative (R := Ck) u₀) from
      Risch.Hyp.Laurent.derivative_coe u₀, ← map_mul]
    exact res_coe _
  -- each monomial
  have hmono : ∀ m : ℤ, res (lsubst u₀ hu hu0 (HahnSeries.single m (g.coeff m)) * ld u) =
      (u.order : Ck) * res (HahnSeries.single m (g.coeff m)) := fun m => by
    rw [lsubst_single, mul_assoc, res_smul]
    by_cases hm : m = -1
    · subst hm
      rw [zpow_neg_one, inv_mul_eq_div, res_logDeriv hune, res, HahnSeries.coeff_single_same]; ring
    · rw [res_zpow_ld u₀ hune m hm, mul_zero, res, HahnSeries.coeff_single_of_ne (Ne.symm hm), mul_zero]
  rw [hg, map_add, add_mul, res_add, hpow, add_zero, res_add, res_coe, add_zero]
  simp only [P, map_sum, Finset.sum_mul, res_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => hmono m

end Chain

end Risch.AlgC.M4.P4
