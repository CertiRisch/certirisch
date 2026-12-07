import Risch.AlgC.M3.RInfSpec3
import Risch.AlgC.M1.DPlaceEx

/-!
# ADR 0060 stage S3: a place over `∞` with a prescribed `u` (for M3-S6, M3-S6b)

**Cyclic-specific.** In a realization of a K1 curve, for every `w₀` with `w₀ⁿ = lc T` there is a `DPlace`
over `x = ∞` with `ord φ(x) = −e` and `u = (φ(y)ᵉ·φ(x)^{−d/g})(0) = w₀ᵉ`: `x ↦ s = t^{−e}`,
`y ↦ Y = t^{−d/g}·W(tᵉ)`, `Wⁿ = rev(T)`, `W(0) = w₀` (milestone 1's `exists_lift_of`, `lift_deriv_of`).
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Risch.Hyp Risch.Hyp.Laurent Risch.Super
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- A series of negative order is transcendental. -/
lemma isTransc_of_neg {s : LaurentSeries Ck} {e : ℤ} (he : 0 < e) (hs : s.orderTop = ((-e : ℤ) : WithTop ℤ)) :
    IsTransc s := fun q hq h0 => by
  have h := orderTop_aeval_neg he hs hq
  rw [h0, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h

/-- `powN` on a polynomial in `T`. -/
lemma powN_kap {e : ℕ} (he : 0 < e) (q : Ck[X]) : powN he (kap q) = Polynomial.aeval ((T : LaurentSeries Ck) ^ e) q := by
  rw [kap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, powN_T]
  congr 1
  ext c
  simp [powN_algebraMap]

section Place

variable {L : Type} [Field L] [Differential L] [Algebra Ck L] [CharZero L] {inp : AlgInput}

/-- **A place over `∞` with a prescribed `u`** (cyclic-specific): for `w₀ⁿ = lc T`, a `DPlace` with
`ord φ(x) = −e` and `(φ(y)ᵉ·φ(x)^{−d/g})(0) = w₀ᵉ`. -/
theorem exists_dplace_inf3' (hS : kumSqf inp.C = true) {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L)
    (w₀ : Ck) (hw₀ : w₀ ^ inp.C.n = algebraMap ℚ Ck T.leadingCoeff) :
    ∃ p : DPlace Ck L, (p.φ R.x).order = -((inp.C.n / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ) ∧
      (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) *
        p.φ R.x ^ (-((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ))).coeff 0 =
          w₀ ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) ∧
        p.φ R.x = ((Risch.Hyp.T : LaurentSeries Ck)⁻¹) ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) ∧
        ∃ (he : 0 < inp.C.n / Nat.gcd inp.C.n T.natDegree) (P : PowerSeries Ck), PowerSeries.constantCoeff P = w₀ ∧
          p.φ R.y = ((Risch.Hyp.T : LaurentSeries Ck)⁻¹) ^ (T.natDegree / Nat.gcd inp.C.n T.natDegree) *
            Risch.Super.powN he (HahnSeries.ofPowerSeries ℤ Ck P) := by
  classical
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  set n := inp.C.n with hn
  set d := T.natDegree with hd
  set g := Nat.gcd n d with hg
  set e := n / g with he
  set d' := d / g with hd'
  have hg1 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hdg : d' * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hn0 : 0 < n := by omega
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  set Tc : Ck[X] := tCk (Ck := Ck) T with hTc
  have hTcd : Tc.natDegree = d := by
    rw [hTc, tCk, natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective, ← CPolynomial.natDegree_toPoly]
  have hlc : Tc.leadingCoeff = algebraMap ℚ Ck T.leadingCoeff := by
    rw [hTc, tCk, Polynomial.leadingCoeff_map, ← CPolynomial.leadingCoeff_toPoly]
  have hlc0 : algebraMap ℚ Ck T.leadingCoeff ≠ 0 := by
    rw [← hlc, ne_eq, Polynomial.leadingCoeff_eq_zero]; intro h0; rw [h0, Polynomial.natDegree_zero] at hTcd; omega
  -- the root series
  set G : PowerSeries Ck := ((Polynomial.reverse Tc : Ck[X]) : PowerSeries Ck) with hG
  have hG0 : PowerSeries.constantCoeff G = algebraMap ℚ Ck T.leadingCoeff := by
    rw [hG, ofPS_coe_constantCoeff, Polynomial.coeff_zero_reverse, hlc]
  have hGne : PowerSeries.constantCoeff G ≠ 0 := by rw [hG0]; exact hlc0
  set H := rootPS hn0 G hGne with hH
  have hHn : H ^ n = G := rootPS_pow hn0 G hGne
  set h₀ := PowerSeries.constantCoeff H with hh₀
  have hh₀ne : h₀ ≠ 0 := rootPS_constantCoeff hn0 G hGne
  have hh₀n : h₀ ^ n = algebraMap ℚ Ck T.leadingCoeff := by rw [hh₀, ← map_pow, hHn, hG0]
  set κ := w₀ / h₀ with hκ
  have hκn : κ ^ n = 1 := by rw [hκ, div_pow, hw₀, hh₀n, div_self hlc0]
  -- the series of the place
  set s : LaurentSeries Ck := ((Risch.Hyp.T : LaurentSeries Ck)⁻¹) ^ e with hs
  have hTinv : ((Risch.Hyp.T : LaurentSeries Ck)⁻¹).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
    have h1 := Risch.GC.orderTop_zpow (show (Risch.Hyp.T : LaurentSeries Ck).orderTop = ((1 : ℤ) : WithTop ℤ) from
      HahnSeries.orderTop_single one_ne_zero) (-1)
    rwa [zpow_neg_one, one_mul] at h1
  have hso : s.orderTop = ((-(e : ℤ) : ℤ) : WithTop ℤ) := by
    have h1 := Risch.GC.orderTop_zpow hTinv e
    rw [zpow_natCast] at h1; rw [hs, h1]; congr 1; ring
  have hsT : IsTransc s := isTransc_of_neg (by exact_mod_cast he0) hso
  set W : LaurentSeries Ck := powN he0 (HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C κ * H)) with hW
  set Y : LaurentSeries Ck := ((Risch.Hyp.T : LaurentSeries Ck)⁻¹) ^ d' * W with hY
  have hWn : W ^ n = Polynomial.aeval ((Risch.Hyp.T : LaurentSeries Ck) ^ e) (Polynomial.reverse Tc) := by
    rw [hW, ← map_pow, ← map_pow, mul_pow, ← map_pow, hκn, map_one, one_mul, hHn, hG, ← kap_eq, powN_kap]
  have hT0 : (Risch.Hyp.T : LaurentSeries Ck) ≠ 0 := T_ne_zero
  letI : Invertible ((Risch.Hyp.T : LaurentSeries Ck)⁻¹ ^ e) := invertibleOfNonzero (pow_ne_zero _ (inv_ne_zero hT0))
  have hrev := Polynomial.eval₂_reverse_mul_pow (algebraMap Ck (LaurentSeries Ck))
    ((Risch.Hyp.T : LaurentSeries Ck)⁻¹ ^ e) Tc
  rw [invOf_eq_inv, ← inv_pow, inv_inv, hTcd] at hrev
  have hYn : Y ^ inp.C.n = expand s hsT (algebraMap Ck[X] (RatFunc Ck) Tc) := by
    rw [expand_algebraMap, Polynomial.aeval_def, ← hrev, hY, mul_pow, hWn, Polynomial.aeval_def, mul_comm, ← pow_mul,
      ← pow_mul, show d' * n = e * d by rw [← heg, ← hdg]; ring]
  -- the place
  obtain ⟨φ, hφ, hφy⟩ := exists_lift_of R (fK_irreducible3 R hS) hT s hsT Y hYn
  have hφC : ∀ k : Ck, φ (algebraMap Ck L k) = HahnSeries.C k := fun k => by
    rw [← R.ψ_C, hφ, Hyp.expand_C, Risch.GCInt.C_eq_algebraMap']
  have hld : ld s ≠ 0 := by
    intro h0
    have h1 := orderTop_ld hso (by omega)
    rw [h0, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  set p := dplaceOf φ s hφC hld (lift_deriv_of R (R.deg3 hS) hT (by omega) s hsT Y hYn φ hφ hφy) with hp
  have hpx : p.φ R.x = s := by
    show φ R.x = s
    rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hpy : p.φ R.y = Y := hφy
  refine ⟨p, ?_, ?_, hpx, he0, PowerSeries.C κ * H, ?_, hpy⟩
  rotate_right
  · rw [map_mul, PowerSeries.constantCoeff_C, ← hh₀, hκ, div_mul_cancel₀ _ hh₀ne]
  · rw [hpx]
    have hs0 : s ≠ 0 := by intro h0; rw [h0, HahnSeries.orderTop_zero] at hso; exact WithTop.top_ne_coe hso
    have := (HahnSeries.order_eq_orderTop_of_ne_zero hs0).trans hso
    exact_mod_cast this
  · -- `V = Wᵉ`
    have hV : p.φ R.y ^ e * p.φ R.x ^ (-(d' : ℤ)) = W ^ e := by
      set τ := ((Risch.Hyp.T : LaurentSeries Ck)⁻¹) with hτ
      have hτ0 : τ ≠ 0 := inv_ne_zero hT0
      have h1 : (τ ^ e) ^ (-(d' : ℤ)) = (τ ^ (d' * e))⁻¹ := by
        rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm]
      rw [hpy, hpx, hY, hs, mul_pow, ← pow_mul, h1]
      field_simp
    rw [hV]
    have hWc : W.coeff 0 = w₀ := by
      rw [hW, show (0 : ℤ) = (e : ℤ) * 0 by ring, powN_coeff_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        Risch.GC.coeff_ofPS_nat, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
        ← hh₀, hκ, div_mul_cancel₀ _ hh₀ne]
    have hWo : W.orderTop = 0 := by
      apply le_antisymm
      · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
        rw [hWc]; intro h0; rw [h0, zero_pow (by omega)] at hw₀; exact hlc0 hw₀.symm
      · refine (Risch.GC.le_orderTop_iff_coeff _ 0).2 fun i hi => ?_
        by_cases hdv : (e : ℤ) ∣ i
        · obtain ⟨m, rfl⟩ := hdv
          rw [hW, powN_coeff_mul, Risch.GC.coeff_ofPS_neg _ (by nlinarith)]
        · rw [hW]; exact powN_coeff_not_dvd he0 _ hdv
    rw [coeff_zero_pow_of_orderTop hWo, hWc]


/-- **A place over `∞` with a prescribed `u`** (as `exists_dplace_inf3'`, without the shape of `φ(x)`). -/
theorem exists_dplace_inf3 (hS : kumSqf inp.C = true) {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L)
    (w₀ : Ck) (hw₀ : w₀ ^ inp.C.n = algebraMap ℚ Ck T.leadingCoeff) :
    ∃ p : DPlace Ck L, (p.φ R.x).order = -((inp.C.n / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ) ∧
      (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) *
        p.φ R.x ^ (-((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ))).coeff 0 =
          w₀ ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) := by
  obtain ⟨p, h1, h2, -⟩ := exists_dplace_inf3' hS hT R w₀ hw₀
  exact ⟨p, h1, h2⟩
end Place

end Risch.AlgC.M3
