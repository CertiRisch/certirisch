import Risch.GC.C5.RedStruct

/-!
# ADR 0065 C5a-S2: the remainder test `x % p == 0` survives reduction when `lc(p)` is a `q`-unit
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma inv_mem_Zq {r : ℚ} (hr : r ≠ 0) (hnum : ((r.num.natAbs : ℕ) : ZMod q) ≠ 0) : r⁻¹ ∈ Zq q := by
  rw [mem_Zq, Rat.den_inv_of_ne_zero hr]; exact hnum

/-- **The remainder test transfers.** -/
lemma rc_mod_zero {x p : Poly ℚ} (hx : x ∈ PI q) (hp : p ∈ PI q) (hp0 : p ≠ 0)
    (hnum : (((tp p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0) (h : x % p = 0) : rc q x % rc q p = 0 := by
  have hlc0 : (tp p).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (fun h0 => hp0 (CPolynomial.toPoly_injective
    (by rw [h0, CPolynomial.toPoly_zero])))
  -- divisibility over ℚ
  have hdvd : tp p ∣ tp x := by
    have := congrArg CPolynomial.toPoly h
    change (x.mod p).toPoly = _ at this
    rw [CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero, CPolynomial.leadingCoeff_toPoly] at this
    exact EuclideanDomain.mod_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (inv_ne_zero hlc0))
  obtain ⟨x', hx'⟩ := (mem_PI q).1 hx
  obtain ⟨p', hp'⟩ := (mem_PI q).1 hp
  have hinj := (Zq q).subtype_injective
  have hlcp' : ((p'.leadingCoeff : Zq q) : ℚ) = (tp p).leadingCoeff := by
    rw [hp', Polynomial.leadingCoeff_map_of_injective hinj]; rfl
  set u : Zq q := ⟨(tp p).leadingCoeff⁻¹, inv_mem_Zq q hlc0 hnum⟩
  have hu : p'.leadingCoeff * u = 1 := Subtype.ext (by
    rw [Subring.coe_mul, hlcp']; exact mul_inv_cancel₀ hlc0)
  have hm : (p' * Polynomial.C u).Monic := Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one hu
  have hdvd' : p' * Polynomial.C u ∣ x' := by
    rw [← Polynomial.map_dvd_map (Zq q).subtype hinj hm, Polynomial.map_mul, Polynomial.map_C, ← hp', ← hx']
    have hunit : IsUnit (Polynomial.C (((Zq q).subtype u : ℚ))) :=
      Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hlc0))
    rw [IsUnit.mul_right_dvd hunit]; exact hdvd
  have hpx : p' ∣ x' := (dvd_mul_right p' _).trans hdvd'
  have hred : tp (rc q p) ∣ tp (rc q x) := by
    rw [rc_eq_map q hp', rc_eq_map q hx']; exact Polynomial.map_dvd _ hpx
  apply CPolynomial.toPoly_injective
  change ((rc q x).mod (rc q p)).toPoly = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, EuclideanDomain.mod_eq_zero.2 hred, smul_zero, CPolynomial.toPoly_zero]

end Risch.GC.C5
