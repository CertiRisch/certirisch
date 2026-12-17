import Risch.GC.C6.RedStruct

/-!
# ADR 0065 C5a-S2: the remainder test `x % p == 0` survives reduction when `lc(p)` is a `q`-unit
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- **The remainder test transfers.** -/
lemma rc_mod_zero {x p : Poly K} (hx : x ∈ PI q) (hp : p ∈ PI q) (hp0 : p ≠ 0)
    (hlcu : q.ρ (tp p).leadingCoeff ≠ 0) (h : x % p = 0) : rc q x % rc q p = 0 := by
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
  have hinj := q.S.subtype_injective
  have hlcp' : ((p'.leadingCoeff : q.S) : K) = (tp p).leadingCoeff := by
    rw [hp', Polynomial.leadingCoeff_map_of_injective hinj]; rfl
  have hlcS : (tp p).leadingCoeff ∈ q.S := by rw [← hlcp']; exact p'.leadingCoeff.2
  set u : q.S := ⟨(tp p).leadingCoeff⁻¹, q.inv_mem _ hlcS (by rw [← q.ρ_eq]; exact hlcu)⟩
  have hu : p'.leadingCoeff * u = 1 := Subtype.ext (by
    rw [Subring.coe_mul, hlcp']; exact mul_inv_cancel₀ hlc0)
  have hm : (p' * Polynomial.C u).Monic := Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one hu
  have hdvd' : p' * Polynomial.C u ∣ x' := by
    rw [← Polynomial.map_dvd_map q.S.subtype hinj hm, Polynomial.map_mul, Polynomial.map_C, ← hp', ← hx']
    have hunit : IsUnit (Polynomial.C ((q.S.subtype u : K))) :=
      Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hlc0))
    rw [IsUnit.mul_right_dvd hunit]; exact hdvd
  have hpx : p' ∣ x' := (dvd_mul_right p' _).trans hdvd'
  have hred : tp (rc q p) ∣ tp (rc q x) := by
    rw [rc_eq_map q hp', rc_eq_map q hx']; exact Polynomial.map_dvd _ hpx
  apply CPolynomial.toPoly_injective
  change ((rc q x).mod (rc q p)).toPoly = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, EuclideanDomain.mod_eq_zero.2 hred, smul_zero, CPolynomial.toPoly_zero]

end Risch.GC.C6
