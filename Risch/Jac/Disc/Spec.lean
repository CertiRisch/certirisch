import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Risch.Jac.Disc.TinyAbel

/-!
# Tiny Abel, part 5 (J2, one disc): the specialization lemma for `y² = f`, `deg f` odd

Coordinates are centred at the base point: `t = x - x₀`, and `f, A, B ∈ ℤ_p[t]` are already shifted.
`Y ∈ ℤ_p⟦t⟧` is the branch of `y` on the disc `U` (`Y(0) = y₀`, a unit); on `ιU` the branch is `-Y`.
`φ₀ = (A + B y) / D(x)` with `D` the distinguished polynomial of the poles in `U` (degree `e`).

If `div φ₀` is supported in `U` with degree 0 there, then (the divisor-to-algebra step, J5's
places, *not* done here):
* `hU`: `A + B Y = Z · u`, with `Z` distinguished of degree `e` (the zeros of `φ₀ D` in `U`: those of
  `φ₀`, `e` of them) and `u` a unit;
* `hι`: `A - B Y = Z' · u'`, with `Z'` distinguished of degree `e` (the zeros of `φ₀ D` in `ιU`: those
  of `D`, at the conjugates of the poles);
* `hinf`: `deg (A² - B² f) ≤ 2e` (`φ₀` is regular at `∞`).

**Theorem (`spec_mod_p`, `spec_lift`).** For odd `p` with `f̄` of odd degree and `ȳ₀ ≠ 0`:
`B ≡ 0` and `A ≡ c tᵉ mod p`. Hence (`spec_disc`) the `spec` hypothesis of `Disc.Hyp`:
`(u / c) Z = D + p B'` with `B'` integral.

Proof (mod `p`): `tᵉ` divides `Ā ± B̄Ȳ`, so (`p` odd, `Ȳ` a unit) `tᵉ ∣ Ā, B̄`; write `Ā = tᵉA'`,
`B̄ = tᵉB'`. Then `deg (A'² - B'² f̄) ≤ 0`, and by parity (`deg f̄` odd) `B' = 0`, `A'` constant.
No residue disc theory, no Jacobian, no reduction of curves: a degree count.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Spec.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

/-! ### Over a field -/

section Field

variable {k : Type*} [Field k]

/-- Parity: if `deg f` is odd and `A² - B² f` is constant, then `B = 0`. -/
lemma parity {A B f : k[X]} (hf : Odd f.natDegree) (h : (A ^ 2 - B ^ 2 * f).natDegree = 0) :
    B = 0 := by
  by_contra hB
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have h1 : (B ^ 2 * f).natDegree = 2 * B.natDegree + f.natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 hB) hf0, natDegree_pow]
  have h2 : (A ^ 2).natDegree = 2 * A.natDegree := natDegree_pow A 2
  have hne : (A ^ 2).natDegree ≠ (B ^ 2 * f).natDegree := by
    rw [h1, h2]; intro h'; obtain ⟨m, hm⟩ := hf; omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, h1] at h
    obtain ⟨m, hm⟩ := hf; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hlt] at h
    rw [h2] at hlt h; omega

/-- Divisibility on both branches gives divisibility of `A` and `B` (`2` invertible, `Y(0) ≠ 0`). -/
lemma dvd_of_branches (h2 : (2 : k) ≠ 0) {A B : k[X]} {Y : PowerSeries k}
    (hY : PowerSeries.constantCoeff Y ≠ 0) {e : ℕ}
    (h₁ : PowerSeries.X ^ e ∣ (A : PowerSeries k) + (B : PowerSeries k) * Y)
    (h₂ : PowerSeries.X ^ e ∣ (A : PowerSeries k) - (B : PowerSeries k) * Y) : X ^ e ∣ A ∧ X ^ e ∣ B := by
  have hA : PowerSeries.X ^ e ∣ (A : PowerSeries k) := by
    have := dvd_add h₁ h₂
    rw [show (A : PowerSeries k) + (B : PowerSeries k) * Y + (A - B * Y) = PowerSeries.C (2 : k) * A by
      rw [map_ofNat PowerSeries.C 2]; ring] at this
    have hc : PowerSeries.C (2 : k)⁻¹ * (PowerSeries.C (2 : k) * A) = A := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
    rw [← hc]; exact this.mul_left _
  have hB : PowerSeries.X ^ e ∣ (B : PowerSeries k) := by
    have := dvd_sub h₁ h₂
    rw [show (A : PowerSeries k) + (B : PowerSeries k) * Y - (A - B * Y) = PowerSeries.C (2 : k) * (B * Y) by
      rw [map_ofNat PowerSeries.C 2]; ring] at this
    have hc : PowerSeries.C (2 : k)⁻¹ * (PowerSeries.C (2 : k) * (B * Y)) * Y⁻¹ = B := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul, mul_assoc,
        PowerSeries.mul_inv_cancel _ hY, mul_one]
    rw [← hc]; exact (this.mul_left _).mul_right _
  constructor
  · rw [Polynomial.X_pow_dvd_iff]; intro d hd
    rw [← Polynomial.coeff_coe]; exact PowerSeries.X_pow_dvd_iff.1 hA d hd
  · rw [Polynomial.X_pow_dvd_iff]; intro d hd
    rw [← Polynomial.coeff_coe]; exact PowerSeries.X_pow_dvd_iff.1 hB d hd

/-- **The specialization lemma over the residue field.** -/
theorem spec_field (h2 : (2 : k) ≠ 0) {A B f : k[X]} {Y : PowerSeries k}
    (hY : PowerSeries.constantCoeff Y ≠ 0) (hf : Odd f.natDegree) {e : ℕ}
    (h₁ : PowerSeries.X ^ e ∣ (A : PowerSeries k) + (B : PowerSeries k) * Y)
    (h₂ : PowerSeries.X ^ e ∣ (A : PowerSeries k) - (B : PowerSeries k) * Y)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * e) :
    B = 0 ∧ A = C (A.coeff e) * X ^ e := by
  obtain ⟨⟨A', rfl⟩, ⟨B', rfl⟩⟩ := dvd_of_branches h2 hY h₁ h₂
  have hfac : (X ^ e * A') ^ 2 - (X ^ e * B') ^ 2 * f = X ^ (2 * e) * (A' ^ 2 - B' ^ 2 * f) := by
    ring
  have hdeg : (A' ^ 2 - B' ^ 2 * f).natDegree = 0 := by
    rw [hfac] at hinf
    rcases eq_or_ne (A' ^ 2 - B' ^ 2 * f) 0 with h0 | h0
    · rw [h0, natDegree_zero]
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at hinf; omega
  have hB' := parity hf hdeg
  subst hB'
  refine ⟨mul_zero _, ?_⟩
  have hA' : A'.natDegree = 0 := by
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, natDegree_pow] at hdeg; omega
  rw [eq_C_of_natDegree_eq_zero hA', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero,
    mul_comm]

end Field

/-! ### Over `ℤ_p` -/

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma toZMod_eq_zero_iff (x : ℤ_[p]) : red x = 0 ↔ x ∈ Ip p := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]

/-- A distinguished polynomial reduces to `Xᵉ`. -/
lemma Dist.map_red {W : ℤ_[p][X]} (hW : Dist W) : W.map red = X ^ W.natDegree := by
  have h := Ideal.mem_map_C_iff.1 hW.2
  ext n
  have := (toZMod_eq_zero_iff _).2 (h n)
  rw [coeff_sub, map_sub, sub_eq_zero] at this
  rw [coeff_map, this, ← coeff_map, Polynomial.map_pow, map_X]

/-- A polynomial whose reduction is 0 is `p` times an integral polynomial. -/
lemma eq_p_mul_of_map_red_eq_zero {Q : ℤ_[p][X]} (h : Q.map red = 0) :
    ∃ Q₁ : ℤ_[p][X], Q = C (p : ℤ_[p]) * Q₁ := by
  have hmem : Q ∈ Ideal.map C (Ip p) := by
    rw [Ideal.mem_map_C_iff]; intro n
    rw [← toZMod_eq_zero_iff, ← coeff_map, h, coeff_zero]
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨Q₁, hQ₁⟩ := hmem
  exact ⟨Q₁, hQ₁⟩

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- The hypotheses of the one-disc specialization lemma (`t`-coordinates centred at `Q`). -/
structure SpecHyp (f A B : ℤ_[p][X]) (Y : PowerSeries ℤ_[p]) (e : ℕ) : Prop where
  /-- `p` is odd -/
  p_odd : p ≠ 2
  /-- good reduction, odd degree: `f̄` has odd degree -/
  f_odd : Odd (f.map red).natDegree
  /-- `ȳ₀ ≠ 0`: the base point is not a Weierstrass point -/
  Y_unit : red (PowerSeries.constantCoeff Y) ≠ 0
  /-- `A + B Y = Z u`: `e` zeros of `φ₀ D` in `U` -/
  hU : ∃ Z : ℤ_[p][X], ∃ u : PowerSeries ℤ_[p], Dist Z ∧ Z.natDegree = e ∧
    (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y = Z * u
  /-- `A - B Y = Z' u'`: `e` zeros of `φ₀ D` in `ιU` -/
  hι : ∃ Z' : ℤ_[p][X], ∃ u' : PowerSeries ℤ_[p], Dist Z' ∧ Z'.natDegree = e ∧
    (A : PowerSeries ℤ_[p]) - (B : PowerSeries ℤ_[p]) * Y = Z' * u'
  /-- `φ₀` regular at `∞` -/
  hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * e

lemma map_dvd_of_factor {e : ℕ} {G : PowerSeries ℤ_[p]} {Z : ℤ_[p][X]} {u : PowerSeries ℤ_[p]}
    (hZ : Dist Z) (he : Z.natDegree = e) (hG : G = Z * u) :
    PowerSeries.X ^ e ∣ PowerSeries.map red G := by
  rw [hG, map_mul, ← Polynomial.polynomial_map_coe, hZ.map_red, he]
  simp only [Polynomial.coe_pow, Polynomial.coe_X]
  exact dvd_mul_right _ _

/-- **The specialization lemma, one disc**: `B ≡ 0` and `A ≡ c tᵉ` mod `p`, with `c = A.coeff e`. -/
theorem spec_lift {f A B : ℤ_[p][X]} {Y : PowerSeries ℤ_[p]} {e : ℕ}
    (h : SpecHyp f A B Y e) :
    (∃ B₁ : ℤ_[p][X], B = C (p : ℤ_[p]) * B₁) ∧
      ∃ A₁ : ℤ_[p][X], A = C (A.coeff e) * X ^ e + C (p : ℤ_[p]) * A₁ := by
  obtain ⟨Z, u, hZ, he, hZu⟩ := h.hU
  obtain ⟨Z', u', hZ', he', hZu'⟩ := h.hι
  have hcoe : ∀ Q : ℤ_[p][X], PowerSeries.map red (Q : PowerSeries ℤ_[p]) =
      ((Q.map red : (ZMod p)[X]) : PowerSeries (ZMod p)) :=
    fun Q => (Polynomial.polynomial_map_coe).symm
  have h₁ := map_dvd_of_factor hZ he hZu
  have h₂ := map_dvd_of_factor hZ' he' hZu'
  rw [map_add, map_mul, hcoe, hcoe] at h₁
  rw [map_sub, map_mul, hcoe, hcoe] at h₂
  have hY : PowerSeries.constantCoeff (PowerSeries.map red Y) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h.Y_unit
  have hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * e := by
    rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact (natDegree_map_le).trans h.hinf
  obtain ⟨hB, hA⟩ := spec_field (two_ne_zero_zmod h.p_odd) hY h.f_odd h₁ h₂ hinf
  refine ⟨eq_p_mul_of_map_red_eq_zero hB, ?_⟩
  obtain ⟨A₁, hA₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := A - C (A.coeff e) * X ^ e) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← coeff_map,
      ← hA, sub_self])
  exact ⟨A₁, by rw [← hA₁]; ring⟩

/-! ### Into the `spec` hypothesis of `Disc.Hyp` -/

/-- `ℤ_p⟦t⟧ → ℚ_p⟦t⟧`. -/
noncomputable abbrev toQ : PowerSeries ℤ_[p] →+* PowerSeries ℚ_[p] :=
  PowerSeries.map PadicInt.Coe.ringHom

lemma integral_toQ (G : PowerSeries ℤ_[p]) : Integral (toQ G) := fun n => by
  rw [PowerSeries.coeff_map]; exact (PadicInt.norm_coe _).trans_le (PadicInt.norm_le_one _)

lemma toQ_coe (Q : ℤ_[p][X]) : toQ (Q : PowerSeries ℤ_[p]) = ps Q := by
  ext n; rw [PowerSeries.coeff_map, coeff_ps, Polynomial.coeff_coe]; rfl

lemma psH_C (a : ℤ_[p]) : psH (C a) = PowerSeries.C (a : ℚ_[p]) := by
  ext n
  rw [show psH (C a) = ps (C a) from rfl, coeff_ps, coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma psH_X : psH (X : ℤ_[p][X]) = PowerSeries.X := by
  ext n
  rw [show psH (X : ℤ_[p][X]) = ps X from rfl, coeff_ps, coeff_X, PowerSeries.coeff_X]
  split_ifs <;> simp_all

/-- **J2 → J3, one disc.** Given the specialization lemma's hypotheses, with `u` a unit, and the
pole polynomial `D` distinguished of degree `e`, the `spec` field of `Disc.Hyp` holds: there are
integral `uu`, `uinv` with `uu · uinv = 1`, and an integral `B'`, with `uu · Z = D + p B'`. -/
theorem spec_disc {f A B : ℤ_[p][X]} {Y : PowerSeries ℤ_[p]} {e : ℕ} (h : SpecHyp f A B Y e)
    {Z D : ℤ_[p][X]} {u v : PowerSeries ℤ_[p]} (hZ : Dist Z) (hZe : Z.natDegree = e)
    (hZu : (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y = Z * u) (huv : u * v = 1)
    (hD : Dist D) (hDe : D.natDegree = e) :
    ∃ uu uinv B' : PowerSeries ℚ_[p], uu = (A.coeff e : ℚ_[p])⁻¹ • toQ u ∧ Integral uu ∧
      Integral uinv ∧ uu * uinv = 1 ∧ Integral B' ∧ uu * ps Z = ps D + (p : ℚ_[p]) • B' := by
  obtain ⟨⟨B₁, hB₁⟩, ⟨A₁, hA₁⟩⟩ := spec_lift h
  set c := A.coeff e
  -- `c` is a unit: reduce `A + B Y = Z u` at `t^e`
  have hc : red c ≠ 0 := by
    intro hc0
    have hred := congrArg (PowerSeries.map red) hZu
    rw [map_add, map_mul, map_mul, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, hZ.map_red, hZe, hB₁,
      hA₁] at hred
    have hp0 : (C (p : ℤ_[p])).map red = 0 := by
      rw [map_C, map_natCast, ZMod.natCast_self, C_0]
    have hcm : (C c).map red = 0 := by rw [map_C, hc0, C_0]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hp0,
      hcm] at hred
    simp only [zero_mul, add_zero, Polynomial.coe_zero, Polynomial.coe_pow,
      Polynomial.coe_X] at hred
    -- now `0 = X^e * ū`, so `ū = 0`, contradicting `u v = 1`
    have hu0 : PowerSeries.map red u = 0 := by
      have hX : (PowerSeries.X : PowerSeries (ZMod p)) ^ e ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
      exact (mul_eq_zero.1 hred.symm).resolve_left hX
    have := congrArg (PowerSeries.map red) huv
    rw [map_mul, hu0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hcu : IsUnit c := by
    by_contra hnu
    exact hc ((toZMod_eq_zero_iff c).2 (by
      show c ∈ Ideal.span {(p : ℤ_[p])}
      rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal c).2 hnu))
  have hcn : ‖(c : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 hcu
  have hc0 : (c : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
  have hcinv : ‖(c : ℚ_[p])⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  -- `D = X^e + p D₁`
  obtain ⟨D₁, hD₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := D - X ^ e) (by
    rw [Polynomial.map_sub, hD.map_red, hDe, Polynomial.map_pow, map_X, sub_self])
  refine ⟨(c : ℚ_[p])⁻¹ • toQ u, (c : ℚ_[p]) • toQ v,
    (c : ℚ_[p])⁻¹ • (ps A₁ + ps B₁ * toQ Y) - ps D₁, rfl,
    (integral_toQ u).smul hcinv.le, (integral_toQ v).smul hcn.le, ?_,
    (((integral_ps A₁).add ((integral_ps B₁).mul (integral_toQ Y))).smul hcinv.le).sub
      (integral_ps D₁), ?_⟩
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_smul, ← map_mul, huv, map_one]
  · -- `uu Z = c⁻¹ (A + B Y) = c⁻¹ (c tᵉ + p (A₁ + B₁ Y)) = D + p B'`
    have hQ := congrArg toQ hZu
    rw [map_add, map_mul, map_mul, toQ_coe, toQ_coe, toQ_coe] at hQ
    have hA' : ps A = PowerSeries.C (c : ℚ_[p]) * PowerSeries.X ^ e +
        PowerSeries.C (p : ℚ_[p]) * ps A₁ := by
      rw [hA₁]; show psH _ = _
      rw [map_add, map_mul, map_mul, map_pow, psH_C, psH_C, psH_X, PadicInt.coe_natCast]
    have hB' : ps B = PowerSeries.C (p : ℚ_[p]) * ps B₁ := by
      rw [hB₁]; show psH _ = _
      rw [map_mul, psH_C, PadicInt.coe_natCast]
    have hDD : ps D = PowerSeries.X ^ e + PowerSeries.C (p : ℚ_[p]) * ps D₁ := by
      rw [show D = X ^ e + C (p : ℤ_[p]) * D₁ by rw [← hD₁]; ring]; show psH _ = _
      rw [map_add, map_mul, map_pow, psH_C, psH_X, PadicInt.coe_natCast]
    have hcc : PowerSeries.C (c : ℚ_[p])⁻¹ * PowerSeries.C (c : ℚ_[p]) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    simp only [PowerSeries.smul_eq_C_mul]
    have hL : PowerSeries.C (c : ℚ_[p])⁻¹ * toQ u * ps Z =
        PowerSeries.C (c : ℚ_[p])⁻¹ * (ps A + ps B * toQ Y) := by rw [hQ]; ring
    rw [hL, hA', hB', hDD]
    linear_combination PowerSeries.X ^ e * hcc

/-- **One disc, J2 composed with J3.** `φ₀ = (A + B y) / D` on the disc `U`, with the
specialization lemma's hypotheses (the divisor facts) and the Weierstrass data `A + B Y = Z u`. If
the residue theorem holds for `φ^j ω` (`φ = φ₀ / c - 1`, `c = A.coeff e`), then
`∑_{zeros} F = ∑_{poles} F` (as residues). The only remaining inputs: the divisor facts in
`SpecHyp`, the Weierstrass data, and the residue theorem. -/
theorem tiny_abel_of_spec {f A B : ℤ_[p][X]} {Y : PowerSeries ℤ_[p]} {e : ℕ}
    (h : SpecHyp f A B Y e) {Z D : ℤ_[p][X]} {u v : PowerSeries ℤ_[p]} (hZ : Dist Z)
    (hZe : Z.natDegree = e) (hZu : (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y = Z * u)
    (huv : u * v = 1) (hD : Dist D) (hDe : D.natDegree = e)
    {ω F : PowerSeries ℚ_[p]} (hω : Integral ω) (hF : PowerSeries.derivative F = ω)
    (hres : ∀ j : ℕ, 1 ≤ j → res (D ^ j)
      (ω * ((A.coeff e : ℚ_[p])⁻¹ • toQ ((A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y)
        - ps D) ^ j) = 0) :
    res Z (F * ps (derivative Z)) - res D (F * ps (derivative D)) = 0 := by
  obtain ⟨uu, uinv, B', huu, hu, hui, hm, hB', hs⟩ := spec_disc h hZ hZe hZu huv hD hDe
  let δ : Disc p := ⟨ω, F, Z, D, uu, uinv, B'⟩
  have hδ : δ.Hyp := ⟨hω, hF, hZ, hD, hu, hui, hm, hB', hs⟩
  refine tiny_abel_one δ hδ (fun j hj => ?_)
  have hpB : (p : ℚ_[p]) • B' = (A.coeff e : ℚ_[p])⁻¹ •
      toQ ((A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y) - ps D := by
    have h1 : (A.coeff e : ℚ_[p])⁻¹ • (ps Z * toQ u) = uu * ps Z := by
      rw [huu, smul_mul_assoc, mul_comm (toQ u)]
    rw [hZu, map_mul, toQ_coe, h1, hs]
    abel
  have := hres j hj
  rw [← hpB, _root_.smul_pow, mul_smul_comm, res_smul] at this
  have hp0 : ((p : ℚ_[p]) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  exact (mul_eq_zero.1 this).resolve_left hp0

end Risch.Jac.Padic
