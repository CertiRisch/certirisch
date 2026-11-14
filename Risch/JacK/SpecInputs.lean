import Risch.JacK.DiscSpec
import Risch.JacK.SpecGlobal

/-!
# ADR 0027 K5 (T8, Lemma S's input): per-disc divisibility mod `p`

A disc's zero polynomial is `≡ t^{deg}` mod `p` (`map_red_dist`), so modulo `p` the numerator
`Ā + B̄ȳ` vanishes to order `Nk` at the centre; the branch split (`dvd_of_pair`, pairs) or the
even/odd split (`dvd_of_wexp`, Weierstrass discs) gives `(x − c̄)^{e} ∣ Ā, B̄`: `pair_spec_input`,
`wdisc_spec_input` (conjugate pairs: `O2.conj_spec_input`). These feed `spec_lift`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma red_eq_zero_of_mem_max {z : ℤ_[p]} (hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p]) : red z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hz

lemma map_red_dist {W : ℤ_[p][X]} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    W.map red = X ^ W.natDegree := by
  ext n
  rw [coeff_map, coeff_X_pow]
  rcases lt_trichotomy n W.natDegree with h | h | h
  · rw [if_neg h.ne, red_eq_zero_of_mem_max (hW.mem h)]
  · rw [if_pos h, h, hW.monic.coeff_natDegree, map_one]
  · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt h, map_zero]

lemma map_red_sh (c : ℤ_[p]) (A : ℤ_[p][X]) :
    PowerSeries.map red (Risch.Jac.Padic.sh c A) =
      (((A.map red).comp (X + C (red c)) : (ZMod p)[X]) : PowerSeries (ZMod p)) := by
  rw [Risch.Jac.Padic.sh, ← Polynomial.polynomial_map_coe, map_comp, Polynomial.map_add, map_X, map_C]

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- **Lemma S's input at a rational pair disc**: `W^N`, `V^N` (degree `k` each) ⇒
`(x − c̄)^{Nk} ∣ Ā, B̄`. -/
theorem pair_spec_input (hp2 : p ≠ 2) {A B W V : ℤ_[p][X]} {c : ℤ_[p]} {Y h h' : PowerSeries ℤ_[p]}
    (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {N k : ℕ}
    (hWk : W.natDegree = k) (hVk : V.natDegree = k)
    (hG : Risch.Jac.Padic.sh c A + Risch.Jac.Padic.sh c B * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hG' : Risch.Jac.Padic.sh c A - Risch.Jac.Padic.sh c B * Y = ((V ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h') :
    (X - C (red c)) ^ (N * k) ∣ A.map red ∧ (X - C (red c)) ^ (N * k) ∣ B.map red := by
  have hYr : PowerSeries.constantCoeff (PowerSeries.map red Y) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    intro h0; have := hY0.map red; rw [h0] at this; exact not_isUnit_zero this
  have key : ∀ {Z : ℤ_[p][X]} {g : PowerSeries ℤ_[p]}, Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) →
      Z.natDegree = k → ∀ G, G = ((Z ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * g →
      PowerSeries.X ^ (N * k) ∣ PowerSeries.map red G := by
    intro Z g hZ hZk G hG
    refine ⟨PowerSeries.map red g, ?_⟩
    rw [hG, map_mul, ← Polynomial.polynomial_map_coe, Polynomial.map_pow, map_red_dist hZ, hZk,
      ← pow_mul, mul_comm k N, Polynomial.coe_pow, Polynomial.coe_X]
  have h1 := key hW hWk _ hG
  have h2 := key hV hVk _ hG'
  rw [map_add, map_mul, map_red_sh, map_red_sh] at h1
  rw [map_sub, map_mul, map_red_sh, map_red_sh] at h2
  exact dvd_of_pair (two_ne_zero_zmod hp2) hYr h1 h2

lemma map_aeval_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : PowerSeries R) (A : R[X]) :
    PowerSeries.map φ (aeval x A) = aeval (PowerSeries.map φ x) (A.map φ) := by
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, map_mul, map_pow]
    congr 1
    show PowerSeries.map φ (PowerSeries.C a) = PowerSeries.C (φ a)
    rw [PowerSeries.map_C]

/-- **Lemma S's input at a Weierstrass disc** (`x = r + s²U₀(s²)`, zeros `W^N`, `deg W = 2d′`):
`(x − r̄)^{N d′} ∣ Ā, B̄`. -/
theorem wdisc_spec_input (hp2 : p ≠ 2) {A B W : ℤ_[p][X]} {r : ℤ_[p]} {U0 h : PowerSeries ℤ_[p]}
    (hU0 : IsUnit (PowerSeries.constantCoeff U0))
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {N d' : ℕ} (hWd : W.natDegree = 2 * d')
    (hG : aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U0)) A +
      PowerSeries.X * aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U0)) B =
        ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h) :
    (X - C (red r)) ^ (N * d') ∣ A.map red ∧ (X - C (red r)) ^ (N * d') ∣ B.map red := by
  have hUr : PowerSeries.constantCoeff (PowerSeries.map red U0) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    intro h0; have := hU0.map red; rw [h0] at this; exact not_isUnit_zero this
  have hdiv : PowerSeries.X ^ (2 * (N * d')) ∣ PowerSeries.map red
      (aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U0)) A +
        PowerSeries.X * aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U0)) B) := by
    refine ⟨PowerSeries.map red h, ?_⟩
    rw [hG, map_mul, ← Polynomial.polynomial_map_coe, Polynomial.map_pow, map_red_dist hW, hWd,
      ← pow_mul, Polynomial.coe_pow, Polynomial.coe_X]
    ring_nf
  rw [map_add, map_mul, PowerSeries.map_X, map_aeval_ps, map_aeval_ps, PowerSeries.map_expand,
    map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X] at hdiv
  exact dvd_of_wexp (two_ne_zero_zmod hp2) hUr hdiv

end Risch.JacK
