import Risch.JacK.Ell
import Risch.Jac.Disc.Kernel

/-!
# ADR 0027 K5 (Steps 5–6): the column coefficients, and the odd part at Weierstrass discs and `∞`

`cω ω n = ω_{n−1}` (`Fₙ = cₙ/n`), so a disc's term `Fₙ(Sₙ(W) − Sₙ(V))` is `cₙ ℓ(W,V)ₙ`
(`integ_mul_eq`), the form T6's `hΛ` takes. At a Weierstrass disc or `∞` (`ω` even, poles `s^{2e}`):
`Fₙ(Sₙ(W) − Sₙ(X^d)) = ½ cₙ ℓ(W, W⁻)ₙ` with `W⁻(s) = (−1)^{deg} W(−s)` (`term_odd`), the THEOREM-K
Step 5 normalization (`κ = ½`, only odd columns).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]

/-- The column coefficient `c_n = ω_{n−1}` (`F_n = c_n / n`). -/
noncomputable def cω (ω : PSQ) (n : ℕ) : ℚ_[p] := if n = 0 then 0 else PowerSeries.coeff (n - 1) ω

lemma norm_cω_le {ω : PSQ} (hω : Risch.Jac.Padic.Integral ω) (n : ℕ) : ‖cω ω n‖ ≤ 1 := by
  unfold cω; split_ifs
  · simp
  · exact hω _

/-- `Fₙ (Sₙ(W) − Sₙ(V)) = cₙ ℓₙ` for `F = ∫ω`. -/
lemma integ_mul_eq (ω : PSQ) (W V : Polynomial ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (Risch.Jac.Padic.integ ω) * (psumZ W n - psumZ V n) =
      cω ω n * PowerSeries.coeff n (ell W V) := by
  unfold cω ell
  rw [Risch.Jac.Padic.integ, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · have : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast h
    field_simp

end Risch.JacK

namespace Risch.JacK

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- `W⁻(s) = (−1)^{deg W} W(−s)`, whose roots are the negated roots of `W`. -/
noncomputable def negP {R : Type*} [CommRing R] (W : R[X]) : R[X] :=
  C ((-1) ^ W.natDegree) * W.comp (-X)

lemma negP_monic {R : Type*} [CommRing R] [IsDomain R] {W : R[X]} (hW : W.Monic) :
    (negP W).Monic := by
  have hlc : (W.comp (-X)).leadingCoeff = (-1) ^ W.natDegree := by
    rw [comp_neg_X_leadingCoeff_eq, hW.leadingCoeff, mul_one]
  have hne : (W.comp (-X)) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlc
    exact (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hlc.symm
  rw [negP, Monic, leadingCoeff_mul' (by rw [leadingCoeff_C, hlc, ← mul_pow]; simp), leadingCoeff_C,
    hlc, ← mul_pow, neg_one_mul, neg_neg, one_pow]

lemma negP_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S) {W : R[X]}
    (hW : W.Monic) : (negP W).map φ = negP (W.map φ) := by
  rw [negP, negP, Polynomial.map_mul, map_C, map_comp, Polynomial.map_neg, map_X, hW.natDegree_map,
    map_pow, map_neg, map_one]

lemma psR_negP {W : ℤ_[p][X]} (hW : W.Monic) (n : ℕ) :
    psR (negP W) n = (-1) ^ n * psR W n := by
  apply psi_injective
  rw [psR_map ψ (negP_monic hW), map_mul, map_pow, map_neg, map_one, psR_map ψ hW, negP_map ψ hW]
  have hWK : (W.map ψ).Monic := hW.map ψ
  rw [← rootPS_eq_psR (negP_monic hWK), ← rootPS_eq_psR hWK, rootPS, rootPS, negP,
    roots_C_mul _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), roots_comp_neg_X, Multiset.map_map,
    ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  show (-β) ^ n = (-1) ^ n * β ^ n
  rw [neg_pow]

lemma psumZ_negP {W : ℤ_[p][X]} (hW : W.Monic) (n : ℕ) :
    psumZ (negP W) n = (-1) ^ n * psumZ W n := by
  rw [psumZ, psumZ, ← psR, ← psR, psR_negP hW]; push_cast; ring

end Risch.JacK

namespace Risch.JacK

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma psumZ_X_pow (d : ℕ) {n : ℕ} (hn : n ≠ 0) : psumZ ((X : ℤ_[p][X]) ^ d) n = 0 := by
  have hm : ((X : ℤ_[p][X]) ^ d).Monic := monic_X_pow d
  have : psR ((X : ℤ_[p][X]) ^ d) n = 0 := by
    apply psi_injective
    rw [psR_map ψ hm, map_zero, Polynomial.map_pow, map_X, ← rootPS_eq_psR (monic_X_pow d), rootPS,
      roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, zero_pow hn, Multiset.sum_nsmul,
      Multiset.sum_singleton, smul_zero]
  rw [psumZ, ← psR, this, PadicInt.coe_zero]

/-- **The odd part at a Weierstrass disc or `∞`** (`ω` even, so `F` odd): the disc's term
`Fₙ (Sₙ(W) − Sₙ(X^d))` is `½ cₙ ℓ(W, W⁻)ₙ`. -/
lemma term_odd {ω : PowerSeries ℚ_[p]} (hω : ∀ m, Odd m → PowerSeries.coeff m ω = 0)
    {W : ℤ_[p][X]} (hW : W.Monic) (d n : ℕ) :
    PowerSeries.coeff n (Risch.Jac.Padic.integ ω) * (psumZ W n - psumZ ((X : ℤ_[p][X]) ^ d) n) =
      (2 : ℚ_[p])⁻¹ * (cω ω n * PowerSeries.coeff n (ell W (negP W))) := by
  rw [← integ_mul_eq, psumZ_negP hW]
  rcases Nat.even_or_odd n with he | ho
  · have hF : PowerSeries.coeff n (Risch.Jac.Padic.integ ω) = 0 := by
      rw [Risch.Jac.Padic.integ, PowerSeries.coeff_mk]
      split_ifs with h0
      · rfl
      · rw [hω (n - 1) (by obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩), zero_div]
    rw [hF]; ring
  · have hn : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero ho)
    have h2 : (2 : ℚ_[p]) ≠ 0 := by
      have : ((2 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
      exact_mod_cast this
    rw [psumZ_X_pow d hn, ho.neg_one_pow]
    field_simp
    ring

lemma coeff_comp_neg_X {R : Type*} [CommRing R] (W : R[X]) (i : ℕ) :
    (W.comp (-X)).coeff i = (-1) ^ i * W.coeff i := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, hP, hQ, coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow, ← mul_assoc,
      show ((-1 : R[X]) ^ n) = C ((-1) ^ n) by simp, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

lemma coeff_negP {R : Type*} [CommRing R] (W : R[X]) (i : ℕ) :
    (negP W).coeff i = (-1) ^ W.natDegree * (-1) ^ i * W.coeff i := by
  rw [negP, coeff_C_mul, coeff_comp_neg_X, mul_assoc]

lemma natDegree_negP {R : Type*} [CommRing R] [IsDomain R] (W : R[X]) :
    (negP W).natDegree = W.natDegree := by
  rw [negP, natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), natDegree_comp,
    natDegree_neg, natDegree_X, mul_one]

lemma dist_negP {W : ℤ_[p][X]} (hW : Risch.Jac.Padic.Dist W) : Risch.Jac.Padic.Dist (negP W) := by
  refine ⟨negP_monic hW.1, ?_⟩
  have h2 := hW.2
  rw [Ideal.mem_map_C_iff] at h2 ⊢
  intro n
  rw [natDegree_negP, coeff_sub, coeff_X_pow, coeff_negP]
  have hn := h2 n
  rw [coeff_sub, coeff_X_pow] at hn
  split_ifs at hn ⊢ with h
  · subst h
    rw [hW.1.coeff_natDegree, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      sub_self]; exact Ideal.zero_mem _
  · rw [sub_zero] at hn ⊢
    exact Ideal.mul_mem_left _ _ hn

lemma coeff_revPS_negP (W : ℤ_[p][X]) (n : ℕ) :
    PowerSeries.coeff n (revPS (negP W)) = (-1) ^ n * PowerSeries.coeff n (revPS W) := by
  rw [revPS, revPS, Risch.Jac.Padic.coeff_ps, Risch.Jac.Padic.coeff_ps, coeff_reverse, coeff_reverse,
    natDegree_negP, coeff_negP]
  by_cases hn : n ≤ W.natDegree
  · rw [revAt_le hn]
    have : (-1 : ℤ_[p]) ^ W.natDegree * (-1) ^ (W.natDegree - n) = (-1) ^ n := by
      rw [← pow_add, show W.natDegree + (W.natDegree - n) = 2 * (W.natDegree - n) + n by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [this]; push_cast; ring
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- The difference `W* − (W⁻)*` vanishes at even degrees. -/
lemma coeff_revPS_sub_negP_even (W : ℤ_[p][X]) {n : ℕ} (hn : Even n) :
    PowerSeries.coeff n (revPS W - revPS (negP W)) = 0 := by
  rw [map_sub, coeff_revPS_negP, hn.neg_one_pow, one_mul, sub_self]

end Risch.JacK

namespace Risch.JacK

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- **T3 over any commutative ring**: `W* · Σ_{n ≥ 1} Sₙ(W) zⁿ = −z (W*)′` for monic `W`. -/
theorem psum_gen_ring {W : R[X]} (hW : W.Monic) :
    (W.reverse : PowerSeries R) * PowerSeries.mk (fun n => if n = 0 then 0 else psR W n) =
      -(PowerSeries.X * PowerSeries.derivative (W.reverse : PowerSeries R)) := by
  by_cases hk : W.natDegree = 0
  · have h1 : W = 1 := eq_one_of_monic_natDegree_zero hW hk
    subst h1
    have h0 : ∀ n, psR (1 : R[X]) n = 0 := fun n => by simp [psR, Risch.Jac.Padic.resP_one_left]
    rw [show (1 : R[X]).reverse = 1 by rw [← C_1, reverse_C, C_1], Polynomial.coe_one,
      Derivation.map_one_eq_zero, mul_zero, neg_zero, one_mul]
    ext n
    simp [h0]
  have hk1 : 1 ≤ W.natDegree := by omega
  ext i
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_neg]
  have hrhs : PowerSeries.coeff i (PowerSeries.X * PowerSeries.derivative (W.reverse : PowerSeries R)) =
      (i : R) * W.reverse.coeff i := by
    rcases i with _ | i
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Polynomial.coeff_coe]
      push_cast; ring
  rw [hrhs, ← newton hW hk1 i]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Prod.swap_prod_mk, Polynomial.coeff_coe, PowerSeries.coeff_mk]

end Risch.JacK
