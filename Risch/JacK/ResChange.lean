import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Risch.Lint.DroppedHyp

/-!
# ADR 0027 K2/K3: residues are invariant under `t = S(w)`, `S = w·U` (characteristic 0)

At a Weierstrass disc (and at `∞`, a Weierstrass disc of the reversed model) the disc parameter `w`
and the `x`-line parameter `t = x − r` are related by `t = S(w) = w·U(w)`, `U(0) ≠ 0`. The residue of
`N(t) dt / tᵐ` at `0` is `coeff_{m−1} N`; in `w` it is `coeff_{m−1}(N(S)·S′·U^{−m})` (`S^m = wᵐUᵐ`).
`res_change` says they agree, for polynomial `N`: by linearity it suffices to take `N = tᵏ`, and for
`k ≤ m − 1` with `a = m − k`, `U^{−a}·S′ = h − X·h′/(a − 1)`, `h = U^{1−a}` (`a ≥ 2`), whose
coefficient `a − 1` vanishes.
-/

namespace Risch.JacK

open PowerSeries

variable {k : Type*} [Field k] [CharZero k]

local notation "dd" => PowerSeries.derivative (R := k)

omit [CharZero k] in
lemma inv_mul_self' {U : PowerSeries k} (hU : constantCoeff U ≠ 0) : U⁻¹ * U = 1 :=
  PowerSeries.inv_mul_cancel U hU

omit [CharZero k] in
lemma dd_inv {U : PowerSeries k} (hU : constantCoeff U ≠ 0) :
    dd U⁻¹ = -(U⁻¹ ^ 2 * dd U) := by
  have h := congrArg dd (inv_mul_self' hU)
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  calc dd U⁻¹ = (U⁻¹ * U) * dd U⁻¹ := by rw [inv_mul_self' hU, one_mul]
    _ = -(U⁻¹ ^ 2 * dd U) + U⁻¹ * (U⁻¹ * dd U + U * dd U⁻¹) := by ring
    _ = -(U⁻¹ ^ 2 * dd U) := by rw [h, mul_zero, add_zero]

/-- The key case `N = tⁿ`. -/
lemma res_change_pow {U : PowerSeries k} (hU : constantCoeff U ≠ 0) (n m : ℕ) (hm : 1 ≤ m) :
    coeff (m - 1) ((X * U) ^ n * dd (X * U) * U⁻¹ ^ m) = if n = m - 1 then 1 else 0 := by
  set V := U⁻¹ with hV
  have hVU : V * U = 1 := inv_mul_self' hU
  rcases lt_or_ge (m - 1) n with hlt | hle
  · -- `Xⁿ` kills the coefficient
    rw [if_neg (by omega), mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  · -- `a = m − n ≥ 1`
    obtain ⟨a, ha⟩ : ∃ a, m = n + a + 1 := ⟨m - n - 1, by omega⟩
    have hsplit : (X * U) ^ n * dd (X * U) * V ^ m = X ^ n * (V ^ (a + 1) * (U + X * dd U)) := by
      have hdd : dd (X * U) = U + X * dd U := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X]; ring
      rw [hdd, ha, mul_pow]
      calc X ^ n * U ^ n * (U + X * dd U) * V ^ (n + a + 1)
          = X ^ n * ((V * U) ^ n * (V ^ (a + 1) * (U + X * dd U))) := by ring
        _ = _ := by rw [hVU, one_pow, one_mul]
    rw [hsplit, coeff_X_pow_mul', if_pos (by omega), show m - 1 - n = a by omega]
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      rw [if_pos (by omega), coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_mul,
        constantCoeff_X, zero_mul, add_zero, pow_one, ← map_mul, hVU, map_one]
    · rw [if_neg (by omega)]
      -- `V^{a+1}·U = h`, `V^{a+1}·U′ = −h′/a` with `h = Vᵃ`
      set h := V ^ a
      have hh1 : V ^ (a + 1) * U = h := by rw [pow_succ, mul_assoc, hVU, mul_one]
      have hdh : dd h = C (a : k) * (V ^ (a + 1) * -(dd U)) := by
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [Derivation.leibniz_pow, dd_inv hU, ← hV, Nat.add_sub_cancel, nsmul_eq_mul,
          smul_eq_mul, ← map_natCast (C (R := k))]
        ring
      have ha0 : (a : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hG : V ^ (a + 1) * (U + X * dd U) = h - C (a : k)⁻¹ * (X * dd h) := by
        rw [hdh]
        have : C (a : k)⁻¹ * C (a : k) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
        calc V ^ (a + 1) * (U + X * dd U) = V ^ (a + 1) * U + X * (V ^ (a + 1) * dd U) := by ring
          _ = h - (C (a : k)⁻¹ * C (a : k)) * (X * (V ^ (a + 1) * -(dd U))) := by
              rw [hh1, this]; ring
          _ = _ := by ring
      rw [hG, map_sub, coeff_C_mul, show a = (a - 1) + 1 by omega, coeff_succ_X_mul,
        coeff_derivative]
      push_cast [Nat.sub_add_cancel hpos]
      field_simp
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      ring

end Risch.JacK

namespace Risch.JacK

open PowerSeries

variable {k : Type*} [Field k] [CharZero k]

local notation "dd" => PowerSeries.derivative (R := k)

/-- **Residues under `t = w·U`** (for a polynomial numerator `N`). -/
theorem res_change {U : PowerSeries k} (hU : constantCoeff U ≠ 0) (N : Polynomial k) (m : ℕ)
    (hm : 1 ≤ m) :
    coeff (m - 1) (Polynomial.aeval (X * U) N * dd (X * U) * U⁻¹ ^ m) = N.coeff (m - 1) := by
  induction N using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, add_mul, add_mul, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, mul_assoc, mul_assoc, coeff_C_mul, ← mul_assoc, res_change_pow hU n m hm,
      Polynomial.coeff_monomial]
    split_ifs <;> simp_all

end Risch.JacK

