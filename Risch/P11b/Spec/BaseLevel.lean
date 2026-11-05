import Risch.P11b.Spec.PrimLevel

/-!
# P11b: the base level `ℚ(x)` (`baseParamW`, S1's base case)

* `degBound_base`: ParamRdeBoundDegreeBase (p.228) for `a·p′ + b·p = c` over any field of
  characteristic `0` (the model's constants `C`, not only `ℚ` as P9's `boundBase_param_sound`).
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- **ParamRdeBoundDegreeBase (p.228)** over a field of characteristic `0`: with `s = −lc b/lc a`,
`deg p ≤ max(n₀, s, dc − deg b)` when `deg b = deg a − 1` and `s ∈ ℕ`, else `n₀`, where
`n₀ = max(0, dc − max(deg b, deg a − 1))`. -/
theorem degBound_base {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b c p : F[X]) (ha : a ≠ 0) (dc : ℕ)
    (hc : c.natDegree ≤ dc) (hp : a * derivative p + b * p = c) (B : ℤ)
    (hB0 : max 0 ((dc : ℤ) - max (if b = 0 then -1 else (b.natDegree : ℤ))
      ((a.natDegree : ℤ) - 1)) ≤ B)
    (hBs : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ((dc : ℤ) - b.natDegree ≤ B) ∧ ∀ N : ℕ, ((N : F) = -(b.leadingCoeff / a.leadingCoeff)) →
        (N : ℤ) ≤ B) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ B := by
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  set N := p.natDegree
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]; push_cast; exact le_trans (le_max_left _ _) hB0
  -- the coefficient of `a·p′` at `deg a + N − 1`
  have hder : (derivative p).natDegree = N - 1 ∧ (derivative p).leadingCoeff = N * p.leadingCoeff := by
    have hd : (derivative p).coeff (N - 1) = p.leadingCoeff * N := by
      have e : ((N - 1 : ℕ) : F) + 1 = N := by
        rw [← Nat.cast_succ]; congr 1; omega
      rw [coeff_derivative, e, Nat.sub_add_cancel hNpos]; rfl
    have hne : (derivative p).coeff (N - 1) ≠ 0 := by
      rw [hd]; exact mul_ne_zero hlp (by exact_mod_cast hNpos.ne')
    have hdeg : (derivative p).natDegree = N - 1 :=
      le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero hne)
    refine ⟨hdeg, ?_⟩
    rw [leadingCoeff, hdeg, hd, mul_comm]
  have hadp : (a * derivative p).coeff (a.natDegree + (N - 1)) = a.leadingCoeff * (N * p.leadingCoeff) := by
    rw [← hder.1, natDegree_add_coeff_mul, ← hder.2]; rfl
  have key : ∀ M : ℕ, c.coeff M ≠ 0 → (M : ℤ) ≤ dc := fun M h =>
    by exact_mod_cast (le_natDegree_of_ne_zero h).trans hc
  by_cases hb : b = 0
  · subst hb
    have hc' : c.coeff (a.natDegree + (N - 1)) ≠ 0 := by
      rw [← hp, zero_mul, add_zero, hadp]
      exact mul_ne_zero hla (mul_ne_zero (by exact_mod_cast hNpos.ne') hlp)
    have := key _ hc'
    have h0 : ((dc : ℤ) - max (-1) ((a.natDegree : ℤ) - 1)) ≤ B := by
      rw [if_pos rfl] at hB0; exact le_trans (le_max_right _ _) hB0
    push_cast at this; omega
  have hbp : (b * p).coeff (b.natDegree + N) = b.leadingCoeff * p.leadingCoeff :=
    natDegree_add_coeff_mul b p
  have hlb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  rw [if_neg hb] at hB0
  rcases lt_trichotomy (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1) with hlt | heq | hgt
  · have hc' : c.coeff (a.natDegree + (N - 1)) ≠ 0 := by
      rw [← hp, coeff_add, hadp, coeff_eq_zero_of_natDegree_lt (p := b * p)
        ((natDegree_mul_le).trans_lt (by omega)), add_zero]
      exact mul_ne_zero hla (mul_ne_zero (by exact_mod_cast hNpos.ne') hlp)
    have := key _ hc'
    have h0 := le_trans (le_max_right _ _) hB0
    push_cast at this; omega
  · obtain ⟨h1, h2⟩ := hBs hb heq
    by_cases h0 : a.leadingCoeff * (N * p.leadingCoeff) + b.leadingCoeff * p.leadingCoeff = 0
    · have hs : ((N : ℕ) : F) = -(b.leadingCoeff / a.leadingCoeff) := by
        field_simp
        have : (a.leadingCoeff * N + b.leadingCoeff) * p.leadingCoeff = 0 := by
          linear_combination h0
        rcases mul_eq_zero.mp this with h | h
        · linear_combination h
        · exact absurd h hlp
      exact h2 N hs
    · have hc' : c.coeff (b.natDegree + N) ≠ 0 := by
        have e : b.natDegree + N = a.natDegree + (N - 1) := by omega
        rw [← hp, coeff_add, e, hadp, ← e, hbp]
        exact h0
      have := key _ hc'
      push_cast at this; omega
  · have hc' : c.coeff (b.natDegree + N) ≠ 0 := by
      rw [← hp, coeff_add, hbp, coeff_eq_zero_of_natDegree_lt (p := a * derivative p)
        ((natDegree_mul_le).trans_lt (by rw [hder.1]; omega)), zero_add]
      exact mul_ne_zero hlb hlp
    have := key _ hc'
    have h0 := le_trans (le_max_right _ _) hB0
    push_cast at this; omega

end Risch.P11b
