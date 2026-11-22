import Risch.TanP.Defs

/-!
# ADR 0053 T1: `TrigFns`'s derived laws (TP-S0a–c)

Proof helpers, no new meaning: `S 0 = 0`, `C 0 = 1`, parity (TP-S0a); `cos`'s derivative law
(TP-S0c, review L-2: derived in characteristic `0`); the half-angle forms (TP-S0b).
-/

namespace Risch.TanP

open scoped Differential

universe u

section TrigLaws

variable {L : Type u} [Field L] [Differential L] [CharZero L] (T : TrigFns L)

omit [CharZero L] in
/-- `(y ^ 2)′ = 2 * y * y′`. -/
private theorem deriv_sq (y : L) : (y ^ 2)′ = 2 * y * y′ := by
  simp only [pow_two, Derivation.leibniz, smul_eq_mul]; ring

/-- **TP-S0a.** `S 0 = 0`, `C 0 = 1`, parity. -/
theorem TrigFns.zero_neg (a : L) (ha : a ∈ T.A) :
    T.S 0 = 0 ∧ T.C 0 = 1 ∧ T.S (-a) = -T.S a ∧ T.C (-a) = T.C a := by
  have h0 : (0 : L) ∈ T.A := T.A.zero_mem
  have hS := T.S_add 0 h0 0 h0
  have hC := T.C_add 0 h0 0 h0
  have hP := T.pyth 0 h0
  simp only [add_zero] at hS hC
  have hS0 : T.S 0 = 0 := by
    by_contra hne
    have hc : T.C 0 = 1 / 2 := by
      have : T.S 0 * (2 * T.C 0 - 1) = 0 := by linear_combination -hS
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hne
      · linear_combination h / 2
    rw [hc] at hC hP
    have : (1 : L) = 0 := by linear_combination hC - hP
    exact one_ne_zero this
  have hC0 : T.C 0 = 1 := by
    rw [hS0] at hC hP
    have h1 : T.C 0 * (T.C 0 - 1) = 0 := by linear_combination -hC
    rcases mul_eq_zero.mp h1 with h | h
    · rw [h] at hP; norm_num at hP
    · linear_combination h
  have hna : -a ∈ T.A := T.A.neg_mem ha
  have E1 := T.S_add a ha (-a) hna
  have E2 := T.C_add a ha (-a) hna
  have P := T.pyth a ha
  rw [add_neg_cancel, hS0] at E1
  rw [add_neg_cancel, hC0] at E2
  refine ⟨hS0, hC0, ?_, ?_⟩
  · linear_combination -(T.C a) * E1 + (T.S a) * E2 - (T.S (-a)) * P
  · linear_combination -(T.S a) * E1 - (T.C a) * E2 - (T.C (-a)) * P

/-- **TP-S0c. `cos`'s derivative law** (review L-2). -/
theorem TrigFns.deriv_C (a : L) (ha : a ∈ T.A) : (T.C a)′ = -(a′ * T.S a) := by
  have hP := congrArg (fun y : L => y′) (T.pyth a ha)
  simp only [map_add, deriv_sq, Derivation.map_one_eq_zero, T.deriv_S a ha] at hP
  -- `2·C·(C′ + a′·S) = 0`
  have hm : T.C a * ((T.C a)′ + a′ * T.S a) = 0 := by linear_combination hP / 2
  rcases mul_eq_zero.mp hm with hc | hc
  · -- `C a = 0`: then `a′ = 0`
    have h2 : a + a ∈ T.A := T.A.add_mem ha ha
    have hS2 : T.S (a + a) = 0 := by rw [T.S_add a ha a ha, hc]; ring
    have hC2 : T.C (a + a) = -1 := by
      have := T.pyth a ha
      rw [T.C_add a ha a ha, hc]; rw [hc] at this; linear_combination -this
    have hd := T.deriv_S (a + a) h2
    rw [hS2, hC2, map_zero, map_add] at hd
    have ha' : a′ = 0 := by linear_combination hd / 2
    rw [hc, map_zero, ha']; ring
  · linear_combination hc

/-- **TP-S0b. The half-angle form.** -/
theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) (ha' : a′ ≠ 0) :
    1 + T.C a ≠ 0 ∧
      (let t := T.S a / (1 + T.C a)
       1 + t ^ 2 ≠ 0 ∧ T.S a = 2 * t / (1 + t ^ 2) ∧ T.C a = (1 - t ^ 2) / (1 + t ^ 2) ∧
         t′ = a′ * (1 + t ^ 2) / 2) := by
  have P := T.pyth a ha
  have hd : 1 + T.C a ≠ 0 := by
    intro h
    have hc : T.C a = -1 := by linear_combination h
    have hs : T.S a = 0 := by
      rw [hc] at P; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination P)
    have hD := T.deriv_S a ha
    rw [hs, hc, map_zero] at hD
    exact ha' (by linear_combination hD)
  refine ⟨hd, ?_⟩
  intro t
  have ht2 : 1 + t ^ 2 = 2 / (1 + T.C a) := by
    simp only [t]; field_simp; linear_combination P
  have h2 : (2 : L) / (1 + T.C a) ≠ 0 := div_ne_zero two_ne_zero hd
  refine ⟨ht2 ▸ h2, ?_, ?_, ?_⟩
  · rw [ht2]; simp only [t]; field_simp
  · rw [ht2]; simp only [t]; field_simp; linear_combination P
  · rw [ht2]
    simp only [t]
    rw [Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero, T.deriv_S a ha,
      T.deriv_C a ha]
    simp only [smul_eq_mul]
    field_simp
    linear_combination a′ * P

end TrigLaws

end Risch.TanP
