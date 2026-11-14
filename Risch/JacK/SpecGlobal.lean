import Risch.Jac.Disc.Spec

/-!
# ADR 0027 T8, Step 2 (Lemma S), the global algebra (stage K3)

Over a field: if `Π` divides `Ā` and `B̄`, and the norm `Ā² − B̄²f̄` is `γ·Π²` with `deg f̄` odd,
then `B̄ = 0` and `Ā = a·Π` with `a ≠ 0` (when `Ā, B̄` are not both `0`). With `Π` the product
of the per-disc factors `∏(x − c)^{N k_c} ∏(x − r)^{N d_r/2}` (each disc's divisibility from its
branches, pair or Weierstrass), this is Lemma S's conclusion `φ̄′ = a`: the reduction of
`φ′ = (A + B·y)/Π̃` is constant. It generalizes the library's `spec_field_multi` (one branch per
disc) to the full disc pattern; the disc at `∞` needs no divisibility (the norm's degree).
-/

open Polynomial

namespace Risch.JacK

variable {k : Type*} [Field k]

/-- **Lemma S, the global algebra.** -/
theorem spec_global {A B f Pi : k[X]} {γ : k} (hf : Odd f.natDegree) (hPi : Pi ≠ 0)
    (hA : Pi ∣ A) (hB : Pi ∣ B) (hnorm : A ^ 2 - B ^ 2 * f = C γ * Pi ^ 2)
    (hAB : A ≠ 0 ∨ B ≠ 0) : B = 0 ∧ ∃ a : k, a ≠ 0 ∧ A = C a * Pi := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  have hc : A' ^ 2 - B' ^ 2 * f = C γ := by
    have h2 : Pi ^ 2 ≠ 0 := pow_ne_zero 2 hPi
    refine mul_left_cancel₀ h2 ?_
    linear_combination hnorm
  have hB' : B' = 0 := Risch.Jac.Padic.parity hf (by rw [hc, natDegree_C])
  rw [hB', zero_pow two_ne_zero, zero_mul, sub_zero] at hc
  have hdeg : A'.natDegree = 0 := by
    have := congrArg natDegree hc
    rw [natDegree_pow, natDegree_C] at this; omega
  refine ⟨by rw [hB', mul_zero], A'.coeff 0, ?_, ?_⟩
  · intro h0
    have hA0 : A' = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]
    rcases hAB with h | h
    · exact h (by rw [hA0, mul_zero])
    · exact h (by rw [hB', mul_zero])
  · rw [mul_comm, ← eq_C_of_natDegree_eq_zero hdeg]

end Risch.JacK
