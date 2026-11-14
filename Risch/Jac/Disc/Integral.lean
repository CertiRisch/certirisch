import Risch.Jac.Disc.Bridge
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Integral models over `ℤ_p` (ADR 0023 J5g–J5h)

* `exists_ratInt`: a `p`-integral rational is in `ℤ_p`, and `toZMod` reduces it as `num·den⁻¹`;
* `exists_lift_poly`: a polynomial over `ℚ_p` with integral coefficients comes from `ℤ_p[X]`;
* `exists_primitive`: two polynomials over `ℚ_p`, not both `0`, scaled by one `c ≠ 0` to `ℤ_p[X]`,
  not both `0` mod `p` (primitive).
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ι" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

lemma coe_injective : Function.Injective ι := Subtype.val_injective

/-- A `p`-integral rational in `ℤ_p`. -/
lemma exists_ratInt {q : ℚ} (hq : ¬ p ∣ q.den) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ red z = (q.num : ZMod p) * ((q.den : ℕ) : ZMod p)⁻¹ := by
  have hmem : (q : ℚ_[p]) ∈ PadicInt.subring p := Padic.norm_rat_le_one hq
  let z : ℤ_[p] := ⟨q, hmem⟩
  have hz : (z : ℚ_[p]) = q := rfl
  refine ⟨z, hz, ?_⟩
  have hden : ((q.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hq
  have hmul : z * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply coe_injective
    simp only [map_mul, map_natCast, map_intCast]
    show (z : ℚ_[p]) * _ = _
    rw [hz, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
  have := congrArg red hmul
  rw [map_mul, map_natCast, map_intCast] at this
  rw [← this, mul_assoc, mul_inv_cancel₀ hden, mul_one]

/-- A polynomial over `ℚ_p` with integral coefficients comes from `ℤ_p[X]`. -/
lemma exists_lift_poly {P : ℚ_[p][X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) :
    ∃ Pz : ℤ_[p][X], Pz.map ι = P := by
  have : P ∈ lifts ι := (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, h n⟩, rfl⟩
  obtain ⟨Pz, hPz⟩ := this
  exact ⟨Pz, by rw [← coe_mapRingHom]; exact hPz⟩

/-- **Primitive scaling.** -/
lemma exists_primitive (Ap Bp : ℚ_[p][X]) (h : Ap ≠ 0 ∨ Bp ≠ 0) :
    ∃ (c : ℚ_[p]) (A B : ℤ_[p][X]), c ≠ 0 ∧ A.map ι = C c * Ap ∧ B.map ι = C c * Bp ∧
      (A.map red ≠ 0 ∨ B.map red ≠ 0) := by
  classical
  set S : Finset ℚ_[p] := Ap.support.image Ap.coeff ∪ Bp.support.image Bp.coeff
  have hS : S.Nonempty := by
    rcases h with h | h
    · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 h
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
    · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 h
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  obtain ⟨z₀, hz₀S, hmax⟩ := Finset.exists_max_image S norm hS
  have hz₀ : z₀ ≠ 0 := by
    rcases Finset.mem_union.1 hz₀S with h | h <;>
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact Polynomial.mem_support_iff.1 hi
  have hz₀n : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
  have hbound : ∀ (Q : ℚ_[p][X]), (∀ i, Q.coeff i ≠ 0 → Q.coeff i ∈ S) →
      ∀ i, ‖(C z₀⁻¹ * Q).coeff i‖ ≤ 1 := by
    intro Q hQ i
    rw [coeff_C_mul, norm_mul, norm_inv]
    by_cases h0 : Q.coeff i = 0
    · rw [h0, norm_zero, mul_zero]; exact zero_le_one
    · rw [inv_mul_le_iff₀ hz₀n, mul_one]; exact hmax _ (hQ i h0)
  obtain ⟨A, hA⟩ := exists_lift_poly (hbound Ap fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.2 hi)))
  obtain ⟨B, hB⟩ := exists_lift_poly (hbound Bp fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.2 hi)))
  refine ⟨z₀⁻¹, A, B, inv_ne_zero hz₀, hA, hB, ?_⟩
  have hone : ∀ (Q : ℚ_[p][X]) (Qz : ℤ_[p][X]), Qz.map ι = C z₀⁻¹ * Q → ∀ i, Q.coeff i = z₀ →
      Qz.map red ≠ 0 := by
    intro Q Qz hQz i hi h0
    have h1 := congrArg (fun P => P.coeff i) hQz
    simp only [coeff_map, coeff_C_mul, hi, inv_mul_cancel₀ hz₀] at h1
    have h2 : Qz.coeff i = 1 := coe_injective (by rw [h1, map_one])
    have := congrArg (fun P => P.coeff i) h0
    simp only [coeff_map, h2, map_one, coeff_zero] at this
    exact one_ne_zero this
  rcases Finset.mem_union.1 hz₀S with h | h
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact Or.inl (hone Ap A hA i hi)
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact Or.inr (hone Bp B hB i hi)

end Risch.Jac.Padic
