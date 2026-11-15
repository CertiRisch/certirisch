import Risch.JacK.MumChain

/-!
# ADR 0027 K6 (F8): the reduction homomorphism, Mumford-level pieces

* `ordAt_u_split`: for a valid pair, `ord(u) = mult(u, v) + mult(u, −v)` at every point
  (`div u(x) = X + ιX` at the finite points);
* (more to come: the normalized function `ψ = χ·u_X`, its specialization, the pattern of `X`.)
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

/-- **`div u = X + ιX`** at the finite points. -/
theorem ordAt_u_split {P u v : k[X]} (hu : u ≠ 0) (hdv : u ∣ P - v ^ 2) {a b : k}
    (hab : b ^ 2 = P.eval a) (h2 : (2 : k) ≠ 0) :
    ordAt P u 0 a b = mpDivK u v a b + mpDivK u (-v) a b := by
  classical
  have hvb : u.eval a = 0 → v.eval a ^ 2 = b ^ 2 := fun h0 => by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero hdv h0
    rw [eval_sub, eval_pow, sub_eq_zero] at this; rw [hab, this]
  unfold ordAt mpDivK
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, nrm, zero_pow two_ne_zero, zero_mul, sub_zero, order_sh_eq _ (pow_ne_zero 2 hu) a,
      pow_two, rootMultiplicity_mul (mul_ne_zero hu hu)]
    by_cases hu0 : u.eval a = 0
    · have hv0 : v.eval a = 0 := by
        have := hvb hu0; rw [zero_pow two_ne_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [if_pos ⟨hu0, hv0⟩, if_pos ⟨hu0, by rw [eval_neg, hv0, neg_zero]⟩]; push_cast; ring
    · rw [if_neg (fun h => hu0 h.1), if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]; simp
  · rw [if_neg hb]
    simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← sh, order_sh_eq u hu a]
    by_cases hu0 : u.eval a = 0
    · have hneq : -b ≠ b := fun h => hb (by
        have h3 : (2 : k) * b = 0 := by linear_combination -h
        exact (mul_eq_zero.1 h3).resolve_left h2)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hvb hu0) with h | h
      · rw [if_pos ⟨hu0, h⟩, if_neg (fun h' => hneq (by rw [eval_neg, h] at h'; exact h'.2))]
        simp
      · rw [if_neg (fun h' => hneq (by rw [← h]; exact h'.2)),
          if_pos ⟨hu0, by rw [eval_neg, h, neg_neg]⟩]
        simp
    · rw [if_neg (fun h => hu0 h.1), if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]; simp

end Risch.JacK.Mum
