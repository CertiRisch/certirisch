import Risch.JacK.MumRing

/-!
# ADR 0027 K6 (F5): the multiplicity of a Mumford pair is `min(ord u, ord(y − v))`

Over a field `k` (`2 ≠ 0`), `y² = P` with `P` separable, a pair `(u, v)` with `u ∣ P − v²`
(`P − v² ≠ 0`) has at the point `(a, b)` the multiplicity `mpDivK u v a b` (`rootMultiplicity a u`
if `u(a) = 0` and `v(a) = b`, else `0`), and this is `min(ord u, ord(y − v))` in F1's orders
(`mu_eq`; ADR 0023's `mu_ord`, `mu_wei` at the Mumford level).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type*} [Field k]

open Classical in
/-- The divisor of a Mumford pair at a finite point. -/
noncomputable def mpDivK (u v : k[X]) (a b : k) : ℕ :=
  if u.eval a = 0 ∧ v.eval a = b then rootMultiplicity a u else 0

open Classical in
/-- At a root of a separable `P`: `mult_a(P − v²) = [v(a) = 0]`. -/
lemma mult_wei' {P v : k[X]} (hsep : P.Separable) {a : k} (ha : P.eval a = 0) (hPv : P - v ^ 2 ≠ 0) :
    rootMultiplicity a (P - v ^ 2) = if v.eval a = 0 then 1 else 0 := by
  split_ifs with hv
  · apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hd := (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hPv).1 hlt 1 le_rfl
      simp only [Function.iterate_one, IsRoot, derivative_sub, derivative_pow, eval_sub,
        eval_mul] at hd
      have := hsep.aeval_derivative_ne_zero (x := a) (by simpa [aeval_def] using ha)
      simp only [eval_C, show (2 : ℕ) - 1 = 1 from rfl, pow_one, hv, mul_zero,
        zero_mul, sub_zero] at hd
      exact this (by simpa [aeval_def] using hd)
    · rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hPv]
      simp [IsRoot, ha, hv]
  · rw [rootMultiplicity_eq_zero_iff]
    intro hr; exfalso
    simp [IsRoot, ha, hv] at hr

open Classical in
/-- **The multiplicity of a valid pair** at `(a, b)`. -/
theorem mu_eq (h2 : (2 : k) ≠ 0) {P u v : k[X]} (hsep : P.Separable) (hu : u ≠ 0)
    (hdv : u ∣ P - v ^ 2) (hPv : P - v ^ 2 ≠ 0) {a b : k} (hab : b ^ 2 = P.eval a) :
    (mpDivK u v a b : ℕ∞) = min (ordAt P u 0 a b) (ordAt P (-v) 1 a b) := by
  have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hPv hdv a
  by_cases hb : b = 0
  · subst hb
    have ha : P.eval a = 0 := by rw [← hab]; ring
    simp only [ordAt, ↓reduceIte, nrm, zero_pow two_ne_zero, zero_mul, sub_zero, one_pow, one_mul,
      neg_sq, sh_pow, PowerSeries.order_pow]
    rw [order_sh_eq u hu a, show v ^ 2 - P = -(P - v ^ 2) by ring, sh, Polynomial.neg_comp,
      Polynomial.coe_neg, PowerSeries.order_neg, ← sh, order_sh_eq _ hPv a, mult_wei' hsep ha hPv]
    rw [mult_wei' hsep ha hPv] at hle
    unfold mpDivK
    by_cases hu0 : u.eval a = 0
    · have h0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdv hu0
      rw [eval_sub, eval_pow, ha, zero_sub, neg_eq_zero] at h0
      have hv : v.eval a = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
      rw [if_pos hv] at hle
      have hge : 1 ≤ rootMultiplicity a u := by
        rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hu]; exact hu0
      have h1 : rootMultiplicity a u = 1 := le_antisymm hle hge
      rw [if_pos ⟨hu0, hv⟩, if_pos hv, h1]; norm_num
    · rw [if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]
      simp
  · have hs := br_spec h2 P hb hab
    set Y := br P a b
    simp only [ordAt, hb, ↓reduceIte, sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero,
      Polynomial.one_comp, Polynomial.coe_one, one_mul]
    rw [← sh, order_sh_eq u hu a]
    unfold mpDivK
    have hYv : PowerSeries.order ((-v).comp (X + C a) + Y : PowerSeries k) =
        if v.eval a = b then (rootMultiplicity a (P - v ^ 2) : ℕ∞) else 0 := by
      have he : ((-v).comp (X + C a) : PowerSeries k) + Y = Y - sh a v := by
        rw [Polynomial.neg_comp, Polynomial.coe_neg, sh]; ring
      rw [he]
      split_ifs with hv
      · have hprod : (Y - sh a v) * (Y + sh a v) = sh a (P - v ^ 2) := by
          rw [sh_sub, sh_pow, ← hs.1]; ring
        have hunit : IsUnit (Y + sh a v) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hs.2, sh,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
            coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hv]
          exact isUnit_iff_ne_zero.2 (by rw [← two_mul]; exact mul_ne_zero h2 hb)
        have := congrArg PowerSeries.order hprod
        rw [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hunit, add_zero,
          order_sh_eq _ hPv a] at this
        exact this
      · apply PowerSeries.order_zero_of_isUnit
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hs.2, sh,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
          coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
        exact isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hv))
    rw [hYv]
    by_cases hv : v.eval a = b
    · rw [if_pos hv]
      by_cases hu0 : u.eval a = 0
      · rw [if_pos ⟨hu0, hv⟩]; exact (min_eq_left (by exact_mod_cast hle)).symm
      · rw [if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]; simp
    · rw [if_neg hv, if_neg (fun h => hv h.2)]; simp

end Risch.JacK.Mum
