import Risch.JacK.MumComposePt

/-!
# ADR 0027 K6 (F5): the divisor identity of one reduction step, at every point

For `(u, v)` valid and `(u′, v′)` its reduction (`P − v² = c·u·u′`, `u′ ∣ v′ + v`), the function
`(y + v)/u` has divisor `div(u′, v′) − div(u, v)` at the finite points:
`ord(y + v) + mpDivK u v = ord(u) + mpDivK u′ v′` (`reduce_pt`; ADR 0023's V2 at the Mumford level).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

lemma sh_const (a : k) (A : k[X]) : PowerSeries.constantCoeff (sh a A) = A.eval a := by
  rw [sh, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

/-- **One reduction step, at a point.** -/
theorem reduce_pt (h2 : (2 : k) ≠ 0) {P u v u' v' : k[X]} (hsep : P.Separable)
    (hPodd : Odd P.natDegree) {c : k} (hc : c ≠ 0) (hfac : P - v ^ 2 = C c * u * u')
    (hdvd : u' ∣ v' + v) (hu : u ≠ 0) (hu' : u' ≠ 0) (hd' : u' ∣ P - v' ^ 2)
    {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P v 1 a b + mpDivK u v a b = ordAt P u 0 a b + mpDivK u' v' a b := by
  classical
  have hd : u ∣ P - v ^ 2 := ⟨C c * u', by rw [hfac]; ring⟩
  have hPv := odd_ne_sq (v := v) hPodd
  have hPv' := odd_ne_sq (v := v') hPodd
  rw [mu_eq h2 hsep hu hd hPv hab, mu_eq h2 hsep hu' hd' hPv' hab]
  -- `ord(u) = 2·mult` or `mult`
  have hrm : ∀ {w : k[X]}, w ≠ 0 → ordAt P w 0 a b = if b = 0 then
      ((2 * rootMultiplicity a w : ℕ) : ℕ∞) else (rootMultiplicity a w : ℕ∞) := by
    intro w hw
    unfold ordAt
    split_ifs
    · rw [nrm, zero_pow two_ne_zero, zero_mul, sub_zero, order_sh_eq _ (pow_ne_zero 2 hw) a,
        pow_two, rootMultiplicity_mul (mul_ne_zero hw hw), two_mul]
    · simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
      rw [← sh, order_sh_eq w hw a]
  have hfa : P.eval a - v.eval a ^ 2 = c * u.eval a * u'.eval a := by
    have := congrArg (eval a) hfac; simpa using this
  by_cases hb : b = 0
  · subst hb
    have ha : P.eval a = 0 := by rw [← hab]; ring
    -- at a Weierstrass point
    have hy : ∀ w : k[X], ordAt P w 1 a 0 = if w.eval a = 0 then 1 else 0 := fun w => by
      simp only [ordAt, ↓reduceIte, nrm, one_pow, one_mul]
      rw [show w ^ 2 - P = -(P - w ^ 2) by ring, sh, Polynomial.neg_comp, Polynomial.coe_neg,
        PowerSeries.order_neg, ← sh, order_sh_eq _ (odd_ne_sq hPodd) a, mult_wei' hsep ha
        (odd_ne_sq hPodd)]
      split_ifs <;> simp
    have hyn : ordAt P (-v) 1 a 0 = ordAt P v 1 a 0 := by
      rw [hy, hy, eval_neg, neg_eq_zero]
    rw [hyn, hy, hy, hrm hu, hrm hu', if_pos rfl, if_pos rfl]
    have hCu : C c * u ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) hu
    have hsum : rootMultiplicity a u + rootMultiplicity a u' = if v.eval a = 0 then 1 else 0 := by
      rw [← mult_wei' hsep ha hPv, hfac, rootMultiplicity_mul (by rw [← hfac]; exact hPv),
        rootMultiplicity_mul hCu, rootMultiplicity_C, zero_add]
    have hv'a : u'.eval a = 0 → v'.eval a = -v.eval a := fun h0 => by
      have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
      rw [eval_add] at this; linear_combination this
    by_cases hv0 : v.eval a = 0
    · rw [if_pos hv0] at hsum
      rw [if_pos hv0]
      rcases Nat.eq_zero_or_pos (rootMultiplicity a u') with he' | he'
      · have he : rootMultiplicity a u = 1 := by omega
        rw [he, he']; norm_num
      · have he : rootMultiplicity a u = 0 := by omega
        have he1 : rootMultiplicity a u' = 1 := by omega
        have hu'a : u'.eval a = 0 := by
          by_contra hne; rw [rootMultiplicity_eq_zero hne] at he'; omega
        rw [he, he1, if_pos (by rw [eval_neg, hv'a hu'a, hv0, neg_zero, neg_zero])]; norm_num
    · rw [if_neg hv0] at hsum
      have he : rootMultiplicity a u = 0 := by omega
      have he' : rootMultiplicity a u' = 0 := by omega
      rw [if_neg hv0, he, he']; simp
  · -- an ordinary point
    have hs := br_spec h2 P hb hab
    set Y := br P a b
    have hA : ordAt P v 1 a b = (sh a v + Y).order := by
      simp only [ordAt, hb, ↓reduceIte, sh, Polynomial.one_comp, Polynomial.coe_one, one_mul]; rfl
    have hyw : ∀ w : k[X], ordAt P (-w) 1 a b = (Y - sh a w).order := fun w => by
      simp only [ordAt, hb, ↓reduceIte, sh, Polynomial.one_comp, Polynomial.coe_one, one_mul,
        Polynomial.neg_comp, Polynomial.coe_neg]
      rw [neg_add_eq_sub]
    rw [hA, hyw, hyw, hrm hu, hrm hu', if_neg hb, if_neg hb]
    set e := rootMultiplicity a u
    set e' := rootMultiplicity a u'
    have hprod : (sh a v + Y).order + (Y - sh a v).order = ((e + e' : ℕ) : ℕ∞) := by
      rw [← PowerSeries.order_mul, show (sh a v + Y) * (Y - sh a v) = sh a (P - v ^ 2) by
        rw [sh_sub, sh_pow, ← hs.1]; ring, order_sh_eq _ hPv a, hfac,
        rootMultiplicity_mul (by rw [← hfac]; exact hPv),
        rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hc) hu), rootMultiplicity_C, zero_add]
    have hord0 : ∀ F : PowerSeries k, PowerSeries.constantCoeff F ≠ 0 → F.order = 0 :=
      fun F hF => PowerSeries.order_zero_of_isUnit (by
        rw [PowerSeries.isUnit_iff_constantCoeff]; exact isUnit_iff_ne_zero.2 hF)
    have hv'a : u'.eval a = 0 → v'.eval a = -v.eval a := fun h0 => by
      have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
      rw [eval_add] at this; linear_combination this
    have hu'a : 0 < e' → u'.eval a = 0 := fun he' => by
      by_contra hne; have := rootMultiplicity_eq_zero hne; omega
    by_cases hvb : v.eval a = b
    · have hA0 : (sh a v + Y).order = 0 := hord0 _ (by
        rw [map_add, sh_const, hs.2, hvb, ← two_mul]; exact mul_ne_zero h2 hb)
      rw [hA0, zero_add] at hprod
      rw [hA0, hprod, zero_add]
      have hm' : min ((e' : ℕ) : ℕ∞) (Y - sh a v').order = 0 := by
        rcases Nat.eq_zero_or_pos e' with he' | he'
        · rw [he']; simp
        · rw [hord0 _ (by
            rw [map_sub, hs.2, sh_const, hv'a (hu'a he'), hvb, sub_neg_eq_add, ← two_mul]
            exact mul_ne_zero h2 hb)]; simp
      rw [hm', add_zero]
      exact min_eq_left (by exact_mod_cast Nat.le_add_right e e')
    · have hB0 : (Y - sh a v).order = 0 := hord0 _ (by
        rw [map_sub, hs.2, sh_const]; exact sub_ne_zero.2 (Ne.symm hvb))
      rw [hB0, add_zero] at hprod
      rw [hprod, hB0, min_eq_right (by simp), add_zero]
      have hm' : min ((e' : ℕ) : ℕ∞) (Y - sh a v').order = (e' : ℕ∞) := by
        rcases Nat.eq_zero_or_pos e' with he' | he'
        · rw [he']; simp
        · apply min_eq_left
          have hvm : v.eval a = -b := by
            have h1 : v.eval a ^ 2 = b ^ 2 := by
              have := hfa; rw [hu'a he', mul_zero, sub_eq_zero] at this; rw [hab, this]
            rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
            · exact absurd h hvb
            · exact h
          have h1 : (e' : ℕ∞) ≤ (sh a v + Y).order := by rw [hprod]; exact_mod_cast Nat.le_add_left e' e
          have h2' : (e' : ℕ∞) ≤ (sh a (v + v')).order :=
            (le_order_sh_iff _ a e').2 ((pow_rootMultiplicity_dvd u' a).trans
              (by rw [add_comm]; exact hdvd))
          have : Y - sh a v' = (sh a v + Y) - sh a (v + v') := by rw [sh_add]; ring
          rw [this]
          exact le_trans (le_min h1 h2') (by
            rw [sub_eq_add_neg, ← PowerSeries.order_neg (sh a (v + v'))]
            exact PowerSeries.min_order_le_order_add _ _)
      rw [hm']; push_cast; ring

end Risch.JacK.Mum
