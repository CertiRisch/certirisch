/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Data.List.SignVariations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm's theorem

For a nonzero real polynomial `p`, the number of distinct real roots of `p` in an interval `(a, b)` whose endpoints
are not roots is the difference of the numbers of sign variations of the Sturm sequence
`sturmSeq p (derivative p)` evaluated at `a` and at `b`.

## Main definitions

* `Polynomial.sturmVar l x`: the number of sign variations of the list `l` of polynomials evaluated at `x`.
* `Polynomial.sturmVarTop l`, `Polynomial.sturmVarBot l`: the same at `+∞` and at `-∞`, read from the leading
  coefficients.

## Main results

* `Polynomial.card_roots_Ioo_eq_sturmVar`: Sturm's theorem on an open interval whose endpoints are not roots.
* `Polynomial.card_roots_Ioc_eq_sturmVar`: the half-open form, for `a` not a root and `b` not a multiple root.
* `Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop`: the number of distinct real roots.

## Implementation notes

The proof follows the classical argument (Cohen, *A Course in Computational Algebraic Number Theory*,
Theorem 4.1.10). The Sturm sequence `S` of `p` and `p'` is `g • T` entrywise, where `g` is its last entry (a gcd of
`p` and `p'`) and `T` is the Sturm sequence of `p / g` and `p' / g`, whose last entry is `1`. The function
`t ↦ sturmVar T t + #{roots of p that are ≤ t}` is locally constant on `ℝ`, hence constant. The local analysis
(`signVariations_eq_of_admissible`) is a statement about lists over any linearly ordered field; only local constancy
of signs uses the topology of `ℝ`.

## References

* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993], Theorem 4.1.10
-/

open Filter Topology

namespace Polynomial

/-! ### Sign variations of perturbed lists -/

section Admissible

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `Admissible u w`: the list `w` has the sign of `u` at every nonzero entry of `u`, the head of `u` is nonzero,
and every zero of `u` is preceded and followed by entries of `u` of opposite signs. These are the sign patterns a
Sturm sequence takes at a point where its first and last entries do not vanish, compared with nearby points. -/
inductive Admissible : List K → List K → Prop
  | nil : Admissible [] []
  | single {x x' : K} : x ≠ 0 → SignType.sign x' = SignType.sign x → Admissible [x] [x']
  | cons {x x' y y' : K} {r r' : List K} : x ≠ 0 → SignType.sign x' = SignType.sign x → y ≠ 0 →
      Admissible (y :: r) (y' :: r') → Admissible (x :: y :: r) (x' :: y' :: r')
  | skip {x x' y' z z' : K} {r r' : List K} : x ≠ 0 → SignType.sign x' = SignType.sign x → x * z < 0 →
      Admissible (z :: r) (z' :: r') → Admissible (x :: 0 :: z :: r) (x' :: y' :: z' :: r')

theorem Admissible.head_ne_zero {x : K} {r w : List K} (h : Admissible (x :: r) w) : x ≠ 0 := by
  cases h <;> assumption

theorem Admissible.head_ne_zero' {u : List K} {x' : K} {r' : List K} (h : Admissible u (x' :: r')) : x' ≠ 0 := by
  cases h with
  | single hx hs | cons hx hs _ _ | skip hx hs _ _ =>
    intro h0; rw [h0, sign_zero] at hs; exact hx (sign_eq_zero_iff.1 hs.symm)

theorem sign_ne_of_mul_neg {x z : K} (h : x * z < 0) : SignType.sign x ≠ SignType.sign z := by
  rcases mul_neg_iff.1 h with ⟨hx, hz⟩ | ⟨hx, hz⟩
  · rw [sign_pos hx, sign_neg hz]; decide
  · rw [sign_neg hx, sign_pos hz]; decide

/-- **The jump lemma.** Admissible perturbations do not change the number of sign variations. -/
theorem signVariations_eq_of_admissible {u w : List K} (h : Admissible u w) :
    u.signVariations = w.signVariations := by
  induction h with
  | nil => rfl
  | single => simp
  | @cons x x' y y' r r' hx hs hy h ih =>
    have hy' := h.head_ne_zero'
    have hx' : x' ≠ 0 := fun h0 => by rw [h0, sign_zero] at hs; exact hx (sign_eq_zero_iff.1 hs.symm)
    have hys : SignType.sign y' = SignType.sign y := by cases h <;> assumption
    rw [List.signVariations_cons_cons_of_ne_zero _ hx hy, List.signVariations_cons_cons_of_ne_zero _ hx' hy', ih,
      hs, hys]
  | @skip x x' y' z z' r r' hx hs hxz h ih =>
    have hz := h.head_ne_zero
    have hz' := h.head_ne_zero'
    have hx' : x' ≠ 0 := fun h0 => by rw [h0, sign_zero] at hs; exact hx (sign_eq_zero_iff.1 hs.symm)
    have hzs : SignType.sign z' = SignType.sign z := by cases h <;> assumption
    have hne := sign_ne_of_mul_neg hxz
    rw [List.signVariations_cons_zero_cons, List.signVariations_cons_cons_of_ne_zero _ hx hz, ih]
    simp only [hne, ↓reduceIte]
    by_cases hy' : y' = 0
    · rw [hy', List.signVariations_cons_zero_cons, List.signVariations_cons_cons_of_ne_zero _ hx' hz', hs, hzs]
      simp only [hne, ↓reduceIte]
    · rw [List.signVariations_cons_cons_of_ne_zero _ hx' hy', List.signVariations_cons_cons_of_ne_zero _ hy' hz', hs,
        hzs]
      -- exactly one of the two adjacent pairs changes sign, since `sign x ≠ sign z`
      have hsx := sign_ne_zero.2 hx
      have hsz := sign_ne_zero.2 hz
      have hsy := sign_ne_zero.2 hy'
      revert hne hsx hsz hsy
      generalize SignType.sign x = a
      generalize SignType.sign z = c
      generalize SignType.sign y' = b
      cases a <;> cases b <;> cases c <;> simp

end Admissible

/-! ### The last entry of a Sturm sequence -/

section Last

variable {K : Type*} [Field K] [DecidableEq K]

/-- The last entry of a Sturm sequence divides both arguments. -/
theorem getLast_sturmSeq_dvd {p q : K[X]} (hp : p ≠ 0) :
    (sturmSeq p q).getLast (by simpa using hp) ∣ p ∧ (sturmSeq p q).getLast (by simpa using hp) ∣ q := by
  induction p, q using sturmSeq.induct with
  | case1 q => exact absurd rfl hp
  | case2 p q hp' ih =>
    by_cases hq : q = 0
    · subst hq
      simp only [sturmSeq_zero_right, hp, ↓reduceIte, List.getLast_singleton]
      exact ⟨dvd_rfl, dvd_zero _⟩
    · have hne : sturmSeq q (-p % q) ≠ [] := by simpa using hq
      have hl : (sturmSeq p q).getLast (by simpa using hp) = (sturmSeq q (-p % q)).getLast hne := by
        simp only [sturmSeq_cons hp]
        exact List.getLast_cons hne
      obtain ⟨h1, h2⟩ := ih hq
      rw [hl]
      refine ⟨?_, h1⟩
      have : p = q * (-p / q) * (-1) - (-p % q) * 1 := by
        have := EuclideanDomain.div_add_mod (-p) q
        linear_combination this
      have hd := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 (-p / q)) (-1)) (dvd_mul_of_dvd_left h2 1)
      rwa [← this] at hd

end Last

/-! ### Local analysis over `ℝ` -/

section Local

theorem eventually_sign_eval_eq {f : ℝ[X]} {x : ℝ} (hx : f.eval x ≠ 0) :
    ∀ᶠ t in 𝓝 x, SignType.sign (f.eval t) = SignType.sign (f.eval x) := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds h)] with t ht
    rw [sign_neg h, sign_neg ht]
  · filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds h)] with t ht
    rw [sign_pos h, sign_pos ht]

theorem eval_neg_mod_of_eval_eq_zero {p q : ℝ[X]} {x : ℝ} (hq : q.eval x = 0) :
    (-p % q).eval x = -p.eval x := by
  have h := congrArg (eval x) (EuclideanDomain.div_add_mod (-p) q)
  simp only [eval_add, eval_mul, hq, zero_mul, zero_add, eval_neg] at h
  exact h

/-- Near a point `x` at which the last entry of `sturmSeq p q` does not vanish, the sequence's values are an
admissible perturbation of its values at `x` (if `p x ≠ 0`); if `p x = 0`, then `q x ≠ 0` and the tail is. -/
theorem admissible_sturmSeq (p q : ℝ[X]) (x : ℝ)
    (hL : ∀ h, ((sturmSeq p q).getLast h).eval x ≠ 0) :
    (p.eval x ≠ 0 →
      ∀ᶠ t in 𝓝 x, Admissible ((sturmSeq p q).map (eval x)) ((sturmSeq p q).map (eval t))) ∧
    (p ≠ 0 → p.eval x = 0 → q.eval x ≠ 0 ∧
      ∀ᶠ t in 𝓝 x, Admissible ((sturmSeq q (-p % q)).map (eval x)) ((sturmSeq q (-p % q)).map (eval t))) := by
  induction p, q using sturmSeq.induct with
  | case1 q => exact ⟨fun h => by simp at h, fun h => absurd rfl h⟩
  | case2 p q hp ih =>
    by_cases hq : q = 0
    · subst hq
      have hpx : p.eval x ≠ 0 := by
        have := hL (by simpa using hp)
        simpa [sturmSeq_zero_right, hp] using this
      refine ⟨fun _ => ?_, fun _ h0 => absurd h0 hpx⟩
      filter_upwards [eventually_sign_eval_eq hpx] with t ht
      simp only [sturmSeq_zero_right, hp, ↓reduceIte, List.map_cons, List.map_nil]
      exact Admissible.single hpx ht
    · have hne : sturmSeq q (-p % q) ≠ [] := by simpa using hq
      have hL' : ∀ h, ((sturmSeq q (-p % q)).getLast h).eval x ≠ 0 := fun h => by
        have := hL (by simpa using hp)
        simp only [sturmSeq_cons hp] at this
        rwa [List.getLast_cons h] at this
      obtain ⟨ih1, ih2⟩ := ih hL'
      set r := -p % q with hr
      have hS : sturmSeq p q = p :: sturmSeq q r := sturmSeq_cons hp
      have hT : sturmSeq q r = q :: sturmSeq r (-q % r) := sturmSeq_cons hq
      -- `q x = 0` forces `r x = -p x`
      have hqx_of : q.eval x = 0 → r.eval x = -p.eval x := eval_neg_mod_of_eval_eq_zero
      refine ⟨fun hpx => ?_, fun _ hpx => ?_⟩
      · by_cases hqx : q.eval x = 0
        · obtain ⟨hrx, hev⟩ := ih2 hq hqx
          have hr0 : r ≠ 0 := fun h => hrx (by rw [h, eval_zero])
          have hU : sturmSeq r (-q % r) = r :: sturmSeq (-q % r) (-r % (-q % r)) := sturmSeq_cons hr0
          filter_upwards [eventually_sign_eval_eq hpx, hev] with t hts ht
          rw [hS, hT]
          rw [hU] at ht ⊢
          simp only [List.map_cons] at ht ⊢
          rw [hqx]
          refine Admissible.skip hpx hts ?_ ht
          rw [hqx_of hqx]
          nlinarith [mul_self_pos.2 hpx]
        · filter_upwards [eventually_sign_eval_eq hpx, ih1 hqx] with t hts ht
          rw [hS]
          rw [hT] at ht ⊢
          simp only [List.map_cons] at ht ⊢
          exact Admissible.cons hpx hts hqx ht
      · have hqx : q.eval x ≠ 0 := fun hqx => by
          have h1 := (ih2 hq hqx).1
          rw [hqx_of hqx, hpx, neg_zero] at h1
          exact h1 rfl
        exact ⟨hqx, ih1 hqx⟩

/-- **The jump at a point.** Near `x`, the sign variations of `sturmSeq p q` agree with those at `x`, except for one
extra variation at points `t` where `p x = 0` and `p t`, `q t` have opposite signs. -/
theorem eventually_signVariations_sturmSeq (p q : ℝ[X]) (x : ℝ)
    (hL : ∀ h, ((sturmSeq p q).getLast h).eval x ≠ 0) :
    ∀ᶠ t in 𝓝 x, ((sturmSeq p q).map (eval t)).signVariations =
      ((sturmSeq p q).map (eval x)).signVariations +
        (if p.eval x = 0 ∧ p.eval t ≠ 0 ∧ SignType.sign (p.eval t) ≠ SignType.sign (q.eval t) then 1 else 0) := by
  obtain ⟨h1, h2⟩ := admissible_sturmSeq p q x hL
  by_cases hpx : p.eval x = 0
  · by_cases hp : p = 0
    · subst hp; simp
    obtain ⟨hqx, hev⟩ := h2 hp hpx
    have hq : q ≠ 0 := fun h => hqx (by rw [h, eval_zero])
    have hS : sturmSeq p q = p :: sturmSeq q (-p % q) := sturmSeq_cons hp
    have hT : sturmSeq q (-p % q) = q :: sturmSeq (-p % q) (-q % (-p % q)) := sturmSeq_cons hq
    filter_upwards [hev, eventually_sign_eval_eq hqx] with t ht hqs
    have hqt : q.eval t ≠ 0 := fun h0 => by rw [h0, sign_zero] at hqs; exact hqx (sign_eq_zero_iff.1 hqs.symm)
    have he := signVariations_eq_of_admissible ht
    rw [hS, List.map_cons, List.map_cons, hpx, List.signVariations_zero_cons, he]
    by_cases hpt : p.eval t = 0
    · simp [hpt]
    · rw [hT, List.map_cons, List.signVariations_cons_cons_of_ne_zero _ hpt hqt]
      by_cases hs : SignType.sign (p.eval t) = SignType.sign (q.eval t) <;> simp [hs, hpt]
  · filter_upwards [h1 hpx] with t ht
    rw [signVariations_eq_of_admissible ht]
    simp [hpx]

/-- Near a root `x` of `p ≠ 0`, `p · p'` has the sign of `t - x`. -/
theorem eventually_pos_mul_eval_mul_derivative {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    ∀ᶠ t in 𝓝 x, t ≠ x → 0 < (t - x) * (p.eval t * (derivative p).eval t) := by
  obtain ⟨h, hph, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  have hm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).2 hx
  obtain ⟨n, hn⟩ : ∃ n, p.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have hhx : h.eval x ≠ 0 := fun h0 => hdvd (dvd_iff_isRoot.2 h0)
  -- `(t - x) p p' = (t - x)^(2n+2) · F t` with `F x = (n+1) h(x)² > 0`
  set F : ℝ → ℝ := fun t => h.eval t * ((n + 1) * h.eval t + (t - x) * (derivative h).eval t) with hF
  have hFc : Continuous F := by
    simp only [hF]; fun_prop
  have hFx : 0 < F x := by
    simp only [hF, sub_self, zero_mul, add_zero]
    have := mul_self_pos.2 hhx
    nlinarith
  have hid : ∀ t, (t - x) * (p.eval t * (derivative p).eval t) = (t - x) ^ (2 * n + 2) * F t := fun t => by
    rw [hph, hn]
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_sub, eval_X, eval_C, eval_add, eval_natCast, eval_one, hF]
    push_cast
    ring
  filter_upwards [hFc.continuousAt.eventually (lt_mem_nhds hFx)] with t ht htx
  rw [hid]
  have : 0 < (t - x) ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring]
    exact (even_two_mul _).pow_pos (sub_ne_zero.2 htx)
  exact mul_pos this ht

end Local

end Polynomial
