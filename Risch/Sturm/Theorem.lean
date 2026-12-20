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
import Risch.Lint.DroppedHyp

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

/-! ### Sign variations of a list of polynomials -/

/-- The number of sign variations of the list `l` of polynomials evaluated at `x`. -/
noncomputable def sturmVar (l : List ℝ[X]) (x : ℝ) : ℕ :=
  (l.map fun q => q.eval x).signVariations

/-- The number of sign variations of `l` at `+∞`: the signs of the leading coefficients. -/
noncomputable def sturmVarTop (l : List ℝ[X]) : ℕ :=
  (l.map leadingCoeff).signVariations

/-- The number of sign variations of `l` at `-∞`: the signs of `(-1) ^ natDegree q * leadingCoeff q`. -/
noncomputable def sturmVarBot (l : List ℝ[X]) : ℕ :=
  (l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations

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

omit [IsStrictOrderedRing K] in
theorem Admissible.head_ne_zero {x : K} {r w : List K} (h : Admissible (x :: r) w) : x ≠ 0 := by
  cases h <;> assumption

omit [IsStrictOrderedRing K] in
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
      eval_pow, eval_sub, eval_X, eval_C, eval_add, eval_one, hF]
    push_cast
    ring
  filter_upwards [hFc.continuousAt.eventually (lt_mem_nhds hFx)] with t ht htx
  rw [hid]
  have : 0 < (t - x) ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring]
    exact (even_two_mul _).pow_pos (sub_ne_zero.2 htx)
  exact mul_pos this ht

/-- A nonzero polynomial does not vanish near `x`, except possibly at `x`. -/
theorem eventually_eval_ne_zero {g : ℝ[X]} (hg : g ≠ 0) (x : ℝ) : ∀ᶠ t in 𝓝 x, t ≠ x → g.eval t ≠ 0 := by
  have hc : IsClosed ((g.roots.toFinset.erase x : Finset ℝ) : Set ℝ) := (Finset.finite_toSet _).isClosed
  have hx : x ∉ ((g.roots.toFinset.erase x : Finset ℝ) : Set ℝ) := by simp
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with t ht htx h0
  apply ht
  simp [htx, mem_roots hg, h0]

/-- The number of elements of a finite set `s` that are `≤ t`, near `x`: it drops by one just left of `x` if
`x ∈ s`, and is otherwise unchanged. -/
theorem eventually_card_filter_le (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ t in 𝓝 x, ((s.filter (· ≤ t)).card : ℤ) + (if x ∈ s ∧ t < x then 1 else 0) =
      (s.filter (· ≤ x)).card := by
  have hall : ∀ᶠ t in 𝓝 x, ∀ r ∈ s, r ≠ x → (r ≤ t ↔ r ≤ x) := by
    rw [eventually_all_finset]
    intro r _
    rcases lt_trichotomy r x with h | h | h
    · filter_upwards [lt_mem_nhds h] with t ht _
      exact ⟨fun _ => h.le, fun _ => ht.le⟩
    · exact Eventually.of_forall fun _ hrx => absurd h hrx
    · filter_upwards [gt_mem_nhds h] with t ht _
      exact ⟨fun h' => absurd (h'.trans_lt ht) (lt_irrefl _), fun h' => absurd (h'.trans_lt h) (lt_irrefl _)⟩
  filter_upwards [hall] with t ht
  by_cases hxt : t < x
  · have he : s.filter (· ≤ t) = (s.filter (· ≤ x)).erase x := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hr, hrt⟩
        have hrx : r ≠ x := fun h => by rw [h] at hrt; exact absurd hrt (not_le.2 hxt)
        exact ⟨hrx, hr, (ht r hr hrx).1 hrt⟩
      · rintro ⟨hrx, hr, hrle⟩
        exact ⟨hr, (ht r hr hrx).2 hrle⟩
    rw [he]
    by_cases hxs : x ∈ s
    · rw [Finset.card_erase_of_mem (by simp [hxs])]
      simp only [hxs, hxt, and_self, ↓reduceIte]
      have : 0 < (s.filter (· ≤ x)).card := Finset.card_pos.2 ⟨x, by simp [hxs]⟩
      omega
    · rw [Finset.erase_eq_of_notMem (by simp [hxs])]
      simp [hxs]
  · have he : s.filter (· ≤ t) = s.filter (· ≤ x) := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, hrt⟩
        by_cases hrx : r = x
        · exact ⟨hr, hrx.le⟩
        · exact ⟨hr, (ht r hr hrx).1 hrt⟩
      · rintro ⟨hr, hrle⟩
        by_cases hrx : r = x
        · exact ⟨hr, hrx ▸ not_lt.1 hxt⟩
        · exact ⟨hr, (ht r hr hrx).2 hrle⟩
    rw [he]
    simp [hxt]

end Local

/-! ### The reduction to a sequence ending in `1`, and Sturm's theorem -/

section Count

/-- Sign variations are unchanged by multiplying every entry by a nonzero constant. -/
theorem signVariations_map_mul {c : ℝ} (hc : c ≠ 0) (l : List ℝ) :
    (l.map (c * ·)).signVariations = l.signVariations := by
  rcases hc.lt_or_gt with h | h
  · exact List.signVariations_map_of_sign_eq_neg (fun v => by rw [sign_mul, sign_neg h]; simp) l
  · exact List.signVariations_map (fun v => by rw [sign_mul, sign_pos h, one_mul]) l

/-- The data of the reduction: `p = g p₁`, `p' = g q₁`, `sturmSeq p p' = g • sturmSeq p₁ q₁`, the latter ending in
`1`. -/
theorem exists_sturm_reduction {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ g p₁ q₁ : ℝ[X], g ≠ 0 ∧ p = g * p₁ ∧ derivative p = g * q₁ ∧
      sturmSeq p (derivative p) = (sturmSeq p₁ q₁).map (g * ·) ∧
      (∀ h, (sturmSeq p₁ q₁).getLast h = 1) ∧ ∀ h, (sturmSeq p (derivative p)).getLast h = g := by
  have hne : sturmSeq p (derivative p) ≠ [] := by simpa using hp
  have key := getLast_sturmSeq_dvd (q := derivative p) hp
  have hmem := List.getLast_mem hne
  have h1 : (sturmSeq p (derivative p)).getLast? = some ((sturmSeq p (derivative p)).getLast hne) :=
    List.getLast?_eq_some_getLast hne
  have hgl : ∀ h, (sturmSeq p (derivative p)).getLast h = (sturmSeq p (derivative p)).getLast hne := fun _ => rfl
  generalize (sturmSeq p (derivative p)).getLast hne = g at key hmem h1 hgl
  have hg0 : g ≠ 0 := ne_zero_of_mem_sturmSeq hmem
  obtain ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ := key
  have hS : sturmSeq p (derivative p) = (sturmSeq p₁ q₁).map (g * ·) := by
    rw [← sturmSeq_mul_left hg0 p₁ q₁, ← hp₁, ← hq₁]
  refine ⟨g, p₁, q₁, hg0, hp₁, hq₁, hS, fun h => ?_, hgl⟩
  rw [hS, List.getLast?_map, List.getLast?_eq_some_getLast h, Option.map_some, Option.some.injEq] at h1
  exact mul_left_cancel₀ hg0 (h1.trans (mul_one g).symm)

theorem sign_ne_sign_iff_mul_neg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SignType.sign a ≠ SignType.sign b ↔ a * b < 0 := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp [sign_neg, sign_pos, ha, hb, mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg, mul_pos_of_neg_of_neg,
      le_of_lt, not_lt.2]

/-- The reduced polynomial has the roots of `p`. -/
theorem eval_eq_zero_iff_of_reduction {p g p₁ q₁ : ℝ[X]} (hp : p ≠ 0) (hp₁ : p = g * p₁)
    (hq₁ : derivative p = g * q₁) (x : ℝ) : p₁.eval x = 0 ↔ p.eval x = 0 := by
  refine ⟨fun h => by rw [hp₁, eval_mul, h, mul_zero], fun h => ?_⟩
  by_contra h₁
  have hg0 : g ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  have hp₁0 : p₁ ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  have hd : derivative p ≠ 0 := by
    intro hd
    obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨p.coeff 0, eq_C_of_derivative_eq_zero hd⟩
    rw [hc, eval_C] at h
    exact hp (by rw [hc, h, C_0])
  have hm : p.rootMultiplicity x = g.rootMultiplicity x := by
    rw [hp₁, rootMultiplicity_mul (hp₁ ▸ hp), rootMultiplicity_eq_zero h₁, add_zero]
  have hle : g.rootMultiplicity x ≤ (derivative p).rootMultiplicity x :=
    rootMultiplicity_le_rootMultiplicity_of_dvd hd ⟨q₁, hq₁⟩ x
  rw [derivative_rootMultiplicity_of_root h] at hle
  have hpos : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).2 h
  omega

/-- **The constant.** `sturmVar` of the reduced sequence plus the number of roots `≤ t` does not depend on `t`. -/
theorem sturmVar_add_card_eq {p g p₁ q₁ : ℝ[X]} (hp : p ≠ 0) (hg0 : g ≠ 0) (hp₁ : p = g * p₁)
    (hq₁ : derivative p = g * q₁) (hT : ∀ h, (sturmSeq p₁ q₁).getLast h = 1) (a b : ℝ) :
    (sturmVar (sturmSeq p₁ q₁) a : ℤ) + (p.roots.toFinset.filter (· ≤ a)).card =
      sturmVar (sturmSeq p₁ q₁) b + (p.roots.toFinset.filter (· ≤ b)).card := by
  have hp₁0 : p₁ ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  set f : ℝ → ℤ := fun t => (sturmVar (sturmSeq p₁ q₁) t : ℤ) + (p.roots.toFinset.filter (· ≤ t)).card
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hL : ∀ h, ((sturmSeq p₁ q₁).getLast h).eval x ≠ 0 := fun h => by rw [hT h, eval_one]; exact one_ne_zero
    have hroot := eval_eq_zero_iff_of_reduction hp hp₁ hq₁ x
    have hmem : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by simp [mem_roots hp]
    by_cases hpx : p.eval x = 0
    · have hp₁x : p₁.eval x = 0 := hroot.2 hpx
      filter_upwards [eventually_signVariations_sturmSeq p₁ q₁ x hL,
        eventually_card_filter_le p.roots.toFinset x, eventually_eval_ne_zero hg0 x,
        eventually_eval_ne_zero hp₁0 x, eventually_pos_mul_eval_mul_derivative hp hpx] with t hV hN hgt hp₁t hs
      by_cases htx : t = x
      · rw [htx]
      simp only [f, sturmVar]
      rw [hV, ← hN]
      have hgt := hgt htx
      have hp₁t := hp₁t htx
      have hs := hs htx
      rw [hq₁] at hs
      rw [hp₁] at hs
      simp only [eval_mul] at hs
      have e : (t - x) * (g.eval t * p₁.eval t * (g.eval t * q₁.eval t)) =
          g.eval t ^ 2 * ((t - x) * (p₁.eval t * q₁.eval t)) := by ring
      rw [e] at hs
      have key : 0 < (t - x) * (p₁.eval t * q₁.eval t) := pos_of_mul_pos_right hs (sq_nonneg _)
      have hq₁t : q₁.eval t ≠ 0 := fun h0 => by rw [h0, mul_zero, mul_zero] at key; exact lt_irrefl _ key
      have hiff := sign_ne_sign_iff_mul_neg hp₁t hq₁t
      rcases lt_or_gt_of_ne htx with hlt | hgt'
      · have hneg : p₁.eval t * q₁.eval t < 0 := by nlinarith
        simp only [hp₁x, hp₁t, ne_eq, not_false_eq_true, hiff.2 hneg, (hmem.2 hpx), hlt, and_self,
          ↓reduceIte]
        push_cast
        ring
      · have hpos : 0 < p₁.eval t * q₁.eval t := by nlinarith
        have hnot : ¬ SignType.sign (p₁.eval t) ≠ SignType.sign (q₁.eval t) := fun h => absurd (hiff.1 h) (not_lt.2 hpos.le)
        simp only [hnot, and_false, not_lt.2 hgt'.le, ↓reduceIte]
        push_cast
        ring
    · have hp₁x : p₁.eval x ≠ 0 := fun h => hpx (hroot.1 h)
      filter_upwards [eventually_signVariations_sturmSeq p₁ q₁ x hL,
        eventually_card_filter_le p.roots.toFinset x] with t hV hN
      simp only [f, sturmVar]
      rw [hV, ← hN]
      simp [hp₁x, hmem, hpx]
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace hf a b

/-- `sturmVar` of `sturmSeq p p'` agrees with the reduced sequence's where the gcd does not vanish. -/
theorem sturmVar_eq_of_reduction {g p₁ q₁ : ℝ[X]} {S : List ℝ[X]} (hS : S = (sturmSeq p₁ q₁).map (g * ·)) {t : ℝ}
    (ht : g.eval t ≠ 0) : sturmVar S t = sturmVar (sturmSeq p₁ q₁) t := by
  rw [sturmVar, sturmVar, hS, List.map_map,
    ← signVariations_map_mul ht ((sturmSeq p₁ q₁).map fun q => q.eval t), List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp

theorem card_filter_le_sub {s : Finset ℝ} {a b : ℝ} (hab : a < b) :
    ((s.filter (· ≤ b)).card : ℤ) - (s.filter (· ≤ a)).card = (s.filter fun x => a < x ∧ x ≤ b).card := by
  have h := Finset.card_filter_add_card_filter_not (s := s.filter (· ≤ b)) (p := (· ≤ a))
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : s.filter (fun x => x ≤ b ∧ x ≤ a) = s.filter (· ≤ a) :=
    Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h.trans hab.le, h⟩⟩
  have e2 : s.filter (fun x => x ≤ b ∧ ¬ x ≤ a) = s.filter fun x => a < x ∧ x ≤ b :=
    Finset.filter_congr fun x _ => ⟨fun h => ⟨not_le.1 h.2, h.1⟩, fun h => ⟨h.2, not_le.2 h.1⟩⟩
  rw [e1, e2] at h
  omega

/-- The half-open count for any ends that are not multiple roots. -/
theorem card_roots_Ioc_eq_sturmVar' {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : p.eval a ≠ 0 ∨ (derivative p).eval a ≠ 0) (hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0) :
    ((p.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  obtain ⟨g, p₁, q₁, hg0, hp₁, hq₁, hS, hT, -⟩ := exists_sturm_reduction hp
  have hg : ∀ t, (p.eval t ≠ 0 ∨ (derivative p).eval t ≠ 0) → g.eval t ≠ 0 := fun t ht h => by
    rcases ht with ht | ht
    · exact ht (by rw [hp₁, eval_mul, h, zero_mul])
    · exact ht (by rw [hq₁, eval_mul, h, zero_mul])
  rw [sturmVar_eq_of_reduction hS (hg a ha), sturmVar_eq_of_reduction hS (hg b hb), ← card_filter_le_sub hab]
  have := sturmVar_add_card_eq hp hg0 hp₁ hq₁ hT a b
  linarith

/-- **Sturm's theorem, half-open form.** For `a` not a root and `b` not a multiple root of `p`, the number of
distinct roots of `p` in `(a, b]` is `sturmVar S a - sturmVar S b`, `S = sturmSeq p p'`. -/
theorem card_roots_Ioc_eq_sturmVar {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0) :
    ((p.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b :=
  card_roots_Ioc_eq_sturmVar' hp hab (Or.inl ha) hb

/-- **Sturm's theorem.** For `a < b` not roots of `p ≠ 0`, the number of distinct roots of `p` in `(a, b)` is
`sturmVar S a - sturmVar S b`, `S = sturmSeq p p'`. -/
theorem card_roots_Ioo_eq_sturmVar {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    ((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  have e : (p.roots.toFinset.filter fun x => a < x ∧ x < b) = p.roots.toFinset.filter fun x => a < x ∧ x ≤ b := by
    refine Finset.filter_congr fun x hx => ?_
    have hx0 : p.eval x = 0 := by simpa [mem_roots hp] using hx
    exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e => hb (e ▸ hx0)⟩⟩
  rw [e]
  exact card_roots_Ioc_eq_sturmVar hp hab ha (Or.inl hb)

theorem eventually_sign_eq_of_tendsto {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) (hc : c ≠ 0) :
    ∀ᶠ t in l, SignType.sign (f t) = SignType.sign c := by
  rcases hc.lt_or_gt with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with t ht
    rw [sign_neg h, sign_neg ht]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with t ht
    rw [sign_pos h, sign_pos ht]

theorem degree_eq_degree_X_pow {q : ℝ[X]} (hq : q ≠ 0) : q.degree = ((X : ℝ[X]) ^ q.natDegree).degree := by
  rw [degree_X_pow, degree_eq_natDegree hq]

/-- At `+∞` a nonzero polynomial has the sign of its leading coefficient. -/
theorem eventually_sign_eval_atTop {q : ℝ[X]} (hq : q ≠ 0) :
    ∀ᶠ t in atTop, SignType.sign (q.eval t) = SignType.sign q.leadingCoeff := by
  have h := div_tendsto_atTop_leadingCoeff_div_of_degree_eq q (X ^ q.natDegree) (degree_eq_degree_X_pow hq)
  rw [leadingCoeff_X_pow, div_one] at h
  filter_upwards [eventually_sign_eq_of_tendsto h (leadingCoeff_ne_zero.2 hq), eventually_gt_atTop 0] with t ht ht0
  have hpow : 0 < t ^ q.natDegree := pow_pos ht0 _
  simp only [eval_pow, eval_X] at ht
  have e : q.eval t = q.eval t / t ^ q.natDegree * t ^ q.natDegree := (div_mul_cancel₀ _ hpow.ne').symm
  rw [e, sign_mul, ht, sign_pos hpow, mul_one]

/-- At `-∞` a nonzero polynomial has the sign of `(-1) ^ natDegree * leadingCoeff`. -/
theorem eventually_sign_eval_atBot {q : ℝ[X]} (hq : q ≠ 0) :
    ∀ᶠ t in atBot, SignType.sign (q.eval t) = SignType.sign ((-1) ^ q.natDegree * q.leadingCoeff) := by
  have h := div_tendsto_atBot_leadingCoeff_div_of_degree_eq q (X ^ q.natDegree) (degree_eq_degree_X_pow hq)
  rw [leadingCoeff_X_pow, div_one] at h
  filter_upwards [eventually_sign_eq_of_tendsto h (leadingCoeff_ne_zero.2 hq), eventually_lt_atBot 0] with t ht ht0
  have hpow : t ^ q.natDegree ≠ 0 := pow_ne_zero _ ht0.ne
  simp only [eval_pow, eval_X] at ht
  have e : q.eval t = q.eval t / t ^ q.natDegree * t ^ q.natDegree := (div_mul_cancel₀ _ hpow).symm
  rw [e, sign_mul, ht, sign_mul, sign_pow, sign_pow, sign_neg ht0, sign_neg (by norm_num : (-1 : ℝ) < 0), mul_comm]

/-- **Sturm's theorem on `ℝ`.** The number of distinct real roots of `p ≠ 0` is
`sturmVarBot S - sturmVarTop S`, `S = sturmSeq p p'`. -/
theorem card_roots_eq_sturmVarBot_sub_sturmVarTop {p : ℝ[X]} (hp : p ≠ 0) :
    (p.roots.toFinset.card : ℤ) =
      sturmVarBot (sturmSeq p (derivative p)) - sturmVarTop (sturmSeq p (derivative p)) := by
  set S := sturmSeq p (derivative p)
  have hS : ∀ q ∈ S.toFinset, q ≠ 0 := fun q hq => ne_zero_of_mem_sturmSeq (List.mem_toFinset.1 hq)
  have htop : ∀ᶠ t in atTop, (∀ q ∈ S.toFinset, SignType.sign (q.eval t) = SignType.sign q.leadingCoeff) ∧
      (∀ r ∈ p.roots.toFinset, r < t) ∧ p.eval t ≠ 0 := by
    refine ((eventually_all_finset _).2 fun q hq => eventually_sign_eval_atTop (hS q hq)).and
      (((eventually_all_finset _).2 fun r _ => eventually_gt_atTop r).and ?_)
    filter_upwards [eventually_atTop_not_isRoot p hp] with t ht
    exact ht
  have hbot : ∀ᶠ t in atBot, (∀ q ∈ S.toFinset,
      SignType.sign (q.eval t) = SignType.sign ((-1) ^ q.natDegree * q.leadingCoeff)) ∧
      (∀ r ∈ p.roots.toFinset, t < r) ∧ p.eval t ≠ 0 := by
    refine ((eventually_all_finset _).2 fun q hq => eventually_sign_eval_atBot (hS q hq)).and
      (((eventually_all_finset _).2 fun r _ => eventually_lt_atBot r).and ?_)
    filter_upwards [eventually_atBot_not_isRoot p hp] with t ht
    exact ht
  obtain ⟨B, hB⟩ := eventually_atTop.1 htop
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.1 hbot
  set A := min A₀ (B - 1)
  have hAB : A < B := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨hAs, hAr, hAp⟩ := hA₀ A (min_le_left _ _)
  obtain ⟨hBs, hBr, hBp⟩ := hB B le_rfl
  have hcount := card_roots_Ioo_eq_sturmVar hp hAB hAp hBp
  have hall : (p.roots.toFinset.filter fun x => A < x ∧ x < B) = p.roots.toFinset :=
    Finset.filter_true_of_mem fun r hr => ⟨hAr r hr, hBr r hr⟩
  rw [hall] at hcount
  have hVB : sturmVar S B = sturmVarTop S := by
    unfold sturmVar sturmVarTop
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => hBs q (List.mem_toFinset.2 hq)
  have hVA : sturmVar S A = sturmVarBot S := by
    unfold sturmVar sturmVarBot
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => hAs q (List.mem_toFinset.2 hq)
  rw [hcount, hVA, hVB]

/-- The reduced polynomial `p / gcd(p, p')` has only simple real roots. -/
theorem derivative_eval_ne_zero_of_reduction {p g p₁ q₁ : ℝ[X]} (hp : p ≠ 0) (hp₁ : p = g * p₁)
    (hq₁ : derivative p = g * q₁) (hgl : ∀ h, (sturmSeq p (derivative p)).getLast h = g) {x : ℝ}
    (hx : p₁.eval x = 0) : (derivative p₁).eval x ≠ 0 := by
  have hpx : p.eval x = 0 := by rw [hp₁, eval_mul, hx, mul_zero]
  have hg0 : g ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  have hp₁0 : p₁ ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  set m := p.rootMultiplicity x
  -- `(X - x)^(m-1)` divides `p` and `p'`, hence every entry of the Sturm sequence, hence `g`
  have hd1 : (X - C x) ^ (m - 1) ∣ p := (pow_dvd_pow _ (Nat.sub_le m 1)).trans (pow_rootMultiplicity_dvd p x)
  have hd2 : (X - C x) ^ (m - 1) ∣ derivative p := by
    rw [show m - 1 = (derivative p).rootMultiplicity x from (derivative_rootMultiplicity_of_root hpx).symm]
    exact pow_rootMultiplicity_dvd _ x
  have hne : sturmSeq p (derivative p) ≠ [] := by simpa using hp
  have hdg : (X - C x) ^ (m - 1) ∣ g := by
    rw [← hgl hne]
    exact dvd_of_mem_sturmSeq hd1 hd2 (List.getLast_mem hne)
  have hmg : m - 1 ≤ g.rootMultiplicity x := by
    have := rootMultiplicity_le_rootMultiplicity_of_dvd hg0 hdg x
    rwa [rootMultiplicity_X_sub_C_pow] at this
  have hsum : m = g.rootMultiplicity x + p₁.rootMultiplicity x := by
    simp only [m]; rw [hp₁, rootMultiplicity_mul (hp₁ ▸ hp)]
  have hpos : 0 < p₁.rootMultiplicity x := (rootMultiplicity_pos hp₁0).2 hx
  have h1 : p₁.rootMultiplicity x = 1 := by omega
  intro hd
  have hd0 : derivative p₁ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ : ∃ c, p₁ = C c := ⟨p₁.coeff 0, eq_C_of_derivative_eq_zero h0⟩
    rw [hc, eval_C] at hx
    exact hp₁0 (by rw [hc, hx, C_0])
  have := (rootMultiplicity_pos hd0).2 hd
  rw [derivative_rootMultiplicity_of_root hx, h1] at this
  exact lt_irrefl _ this

/-- For the reduced polynomial the half-open count holds for any ends. -/
theorem card_roots_Ioc_eq_sturmVar_of_reduction {p g p₁ q₁ : ℝ[X]} (hp : p ≠ 0) (hp₁ : p = g * p₁)
    (hq₁ : derivative p = g * q₁) (hgl : ∀ h, (sturmSeq p (derivative p)).getLast h = g) {a b : ℝ}
    (hab : a < b) :
    ((p₁.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
      sturmVar (sturmSeq p₁ (derivative p₁)) a - sturmVar (sturmSeq p₁ (derivative p₁)) b := by
  have hp₁0 : p₁ ≠ 0 := by rintro rfl; simp at hp₁; exact hp hp₁
  have hor : ∀ t, p₁.eval t ≠ 0 ∨ (derivative p₁).eval t ≠ 0 := fun t => by
    by_cases ht : p₁.eval t = 0
    · exact Or.inr (derivative_eval_ne_zero_of_reduction hp hp₁ hq₁ hgl ht)
    · exact Or.inl ht
  exact card_roots_Ioc_eq_sturmVar' hp₁0 hab (hor a) (hor b)

end Count

end Polynomial
