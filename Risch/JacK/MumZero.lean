import Risch.JacK.MumF8

/-!
# ADR 0027 K6 (F8): the zero multiset of `A + B·y`, read off the coefficients

Over an algebraically closed `k` (`2 ≠ 0`), on `y² = P`: for coprime `A`, `B` (`N(A, B) ≠ 0`), every
root `α` of the norm carries one point, `(α, −A(α)/B(α))`, and F1's orders are the counts of
`zeroMS P A B` (`ordAt_eq_count_zeroMS`). For a polynomial `h(x)`, the zeros are `(γ, ±√P(γ))`
(`ordAt_eq_count_zeroMSx`).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

/-- The `y`-value of the zero over `α`. -/
noncomputable def yAt (A B : k[X]) (α : k) : k := -(A.eval α) / B.eval α

/-- The zeros of `A + B·y`, coprime `A`, `B`. -/
noncomputable def zeroMS (P A B : k[X]) : Multiset (k × k) :=
  (nrm P A B).roots.map fun α => (α, yAt A B α)

lemma ordAt_le_nrm (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P A B a b ≤ (sh a (nrm P A B)).order := by
  by_cases hb : b = 0
  · simp only [ordAt, hb, ↓reduceIte, le_refl]
  · rw [← ordAt_add_neg h2 P A B hb hab]; exact le_self_add

lemma ordAt_zero_of_ne (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hb : b ≠ 0)
    (hab : b ^ 2 = P.eval a) (hv : A.eval a + B.eval a * b ≠ 0) : ordAt P A B a b = 0 := by
  have hs := br_spec h2 P hb hab
  simp only [ordAt, hb, ↓reduceIte]
  apply PowerSeries.order_zero_of_isUnit
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, hs.2]
  simp only [sh, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  exact isUnit_iff_ne_zero.2 hv

/-- **The orders of a coprime pair are the counts of `zeroMS`.** -/
theorem ordAt_eq_count_zeroMS [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {P A B : k[X]}
    (hcop : IsCoprime A B) (hN : nrm P A B ≠ 0) {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P A B a b = ((zeroMS P A B).count (a, b) : ℕ∞) := by
  set N := nrm P A B
  have hcount : (zeroMS P A B).count (a, b) = if b = yAt A B a then rootMultiplicity a N else 0 := by
    rw [zeroMS, Multiset.count_map, ← count_roots]
    rw [Multiset.count_eq_card_filter_eq]
    split_ifs with hy
    · congr 1; refine Multiset.filter_congr fun α _ => ?_
      constructor
      · intro h; rw [Prod.ext_iff] at h; exact h.1
      · intro h; rw [← h, hy]
    · rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro α _ h
      rw [Prod.ext_iff] at h
      obtain ⟨h1, h2'⟩ := h
      subst h1; exact hy h2'
  rw [hcount]
  have hord_a : (sh a N).order = (rootMultiplicity a N : ℕ∞) := order_sh_eq N hN a
  by_cases hBa : B.eval a = 0
  · -- then `N(a) ≠ 0`
    have hNa : N.eval a ≠ 0 := by
      intro h0
      have hA : A.eval a = 0 := by
        have : A.eval a ^ 2 = 0 := by
          have := h0; simp only [N, nrm, eval_sub, eval_mul, eval_pow, hBa] at this; simpa using this
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have hdA : X - C a ∣ A := dvd_iff_isRoot.2 hA
      have hdB : X - C a ∣ B := dvd_iff_isRoot.2 hBa
      exact not_isUnit_X_sub_C a (hcop.isUnit_of_dvd' hdA hdB)
    have h0 : rootMultiplicity a N = 0 := rootMultiplicity_eq_zero hNa
    have hle := ordAt_le_nrm h2 P A B hab
    rw [hord_a, h0] at hle
    rw [h0]; simp only [ite_self, Nat.cast_zero]
    exact le_antisymm hle (by simp)
  · by_cases hb : b = 0
    · subst hb
      simp only [ordAt, ↓reduceIte]
      rw [hord_a]
      by_cases hr : rootMultiplicity a N = 0
      · rw [hr]; simp
      · have hNa : N.eval a = 0 := by
          by_contra hne; exact hr (rootMultiplicity_eq_zero hne)
        have hPa : P.eval a = 0 := by rw [← hab]; ring
        have hA : A.eval a = 0 := by
          have : A.eval a ^ 2 = 0 := by
            have := hNa; simp only [N, nrm, eval_sub, eval_mul, eval_pow, hPa, mul_zero,
              sub_zero] at this; exact this
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        rw [if_pos (by simp [yAt, hA])]
    · by_cases hy : b = yAt A B a
      · rw [if_pos hy]
        have hneg : ordAt P A B a (-b) = 0 := by
          refine ordAt_zero_of_ne h2 P A B (neg_ne_zero.2 hb) (by rw [neg_sq, hab]) ?_
          intro h0
          have hA : A.eval a = 0 := by
            have : A.eval a + B.eval a * b = 0 := by
              rw [hy, yAt]; field_simp; ring
            have h3 : (2 : k) * A.eval a = 0 := by linear_combination this + h0
            exact (mul_eq_zero.1 h3).resolve_left h2
          apply hb; rw [hy, yAt, hA, neg_zero, zero_div]
        have := ordAt_add_neg h2 P A B hb hab
        rw [hneg, add_zero, hord_a] at this
        exact this
      · rw [if_neg hy]
        refine ordAt_zero_of_ne h2 P A B hb hab ?_
        intro h0
        apply hy; rw [yAt]; field_simp; linear_combination h0

/-- A chosen square root of `P(γ)`. -/
noncomputable def sqrtP [IsAlgClosed k] (P : k[X]) (γ : k) : k :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (P.eval γ) two_pos)

lemma sqrtP_sq [IsAlgClosed k] (P : k[X]) (γ : k) : sqrtP P γ ^ 2 = P.eval γ :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (P.eval γ) two_pos)

/-- The zeros of `h(x)`: `(γ, ±√P(γ))` for every root `γ`. -/
noncomputable def zeroMSx [IsAlgClosed k] (P h : k[X]) : Multiset (k × k) :=
  h.roots.bind fun γ => (γ, sqrtP P γ) ::ₘ {(γ, -sqrtP P γ)}

omit [Field k] in
lemma sum_map_ite_eq [DecidableEq k] (s : Multiset k) (a : k) (c : ℕ) :
    (s.map fun γ => if γ = a then c else 0).sum = c * s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons γ s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : γ = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

/-- **The orders of `h(x)` are the counts of `zeroMSx`.** -/
theorem ordAt_eq_count_zeroMSx [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {P h : k[X]}
    (hh : h ≠ 0) {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P h 0 a b = ((zeroMSx P h).count (a, b) : ℕ∞) := by
  have hloc : ∀ γ : k, Multiset.count (a, b) ((γ, sqrtP P γ) ::ₘ {(γ, -sqrtP P γ)}) =
      if γ = a then (if b = 0 then 2 else 1) else 0 := by
    intro γ
    rw [Multiset.count_cons, Multiset.count_singleton]
    by_cases hγ : γ = a
    · subst hγ
      set t := sqrtP P γ
      have hs : b ^ 2 = t ^ 2 := by rw [hab, sqrtP_sq]
      have hne2 : ∀ z : k, z ≠ 0 → z ≠ -z := fun z hz h => hz (by
        have h4 : (2 : k) * z = 0 := by linear_combination h
        exact (mul_eq_zero.1 h4).resolve_left h2)
      rw [if_pos rfl]
      by_cases hb : b = 0
      · have ht : t = 0 := by
          have : t ^ 2 = 0 := by rw [← hs, hb]; ring
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        simp [hb, ht]
      · rw [if_neg hb]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
        · have h1 : (γ, b) ≠ (γ, -t) := fun h' => hne2 b hb (by
            have := congrArg Prod.snd h'; simp only at this
            calc b = -t := this
              _ = -b := by rw [h])
          rw [if_neg h1, if_pos (show (γ, b) = (γ, t) by rw [h])]
        · have h1 : (γ, b) ≠ (γ, t) := fun h' => hne2 b hb (by
            have := congrArg Prod.snd h'; simp only at this
            calc b = t := this
              _ = -b := by rw [h, neg_neg])
          rw [if_neg h1, if_pos (show (γ, b) = (γ, -t) by rw [h])]
    · have h1 : (a, b) ≠ (γ, sqrtP P γ) := fun h' => hγ (congrArg Prod.fst h').symm
      have h1' : (a, b) ≠ (γ, -sqrtP P γ) := fun h' => hγ (congrArg Prod.fst h').symm
      rw [if_neg h1, if_neg h1', if_neg hγ]
  rw [zeroMSx, Multiset.count_bind]
  simp only [hloc]
  rw [sum_map_ite_eq, count_roots]
  unfold ordAt
  by_cases hb : b = 0
  · rw [if_pos hb, if_pos hb, nrm, zero_pow two_ne_zero, zero_mul, sub_zero,
      order_sh_eq _ (pow_ne_zero 2 hh) a, pow_two, rootMultiplicity_mul (mul_ne_zero hh hh)]
    push_cast; ring
  · rw [if_neg hb, if_neg hb]
    simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← sh, order_sh_eq h hh a]; simp

end Risch.JacK.Mum
