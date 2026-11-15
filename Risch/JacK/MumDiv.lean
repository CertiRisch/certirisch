import Risch.JacK.MumOrd

/-!
# ADR 0027 K6 (F3′): no finite poles ⇒ `A + B·y` (Mumford level)

Over an algebraically closed `k` (`2 ≠ 0`), on `y² = P` with `P` squarefree: if `(A + B·y)/n(x)` has
no finite poles in F1's orders (`ordAt P n 0 ≤ ordAt P A B` at every point), then `n ∣ A` and
`n ∣ B` (`dvd_of_ordAt_le`), the `F̄_p` version of `Rep.lean`'s `exists_AB` (review M-2, F3′).
Orders and divisibility: `n ≤ ord_t A(a + t) ↔ (x − a)ⁿ ∣ A` (`le_order_sh_iff`).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type*} [Field k]

lemma le_order_iff_X_pow_dvd (φ : PowerSeries k) (n : ℕ) :
    (n : ℕ∞) ≤ φ.order ↔ PowerSeries.X ^ n ∣ φ := by
  rw [PowerSeries.nat_le_order_iff, PowerSeries.X_pow_dvd_iff]

lemma X_pow_dvd_coe_iff (A : k[X]) (n : ℕ) :
    PowerSeries.X ^ n ∣ (A : PowerSeries k) ↔ X ^ n ∣ A := by
  rw [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

lemma X_sub_pow_dvd_iff (A : k[X]) (a : k) (n : ℕ) :
    (X - C a) ^ n ∣ A ↔ X ^ n ∣ A.comp (X + C a) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.comp (X + C a), by simp [mul_comp, pow_comp]⟩
  · rintro ⟨q, hq⟩
    refine ⟨q.comp (X - C a), ?_⟩
    have h := congrArg (fun F => F.comp (X - C a)) hq
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
      pow_comp] at h
    exact h

/-- **Orders and divisibility.** -/
lemma le_order_sh_iff (A : k[X]) (a : k) (n : ℕ) :
    (n : ℕ∞) ≤ (sh a A).order ↔ (X - C a) ^ n ∣ A := by
  rw [le_order_iff_X_pow_dvd, sh, X_pow_dvd_coe_iff, X_sub_pow_dvd_iff]

lemma order_sh_pow_rootMult (A : k[X]) (a : k) :
    ((rootMultiplicity a A : ℕ) : ℕ∞) ≤ (sh a A).order :=
  (le_order_sh_iff A a _).2 (pow_rootMultiplicity_dvd A a)

lemma two_mul_le_add_iff {o : ℕ∞} {e : ℕ} : ((2 * e : ℕ) : ℕ∞) ≤ o + o ↔ (e : ℕ∞) ≤ o := by
  induction o using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

lemma two_mul_le_add_one_iff {o : ℕ∞} {e : ℕ} :
    ((2 * e : ℕ) : ℕ∞) ≤ o + o + 1 ↔ (e : ℕ∞) ≤ o := by
  induction o using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

lemma parity_top {x y : ℕ∞} (h : x + x = y + y + 1) : x = ⊤ ∧ y = ⊤ := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => exact ⟨rfl, rfl⟩
    | coe j =>
      rw [top_add] at h
      exact absurd (h.trans (by norm_cast)) (ENat.top_ne_natCast (j + j + 1))
  | coe i =>
    induction y using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe j => norm_cast at h; omega

/-- **F3′: no finite poles ⇒ `A + B·y`.** -/
theorem dvd_of_ordAt_le [IsAlgClosed k] (h2 : (2 : k) ≠ 0) {P : k[X]} (hsq : Squarefree P)
    {n A B : k[X]} (hn : n ≠ 0)
    (h : ∀ a b : k, b ^ 2 = P.eval a → ordAt P n 0 a b ≤ ordAt P A B a b) : n ∣ A ∧ n ∣ B := by
  classical
  have hloc : ∀ a : k, (X - C a) ^ rootMultiplicity a n ∣ A ∧
      (X - C a) ^ rootMultiplicity a n ∣ B := by
    intro a
    set e := rootMultiplicity a n
    have hne : (e : ℕ∞) ≤ (sh a n).order := order_sh_pow_rootMult n a
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (P.eval a) two_pos
    by_cases hb0 : b = 0
    · -- a Weierstrass point
      subst hb0
      have hPa : P.eval a = 0 := by rw [← hb]; simp
      have hW := h a 0 hb
      simp only [ordAt, ↓reduceIte, nrm, sh_sub, sh_mul, sh_pow, zero_pow two_ne_zero,
        zero_mul, sub_zero, PowerSeries.order_pow] at hW
      have hP1 : (sh a P).order = 1 := by
        have hm2 : ¬ 2 ≤ rootMultiplicity a P := fun h2' => by
          have hd := (le_rootMultiplicity_iff hsq.ne_zero).1 h2'
          rw [pow_two] at hd
          exact not_isUnit_X_sub_C a (hsq _ hd)
        have hge : ((1 : ℕ) : ℕ∞) ≤ (sh a P).order := (le_order_sh_iff P a 1).2 (by
          rw [pow_one]; exact dvd_iff_isRoot.2 hPa)
        have hlt : ¬ ((2 : ℕ) : ℕ∞) ≤ (sh a P).order := fun h' => hm2
          ((le_rootMultiplicity_iff hsq.ne_zero).2 ((le_order_sh_iff P a 2).1 h'))
        induction h : (sh a P).order using ENat.recTopCoe with
        | top => rw [h] at hlt; exact absurd le_top hlt
        | coe m => rw [h] at hge hlt; norm_cast at hge hlt ⊢; omega
      have h2e : ((2 * e : ℕ) : ℕ∞) ≤ (sh a A ^ 2 - sh a B ^ 2 * sh a P).order := by
        refine le_trans ?_ hW
        rw [two_nsmul]
        exact (two_mul_le_add_iff).2 hne
      set oA := (sh a A).order
      set oB := (sh a B).order
      have hoA : (sh a A ^ 2).order = oA + oA := by rw [pow_two, PowerSeries.order_mul]
      have hoB : (sh a B ^ 2 * sh a P).order = oB + oB + 1 := by
        rw [pow_two, PowerSeries.order_mul, PowerSeries.order_mul, hP1]
      have hgoal : (e : ℕ∞) ≤ oA ∧ (e : ℕ∞) ≤ oB := by
        by_cases hne' : oA + oA = oB + oB + 1
        · obtain ⟨hA, hB⟩ := parity_top hne'
          rw [hA, hB]; exact ⟨le_top, le_top⟩
        · have hne2 : (sh a A ^ 2).order ≠ (-(sh a B ^ 2 * sh a P)).order := by
            rw [PowerSeries.order_neg, hoA, hoB]; exact hne'
          have hord : (sh a A ^ 2 - sh a B ^ 2 * sh a P).order = (oA + oA) ⊓ (oB + oB + 1) := by
            rw [sub_eq_add_neg, PowerSeries.order_add_of_order_ne _ _ hne2, PowerSeries.order_neg,
              hoA, hoB]
          rw [hord, le_inf_iff] at h2e
          exact ⟨two_mul_le_add_iff.1 h2e.1, two_mul_le_add_one_iff.1 h2e.2⟩
      exact ⟨(le_order_sh_iff A a e).1 hgoal.1, (le_order_sh_iff B a e).1 hgoal.2⟩
    · -- a pair of points
      have hs := br_spec h2 P hb0 hb
      set Y := br P a b
      have h1 := h a b hb
      have h1' := h a (-b) (by rw [neg_sq]; exact hb)
      simp only [ordAt, hb0, neg_eq_zero, ↓reduceIte, sh, Polynomial.coe_zero, zero_comp,
        zero_mul, add_zero] at h1 h1'
      rw [br_neg h2 P hb0 hb] at h1'
      have hp : PowerSeries.X ^ e ∣ sh a A + sh a B * Y :=
        (le_order_iff_X_pow_dvd _ _).1 (hne.trans h1)
      have hm : PowerSeries.X ^ e ∣ sh a A - sh a B * Y := by
        have := (le_order_iff_X_pow_dvd _ _).1 (hne.trans h1')
        rwa [mul_neg, ← sub_eq_add_neg] at this
      have h2u : IsUnit (2 : PowerSeries k) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]; exact isUnit_iff_ne_zero.2 h2
      have hYu : IsUnit Y := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hs.2]; exact isUnit_iff_ne_zero.2 hb0
      have hA : PowerSeries.X ^ e ∣ sh a A := by
        have := dvd_add hp hm
        rw [show sh a A + sh a B * Y + (sh a A - sh a B * Y) = 2 * sh a A by ring] at this
        exact (h2u.dvd_mul_left).1 this
      have hB : PowerSeries.X ^ e ∣ sh a B := by
        have := dvd_sub hp hm
        rw [show sh a A + sh a B * Y - (sh a A - sh a B * Y) = (2 * Y) * sh a B by ring] at this
        exact ((h2u.mul hYu).dvd_mul_left).1 this
      exact ⟨(le_order_sh_iff A a e).1 ((le_order_iff_X_pow_dvd _ _).2 hA),
        (le_order_sh_iff B a e).1 ((le_order_iff_X_pow_dvd _ _).2 hB)⟩
  have hdvd : ∀ F : k[X], (∀ a, (X - C a) ^ rootMultiplicity a n ∣ F) → n ∣ F := by
    intro F hF
    by_cases hF0 : F = 0
    · rw [hF0]; exact dvd_zero _
    refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits n) hn (Multiset.le_iff_count.2 fun a => ?_)
    rw [count_roots, count_roots]
    exact (le_rootMultiplicity_iff hF0).2 (hF a)
  exact ⟨hdvd A fun a => (hloc a).1, hdvd B fun a => (hloc a).2⟩

/-- `ord_t A(a + t)` is the root multiplicity, for `A ≠ 0`. -/
lemma order_sh_eq (A : k[X]) (hA : A ≠ 0) (a : k) :
    (sh a A).order = (rootMultiplicity a A : ℕ∞) := by
  refine le_antisymm ?_ (order_sh_pow_rootMult A a)
  by_contra hlt
  push Not at hlt
  have h1 : ((rootMultiplicity a A + 1 : ℕ) : ℕ∞) ≤ (sh a A).order := by
    have := Order.add_one_le_of_lt hlt; exact_mod_cast this
  have := (le_rootMultiplicity_iff hA).2 ((le_order_sh_iff A a _).1 h1)
  omega

/-- **F2 (roots): the norm's roots are the zeros' `x`-coordinates**, when the finite orders are the
counts of a multiset `S` of points of `y² = P`. -/
theorem roots_nrm_eq [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {P A B : k[X]}
    (hN : nrm P A B ≠ 0) {S : Multiset (k × k)} (hS : ∀ s ∈ S, s.2 ^ 2 = P.eval s.1)
    (hord : ∀ a b : k, b ^ 2 = P.eval a → ordAt P A B a b = (S.count (a, b) : ℕ∞)) :
    (nrm P A B).roots = S.map Prod.fst := by
  ext a
  rw [count_roots]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (P.eval a) two_pos
  have hpts : ∀ s ∈ S, s.1 = a → s = (a, b) ∨ s = (a, -b) := by
    intro s hs hsa
    have h := hS s hs
    rw [hsa, ← hb] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
    · left; exact Prod.ext hsa h'
    · right; exact Prod.ext hsa h'
  have hcount : Multiset.count a (S.map Prod.fst) =
      if b = 0 then S.count (a, 0) else S.count (a, b) + S.count (a, -b) := by
    rw [Multiset.count_map]
    split_ifs with hb0
    · subst hb0
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun s hs => ?_
      constructor
      · intro h; rcases hpts s hs h.symm with h' | h' <;> simp [h']
      · intro h; rw [← h]
    · rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq,
        ← Multiset.card_add, Multiset.filter_add_filter, Multiset.card_add]
      have hnot : ∀ s : k × k, ¬ ((a, b) = s ∧ (a, -b) = s) := fun s ⟨h1, h1'⟩ => by
        have := congrArg Prod.snd (h1.trans h1'.symm)
        simp only at this
        exact hb0 (by
          have h3 : (2 : k) * b = 0 := by linear_combination this
          exact (mul_eq_zero.1 h3).resolve_left h2)
      rw [Multiset.filter_eq_nil.2 (fun s _ => hnot s), Multiset.card_zero, add_zero]
      congr 1
      refine Multiset.filter_congr fun s hs => ?_
      constructor
      · intro h; rcases hpts s hs h.symm with h' | h' <;> simp [h']
      · rintro (h | h) <;> rw [← h]
  have hord_a : (sh a (nrm P A B)).order =
      (if b = 0 then S.count (a, 0) else S.count (a, b) + S.count (a, -b) : ℕ) := by
    split_ifs with hb0
    · subst hb0
      have := hord a 0 hb
      simp only [ordAt, ↓reduceIte] at this
      rw [this]
    · rw [← ordAt_add_neg h2 P A B hb0 hb, hord a b hb, hord a (-b) (by rw [neg_sq, hb])]
      push_cast; rfl
  rw [hcount]
  rw [order_sh_eq _ hN] at hord_a
  exact_mod_cast hord_a

/-- **F2: the norm's degree is the number of zeros.** -/
theorem natDegree_nrm_eq_card [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {P A B : k[X]}
    (hN : nrm P A B ≠ 0) {S : Multiset (k × k)} (hS : ∀ s ∈ S, s.2 ^ 2 = P.eval s.1)
    (hord : ∀ a b : k, b ^ 2 = P.eval a → ordAt P A B a b = (S.count (a, b) : ℕ∞)) :
    (nrm P A B).natDegree = S.card := by
  have hroots := roots_nrm_eq h2 hN hS hord
  rw [← Multiset.card_map Prod.fst S, ← hroots, IsAlgClosed.card_roots_eq_natDegree]

/-- **F3 + F4: few zeros force the pattern.** If the finite orders of `A + B·y` are the counts of
`S` and `#S ≤ g` (`deg P = 2g + 1`), then `B = 0`, and the counts are symmetric under `y ↦ −y` and
even at Weierstrass points: `S` is a sum of `Q + ιQ` and `2W`. -/
theorem pattern_of_card_le [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ} {P A B : k[X]}
    (hPdeg : P.natDegree = 2 * g + 1) (hN : nrm P A B ≠ 0) {S : Multiset (k × k)}
    (hS : ∀ s ∈ S, s.2 ^ 2 = P.eval s.1)
    (hord : ∀ a b : k, b ^ 2 = P.eval a → ordAt P A B a b = (S.count (a, b) : ℕ∞))
    (hcard : S.card ≤ g) :
    B = 0 ∧ (∀ a b : k, b ^ 2 = P.eval a → S.count (a, b) = S.count (a, -b)) ∧
      (∀ a : k, P.eval a = 0 → Even (S.count (a, 0))) := by
  have hdeg := natDegree_nrm_eq_card h2 hN hS hord
  have hB : B = 0 := by
    by_contra hB0
    have hP0 : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPdeg; omega
    have hBP : (B ^ 2 * P).natDegree = 2 * B.natDegree + (2 * g + 1) := by
      rw [natDegree_mul (pow_ne_zero 2 hB0) hP0, natDegree_pow, hPdeg]
    have hA2 : (A ^ 2).natDegree = 2 * A.natDegree := natDegree_pow A 2
    have hgt : g < (nrm P A B).natDegree := by
      rw [nrm]
      rcases lt_or_gt_of_ne (show (A ^ 2).natDegree ≠ (B ^ 2 * P).natDegree by omega) with h | h
      · rw [natDegree_sub_eq_right_of_natDegree_lt h]; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega
    omega
  subst hB
  have hA : A ≠ 0 := fun h => hN (by simp [nrm, h])
  refine ⟨rfl, fun a b hb => ?_, fun a ha => ?_⟩
  · by_cases hb0 : b = 0
    · rw [hb0, neg_zero]
    · have h1 := hord a b hb
      have h1' := hord a (-b) (by rw [neg_sq, hb])
      simp only [ordAt, hb0, neg_eq_zero, ↓reduceIte, sh, Polynomial.coe_zero, zero_comp,
        zero_mul, add_zero] at h1 h1'
      exact_mod_cast h1.symm.trans h1'
  · have h1 := hord a 0 (by rw [ha]; ring)
    simp only [ordAt, ↓reduceIte, nrm, zero_pow two_ne_zero, zero_mul, sub_zero, sh_pow,
      PowerSeries.order_pow, order_sh_eq A hA a] at h1
    refine ⟨rootMultiplicity a A, ?_⟩
    have : ((S.count (a, 0) : ℕ) : ℕ∞) = ((2 * rootMultiplicity a A : ℕ) : ℕ∞) := by
      rw [← h1]; push_cast; rw [two_nsmul, two_mul]
    have := ENat.natCast_inj.1 this
    omega

end Risch.JacK.Mum
