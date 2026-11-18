import Risch.G5.IntBasis
import Risch.GCInt.Witnessed

/-!
# ADR 0038 P3b, part 1: `n`-th-root branches and specialized expansions

* `pow_eq_pow_unique`: two power series over a field of characteristic `0` with the same `n`-th
  power and the same nonzero constant term are equal.
* The specialization `ε′ = lmap σ ∘ ε` of a witnessed expansion at a root `z₀` of `μ` in a field
  `L` (`σ : ℚ(θ) → L`, `θ ↦ z₀`), and its order on `OC C`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- Uniqueness of the branch: `Uⁿ = Vⁿ`, `U(0) = V(0) ≠ 0` ⟹ `U = V` (characteristic `0`). -/
lemma pow_eq_pow_unique {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n)
    (U V : PowerSeries K) (h : U ^ n = V ^ n)
    (h0 : PowerSeries.constantCoeff U = PowerSeries.constantCoeff V)
    (hne : PowerSeries.constantCoeff U ≠ 0) : U = V := by
  have hg := Commute.geom_sum₂_mul (Commute.all U V) n
  rw [h, sub_self] at hg
  have hc : PowerSeries.constantCoeff (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) ≠ 0 := by
    rw [map_sum]
    simp only [map_mul, map_pow, ← h0]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ hne)
  have hu : IsUnit (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hc)
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 hg)

/-- `k ≤ orderTop s` iff every coefficient below `k` vanishes. -/
lemma le_orderTop_iff {R : Type*} [Zero R] (s : LaurentSeries R) (k : ℤ) :
    (k : WithTop ℤ) ≤ s.orderTop ↔ ∀ i : ℤ, i < k → s.coeff i = 0 := by
  constructor
  · intro h i hi
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hs : s ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hlt; exact absurd hlt (not_lt.2 le_top)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs] at hlt
    exact hs (HahnSeries.coeff_order_eq_zero.1 (h _ (by exact_mod_cast hlt)))

lemma le_orderTop_lmap {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (s : LaurentSeries R)
    (k : ℤ) (h : (k : WithTop ℤ) ≤ s.orderTop) : (k : WithTop ℤ) ≤ (lmap ρ s).orderTop := by
  rw [le_orderTop_iff] at h ⊢
  intro i hi
  rw [lmap_coeff, h i hi, map_zero]

section Spec

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}
  {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))} {P : Ideal (OC C)}
  (hv : IsPlaceValuation C ε P) {L : Type*} [Field L] (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L)

include hv in
lemma spec_ge_of_mem (z : OC C) (k : ℕ) (hz : z ∈ P ^ k) :
    ((k : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  by_cases h0 : ε z.1 = 0
  · rw [RingHom.comp_apply, h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
  rcases (hv z k).1 hz with h | h
  · exact absurd h h0
  · refine le_orderTop_lmap σ _ _ ?_
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast h

include hv in
lemma spec_nonneg (z : OC C) : ((0 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  have := spec_ge_of_mem hv σ z 0 (by simp)
  simpa using this

include hv in
/-- Outside `P`, the specialized order is `0` (`P` is maximal, and `{ord ε′ ≥ 1}` is a proper ideal
containing it). -/
lemma spec_eq_zero_of_not_mem (hP : P.IsMaximal) (a : OC C) (ha : a ∉ P) :
    ((lmap σ).comp ε a.1).orderTop = 0 := by
  obtain ⟨r, q, hq, hrq⟩ := hP.exists_inv ha
  have h1 := congrArg (fun u : OC C => ((lmap σ).comp ε u.1).orderTop) hrq
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, map_add, map_mul,
    map_one, HahnSeries.orderTop_one] at h1
  have hr := spec_nonneg hv σ r
  have hq1 := spec_ge_of_mem hv σ q 1 (by rwa [pow_one])
  have ha0 := spec_nonneg hv σ a
  by_contra hne
  have ha1 : ((1 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε a.1).orderTop := by
    rcases eq_or_lt_of_le ha0 with h | h
    · exact absurd h.symm hne
    · revert h
      cases ((lmap σ).comp ε a.1).orderTop with
      | top => intro _; exact le_top
      | coe m => intro h; exact_mod_cast (show (1 : ℤ) ≤ m by exact_mod_cast h)
  have hprod : ((1 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε r.1 * (lmap σ).comp ε a.1).orderTop := by
    rw [HahnSeries.orderTop_mul]
    calc ((1 : ℤ) : WithTop ℤ) = 0 + ((1 : ℤ) : WithTop ℤ) := by simp
      _ ≤ _ := add_le_add (by simpa using hr) ha1
  have hsum := le_trans (le_min hprod hq1) HahnSeries.min_orderTop_le_orderTop_add
  simp only [RingHom.comp_apply] at hsum h1
  rw [h1] at hsum
  exact absurd hsum (by simp)


include hv in
/-- **Membership in `Pᵏ` from the specialized order**, given an element `t` of specialized order
`1`. (`{ord ε′ ≥ 1}` is `P`; `(t) = P·J` with `J ⊄ P`; peel `t` off with an `s ∈ J ∖ P`.) -/
theorem mem_pow_iff_spec (hP : P.IsPrime) (hP0 : P ≠ ⊥) (t : OC C)
    (ht : ((lmap σ).comp ε t.1).orderTop = ((1 : ℤ) : WithTop ℤ)) :
    ∀ (k : ℕ) (z : OC C), z ∈ P ^ k ↔ ((k : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  have hmax : P.IsMaximal := hP.isMaximal hP0
  have hmemP : ∀ a : OC C, ((1 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε a.1).orderTop → a ∈ P := by
    intro a ha
    by_contra hn
    rw [spec_eq_zero_of_not_mem hv σ hmax a hn] at ha
    exact absurd ha (by simp)
  have htP : t ∈ P := hmemP t (by rw [ht])
  have htP2 : t ∉ P ^ 2 := by
    intro h
    have := spec_ge_of_mem hv σ t 2 h
    rw [ht] at this
    exact absurd this (by simp)
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {t} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 htP)
  have hJP : ¬ J ≤ P := by
    intro hle
    apply htP2
    have : Ideal.span {t} ≤ P ^ 2 := by rw [hJ, sq]; exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self t)
  obtain ⟨s, hsJ, hsP⟩ := Set.not_subset.1 hJP
  have hs0 := spec_eq_zero_of_not_mem hv σ hmax s hsP
  intro k
  induction k with
  | zero => intro z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff];
            exact spec_nonneg hv σ z
  | succ k ih =>
    intro z
    constructor
    · intro hz; exact_mod_cast spec_ge_of_mem hv σ z (k + 1) hz
    · intro hz
      have hzP : z ∈ P := hmemP z (le_trans (by exact_mod_cast (show (1 : ℤ) ≤ (k : ℤ) + 1 by omega)) hz)
      have hsz : s * z ∈ Ideal.span {t} := by
        rw [hJ, mul_comm s z]; exact Ideal.mul_mem_mul hzP hsJ
      obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton'.1 hsz
      have hOT : ((lmap σ).comp ε t.1).orderTop + ((lmap σ).comp ε z'.1).orderTop =
          ((lmap σ).comp ε s.1).orderTop + ((lmap σ).comp ε z.1).orderTop := by
        rw [← HahnSeries.orderTop_mul, ← HahnSeries.orderTop_mul, ← map_mul, ← map_mul]
        congr 2
        rw [mul_comm]
        exact congrArg Subtype.val hz'
      rw [ht, hs0, zero_add] at hOT
      have hz'k : ((k : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z'.1).orderTop := by
        revert hOT hz
        cases ((lmap σ).comp ε z'.1).orderTop with
        | top => intros; exact le_top
        | coe m =>
          intro hz hOT
          rw [← hOT] at hz
          have : ((k : ℤ) + 1 : ℤ) ≤ 1 + m := by exact_mod_cast hz
          exact_mod_cast (show (k : ℤ) ≤ m by omega)
      have hz'P : z' ∈ P ^ k := (ih z').2 hz'k
      have hmem : s * z ∈ P ^ (k + 1) := by
        rw [← hz', pow_succ', mul_comm z' t]; exact Ideal.mul_mem_mul htP hz'P
      rcases Ideal.IsPrime.mul_mem_pow P hmem with h | h
      · exact absurd h hsP
      · exact h

end Spec

end Risch.G5
