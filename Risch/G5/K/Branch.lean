import Risch.G5.K.IntBasis
import Risch.G5.Base.Branch
import Risch.GCInt.Witnessed

/-!
# K0-3 (G5 `Branch` over `K`), ADR 0038 P3b, part 1: `n`-th-root branches and specialized expansions

* `pow_eq_pow_unique`: two power series over a field of characteristic `0` with the same `n`-th
  power and the same nonzero constant term are equal.
* The specialization `ε′ = lmap σ ∘ ε` of a witnessed expansion at a root `z₀` of `μ` in a field
  `L` (`σ : K(θ) → L`, `θ ↦ z₀`), and its order on `OC C`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-! `pow_eq_pow_unique`, `le_orderTop_iff`, `le_orderTop_lmap` are generic in `main` (`Risch.G5`)
and are reused. -/

section Spec

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {w : (PlaceWK K W)}
  {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))} {P : Ideal (OC C)}
  (hv : Risch.GC.K.IsPlaceValuation C ε P) {L : Type*} [Field L] (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L)

include hv in
lemma spec_ge_of_memK (z : OC C) (k : ℕ) (hz : z ∈ P ^ k) :
    ((k : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  by_cases h0 : ε z.1 = 0
  · rw [RingHom.comp_apply, h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
  rcases (hv z k).1 hz with h | h
  · exact absurd h h0
  · refine le_orderTop_lmap σ _ _ ?_
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast h

include hv in
lemma spec_nonnegK (z : OC C) : ((0 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  have := spec_ge_of_memK hv σ z 0 (by simp)
  simpa using this

include hv in
/-- Outside `P`, the specialized order is `0` (`P` is maximal, and `{Risch.GC.K.ord ε′ ≥ 1}` is a proper ideal
containing it). -/
lemma spec_eq_zero_of_not_memK (hP : P.IsMaximal) (a : OC C) (ha : a ∉ P) :
    ((lmap σ).comp ε a.1).orderTop = 0 := by
  obtain ⟨r, q, hq, hrq⟩ := hP.exists_inv ha
  have h1 := congrArg (fun u : OC C => ((lmap σ).comp ε u.1).orderTop) hrq
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, map_add, map_mul,
    map_one, HahnSeries.orderTop_one] at h1
  have hr := spec_nonnegK hv σ r
  have hq1 := spec_ge_of_memK hv σ q 1 (by rwa [pow_one])
  have ha0 := spec_nonnegK hv σ a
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
`1`. (`{Risch.GC.K.ord ε′ ≥ 1}` is `P`; `(t) = P·J` with `J ⊄ P`; peel `t` off with an `s ∈ J ∖ P`.) -/
theorem mem_pow_iff_specK (hP : P.IsPrime) (hP0 : P ≠ ⊥) (t : OC C)
    (ht : ((lmap σ).comp ε t.1).orderTop = ((1 : ℤ) : WithTop ℤ)) :
    ∀ (k : ℕ) (z : OC C), z ∈ P ^ k ↔ ((k : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε z.1).orderTop := by
  have hmax : P.IsMaximal := hP.isMaximal hP0
  have hmemP : ∀ a : OC C, ((1 : ℤ) : WithTop ℤ) ≤ ((lmap σ).comp ε a.1).orderTop → a ∈ P := by
    intro a ha
    by_contra hn
    rw [spec_eq_zero_of_not_memK hv σ hmax a hn] at ha
    exact absurd ha (by simp)
  have htP : t ∈ P := hmemP t (by rw [ht])
  have htP2 : t ∉ P ^ 2 := by
    intro h
    have := spec_ge_of_memK hv σ t 2 h
    rw [ht] at this
    exact absurd this (by simp)
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {t} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 htP)
  have hJP : ¬ J ≤ P := by
    intro hle
    apply htP2
    have : Ideal.span {t} ≤ P ^ 2 := by rw [hJ, sq]; exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self t)
  obtain ⟨s, hsJ, hsP⟩ := Set.not_subset.1 hJP
  have hs0 := spec_eq_zero_of_not_memK hv σ hmax s hsP
  intro k
  induction k with
  | zero => intro z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff];
            exact spec_nonnegK hv σ z
  | succ k ih =>
    intro z
    constructor
    · intro hz; exact_mod_cast spec_ge_of_memK hv σ z (k + 1) hz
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

end Risch.G5.K
