import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration
import Risch.Lint.DroppedHyp

/-!
# ADR 0062: a Noetherian local ring whose maximal ideal is principal, with a non-nilpotent generator, is a DVR

Shared by Lemma 6 (the reduced tube, characteristic `p`) and Lemma 1 (normality): at a smooth point the maximal ideal
is principal. Mathlib's characterizations (`IsDiscreteValuationRing.TFAE`) assume a domain; the domain property comes
from Krull's intersection theorem: every nonzero element is `πⁿ·unit`, and `π` is not nilpotent.
-/

open IsLocalRing

namespace Risch.AlgC.M4

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- Every nonzero element is `πⁿ` times a unit. -/
theorem exists_pow_mul_unit (π : R) (hπ : maximalIdeal R = Ideal.span {π}) (x : R) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = π ^ n * u := by
  classical
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n, x ∉ maximalIdeal R ^ n := by
    by_contra h
    push Not at h
    have : x ∈ ⨅ i : ℕ, maximalIdeal R ^ i := Ideal.mem_iInf.2 h
    rw [hK, Ideal.mem_bot] at this
    exact hx this
  set n0 := Nat.find hex
  have hn0 : x ∉ maximalIdeal R ^ n0 := Nat.find_spec hex
  have hn0pos : n0 ≠ 0 := by
    intro h0; rw [h0, pow_zero, Ideal.one_eq_top] at hn0; exact hn0 Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn0pos
  have hxn : x ∈ maximalIdeal R ^ n := by
    by_contra h; exact Nat.find_min hex (by omega : n < n0) h
  rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxn
  obtain ⟨u, rfl⟩ := hxn
  refine ⟨n, u, ?_, rfl⟩
  by_contra hu
  have hum : u ∈ maximalIdeal R := (mem_maximalIdeal u).2 hu
  rw [hπ, Ideal.mem_span_singleton] at hum
  obtain ⟨w, rfl⟩ := hum
  apply hn0
  rw [hn, hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨w, by rw [pow_succ]; ring⟩

/-- **A Noetherian local ring whose maximal ideal is `(π)` with `π` not nilpotent is a domain.** -/
theorem isDomain_of_maximalIdeal_eq_span (π : R) (hπ : maximalIdeal R = Ideal.span {π}) (hnil : ¬ IsNilpotent π) :
    IsDomain R := by
  refine @NoZeroDivisors.to_isDomain R _ _ ⟨fun {x y} hxy => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨n, u, hu, rfl⟩ := exists_pow_mul_unit π hπ x h.1
  obtain ⟨m, v, hv, rfl⟩ := exists_pow_mul_unit π hπ y h.2
  apply hnil
  refine ⟨n + m, ?_⟩
  have : π ^ (n + m) * (u * v) = 0 := by rw [← hxy]; ring
  exact (hu.mul hv).mul_left_eq_zero.1 this

/-- **…and a discrete valuation ring.** -/
theorem isDVR_of_maximalIdeal_eq_span (π : R) (hπ : maximalIdeal R = Ideal.span {π}) (hnil : ¬ IsNilpotent π) :
    @IsDiscreteValuationRing R _ (isDomain_of_maximalIdeal_eq_span π hπ hnil) := by
  have := isDomain_of_maximalIdeal_eq_span π hπ hnil
  have hnf : ¬ IsField R := by
    rw [isField_iff_maximalIdeal_eq, hπ, Ideal.span_singleton_eq_bot]
    rintro rfl; exact hnil ⟨1, by simp⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 1 5).2 (⟨⟨π, hπ⟩⟩ : (maximalIdeal R).IsPrincipal)

end Risch.AlgC.M4
