import Risch.GC.C5.RedHom
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# ADR 0065 C5c-3: the `q`-integral rationals are a DVR (risk S3 of the design review, §19.24)

C5a's `Zq q` (rationals whose denominator is prime to `q`) is the localization of `ℤ` at the complement of `(q)`
(`isLocalization_Zq`), so it is a discrete valuation ring and in particular a principal ideal ring. The sections squeeze
needs this for `Module.free_of_finite_type_torsion_free'` over `Zq`.
-/

namespace Risch.GC.C5c

open Risch.GC.C5

variable (q : ℕ) [Fact q.Prime]

instance isPrime_span_q : (Ideal.span {(q : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.1 (Fact.out : q.Prime)).ne_zero).2
    (Nat.prime_iff_prime_int.1 (Fact.out : q.Prime))

/-- `Zq q` is the localization of `ℤ` at the prime `(q)`. -/
theorem isLocalization_Zq : IsLocalization.AtPrime (Zq q) (Ideal.span {(q : ℤ)}) := by
  have hmem : ∀ m : ℤ, m ∈ (Ideal.span {(q : ℤ)}).primeCompl ↔ ¬ (q : ℤ) ∣ m := fun m => by
    rw [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff, SetLike.mem_coe,
      Ideal.mem_span_singleton]
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · -- units
    have hy : ¬ (q : ℤ) ∣ (y : ℤ) := (hmem y).1 y.2
    have hy0 : ((y : ℤ) : ℚ) ≠ 0 := by
      rintro h; exact hy (by rw [Int.cast_eq_zero.1 h]; exact dvd_zero _)
    refine isUnit_iff_exists_inv.2 ⟨⟨((y : ℤ) : ℚ)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_Zq, Rat.inv_intCast_den]
      split_ifs with h
      · simp
      · have : ((y : ℤ).natAbs : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd; exact hy (Int.natCast_dvd.2 hd)
        exact this
    · change ((y : ℤ) : ℚ) * ((y : ℤ) : ℚ)⁻¹ = 1
      exact mul_inv_cancel₀ hy0
  · -- surjectivity
    have hd : ((z : ℚ).den : ZMod q) ≠ 0 := (mem_Zq q).1 z.2
    have hdq : ¬ (q : ℤ) ∣ ((z : ℚ).den : ℤ) := by
      intro h; exact hd ((ZMod.natCast_eq_zero_iff _ _).2 (Int.natCast_dvd_natCast.1 h))
    refine ⟨((z : ℚ).num, ⟨((z : ℚ).den : ℤ), (hmem _).2 hdq⟩), Subtype.ext ?_⟩
    change (z : ℚ) * (((z : ℚ).den : ℤ) : ℚ) = ((z : ℚ).num : ℚ)
    rw [Int.cast_natCast, Rat.mul_den_eq_num]
  · -- injectivity
    refine ⟨1, ?_⟩
    have : (x : ℚ) = y := by simpa using congrArg Subtype.val h
    rw [Int.cast_inj.1 this]

instance isDiscreteValuationRing_Zq : IsDiscreteValuationRing (Zq q) := by
  have hq : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out : q.Prime)
  have := isLocalization_Zq q
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hq.ne_zero) (Zq q)

instance isPrincipalIdealRing_Zq : IsPrincipalIdealRing (Zq q) := inferInstance

end Risch.GC.C5c
