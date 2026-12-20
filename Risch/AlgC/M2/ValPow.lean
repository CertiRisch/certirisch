import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Risch.Lint.DroppedHyp

/-!
# ADR 0058 part A, S3: valuations dominating a height-one prime (for M2-S7a)

`valuation_eq_pow_of_le_one`: a `ℤ`-valued valuation `w` on the fraction field of a Dedekind domain
`A`, `≤ 1` on `A`, whose elements of `A` with `w < 1` are exactly the height-one prime `v`, is
`v`'s valuation to a power `e ≥ 1` (`e` read off a uniformizer; `w = 1` where `v`'s valuation is
`1`, by `exists_primeCompl_mul_eq_of_integer`).
-/

namespace Risch.AlgC.M2

open IsDedekindDomain WithZero

/-- Helper: if `w` agrees with the `v`-adic valuation on membership in `v`, then `w z = 1`
whenever `v.valuation z = 1`. -/
theorem vp_eq_one_of_valuation_eq_one {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] (v : HeightOneSpectrum A)
    (w : Valuation F (WithZero (Multiplicative ℤ)))
    (hle : ∀ a : A, w (algebraMap A F a) ≤ 1)
    (hP : ∀ a : A, w (algebraMap A F a) < 1 ↔ a ∈ v.asIdeal)
    (z : F) (hz : v.valuation F z = 1) : w z = 1 := by
  have hw1 : ∀ a : A, a ∉ v.asIdeal → w (algebraMap A F a) = 1 := fun a ha =>
    le_antisymm (hle a) (not_lt.mp fun h => ha ((hP a).mp h))
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer z hz.le
  have hd : (d : A) ∉ v.asIdeal := d.prop
  have hn : n ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := F), ← hnd, map_mul, hz,
      (v.valuation_eq_one_iff_notMem (K := F)).mpr hd, mul_one]
  have := congrArg w hnd
  rw [map_mul, hw1 _ hd, hw1 _ hn, mul_one] at this
  exact this

/-- A valuation on the fraction field of a Dedekind domain that is `≤ 1` on `A` and whose
"maximal ideal" in `A` is the height-one prime `v` is a power of `v`'s valuation. -/
theorem valuation_eq_pow_of_le_one {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] (v : HeightOneSpectrum A)
    (w : Valuation F (WithZero (Multiplicative ℤ)))
    (hle : ∀ a : A, w (algebraMap A F a) ≤ 1)
    (hP : ∀ a : A, w (algebraMap A F a) < 1 ↔ a ∈ v.asIdeal) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ z : F, w z = v.valuation F z ^ e := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπv : v.valuation F (algebraMap A F π) = exp (-1 : ℤ) := by
    rw [v.valuation_of_algebraMap, hπ]
  have hπ0 : π ≠ 0 := by
    rintro rfl; simp only [map_zero] at hπ; exact exp_ne_zero hπ.symm
  have hπmem : π ∈ v.asIdeal := by
    rw [← v.intValuation_lt_one_iff_mem, hπ]; simp
  have hwπ0 : w (algebraMap A F π) ≠ 0 := by
    simpa using hπ0
  have hlt := (hP π).mpr hπmem
  set k := log (w (algebraMap A F π))
  have hk : w (algebraMap A F π) = exp k := (exp_log hwπ0).symm
  have hkneg : k < 0 := by
    rw [hk, ← exp_zero, exp_lt_exp] at hlt; exact hlt
  refine ⟨(-k).toNat, by omega, fun z => ?_⟩
  have he : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  by_cases hz : z = 0
  · subst hz; rw [map_zero, map_zero, zero_pow (by omega)]
  have hvz : v.valuation F z ≠ 0 := by simpa using hz
  set j := log (v.valuation F z)
  have hj : v.valuation F z = exp j := (exp_log hvz).symm
  have hu : v.valuation F (z * algebraMap A F π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπv, ← exp_zsmul, ← exp_add, exp_eq_one, smul_eq_mul]; ring
  have hwu := vp_eq_one_of_valuation_eq_one v w hle hP _ hu
  rw [map_mul, map_zpow₀, hk, ← exp_zsmul] at hwu
  rw [eq_inv_of_mul_eq_one_left hwu, inv_exp, hj, ← exp_nsmul, exp_inj, smul_eq_mul,
    nsmul_eq_mul, he]
  ring

end Risch.AlgC.M2
