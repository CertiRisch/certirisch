import Risch.G5.Base.Branch

/-! Moved verbatim from `Risch.G5.OrderBranch` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

/-- A Laurent series of nonnegative order is a power series. -/
lemma eq_ofPS_of_nonneg {R : Type*} [Semiring R] (s : LaurentSeries R)
    (h : ((0 : ℤ) : WithTop ℤ) ≤ s.orderTop) :
    s = HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => s.coeff n) := by
  ext i
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  · rw [(le_orderTop_iff s 0).1 h i hi, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega

lemma rescale_C' {R : Type*} [CommSemiring R] (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale]
  rcases n with _ | n <;> simp [PowerSeries.coeff_C]

lemma ofPS_coeff_neg {R : Type*} [Semiring R] (u : PowerSeries R) (i : ℤ) (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ R u).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

lemma lmap_ofPS {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (s : PowerSeries R) :
    lmap ρ (HahnSeries.ofPowerSeries ℤ R s) = HahnSeries.ofPowerSeries ℤ S (PowerSeries.map ρ s) := by
  ext i
  rw [lmap_coeff]
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
  · rw [ofPS_coeff_neg _ _ hi, ofPS_coeff_neg _ _ hi, map_zero]

/-- `k ≤ ord (ofPS S)` iff the first `k` coefficients of `S` vanish. -/
lemma le_orderTop_ofPS_iff {R : Type*} [Semiring R] (S : PowerSeries R) (k : ℕ) :
    (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ R S).orderTop ↔
      ∀ i < k, PowerSeries.coeff i S = 0 := by
  rw [le_orderTop_iff]
  constructor
  · intro h i hi
    have := h (i : ℤ) (by exact_mod_cast hi)
    rwa [LaurentSeries.coeff_coe_powerSeries] at this
  · intro h i hi
    rcases le_or_gt 0 i with hi0 | hi0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact h n (by exact_mod_cast hi)
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      simp only [Nat.castOrderEmbedding_apply] at hn
      omega

section Internal

variable {p : ℕ} [Fact p.Prime]

end Internal

end Risch.G5
