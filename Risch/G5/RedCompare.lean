import Risch.G5.RedCoords

/-!
# G5c milestone 2 (C2-br): an additive order with centre `v` is a multiple of `ord_v`

On a Dedekind domain `R` with a height-one prime `v`: if `φ : R → ℤ` is additive on nonzero
products and vanishes off `v`, then `φ(a) = φ(ϖ)·ord_v(a)` for every nonzero `a`, where `ϖ ∈ v \ v²`
(`eq_mul_ordV`). Proof (as GC's `comap_le_placeIdeal_pow`): `(ϖ) = v·J` with `J ⊄ v`; for
`a ∈ v` and `s ∈ J \ v`, `a·s = a′·ϖ` with `ord_v(a′) = ord_v(a) − 1`; induction on `ord_v(a)`.
-/

namespace Risch.G5

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)

/-- `ord_v` on `R`, as an integer. -/
noncomputable def ordInt (a : R) : ℤ := -WithZero.log (v.intValuation a)

lemma ordInt_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : ordInt v (a * b) = ordInt v a + ordInt v b := by
  rw [ordInt, ordInt, ordInt, map_mul, WithZero.log_mul (v.intValuation_ne_zero a ha)
    (v.intValuation_ne_zero b hb)]
  ring

lemma ordInt_eq_zero_iff {a : R} (ha : a ≠ 0) : ordInt v a = 0 ↔ a ∉ v.asIdeal := by
  rw [← HeightOneSpectrum.intValuation_eq_one_iff, ordInt, neg_eq_zero]
  constructor
  · intro h; rw [← WithZero.exp_log (v.intValuation_ne_zero a ha), h]; rfl
  · intro h; rw [h]; rfl

lemma ordInt_nonneg {a : R} (ha : a ≠ 0) : 0 ≤ ordInt v a := by
  have h := v.intValuation_le_one a
  rw [← WithZero.exp_log (v.intValuation_ne_zero a ha), ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  rw [ordInt]; omega

lemma ordInt_ge_iff {a : R} (ha : a ≠ 0) (m : ℕ) : (m : ℤ) ≤ ordInt v a ↔ a ∈ v.asIdeal ^ m := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← WithZero.exp_log (v.intValuation_ne_zero a ha),
    WithZero.exp_le_exp, ordInt]
  omega

lemma ordInt_uniformizer {ϖ : R} (hϖ : ϖ ∈ v.asIdeal) (hϖ2 : ϖ ∉ v.asIdeal ^ 2) : ordInt v ϖ = 1 := by
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ2 (Ideal.zero_mem _)
  have h1 := (ordInt_ge_iff v hϖ0 1).2 (by rwa [pow_one])
  have h2 : ¬ ((2 : ℕ) : ℤ) ≤ ordInt v ϖ := fun h => hϖ2 ((ordInt_ge_iff v hϖ0 2).1 h)
  push_cast at h1 h2
  omega

/-- **An additive order with centre `v` is `φ(ϖ)·ord_v`.** -/
theorem eq_mul_ordV (φ : R → ℤ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b)
    (hzero : ∀ a, a ≠ 0 → a ∉ v.asIdeal → φ a = 0) {ϖ : R} (hϖ : ϖ ∈ v.asIdeal)
    (hϖ2 : ϖ ∉ v.asIdeal ^ 2) : ∀ a : R, a ≠ 0 → φ a = φ ϖ * ordInt v a := by
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ2 (Ideal.zero_mem _)
  have hϖ1 := ordInt_uniformizer v hϖ hϖ2
  -- `(ϖ) = v·J` with `J ⊄ v`
  obtain ⟨J, hJ⟩ : v.asIdeal ∣ Ideal.span {ϖ} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hϖ)
  have hJv : ¬ J ≤ v.asIdeal := by
    intro hle
    apply hϖ2
    rw [pow_two]
    exact Ideal.mul_mono_right hle (hJ ▸ Ideal.mem_span_singleton_self ϖ)
  obtain ⟨s, hsJ, hsv⟩ := IsConcreteLE.not_le_iff_exists.1 hJv
  have hs0 : s ≠ 0 := by rintro rfl; exact hsv (Ideal.zero_mem _)
  have hφs : φ s = 0 := hzero s hs0 hsv
  have hos : ordInt v s = 0 := (ordInt_eq_zero_iff v hs0).2 hsv
  -- induction on `ord_v`
  suffices H : ∀ N : ℕ, ∀ a : R, a ≠ 0 → ordInt v a = N → φ a = φ ϖ * ordInt v a from
    fun a ha => H (ordInt v a).toNat a ha (Int.toNat_of_nonneg (ordInt_nonneg v ha)).symm
  intro N
  induction N with
  | zero =>
    intro a ha hN
    rw [hN, Nat.cast_zero, mul_zero]
    exact hzero a ha ((ordInt_eq_zero_iff v ha).1 hN)
  | succ N ih =>
    intro a ha hN
    have hav : a ∈ v.asIdeal := by
      by_contra h; rw [(ordInt_eq_zero_iff v ha).2 h] at hN; omega
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 (hJ ▸ Ideal.mul_mem_mul hav hsJ : a * s ∈ _)
    have ha'0 : a' ≠ 0 := by
      rintro rfl; rw [zero_mul] at ha'; exact mul_ne_zero ha hs0 ha'.symm
    have hord : ordInt v a' = N := by
      have := congrArg (ordInt v) ha'
      rw [ordInt_mul v ha'0 hϖ0, ordInt_mul v ha hs0, hos, hϖ1, hN] at this
      push_cast at this; omega
    have h1 := congrArg φ ha'
    rw [hmul _ _ ha'0 hϖ0, hmul _ _ ha hs0, hφs, ih a' ha'0 hord, hord] at h1
    rw [hN]; push_cast; linarith

end Risch.G5
