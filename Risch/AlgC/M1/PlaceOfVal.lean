import Risch.AlgC.M1.PrinThm

/-!
# ADR 0054 stage M1e: a valuation of `FF D` is a place (for M1-S18)

`exists_place_of_val`: a valuation `V` of `FF D` with values in `ℤₘ₀`, at most `1` on `ℚ[x]` and
nontrivial, is `v_P ^ k` (`k ≥ 1`) for the height-one prime `P = {z ∈ O_D : V z < 1}`. The proof:
`O_D` lies in `V`'s valuation ring (integral elements), so the localization at `P` does too; a
localization of a Dedekind domain at a height-one prime is a valuation ring of Krull dimension one,
so the two valuation rings agree (`ValuationSubring.eq_of_le_of_ne_top`) and the valuations are
equivalent; a uniformizer gives `k`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

section
variable {D : Curve} [Fact (Irreducible D.toPolyK)]

/-- An element integral over a subring where `V ≤ 1` has `V ≤ 1`. -/
lemma val_le_one_of_integral (V : Valuation (FF D) (WithZero (Multiplicative ℤ)))
    (hpoly : ∀ p : ℚ[X], V (algebraMap ℚ[X] (FF D) p) ≤ 1) (z : FF D)
    (hz : IsIntegral ℚ[X] z) : V z ≤ 1 := by
  obtain ⟨p, hpm, hpz⟩ := hz
  by_contra hgt
  push Not at hgt
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hpm h0, eval₂_one] at hpz
    exact one_ne_zero hpz
  rw [hpm.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at hpz
  have heq : z ^ n = -∑ i ∈ Finset.range n, eval₂ (algebraMap ℚ[X] (FF D)) z (C (p.coeff i) * X ^ i) :=
    eq_neg_of_add_eq_zero_left hpz
  have hle : V (z ^ n) ≤ V z ^ (n - 1) := by
    rw [heq, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, Valuation.map_mul, Valuation.map_pow]
    have hi' := Finset.mem_range.1 hi
    calc V (algebraMap ℚ[X] (FF D) (p.coeff i)) * V z ^ i ≤ 1 * V z ^ (n - 1) :=
          mul_le_mul' (hpoly _) (pow_le_pow_right₀ hgt.le (by omega))
      _ = V z ^ (n - 1) := one_mul _
  rw [Valuation.map_pow] at hle
  have h1 : V z ^ (n - 1) < V z ^ n := pow_lt_pow_right₀ hgt (by omega)
  exact absurd hle (not_le.2 h1)

lemma lt_one_mul {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

set_option synthInstance.maxHeartbeats 80000 in
/-- **A valuation of `FF D` is a place.** -/
theorem exists_place_of_val (V : Valuation (FF D) (WithZero (Multiplicative ℤ)))
    (hpoly : ∀ p : ℚ[X], V (algebraMap ℚ[X] (FF D) p) ≤ 1) (hnt : ∃ a : FF D, a ≠ 0 ∧ V a ≠ 1) :
    ∃ (P : HeightOneSpectrum (OC D)) (k : ℕ), 1 ≤ k ∧
      (∀ a : FF D, V a = (P.valuation (FF D) a) ^ k) ∧
      ∀ z : OC D, V (algebraMap (OC D) (FF D) z) < 1 → z ∈ P.asIdeal := by
  classical
  have hOC : ∀ z : OC D, V (algebraMap (OC D) (FF D) z) ≤ 1 := fun z =>
    val_le_one_of_integral V hpoly _ z.2
  -- the prime
  let P0 : Ideal (OC D) :=
    { carrier := {z | V (algebraMap (OC D) (FF D) z) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (V.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hz ⊢
        exact lt_one_mul (hOC c) hz }
  have hP0 : ∀ z, z ∈ P0 ↔ V (algebraMap (OC D) (FF D) z) < 1 := fun z => Iff.rfl
  have hprime : P0.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have := (hP0 1).1 (htop ▸ Submodule.mem_top)
      simp at this
    · rw [hP0, map_mul, Valuation.map_mul] at hab
      by_contra hno
      push Not at hno
      rw [hP0, hP0] at hno
      have ha1 : V (algebraMap (OC D) (FF D) a) = 1 := le_antisymm (hOC a) (not_lt.1 hno.1)
      have hb1 : V (algebraMap (OC D) (FF D) b) = 1 := le_antisymm (hOC b) (not_lt.1 hno.2)
      rw [ha1, hb1, one_mul] at hab
      exact lt_irrefl _ hab
  have hne : P0 ≠ ⊥ := by
    obtain ⟨a, ha0, ha1⟩ := hnt
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (OC D) a
    have hd0 : algebraMap (OC D) (FF D) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (OC D) (FF D))).2 (nonZeroDivisors.ne_zero hd)
    have hn0 : algebraMap (OC D) (FF D) n ≠ 0 := by
      intro h0; apply ha0; rw [h0, zero_div]
    by_contra hbot
    have hall : ∀ z : OC D, z ≠ 0 → V (algebraMap (OC D) (FF D) z) = 1 := fun z hz =>
      le_antisymm (hOC z) (not_lt.1 fun hlt => hz (by rw [← Submodule.mem_bot (R := OC D), ← hbot]; exact hlt))
    apply ha1
    rw [Valuation.map_div, hall n (fun h => hn0 (by rw [h, map_zero])),
      hall d (fun h => hd0 (by rw [h, map_zero])), div_one]
  let P : HeightOneSpectrum (OC D) := ⟨P0, hprime, hne⟩
  -- the valuation rings agree
  have hle : HeightOneSpectrum.valuationSubringAtPrime (FF D) P ≤ V.valuationSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    rw [Valuation.mem_valuationSubring_iff]
    have hs1 : V (algebraMap (OC D) (FF D) s) = 1 := le_antisymm (hOC s) (not_lt.1 fun hlt => hs hlt)
    rw [Valuation.map_mul, Valuation.map_inv, hs1, inv_one, mul_one]
    exact hOC a
  have htop : V.valuationSubring ≠ ⊤ := by
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    obtain ⟨a, ha0, ha1⟩ := hnt
    exact ⟨a, (V.ne_zero_iff).2 ha0, ha1⟩
  have hsub := ValuationSubring.eq_of_le_of_ne_top _ hle htop
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hsub
  have hequiv := (Valuation.isEquiv_iff_valuationSubring _ _).2 hsub
  -- a uniformizer
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer (FF D) P
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hVπ : V π < 1 := hequiv.lt_one_iff_lt_one.1 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  have hVπ0 : V π ≠ 0 := (V.ne_zero_iff).2 hπ0
  set kz := -WithZero.log (V π) with hkz
  have hVπe : V π = WithZero.exp (-kz) := by rw [hkz, neg_neg, WithZero.exp_log hVπ0]
  have hk1 : 1 ≤ kz := by
    have := hVπ; rw [hVπe, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this; omega
  refine ⟨P, kz.toNat, by omega, fun a => ?_, fun z hz => hz⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero, zero_pow (by omega)]
  have hPa0 : P.valuation (FF D) a ≠ 0 := ((P.valuation (FF D)).ne_zero_iff).2 ha
  set j := WithZero.log (P.valuation (FF D) a) with hj
  have hPa : P.valuation (FF D) a = WithZero.exp j := (WithZero.exp_log hPa0).symm
  have hb : P.valuation (FF D) (a * π ^ j) = 1 := by
    rw [Valuation.map_mul, map_zpow₀, hPa, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have hVb := (hequiv.eq_one_iff_eq_one).1 hb
  rw [Valuation.map_mul, map_zpow₀, hVπe, ← WithZero.exp_zsmul] at hVb
  have hVa0 : V a ≠ 0 := (V.ne_zero_iff).2 ha
  rw [← WithZero.exp_log hVa0, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hVb
  rw [← WithZero.exp_log hVa0, hPa, ← WithZero.exp_nsmul, WithZero.exp_inj]
  have hk0 : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
  simp only [smul_eq_mul] at hVb
  rw [nsmul_eq_mul, hk0]
  linear_combination hVb

end

end Risch.AlgC.M1
