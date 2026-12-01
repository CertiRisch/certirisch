import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M1.PlaceOfVal
import Risch.AlgC.M1.DPlaceOver

/-!
# ADR 0058 part B, B3: M2-S25K, 1: a `DPlace` that sees `FF(C_K)` lies over a `K`-place

Milestone 1's `exists_place_of_val` and `dplace_over` (M1-S18) over `K`: the order valuation
`a ↦ ord(q.φ (embRK a))` is trivial on `K` (constants go to constants through `τ`), at most `1` on
`K[x]` when `ord x ≥ 0`, so it is a power of a finite place's; otherwise its transport through
`phiInf` gives an infinite place.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {D : Curve K} [Fact (Irreducible D.toPolyK)]

/-- An element integral over a subring where `V ≤ 1` has `V ≤ 1`. -/
lemma val_le_one_of_integralK (V : Valuation (FF D) (WithZero (Multiplicative ℤ)))
    (hpoly : ∀ p : K[X], V (algebraMap K[X] (FF D) p) ≤ 1) (z : FF D)
    (hz : IsIntegral K[X] z) : V z ≤ 1 := by
  obtain ⟨p, hpm, hpz⟩ := hz
  by_contra hgt
  push Not at hgt
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hpm h0, eval₂_one] at hpz
    exact one_ne_zero hpz
  rw [hpm.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at hpz
  have heq : z ^ n = -∑ i ∈ Finset.range n, eval₂ (algebraMap K[X] (FF D)) z (C (p.coeff i) * X ^ i) :=
    eq_neg_of_add_eq_zero_left hpz
  have hle : V (z ^ n) ≤ V z ^ (n - 1) := by
    rw [heq, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, Valuation.map_mul, Valuation.map_pow]
    have hi' := Finset.mem_range.1 hi
    calc V (algebraMap K[X] (FF D) (p.coeff i)) * V z ^ i ≤ 1 * V z ^ (n - 1) :=
          mul_le_mul' (hpoly _) (pow_le_pow_right₀ hgt.le (by omega))
      _ = V z ^ (n - 1) := one_mul _
  rw [Valuation.map_pow] at hle
  have h1 : V z ^ (n - 1) < V z ^ n := pow_lt_pow_right₀ hgt (by omega)
  exact absurd hle (not_le.2 h1)

lemma lt_one_mulK {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

set_option synthInstance.maxHeartbeats 80000 in
/-- **A valuation of `FF D` is a place.** -/
theorem exists_place_of_valK (V : Valuation (FF D) (WithZero (Multiplicative ℤ)))
    (hpoly : ∀ p : K[X], V (algebraMap K[X] (FF D) p) ≤ 1) (hnt : ∃ a : FF D, a ≠ 0 ∧ V a ≠ 1) :
    ∃ (P : HeightOneSpectrum (Risch.GC.K.OC D)) (k : ℕ), 1 ≤ k ∧
      (∀ a : FF D, V a = (P.valuation (FF D) a) ^ k) ∧
      ∀ z : Risch.GC.K.OC D, V (algebraMap (Risch.GC.K.OC D) (FF D) z) < 1 → z ∈ P.asIdeal := by
  classical
  have hOC : ∀ z : Risch.GC.K.OC D, V (algebraMap (Risch.GC.K.OC D) (FF D) z) ≤ 1 := fun z =>
    val_le_one_of_integralK V hpoly _ z.2
  -- the prime
  let P0 : Ideal (Risch.GC.K.OC D) :=
    { carrier := {z | V (algebraMap (Risch.GC.K.OC D) (FF D) z) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (V.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hz ⊢
        exact lt_one_mulK (hOC c) hz }
  have hP0 : ∀ z, z ∈ P0 ↔ V (algebraMap (Risch.GC.K.OC D) (FF D) z) < 1 := fun z => Iff.rfl
  have hprime : P0.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have := (hP0 1).1 (htop ▸ Submodule.mem_top)
      simp at this
    · rw [hP0, map_mul, Valuation.map_mul] at hab
      by_contra hno
      push Not at hno
      rw [hP0, hP0] at hno
      have ha1 : V (algebraMap (Risch.GC.K.OC D) (FF D) a) = 1 := le_antisymm (hOC a) (not_lt.1 hno.1)
      have hb1 : V (algebraMap (Risch.GC.K.OC D) (FF D) b) = 1 := le_antisymm (hOC b) (not_lt.1 hno.2)
      rw [ha1, hb1, one_mul] at hab
      exact lt_irrefl _ hab
  have hne : P0 ≠ ⊥ := by
    obtain ⟨a, ha0, ha1⟩ := hnt
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (Risch.GC.K.OC D) a
    have hd0 : algebraMap (Risch.GC.K.OC D) (FF D) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Risch.GC.K.OC D) (FF D))).2 (nonZeroDivisors.ne_zero hd)
    have hn0 : algebraMap (Risch.GC.K.OC D) (FF D) n ≠ 0 := by
      intro h0; apply ha0; rw [h0, zero_div]
    by_contra hbot
    have hall : ∀ z : Risch.GC.K.OC D, z ≠ 0 → V (algebraMap (Risch.GC.K.OC D) (FF D) z) = 1 := fun z hz =>
      le_antisymm (hOC z) (not_lt.1 fun hlt => hz (by rw [← Submodule.mem_bot (R := Risch.GC.K.OC D), ← hbot]; exact hlt))
    apply ha1
    rw [Valuation.map_div, hall n (fun h => hn0 (by rw [h, map_zero])),
      hall d (fun h => hd0 (by rw [h, map_zero])), div_one]
  let P : HeightOneSpectrum (Risch.GC.K.OC D) := ⟨P0, hprime, hne⟩
  -- the valuation rings agree
  have hle : HeightOneSpectrum.valuationSubringAtPrime (FF D) P ≤ V.valuationSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    rw [Valuation.mem_valuationSubring_iff]
    have hs1 : V (algebraMap (Risch.GC.K.OC D) (FF D) s) = 1 := le_antisymm (hOC s) (not_lt.1 fun hlt => hs hlt)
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

section Over

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- `V ≤ 1` on `K[x]` when `V(x) ≤ 1` and `V ≤ 1` on the constants. -/
lemma val_poly_le_oneK {C : Curve K} [Fact (Irreducible C.toPolyK)]
    (W : Valuation (FF C) (WithZero (Multiplicative ℤ)))
    (hcW : ∀ c : K, W (algebraMap K[X] (FF C) (Polynomial.C c)) ≤ 1)
    (hXW : W (algebraMap K[X] (FF C) X) ≤ 1) (q : K[X]) : W (algebraMap K[X] (FF C) q) ≤ 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (W.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
    calc W (algebraMap K[X] (FF C) (Polynomial.C c)) * W (algebraMap K[X] (FF C) X) ^ n ≤ 1 * 1 :=
          mul_le_mul' (hcW c) (pow_le_one₀ zero_le hXW)
      _ = 1 := one_mul 1

/-- **M1-S18 over `K`, for any curve and embedding** fixing the constants through `τ`. -/
theorem dplace_over_gen {C : Curve K} [Fact (Irreducible C.toPolyK)] (E : FF C →+* L) (τ : K →+* Ck)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c))
    (p : DPlace Ck L) (hp : ∃ a : FF C, a ≠ 0 ∧ (p.φ (E a)).order ≠ 0) :
    ∃ (Q : Risch.GC.K.Place C) (k : ℕ), 1 ≤ k ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 →
      Risch.GC.K.Place.val C Q a = WithZero.exp (-j) → (p.φ (E a)).order = (k : ℤ) * j := by
  classical
  let V := ordVal (p.φ.comp E)
  have hV : ∀ a, a ≠ 0 → V a = WithZero.exp (-(p.φ (E a)).order) := fun a ha => by
    show ordVal (p.φ.comp E) a = _
    rw [ordVal_apply _ ha, RingHom.comp_apply]
  have hnt : ∃ a : FF C, a ≠ 0 ∧ V a ≠ 1 := by
    obtain ⟨a, ha0, ha⟩ := hp
    refine ⟨a, ha0, ?_⟩
    rw [hV a ha0, ne_eq, ← WithZero.exp_zero, WithZero.exp_inj]
    omega
  have hc : ∀ c : K, V (algebraMap K[X] (FF C) (Polynomial.C c)) ≤ 1 := fun c => by
    by_cases hc0 : c = 0
    · rw [hc0, Polynomial.C_0, map_zero, map_zero]; exact zero_le
    have hne : algebraMap K[X] (FF C) (Polynomial.C c) ≠ 0 := fun h0 =>
      (Polynomial.C_ne_zero.2 hc0) (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
    rw [hV _ hne, hE, p.φ_C, HahnSeries.order_C, neg_zero, WithZero.exp_zero]
  have hfin : ∀ (P : Risch.GC.K.Place C) (k : ℕ), 1 ≤ k →
      (∀ a, V a = (Risch.GC.K.Place.val C P a) ^ k) → 1 ≤ k ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 →
      Risch.GC.K.Place.val C P a = WithZero.exp (-j) → (p.φ (E a)).order = (k : ℤ) * j := by
    intro P k hk hVP
    refine ⟨hk, fun a j ha hval => ?_⟩
    have h1 := hVP a
    rw [hval, hV a ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h1
    simp only [nsmul_eq_mul] at h1
    linarith
  by_cases hX : V (xF C) ≤ 1
  · obtain ⟨P, k, hk, hVP, -⟩ := exists_place_of_valK V
      (val_poly_le_oneK K V hc (by rwa [← Risch.GC.K.xF_eq_algebraMap])) hnt
    exact ⟨.inl P, k, hfin _ k hk hVP⟩
  · push Not at hX
    let V' := V.comap (Risch.GC.K.phiInf C).symm.toRingHom
    have hV'a : ∀ a, V' (Risch.GC.K.phiInf C a) = V a := fun a => by
      simp [V', Valuation.comap_apply]
    have hXinf : (Risch.GC.K.phiInf C).symm (algebraMap K[X] (FF C.atInf) X) = (xF C)⁻¹ := by
      rw [← Risch.GC.K.xF_eq_algebraMap (C := C.atInf), RingEquiv.symm_apply_eq, map_inv₀,
        Risch.GC.K.phiInf_xF, inv_inv]
    have hV'X : V' (algebraMap K[X] (FF C.atInf) X) < 1 := by
      simp only [V', Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hXinf, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hX
    have hc' : ∀ c : K, V' (algebraMap K[X] (FF C.atInf) (Polynomial.C c)) ≤ 1 := fun c => by
      have e1 : algebraMap K[X] (FF C.atInf) (Polynomial.C c) =
          Risch.GC.K.phiInf C (algebraMap K[X] (FF C) (Polynomial.C c)) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          Risch.GC.K.phiInf_const]
      rw [e1, hV'a]; exact hc c
    have hnt' : ∃ a : FF C.atInf, a ≠ 0 ∧ V' a ≠ 1 := by
      obtain ⟨a, ha0, ha⟩ := hnt
      refine ⟨Risch.GC.K.phiInf C a, (_root_.map_ne_zero _).2 ha0, ?_⟩
      rw [hV'a]; exact ha
    obtain ⟨P', k, hk, hVP, hmem⟩ := exists_place_of_valK (D := C.atInf) V' (val_poly_le_oneK K V' hc' hV'X.le) hnt'
    have hX' : algebraMap K[X] (Risch.GC.K.OC C.atInf) X ∈ P'.asIdeal := hmem _ hV'X
    refine ⟨.inr ⟨P', hX'⟩, k, hfin _ k hk fun a => ?_⟩
    rw [← hV'a, hVP]
    rfl

/-- `embRK` fixes the constants through `τ`. -/
lemma embRK_C (R : AlgReal inp Ck L) (τ : K →+* Ck) (c : K) :
    embRK K R τ (algebraMap K[X] (FF (inp.C.baseChange K)) (Polynomial.C c)) = algebraMap Ck L (τ c) := by
  rw [embRK_poly, eval₂_C, RingHom.comp_apply]

/-- **M1-S18 over `K`.** A `DPlace` that sees `FF(C_K)` lies over a `K`-place (`DOverK`). -/
theorem dplace_overK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (hp : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (p.φ (embRK K R τ a)).order ≠ 0) :
    ∃ (Q : Risch.GC.K.Place (inp.C.baseChange K)) (k : ℕ), DOverK K R τ p Q k :=
  dplace_over_gen K (embRK K R τ) τ (embRK_C K R τ) p hp

end Over

end Risch.AlgC.M2
