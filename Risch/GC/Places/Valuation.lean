import Risch.GC.Places.Expansion
import Risch.GC.Maximal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.IsPrimary
import Risch.GC.K.Valuation
import Risch.K0.CompatPl

/-!
# The place of an expansion and its valuation (ADR 0025 S7, stage G2b)

Let `ε : FF C → K((t))` be a ring hom that sends `ℚ[x]` into `K⟦t⟧` (`ε ∘ algebraMap = ofPS ∘ ρ`).
* Integral elements go to `K⟦t⟧` (`K⟦t⟧` is integrally closed in `K((t))`), so `ε` restricts to
  `σ : O → K⟦t⟧` on `O = OC C`, the integral closure of `ℚ[x]` (a Dedekind domain).
* `P = σ⁻¹(t)` is prime; with a nonzero element of `ℚ[x]` in it, it is maximal.
* **The valuation identity** (G2-E8): if some `u ∈ O` has `t`-order exactly 1, then
  `z ∈ Pᵏ ⟺ tᵏ ∣ σ z` for all `k`. Proof: `(u) = P·J` with `J ⊄ P` (else `u ∈ P²`, of order `≥ 2`);
  pick `s ∈ J \ P`; then `sz = uz'` and induction on `k`, with `Pᵏ` primary.
-/

namespace Risch.GC

open CompPoly Polynomial

/-! ## The integral closure of `ℚ[x]` -/

section Setup

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

instance instTorsionFreeFF : Module.IsTorsionFree ℚ[X] (FF C) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_injective C)

instance instDedekindOC : IsDedekindDomain (OC C) :=
  integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (FF C)

instance instFiniteOC : Module.Finite ℚ[X] (OC C) :=
  IsIntegralClosure.finite ℚ[X] (RatFunc ℚ) (FF C) (OC C)

instance instFreeOC : Module.Free ℚ[X] (OC C) :=
  IsIntegralClosure.module_free ℚ[X] (RatFunc ℚ) (FF C) (OC C)

lemma finrank_OC : Module.finrank ℚ[X] (OC C) = Module.finrank (RatFunc ℚ) (FF C) := by
  k0wrapH Risch.GC.K.finrank_OC

lemma algebraMap_OC_injective : Function.Injective (algebraMap ℚ[X] (OC C)) := by
  k0wrapH Risch.GC.K.algebraMap_OC_injective

end Setup

/-! ## Laurent series of nonnegative order -/

section Order

variable {K : Type} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

/-- For a power series `s`: `ofPS s = 0` or `k ≤ ord(ofPS s)` iff `tᵏ ∣ s`. -/
lemma ofPS_order_iff (s : PowerSeries K) (k : ℕ) :
    (ofPS s = 0 ∨ (k : ℤ) ≤ (ofPS s).order) ↔ PowerSeries.X ^ k ∣ s := by
  k0wrapH Risch.GC.K.ofPS_order_iff

end Order

/-! ## The restriction `σ : O → K⟦t⟧` -/

section Sigma

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {K : Type} [Field K]
  (ε : FF C →+* LaurentSeries K) (ρ : ℚ[X] →+* PowerSeries K)
  (hρ : ∀ a, ε (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ K (ρ a))

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

include hρ in
/-- Integral elements of `FF C` go to power series. -/
lemma exists_ps_of_integral {z : FF C} (hz : IsIntegral ℚ[X] z) : ∃ s : PowerSeries K, ε z = ofPS s := by
  k0wrapH Risch.GC.K.exists_ps_of_integral

/-- The power series of an integral element. -/
noncomputable def psOf (z : OC C) : PowerSeries K := Classical.choose (exists_ps_of_integral ε ρ hρ z.2)

lemma ofPS_psOf (z : OC C) : ofPS (psOf ε ρ hρ z) = ε z.1 := by
  k0wrapH Risch.GC.K.ofPS_psOf

/-- `σ : O → K⟦t⟧` with `ofPS ∘ σ = ε`. -/
noncomputable def sigma : OC C →+* PowerSeries K where
  toFun := psOf ε ρ hρ
  map_one' := HahnSeries.ofPowerSeries_injective (by
    rw [ofPS_psOf, (HahnSeries.ofPowerSeries ℤ K).map_one]; exact ε.map_one)
  map_mul' a b := HahnSeries.ofPowerSeries_injective (by
    rw [ofPS_psOf, (HahnSeries.ofPowerSeries ℤ K).map_mul, ofPS_psOf, ofPS_psOf]
    exact ε.map_mul a.1 b.1)
  map_zero' := HahnSeries.ofPowerSeries_injective (by
    rw [ofPS_psOf, (HahnSeries.ofPowerSeries ℤ K).map_zero]; exact ε.map_zero)
  map_add' a b := HahnSeries.ofPowerSeries_injective (by
    rw [ofPS_psOf, (HahnSeries.ofPowerSeries ℤ K).map_add, ofPS_psOf, ofPS_psOf]
    exact ε.map_add a.1 b.1)

lemma ofPS_sigma (z : OC C) : ofPS (sigma ε ρ hρ z) = ε z.1 := by
  k0wrapH Risch.GC.K.ofPS_sigma

lemma sigma_algebraMap (a : ℚ[X]) : sigma ε ρ hρ (algebraMap ℚ[X] (OC C) a) = ρ a := by
  k0wrapH Risch.GC.K.sigma_algebraMap

/-- The place ideal `P = σ⁻¹(t)`. -/
noncomputable def placeIdeal : Ideal (OC C) :=
  Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X})

lemma mem_placeIdeal_iff (z : OC C) :
    z ∈ placeIdeal ε ρ hρ ↔ PowerSeries.constantCoeff (sigma ε ρ hρ z) = 0 := by
  k0wrapH Risch.GC.K.mem_placeIdeal_iff

instance placeIdeal_isPrime : (placeIdeal ε ρ hρ).IsPrime :=
  haveI : (Ideal.span {(PowerSeries.X : PowerSeries K)}).IsPrime :=
    (Ideal.span_singleton_prime PowerSeries.X_ne_zero).2 PowerSeries.X_prime
  Ideal.comap_isPrime _ _

lemma mem_comap_pow_iff (z : OC C) (k : ℕ) :
    z ∈ Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X ^ k}) ↔
      (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order) := by
  k0wrapH Risch.GC.K.mem_comap_pow_iff

/-- With an element of `t`-order exactly 1, `σ⁻¹(tᵏ) ≤ Pᵏ`. -/
lemma comap_le_placeIdeal_pow [(placeIdeal ε ρ hρ).IsMaximal] (u : OC C)
    (hu1 : PowerSeries.X ∣ sigma ε ρ hρ u) (hu2 : ¬ PowerSeries.X ^ 2 ∣ sigma ε ρ hρ u) (k : ℕ) :
    Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X ^ k}) ≤ placeIdeal ε ρ hρ ^ k := by
  have : (Risch.GC.K.placeIdeal ε ρ hρ).IsMaximal := ‹(placeIdeal ε ρ hρ).IsMaximal›
  exact Risch.GC.K.comap_le_placeIdeal_pow ε ρ hρ u hu1 hu2 k

/-- **The valuation identity** (G2-E8). -/
lemma isPlaceValuation_of_uniformizer [(placeIdeal ε ρ hρ).IsMaximal] (u : OC C)
    (hu1 : PowerSeries.X ∣ sigma ε ρ hρ u) (hu2 : ¬ PowerSeries.X ^ 2 ∣ sigma ε ρ hρ u) :
    IsPlaceValuation C ε (placeIdeal ε ρ hρ) := by
  have : (Risch.GC.K.placeIdeal ε ρ hρ).IsMaximal := ‹(placeIdeal ε ρ hρ).IsMaximal›
  exact Risch.GC.K.isPlaceValuation_of_uniformizer ε ρ hρ u hu1 hu2

/-- `P` is maximal once it contains a nonzero element of `ℚ[x]`. -/
lemma placeIdeal_isMaximal {a : ℚ[X]} (ha : a ≠ 0) (haP : PowerSeries.X ∣ ρ a) :
    (placeIdeal ε ρ hρ).IsMaximal := by
  k0wrapH Risch.GC.K.placeIdeal_isMaximal

end Sigma

end Risch.GC
