import Risch.GC.Places.Expansion
import Risch.GC.Maximal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.IsPrimary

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

lemma finrank_OC : Module.finrank ℚ[X] (OC C) = Module.finrank (RatFunc ℚ) (FF C) :=
  IsIntegralClosure.rank ℚ[X] (RatFunc ℚ) (FF C) (OC C)

lemma algebraMap_OC_injective : Function.Injective (algebraMap ℚ[X] (OC C)) := by
  intro a b h
  apply algebraMap_injective C
  rw [IsScalarTower.algebraMap_apply ℚ[X] (OC C) (FF C), h, ← IsScalarTower.algebraMap_apply]

end Setup

/-! ## Laurent series of nonnegative order -/

section Order

variable {K : Type} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma le_order_iff {f : LaurentSeries K} (hf : f ≠ 0) (k : ℤ) :
    k ≤ f.order ↔ ∀ j < k, f.coeff j = 0 :=
  ⟨fun h _ hj => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj h),
    fun h => by_contra fun hlt => hf (HahnSeries.coeff_order_eq_zero.1 (h _ (not_le.1 hlt)))⟩

/-- For a power series `s`: `ofPS s = 0` or `k ≤ ord(ofPS s)` iff `tᵏ ∣ s`. -/
lemma ofPS_order_iff (s : PowerSeries K) (k : ℕ) :
    (ofPS s = 0 ∨ (k : ℤ) ≤ (ofPS s).order) ↔ PowerSeries.X ^ k ∣ s := by
  rw [PowerSeries.X_pow_dvd_iff]
  by_cases hs : s = 0
  · subst hs; simp
  have hs' : ofPS s ≠ 0 := fun h => hs (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
  rw [or_iff_right hs', le_order_iff hs']
  constructor
  · intro h m hm
    have := h m (by exact_mod_cast hm)
    rwa [PowerSeries.coeff_coe, ite_eq_right_iff.2 (fun h => absurd h (by omega)), Int.natAbs_natCast] at this
  · intro h j hj
    rw [PowerSeries.coeff_coe]
    split_ifs with hj0
    · rfl
    · exact h _ (by omega)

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
  obtain ⟨p, hpm, hp⟩ := hz
  have hint : IsIntegral (PowerSeries K) (ε z) := by
    refine ⟨p.map ρ, hpm.map ρ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (PowerSeries K) (LaurentSeries K)).comp ρ =
        ε.comp (algebraMap ℚ[X] (FF C)) := by
      ext a <;> simp [LaurentSeries.coe_algebraMap, hρ]
    rw [hcomp, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨s, by rw [← hs, LaurentSeries.coe_algebraMap]⟩

/-- The power series of an integral element. -/
noncomputable def psOf (z : OC C) : PowerSeries K := Classical.choose (exists_ps_of_integral ε ρ hρ z.2)

lemma ofPS_psOf (z : OC C) : ofPS (psOf ε ρ hρ z) = ε z.1 :=
  (Classical.choose_spec (exists_ps_of_integral ε ρ hρ z.2)).symm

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

lemma ofPS_sigma (z : OC C) : ofPS (sigma ε ρ hρ z) = ε z.1 := ofPS_psOf ε ρ hρ z

lemma sigma_algebraMap (a : ℚ[X]) : sigma ε ρ hρ (algebraMap ℚ[X] (OC C) a) = ρ a :=
  HahnSeries.ofPowerSeries_injective (by rw [ofPS_sigma, ← hρ]; rfl)

/-- The place ideal `P = σ⁻¹(t)`. -/
noncomputable def placeIdeal : Ideal (OC C) :=
  Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X})

lemma mem_placeIdeal_iff (z : OC C) :
    z ∈ placeIdeal ε ρ hρ ↔ PowerSeries.constantCoeff (sigma ε ρ hρ z) = 0 := by
  rw [placeIdeal, Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

instance placeIdeal_isPrime : (placeIdeal ε ρ hρ).IsPrime :=
  haveI : (Ideal.span {(PowerSeries.X : PowerSeries K)}).IsPrime :=
    (Ideal.span_singleton_prime PowerSeries.X_ne_zero).2 PowerSeries.X_prime
  Ideal.comap_isPrime _ _

lemma mem_comap_pow_iff (z : OC C) (k : ℕ) :
    z ∈ Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X ^ k}) ↔
      (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order) := by
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← ofPS_sigma ε ρ hρ, ofPS_order_iff]

lemma placeIdeal_pow_le (k : ℕ) :
    placeIdeal ε ρ hρ ^ k ≤ Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X ^ k}) := by
  rw [placeIdeal, ← Ideal.span_singleton_pow]
  exact Ideal.le_comap_pow _ k

/-- With an element of `t`-order exactly 1, `σ⁻¹(tᵏ) ≤ Pᵏ`. -/
lemma comap_le_placeIdeal_pow [(placeIdeal ε ρ hρ).IsMaximal] (u : OC C)
    (hu1 : PowerSeries.X ∣ sigma ε ρ hρ u) (hu2 : ¬ PowerSeries.X ^ 2 ∣ sigma ε ρ hρ u) (k : ℕ) :
    Ideal.comap (sigma ε ρ hρ) (Ideal.span {PowerSeries.X ^ k}) ≤ placeIdeal ε ρ hρ ^ k := by
  set P := placeIdeal ε ρ hρ with hPdef
  set σ := sigma ε ρ hρ
  have huP : u ∈ P := by rw [hPdef, placeIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]; exact hu1
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {u} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 huP)
  have hJP : ¬ J ≤ P := by
    intro hle
    apply hu2
    have : u ∈ P ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mono_right hle (hJ ▸ Ideal.mem_span_singleton_self u)
    have := placeIdeal_pow_le ε ρ hρ 2 this
    rwa [Ideal.mem_comap, Ideal.mem_span_singleton] at this
  obtain ⟨s, hsJ, hsP⟩ := IsConcreteLE.not_le_iff_exists.1 hJP
  have hsu : IsUnit (σ s) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0; exact hsP ((mem_placeIdeal_iff ε ρ hρ s).2 h0)
  obtain ⟨w, hw⟩ := hu1
  have hwu : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    apply hu2
    obtain ⟨w', hw'⟩ := PowerSeries.X_dvd_iff.2 h0
    exact ⟨w', by rw [hw, hw', pow_two, mul_assoc]⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hz
    have hzP : z ∈ P := by
      rw [hPdef, placeIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hz
    have hzs : z * s ∈ Ideal.span {u} := hJ ▸ Ideal.mul_mem_mul hzP hsJ
    obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton'.1 hzs
    have hσ : σ z * σ s = σ z' * (PowerSeries.X * w) := by
      have h1 := congrArg σ hz'
      rw [σ.map_mul, σ.map_mul, hw] at h1
      exact h1.symm
    have hdvd : PowerSeries.X ^ k ∣ σ z' := by
      have h0 : PowerSeries.X ^ (k + 1) ∣ σ z * σ s := dvd_mul_of_dvd_left hz _
      rw [hσ] at h0
      have h1 : PowerSeries.X * PowerSeries.X ^ k ∣ PowerSeries.X * (σ z' * w) := by
        rw [← pow_succ']
        convert h0 using 1
        ring
      exact hwu.dvd_mul_right.1 ((mul_dvd_mul_iff_left PowerSeries.X_ne_zero).1 h1)
    have hz'P : z' ∈ P ^ k := ih (by rw [Ideal.mem_comap, Ideal.mem_span_singleton]; exact hdvd)
    have hprod : z * s ∈ P ^ (k + 1) := by
      rw [← hz', pow_succ]
      exact Ideal.mul_mem_mul hz'P huP
    have hprim : (P ^ (k + 1)).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by
      rw [Ideal.radical_pow _ (Nat.succ_ne_zero k), (inferInstance : P.IsPrime).radical]
      infer_instance)
    rcases (Ideal.isPrimary_iff.1 hprim).2 hprod with h | h
    · exact h
    · exfalso
      rw [Ideal.radical_pow _ (Nat.succ_ne_zero k), (inferInstance : P.IsPrime).radical] at h
      exact hsP h

/-- **The valuation identity** (G2-E8). -/
lemma isPlaceValuation_of_uniformizer [(placeIdeal ε ρ hρ).IsMaximal] (u : OC C)
    (hu1 : PowerSeries.X ∣ sigma ε ρ hρ u) (hu2 : ¬ PowerSeries.X ^ 2 ∣ sigma ε ρ hρ u) :
    IsPlaceValuation C ε (placeIdeal ε ρ hρ) := by
  intro z k
  rw [← mem_comap_pow_iff ε ρ hρ]
  exact ⟨fun h => placeIdeal_pow_le ε ρ hρ k h, fun h => comap_le_placeIdeal_pow ε ρ hρ u hu1 hu2 k h⟩

/-- `P` is maximal once it contains a nonzero element of `ℚ[x]`. -/
lemma placeIdeal_isMaximal {a : ℚ[X]} (ha : a ≠ 0) (haP : PowerSeries.X ∣ ρ a) :
    (placeIdeal ε ρ hρ).IsMaximal := by
  refine Ideal.IsPrime.isMaximal inferInstance fun h0 => ?_
  have : algebraMap ℚ[X] (OC C) a ∈ placeIdeal ε ρ hρ := by
    rw [placeIdeal, Ideal.mem_comap, sigma_algebraMap, Ideal.mem_span_singleton]; exact haP
  rw [h0, Ideal.mem_bot] at this
  exact ha ((algebraMap_OC_injective C) (this.trans (map_zero _).symm))

end Sigma

end Risch.GC
