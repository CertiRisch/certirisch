import Risch.AlgC.M4.P7.SpecGlobP
import Risch.AlgC.M4.P7.ReducedP
import Risch.G5.K.RedPrim

/-!
# ADR 0062 P7 (A3, step 10): reduction of principal divisors on P (`linEqP_redDivσP`)

`PrincipalRel C D₁ D₂ a` over `K` gives `D̄₁ ∼ D̄₂` on `C̄` (`LinEqP` on `redBivσ σ C.toPoly`). Write `a = (Σ bₖyᵏ)/q`
with `b`, `q` primitive at `σ` (milestone 2's `primBσ`), so `b̄ ≠ 0`, `q̄ ≠ 0`. At each point `P̄` of `C̄`, `spec_eq`
gives `ord_{P̄}(b̄) = Σ_{P ↦ P̄} ord_P(b)` and likewise for `q`. At each `𝕂`-point `P` over a place `v`,
`ord_P(b) − ord_P(q) = ord_v(a)` (the bridges, `untop_ordP_over`). Summing over the points over `P̄` gives `redDivσP`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.JacK Risch.G5 Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma psi_toZp (c : K) (hc : ‖σ c‖ ≤ 1) : ψ (toZp (σ c)) = embσ σ c := by
  show algebraMap ℤ_[p] 𝕂 (toZp (σ c)) = algebraMap ℚ_[p] 𝕂 (σ c)
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]
  congr 1
  exact toZp_coe _ hc

/-- `bivσ` through `ψ` is the map through `σ`. -/
lemma bivσ_map_psi (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ a).map (mapRingHom ψ) = a.map (mapRingHom (embσ σ)) := by
  ext i j
  simp only [coeff_map, coe_mapRingHom, coeff_bivσ]
  exact psi_toZp σ _ (ha i j)

/-- `bivσ` reduced is `redBivσ`. -/
lemma bivσ_map_red (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ a).map (mapRingHom (zmodK.comp red)) = redBivσ σ a := by
  ext i j
  simp only [coeff_map, coe_mapRingHom, coeff_bivσ, coeff_coeff_redBivσ, RingHom.comp_apply]
  rw [← Risch.JacK.Unram.rd_psi, psi_toZp σ _ (ha i j)]

section Main

variable [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The function of a coordinate vector. -/
noncomputable def fnOf (b : Fin C.n → K[X]) : FF C :=
  ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) * yF C ^ (k : ℕ)

/-- **The valuations of the primitive numerator and denominator differ by `a`'s.** -/
theorem val_prim (hC : ClassPShape C) (D₁ D₂ : Divisor C) (a : FF C) (ha : PrincipalRel C D₁ D₂ a) :
    ∃ (b : Fin C.n → K[X]) (q : K[X]), q ≠ 0 ∧ (∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) ∧ (∀ j, ‖σ (q.coeff j)‖ ≤ 1) ∧
      (∃ k i, ‖σ ((b k).coeff i)‖ = 1) ∧ (∃ i, ‖σ (q.coeff i)‖ = 1) ∧ fnOf C b ≠ 0 ∧
      ∀ v : Place C, -WithZero.log (Place.val C v (fnOf C b)) =
        -WithZero.log (Place.val C v (algebraMap K[X] (FF C) q)) + (D₁ v - D₂ v) := by
  classical
  obtain ⟨ha0, hav⟩ := ha
  obtain ⟨q₀, b₀, hq₀, hb₀⟩ := exists_coords_clear C hC a
  have hqa : algebraMap K[X] (FF C) q₀ * a ≠ 0 := by
    refine mul_ne_zero ?_ ha0
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq₀)
  have hb₀0 : b₀ ≠ 0 := by
    rintro rfl
    apply hqa
    rw [hb₀]; simp
  have hq₀v : (fun _ : Fin 1 => q₀) ≠ 0 := fun h => hq₀ (congrFun h 0)
  set c₁ : K := (p : K) ^ (-pContσ σ b₀)
  set c₂ : K := (p : K) ^ (-pContσ σ (fun _ : Fin 1 => q₀))
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc₁ : c₁ ≠ 0 := zpow_ne_zero _ hp0
  have hc₂ : c₂ ≠ 0 := zpow_ne_zero _ hp0
  set b := primBσ σ b₀
  set q := primBσ σ (fun _ : Fin 1 => q₀) 0
  have hq : q = Polynomial.C c₂ * q₀ := rfl
  have hN : fnOf C b = algebraMap K (FF C) c₁ * (algebraMap K[X] (FF C) q₀ * a) := by
    rw [hb₀, fnOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b, primBσ, map_mul, ← mul_assoc]
    congr 2
  have hw : algebraMap K[X] (FF C) q = algebraMap K (FF C) c₂ * algebraMap K[X] (FF C) q₀ := by
    rw [hq, map_mul, show (Polynomial.C c₂ : K[X]) = algebraMap K K[X] c₂ from rfl,
      ← IsScalarTower.algebraMap_apply]
  have hq0 : q ≠ 0 := by rw [hq]; exact mul_ne_zero (Polynomial.C_ne_zero.2 hc₂) hq₀
  have hN0 : fnOf C b ≠ 0 := by rw [hN]; exact mul_ne_zero ((_root_.map_ne_zero _).2 hc₁) hqa
  refine ⟨b, q, hq0, fun k j => primB_intσ σ b₀ k j, fun j => primB_intσ σ _ 0 j, primB_unitσ σ b₀ hb₀0,
    ?_, hN0, fun v => ?_⟩
  · obtain ⟨k, i, h⟩ := primB_unitσ σ _ hq₀v
    exact ⟨i, by rw [Subsingleton.elim k 0] at h; exact h⟩
  · have hq₀F : algebraMap K[X] (FF C) q₀ ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
      exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq₀)
    have hqv := Place.val_ne_zero'K C v hq₀F
    rw [hN, hw, Place.val_mul'K, Place.val_mul'K, Place.val_mul'K, Place.val_rat_eq_one C v hc₁,
      Place.val_rat_eq_one C v hc₂, one_mul, one_mul, hav v, WithZero.log_mul hqv (by simp),
      WithZero.log_exp]
    ring

end Main

end Risch.AlgC.M4.P7
