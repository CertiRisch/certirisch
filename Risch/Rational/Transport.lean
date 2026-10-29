import Risch.Rational.IntegrateSound

/-!
# Transport from `ℚ(x)` to `C(x)` (task 10)

`ratFuncMap φ : K(x) → L(x)` maps coefficients along a field hom `φ : K → L`
(`RatFunc.mapRingHom` of `Polynomial.mapRingHom φ`). It commutes with `d/dx`
(`ratDeriv_ratFuncMap`), hence with `′` and `Differential.logDeriv` for the
trivial derivations on `K` and `L` (ADR 0002, ADR 0003 §2 "Transport").

`integrateRational_integral_map`: an `integral` answer of the executable
integrator over `ℚ` is a Liouville-form identity in `C(x)` for every field `C`
of characteristic 0 with the trivial derivation; in particular for
`C = AlgebraicClosure ℚ` (`integrateRational_integral_algebraicClosure`). As
over `ℚ`, this is the identity `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ`, not
`HasElementaryIntegral` (Phase 2).
-/

namespace Risch

open Polynomial

variable {K L : Type*} [Field K] [Field L]

lemma mapRingHom_nonZeroDivisors (φ : K →+* L) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors L[X]).comap (mapRingHom φ) :=
  fun p hp => mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero hp
      (Polynomial.map_injective φ φ.injective (by simpa using h0))

/-- The coefficient map `K(x) → L(x)` along `φ : K →+* L`. -/
noncomputable def ratFuncMap (φ : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (mapRingHom φ) (mapRingHom_nonZeroDivisors φ)

lemma ratFuncMap_algebraMap (φ : K →+* L) (p : K[X]) :
    ratFuncMap φ (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map φ) := by
  rw [ratFuncMap, RatFunc.coe_mapRingHom_eq_coe_map]
  have h := RatFunc.map_apply_div (mapRingHom φ) (mapRingHom_nonZeroDivisors φ) p 1
  rw [map_one, div_one, map_one, map_one, div_one, coe_mapRingHom] at h
  exact h

lemma ratFuncMap_C (φ : K →+* L) (a : K) : ratFuncMap φ (RatFunc.C a) = RatFunc.C (φ a) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

/-- The coefficient map commutes with `d/dx`. -/
theorem ratDeriv_ratFuncMap (φ : K →+* L) (f : RatFunc K) :
    ratDeriv (ratFuncMap φ f) = ratFuncMap φ (ratDeriv f) := by
  induction f using RatFunc.induction_on with | f p q hq => ?_
  have hq' : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
  rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap, ratDeriv_div _ hq',
    ratDeriv_div _ hq, map_div₀]
  simp only [map_sub, map_mul, map_pow, ratFuncMap_algebraMap, derivative_map]

section Instance

open scoped Differential Risch

variable [Differential K] [Fact (∀ c : K, c′ = 0)] [Differential L] [Fact (∀ c : L, c′ = 0)]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma deriv_ratFuncMap (φ : K →+* L) (f : RatFunc K) :
    (ratFuncMap φ f)′ = ratFuncMap φ (ratDeriv f) :=
  ratDeriv_ratFuncMap φ f

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma logDeriv_ratFuncMap (φ : K →+* L) (f : RatFunc K) :
    Differential.logDeriv (ratFuncMap φ f) = ratFuncMap φ (ratDeriv f / f) := by
  rw [Differential.logDeriv, deriv_ratFuncMap, map_div₀]

end Instance

/-! ## The integrator's answer in `C(x)` -/

section Corollary

open scoped Differential Risch
open CompPoly CPolynomial

variable (C : Type*) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

/-- **An `integral` answer holds in `C(x)`** for every field `C` of
characteristic 0 with the trivial derivation: `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ`, with
every `Gᵢ ≠ 0`, after mapping `ℚ → C`. Not `HasElementaryIntegral` (Phase 2). -/
theorem integrateRational_integral_map {f : RatFn ℚ} {c : IntegralCert ℚ}
    (h : integrateRational f = .integral c) :
    ratFuncMap (algebraMap ℚ C) f.toRatFunc =
        (ratFuncMap (algebraMap ℚ C) c.v.toRatFunc)′ +
          (c.logs.map fun aG => RatFunc.C (algebraMap ℚ C aG.1) *
            Differential.logDeriv
              (algebraMap C[X] (RatFunc C) (aG.2.toPoly.map (algebraMap ℚ C)))).sum ∧
      ∀ aG ∈ c.logs, aG.2 ≠ 0 := by
  let _ : Differential ℚ := ⟨0⟩
  have _ : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩
  obtain ⟨hid, hG⟩ := checkIntegral_sound (integrateRational_integral h)
  refine ⟨?_, hG⟩
  have hm := congrArg (ratFuncMap (algebraMap ℚ C)) hid
  rw [map_add, map_list_sum, List.map_map] at hm
  rw [hm, deriv_ratFuncMap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro aG _
  simp only [Function.comp_apply, map_mul, ratFuncMap_C, logDeriv_ratFuncMap,
    ← ratFuncMap_algebraMap]
  rfl

/-- The corollary over `AlgebraicClosure ℚ` (ADR 0002). -/
theorem integrateRational_integral_algebraicClosure
    [Differential (AlgebraicClosure ℚ)] [Fact (∀ c : AlgebraicClosure ℚ, c′ = 0)]
    {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) :
    ratFuncMap (algebraMap ℚ (AlgebraicClosure ℚ)) f.toRatFunc =
        (ratFuncMap (algebraMap ℚ (AlgebraicClosure ℚ)) c.v.toRatFunc)′ +
          (c.logs.map fun aG => RatFunc.C (algebraMap ℚ (AlgebraicClosure ℚ) aG.1) *
            Differential.logDeriv (algebraMap (AlgebraicClosure ℚ)[X]
              (RatFunc (AlgebraicClosure ℚ))
              (aG.2.toPoly.map (algebraMap ℚ (AlgebraicClosure ℚ))))).sum ∧
      ∀ aG ∈ c.logs, aG.2 ≠ 0 :=
  integrateRational_integral_map (AlgebraicClosure ℚ) h

end Corollary

end Risch
