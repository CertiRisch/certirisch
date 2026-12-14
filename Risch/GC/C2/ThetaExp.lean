import Risch.GC.C2.YCoords
import Risch.GC.C2.Expand
import Risch.GC.K.Expansion

/-!
# ADR 0065 C2, transport stage 2: `FF(θ-model) ≃ FF C`

`chiTheta`: the `K(x)`-algebra isomorphism `FF(Cθ) ≃ FF C`, `Y ↦ θ` (`Φ(θ) = 0` by `thetaCurve_toPoly`; injective as a
map of fields, surjective by dimension). Every expansion of `FF(Cθ)` gives one of `FF C` through it (§12.8,
transport items 1–2).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- `θ` in the function field. -/
noncomputable def thetaF (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly K)) : FF C := (Risch.GC.K.zOC hmax u : FF C)

/-- `Φ(θ) = 0` in `FF C`. -/
lemma aeval_thetaF (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) :
    Polynomial.aeval (thetaF hmax u) (thetaCurve C.n mc u).toPolyK = 0 := by
  have h0 := minpoly.aeval K[X] (Risch.GC.K.zOC hmax u)
  rw [← thetaCurve_toPoly hmax hspan u hd] at h0
  have h1 := congrArg (Risch.GC.K.OC C).val h0
  rw [map_zero, ← Polynomial.aeval_algHom_apply (Risch.GC.K.OC C).val] at h1
  show Polynomial.aeval (thetaF hmax u) ((thetaCurve C.n mc u).toPoly.map (algebraMap K[X] (RatFunc K))) = 0
  rw [Polynomial.aeval_map_algebraMap]
  exact h1

/-- **`χ : FF(Cθ) ≃ FF C`**, `Y ↦ θ`, over `K(x)`. -/
noncomputable def chiTheta (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) :
    have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
    FF (thetaCurve C.n mc u) ≃ₐ[RatFunc K] FF C := by
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  set χ : FF (thetaCurve C.n mc u) →ₐ[RatFunc K] FF C :=
    AdjoinRoot.liftAlgHom (thetaCurve C.n mc u).toPolyK (Algebra.ofId (RatFunc K) (FF C)) (thetaF hmax u)
      (aeval_thetaF hmax hspan u hd)
  refine AlgEquiv.ofBijective χ ⟨χ.toRingHom.injective, ?_⟩
  have hv := hmax.order.valid
  have hlen : (thetaCurve C.n mc u).low.length = (thetaCurve C.n mc u).n := by
    simp [thetaCurve, thetaPhi]
  have h1 := Risch.GC.K.finrank_FF (thetaCurve C.n mc u) hlen
  have h2 := Risch.GC.K.finrank_FF C hv.1
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := χ.toLinearMap)
    (by rw [h1, h2]; rfl)).1 χ.toRingHom.injective

section ExpY

variable {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem K W)

/-- **A checked place gives an expansion with an explicit `y`-series** (`exists_expansion`, with `Y` returned). -/
theorem exists_expansionY (D : Curve K) [Fact (Irreducible D.toPolyK)] (B' : OrderBasis K) (π : Poly K)
    (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))] (h : Risch.GC.K.checkPlaceK S D B' π w = true) :
    ∃ (Y : PowerSeries (Risch.GC.K.Kμ w.μ)) (ψ : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)),
      (∀ k < w.ys.length, PowerSeries.coeff k Y = Risch.GC.K.ev w.μ (lget w.ys k)) ∧
      PowerSeries.coeff w.ys.length Y = Risch.GC.K.ev w.μ w.z0 ∧
      ψ (xF D) = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.xPS w) ∧
      ψ (yF D) = HahnSeries.ofPowerSeries ℤ _ Y ∧
      (∀ a : K, ψ (algebraMap K (FF D) a) = HahnSeries.C (algebraMap K _ a)) := by
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hμlc⟩, _⟩, _⟩, he⟩, _⟩, hc⟩, _⟩, ⟨hz, hv, hd⟩⟩, _⟩, _⟩ := h
  have hμm := Risch.GC.K.monic_of_lc hμlc
  have hc' : Risch.GC.K.ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev w.μ) hc
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨Z, hZ, hZ0⟩ := Risch.GC.K.exists_hensel_root (C := D) hμm (by omega) hz hv hd
  set Y := Risch.GC.K.yPS w + PowerSeries.X ^ w.ys.length * Z with hYdef
  have hY : ∑ i ∈ Finset.range (D.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS w) (CPolynomial.toPoly (Risch.GC.K.coefA D i)) * Y ^ i = 0 := by
    rw [Risch.GC.K.fPS, Risch.GC.list_sum_range, Polynomial.eval_finsetSum] at hZ
    simp only [Risch.GC.K.yZ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X] at hZ
    rw [← hZ]
  refine ⟨Y, AdjoinRoot.lift (Risch.GC.K.epsQ hc' he) (HahnSeries.ofPowerSeries ℤ _ Y)
    (Risch.GC.K.eval₂_toPolyK hc' he Y hY), fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hYdef, map_add, PowerSeries.coeff_X_pow_mul', Risch.GC.K.yPS, PowerSeries.coeff_mk]
    simp only [show ¬ w.ys.length ≤ k by omega, ite_false, add_zero]
  · rw [hYdef, map_add, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hZ0, Risch.GC.K.yPS,
      PowerSeries.coeff_mk, Risch.GC.K.lget_eq_zero (le_refl _), map_zero, zero_add]
  · rw [xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X, Risch.GC.K.epsQ_algebraMap,
      Polynomial.aeval_X]
    rfl
  · rw [yF, AdjoinRoot.lift_root]
  · intro a
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF D), AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, Risch.GC.K.epsQ_algebraMap,
      Polynomial.aeval_C]
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

end ExpY

end Risch.GC.C2
