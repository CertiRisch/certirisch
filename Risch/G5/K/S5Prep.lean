import Risch.G5.K.PolySmall
import Risch.G5.K.RedDS2
import Risch.G5.Base.S5Prep

/-!
# K0-3 step 4: ADR 0038 P4, part 18 over `K`: small facts for Lemma S′'s assembly

* `val_const_eq_oneσ`: a valuation `≤ 1` on the image of `K` is `1` on `Kˣ` (`main`'s
  `val_rat_eq_one`, any `ρ : K →+* F` for `main`'s `ρ : ℚ →+* F`); at the places (`val_inl_ratCastK`,
  `val_inr_ratCastK`): the constants of `K` are `main`'s rational constants.
* `pInt_of_normσ`, `pZero_of_normσ`, `norm_lt_one_of_pZero'σ`: the service's readings against
  `‖σ₀ q‖`, by `R.Realizes σ₀` (`main`'s read the denominator and numerator of `q ∈ ℚ`).
* `ratPt_eqK`: the base point lies on the curve (class E: `ε` under `IsExpansion`).

Class σ (kind 1) for the `σ₀` and `ρ` binders, for every map. `main`'s `le_exp_neg_one` is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

lemma val_const_eq_oneσ {F : Type*} [Field F] (V : Valuation F (WithZero (Multiplicative ℤ)))
    (ρ : K →+* F) (h : ∀ r : K, V (ρ r) ≤ 1) (q : K) (hq : q ≠ 0) : V (ρ q) = 1 := by
  refine le_antisymm (h q) ?_
  have h1 : V (ρ q) * V (ρ q⁻¹) = 1 := by
    rw [← map_mul, ← map_mul ρ, mul_inv_cancel₀ hq, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
    _ ≤ V (ρ q) * 1 := mul_le_mul_right (h _) _
    _ = _ := mul_one _

section
variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma ratCast_eq_algebraMapK (q : K) :
    algebraMap K (FF C) q = algebraMap (RatFunc K) (FF C) (RatFunc.C q) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), RatFunc.algebraMap_eq_C]

lemma val_inl_ratCastK (v : HeightOneSpectrum (Risch.GC.K.OC C)) (q : K) (hq : q ≠ 0) :
    Risch.GC.K.Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (RatFunc.C q)) = 1 := by
  set ρ : K →+* FF C := (algebraMap (RatFunc K) (FF C)).comp RatFunc.C
  change v.valuation (FF C) (ρ q) = 1
  refine val_const_eq_oneσ _ ρ (fun r => ?_) q hq
  have : ρ r = algebraMap (Risch.GC.K.OC C) (FF C)
      (algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C r)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C),
      RatFunc.algebraMap_C]
    rfl
  rw [this]; exact v.valuation_le_one _

lemma val_inr_ratCastK (w : Risch.GC.K.InfPlace C) (q : K) (hq : q ≠ 0) :
    Risch.GC.K.Place.val C (.inr w) (algebraMap (RatFunc K) (FF C) (RatFunc.C q)) = 1 := by
  rw [← ratCast_eq_algebraMapK, ← vInf_applyK]; exact vInf_constK C w q hq

/-- `x − c` as an element of `OC`. -/
lemma xF_sub_eqK (c : K) : xF C - algebraMap (RatFunc K) (FF C) (RatFunc.C c) =
    algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C c)) := by
  rw [← IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C),
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_sub]
  rfl

lemma xF_sub_eq'K (c : K) : xF C - algebraMap (RatFunc K) (FF C) (RatFunc.C c) =
    algebraMap K[X] (FF C) (X - Polynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_sub]
  rfl

end

/-- **The base point lies on the curve.** -/
lemma ratPt_eqK {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {π : Poly K}
    {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (pc : Risch.GC.K.PlaceCheck S C B π w) (hd : w.μ.natDegree = 1) :
    (ratPtK w).2 ^ C.n = (CPolynomial.toPoly f).eval (ratPtK w).1 := by
  have hμ := mu_eq_of_deg_oneK (Risch.GC.K.monic_of_lc pc.μlc) hd
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  have h := ys_pow_liftK hε f hf pc.e_pos hys (evR w hμ)
  rw [evR_evK, evR_evK, evR_compK, Polynomial.eval₂_id] at h
  have h1 : (ratPtK w).1 = (CPolynomial.toPoly w.α).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
    rw [← CPolynomial.eval_toPoly]; rfl
  have h2 : (ratPtK w).2 = (CPolynomial.toPoly (lget w.ys 0)).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
    rw [← CPolynomial.eval_toPoly]; rfl
  rw [h1, h2]; exact h

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

lemma pInt_of_normσ (hR : R.Realizes σ₀) (q : K) (h : ‖σ₀ q‖ ≤ 1) : pIntK R q = true :=
  (hR.isInt_iff q).2 h

lemma pZero_of_normσ (hR : R.Realizes σ₀) (q : K) (h : ‖σ₀ q‖ < 1) : pZeroK R q = true := by
  have hi := pInt_of_normσ R hR q h.le
  simp only [pZeroK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨hi, ?_⟩
  have hres := hR.res_eq q h.le
  set z : ℤ_[R.p] := ⟨σ₀ q, h.le⟩
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; exact h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  rw [← hres]; exact hm

lemma norm_lt_one_of_pZero'σ (hR : R.Realizes σ₀) (q : K) (h : pZeroK R q = true) : ‖σ₀ q‖ < 1 := by
  rw [← norm_embσ σ₀ q]; exact norm_lt_one_of_pZeroσ R hR q h

end Service

end Risch.G5.K
