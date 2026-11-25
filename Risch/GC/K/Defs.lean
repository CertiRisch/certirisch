import Risch.GC.Generic

/-!
# K0-2b: the generic Mathlib side, witness-carrying part (ADR 0057, Appendix A.6)

ADR 0057 (signed off 2026-11-24): `OC`, `IsPlaceValuation` and the expansions of `PlaceWK`
(`PlaceWK.xSeries`, `IsExpansion`) over a field `K`. ℚ's `OC`, `IsPlaceValuation`, `PlaceW.xSeries`
and `IsExpansion` stay in `Risch.GC` (the build notes: generic in place, `OC` made ℚ-path elaboration
time out); these are definitionally the same at `K = ℚ`.
-/

namespace Risch.GC.K

open CompPoly

section PlacesK

variable {K : Type} [Field K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **K0-E8.** The Laurent series `α + c·tᵉ` over `K(θ)`. -/
noncomputable def PlaceWK.xSeries {W : Type} (w : PlaceWK K W) :
    LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)) :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.α)) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.c)) * PowerSeries.X ^ w.e)

/-- **K0-E8 (ADR 0057 amendment B, signed off 2026-11-24).** The witnessed expansion. The last
conjunct (amendment B): `ε` is `K`-linear, i.e. it maps each constant `a : K` to its constant series
in `K(θ)`. Over ℚ it is automatic (one ring map out of ℚ); over `K ≠ ℚ` without it, `ε` may twist the
constants by an automorphism of `K` and land at a conjugate place (`Test/K0AmendB.lean`). -/
def IsExpansion [DecidableEq K] {W R : Type} [CommRing R] (w : PlaceWK K W)
    (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R) (ε : FF C →+* LaurentSeries R) : Prop :=
  ε (xF C) = HahnSeries.map w.xSeries ι.toRingHom ∧
    (∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) =
      ι (AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)))) ∧
    (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0)) ∧
    ∀ a : K, ε (algebraMap K (FF C) a) =
      HahnSeries.C (ι (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ)) a))

/-- **K0-E8.** The integral closure of `K[x]`. -/
noncomputable abbrev OC := integralClosure (Polynomial K) (FF C)

/-- **K0-E8.** -/
def IsPlaceValuation {R : Type} [CommRing R] (ε : FF C →+* LaurentSeries R) (P : Ideal (OC C)) :
    Prop :=
  ∀ (z : OC C) (k : ℕ), z ∈ P ^ k ↔ (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order)

end PlacesK

/-- `f` is monic in `y` (over `K`). -/
lemma toPoly_monic {K : Type} [Field K] (C : Curve K) : C.toPoly.Monic := by
  refine Polynomial.monic_X_pow_add ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right_of_eq_false _ _ (eq_false ?_)
  simp at hi; omega

end Risch.GC.K
