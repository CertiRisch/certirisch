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

end Risch.GC.C2
