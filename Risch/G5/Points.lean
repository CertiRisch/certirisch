import Risch.G5.OCEquiv
import Risch.G5.K.Points
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 5: points and places

For a checked place `w` (expansion `ε`, residue map `res : OC → ℚ(θ)`) and an embedding
`σ : ℚ(θ) → L`, `σ ∘ res` is the evaluation of `OC` at the point `(σ α, σ ys₀)` (`lift_res_eq_evPt`):
both are ring homs agreeing on `x` and `y`. When `σ` is injective (`μ` is irreducible), the kernel of
that evaluation is `w`'s prime (`ker_evPt`): a point lies on one place. Also `deg π ≤ deg μ`
(`Risch.G5.K.natDegree_pi_leK`: `α` has minimal polynomial `π`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

/-- ℚ's `evPt` is `Risch.G5.K`'s `evPtσ` at any `τ : ℚ →+* L` (there is only one; debt 21 S7). -/
lemma evPtσ_eq (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (τ : ℚ →+* L) (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f))
    (hab' : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a) :
    evPt C f hf gw hgw a b hab = Risch.G5.K.evPtσ C f hf ⟨gw.s, gw.t⟩ hgw τ a b hab' := by
  obtain rfl : τ = algebraMap ℚ L := Subsingleton.elim _ _
  rfl

include hε in
lemma ys_pow_lift (f : PQ) (hf : superF C = some f) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    σ (ev w.μ (lget w.ys 0)) ^ C.n = aeval (σ (ev w.μ w.α)) (CPolynomial.toPoly f) := by
  rw [aeval_def, Subsingleton.elim (algebraMap ℚ L) (σ.comp (algebraMap ℚ (Kμ w.μ)))]
  exact Risch.G5.K.ys_pow_liftK (Risch.K0.Wrap.isExp_toK hε) f hf he hys σ

include hε in
/-- **`σ ∘ res` is evaluation at the point `(σ α, σ ys₀)`.** -/
theorem lift_res_eq_evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    σ.comp (resW hε) = evPt C f hf gw hgw (σ (ev w.μ w.α)) (σ (ev w.μ (lget w.ys 0)))
      (ys_pow_lift hε f hf he hys σ) := by
  rw [evPtσ_eq f hf gw hgw (σ.comp (algebraMap ℚ (Kμ w.μ)))]
  exact Risch.G5.K.lift_res_eq_evPtK (Risch.K0.Wrap.isExp_toK hε) f hf ⟨gw.s, gw.t⟩ hgw he hys σ

include hε in
/-- **A point lies on one place:** for injective `σ`, the kernel of evaluation at `(σ α, σ ys₀)` is
`w`'s prime. -/
theorem ker_evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    RingHom.ker (evPt C f hf gw hgw (σ (ev w.μ w.α)) (σ (ev w.μ (lget w.ys 0)))
      (ys_pow_lift hε f hf he hys σ)) = placeW hε := by
  rw [evPtσ_eq f hf gw hgw (σ.comp (algebraMap ℚ (Kμ w.μ)))]
  exact Risch.G5.K.ker_evPtK (Risch.K0.Wrap.isExp_toK hε) f hf ⟨gw.s, gw.t⟩ hgw he hys σ

end Risch.G5
