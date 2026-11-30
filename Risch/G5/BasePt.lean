import Risch.G5.XMults

/-!
# ADR 0038 P4, part 2: the base point `A`

`A` is a listed rational unramified place (`baseOK`): its witness has `μ = X − r` (monic of
degree 1), `x_A = α(r)`, `y_A = ys₀(r)` (`ratPt`); its fibre's `π` is `X − x_A`
(`Risch.G5.K.pi_baseK`), and `ord_A(x − x_A) = 1` (`val_base` (deleted in debt 21 S7), from P3e).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW}

/-- The evaluation of the residue field at the rational root of a degree-`1` `μ`. -/
noncomputable def evR (w : PlaceW) (hμ : CPolynomial.toPoly w.μ = X - Polynomial.C (-(w.μ.coeff 0) / w.μ.coeff 1)) :
    Kμ w.μ →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) (-(w.μ.coeff 0) / w.μ.coeff 1) (by rw [hμ]; simp)

end Risch.G5
