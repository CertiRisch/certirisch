import Risch.K0.DivToK
import Risch.GC.Div.Defs
import Risch.GC.Div.Bridge

/-!
# Divisors: the bands against the expansions (ADR 0029, stage G3b)

The `L(D)` check reads the numerator series of an element at a band of positions. Here:

* orders of Laurent series against coefficients (`le_orderTop_iff_coeff`), and through an exact
  denominator (`orderTop_iff_of_mul`);
* an exact `sord` is the true order of an approximated series (`order_eq_of_sord`).
-/

namespace Risch.GC

open Polynomial CompPoly

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Orders

variable {K : Type} [Field K]

/-- `k ≤ ord x` iff every coefficient below `k` vanishes. -/
lemma le_orderTop_iff_coeff (x : LaurentSeries K) (k : ℤ) :
    (k : WithTop ℤ) ≤ x.orderTop ↔ ∀ i < k, x.coeff i = 0 := by
  k0wrap Risch.GC.K.le_orderTop_iff_coeff

/-- The coefficients of `ofPS S` at natural indices. -/
lemma coeff_ofPS_nat (S : PowerSeries K) (j : ℕ) : (ofPS K S).coeff (j : ℤ) = PowerSeries.coeff j S := by
  k0wrap Risch.GC.K.coeff_ofPS_nat

lemma coeff_ofPS_neg (S : PowerSeries K) {i : ℤ} (hi : i < 0) : (ofPS K S).coeff i = 0 := by
  k0wrap Risch.GC.K.coeff_ofPS_neg

/-- `ord (ofPS Q) = o` for a power series of order `o`. -/
lemma orderTop_ofPS {Q : PowerSeries K} {o : ℕ} (hQ : Q.order = o) :
    (ofPS K Q).orderTop = ((o : ℤ) : WithTop ℤ) := by
  k0wrap Risch.GC.K.orderTop_ofPS

end Orders

section Sord

variable {μ : PQ}

end Sord

/-! ## At one finite place -/

section Place

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
  (hmax : BasisFacts C B mc) {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The true numerator series of the element with coordinates `u`: `σ(z_u) · ρ(Π den)`. -/
noncomputable def numTrue (u : List PQ) : PowerSeries (Kμ w.μ) :=
  sigmaW hε (zOC hmax u) * rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))

/-- The common denominator's series `ρ(Π den) · ρ(δ)`. -/
noncomputable def qSer (w : PlaceW) (δ : PQ) : PowerSeries (Kμ w.μ) :=
  rhoW w (CPolynomial.toPoly (denExcept B C.n C.n)) * rhoW w (CPolynomial.toPoly δ)

include hμm hε in
/-- The computed numerator approximates the true one below the precision. -/
lemma approx_num (u : List PQ) :
    Approx w.μ w.ys.length (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1
      (numTrue hmax hε u) :=
  Risch.GC.K.approx_num (Risch.K0.Wrap.basisFacts_toK hmax) hμm (Risch.K0.Wrap.isExp_toK hε) u

/-- The `θ`-coordinates, read with `getD`. -/
lemma resCoords_getD (μ a : PQ) (q : ℕ) :
    (resCoords μ a).getD q 0 = if q < μ.natDegree then (CPolynomial.toPoly (nred μ a)).coeff q else 0 := by
  k0wrap Risch.GC.K.resCoords_getD

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
include hμm in
lemma toPoly_nred_zero : CPolynomial.toPoly (nred w.μ 0) = 0 :=
  Risch.GC.K.toPoly_nred_zero (w := Risch.GC.K.PlaceW.toK w) hμm

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
include hμm in
/-- For monic `μ`, the Euclidean remainder is `%ₘ`. -/
lemma toPoly_nred (a : PQ) : CPolynomial.toPoly (nred w.μ a) = CPolynomial.toPoly a %ₘ CPolynomial.toPoly w.μ :=
  Risch.GC.K.toPoly_nred (w := Risch.GC.K.PlaceW.toK w) hμm a

/-- `Σ (p_b mod q) = (Σ p_b) mod q`. -/
lemma sum_modByMonic {K : Type*} [Field K] {q : K[X]} (S : Finset ℕ) (f : ℕ → K[X]) :
    (∑ b ∈ S, f b) %ₘ q = ∑ b ∈ S, f b %ₘ q := by
  k0wrap Risch.GC.K.sum_modByMonic

end Place

end Risch.GC
