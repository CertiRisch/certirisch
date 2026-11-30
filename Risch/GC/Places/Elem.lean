import Risch.GC.Places.Valuation
import Risch.GC.Places.NumPolyL
import Risch.GC.K.Elem
import Risch.K0.CompatPl

/-!
# The place check's element series (ADR 0025 S7, stage G2b)

`PlaceW.elemSeries C B w T u` computes, for the element `z = Σⱼ uⱼ bⱼ` of the order (coordinates `u`
in the basis `B`), a numerator series and a denominator series: `z = num(x, y) / D(x)` with
`D = Π denⱼ` (`vecL_mul_den`). The numerator is computed with `y` truncated at `N` terms, so it is
exact to precision `N`; the denominator is exact to precision `T` (`approx_elem_num`,
`approx_elem_den`). `sord` reads off the `t`-order of an approximated series (`sord_spec`).
-/

namespace Risch.GC

open CompPoly Polynomial

/-! ## The element as numerator over denominator -/

section Field

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

end Field

/-! ## `sord` -/

lemma sord_spec (μ : PQ) (T : ℕ) (s : List PQ) :
    (∀ j < sord μ T s, nred μ (lget s j) = 0) ∧
      (sord μ T s < T → nred μ (lget s (sord μ T s)) ≠ 0) := by
  k0wrapH Risch.GC.K.sord_spec

section Approx

variable {μ : PQ} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- A reduced residue is zero iff its value is. -/
lemma ev_nred_eq_zero (a : PQ) : ev μ (nred μ a) = 0 ↔ nred μ a = 0 := by
  k0wrapH Risch.GC.K.ev_nred_eq_zero

include hμ in
/-- `sord` against an approximated series: the coefficients below it vanish (within the precision),
and the coefficient at it does not (when it is below the precision). -/
lemma sord_approx {T' T : ℕ} {s : List PQ} {S : PowerSeries (Kμ μ)} (hS : Approx μ T' s S) :
    (∀ j < sord μ T s, j < T' → PowerSeries.coeff j S = 0) ∧
      (sord μ T s < T → sord μ T s < T' → PowerSeries.coeff (sord μ T s) S ≠ 0) := by
  k0wrapH Risch.GC.K.sord_approx

end Approx

/-! ## The element series -/

section ElemSeries

variable {C : Curve} {B : OrderBasis} {w : PlaceW}

/-- `y`'s powers, as `elemSeries` computes them (with `y` truncated at `N` terms). -/
def ypowS (w : PlaceW) (T i : ℕ) : List PQ :=
  (List.range i).foldl (fun p _ => smul' w.μ T p ((List.range T).map (lget w.ys))) [1]

variable (hμ : (CPolynomial.toPoly w.μ).Monic)

include hμ in
/-- The numerator series is exact to precision `N` (where `y`'s truncation is). -/
lemma approx_elem_num {N T : ℕ} (hNT : N ≤ T) {Y : PowerSeries (Kμ w.μ)}
    (hY : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) (u : List PQ) :
    Approx w.μ N (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * Y ^ i) := by
  exact Risch.GC.K.approx_elem_num (C := C) (B := B) (w := Risch.GC.K.PlaceW.toK w) hμ hNT hY u

include hμ in
/-- The denominator series is exact to precision `T`. -/
lemma approx_elem_den (T : ℕ) (u : List PQ) :
    Approx w.μ T (w.elemSeries C B T u).2
      (Polynomial.aeval (xPS w) (CPolynomial.toPoly (denExcept B C.n C.n))) := by
  exact Risch.GC.K.approx_elem_den (C := C) (B := B) (w := Risch.GC.K.PlaceW.toK w) hμ T u

end ElemSeries

end Risch.GC
