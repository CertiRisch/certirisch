import Risch.K0.DivToK
import Risch.GC.Div.FibreLocal

/-!
# Divisors: the key lemma's hypotheses at infinity (ADR 0029, stage G3b)

`phiInf` on `ℚ(x)` is `x ↦ 1/t` (`phiInf_algebraMap`); on a polynomial of degree `≤ K` it is
`t^{-K}` times the reversal (`phiInf_recip`). With these, `infCoords`' `A′ⱼ` are the coordinates of
`φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` over the power basis of `C.atInf` (`phiInf_basis`).
-/

namespace Risch.GC

open Polynomial CompPoly

section Phi

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma phiInf_xF : phiInf C (xF C) = (xF C.atInf)⁻¹ := by
  rw [← Risch.K0.Wrap.phiInf_eq]; exact Risch.GC.K.phiInf_xF C

lemma phiInf_yF : phiInf C (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  rw [← Risch.K0.Wrap.phiInf_eq]; exact Risch.GC.K.phiInf_yF C

end Phi

section PowB

variable (D : Curve) [Fact (Irreducible D.toPolyK)]

/-- The power basis' elements evaluate to `Σ uᵢ(x) yⁱ` (no maximality certificate needed). -/
lemma vecL_powB (u : List PQ) :
    vecL (powB D.n) D u = ∑ i ∈ Finset.range D.n,
      algebraMap (Polynomial ℚ) (FF D) (CPolynomial.toPoly (lget u i)) * yF D ^ i := by
  k0wrap Risch.GC.K.vecL_powB

end PowB

lemma le_foldl_max_list (l : List ℤ) (a : ℤ) : ∀ x ∈ l, x ≤ l.foldl max a := by
  k0wrap Risch.GC.K.le_foldl_max_list

section Identity

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma xF_ne_zero (D : Curve) [Fact (Irreducible D.toPolyK)] : xF D ≠ 0 := by
  k0wrap Risch.GC.K.xF_ne_zero

omit [Fact (Irreducible C.toPolyK)] in
lemma getD_map_range {α : Type*} (f : ℕ → α) (z : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j z = f j := by
  k0wrap Risch.GC.K.getD_map_range

/-- **The identity at infinity:** `φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` has power-basis coordinates `A′ⱼ`
(`infCoords`). -/
lemma phiInf_basis (hmax : BasisFacts C B mc) (N : Mat) (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0)
    (d : List ℤ) (j : ℕ) (hj : j < C.n) :
    phiInf C ((xF C) ^ (d.getD j 0) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) *
      (xF C.atInf) ^ (infCoords C B N δ d).1 *
      ιI (CPolynomial.toPoly (recip (δ * denExcept B C.n C.n) (δ * denExcept B C.n C.n).natDegree)) =
    vecL (powB C.atInf.n) C.atInf ((infCoords C B N δ d).2.getD j []) := by
  rw [← Risch.K0.Wrap.phiInf_eq]
  exact Risch.GC.K.phiInf_basis C (Risch.K0.Wrap.basisFacts_toK hmax) N δ hδ d j hj

end Identity

/-! ## The power basis' numerators -/

lemma denExcept_powB (n j : ℕ) : denExcept (powB n) n j = 1 := by
  k0wrap Risch.GC.K.denExcept_powB

lemma lget_numPolyL_powB (n : ℕ) (a : List PQ) (i : ℕ) (hi : i < n) :
    lget (numPolyL (powB n) n a) i = lget a i := by
  k0wrap Risch.GC.K.lget_numPolyL_powB

/-! ## Orders through a Laurent denominator of exact order -/

lemma orderTop_iff_of_mulL {K : Type} [Field K] {z Qℓ : LaurentSeries K} {S : PowerSeries K} {o : ℤ}
    (hQ : Qℓ.orderTop = o) (hz : z * Qℓ = HahnSeries.ofPowerSeries ℤ K S) (k : ℤ) :
    (k : WithTop ℤ) ≤ z.orderTop ↔ ∀ j : ℕ, (j : ℤ) < k + o → PowerSeries.coeff j S = 0 := by
  k0wrap Risch.GC.K.orderTop_iff_of_mulL

end Risch.GC
