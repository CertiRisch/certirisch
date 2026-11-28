import Risch.G5.SheetZero2
import Risch.G5.K.InfBound
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 14: the weighted degree at infinity

At an infinite place `w`, `v_w(x) > 1` (`x⁻¹ = t` lies in `w`), a nonzero constant has value `1`, so
`v_w(b(x)) = v_w(x)^{deg b}`; `v_w(y)ⁿ = v_w(x)^{deg f}`. With `gcd(n, deg f) = 1` the terms
`b_j(x)·yʲ` of `z ∈ R` have distinct values, so `v_w(z)` is the largest of them. Hence
`v_w(z) ≤ v_w(x)^M` gives `n·deg b_j + j·deg f ≤ n·M` for every `b_j ≠ 0` (`Risch.G5.K.inf_wdegK`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The valuation at an infinite place, as a valuation on `FF C`. -/
noncomputable def vInf (w : InfPlace C) : Valuation (FF C) (WithZero (Multiplicative ℤ)) :=
  (w.1.valuation (FF C.atInf)).comap (phiInf C : FF C →+* FF C.atInf)

lemma vInf_apply (w : InfPlace C) (z : FF C) : vInf C w z = Place.val C (.inr w) z := rfl

/-- `Risch.G5.K`'s `vInf` at `K = ℚ` is ℚ's (debt 21 S7). -/
lemma vInfK_eq (w : InfPlace C) : Risch.G5.K.vInf C w = vInf C w := by
  ext z
  show Risch.GC.K.Place.val C (.inr w) z = Place.val C (.inr w) z
  rw [Risch.K0.Wrap.placeVal_eq]; rfl

lemma xF_atInf_eq : xF C.atInf = algebraMap (OC C.atInf) (FF C.atInf)
    (algebraMap ℚ[X] (OC C.atInf) Polynomial.X) :=
  Risch.G5.K.xF_atInf_eqK C

lemma one_lt_vInf_xF (w : InfPlace C) : 1 < vInf C w (xF C) :=
  vInfK_eq C w ▸ Risch.G5.K.one_lt_vInf_xFK C w

lemma vInf_xF_ne_zero (w : InfPlace C) : vInf C w (xF C) ≠ 0 :=
  vInfK_eq C w ▸ Risch.G5.K.vInf_xF_ne_zeroK C w

/-- **A polynomial's value at infinity.** -/
lemma vInf_poly (w : InfPlace C) (b : ℚ[X]) (hb : b ≠ 0) :
    vInf C w (ιA b) = vInf C w (xF C) ^ b.natDegree :=
  vInfK_eq C w ▸ Risch.G5.K.vInf_polyK C w b hb

lemma yF_pow_n {f : PQ} (hf : superF C = some f) : yF C ^ C.n = ιA (CPolynomial.toPoly f) :=
  Risch.G5.K.yF_pow_nK C hf

end Risch.G5
