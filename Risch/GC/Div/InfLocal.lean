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

lemma phiInf_xF : phiInf C (xF C) = (xF C.atInf)⁻¹ :=
  (Classical.choose_spec (atInf_equiv (C := C))).1

lemma phiInf_yF : phiInf C (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ :=
  (Classical.choose_spec (atInf_equiv (C := C))).2

/-- `φ` on `ℚ(x)`: `algebraMap ∘ sigK`. -/
lemma phiInf_algebraMap (r : RatFunc ℚ) :
    phiInf C (algebraMap (RatFunc ℚ) (FF C) r) = algebraMap (RatFunc ℚ) (FF C.atInf) (sigK r) := by
  have : (phiInf C : FF C →+* FF C.atInf).comp (algebraMap (RatFunc ℚ) (FF C)) =
      (algebraMap (RatFunc ℚ) (FF C.atInf)).comp sigK := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((((phiInf C : FF C →+* FF C.atInf).comp (algebraMap (RatFunc ℚ) (FF C))).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
        ((((algebraMap (RatFunc ℚ) (FF C.atInf)).comp sigK).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)) a
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [RatFunc.algebraMap_X, sigK_X, map_inv₀]
      exact phiInf_xF C
  exact RingHom.congr_fun this r

/-- `φ` on a polynomial of degree `≤ K`: `ιI (recip p K) = t^K · φ(ιA p)`. -/
lemma phiInf_recip (p : PQ) (K : ℕ) (hK : (CPolynomial.toPoly p).natDegree ≤ K) :
    ιI (CPolynomial.toPoly (recip p K)) = (xF C.atInf) ^ K * phiInf C (ιA (CPolynomial.toPoly p)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf),
    IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C), phiInf_algebraMap]
  rw [show algebraMap (Polynomial ℚ) (RatFunc ℚ) (CPolynomial.toPoly (recip p K)) =
      (RatFunc.X : RatFunc ℚ) ^ K * sigK (algebraMap (Polynomial ℚ) (RatFunc ℚ) (CPolynomial.toPoly p)) from
    ι_recip p K hK, map_mul, map_pow]
  rfl

end Phi

end Risch.GC
