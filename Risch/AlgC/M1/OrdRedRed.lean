import Risch.AlgC.M1.OrdRedComp
import Risch.G5.RiemTaylor
import Risch.G5.RiemTorsRed

/-!
# ADR 0054 `ordRed`: the reduction maps agree with G5's

`oRedQ`/`oRedP` (computable, `ZMod p`) agree with G5's `rd`/`redPoly` (over `𝓀[𝕂]`) on `p`-integral
input.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgR : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

lemma algebraMap_zmod_eq_zmodK :
    algebraMap (ZMod p) 𝓀[𝕂] = (Risch.JacK.zmodK : ZMod p →+* 𝓀[𝕂]) :=
  RingHom.ext_zmod _ _

/-- The reduction of a `p`-integral rational. -/
lemma redQ_spec (q : ℚ) (hq : pInt p q = true) :
    algebraMap (ZMod p) 𝓀[𝕂] (oRedQ p q) = Risch.JacK.rd (algebraMap ℚ 𝕂 q) := by
  have hn : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1 := norm_rat_le_one_of_pInt q hq
  set z : ℤ_[p] := ⟨(q : ℚ_[p]), hn⟩
  rw [rd_algebraMap_of_coe q z rfl, rhoZ, RingHom.comp_apply, algebraMap_zmod_eq_zmodK]
  congr 1
  -- `toZMod z = num · den⁻¹`
  have hden : ((q.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    unfold pInt at hq
    simpa using hq
  have hz : z * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply Subtype.ext
    rw [PadicInt.coe_mul]
    show ((q : ℚ) : ℚ_[p]) * ((q.den : ℤ_[p]) : ℚ_[p]) = ((q.num : ℤ_[p]) : ℚ_[p])
    push_cast
    exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hz
  rw [map_mul, map_natCast, map_intCast] at h2
  unfold oRedQ
  rw [← h2, mul_assoc, mul_inv_cancel₀ hden, mul_one]

/-- The reduction of a `p`-integral polynomial. -/
lemma redP_spec (a : PQ) (ha : polyInt p a = true) :
    (CPolynomial.toPoly (oRedP p a)).map (algebraMap (ZMod p) 𝓀[𝕂]) =
      redPoly (p := p) (CPolynomial.toPoly a) := by
  ext k
  rw [coeff_map, redPoly, Risch.JacK.coeff_redP, toKK, coeff_map]
  have h1 : (CPolynomial.toPoly (oRedP p a)).coeff k =
      ((List.range (a.natDegree + 1)).map fun i => oRedQ p (a.coeff i)).getD k 0 :=
    Risch.JacK.tp_ofList _ k
  rw [h1, ← CPolynomial.coeff_toPoly]
  by_cases hk : k ≤ a.natDegree
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    apply redQ_spec
    unfold polyInt at ha
    simp only [List.all_eq_true, List.mem_range] at ha
    exact ha k (by omega)
  · rw [List.getD_eq_default _ _ (by simp; omega), map_zero]
    have : a.coeff k = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [this, map_zero, Risch.G5.rd_zero]

end Risch.AlgC.M1
