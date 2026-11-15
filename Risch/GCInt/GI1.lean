import Risch.GCInt.Real

/-!
# ADR 0032 stage GI1: GI-S2 and GI-S3

The derivative matrix and the Hermite certificate, in every realization: the spike's `deriv_bE`
and `herm_sound` in `FF C`, the source check in `FF C` (`src_val`), transferred by the differential
ring hom `R.toFF : FF C → L`. Statements verbatim from ADR 0032 Appendix A.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential Risch

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

/-! ## The source check in `FF C` -/

section Src

variable {inp : GInput} [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF inp.C)

/-- **The source check, in `FF C`:** `g = Σ gⱼ bⱼ / g.d` is `Σ numᵢ yⁱ / den`. -/
lemma src_val (c : GCert) (hv : inp.C.low.length = inp.C.n) (hdn : ∀ j < inp.C.n, lget c.B.den j ≠ 0)
    (hs : checkSrcG inp c = true) :
    c.g.val inp.C c.B = yval inp.C inp.num * (ιA (tp inp.den))⁻¹ := by
  simp only [checkSrcG, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨hgd, hden⟩, hl⟩ := hs
  set n := inp.C.n
  have e := yval_eq_of_leqN inp.C hl
  rw [yval_yreduce inp.C hv, yval_yreduce inp.C hv, yval_lscale, yval_lscale, yval_lsum] at e
  simp only [yval_lscale] at e
  have hdA : ∀ j < n, ιA (tp (lget c.B.den j)) ≠ 0 := fun j hj => ιA_ne (hdn j hj)
  have hall0 : denExcept c.B n n ≠ 0 := by
    intro h0
    have h1 := congrArg CPolynomial.toPoly h0
    rw [toPoly_denAll, CPolynomial.toPoly_zero] at h1
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h1)
    exact hdn k (List.mem_range.1 hk) (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))
  have hall : ιA (tp (denExcept c.B n n)) ≠ 0 := ιA_ne hall0
  have hgA : ιA (tp c.g.d) ≠ 0 := ιA_ne hgd
  have hdenA : ιA (tp inp.den) ≠ 0 := ιA_ne hden
  have hterm : ∀ j ∈ Finset.range n, ιA (tp (lget c.g.c j)) * bE inp.C c.B j =
      ιA (tp (lget c.g.c j * denExcept c.B n j)) * yval inp.C (c.B.num.getD j []) *
        (ιA (tp (denExcept c.B n n)))⁻¹ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [bE, ← toPoly_denExcept_mul c.B n j hj', CPolynomial.toPoly_mul, map_mul, map_mul]
    have h1 := hdA j hj'
    have h2 : ιA (tp (denExcept c.B n j)) ≠ 0 := by
      intro h0; apply hall; rw [← toPoly_denExcept_mul c.B n j hj', map_mul, h0, zero_mul]
    field_simp
  rw [BElt.val, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  field_simp
  simp only [CPolynomial.toPoly_mul, map_mul] at e ⊢
  linear_combination e

end Src

/-! ## GI-S2, GI-S3 -/

section Stmts

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- A checked curve's `f` is irreducible over `ℚ(x)` (G1's S1, through `checkCurveG`). -/
lemma checkCurveG_irr {c : GCert} (hc : checkCurveG inp c = true) : Irreducible inp.C.toPolyK := by
  simp only [checkCurveG, Bool.and_eq_true] at hc
  exact irreducible_of_checkIrr inp.C c.a c.irr hc.1.1.1.1

lemma checkCurveG_valid {c : GCert} (hc : checkCurveG inp c = true) : inp.C.low.length = inp.C.n := by
  simp only [checkCurveG, Bool.and_eq_true, checkIrr, Curve.Valid, decide_eq_true_eq, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.2

/-- **GI-S2 (GI1).** In a realization, the derivative matrix holds: `E·bᵢ′ = Σₖ Mᵢₖ bₖ`. -/
theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (h : checkDeriv inp.C c.B c.dw = true) (i : ℕ) (hi : i < inp.C.n) :
    R.vx c.dw.E * (R.bL c.B i)′ = ∑ k ∈ Finset.range inp.C.n, R.vx (mget c.dw.M i k) * R.bL c.B k := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hb := deriv_bE h hi
  have := congrArg R.toFF hb
  rw [map_mul, R.toFF_ιA, R.toFF_deriv, R.toFF_bE, map_sum] at this
  rw [this]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]

/-- **GI-S3 (GI1).** The Hermite check and the source check: `g = h′ + r` in every realization. -/
theorem GReal.herm_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :
    R.gVal = (R.eVal c.B c.hw.h)′ + R.eVal c.B c.hw.r := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hdn : ∀ j < inp.C.n, lget c.B.den j ≠ 0 := by
    simp only [checkHerm, checkDeriv, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      List.mem_range] at h
    exact fun j hj => (h.1.1.1.1.1.1.2 j hj).1
  obtain ⟨hhs, -⟩ := Risch.GCInt.herm_sound h
  have hsrc := src_val c (checkCurveG_valid hc) hdn hs
  have := congrArg R.toFF hhs
  rw [map_add, R.toFF_deriv, R.toFF_val, R.toFF_val, R.toFF_val] at this
  rw [← this, ← R.toFF_val, hsrc, map_mul, map_inv₀, R.toFF_yval, R.toFF_ιA, GReal.gVal, div_eq_mul_inv]

end Stmts

end Risch.GCInt
