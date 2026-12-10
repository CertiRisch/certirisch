import Risch.AlgC.M4.P6.SpecP
import Risch.AlgC.M4.P6.PrinP

/-!
# ADR 0062 P6 (C, item (e)): orders of products on P

`mulRed n F B₁ B₂`: the coefficient vector of `B₁·B₂ mod F` (`F` monic of degree `n` in `y`). At every point of the
curve its order is the sum of the orders (`ordP_mulRed`): `F` vanishes along every branch (`parP` at affine points,
`infDatumP`'s branch at infinity), and evaluation along a branch is a ring hom.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {E : Type} [Field E]

/-- The coefficients of `B mod F`. -/
noncomputable def modF (n : ℕ) (F B : E[X][X]) : Fin n → E[X] := fun k => (B %ₘ F).coeff k

lemma bivOfVec_modF (n : ℕ) (hn : 1 ≤ n) (F B : E[X][X]) (hmon : F.Monic) (hdeg : F.natDegree = n) :
    bivOfVec (modF n F B) = B %ₘ F := by
  ext1 j
  rw [bivOfVec, finsetSum_coeff]
  simp only [coeff_monomial, modF]
  by_cases hj : j < n
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => if_neg fun h => hb (Fin.ext h)) (by simp), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b _ => if_neg ?_]
    swap; · intro h; have := b.2; omega
    refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    have hlt := natDegree_modByMonic_lt B hmon (fun h => by rw [h, natDegree_one] at hdeg; omega)
    omega


/-- `B₁·B₂ mod F` as a coefficient vector. -/
noncomputable def mulRed (n : ℕ) (F : E[X][X]) (b₁ b₂ : Fin n → E[X]) : Fin n → E[X] :=
  modF n F (bivOfVec b₁ * bivOfVec b₂)

lemma evalSerL_eq_hom (a : E[X][X]) (Xs Ys : PowerSeries E) :
    evalSerL a Xs Ys = eval₂RingHom (eval₂RingHom PowerSeries.C Xs) Ys a := by
  rw [evalSerL, eval_map]; rfl

/-- `F` vanishes along `parP` at a smooth point of the curve. -/
lemma evalSerL_parP_self (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) :
    evalSerL F (parP F ξ η).1 (parP F ξ η).2 = 0 := by
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [parP, if_pos hy, ← shiftX_eval]; exact (brY_spec F ξ η h0 hy).1
  · rw [parP, if_neg hy, ← shiftY_eval]; exact (brX_spec F ξ η h0 (hsm.resolve_right hy)).1

lemma evalBr_eq_hom {n : ℕ} (b : Fin n → E[X]) (B : LaurentSeries E × LaurentSeries E) :
    evalBr b B = eval₂RingHom (eval₂RingHom (HahnSeries.C : E →+* LaurentSeries E) B.1) B.2 (bivOfVec b) := by
  simp only [evalBr, bivOfVec, map_sum, coe_eval₂RingHom, eval₂_monomial]

lemma evalBr_self (n : ℕ) (F : E[X][X]) (hF : F.natDegree < n + 1) (B : LaurentSeries E × LaurentSeries E) :
    eval₂RingHom (eval₂RingHom (HahnSeries.C : E →+* LaurentSeries E) B.1) B.2 F =
      evalBr (fun j : Fin (n + 1) => F.coeff j) B := by
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ hF, evalBr, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma ofENat_add (a b : ℕ∞) : Risch.G5.ofENat (a + b) = Risch.G5.ofENat a + Risch.G5.ofENat b := by
  induction a using ENat.recTopCoe with
  | top => exact (top_add _).symm
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact (add_top _).symm
    | coe b => simp only [Risch.G5.ofENat]; norm_cast

/-- **Orders of a product.** -/
theorem ordP_mulRed (n : ℕ) (hn : 1 ≤ n) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hmon : F.Monic) (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
    (b₁ b₂ : Fin n → E[X]) (P : PtK3 E) (hP : onCurveP n F P) :
    ordP n F (mulRed n F b₁ b₂) P = ordP n F b₁ P + ordP n F b₂ P := by
  have hmod : bivOfVec (mulRed n F b₁ b₂) = bivOfVec b₁ * bivOfVec b₂ - F * ((bivOfVec b₁ * bivOfVec b₂) /ₘ F) := by
    rw [mulRed, bivOfVec_modF n hn F _ hmon hdeg, eq_sub_iff_add_eq, modByMonic_add_div]
  rcases P with ⟨ξ, η⟩ | u
  · have h0 : evalAt F ξ η = 0 := hP
    have hF0 := evalSerL_parP_self F ξ η h0 (hsm.1 ξ η h0)
    show Risch.G5.ofENat (ordAff F _ ξ η) = Risch.G5.ofENat (ordAff F _ ξ η) + Risch.G5.ofENat (ordAff F _ ξ η)
    rw [← ofENat_add, ordAff, ordAff, ordAff, hmod, evalSerL_eq_hom, map_sub, map_mul, map_mul,
      ← evalSerL_eq_hom F, hF0, zero_mul, sub_zero, ← evalSerL_eq_hom, ← evalSerL_eq_hom,
      PowerSeries.order_mul]
  · have hmonn : F.coeff n = 1 := by rw [← hdeg]; exact hmon
    have hspec := (specP_infDatumP n F hsh hmonn hsep).2.2.2 u hP
    have hF0 : eval₂RingHom (eval₂RingHom (HahnSeries.C : E →+* LaurentSeries E) ((infDatumP n F).br u).1)
        ((infDatumP n F).br u).2 F = 0 := by
      rw [evalBr_self n F (by omega)]; exact hspec.1
    show (evalBr _ _).orderTop = (evalBr _ _).orderTop + (evalBr _ _).orderTop
    rw [evalBr_eq_hom, hmod, map_sub, map_mul, map_mul, hF0, zero_mul, sub_zero, ← evalBr_eq_hom,
      ← evalBr_eq_hom, HahnSeries.orderTop_mul]

end Risch.AlgC.M4.P6
