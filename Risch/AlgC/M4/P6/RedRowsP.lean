import Risch.AlgC.M4.P6.OrdRedP
import Risch.AlgC.M4.P6.OrdRowsPt
import Risch.AlgC.M4.P6.RedFrobP

/-!
# ADR 0062 P6 (C, the assembly): the run's reduced equations are the curve's reductions

`ordRedP` reads `F̄` and `F̄*` as coefficient lists mod `p` (`redListP` of the curve's and the curve at infinity's
lower coefficients). Over `𝓀[𝕂]` they are `redBivσ σ₀ C.toPoly` (`bivLL_redListP`) and, on class P,
`Fst n (redBivσ σ₀ C.toPoly)` (`bivLL_redListP_inf`, through `C.atInf.toPoly = Fst n C.toPoly` and
`redBivσ_Fst`), given `F`'s `p`-integrality.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2 Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgRR : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR in
/-- A polynomial with `p`-integral coefficients passes `polyIntK`. -/
lemma polyIntK_of_coeff (a : Poly K) (h : ∀ j, ‖σ₀ ((CPolynomial.toPoly a).coeff j)‖ ≤ 1) :
    polyIntK R a = true := by
  simp only [polyIntK, List.all_eq_true, List.mem_range]
  intro i _
  show pIntK R (a.coeff i) = true
  rw [CPolynomial.coeff_toPoly]
  exact (hR.isInt_iff _).2 (h i)

include hR in
/-- **The run's reduced equation is the curve's reduction.** -/
theorem bivLL_redListP (D : Curve K) (hv : D.low.length = D.n)
    (hint : ∀ i j, ‖σ₀ ((D.toPoly.coeff i).coeff j)‖ ≤ 1) :
    bivLL (L := 𝓀[𝕂]) (redListP R.p (D.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q))) =
      redBivσ σ₀ D.toPoly := by
  ext i j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivL, coeff_coeff_redBivσ, coeff_toPoly_curve D hv]
  have hlen : (D.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q)).length = D.n := by simp [hv]
  rcases lt_trichotomy i D.n with hi | rfl | hi
  · rw [if_neg (Nat.ne_of_lt hi), redListP, List.getD_append _ _ _ _ (by rw [hlen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hi), List.getElem_map]
    have hlow : polyIntK R (lget D.low i) = true := by
      refine polyIntK_of_coeff R hR _ fun j => ?_
      have := hint i j
      rwa [coeff_toPoly_curve D hv, if_neg (Nat.ne_of_lt hi)] at this
    have h := congrArg (fun P => P.coeff j) (redP_specK R hR (lget D.low i) hlow)
    rw [lget, List.getD_eq_getElem _ _ (by rw [hv]; exact hi)] at h hlow
    rw [← coeff_map, h, redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, lget,
      List.getD_eq_getElem _ _ (by rw [hv]; exact hi)]
  · rw [if_pos rfl, redListP, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
    simp only [List.getD_cons_zero, CPolynomial.toPoly_one, coeff_one]
    split_ifs
    · rw [map_one, map_one]; exact (Risch.JacK.rd_one (p := R.p)).symm
    · rw [map_zero, map_zero, rd_zero']
  · rw [if_neg (Nat.ne_of_gt hi), redListP, List.getD_eq_default _ _ (by simp [hlen]; omega),
      CPolynomial.toPoly_zero, coeff_zero, map_zero, lget,
      List.getD_eq_default _ _ (by rw [hv]; exact hi.le), CPolynomial.toPoly_zero, coeff_zero, map_zero, rd_zero']

omit [DecidableEq K] [CharZero K] in
lemma coeff_Fst {A : Type*} [Semiring A] (n : ℕ) (G : A[X][X]) (i : ℕ) :
    (Fst n G).coeff i = if i ≤ n then reflect (n - i) (G.coeff i) else 0 := by
  classical
  rw [Fst, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

omit [DecidableEq K] [CharZero K] in
/-- `redBivσ` commutes with `F ↦ F*` (coefficientwise). -/
lemma redBivσ_Fst (n : ℕ) (G : K[X][X]) : redBivσ σ₀ (Fst n G) = Fst n (redBivσ σ₀ G) := by
  ext i j
  rw [coeff_coeff_redBivσ, coeff_Fst, coeff_Fst]
  split_ifs
  · rw [coeff_reflect, coeff_reflect, coeff_coeff_redBivσ]
  · rw [coeff_zero, coeff_zero, map_zero, rd_zero']

include hR in
/-- **The run's reduced equation at infinity is `F̄*`** (class P). -/
theorem bivLL_redListP_inf (C : Curve K) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hint : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) :
    bivLL (L := 𝓀[𝕂]) (redListP R.p (C.atInf.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q))) =
      Fst C.n (redBivσ σ₀ C.toPoly) := by
  have hF := atInf_toPoly C hC (infExp_eq_one C hC hsq)
  have hintI : ∀ i j, ‖σ₀ ((C.atInf.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => by
    rw [hF, Fst, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · rw [coeff_reflect]; exact hint _ _
    · simp
  rw [bivLL_redListP R hR C.atInf (atInf_low_length C) hintI, hF, redBivσ_Fst R C.n C.toPoly]

end Risch.AlgC.M4.P6
