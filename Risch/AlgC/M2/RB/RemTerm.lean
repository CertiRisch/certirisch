import Risch.AlgC.M2.RB.RemNorm

/-!
# ADR 0058 part B, B4: M2-S18's term lemma (`ldTr`'s value)

For `μ` monic irreducible over `ℚ` and `X(ρ) ≠ 0` at every root: `ldTr`'s denominator is nonzero and
its value is `Σ_{μ(ρ)=0} c(ρ)·X(ρ)′/X(ρ)`. At each root, `c·S·P` with `P = (nT·X′)·X̃` (`yDer`, the
`y`-norm's adjugate column), and `S·N = Q`, `X·X̃ = N`; the root sum is the trace (`sum_evZ`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {J : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

section CurveB

variable {T : PQ} (hS : SupBase J.C) (hT : superF J.C = some T)
include hS hT

lemma T_ne_zero_B : T ≠ 0 := by
  obtain ⟨T', hT', -, h2⟩ := hS.sup
  rw [hT] at hT'
  cases hT'
  intro h0; subst h0
  rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero] at h2; omega

lemma n_pos_B : 0 < J.C.n := by have := two_le_n_of_superF hT; omega

/-- Products through `mulMatG` in `yVal`. -/
lemma yVal_mulVec_B (R : AlgReal J Ck L) (ρ : Ck) (b w : Fin J.C.n → ZQ) :
    yVal R ρ ((mulMatG J.C.n (CPolynomial.C T) b).mulVec w) = yVal R ρ b * yVal R ρ w := by
  have hrow := row_mulVec J.C.n (R.vx T) R.y (y_pow_vx_B hS hT R) (fun k => evZ R ρ (b k))
    (fun j => evZ R ρ (w j))
  rw [yVal, yVal, yVal, ← hrow, ← evZ_mapMatrix_mulMatG]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, RingHom.map_mulVec]
  rfl

lemma vx_nT_ne_B (R : AlgReal J Ck L) : R.vx (pC (J.C.n : ℚ) * T) ≠ 0 := by
  have hn := n_pos_B hS hT
  rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
  refine mul_ne_zero ?_ (vx_ne_zero_E hS.eis R (T_ne_zero_B hS hT))
  simp [AlgReal.vx, pC, CPolynomial.C_toPoly]; omega

/-- **One term's value** (`μ` monic irreducible, `X(ρ) ≠ 0` at its roots). -/
theorem ldTr_val_B (R : AlgReal J Ck L) {μ : PQ} (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ))
    (c : PQ) (X : Fin J.C.n → ZQ) (hX : ∀ ρ ∈ rootsZ Ck μ, yVal R ρ X ≠ 0) :
    (ldTr J.C.n T μ c X).d ≠ 0 ∧
      (R.toGE hS.eis).eVal (powB J.C.n) (ldTr J.C.n T μ c X) =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * (yVal R ρ X)′ / yVal R ρ X := by
  have hn := n_pos_B hS hT
  have hd : 0 < μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hsep : (tp μ).Separable := hirr.separable
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  set M := mulMatG J.C.n (CPolynomial.C T) X with hM
  set N := M.det with hN
  set w : Fin J.C.n → ZQ := fun i => M.adjugate i ⟨0, hn⟩ with hw
  set P := (mulMatG J.C.n (CPolynomial.C T) (yDer J.C.n T X)).mulVec w with hP
  set S := zInv μ N hd with hSdef
  have hldTr : ldTr J.C.n T μ c X = ⟨(List.range J.C.n).map (fun k => if h : k < J.C.n then
      trQ μ (zLift c * S * P ⟨k, h⟩) else 0), pC (J.C.n : ℚ) * T * (zMat μ N).det⟩ := by
    unfold ldTr; rw [dif_pos hn, dif_pos hd]
  -- the norms at the roots
  have hNρ : ∀ ρ ∈ rootsZ Ck μ, evZ R ρ N ≠ 0 := fun ρ hρ => yNorm_ne_B hS hT R ρ X (hX ρ hρ)
  have hQ : R.vx (zMat μ N).det ≠ 0 := zMat_det_ne R hμ hsep hd N hNρ
  have hnT := vx_nT_ne_B hS hT R
  have hdne : pC (J.C.n : ℚ) * T * (zMat μ N).det ≠ 0 := by
    intro h0
    have := congrArg (vxHom R) h0
    rw [map_mul, map_mul, map_zero, ← map_mul, vxHom_apply, vxHom_apply] at this
    exact mul_ne_zero hnT hQ this
  refine ⟨by rw [hldTr]; exact hdne, ?_⟩
  rw [hldTr, GReal.eVal]
  -- the numerator: `Σ_ρ c(ρ)·S(ρ)·P(ρ)`
  have hnum : ∑ j ∈ Finset.range (gin J).C.n, (R.toGE hS.eis).vx (lget ((List.range J.C.n).map (fun k =>
      if h : k < J.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) *
        (R.toGE hS.eis).bL (powB J.C.n) j =
      ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * yVal R ρ P := by
    change ∑ j ∈ Finset.range J.C.n, _ = _
    rw [← Fin.sum_univ_eq_sum_range (fun j => (R.toGE hS.eis).vx (lget _ j) * (R.toGE hS.eis).bL (powB J.C.n) j)]
    have h1 : ∀ j : Fin J.C.n, (R.toGE hS.eis).vx (lget ((List.range J.C.n).map (fun k =>
        if h : k < J.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) *
          (R.toGE hS.eis).bL (powB J.C.n) j =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * evZ R ρ (P j) * R.y ^ (j : ℕ) := by
      intro j
      rw [lget_map_range _ j.2, dif_pos j.2, show (R.toGE hS.eis).bL (powB J.C.n) j = R.y ^ (j : ℕ) from
        (R.toGE hS.eis).bL_powB (j : ℕ) j.2, show (R.toGE hS.eis).vx (trQ μ (zLift c * S * P ⟨j, j.2⟩)) =
          R.vx (trQ μ (zLift c * S * P j)) from rfl, ← sum_evZ R hμ hsep, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [map_mul, map_mul, evZ_zLift]
    rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [yVal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  -- at one root
  have hXρ := hX ρ hρ
  have hNe := hNρ ρ hρ
  have hρμ : cval ρ μ = 0 := cval_of_mem_rootsZ hμ0 hρ
  have hSN : evZ R ρ S * evZ R ρ N = R.vx (zMat μ N).det := zInv_mul R hμ hd hρμ N
  have hXW : yVal R ρ X * yVal R ρ w = evZ R ρ N := yNorm_mul_B hS hT R ρ hn X
  have hPv : yVal R ρ P = yVal R ρ (yDer J.C.n T X) * yVal R ρ w := yVal_mulVec_B hS hT R ρ _ _
  have hD := yDer_val_B hS hT R ρ X
  have hvx : R.vx (pC (J.C.n : ℚ) * T * (zMat μ N).det) =
      R.vx (pC (J.C.n : ℚ) * T) * R.vx (zMat μ N).det := by
    rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
  have hW : yVal R ρ w ≠ 0 := fun h0 => hNe (by rw [← hXW, h0, mul_zero])
  have hS0 : evZ R ρ S ≠ 0 := fun h0 => hQ (by rw [← hSN, h0, zero_mul])
  show _ / (R.toGE hS.eis).vx _ = _
  rw [show (R.toGE hS.eis).vx (pC (J.C.n : ℚ) * T * (zMat μ N).det) =
    R.vx (pC (J.C.n : ℚ) * T * (zMat μ N).det) from rfl, hvx, hPv, ← hD, ← hSN, ← hXW]
  field_simp

end CurveB

section Curve

variable {T : PQ} (hS : superM1 J.C = true) (hT : superF J.C = some T)
include hS hT

lemma T_ne_zero : T ≠ 0 :=
  T_ne_zero_B (supBase_of_superM1 hS) hT

lemma n_pos : 0 < J.C.n :=
  n_pos_B (supBase_of_superM1 hS) hT

/-- Products through `mulMatG` in `yVal`. -/
lemma yVal_mulVec (R : AlgReal J Ck L) (ρ : Ck) (b w : Fin J.C.n → ZQ) :
    yVal R ρ ((mulMatG J.C.n (CPolynomial.C T) b).mulVec w) = yVal R ρ b * yVal R ρ w :=
  yVal_mulVec_B (supBase_of_superM1 hS) hT R ρ b w

lemma vx_nT_ne (R : AlgReal J Ck L) : R.vx (pC (J.C.n : ℚ) * T) ≠ 0 :=
  vx_nT_ne_B (supBase_of_superM1 hS) hT R

/-- **One term's value** (`μ` monic irreducible, `X(ρ) ≠ 0` at its roots). -/
theorem ldTr_val (R : AlgReal J Ck L) {μ : PQ} (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ))
    (c : PQ) (X : Fin J.C.n → ZQ) (hX : ∀ ρ ∈ rootsZ Ck μ, yVal R ρ X ≠ 0) :
    (ldTr J.C.n T μ c X).d ≠ 0 ∧
      (R.toG hS).eVal (powB J.C.n) (ldTr J.C.n T μ c X) =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * (yVal R ρ X)′ / yVal R ρ X :=
  ldTr_val_B (supBase_of_superM1 hS) hT R hμ hirr c X hX

end Curve

end Risch.AlgC.M2
