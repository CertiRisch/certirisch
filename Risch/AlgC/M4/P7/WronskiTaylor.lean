import Risch.AlgC.M4.BranchA
import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M4.B5
import Risch.G5.K.Det
import Risch.AlgC.M4.P7.Wronski

/-!
# ADR 0062 P7 (B, P7-S3 step 2): the Taylor determinant at `A` is a polynomial `B` evaluated at `A`

Along A's branch `Φ : P ↦ P(x_A + s, Y(s))` (`evalHomL`), with `F(A) = 0` and `F_y(A) ≠ 0`:
* the chain rule (`deriv_evalHomL`), and `F(x_A + s, Y) = 0`, give `D(Φ P)·Φ(F_y) = Φ(δP)` with
  `δP := P_x·F_y − P_y·F_x` (`deriv_mul_fy`);
* so `D^k(Φ h · Φ(F_y)⁻¹) = Φ(P_k h)·Φ(F_y)^{−(2k+1)}` (`iterate_deriv_f`), where `P_0 = h` and
  `P_{k+1} = δ(P_k)·F_y − (2k+1)·P_k·δ(F_y)` (`wPk`), polynomials independent of `A`;
* hence the Wronskian of the `ω_h/ds` is `Φ(B)·Φ(F_y)^{−g²}`, `B := det [P_k h_i]` (`wB`), and since
  `constantCoeff (D^k f) = k!·[s^k] f`, **`det M_g(A) ≠ 0 ↔ B(x_A, y_A) ≠ 0`** (`detK_taylorP_ne_zero_iff`).
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4.P7

open Risch.AlgC.M4

section Chain

variable {K : Type} [Field K]

local notation "D" => PowerSeries.derivative (R := K)

theorem deriv_eval₂C (a : K[X]) (Xs : PowerSeries K) :
    D (a.eval₂ PowerSeries.C Xs) = (derivative a).eval₂ PowerSeries.C Xs * D Xs := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n c =>
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      PowerSeries.derivative_C]
    simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero, map_mul, map_natCast]
    ring

theorem dXL_add (P Q : K[X][X]) : dXL (P + Q) = dXL P + dXL Q := by
  ext1 i; simp [coeff_dXL', derivative_add]

/-- **The chain rule** along `(X(s), Y(s))`. -/
theorem deriv_evalHomL (Xs Ys : PowerSeries K) (P : K[X][X]) :
    D (evalHomL Xs Ys P) = evalHomL Xs Ys (dXL P) * D Xs + evalHomL Xs Ys (derivative P) * D Ys := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, dXL_add, derivative_add, map_add, map_add]; ring
  | monomial j a =>
    have hd : dXL (monomial j a) = monomial j (derivative a) := by
      ext1 i; rw [coeff_dXL', coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hd, derivative_monomial]
    simp only [evalHomL, coe_eval₂RingHom, eval₂_monomial, coe_eval₂RingHom]
    rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_eval₂C]
    simp only [smul_eq_mul, nsmul_eq_mul, eval₂_mul, eval₂_natCast, map_natCast]
    ring

end Chain

section Taylor

variable {K : Type} [Field K]

local notation "D" => PowerSeries.derivative (R := K)

/-- `δP = P_x·F_y − P_y·F_x` (`F_y · d/dx` on the curve). -/
noncomputable def wdelta (F P : K[X][X]) : K[X][X] := dXL P * derivative F - derivative P * dXL F

/-- `P_0 = h`, `P_{k+1} = δ(P_k)·F_y − (2k+1)·P_k·δ(F_y)`. -/
noncomputable def wPk (F h : K[X][X]) : ℕ → K[X][X]
  | 0 => h
  | k + 1 => wdelta F (wPk F h k) * derivative F - ((2 * k + 1 : ℕ) : K[X][X]) * wPk F h k * wdelta F (derivative F)

/-- The monomial `xⁱyʲ` of `holoIdxP`'s index `(i, j)`. -/
noncomputable def hmon (ij : ℕ × ℕ) : K[X][X] := monomial ij.2 (monomial ij.1 1)

/-- `B`'s matrix `[P_k(h_i)]`. -/
noncomputable def wBmat (C : Curve K) : Matrix (Fin (holoIdxP C.n).length) (Fin (holoIdxP C.n).length) K[X][X] :=
  fun i k => wPk C.toPoly (hmon ((holoIdxP C.n).get i)) k

/-- **P7-W2's polynomial `B`.** -/
noncomputable def wB (C : Curve K) : K[X][X] := (wBmat C).det

variable (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
  (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)

local notation "Φ" => evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)

include hA hfy

theorem cc_Φ (P : K[X][X]) : PowerSeries.constantCoeff (Φ P) = evalAt P xA yA := by
  rw [← evalSerL_eq, constantCoeff_evalSerL, (branchA_spec C xA yA hA hfy).2]
  simp

theorem deriv_mul_fy (P : K[X][X]) :
    D (Φ P) * Φ (derivative C.toPoly) = Φ (wdelta C.toPoly P) := by
  have hF : Φ C.toPoly = 0 := by rw [← evalSerL_eq]; exact (branchA_spec C xA yA hA hfy).1
  have hXs : D (PowerSeries.C xA + PowerSeries.X) = 1 := by
    rw [map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add]
  have h0 := deriv_evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA) C.toPoly
  rw [hF, map_zero, hXs, mul_one] at h0
  rw [deriv_evalHomL, hXs, mul_one, wdelta, map_sub, map_mul, map_mul]
  linear_combination (-(Φ (derivative P))) * h0

theorem iterate_deriv_f (h : K[X][X]) (k : ℕ) :
    D^[k] (Φ h * (Φ (derivative C.toPoly))⁻¹) =
      Φ (wPk C.toPoly h k) * (Φ (derivative C.toPoly))⁻¹ ^ (2 * k + 1) := by
  set fy := Φ (derivative C.toPoly) with hfydef
  set u := fy⁻¹ with hudef
  have hcc : PowerSeries.constantCoeff fy ≠ 0 := by rw [hfydef, cc_Φ C xA yA hA hfy]; exact hfy
  have hu : fy * u = 1 := PowerSeries.mul_inv_cancel _ hcc
  have hdP : ∀ P, D (Φ P) = Φ (wdelta C.toPoly P) * u := fun P => by
    rw [← deriv_mul_fy C xA yA hA hfy P, mul_assoc, hu, mul_one]
  have hdu : D u = -(u ^ 3 * Φ (wdelta C.toPoly (derivative C.toPoly))) := by
    have h1 : D (fy * u) = 0 := by rw [hu, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hfydef, hdP] at h1
    linear_combination u * h1 - (D u) * hu
  induction k with
  | zero => simp [wPk]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, PowerSeries.derivative_pow, hdP, hdu, wPk]
    simp only [smul_eq_mul, map_sub, map_mul, map_natCast, Nat.add_sub_cancel]
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    linear_combination (-(Φ (wdelta C.toPoly (wPk C.toPoly h k)) * u ^ (2 * k + 2))) * hu

end Taylor

section Main

variable {K : Type} [Field K] [CharZero K]

variable (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
  (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)

local notation "Φ" => evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)

include hA hfy

/-- The Wronskian of the `ω_h/ds` is `Φ(B)·Φ(F_y)^{−g²}`. -/
theorem det_wmat_f :
    (wmat fun i : Fin (holoIdxP C.n).length => Φ (hmon ((holoIdxP C.n).get i)) * (Φ (derivative C.toPoly))⁻¹).det =
      Φ (wB C) * ∏ k : Fin (holoIdxP C.n).length, (Φ (derivative C.toPoly))⁻¹ ^ (2 * (k : ℕ) + 1) := by
  have hw : (wmat fun i : Fin (holoIdxP C.n).length => Φ (hmon ((holoIdxP C.n).get i)) * (Φ (derivative C.toPoly))⁻¹) =
      (wBmat C).map Φ * Matrix.diagonal
        (fun k : Fin (holoIdxP C.n).length => (Φ (derivative C.toPoly))⁻¹ ^ (2 * (k : ℕ) + 1)) := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_diagonal]
    simp only [wmat, Matrix.map_apply, wBmat]
    exact iterate_deriv_f C xA yA hA hfy _ k
  rw [hw, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det, wB]

/-- **P7-W2. The Taylor determinant at `A` vanishes iff `B` does** (`F(A) = 0`, `F_y(A) ≠ 0`). -/
theorem detK_taylorP_ne_zero_iff :
    Risch.GC.K.detK (taylorP C xA yA (holoIdxP C.n).length) ≠ 0 ↔ evalAt (wB C) xA yA ≠ 0 := by
  classical
  set g := (holoIdxP C.n).length with hg
  set fy := Φ (derivative C.toPoly) with hfydef
  set u := fy⁻¹ with hudef
  have hcc : PowerSeries.constantCoeff fy = evalAt (derivative C.toPoly) xA yA := cc_Φ C xA yA hA hfy _
  set f : Fin g → PowerSeries K := fun i => Φ (hmon ((holoIdxP C.n).get i)) * u with hfdef
  set Mt := Risch.G5.K.toMatK g (taylorP C xA yA g) with hMt
  have hent : ∀ i k : Fin g, Mt i k = PowerSeries.coeff (k : ℕ) (f i) := by
    intro i k
    have hrow : (taylorP C xA yA g).getD i [] = (List.range g).map fun k =>
        taylorEntry C xA yA ((holoIdxP C.n).get i).1 ((holoIdxP C.n).get i).2 k := by
      rw [List.getD_eq_getElem _ _ (by rw [taylorP, List.length_map]; exact i.2)]
      simp [taylorP]
    simp only [hMt, Risch.G5.K.toMatK, Matrix.of_apply, Risch.GC.K.sgetK]
    rw [hrow, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    simp only [taylorEntry, hfdef, hmon, evalSerL_eq, hudef, hfydef, List.get_eq_getElem]
  have hdetK : Risch.GC.K.detK (taylorP C xA yA g) = Mt.det :=
    Risch.G5.K.detK_eq_det_toMatK g _ (by simp [taylorP, hg]) (by
      intro r hr
      simp only [taylorP, List.mem_map] at hr
      obtain ⟨a, _, rfl⟩ := hr
      simp)
  have hw : wmat f = (wBmat C).map Φ * Matrix.diagonal (fun k : Fin g => u ^ (2 * (k : ℕ) + 1)) := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_diagonal]
    simp only [wmat, hfdef, Matrix.map_apply, wBmat]
    exact iterate_deriv_f C xA yA hA hfy _ k
  have h1 : PowerSeries.constantCoeff (wmat f).det =
      evalAt (wB C) xA yA * ∏ k : Fin g, (evalAt (derivative C.toPoly) xA yA)⁻¹ ^ (2 * (k : ℕ) + 1) := by
    rw [hw, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul, map_prod]
    simp only [map_pow, hudef, PowerSeries.constantCoeff_inv, hcc]
    rw [wB, cc_Φ C xA yA hA hfy]
  have h2 : PowerSeries.constantCoeff (wmat f).det = Mt.det * ∏ k : Fin g, ((k : ℕ).factorial : K) := by
    rw [RingHom.map_det, ← Matrix.det_diagonal, ← Matrix.det_mul]
    congr 1
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, wmat,
      PowerSeries.constantCoeff_iterate_derivative, hent, mul_comm]
  have hP1 : ∏ k : Fin g, ((k : ℕ).factorial : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hP2 : ∏ k : Fin g, (evalAt (derivative C.toPoly) xA yA)⁻¹ ^ (2 * (k : ℕ) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (inv_ne_zero hfy)
  have hE := h2.symm.trans h1
  rw [hdetK]
  constructor
  · intro h hB
    rw [hB, zero_mul] at hE
    exact mul_ne_zero h hP1 hE
  · intro hB h
    rw [h, zero_mul] at hE
    exact mul_ne_zero hB hP2 hE.symm

end Main

end Risch.AlgC.M4.P7
