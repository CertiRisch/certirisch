import Risch.GC.C5c.NonWeierT
import Risch.AlgC.M2.Wronskian

/-!
# ADR 0065 C5c-5, L8-C (part 3b): `taylorC`'s rows are `ε_A(xᵃwᵢ*)`, and `det M_g · ∏ k! = [s⁰] ε_A(Wr)`

At a generic `A` (`D(x_A) ≠ 0`, every `dⱼ(x_A) ≠ 0`, `F_y(A) ≠ 0`), `branchC = WA` (part 3a), so
`taylorSer (i, a) = ε_A(xᵃwᵢ*)` (`epsA_fHolo`), and since `ε_A` commutes with the derivations (part 1),
`detK (taylorC …) · ∏ₖ k! = [s⁰] ε_A(Wr(xᵃwᵢ*))` (`detK_taylorC_mul`; class P's `detK_taylorP_ne_zero_iff` step).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032), as in C3. -/
local instance instFactMonicC5c5w (C : Curve ℚ) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ ℚ
local notation "dS" => PowerSeries.derivative (R := ℚ)

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

lemma epsA_biv (xA : ℚ) (Y : PowerSeries ℚ)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) (Q : ℚ[X][X]) :
    epsA xA Y hY (Q.eval₂ (algebraMap ℚ[X] (FF C)) (yF C)) =
      ofPS (Risch.AlgC.M4.evalSerL Q (PowerSeries.C xA + PowerSeries.X) Y) := by
  have hcomp : (epsA xA Y hY).comp (algebraMap ℚ[X] (FF C)) = (HahnSeries.ofPowerSeries ℤ ℚ).comp (atAHom xA) :=
    RingHom.ext (epsA_poly xA Y hY)
  rw [Polynomial.hom_eval₂, epsA_y, hcomp, ← Polynomial.hom_eval₂, Risch.AlgC.M4.evalSerL, Polynomial.eval_map]
  rfl

variable (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true)
  (hD : (tp (discB C.n mc)).eval xA ≠ 0) (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
  (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0)
  (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X)
    (Risch.AlgC.M4.branchA C xA (yA hA xA a hPA)) = 0)

include hD hden hfy in
/-- **`taylorC`'s rows are the expansions of `xᵃwᵢ*`.** -/
lemma epsA_fHolo (r : Fin (holoIdxC C.n δ).length) :
    epsA xA _ hY (fHolo C B mc δ r) = ofPS (taylorSer C.n mc xA a (holoIdxC C.n δ)[r]) := by
  have hlt : ((holoIdxC C.n δ)[r]).1 < C.n := (mem_holoIdxC (List.getElem_mem _)).1
  have hcD : PowerSeries.constantCoeff (atA xA (tp (discB C.n mc))) ≠ 0 := by rw [cc_atA]; exact hD
  rw [fHolo, dif_pos hlt, ustar, taylorSer, branchC_eq_WA hA xA a hPA hden hfy]
  simp only [map_mul, map_pow, map_sum, map_inv₀, epsA_x, epsA_poly, epsA_elemR xA _ hY hden, dif_pos hlt]
  rw [ofPS_inv hcD]
  exact (mul_assoc _ _ _).symm

include hD hden hfy in
/-- **`det M_g · ∏ k! = [s⁰] ε_A(Wr)`.** -/
lemma detK_taylorC_mul (Wser : PowerSeries ℚ)
    (hW : ofPS Wser = epsA xA _ hY (Risch.AlgC.M2.wronskianD (fHolo C B mc δ))) :
    detK (taylorC C.n mc xA a δ (holoIdxC C.n δ).length) * ∏ k : Fin (holoIdxC C.n δ).length, ((k : ℕ).factorial : ℚ) =
      PowerSeries.constantCoeff Wser := by
  classical
  set idx := holoIdxC C.n δ with hidx
  set d := idx.length with hd
  set P : Fin d → PowerSeries ℚ := fun r => taylorSer C.n mc xA a idx[r] with hP
  have hε : ∀ r, epsA xA _ hY (fHolo C B mc δ r) = ofPS (P r) := epsA_fHolo hA xA a hPA hD hden hfy hY
  have hWdet : Wser = (Matrix.of fun i j : Fin d => dS^[(j : ℕ)] (P i)).det := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
    rw [hW, Risch.AlgC.M2.wronskianD, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact epsA_iterate_deriv xA _ hY _ _ (hε i) j
  set Mt := Risch.G5.K.toMatK d (taylorC C.n mc xA a δ d) with hMt
  have hent : ∀ i k : Fin d, Mt i k = PowerSeries.coeff (k : ℕ) (P i) := by
    intro i k
    have hrow : (taylorC C.n mc xA a δ d).getD i [] = (List.range d).map fun k =>
        PowerSeries.coeff k (P i) := by
      rw [List.getD_eq_getElem _ _ (by rw [length_taylorC]; exact i.2)]
      simp only [taylorC_eq, List.getElem_map, hP]
      rfl
    simp only [hMt, Risch.G5.K.toMatK, Matrix.of_apply, Risch.GC.K.sgetK]
    rw [hrow, getD_map_range _ _ k.2]
  have hdetK : detK (taylorC C.n mc xA a δ d) = Mt.det :=
    Risch.G5.K.detK_eq_det_toMatK d _ (length_taylorC C.n mc xA a δ d) (length_row_taylorC C.n mc xA a δ d)
  rw [hdetK, hWdet, RingHom.map_det, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    PowerSeries.constantCoeff_iterate_derivative, hent, mul_comm]

end Risch.GC.C5c
