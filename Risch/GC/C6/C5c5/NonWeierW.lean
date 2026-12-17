import Risch.GC.C6.C5c5.NonWeierT
import Risch.AlgC.M2.Wronskian
import Risch.GC.C5c.NonWeierP

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), L8-C (part 3b): `taylorCK`'s rows are `ε_A(xᵃwᵢ*)`, and `det M_g · ∏ k! = [s⁰] ε_A(Wr)`

At a generic `A` (`D(x_A) ≠ 0`, every `dⱼ(x_A) ≠ 0`, `F_y(A) ≠ 0`), `branchCK = WA` (part 3a), so
`taylorSerK (i, a) = ε_A(xᵃwᵢ*)` (`epsA_fHolo`), and since `ε_A` commutes with the derivations (part 1),
`detK (taylorCK …) · ∏ₖ k! = [s⁰] ε_A(Wr(xᵃwᵢ*))` (`detK_taylorC_mul`; class P's `detK_taylorP_ne_zero_iff` step).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (TabAlg holoIdxC)
open scoped Differential Risch

-- GI-D6's local instance (ADR 0032), as in C3, and the zero derivation of `K` (`C3FF`).
attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K
local notation "dS" => PowerSeries.derivative (R := K)

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

/-! C5c's `NonWeierP` length facts about `taylorC`, over `K` (`length_holoIdxC` is field-free and reused). -/

lemma length_taylorC (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) :
    (taylorCK n mc xA a δ d).length = (holoIdxC n δ).length := by
  rw [taylorC_eq, List.length_map]

lemma length_row_taylorC (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) :
    ∀ r ∈ taylorCK n mc xA a δ d, r.length = d := by
  intro r hr
  rw [taylorC_eq, List.mem_map] at hr
  obtain ⟨_, -, rfl⟩ := hr
  simp

lemma epsA_biv (xA : K) (Y : PowerSeries K)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) (Q : K[X][X]) :
    epsA xA Y hY (Q.eval₂ (algebraMap K[X] (FF C)) (yF C)) =
      ofPS (Risch.AlgC.M4.evalSerL Q (PowerSeries.C xA + PowerSeries.X) Y) := by
  have hcomp : (epsA xA Y hY).comp (algebraMap K[X] (FF C)) = (HahnSeries.ofPowerSeries ℤ K).comp (atAHom xA) :=
    RingHom.ext (epsA_poly xA Y hY)
  rw [Polynomial.hom_eval₂, epsA_y, hcomp, ← Polynomial.hom_eval₂, Risch.AlgC.M4.evalSerL, Polynomial.eval_map]
  rfl

variable (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true)
  (hD : (tp (discBK C.n mc)).eval xA ≠ 0) (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
  (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0)
  (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X)
    (Risch.AlgC.M4.branchA C xA (yA hA xA a hPA)) = 0)

include hD hden hfy in
/-- **`taylorCK`'s rows are the expansions of `xᵃwᵢ*`.** -/
lemma epsA_fHolo (r : Fin (holoIdxC C.n δ).length) :
    epsA xA _ hY (fHolo C B mc δ r) = ofPS (taylorSerK C.n mc xA a (holoIdxC C.n δ)[r]) := by
  have hlt : ((holoIdxC C.n δ)[r]).1 < C.n := (mem_holoIdxC (List.getElem_mem _)).1
  have hcD : PowerSeries.constantCoeff (atAK xA (tp (discBK C.n mc))) ≠ 0 := by rw [cc_atA]; exact hD
  rw [fHolo, dif_pos hlt, ustar, taylorSerK, branchC_eq_WA hA xA a hPA hden hfy]
  simp only [map_mul, map_pow, map_sum, map_inv₀, epsA_x, epsA_poly, epsA_elemR xA _ hY hden, dif_pos hlt]
  rw [ofPS_inv hcD]
  exact (mul_assoc _ _ _).symm

include hD hden hfy in
/-- **`det M_g · ∏ k! = [s⁰] ε_A(Wr)`.** -/
lemma detK_taylorC_mul (Wser : PowerSeries K)
    (hW : ofPS Wser = epsA xA _ hY (Risch.AlgC.M2.wronskianD (fHolo C B mc δ))) :
    detK (taylorCK C.n mc xA a δ (holoIdxC C.n δ).length) * ∏ k : Fin (holoIdxC C.n δ).length, ((k : ℕ).factorial : K) =
      PowerSeries.constantCoeff Wser := by
  classical
  set idx := holoIdxC C.n δ with hidx
  set d := idx.length with hd
  set P : Fin d → PowerSeries K := fun r => taylorSerK C.n mc xA a idx[r] with hP
  have hε : ∀ r, epsA xA _ hY (fHolo C B mc δ r) = ofPS (P r) := epsA_fHolo hA xA a hPA hD hden hfy hY
  have hWdet : Wser = (Matrix.of fun i j : Fin d => dS^[(j : ℕ)] (P i)).det := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [hW, Risch.AlgC.M2.wronskianD, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact epsA_iterate_deriv xA _ hY _ _ (hε i) j
  set Mt := Risch.G5.K.toMatK d (taylorCK C.n mc xA a δ d) with hMt
  have hent : ∀ i k : Fin d, Mt i k = PowerSeries.coeff (k : ℕ) (P i) := by
    intro i k
    have hrow : (taylorCK C.n mc xA a δ d).getD i [] = (List.range d).map fun k =>
        PowerSeries.coeff k (P i) := by
      rw [List.getD_eq_getElem _ _ (by rw [length_taylorC]; exact i.2)]
      simp only [taylorC_eq, List.getElem_map, hP]
      rfl
    simp only [hMt, Risch.G5.K.toMatK, Matrix.of_apply, Risch.GC.K.sgetK]
    rw [hrow, getD_map_range _ _ k.2]
  have hdetK : detK (taylorCK C.n mc xA a δ d) = Mt.det :=
    Risch.G5.K.detK_eq_det_toMatK d _ (length_taylorC C.n mc xA a δ d) (length_row_taylorC C.n mc xA a δ d)
  rw [hdetK, hWdet, RingHom.map_det, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    PowerSeries.constantCoeff_iterate_derivative, hent, mul_comm]

end Risch.GC.C5c.OverK
