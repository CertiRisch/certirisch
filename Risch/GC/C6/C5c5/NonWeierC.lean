import Risch.GC.C6.C5c5.NonWeierW

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), L8-C: non-Weierstrass rational base points are generic (`exists_nonWeierC`)

`Wr := Wr(xᵃwᵢ*) ≠ 0` in `FF C` (L8 = M2's `wronskianD_ne_zero`, with S12 and `linIndep_fHolo`). Write
`q₁·Wr⁻¹ = Q₁(x, y)` and `q₂·F_y⁻¹ = Q₂(x, y)` (C3's `exists_biv`), and take `R := D·∏ⱼdⱼ·q₁·q₂`. At a rational `A`
with `R(x_A) ≠ 0`: `q₂(x_A) = Q₂(A)·F_y(A)` (through `χ_A`) gives `F_y(A) ≠ 0`; then `ε_A` exists, `ε_A(Wr⁻¹)` is a power
series (`q₁(x_A) ≠ 0`), so `[s⁰] ε_A(Wr) ≠ 0`, and `det M_g · ∏ k! = [s⁰] ε_A(Wr)` (part 3b).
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

local instance instCharZeroFF (C : Curve K) [Fact (Irreducible C.toPolyK)] : CharZero (FF C) :=
  charZero_of_injective_algebraMap (algebraMap K (FF C)).injective

lemma deriv_ratFF (q : K) : (algebraMap K (FF C) q)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), DifferentialAlgebra.deriv_algebraMap,
    RatFunc.algebraMap_eq_C, Risch.deriv_C, map_zero]

/-- `F_y(x, y)` in `FF C`. -/
noncomputable def FyF (C : Curve K) : FF C := (derivative C.toPoly).eval₂ (algebraMap K[X] (FF C)) (yF C)

lemma FyF_ne_zero : FyF C ≠ 0 := by
  have hsep : C.toPolyK.Separable := (Fact.out : Irreducible C.toPolyK).separable
  have hroot : C.toPolyK.eval₂ (algebraMap (RatFunc K) (FF C)) (yF C) = 0 := by
    rw [AdjoinRoot.algebraMap_eq, yF]; exact AdjoinRoot.eval₂_root C.toPolyK
  have h := hsep.eval₂_derivative_ne_zero (algebraMap (RatFunc K) (FF C)) hroot
  intro h0
  apply h
  rw [show derivative C.toPolyK = (derivative C.toPoly).map (algebraMap K[X] (RatFunc K)) from
    Polynomial.derivative_map _ _, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact h0

lemma chiA_biv (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (P : K[X][X]) :
    chiA hA xA a hPA (P.eval₂ (algebraMap K[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩) =
      Risch.AlgC.M4.evalAt P xA (yA hA xA a hPA) := by
  rw [Polynomial.hom_eval₂, Risch.AlgC.M4.evalAt, Polynomial.eval_map, yA]
  congr 1
  exact RingHom.ext fun q => chiA_algebraMap hA xA a hPA q

lemma biv_O (P : K[X][X]) :
    ((P.eval₂ (algebraMap K[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ : Risch.GC.K.OC C) : FF C) =
      P.eval₂ (algebraMap K[X] (FF C)) (yF C) :=
  Polynomial.hom_eval₂ P (algebraMap K[X] (Risch.GC.K.OC C)) (Risch.GC.K.OC C).val.toRingHom ⟨yF C, yF_mem_OC⟩

/-! ## The pieces of L8-C (kept separate for base points in an extension of `K`) -/

lemma delta_length_of_accept (hA : AC.checkAccept C B mc Bi mci δ = true) : δ.length = C.n := by
  have h := hA
  unfold AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

/-- Every basis denominator `dⱼ` is nonzero. -/
lemma den_ne_zero_of_accept (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) : tp (lget B.den j) ≠ 0 := by
  have hm := checkMax_of_accept hA
  have hf := KR.checkMaxAt_basis (by have := hm; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  exact fun h0 => hf.order.den_ne j j.2 (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))

/-- **L8**: `Wr(xᵃwᵢ*) ≠ 0` in `FF C`. -/
lemma wronskian_fHolo_ne_zero (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AC.checkAccept C B mc Bi mci δ = true) :
    Risch.AlgC.M2.wronskianD (fHolo C B mc δ) ≠ 0 :=
  Risch.AlgC.M2.wronskianD_ne_zero (k := K) (fun c hc => const_of_deriv_eq_zero hn hl hA c hc)
    deriv_ratFF _ (linIndep_fHolo hA)

/-- **`R := D·∏ⱼdⱼ·q₁·q₂ ≠ 0`.** -/
lemma R_ne_zero (hA : AC.checkAccept C B mc Bi mci δ = true) {q1 q2 : K[X]} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) :
    tp (discBK C.n mc) * (∏ j : Fin C.n, tp (lget B.den j)) * q1 * q2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (discB_ne_zero hA)
    (Finset.prod_ne_zero_iff.2 fun j _ => den_ne_zero_of_accept hA j)) hq1) hq2

/-- `R(x_A) ≠ 0` unpacked. -/
lemma R_eval_ne_zero {xA : K} {q1 q2 : K[X]}
    (hR : (tp (discBK C.n mc) * (∏ j : Fin C.n, tp (lget B.den j)) * q1 * q2).eval xA ≠ 0) :
    (tp (discBK C.n mc)).eval xA ≠ 0 ∧ (∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0) ∧ q1.eval xA ≠ 0 ∧
      q2.eval xA ≠ 0 := by
  simp only [eval_mul, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hR
  obtain ⟨⟨⟨hD, hden⟩, hq1A⟩, hq2A⟩ := hR
  exact ⟨hD, fun j => hden j (Finset.mem_univ _), hq1A, hq2A⟩

/-- **`F_y(A) ≠ 0`** from `q₂·F_y⁻¹ = Q₂(x, y)` and `q₂(x_A) ≠ 0`, through `χ_A`. -/
lemma fy_ne_zero_of_q2 (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) {Q2 : K[X][X]} {q2 : K[X]}
    (h2 : algebraMap K[X] (FF C) q2 * (FyF C)⁻¹ = Q2.eval₂ (algebraMap K[X] (FF C)) (yF C))
    (hq2A : q2.eval xA ≠ 0) :
    Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0 := by
  have hFF : algebraMap K[X] (FF C) q2 = Q2.eval₂ (algebraMap K[X] (FF C)) (yF C) * FyF C := by
    rw [← h2, mul_assoc, inv_mul_cancel₀ FyF_ne_zero, mul_one]
  have hO : algebraMap K[X] (Risch.GC.K.OC C) q2 =
      Q2.eval₂ (algebraMap K[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ *
        (derivative C.toPoly).eval₂ (algebraMap K[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, biv_O, biv_O]
    exact hFF
  have hχ := congrArg (chiA hA xA a hPA) hO
  rw [chiA_algebraMap, map_mul, chiA_biv, chiA_biv] at hχ
  intro h0
  rw [h0, mul_zero] at hχ
  exact hq2A hχ

/-- **`det M_g ≠ 0`** at a generic `A` from `Wr ≠ 0`, `q₁·Wr⁻¹ = Q₁(x, y)` and `q₁(x_A) ≠ 0`. -/
lemma detK_taylorC_ne_zero_of_q1 (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hD : (tp (discBK C.n mc)).eval xA ≠ 0)
    (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
    (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0)
    (hW0 : Risch.AlgC.M2.wronskianD (fHolo C B mc δ) ≠ 0) {Q1 : K[X][X]} {q1 : K[X]}
    (h1 : algebraMap K[X] (FF C) q1 * (Risch.AlgC.M2.wronskianD (fHolo C B mc δ))⁻¹ =
      Q1.eval₂ (algebraMap K[X] (FF C)) (yF C))
    (hq1A : q1.eval xA ≠ 0) :
    detK (taylorCK C.n mc xA a δ (genusC δ)) ≠ 0 := by
  classical
  set W := Risch.AlgC.M2.wronskianD (fHolo C B mc δ) with hWdef
  obtain ⟨hY, hY0⟩ := Risch.AlgC.M4.branchA_spec C xA (yA hA xA a hPA) (evalAt_yA hA xA a hPA) hfy
  set ε := epsA xA _ hY with hεdef
  -- the Wronskian's expansion
  set idx := holoIdxC C.n δ
  set P : Fin idx.length → PowerSeries K := fun r => taylorSerK C.n mc xA a idx[r]
  set Wser := (Matrix.of fun i j : Fin idx.length => dS^[(j : ℕ)] (P i)).det
  have hWs : ofPS Wser = ε W := by
    rw [hWdef, Risch.AlgC.M2.wronskianD, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (epsA_iterate_deriv xA _ hY _ _ (epsA_fHolo hA xA a hPA hD hden hfy hY i) j).symm
  have hdet := detK_taylorC_mul hA xA a hPA hD hden hfy hY Wser hWs
  -- `ε(Wr⁻¹)` is a power series
  have hc1 : PowerSeries.constantCoeff (atAK xA q1) ≠ 0 := by rw [cc_atA]; exact hq1A
  set V := (atAK xA q1)⁻¹ * Risch.AlgC.M4.evalSerL Q1 (PowerSeries.C xA + PowerSeries.X) _
  have hV : ε W⁻¹ = ofPS V := by
    have h := congrArg ε h1
    rw [map_mul, epsA_poly, epsA_biv] at h
    rw [map_mul, ← ofPS_inv hc1, ← h, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact fun h0 => hc1 (by
      have := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) (h0.trans (map_zero _).symm)
      rw [this, map_zero])
  have hWV : Wser * V = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul, hWs, ← hV, ← map_mul, mul_inv_cancel₀ hW0, map_one, map_one]
  have hcc : PowerSeries.constantCoeff Wser ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff hWV
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [← length_holoIdxC C.n δ (delta_length_of_accept hA)]
  intro h0
  rw [h0, zero_mul] at hdet
  exact hcc hdet.symm

/-- **L8-C (`exists_nonWeierC`)**, over `K`, for `K`-rational base points. -/
theorem exists_nonWeierC (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ R : K[X], R ≠ 0 ∧ ∀ (xA : K) (a : List K), R.eval xA ≠ 0 → checkPtAK C.n mc xA a = true →
      (discBK C.n mc).eval xA ≠ 0 ∧ detK (taylorCK C.n mc xA a δ (genusC δ)) ≠ 0 := by
  have hW0 := wronskian_fHolo_ne_zero hn hl hA
  obtain ⟨Q1, q1, hq1, h1⟩ := exists_biv ((Risch.AlgC.M2.wronskianD (fHolo C B mc δ))⁻¹)
  obtain ⟨Q2, q2, hq2, h2⟩ := exists_biv ((FyF C)⁻¹)
  refine ⟨_, R_ne_zero hA hq1 hq2, fun xA a hR hPA => ?_⟩
  obtain ⟨hD, hden, hq1A, hq2A⟩ := R_eval_ne_zero hR
  refine ⟨by rw [CPolynomial.eval_toPoly]; exact hD, ?_⟩
  exact detK_taylorC_ne_zero_of_q1 hA xA a hPA hD hden (fy_ne_zero_of_q2 hA xA a hPA h2 hq2A) hW0 h1 hq1A

end Risch.GC.C5c.OverK
