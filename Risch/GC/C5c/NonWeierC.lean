import Risch.GC.C5c.NonWeierW

/-!
# ADR 0065 C5c-5, L8-C: non-Weierstrass rational base points are generic (`exists_nonWeierC`)

`Wr := Wr(xᵃwᵢ*) ≠ 0` in `FF C` (L8 = M2's `wronskianD_ne_zero`, with S12 and `linIndep_fHolo`). Write
`q₁·Wr⁻¹ = Q₁(x, y)` and `q₂·F_y⁻¹ = Q₂(x, y)` (C3's `exists_biv`), and take `R := D·∏ⱼdⱼ·q₁·q₂`. At a rational `A`
with `R(x_A) ≠ 0`: `q₂(x_A) = Q₂(A)·F_y(A)` (through `χ_A`) gives `F_y(A) ≠ 0`; then `ε_A` exists, `ε_A(Wr⁻¹)` is a power
series (`q₁(x_A) ≠ 0`), so `[s⁰] ε_A(Wr) ≠ 0`, and `det M_g · ∏ k! = [s⁰] ε_A(Wr)` (part 3b).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032), as in C3. -/
local instance instFactMonicC5c5c (C : Curve ℚ) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ ℚ
local notation "dS" => PowerSeries.derivative (R := ℚ)

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

local instance instCharZeroFF (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] : CharZero (FF C) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (FF C)).injective

lemma deriv_ratFF (q : ℚ) : (algebraMap ℚ (FF C) q)′ = 0 := by
  have hd : ((q.den : FF C) * algebraMap ℚ (FF C) q)′ = 0 := by
    rw [show (q.den : FF C) * algebraMap ℚ (FF C) q = ((q.num : ℤ) : FF C) by
      rw [← map_natCast (algebraMap ℚ (FF C)), ← map_mul, Rat.den_mul_eq_num, map_intCast]]
    exact Derivation.map_intCast _ _
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.2 q.den_nz)

/-- `F_y(x, y)` in `FF C`. -/
noncomputable def FyF (C : Curve ℚ) : FF C := (derivative C.toPoly).eval₂ (algebraMap ℚ[X] (FF C)) (yF C)

lemma FyF_ne_zero : FyF C ≠ 0 := by
  have hsep : C.toPolyK.Separable := (Fact.out : Irreducible C.toPolyK).separable
  have hroot : C.toPolyK.eval₂ (algebraMap (RatFunc ℚ) (FF C)) (yF C) = 0 := by
    rw [AdjoinRoot.algebraMap_eq, yF]; exact AdjoinRoot.eval₂_root C.toPolyK
  have h := hsep.eval₂_derivative_ne_zero (algebraMap (RatFunc ℚ) (FF C)) hroot
  intro h0
  apply h
  rw [show derivative C.toPolyK = (derivative C.toPoly).map (algebraMap ℚ[X] (RatFunc ℚ)) from
    Polynomial.derivative_map _ _, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact h0

lemma chiA_biv (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : ℚ) (a : List ℚ)
    (hPA : checkPtA C.n mc xA a = true) (P : ℚ[X][X]) :
    chiA hA xA a hPA (P.eval₂ (algebraMap ℚ[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩) =
      Risch.AlgC.M4.evalAt P xA (yA hA xA a hPA) := by
  rw [Polynomial.hom_eval₂, Risch.AlgC.M4.evalAt, Polynomial.eval_map, yA]
  congr 1
  exact RingHom.ext fun q => chiA_algebraMap hA xA a hPA q

lemma biv_O (P : ℚ[X][X]) :
    ((P.eval₂ (algebraMap ℚ[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ : Risch.GC.K.OC C) : FF C) =
      P.eval₂ (algebraMap ℚ[X] (FF C)) (yF C) :=
  Polynomial.hom_eval₂ P (algebraMap ℚ[X] (Risch.GC.K.OC C)) (Risch.GC.K.OC C).val.toRingHom ⟨yF C, yF_mem_OC⟩

/-- **L8-C (`exists_nonWeierC`).** -/
theorem exists_nonWeierC (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ R : ℚ[X], R ≠ 0 ∧ ∀ (xA : ℚ) (a : List ℚ), R.eval xA ≠ 0 → checkPtA C.n mc xA a = true →
      (discB C.n mc).eval xA ≠ 0 ∧ detK (taylorC C.n mc xA a δ (genusC δ)) ≠ 0 := by
  classical
  have hδ : δ.length = C.n := by
    have h := hA
    unfold AC.checkAccept at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.2
  have hm := checkMax_of_accept hA
  have hf := KR.checkMaxAt_basis (by have := hm; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  have hden0 : ∀ j : Fin C.n, tp (lget B.den j) ≠ 0 := fun j h0 =>
    hf.order.den_ne j j.2 (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))
  set W := Risch.AlgC.M2.wronskianD (fHolo C B mc δ) with hWdef
  have hW0 : W ≠ 0 := Risch.AlgC.M2.wronskianD_ne_zero (k := ℚ) (fun c hc => const_of_deriv_eq_zero hn hl hA c hc)
    deriv_ratFF _ (linIndep_fHolo hA)
  obtain ⟨Q1, q1, hq1, h1⟩ := Risch.GC.C3.exists_biv (W⁻¹)
  obtain ⟨Q2, q2, hq2, h2⟩ := Risch.GC.C3.exists_biv ((FyF C)⁻¹)
  refine ⟨tp (discB C.n mc) * (∏ j : Fin C.n, tp (lget B.den j)) * q1 * q2,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (discB_ne_zero hA) (Finset.prod_ne_zero_iff.2 fun j _ => hden0 j)) hq1)
      hq2, fun xA a hR hPA => ?_⟩
  simp only [eval_mul, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hR
  obtain ⟨⟨⟨hD, hden⟩, hq1A⟩, hq2A⟩ := hR
  have hden' : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0 := fun j => hden j (Finset.mem_univ _)
  refine ⟨by rw [CPolynomial.eval_toPoly]; exact hD, ?_⟩
  -- `F_y(A) ≠ 0`, through `χ_A`
  have hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0 := by
    have hFF : algebraMap ℚ[X] (FF C) q2 = Q2.eval₂ (algebraMap ℚ[X] (FF C)) (yF C) * FyF C := by
      rw [← h2, mul_assoc, inv_mul_cancel₀ FyF_ne_zero, mul_one]
    have hO : algebraMap ℚ[X] (Risch.GC.K.OC C) q2 =
        Q2.eval₂ (algebraMap ℚ[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ *
          (derivative C.toPoly).eval₂ (algebraMap ℚ[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, biv_O, biv_O]
      exact hFF
    have hχ := congrArg (chiA hA xA a hPA) hO
    rw [chiA_algebraMap, map_mul, chiA_biv, chiA_biv] at hχ
    intro h0
    rw [h0, mul_zero] at hχ
    exact hq2A hχ
  obtain ⟨hY, hY0⟩ := Risch.AlgC.M4.branchA_spec C xA (yA hA xA a hPA) (evalAt_yA hA xA a hPA) hfy
  set ε := epsA xA _ hY with hεdef
  -- the Wronskian's expansion
  set idx := holoIdxC C.n δ
  set P : Fin idx.length → PowerSeries ℚ := fun r => taylorSer C.n mc xA a idx[r]
  set Wser := (Matrix.of fun i j : Fin idx.length => dS^[(j : ℕ)] (P i)).det
  have hDtp : (tp (discB C.n mc)).eval xA ≠ 0 := hD
  have hWs : ofPS Wser = ε W := by
    rw [hWdef, Risch.AlgC.M2.wronskianD, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (epsA_iterate_deriv xA _ hY _ _ (epsA_fHolo hA xA a hPA hDtp hden' hfy hY i) j).symm
  have hdet := detK_taylorC_mul hA xA a hPA hDtp hden' hfy hY Wser hWs
  -- `ε(Wr⁻¹)` is a power series
  have hc1 : PowerSeries.constantCoeff (atA xA q1) ≠ 0 := by rw [cc_atA]; exact hq1A
  set V := (atA xA q1)⁻¹ * Risch.AlgC.M4.evalSerL Q1 (PowerSeries.C xA + PowerSeries.X) _
  have hV : ε W⁻¹ = ofPS V := by
    have h := congrArg ε h1
    rw [map_mul, epsA_poly, epsA_biv] at h
    rw [map_mul, ← ofPS_inv hc1, ← h, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact fun h0 => hc1 (by
      have := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ) (h0.trans (map_zero _).symm)
      rw [this, map_zero])
  have hWV : Wser * V = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
    rw [map_mul, hWs, ← hV, ← map_mul, mul_inv_cancel₀ hW0, map_one, map_one]
  have hcc : PowerSeries.constantCoeff Wser ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff hWV
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [← length_holoIdxC C.n δ hδ]
  intro h0
  rw [h0, zero_mul] at hdet
  exact hcc hdet.symm

end Risch.GC.C5c
