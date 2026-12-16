import Risch.GC.C5c.BranchB

/-!
# ADR 0065 C5c-5, S11 (part 3): A's branch exists (`exists_branchC'`)

At a rational `A` passing `checkPtA`, with every basis denominator nonzero at `x_A` and `F_y(A) ≠ 0` (`y_A = χ_A(y)`),
Hensel (`branchA_spec`) gives `Y`, and `Wᵢ := ε_A(wᵢ)` is C5b's `BranchSpec`: `Wᵢ(0) = aᵢ` because
`dᵢ·wᵢ = Σᵣ nᵢᵣyʳ` is read by both `χ_A` and `ε_A`. Departure from §19.30's S11 (hypothesis `D(x_A) ≠ 0`): this form is
what L8-C needs (it also yields `ε_A` on `FF C`, for C3's chain rule), and L8-C's `R` absorbs the extra conditions.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ ℚ

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

lemma yF_mem_OC : yF C ∈ Risch.GC.K.OC C := ⟨C.toPoly, Risch.GC.K.toPoly_monic C, eval₂_curve_yF C⟩

/-- `y_A := χ_A(y)`. -/
noncomputable def yA (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : ℚ) (a : List ℚ)
    (hPA : checkPtA C.n mc xA a = true) : ℚ :=
  chiA hA xA a hPA ⟨yF C, yF_mem_OC⟩

variable (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true)

lemma evalAt_yA : Risch.AlgC.M4.evalAt C.toPoly xA (yA hA xA a hPA) = 0 := by
  have hO : C.toPoly.eval₂ (algebraMap ℚ[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ = 0 := by
    apply Subtype.ext
    have h := Polynomial.hom_eval₂ C.toPoly (algebraMap ℚ[X] (Risch.GC.K.OC C)) (Risch.GC.K.OC C).val.toRingHom
      ⟨yF C, yF_mem_OC⟩
    rw [ZeroMemClass.coe_zero]
    exact h.trans (eval₂_curve_yF C)
  have h := congrArg (chiA hA xA a hPA) hO
  rw [Polynomial.hom_eval₂, map_zero] at h
  rw [Risch.AlgC.M4.evalAt, Polynomial.eval_map, yA, ← h]
  congr 1
  exact RingHom.ext fun q => (chiA_algebraMap hA xA a hPA q).symm

/-- The branch's coordinates: `Wᵢ = (Σᵣ nᵢᵣ(x_A + s)Yʳ)·dᵢ(x_A + s)⁻¹`. -/
noncomputable def WA (B : OrderBasis ℚ) (Y : PowerSeries ℚ) (i : Fin C.n) : PowerSeries ℚ :=
  (∑ r ∈ Finset.range C.n, atA xA (tp (lget (B.num.getD i []) r)) * Y ^ r) * (atA xA (tp (lget B.den i)))⁻¹

lemma elemR_mul_den (hA : AC.checkAccept C B mc Bi mci δ = true) (i : Fin C.n) :
    B.elemR C i * algebraMap ℚ[X] (FF C) (tp (lget B.den i)) =
      ∑ r ∈ Finset.range C.n, algebraMap ℚ[X] (FF C) (tp (lget (B.num.getD i []) r)) * yF C ^ r := by
  have hf := KR.checkMaxAt_basis (by
    have := accept_checkMax hA; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  have hden : tp (lget B.den i) ≠ 0 := fun h0 =>
    hf.order.den_ne i i.2 (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))
  have hu : algebraMap (RatFunc ℚ) (FF C) (algebraMap ℚ[X] (RatFunc ℚ) (tp (lget B.den i))) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) (FF C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hden)
  rw [OrderBasis.elemR, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), mul_assoc, map_inv₀,
    inv_mul_cancel₀ hu, mul_one]
  exact Finset.sum_congr rfl fun r _ => by rw [← IsScalarTower.algebraMap_apply]

variable (Y : PowerSeries ℚ) (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0)

lemma epsA_elemR (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0) (i : Fin C.n) :
    epsA xA Y hY (B.elemR C i) = ofPS (WA xA B Y i) := by
  have hc : PowerSeries.constantCoeff (atA xA (tp (lget B.den i))) ≠ 0 := by rw [cc_atA]; exact hden i
  rw [OrderBasis.elemR, map_mul, map_sum, epsA_ratFunc, map_inv₀, epsAQ_algebraMap, ofPS_inv hc, WA, map_mul,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, epsA_ratFunc, epsAQ_algebraMap, epsA_y, map_mul, map_pow]

set_option synthInstance.maxHeartbeats 200000 in
include hY in
/-- **S11′ (`exists_branchC'`).** -/
theorem branchSpec_WA (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
    (hY0 : PowerSeries.constantCoeff Y = yA hA xA a hPA) :
    BranchSpec xA (C := C) (mc := mc) a (WA xA B Y) := by
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
  refine ⟨fun i => ?_, fun h0 => ?_, fun i j => ?_⟩
  · -- `Wᵢ(0) = aᵢ`, read through `χ_A`
    have hE := elemR_mul_den hA i
    have hO : (⟨B.elemR C i, elemR_mem_OC hA i⟩ : Risch.GC.K.OC C) *
        algebraMap ℚ[X] (Risch.GC.K.OC C) (tp (lget B.den i)) =
        ∑ r ∈ Finset.range C.n, algebraMap ℚ[X] (Risch.GC.K.OC C) (tp (lget (B.num.getD i []) r)) *
          ⟨yF C, yF_mem_OC⟩ ^ r := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, AddSubmonoidClass.coe_finset_sum]
      exact hE
    have hχ := congrArg (chiA hA xA a hPA) hO
    simp only [map_mul, map_sum, map_pow, chiA_elemR, chiA_algebraMap] at hχ
    rw [WA, map_mul, PowerSeries.constantCoeff_inv, map_sum, cc_atA]
    simp only [map_mul, map_pow, cc_atA, hY0]
    rw [← yA] at hχ
    rw [← hχ, mul_inv_cancel_right₀ (hden i)]
  · -- `W₀ = 1`
    have h1 := elemR_zero_of_accept hA
    apply hinj
    rw [← epsA_elemR xA Y hY hden, h1, map_one, map_one]
  · -- the table
    apply hinj
    rw [map_mul, ← epsA_elemR xA Y hY hden, ← epsA_elemR xA Y hY hden, ← map_mul, elemR_mul hA, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, epsA_poly, epsA_elemR xA Y hY hden, map_mul]

/-- **S11′ (`exists_branchC'`)**: at a rational `A` passing `checkPtA` with every basis denominator nonzero at `x_A`
and `F_y(x_A, y_A) ≠ 0`, A's branch exists, together with the expansion `ε_A` that carries `wᵢ` to `Wᵢ`. -/
theorem exists_branchC' (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
    (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0) :
    ∃ (Y : PowerSeries ℚ) (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0),
      PowerSeries.constantCoeff Y = yA hA xA a hPA ∧ BranchSpec xA (C := C) (mc := mc) a (WA xA B Y) ∧
      ∀ i, epsA xA Y hY (B.elemR C i) = ofPS (WA xA B Y i) := by
  obtain ⟨hY, hY0⟩ := Risch.AlgC.M4.branchA_spec C xA (yA hA xA a hPA) (evalAt_yA hA xA a hPA) hfy
  exact ⟨_, hY, hY0, branchSpec_WA hA xA a hPA _ hY hden hY0, epsA_elemR xA _ hY hden⟩

end Risch.GC.C5c
