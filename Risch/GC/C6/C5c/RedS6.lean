import Risch.GC.C5c.RedS6
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS5thm

/-!
# ADR 0065 C5c-3, S6: `redDivK x_∞ = x̄_∞` (§19.24, review H-3 step 1)

`redDivK` is additive (`redDivHom`), and `deg redDivK E ≤ deg E` for `E ≥ 0` (S5). The inequality at `t̄ = 0` for `t`
gives `x̄_∞ ≤ redDivK x_∞` (the finite places where `x` vanishes do not meet the chart at infinity, by the amended
`redPlaceK`), and both have degree `n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section Deg

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- `deg` as an additive map. -/
noncomputable def degHom (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)] :
    Risch.GC.K.Divisor D →+ ℤ where
  toFun := Divisor.deg D
  map_zero' := by unfold Divisor.deg; exact Finsupp.sum_zero_index
  map_add' := deg_add

lemma degHom_apply (E : Risch.GC.K.Divisor D) : degHom D E = Divisor.deg D E := rfl

lemma eq_of_le_of_deg_le {E E' : Risch.GC.K.Divisor D} (h : E ≤ E') (hd : Divisor.deg D E' ≤ Divisor.deg D E) : E = E' := by
  have h0 : 0 ≤ E' - E := sub_nonneg.2 h
  have hd0 : Divisor.deg D (E' - E) = 0 := le_antisymm (by rw [deg_sub]; linarith) (deg_nonneg h0)
  exact (sub_eq_zero.1 (eq_zero_of_deg_eq_zero h0 hd0)).symm

end Deg

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

variable (C B Bi) in
/-- `redDivK` as an additive map. -/
noncomputable def redDivHom : Risch.GC.K.Divisor C →+ Risch.GC.K.Divisor Cb where
  toFun := redDivK R C B Bi
  map_zero' := Finsupp.sum_zero_index
  map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma redDivHom_apply (E : Risch.GC.K.Divisor C) : redDivHom C B Bi E = redDivK R C B Bi E := rfl

lemma redDiv_add (E E' : Risch.GC.K.Divisor C) : redDivK R C B Bi (E + E') = redDivK R C B Bi E + redDivK R C B Bi E' :=
  map_add (redDivHom C B Bi) E E'

lemma redDiv_sub (E E' : Risch.GC.K.Divisor C) : redDivK R C B Bi (E - E') = redDivK R C B Bi E - redDivK R C B Bi E' :=
  map_sub (redDivHom C B Bi) E E'

lemma redDiv_zsmul (k : ℤ) (E : Risch.GC.K.Divisor C) : redDivK R C B Bi (k • E) = k • redDivK R C B Bi E :=
  map_zsmul (redDivHom C B Bi) k E

lemma redDiv_nsmul (k : ℕ) (E : Risch.GC.K.Divisor C) : redDivK R C B Bi (k • E) = k • redDivK R C B Bi E :=
  map_nsmul (redDivHom C B Bi) k E

lemma redDiv_single (P : Risch.GC.K.Place C) (k : ℤ) : redDivK R C B Bi (Finsupp.single P k) = k • redPlaceK R C B Bi P :=
  Finsupp.sum_single_index (zero_smul _ _)

lemma redDiv_apply (E : Risch.GC.K.Divisor C) (Q : Risch.GC.K.Place Cb) :
    redDivK R C B Bi E Q = E.sum fun P m => m * redPlaceK R C B Bi P Q := by
  unfold redDivK
  rw [Finsupp.sum_apply]
  rfl

lemma redDiv_apply_congr {E E' : Risch.GC.K.Divisor C} {Q : Risch.GC.K.Place Cb}
    (h : ∀ P, E P * redPlaceK R C B Bi P Q = E' P * redPlaceK R C B Bi P Q) :
    redDivK R C B Bi E Q = redDivK R C B Bi E' Q := by
  classical
  rw [redDiv_apply, redDiv_apply,
    Finsupp.sum_of_support_subset E Finset.subset_union_left (fun P m => m * redPlaceK R C B Bi P Q)
      (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset E' Finset.subset_union_right (fun P m => m * redPlaceK R C B Bi P Q)
      (fun _ _ => zero_mul _)]
  exact Finset.sum_congr rfl fun P _ => h P

lemma deg_redDiv (E : Risch.GC.K.Divisor C) :
    Divisor.deg Cb (redDivK R C B Bi E) = E.sum fun P m => m * Divisor.deg Cb (redPlaceK R C B Bi P) := by
  rw [← degHom_apply, redDivK, map_finsuppSum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only
  rw [degHom_apply, deg_zsmul]

include hR in
/-- `deg redDivK E ≤ deg E` for `E ≥ 0` (S5). -/
theorem deg_redDiv_le (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {E : Risch.GC.K.Divisor C} (hE : 0 ≤ E) : Divisor.deg Cb (redDivK R C B Bi E) ≤ Divisor.deg C E := by
  rw [deg_redDiv]
  unfold Divisor.deg Finsupp.sum
  refine Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (hE P)
  have := deg_redPlace_le hR hA hg P
  rwa [deg_single, one_mul] at this

lemma IntP_X : IntP hR (X : K[X]) := fun k => by
  rw [Polynomial.coeff_X]; split_ifs
  · exact (ZS hR).one_mem
  · exact (ZS hR).zero_mem

include hR in
lemma redK_X : redK R (X : K[X]) = X := by
  ext k
  rw [coeff_redK hR, Polynomial.coeff_X, Polynomial.coeff_X]
  split_ifs
  · rw [res_one hR, map_one]
  · rw [res_zero hR, map_zero]

lemma xInf_redPlace_inl (w : HeightOneSpectrum (Risch.GC.K.OC Cb)) : redDivK R C B Bi (xInf C) (.inl w) = 0 := by
  classical
  rw [redDiv_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  rcases P with v | w'
  · simp only [xInf_inl, zero_mul]
  · simp only [redPlace_inr_inl, mul_zero]

include hR in
/-- `div(1/x)` and `x_∞` agree wherever `redPlaceK` meets the chart at infinity. -/
lemma redDiv_inv_x (Q : Risch.GC.K.InfPlace Cb) :
    redDivK R C B Bi (divOf C (xF C)⁻¹ (inv_ne_zero (Risch.GC.K.xF_ne_zero C))) (.inr Q) =
      redDivK R C B Bi (xInf C) (.inr Q) := by
  classical
  refine redDiv_apply_congr fun P => ?_
  rcases P with v | w
  · by_cases hx : algebraMap K[X] (Risch.GC.K.OC C) X ∈ v.asIdeal
    · rw [redPlace_inr_of_mem B v hx, mul_zero, mul_zero]
    · congr 1
      rw [xInf_inl, divOf_apply]
      have : Risch.GC.K.Place.val C (.inl v) (xF C)⁻¹ = 1 := by
        change v.valuation (FF C) (xF C)⁻¹ = 1
        rw [map_inv₀, xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C),
          HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff.2 hx, inv_one]
      rw [this, WithZero.log_one, neg_zero]
  · congr 1
    rw [xInf_inr, divOf_apply]
    change -WithZero.log (w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (xF C)⁻¹)) = _
    rw [map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, val_xF_atInf, WithZero.log_exp, neg_neg]

include hR in
/-- **S6, the inequality.** `x̄_∞ ≤ redDivK x_∞`. -/
lemma xInf_le_redDiv (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true) :
    xInf Cb ≤ redDivK R C B Bi (xInf C) := by
  classical
  rintro (w | w)
  · rw [xInf_inl, xInf_redPlace_inl]
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hf := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  obtain ⟨o, ho, hoF, hoK⟩ := one_lattice hf hf' hnI hone hIone
  set u : Risch.GC.K.OC C.atInf := algebraMap K[X] (Risch.GC.K.OC C.atInf) X
  set u' : Risch.GC.K.OC (Cb).atInf := algebraMap (Kbar R.p)[X] (Risch.GC.K.OC (Cb).atInf) X
  have hu : (u : FF C.atInf) = xF C.atInf := by
    rw [xF_atInf_eq]; exact (IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C.atInf) (FF C.atInf) X).symm
  have hu' : (u' : FF (Cb).atInf) = xF (Cb).atInf := by
    rw [xF_atInf_eq]; exact (IsScalarTower.algebraMap_apply (Kbar R.p)[X] (Risch.GC.K.OC (Cb).atInf) (FF (Cb).atInf) X).symm
  have hv : ∀ j, IntP hR (X * o j) := fun j => (IntP_X hR).mul (ho j)
  have huv : (u : FF C.atInf) = LamF C.atInf Bi (fun j => X * o j) := by
    rw [LamF_smul, hoF, mul_one, hu, xF_atInf_eq]
  have hu'v : (u' : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => X * o j) := by
    rw [LamK_C_mul hnI _ (IntP_X hR) o ho, hoK, mul_one, redK_X hR, hu', xF_atInf_eq]
  have hu0 : (u : FF C.atInf) ≠ 0 := by rw [hu]; exact xF_atInf_ne_zero C
  have hu'0 : (u' : FF (Cb).atInf) ≠ 0 := by rw [hu']; exact xF_atInf_ne_zero Cb
  have hsym : (Risch.GC.K.phiInf C).symm (u : FF C.atInf) = (xF C)⁻¹ := by
    rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, hu]
  have hsym' : (Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf) = (xF Cb)⁻¹ := by
    rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, hu']
  have hφ0 : (Risch.GC.K.phiInf C).symm (u : FF C.atInf) ≠ 0 := by rw [hsym]; exact inv_ne_zero (Risch.GC.K.xF_ne_zero C)
  have hφ'0 : (Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf) ≠ 0 := by rw [hsym']; exact inv_ne_zero (Risch.GC.K.xF_ne_zero Cb)
  have key := div_le_redDiv_inf hR hA hg hu0 hv huv hu'v hu'0 hφ0 hφ'0 w
  have hL : divOf Cb ((Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) = xInf Cb (.inr w) := by
    rw [divOf_apply, xInf_inr]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (Risch.GC.K.phiInf Cb ((Risch.GC.K.phiInf Cb).symm _))) = _
    rw [RingEquiv.apply_symm_apply, hu', val_xF_atInf, WithZero.log_exp, neg_neg]
  have hRd : divOf C ((Risch.GC.K.phiInf C).symm (u : FF C.atInf)) hφ0 = divOf C (xF C)⁻¹ (inv_ne_zero (Risch.GC.K.xF_ne_zero C)) :=
    divOf_eq _ fun P => by rw [hsym, val_divOf]
  rw [hL, hRd, redDiv_inv_x hR] at key
  exact key

include hR in
/-- **S6.** `redDivK x_∞ = x̄_∞`. -/
theorem redDiv_xInf (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true) :
    redDivK R C B Bi (xInf C) = xInf Cb := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  refine (eq_of_le_of_deg_le (xInf_le_redDiv hR hA hg) ?_).symm
  rw [deg_xInf, redCurveK_n R C hg, ← deg_xInf (C := C)]
  exact deg_redDiv_le hR hA hg xInf_nonneg

end Risch.GC.C5c.OverK
