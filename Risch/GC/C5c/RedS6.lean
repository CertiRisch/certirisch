import Risch.GC.C5c.RedS5thm

/-!
# ADR 0065 C5c-3, S6: `redDiv x_∞ = x̄_∞` (§19.24, review H-3 step 1)

`redDiv` is additive (`redDivHom`), and `deg redDiv E ≤ deg E` for `E ≥ 0` (S5). The inequality at `t̄ = 0` for `t`
gives `x̄_∞ ≤ redDiv x_∞` (the finite places where `x` vanishes do not meet the chart at infinity, by the amended
`redPlace`), and both have degree `n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section Deg

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- `deg` as an additive map. -/
noncomputable def degHom (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)] :
    K.Divisor D →+ ℤ where
  toFun := Divisor.deg D
  map_zero' := by unfold Divisor.deg; exact Finsupp.sum_zero_index
  map_add' := deg_add

lemma degHom_apply (E : K.Divisor D) : degHom D E = Divisor.deg D E := rfl

lemma eq_of_le_of_deg_le {E E' : K.Divisor D} (h : E ≤ E') (hd : Divisor.deg D E' ≤ Divisor.deg D E) : E = E' := by
  have h0 : 0 ≤ E' - E := sub_nonneg.2 h
  have hd0 : Divisor.deg D (E' - E) = 0 := le_antisymm (by rw [deg_sub]; linarith) (deg_nonneg h0)
  exact (sub_eq_zero.1 (eq_zero_of_deg_eq_zero h0 hd0)).symm

end Deg

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

variable (C B Bi) in
/-- `redDiv` as an additive map. -/
noncomputable def redDivHom : K.Divisor C →+ K.Divisor Cb where
  toFun := redDiv q C B Bi
  map_zero' := Finsupp.sum_zero_index
  map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma redDivHom_apply (E : K.Divisor C) : redDivHom q C B Bi E = redDiv q C B Bi E := rfl

lemma redDiv_add (E E' : K.Divisor C) : redDiv q C B Bi (E + E') = redDiv q C B Bi E + redDiv q C B Bi E' :=
  map_add (redDivHom q C B Bi) E E'

lemma redDiv_sub (E E' : K.Divisor C) : redDiv q C B Bi (E - E') = redDiv q C B Bi E - redDiv q C B Bi E' :=
  map_sub (redDivHom q C B Bi) E E'

lemma redDiv_zsmul (k : ℤ) (E : K.Divisor C) : redDiv q C B Bi (k • E) = k • redDiv q C B Bi E :=
  map_zsmul (redDivHom q C B Bi) k E

lemma redDiv_nsmul (k : ℕ) (E : K.Divisor C) : redDiv q C B Bi (k • E) = k • redDiv q C B Bi E :=
  map_nsmul (redDivHom q C B Bi) k E

lemma redDiv_single (P : K.Place C) (k : ℤ) : redDiv q C B Bi (Finsupp.single P k) = k • redPlace q C B Bi P :=
  Finsupp.sum_single_index (zero_smul _ _)

lemma redDiv_apply (E : K.Divisor C) (Q : K.Place Cb) :
    redDiv q C B Bi E Q = E.sum fun P m => m * redPlace q C B Bi P Q := by
  unfold redDiv
  rw [Finsupp.sum_apply]
  rfl

lemma redDiv_apply_congr {E E' : K.Divisor C} {Q : K.Place Cb}
    (h : ∀ P, E P * redPlace q C B Bi P Q = E' P * redPlace q C B Bi P Q) :
    redDiv q C B Bi E Q = redDiv q C B Bi E' Q := by
  classical
  rw [redDiv_apply, redDiv_apply,
    Finsupp.sum_of_support_subset E Finset.subset_union_left (fun P m => m * redPlace q C B Bi P Q)
      (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset E' Finset.subset_union_right (fun P m => m * redPlace q C B Bi P Q)
      (fun _ _ => zero_mul _)]
  exact Finset.sum_congr rfl fun P _ => h P

lemma deg_redDiv (E : K.Divisor C) :
    Divisor.deg Cb (redDiv q C B Bi E) = E.sum fun P m => m * Divisor.deg Cb (redPlace q C B Bi P) := by
  rw [← degHom_apply, redDiv, map_finsuppSum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only
  rw [degHom_apply, deg_zsmul]

/-- `deg redDiv E ≤ deg E` for `E ≥ 0` (S5). -/
theorem deg_redDiv_le (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {E : K.Divisor C} (hE : 0 ≤ E) : Divisor.deg Cb (redDiv q C B Bi E) ≤ Divisor.deg C E := by
  rw [deg_redDiv]
  unfold Divisor.deg Finsupp.sum
  refine Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (hE P)
  have := deg_redPlace_le q hA hg P
  rwa [deg_single, one_mul] at this

lemma IntP_X : IntP q (X : ℚ[X]) := fun k => by
  rw [Polynomial.coeff_X]; split_ifs
  · exact (Zq q).one_mem
  · exact (Zq q).zero_mem

lemma redK_X : redK q (X : ℚ[X]) = X := by
  ext k
  rw [coeff_redK, Polynomial.coeff_X, Polynomial.coeff_X]
  split_ifs <;> simp

lemma xInf_redPlace_inl (w : HeightOneSpectrum (K.OC Cb)) : redDiv q C B Bi (xInf C) (.inl w) = 0 := by
  classical
  rw [redDiv_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  rcases P with v | w'
  · simp only [xInf_inl, zero_mul]
  · simp only [redPlace_inr_inl, mul_zero]

/-- `div(1/x)` and `x_∞` agree wherever `redPlace` meets the chart at infinity. -/
lemma redDiv_inv_x (Q : K.InfPlace Cb) :
    redDiv q C B Bi (divOf C (xF C)⁻¹ (inv_ne_zero (K.xF_ne_zero C))) (.inr Q) =
      redDiv q C B Bi (xInf C) (.inr Q) := by
  classical
  refine redDiv_apply_congr q fun P => ?_
  rcases P with v | w
  · by_cases hx : algebraMap ℚ[X] (K.OC C) X ∈ v.asIdeal
    · rw [redPlace_inr_of_mem q B v hx, mul_zero, mul_zero]
    · congr 1
      rw [xInf_inl, divOf_apply]
      have : K.Place.val C (.inl v) (xF C)⁻¹ = 1 := by
        change v.valuation (FF C) (xF C)⁻¹ = 1
        rw [map_inv₀, xF_eq_algebraMap, IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C),
          HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff.2 hx, inv_one]
      rw [this, WithZero.log_one, neg_zero]
  · congr 1
    rw [xInf_inr, divOf_apply]
    change -WithZero.log (w.1.valuation (FF C.atInf) (K.phiInf C (xF C)⁻¹)) = _
    rw [map_inv₀, K.phiInf_xF, inv_inv, val_xF_atInf, WithZero.log_exp, neg_neg]

/-- **S6, the inequality.** `x̄_∞ ≤ redDiv x_∞`. -/
lemma xInf_le_redDiv (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true) :
    xInf Cb ≤ redDiv q C B Bi (xInf C) := by
  classical
  rintro (w | w)
  · rw [xInf_inl, xInf_redPlace_inl]
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hf := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  obtain ⟨o, ho, hoF, hoK⟩ := one_lattice hf hf' hnI hone hIone
  set u : K.OC C.atInf := algebraMap ℚ[X] (K.OC C.atInf) X
  set u' : K.OC (Cb).atInf := algebraMap (Kbar q)[X] (K.OC (Cb).atInf) X
  have hu : (u : FF C.atInf) = xF C.atInf := by
    rw [xF_atInf_eq]; exact (IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf) X).symm
  have hu' : (u' : FF (Cb).atInf) = xF (Cb).atInf := by
    rw [xF_atInf_eq]; exact (IsScalarTower.algebraMap_apply (Kbar q)[X] (K.OC (Cb).atInf) (FF (Cb).atInf) X).symm
  have hv : ∀ j, IntP q (X * o j) := fun j => (IntP_X q).mul (ho j)
  have huv : (u : FF C.atInf) = LamF C.atInf Bi (fun j => X * o j) := by
    rw [LamF_smul, hoF, mul_one, hu, xF_atInf_eq]
  have hu'v : (u' : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => X * o j) := by
    rw [LamK_C_mul hnI _ (IntP_X q) o ho, hoK, mul_one, redK_X, hu', xF_atInf_eq]
  have hu0 : (u : FF C.atInf) ≠ 0 := by rw [hu]; exact xF_atInf_ne_zero C
  have hu'0 : (u' : FF (Cb).atInf) ≠ 0 := by rw [hu']; exact xF_atInf_ne_zero Cb
  have hsym : (K.phiInf C).symm (u : FF C.atInf) = (xF C)⁻¹ := by
    rw [RingEquiv.symm_apply_eq, map_inv₀, K.phiInf_xF, inv_inv, hu]
  have hsym' : (K.phiInf Cb).symm (u' : FF (Cb).atInf) = (xF Cb)⁻¹ := by
    rw [RingEquiv.symm_apply_eq, map_inv₀, K.phiInf_xF, inv_inv, hu']
  have hφ0 : (K.phiInf C).symm (u : FF C.atInf) ≠ 0 := by rw [hsym]; exact inv_ne_zero (K.xF_ne_zero C)
  have hφ'0 : (K.phiInf Cb).symm (u' : FF (Cb).atInf) ≠ 0 := by rw [hsym']; exact inv_ne_zero (K.xF_ne_zero Cb)
  have key := div_le_redDiv_inf q hA hg hu0 hv huv hu'v hu'0 hφ0 hφ'0 w
  have hL : divOf Cb ((K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) = xInf Cb (.inr w) := by
    rw [divOf_apply, xInf_inr]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (K.phiInf Cb ((K.phiInf Cb).symm _))) = _
    rw [RingEquiv.apply_symm_apply, hu', val_xF_atInf, WithZero.log_exp, neg_neg]
  have hR : divOf C ((K.phiInf C).symm (u : FF C.atInf)) hφ0 = divOf C (xF C)⁻¹ (inv_ne_zero (K.xF_ne_zero C)) :=
    divOf_eq _ fun P => by rw [hsym, val_divOf]
  rw [hL, hR, redDiv_inv_x] at key
  exact key

/-- **S6.** `redDiv x_∞ = x̄_∞`. -/
theorem redDiv_xInf (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true) :
    redDiv q C B Bi (xInf C) = xInf Cb := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  refine (eq_of_le_of_deg_le (xInf_le_redDiv q hA hg) ?_).symm
  rw [deg_xInf, redCurve_n q C hg, ← deg_xInf (C := C)]
  exact deg_redDiv_le q hA hg xInf_nonneg

end Risch.GC.C5c
