import Risch.GC.C4b.InfVal
import Risch.GC.C3.Trager

/-!
# ADR 0065 C4b-S2, the finite half: an antiderivative has no finite poles

If `w′ = A/V` with `A ∈ O` and `V` squarefree, then `w ∈ O` (C3's S3 v2, Trager's Lemma [2]: a pole of order `k` of `w`
gives `w′` a pole of order `k + e_P > e_P ≥ ord_P(V)`), so `w = Σ a_j B_j` with `a_j ∈ ℚ[x]` (`fin_coords`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC IsDedekindDomain
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC4bf (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- `v_P(V) ≥ exp(−e_P)` for `V` squarefree. -/
lemma val_V_ge (P : HeightOneSpectrum (Risch.GC.K.OC C)) {V : ℚ[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) :
    WithZero.exp (-((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) ≤ P.valuation (FF C) (ιA V) := by
  obtain ⟨π, -, hπi, hLO⟩ := Risch.GC.C3.exists_under P
  have hπ0 : tp π ≠ 0 := hπi.ne_zero
  by_cases hd : tp π ∣ V
  · obtain ⟨V', rfl⟩ := hd
    have hnd : ¬ tp π ∣ V' := fun ⟨V'', h⟩ => by
      have := hsq (tp π) ⟨V'', by rw [h]; ring⟩
      exact hπi.not_isUnit this
    rw [map_mul, map_mul, Risch.GC.C3.val_ιA_pi P hπ0, Risch.GC.C3.val_ιA_one P hnd, mul_one]
  · rw [Risch.GC.C3.val_ιA_one P hd, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

/-- **No finite poles.** -/
theorem mem_OC_of_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {w A : FF C} (hA : A ∈ Risch.GC.K.OC C)
    {V : ℚ[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) (hw : w′ = A * (ιA V)⁻¹) : w ∈ Risch.GC.K.OC C := by
  have hval : ∀ P : HeightOneSpectrum (Risch.GC.K.OC C), P.valuation (FF C) w ≤ 1 := by
    intro P
    by_contra hgt
    rw [not_le] at hgt
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hgt; exact not_lt.2 zero_le' hgt
    set e := ((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)
    have hd : P.valuation (FF C) (w′) = P.valuation (FF C) w * WithZero.exp e :=
      Risch.GC.C3.val_deriv hn hl P (ne_of_gt hgt) hw0
    have hAv : P.valuation (FF C) A ≤ 1 := HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨A, hA⟩
    have hVv := val_V_ge P hV0 hsq
    have hexp0 : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-e) := WithZero.exp_pos
    have h1 : P.valuation (FF C) (w′) ≤ WithZero.exp e := by
      rw [hw, map_mul, map_inv₀]
      calc P.valuation (FF C) A * (P.valuation (FF C) (ιA V))⁻¹ ≤ 1 * (WithZero.exp (-e))⁻¹ :=
            mul_le_mul' hAv (inv_anti₀ hexp0 hVv)
        _ = WithZero.exp e := by rw [one_mul, WithZero.exp_neg, inv_inv]
    have h2 : WithZero.exp e < P.valuation (FF C) (w′) := by
      rw [hd]
      calc WithZero.exp e = 1 * WithZero.exp e := (one_mul _).symm
        _ < P.valuation (FF C) w * WithZero.exp e := mul_lt_mul_of_pos_right hgt WithZero.exp_pos
    exact not_lt.2 h1 h2
  obtain ⟨o, ho⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Risch.GC.K.OC C) (FF C) w hval
  rw [← ho]; exact o.2

/-- **C4b-S2, abstract form:** on C1's acceptance basis, if `w′ = (Σ A_j B_j)/V` (`V` squarefree) and
`deg A_j + δ_j − deg V + 1 ≤ K` for every `A_j ≠ 0`, then `w = Σ a_j B_j` with `deg a_j + δ_j ≤ K` for every
`a_j ≠ 0`. -/
theorem antideriv_bound {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (A : Fin C.n → ℚ[X]) {V : ℚ[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) (K : ℕ)
    (hK : ∀ j : Fin C.n, A j ≠ 0 → ((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree + 1 ≤ K)
    {w : FF C} (hw : w′ = (∑ j : Fin C.n, A j • B.elemR C j) * (ιA V)⁻¹) :
    ∃ a : Fin C.n → ℚ[X], w = ∑ j : Fin C.n, a j • B.elemR C j ∧
      ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ K := by
  classical
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf C hl (Fact.out)⟩
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hspan : B.span C = (Risch.GC.K.OC C).toSubmodule := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hel : B.elemR C = B.elem C := Risch.GC.KR.elemR_eq_elem C B
  have hAmem : (∑ j : Fin C.n, A j • B.elemR C j) ∈ Risch.GC.K.OC C := by
    rw [← Subalgebra.mem_toSubmodule, ← hspan, hel]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hwO := mem_OC_of_deriv hn hl hAmem hV0 hsq hw
  rw [← Subalgebra.mem_toSubmodule, ← hspan] at hwO
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[X]).1 hwO
  have hwa : w = ∑ j : Fin C.n, a j • B.elemR C j := by rw [hel, ← ha]
  refine ⟨a, hwa, bound_of_val hA a K fun p => ?_⟩
  rw [← hwa]
  have hpow : Risch.GC.K.Place.val C (.inr p) (xF C ^ K) = Risch.GC.K.Place.val C (.inr p) (xF C) ^ K := by
    simp only [Risch.GC.K.Place.val, map_pow]
  rw [hpow]
  refine val_w_le hn hl p hw ((K : ℤ) - 1) ?_ K (by omega)
  -- `r`'s valuation
  have hr := val_r_le hA p.1 p.2 A hV0 ((K : ℤ) - 1) (fun j hj => by have := hK j hj; omega)
  have hx : Risch.GC.K.Place.val C (.inr p) (xF C) =
      (p.1.valuation (FF C.atInf) (algebraMap (RatFunc ℚ) (FF C.atInf) (RatFunc.X : RatFunc ℚ)))⁻¹ := by
    simp only [Risch.GC.K.Place.val, Risch.GC.K.phiInf_xF, map_inv₀]; rfl
  rw [hx, inv_zpow']
  exact hr

end Risch.GC.C4b
