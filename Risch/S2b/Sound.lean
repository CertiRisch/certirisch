import Risch.S2b.Run
import Risch.S2b.Total
import Risch.Const.RunNoK
import Risch.Exp.Spec.ExpPoly
import Risch.Exp.Spec.BaseChange

/-!
# ADR 0051 (S2b), stage S2b-F: soundness over `K₀`, every tower (B-S2)

ADR 0039's model argument (`runXK_no_model`) with the exp case: at an exp level the run's `no` is
sound in the model `MO C (n + 1)` (`exp_step_no` over `K₀`), from the stage's `no` obligation and
the coefficient RDE's `no` obligation on the model realization one level down (Bronstein
Thm 5.1.2 / §6.1, through `expPoly_no`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp Polynomial
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Model

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

theorem MDK_exp_t {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n) :
    MDK C κ (T.snoc (.exp b)) (RatFunc.X : RatFunc (MO C n)) =
      RatFunc.C (MDK C κ T (embK C κ n b)) * RatFunc.X := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  change monomialDerivation _ RatFunc.X = _
  rw [monomialDerivation_X, embK_D]
  rfl

/-- **`Db` is not a logarithmic-derivative radical in the model** at a regular exp step
(`not_isLogDerivRadical_emb` over `K₀`). -/
theorem not_isLogDerivRadical_embK [IsAlgClosed C] {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T.snoc (.exp b))) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ¬ IsLogDerivRadical (embK C κ n (T.D b)) := by
  letI : Differential (MO C n) := ⟨MDK C κ T⟩
  rintro ⟨N, v, hN, hv, h⟩
  obtain ⟨M, w, hM, hw, hMw⟩ : ∃ (M : ℕ) (w : MO C n), 0 < M ∧ w ≠ 0 ∧
      (M : MO C n) * embK C κ n (T.D b) = MDK C κ T w / w := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · refine ⟨N.natAbs, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = -(N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← Int.cast_natCast, e, Int.cast_neg]
      have h2 := Risch.Exp.OracleSpec.logDeriv_inv' v
      simp only [Differential.logDeriv] at h2 h
      rw [h1, neg_mul, h]; exact h2.symm
    · refine ⟨N.natAbs, v, by omega, hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = (N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = N := by omega
        rw [← Int.cast_natCast, e]
      rw [h1]; exact h
  letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  let Xm : MO C (n + 1) := (RatFunc.X : RatFunc (MO C n))
  let Cw : MO C (n + 1) := (RatFunc.C w⁻¹ : RatFunc (MO C n))
  have hX : Xm ≠ 0 := RatFunc.X_ne_zero
  have hCw : Cw ≠ 0 := (_root_.map_ne_zero (RatFunc.C (K := MO C n))).mpr (inv_ne_zero hw)
  have hW0 : Differential.logDeriv (Xm ^ M * Cw) = 0 := by
    have hm := Differential.logDeriv_mul (Xm ^ M) Cw (pow_ne_zero M hX) hCw
    have hp := Differential.logDeriv_pow M Xm
    rw [hm, hp]
    have e1 : Differential.logDeriv Xm = (RatFunc.C (embK C κ n (T.D b)) : RatFunc (MO C n)) := by
      show MDK C κ (T.snoc (.exp b)) Xm / Xm = _
      rw [show MDK C κ (T.snoc (.exp b)) Xm =
          (RatFunc.C (MDK C κ T (embK C κ n b)) : RatFunc (MO C n)) * (RatFunc.X : RatFunc (MO C n))
          from MDK_exp_t C κ T b, ← embK_D]
      exact mul_div_cancel_right₀ (M₀ := MO C (n + 1)) _ hX
    have e2 : Differential.logDeriv Cw =
        (RatFunc.C (MDK C κ T w⁻¹ / w⁻¹) : RatFunc (MO C n)) := by
      show MDK C κ (T.snoc (.exp b)) Cw / Cw = _
      rw [show MDK C κ (T.snoc (.exp b)) Cw = (RatFunc.C (MDK C κ T w⁻¹) : RatFunc (MO C n))
        from MDK_up C κ T _ _]
      exact (map_div₀ (RatFunc.C (K := MO C n)) _ _).symm
    have e3 : MDK C κ T w⁻¹ / w⁻¹ = -(MDK C κ T w / w) := by
      have := Risch.Exp.OracleSpec.logDeriv_inv' (F := MO C n) w
      simp only [Differential.logDeriv] at this
      exact this
    rw [e1, e2, e3, ← hMw]
    show (M : RatFunc (MO C n)) * _ + _ = 0
    rw [map_neg, map_mul, map_natCast]
    ring
  have hDW : MDK C κ (T.snoc (.exp b)) (Xm ^ M * Cw) = 0 :=
    (Differential.logDeriv_eq_zero _).mp hW0
  obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.exp b)) hreg _ hDW
  have hγ' : (algebraMap C (MO C (n + 1)) γ : RatFunc (MO C n)) =
      RatFunc.C (algebraMap C (MO C n) γ) := rfl
  have hq' : (RatFunc.X ^ M : RatFunc (MO C n)) = RatFunc.C (algebraMap C (MO C n) γ * w) := by
    have : (RatFunc.X ^ M * RatFunc.C w⁻¹ : RatFunc (MO C n)) * RatFunc.C w =
        RatFunc.C (algebraMap C (MO C n) γ * w) := by
      rw [map_mul, ← hγ', hγ]
      rfl
    rw [← this, mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, mul_one]
  rw [← RatFunc.algebraMap_X, ← map_pow, ← RatFunc.algebraMap_C] at hq'
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ hq')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h4
  omega

/-- **The run's check of an exp stage preserves elementarity** (`exp_hasElem_iff` over `K₀`): if an
exp stage's `ok` passes `checkOkEK` with Laurent remainder `(s, a)`, then in the model `f` is
elementary iff `Σ_{i ∈ {0} ∪ s} aᵢ tⁱ` is, in the monomial extension `MO C n(t)`, `Dt = η·t`. -/
theorem checkOkEK_elem [IsAlgClosed C] {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T.snoc (.exp b))) (f : LvlK K₀ (n + 1)) {v₀ : Frac (LvlK K₀ n)}
    {logs : List (K₀ × Frac (LvlK K₀ n))} {roots : List (RootSumC K₀ (Frac (LvlK K₀ n)))}
    {s : Finset ℤ} {a : ℤ → LvlK K₀ n}
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some (s, a)) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    (HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) ↔
      HasElementaryIntegralAnyConstants
        (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X))
        (∑ i ∈ insert 0 s, algebraMap (MO C n)
          (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X)) (embK C κ n (a i)) *
            MonomialExt.t ^ i)) := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  obtain ⟨hroots, he, -⟩ := checkOkEK_eq (LvlK.cst n) (T.D b) f v₀ logs roots h
  let ψ : Frac (LvlK K₀ n) →+* MO C (n + 1) := embK C κ (n + 1)
  have hψ : ∀ x : Frac (LvlK K₀ n), ψ (x′) = (ψ x)′ := fun x => embK_D C κ (T.snoc (.exp b)) x
  have hcomp : ∀ c, ψ ((Frac.C.comp (LvlK.cst n)) c) = algebraMap C (MO C (n + 1)) (κ c) :=
    fun c => embK_cst C κ (n + 1) c
  have hconst : ∀ c : C, (algebraMap C (MO C (n + 1)) c)′ = 0 := fun c =>
    MDK_algC C κ (T.snoc (.exp b)) c
  -- the Laurent part in the model, and as an element of the monomial extension
  set η : (MO C n)[X] := Polynomial.C (embK C κ n (T.D b)) * X with hη
  have hDeq : ∀ x : MO C (n + 1), MDK C κ (T.snoc (.exp b)) x =
      monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (embK C κ n (T.D b)) * RatFunc.X) x = _
    rw [hη, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  let e : MO C (n + 1) ≃+* MonomialExt (MO C n) η := RingEquiv.refl (RatFunc (MO C n))
  have hev : ∀ x, e (x′) = (e x)′ := hDeq
  have hcongr := hasElementaryIntegralAnyConstants_congr e hev (constantsAlgClosed_MOK C κ hreg)
  set P : Frac (LvlK K₀ n) := ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i with hP
  have hPe : e (ψ P) = ∑ i ∈ insert 0 s,
      algebraMap (MO C n) (MonomialExt (MO C n) η) (embK C κ n (a i)) * MonomialExt.t ^ i := by
    simp only [hP, map_sum, map_mul, map_zpow₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ψ (Frac.C (a i)) = RatFunc.C (embK C κ n (a i)) from embK_up C κ n (a i),
      show ψ Frac.X = RatFunc.X from embK_t C κ n]
    rfl
  rw [← hPe, ← hcongr]
  have hrem : P = (show Frac (LvlK K₀ n) from f) - v₀′ -
      (logs.map fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum -
      (roots.map (contribK (Frac.C.comp (LvlK.cst n)))).sum := by
    rw [he]; ring
  rw [hrem]
  change HasElementaryIntegralAnyConstants (MO C (n + 1)) (ψ f) ↔
    HasElementaryIntegralAnyConstants (MO C (n + 1)) (ψ ((show Frac (LvlK K₀ n) from f) - v₀′ - _ - _))
  simp only [map_sub, map_list_sum, List.map_map]
  rw [List.map_congr_left (f := ⇑ψ ∘ contribK (Frac.C.comp (LvlK.cst n)))
    fun rs hrs => contribK_sound (Frac.C.comp (LvlK.cst n)) κ ψ hψ hcomp hconst rs
      (List.all_eq_true.mp hroots rs hrs)]
  rw [hasElemAny_sub_listSum _ _ _ fun rs _ X =>
    hasElemAny_sub_finset X _ _ _ fun α => hconst α]
  rw [hasElemAny_sub_listSum _ _ _ fun cu _ X => by
    simp only [Function.comp_apply, map_mul, map_div₀, hψ]
    rw [show ψ (Frac.C (LvlK.cst n cu.1)) = algebraMap C (MO C (n + 1)) (κ cu.1) from hcomp cu.1]
    exact hasElemAny_sub_logDeriv' X _ (ψ cu.2) (hconst _)]
  have hlast : ψ ((show Frac (LvlK K₀ n) from f) - v₀′) = ψ f - (ψ v₀)′ := by
    rw [map_sub, hψ]
  erw [hlast]
  exact (hasElemAny_sub_deriv (ψ f) (ψ v₀)).symm

end Model

end Risch.S2b
