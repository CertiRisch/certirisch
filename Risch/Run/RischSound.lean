import Risch.Run.Risch
import Risch.Run.PipelineSpec
import Risch.Tower.Down
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.Rde.IPP

/-!
# `risch` is sound (ADR 0005 P10b)

The **no** exits, generically over a model `k(t)` (`k` with algebraically closed constants,
`Dt = φ η₀` not a derivative, no new constants), along a differential `φ : K →+* k`:
* `logStage_no`: the residue exit (`hermiteReduceM_map`, `residueInputsX_spec`,
  `residue_criterion`, `toPoly_rtResultantM`, `monoRTResultant_map`, `monicConstCoeffs_map_iff`);
* `logStage_ok`: subtracting `Dv₀`, the rational logs and the checked root sums
  (`contribG_sound`) does not change elementarity (`hasElemAny_sub_deriv`,
  `hasElemAny_sub_logDeriv`);
* `ippLoop_no`, `ippLoop_done`: each checked IPP step subtracts a derivative (`ippCheckX_map`,
  `ippNextX_agree`); LimitedIntegrate's **no** is `ipp_no`;
* `stepRunG_no`: the level, with `down`'s **no** as a hypothesis.

`runX_no` instantiates them on the models `MO C n` by induction on the tower (`limitedIntegrateX_no`,
`down_iff`, the L-3 lemmas), and `risch_sound` carries the result to every realization
(`transfer_negative`); the `integral` answer is sound by the checked certificate
(`checkTowerIntegral_sound_gen`, `hasElementaryIntegral_of_liouville`).
-/

universe u

namespace Risch.Run

open Polynomial CompPoly Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

local notation "𝒟" η => Differential.implicitDeriv η

/-! ## Elementarity under subtraction -/

section Sub

variable {F : Type u} [Field F] [CharZero F] [Differential F]

theorem hasElemAny_sub_logDeriv' (f c v : F) (hc : c′ = 0) :
    HasElementaryIntegralAnyConstants F (f - c * Differential.logDeriv v) ↔
      HasElementaryIntegralAnyConstants F f := by
  by_cases hv : v = 0
  · subst hv; simp [Differential.logDeriv]
  · exact hasElemAny_sub_logDeriv f c v hc hv

theorem hasElemAny_sub_list (f : F) (l : List (F × F)) (hl : ∀ p ∈ l, p.1′ = 0) :
    HasElementaryIntegralAnyConstants F
        (f - (l.map fun p => p.1 * Differential.logDeriv p.2).sum) ↔
      HasElementaryIntegralAnyConstants F f := by
  induction l generalizing f with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ← sub_sub]
    rw [ih _ fun q hq => hl q (List.mem_cons_of_mem _ hq)]
    exact hasElemAny_sub_logDeriv' f p.1 p.2 (hl p (List.mem_cons_self))

theorem hasElemAny_sub_finset {ι : Type*} (f : F) (s : Finset ι) (c v : ι → F)
    (hc : ∀ i, (c i)′ = 0) :
    HasElementaryIntegralAnyConstants F (f - ∑ i ∈ s, c i * Differential.logDeriv (v i)) ↔
      HasElementaryIntegralAnyConstants F f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm, ← sub_sub, hasElemAny_sub_logDeriv' _ _ _ (hc a), ih]

theorem deriv_ratCast' (q : ℚ) : ((q : F))′ = 0 := by
  have h : (algebraMap (Constants F) F (q : Constants F))′ = 0 := (q : Constants F).2
  rwa [map_ratCast] at h

theorem hasElemAny_sub_listSum {α : Type*} (f : F) (l : List α) (g : α → F)
    (hg : ∀ a ∈ l, ∀ X : F, HasElementaryIntegralAnyConstants F (X - g a) ↔
      HasElementaryIntegralAnyConstants F X) :
    HasElementaryIntegralAnyConstants F (f - (l.map g).sum) ↔
      HasElementaryIntegralAnyConstants F f := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, add_comm, ← sub_sub, hg a List.mem_cons_self,
      ih _ fun b hb => hg b (List.mem_cons_of_mem _ hb)]

end Sub

/-! ## The model `k(t)` and `MonomialExt` -/

section Ext

variable {k : Type u} [Field k] [CharZero k] [Differential k]

/-- `k(t)` with `Dt = x`, as `RatFunc k` with a local instance, is `MonomialExt k (C x)`. -/
theorem hasElemAny_monomialExt_iff (x : k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C x)⟩;
      ConstantsAlgClosed (RatFunc k)) (y : RatFunc k) :
    (letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C x)⟩;
      HasElementaryIntegralAnyConstants (RatFunc k) y) ↔
      HasElementaryIntegralAnyConstants (MonomialExt k (C x)) y := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C x)⟩
  let e : RatFunc k ≃+* MonomialExt k (C x) := RingEquiv.refl (RatFunc k)
  have he : ∀ y, e (y′) = (e y)′ := fun y => by
    change monomialDerivation (RatFunc.C x) y =
      monomialDerivation (algebraMap k[X] (RatFunc k) (C x)) y
    rw [RatFunc.algebraMap_C]
  exact hasElementaryIntegralAnyConstants_congr e he hCF y

end Ext

/-! ## The residue test -/

theorem monicConstB_iff {K : Type*} [Field K] [DecidableEq K] [Differential K] (R : Poly K) :
    monicConstB R = true ↔ MonicConstCoeffs (CPolynomial.toPoly R) := by
  unfold monicConstB MonicConstCoeffs
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  simp only [← CPolynomial.coeff_toPoly, ← CPolynomial.leadingCoeff_toPoly]
  constructor
  · intro h i
    by_cases hi : i < R.natDegree + 1
    · exact h i hi
    · rw [CPolynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div, Derivation.map_zero]
  · intro h i _
    exact h i

/-! ## The generic level -/

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]
  {k : Type u} [Field k] [CharZero k] [Differential k]

/-- The condition under which `logStage` answers **no**. -/
theorem logStage_no_cond (η₀ : K) (f : Frac K) (h : logStage η₀ f = .no) :
    let qad := residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1
    0 < qad.2.2.natDegree ∧
      monicConstB (rtResultantM qad.2.1 (Poly.polyDM (CPolynomial.C η₀) qad.2.2) qad.2.2) =
        false := by
  intro qad
  unfold logStage at h
  rw [logStageB_eq] at h
  unfold logInputs logInputsH at h
  simp only [rtResultantF_eq] at h
  split_ifs at h with hc
  · exact hc
  · exfalso
    split at h
    · rename_i r hF
      obtain ⟨_, _, _, rfl, -⟩ := logStageFast_spec _ _ _ _ hF
      cases h
    · unfold logStageTail logStageTailH at h
      split at h
      · cases h
      · split_ifs at h
        split at h <;> cases h

omit [ToRat K] [FastResultant K] in
/-- **The residue exit is sound** (generic model), from the exit's condition alone: a non-constant
denominator and a monic resultant without constant coefficients. Shared by `logStage_no` and the
stage over `K₀` (ADR 0039 M5, `logStageK_no`). -/
theorem logStage_no_of_cond (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (f : Frac K)
    (hd0 : 0 < (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2.natDegree)
    (hm : monicConstB (rtResultantM
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.1
      (Poly.polyDM (CPolynomial.C η₀)
        (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2)
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2) = false) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    ¬ HasElementaryIntegralAnyConstants (RatFunc k) (psiF φ f) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  set η : Poly K := CPolynomial.C η₀ with hη
  set ghr := RatFn.hermiteReduceM η f.1 with hghr
  set qad := residueInputsX ghr.2.1 with hqad
  obtain ⟨hf, -, hred⟩ := hermiteReduceM_map φ hD η f.1
  obtain ⟨hh, hdn, hcop, hdeg⟩ := residueInputsX_spec φ hD η f.1
  have hpmη : pm φ η = Polynomial.C (φ η₀) := pm_C φ η₀
  rw [hpmη, RatFunc.algebraMap_C] at hf
  rw [hpmη] at hdn hred
  intro hint
  -- subtract `Dg`
  have e1 : psiF φ f - (rm φ ghr.1)′ = rm φ ghr.2.1 + rm φ ghr.2.2 := by
    rw [psiF_apply, hf]
    change monomialDerivation _ _ + _ + _ - monomialDerivation _ _ = _
    ring
  have h1 : HasElementaryIntegralAnyConstants (RatFunc k)
      (rm φ ghr.2.1 + rm φ ghr.2.2) := by
    rw [← e1]; exact (hasElemAny_sub_deriv _ _).mpr hint
  rw [hh] at h1
  have h2 := (hasElemAny_monomialExt_iff (φ η₀) hCF _).mp h1
  have h3 := residue_criterion (C (φ η₀)) hnc hC hdn hcop hdeg hred h2
  -- the executable resultant
  have hB : CPolynomial.toPoly (Poly.polyDM η qad.2.2) =
      (𝒟 (CPolynomial.toPoly η)) (CPolynomial.toPoly qad.2.2) := Poly.toPoly_polyDM _ _
  have hdegK : (CPolynomial.toPoly qad.2.1).natDegree < (CPolynomial.toPoly qad.2.2).natDegree := by
    have hdeg' : (CPolynomial.toPoly qad.2.1).degree < (CPolynomial.toPoly qad.2.2).degree := by
      have := hdeg
      rwa [pm, pm, degree_map_eq_of_injective φ.injective,
        degree_map_eq_of_injective φ.injective] at this
    by_cases ha : CPolynomial.toPoly qad.2.1 = 0
    · rw [ha, natDegree_zero, ← CPolynomial.natDegree_toPoly]; exact hd0
    · exact natDegree_lt_natDegree ha hdeg'
  have h4 := toPoly_rtResultantM (CPolynomial.toPoly η) qad.2.1 (Poly.polyDM η qad.2.2) qad.2.2
    hB hdegK
  have h5 : (CPolynomial.toPoly (rtResultantM qad.2.1 (Poly.polyDM η qad.2.2) qad.2.2)).map φ =
      monoRTResultant (C (φ η₀)) (pm φ qad.2.1) (pm φ qad.2.2) := by
    rw [h4, monoRTResultant_map φ φ.injective hD]
    rw [← hpmη]; rfl
  rw [← h5] at h3
  have h6 := (monicConstCoeffs_map_iff φ φ.injective hD _).mp h3
  rw [← monicConstB_iff] at h6
  rw [h6] at hm
  exact absurd hm (by decide)

/-- **The residue exit is sound** (generic model). -/
theorem logStage_no (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (f : Frac K) (h : logStage η₀ f = .no) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    ¬ HasElementaryIntegralAnyConstants (RatFunc k) (psiF φ f) :=
  logStage_no_of_cond φ hD η₀ hnc hC hCF f (logStage_no_cond η₀ f h).1 (logStage_no_cond η₀ f h).2

/-- What `logStage`'s `ok` answer records. -/
theorem logStage_ok_cond (η₀ : K) (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {p : Poly K} (h : logStage η₀ f = .ok v₀ logs roots p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
    (∀ rs ∈ roots, rootOkG rs = true) ∧
      ippEntryX (f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
        (roots.map contribG).sum).1 = some p := by
  unfold logStage at h
  rw [logStageB_eq] at h
  split_ifs at h with hc
  split at h
  · rename_i r hF
    obtain ⟨logs', roots', p', rfl, -, hr, hp'⟩ := logStageFast_spec _ _ _ _ hF
    cases h
    exact ⟨hr, hp'⟩
  unfold logStageTail logStageTailH at h
  split at h
  · cases h
  · rename_i logs' roots' _
    split_ifs at h with hr
    split at h
    · cases h
    · rename_i p' hp'
      cases h
      simp only [Bool.not_eq_false, List.all_eq_true] at hr
      exact ⟨hr, hp'⟩

/-- **The stages before IPP preserve elementarity**: `f` is elementary iff the remainder `p` is. -/
theorem logStage_ok (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))}
    {p : Poly K} (h : logStage η₀ f = .ok v₀ logs roots p) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    (HasElementaryIntegralAnyConstants (RatFunc k) (psiF φ f) ↔
      HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p))) := by
  classical
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  let _ : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  obtain ⟨hroots, hentry⟩ := logStage_ok_cond η₀ f h
  have hψ : ∀ a : Frac K, psiF φ (a′) = (psiF φ a)′ := fun a => psiF_deriv φ hD η₀ a
  have hrem := ippEntryX_some φ _ p hentry
  rw [← psiF_apply] at hrem
  rw [← hrem]
  -- the constants of `k(t)`
  have : IsAlgClosed (Constants (RatFunc k)) := hCF
  have hconst : ∀ c : Constants (RatFunc k),
      (algebraMap (Constants (RatFunc k)) (RatFunc k) c)′ = 0 := fun c => c.2
  simp only [map_sub, map_list_sum, List.map_map]
  rw [List.map_congr_left (f := ⇑(psiF φ) ∘ contribG)
    fun rs hrs => contribG_sound (psiF φ) hψ hconst rs (hroots rs hrs)]
  rw [hasElemAny_sub_listSum _ _ _ fun rs _ X =>
    hasElemAny_sub_finset X _ _ _ fun α => hconst α]
  rw [hasElemAny_sub_listSum _ _ _ fun cu _ X => by
    simp only [Function.comp_apply, map_mul, map_ratCast, map_div₀, psiF_deriv φ hD η₀]
    exact hasElemAny_sub_logDeriv' X (cu.1 : RatFunc k) (psiF φ cu.2) (deriv_ratCast' _)]
  rw [psiF_deriv φ hD η₀]
  exact (hasElemAny_sub_deriv (psiF φ f) (psiF φ v₀)).symm

omit [FastResultant K] in
/-- **The IPP loop is sound**: its **no** is `ipp_no`, and each checked step subtracts a
derivative, so a `done a₀` remainder is elementary iff `p` is. -/
theorem ippLoop_spec (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hη₀ : ∀ v : k, v′ ≠ φ η₀) (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (LI : K → LIAnswer K)
    (hLI : ∀ lc, LI lc = .no → ¬ ∃ b c : k, c′ = 0 ∧ φ lc = b′ + c * φ η₀) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K),
      letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
      (ippLoop η₀ LI fuel p acc = .no →
        ¬ HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p))) ∧
      (∀ a₀ acc', ippLoop η₀ LI fuel p acc = .done a₀ acc' →
        (HasElementaryIntegralAnyConstants (RatFunc k) (algebraMap k[X] (RatFunc k) (pm φ p)) ↔
          HasElementaryIntegralAnyConstants (RatFunc k) (RatFunc.C (φ a₀)))) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  intro fuel
  induction fuel with
  | zero => intro p acc; simp [ippLoop]
  | succ fuel ih =>
    intro p acc
    unfold ippLoop
    split_ifs with hdeg
    · refine ⟨fun h => (nomatch h), fun a₀ acc' h => ?_⟩
      cases h
      have h0 : (pm φ p).natDegree = 0 := by rw [natDegree_pm]; exact hdeg
      rw [eq_C_of_natDegree_eq_zero h0, coeff_pm, RatFunc.algebraMap_C]
    · cases hli : LI p.leadingCoeff with
      | sol b c =>
        simp only [ippFromLI]
        split_ifs with hchk
        · obtain ⟨ih1, ih2⟩ := ih (ippNextX η₀ p b c)
            (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
          -- one step subtracts a derivative
          have hstep : HasElementaryIntegralAnyConstants (RatFunc k)
              (algebraMap k[X] (RatFunc k) (pm φ (ippNextX η₀ p b c))) ↔
              HasElementaryIntegralAnyConstants (RatFunc k)
                (algebraMap k[X] (RatFunc k) (pm φ p)) := by
            rw [ippNextX_agree φ hD, map_sub, ← monomialDerivation_algebraMap_eq_implicitDeriv,
              RatFunc.algebraMap_C]
            exact hasElemAny_sub_deriv _ _
          exact ⟨fun h hint => ih1 h (hstep.mpr hint),
            fun a₀ acc' h => hstep.symm.trans (ih2 a₀ acc' h)⟩
        · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
      | no =>
        simp only [ippFromLI]
        refine ⟨fun _ hint => ?_, fun _ _ h => (nomatch h)⟩
        have hm : 0 < (pm φ p).natDegree := by rw [natDegree_pm]; omega
        have hli' : ¬ ∃ b c : k, c′ = 0 ∧ (pm φ p).leadingCoeff = b′ + c * φ η₀ := by
          rw [leadingCoeff_pm]; exact hLI _ hli
        exact ipp_no (φ η₀) hη₀ hC hnc (pm φ p) hm hli'
          ((hasElemAny_monomialExt_iff (φ η₀) hCF _).mp hint)
      | fail =>
        simp only [ippFromLI]
        exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **One level's no is sound** (generic model), given that `down`'s **no** is. -/
theorem stepRunG_no (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hη₀ : ∀ v : k, v′ ≠ φ η₀) (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (LI : K → LIAnswer K)
    (hLI : ∀ lc, LI lc = .no → ¬ ∃ b c : k, c′ = 0 ∧ φ lc = b′ + c * φ η₀)
    (down : K → RunResG K)
    (hdown : ∀ a₀, down a₀ = .no →
      letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
      ¬ HasElementaryIntegralAnyConstants (RatFunc k) (RatFunc.C (φ a₀)))
    (f : Frac K) (h : stepRunG η₀ LI down f = .no) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    ¬ HasElementaryIntegralAnyConstants (RatFunc k) (psiF φ f) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  unfold stepRunG at h
  cases hls : logStage η₀ f with
  | no => exact logStage_no φ hD η₀ hnc hC hCF f hls
  | err => rw [hls] at h; exact nomatch h
  | ok v₀ logs roots p =>
    rw [hls] at h
    simp only at h
    have hok := logStage_ok φ hD η₀ hCF f hls
    have hspec := ippLoop_spec φ hD η₀ hη₀ hnc hC hCF LI hLI (p.natDegree + 1) p 0
    cases hip : ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | no => rw [hok]; exact hspec.1 hip
    | err => rw [hip] at h; exact nomatch h
    | done a₀ acc =>
      rw [hip] at h
      simp only at h
      cases hd : down a₀ with
      | no => rw [hok, hspec.2 a₀ acc hip]; exact hdown a₀ hd
      | int v' logs' roots' => rw [hd] at h; exact nomatch h
      | internalError => rw [hd] at h; exact nomatch h
      | notYetImplemented => rw [hd] at h; exact nomatch h

end Generic

/-! ## The run on the models -/

/-- **The run's no is sound in every model** (by induction on the tower). -/
theorem runX_no : ∀ {n : ℕ} (T : Tower n), T.IsLogTower → IsRegularTower T → ∀ (f : Lvl n),
    runX T f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)
  | 0, .base, _, _, f, h, C, _, _, _ => by
    exfalso
    change baseRun f = .no at h
    unfold baseRun at h
    split at h <;> exact nomatch h
  | n + 1, .snoc T (.log u hu), hT, hreg, f, h, C, _, _, _ => by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    have hLI : ∀ lc, limitedIntegrateX T lc (T.D u / u) = .no →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n lc = b′ + c * emb C n (T.D u / u) :=
      fun lc hlc => limitedIntegrateX_no T hT hreg.of_snoc lc (T.D u / u) hlc C
    have hdown : ∀ a₀, runX T a₀ = .no →
        letI : Differential (RatFunc (MO C n)) :=
          ⟨monomialDerivation (RatFunc.C (emb C n (T.D u / u)))⟩
        ¬ HasElementaryIntegralAnyConstants (RatFunc (MO C n)) (RatFunc.C (emb C n a₀)) :=
      fun a₀ ha hint => runX_no T hT hreg.of_snoc a₀ ha C ((down_iff hreg C (emb C n a₀)).mp hint)
    exact stepRunG_no (emb C n) (emb_D C T) (T.D u / u) (MO_log_not_deriv hreg C)
      (MO_log_noNewConstants hreg C) (constantsAlgClosed_MO hreg.of_snoc C)
      (constantsAlgClosed_MO hreg C) _ hLI (runX T) hdown f h
  | _, .snoc _ (.exp _), hT, _, _, _, _, _, _, _ => hT.elim

/-- An explicit Liouville form gives an elementary integral. -/
theorem hasElementaryIntegral_of_list {F : Type u} [Field F] [CharZero F] [Differential F]
    (f v : F) (l : List (F × F)) (hl : ∀ p ∈ l, p.1′ = 0)
    (hf : f = v′ + (l.map fun p => p.1 * Differential.logDeriv p.2).sum) :
    HasElementaryIntegral F f :=
  hasElementaryIntegral_of_liouville ⟨Fin l.length, inferInstance, fun i => (l.get i).1,
    fun i => hl _ (List.get_mem _ _), fun i => (l.get i).2, v, by
      rw [hf, ← ofFn_get_map, List.sum_ofFn, add_comm]⟩

end Risch.Run

namespace Risch

open Risch.Run
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **What an answer means in a realization** (P0, as signed off; S17 as amended). -/
def RischResult.Holds {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L) :
    RischResult T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTower T
  | .unknown _ => True

/-- **The positive answer is sound** in every realization (no regularity): the checked S14′
certificate is a Liouville form there. -/
theorem integral_holds {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (h : checkTowerIntegral T f c = true) (ρ : Realization T C L) :
    HasElementaryIntegral L (ρ.ρ f) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hc := checkTowerIntegral_sound_gen T c h ρ.ρ ρ.deriv ρ.const (C := C)
  let ev : RootSumX n → C → L × L := fun rs α =>
    (algebraMap C L α, ((CompPoly.CPolynomial.toPoly rs.S).map ρ.ρ).eval (algebraMap C L α))
  let sR : RootSumX n → Finset C := fun rs =>
    ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset
  let l : List (L × L) := c.logs.map (fun cu => (((cu.1 : ℚ) : L), ρ.ρ cu.2)) ++
    c.roots.flatMap fun rs => (sR rs).toList.map (ev rs)
  refine hasElementaryIntegral_of_list _ (ρ.ρ c.v) l ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨cu, -, rfl⟩ := List.mem_map.mp hp
      exact deriv_ratCast' _
    · obtain ⟨rs, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨α, -, rfl⟩ := List.mem_map.mp hp
      exact ρ.const α
  · rw [hc, add_assoc]
    congr 1
    simp only [l, List.map_append, List.sum_append, List.map_map]
    congr 1
    induction c.roots with
    | nil => rfl
    | cons rs rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih,
        List.map_map, Finset.sum_map_toList]
      rfl

end Risch
