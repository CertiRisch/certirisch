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
  {k : Type u} [Field k] [CharZero k] [Differential k]

/-- The condition under which `logStage` answers **no**. -/
theorem logStage_no_cond (η₀ : K) (f : Frac K) (h : logStage η₀ f = .no) :
    let qad := residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1
    0 < qad.2.2.natDegree ∧
      monicConstB (rtResultantM qad.2.1 (Poly.polyDM (CPolynomial.C η₀) qad.2.2) qad.2.2) =
        false := by
  intro qad
  unfold logStage at h
  simp only at h
  split_ifs at h with hc
  · exact hc
  · exfalso
    split at h
    · cases h
    · split_ifs at h
      split at h <;> cases h

/-- **The residue exit is sound** (generic model). -/
theorem logStage_no (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀))) (hC : ConstantsAlgClosed k)
    (hCF : letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩;
      ConstantsAlgClosed (RatFunc k))
    (f : Frac K) (h : logStage η₀ f = .no) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
    ¬ HasElementaryIntegralAnyConstants (RatFunc k) (psiF φ f) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  obtain ⟨hd0, hm⟩ := logStage_no_cond η₀ f h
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

end Generic

end Risch.Run
