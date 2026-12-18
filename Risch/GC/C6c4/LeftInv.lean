import Risch.GC.C6c4.Defs
import Risch.GC.C6c4.TubeAlg

/-!
# ADR 0065 C6c-4 S4 `leftInvC_spec` (signed draft v1, `e75550d4…`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

local notation "tp" => CPolynomial.toPoly

/-! ## Helpers (S4) -/

namespace Tube

theorem zip_sum_ofFn {K : Type} [Field K] {g : ℕ} (f : Fin g → K) (M : List (List K)) (hlen : M.length = g)
    (b : ℕ) : (((List.ofFn f).zip M).map fun lr => lr.1 * sgetK lr.2 b).sum =
      ∑ j : Fin g, f j * sgetK (M.getD j []) b := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.length_map, List.length_zip, List.length_ofFn] at h1
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by omega)]

end Tube

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

/-- **C6c-4-S4 `leftInvC_spec`** (L8-P's producer). A square `R`-integral `M` with `det M` a unit mod `p` gets a
passing left inverse (`det M̄ = res (det M)`, so `M̄ᵀ` is invertible and every `solve` returns `inl`). -/
theorem leftInvC_spec {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (g : ℕ) (M : List (List K)) (hlen : M.length = g)
    (hrow : ∀ r ∈ M, r.length = g) (hint : ∀ r ∈ M, ∀ q ∈ r, pIntK R q = true)
    (hdet : R.res (Risch.GC.K.detK M) ≠ 0) :
    leftInvPK R (leftInvC R g M) M g = true := by
  classical
  have hent : ∀ i j : ℕ, ‖σ (sgetK (M.getD i []) j)‖ ≤ 1 := by
    intro i j
    rw [← hR.isInt_iff]
    have hr : ∀ q ∈ M.getD i [], pIntK R q = true := by
      by_cases hi : i < M.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hint _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    unfold sgetK
    by_cases hj : j < (M.getD i []).length
    · rw [List.getD_eq_getElem _ _ hj]; exact hr _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact (hR.isInt_iff _).2 (by simp)
  have hred : redMat R g M = (Risch.G5.K.toMatK g M).map R.res := by ext i j; rfl
  have hdetM : (redMat R g M).det ≠ 0 := by
    rw [hred, ← (Tube.res_det R σ hR (Risch.G5.K.toMatK g M) fun i j => hent i j).2, ← Risch.G5.K.detK_eq_det_toMatK g M hlen hrow]
    exact hdet
  have hdetT : (redMat R g M).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hsol : ∀ i : Fin g, ∃ x, Risch.Linear.solve g g (redMat R g M).transpose (Pi.single i 1) = .inl x ∧
      Matrix.mulVec (redMat R g M).transpose x = Pi.single i 1 := by
    intro i
    have hspec := Risch.Linear.solve_spec g g (redMat R g M).transpose (Pi.single i 1)
    rcases hs : Risch.Linear.solve g g (redMat R g M).transpose (Pi.single i 1) with x | y
    · rw [hs] at hspec; exact ⟨x, rfl, hspec⟩
    · rw [hs] at hspec
      exfalso
      obtain ⟨hy, hyu⟩ := hspec
      exact hyu (by rw [Matrix.eq_zero_of_vecMul_eq_zero hdetT hy, zero_dotProduct])
  choose X hX using hsol
  have hL : leftInvC R g M = (List.finRange g).map fun i => (List.ofFn (X i)).map (liftZ R) := by
    unfold leftInvC
    refine List.map_congr_left fun i _ => ?_
    rw [(hX i).1]
  have hint' : ∀ z : ZMod R.p, pIntK R (liftZ R z) = true := fun z => (hR.isInt_iff _).2 (Tube.norm_liftZ R σ z)
  rw [hL]
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨by simp, fun r hr => ?_⟩, hint⟩, fun a ha b hb => ?_⟩
  · simp only [List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    refine ⟨by simp [hlen], fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨z, -, rfl⟩ := hq
    exact hint' z
  · have hrow' : ((List.finRange g).map fun i => (List.ofFn (X i)).map (liftZ R)).getD a [] =
        List.ofFn (fun j => liftZ R (X ⟨a, ha⟩ j)) := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_finRange, List.map_ofFn]
      rfl
    rw [hrow', Tube.zip_sum_ofFn _ M hlen b]
    have hterm : ∀ j : Fin g, ‖σ (liftZ R (X ⟨a, ha⟩ j))‖ ≤ 1 := fun j => Tube.norm_liftZ R σ _
    have hS : ‖σ (∑ j : Fin g, liftZ R (X ⟨a, ha⟩ j) * sgetK (M.getD j []) b)‖ ≤ 1 := by
      rw [← Risch.GC.C5b.OverK.mem_zpSub R σ]
      exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ ((Risch.GC.C5b.OverK.mem_zpSub R σ).2 (hterm j))
        ((Risch.GC.C5b.OverK.mem_zpSub R σ).2 (hent _ _))
    have hδ : ‖σ (if a = b then (1 : K) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hresS : R.res (∑ j : Fin g, liftZ R (X ⟨a, ha⟩ j) * sgetK (M.getD j []) b) =
        if a = b then 1 else 0 := by
      rw [Risch.GC.C5b.OverK.res_sum_mul R σ hR _ _ hterm fun j => hent _ _]
      have h := congrFun (hX ⟨a, ha⟩).2 ⟨b, hb⟩
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply] at h
      rw [show (if a = b then (1 : ZMod R.p) else 0) = if (⟨b, hb⟩ : Fin g) = ⟨a, ha⟩ then 1 else 0 by
        by_cases hab : a = b <;> simp [hab, Fin.ext_iff, eq_comm], ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Tube.res_liftZ R σ hR, mul_comm]
      rfl
    simp only [Risch.GC.K.pZeroK, Bool.and_eq_true, beq_iff_eq]
    refine ⟨(hR.isInt_iff _).2 ?_, ?_⟩
    · rw [← Risch.GC.C5b.OverK.mem_zpSub R σ]
      exact Subring.sub_mem _ ((Risch.GC.C5b.OverK.mem_zpSub R σ).2 hS) ((Risch.GC.C5b.OverK.mem_zpSub R σ).2 hδ)
    · rw [Tube.res_sub' R σ hR hS hδ, hresS]
      split_ifs
      · rw [Tube.res_one' R σ hR, sub_self]
      · rw [Risch.GC.C5c.OverK.res_zero hR, sub_self]

end Complete

end Risch.GC.C6c.Srch
