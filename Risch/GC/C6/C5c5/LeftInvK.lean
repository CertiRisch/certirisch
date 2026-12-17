import Risch.GC.C5c.NonWeierP
import Risch.GC.C6.C5c.Torsion

/-!
# ADR 0065 C6-7de-E4: L8-P over `K` (C5c-5's `NonWeierP`, §25.3)

`invLK M`: the rows of `M⁻¹` (`detK M ≠ 0`), an exact left inverse. Its other `leftInvPK` tests are integrality of
the finitely many nonzero entries of `M` and `M⁻¹`, which holds at every service prime past some `B₀` (the service's
`cofinite`, `cofinite_listK`; ℚ's "`p ∤ N`" over a number field). `length_holoIdxC` is C5c's (field-free).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C5b.OverK
open Risch.GC.C5b (holoIdxC)
open Risch.G5.K (detK_eq_det_toMatK)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Lengths -/

lemma length_taylorCK (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) :
    (taylorCK n mc xA a δ d).length = (holoIdxC n δ).length := by
  rw [taylorC_eq, List.length_map]

lemma length_row_taylorCK (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) :
    ∀ r ∈ taylorCK n mc xA a δ d, r.length = d := by
  intro r hr
  rw [taylorC_eq, List.mem_map] at hr
  obtain ⟨_, -, rfl⟩ := hr
  simp

/-! ## The exact left inverse of a square list matrix -/

section LeftInv

open Risch.G5.K

private lemma zip_range_sumK' (h : List K → K) : ∀ (M : List (List K)) (φ : ℕ → K),
    ((((List.range M.length).map φ).zip M).map fun lr => lr.1 * h lr.2).sum =
      ((List.range M.length).map fun i => φ i * h (M.getD i [])).sum
  | [], _ => by simp
  | r :: rs, φ => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    have := zip_range_sumK' h rs (φ ∘ Nat.succ)
    simpa [Function.comp_def] using this

/-- Entry `(a, i)` of `M⁻¹` (`0` outside). -/
noncomputable def invEntK (g : ℕ) (M : List (List K)) (a i : ℕ) : K :=
  if h : a < g ∧ i < g then (toMatK g M)⁻¹ ⟨a, h.1⟩ ⟨i, h.2⟩ else 0

/-- The rows of `M⁻¹`. -/
noncomputable def invLK (g : ℕ) (M : List (List K)) : List (List K) :=
  (List.range g).map fun a => (List.range g).map fun i => invEntK g M a i

lemma invLK_mul (g : ℕ) (M : List (List K)) (hlen : M.length = g) (hdet : (toMatK g M).det ≠ 0)
    (a b : ℕ) (ha : a < g) (hb : b < g) :
    ((((invLK g M).getD a []).zip M).map fun lr => lr.1 * sgetK lr.2 b).sum = if a = b then 1 else 0 := by
  have hrow : (invLK g M).getD a [] = (List.range g).map (invEntK g M a) := by
    unfold invLK
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
  rw [hrow, ← hlen, zip_range_sumK' (fun r => sgetK r b), hlen, sum_range_listK]
  have hinv := Matrix.nonsing_inv_mul (toMatK g M) (isUnit_iff_ne_zero.2 hdet)
  have hab := congrFun (congrFun hinv ⟨a, ha⟩) ⟨b, hb⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hab
  have hab' : (if (⟨a, ha⟩ : Fin g) = ⟨b, hb⟩ then (1 : K) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, Fin.ext_iff]
  rw [← hab', ← hab]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold invEntK
  simp only [show a < g ∧ (i : ℕ) < g from ⟨ha, i.2⟩]
  rfl


end LeftInv

/-- **L8-P over `K`, for any square list matrix.** -/
theorem exists_leftInv_cofiniteK (Dsys : DegOnePrimeSystem K) (m g : ℕ) (M : List (List K)) (hlen : M.length = g)
    (hrow : ∀ r ∈ M, r.length = g) (hdet : detK M ≠ 0) :
    ∃ B₀ : ℕ, ∀ b, B₀ ≤ b → leftInvPK (Dsys.find b m) (invLK g M) M g = true := by
  classical
  rw [detK_eq_det_toMatK g M hlen hrow] at hdet
  obtain ⟨B₀, hB₀⟩ := Risch.G5.K.cofinite_listK Dsys m (invLK g M ++ M).flatten
  refine ⟨B₀, fun b hb => ?_⟩
  haveI : Fact (Dsys.find b m).p.Prime := ⟨Dsys.prime b m⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b m
  have h0 := Risch.G5.K.isInt_zero_res_zeroσ (Dsys.find b m) hR
  have hint : ∀ q ∈ (invLK g M ++ M).flatten, pIntK (Dsys.find b m) q = true := fun q hq => by
    by_cases hq0 : q = 0
    · rw [hq0]; exact h0.1
    · exact (hB₀ b hb q hq hq0).1
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp [invLK], fun r hr => ⟨?_, fun q hq => hint q
    (List.mem_flatten.2 ⟨r, List.mem_append_left _ hr, hq⟩)⟩⟩,
    fun r hr q hq => hint q (List.mem_flatten.2 ⟨r, List.mem_append_right _ hr, hq⟩)⟩, ?_⟩
  · simp only [invLK, List.mem_map] at hr
    obtain ⟨_, -, rfl⟩ := hr
    simp [hlen]
  · intro a ha b' hb'
    rw [List.mem_range] at ha hb'
    rw [invLK_mul g M hlen hdet a b' ha hb', sub_self]
    simp only [pZeroK, Bool.and_eq_true, beq_iff_eq]
    exact h0

/-- **C6-7de-E4 (`exists_leftInv_cofinite`).** L8-P over `K`: if `det M_g ≠ 0`, every service prime past some `B₀`
has a left inverse modulo `p` (the service's `cofinite` in place of ℚ's "`p ∤ N`"). -/
theorem exists_leftInv_cofinite {K : Type} [Field K] [DecidableEq K] [CharZero K] (Dsys : DegOnePrimeSystem K)
    (m n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (hδ : δ.length = n)
    (hdet : Risch.GC.K.detK (taylorCK n mc xA a δ (genusC δ)) ≠ 0) :
    ∃ B₀ : ℕ, ∀ b, B₀ ≤ b → ∃ L, leftInvPK (Dsys.find b m) L (taylorCK n mc xA a δ (genusC δ)) (genusC δ) = true := by
  obtain ⟨B₀, h⟩ := exists_leftInv_cofiniteK Dsys m (genusC δ) _
    (by rw [length_taylorCK, Risch.GC.C5c.length_holoIdxC n δ hδ]) (length_row_taylorCK n mc xA a δ _) hdet
  exact ⟨B₀, fun b hb => ⟨_, h b hb⟩⟩

end Risch.GC.C5c.OverK
