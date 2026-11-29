import Risch.G5.Base.RedNormNe
import Risch.G5.Base.SheetInt
import Risch.JacK.Unram
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Moved verbatim from `Risch.G5.RedFibre` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

lemma order_coe_poly (P : K[X]) (hP : P ≠ 0) : (P : PowerSeries K).order = P.natTrailingDegree := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_coe]; exact mt trailingCoeff_eq_zero.1 hP
  · rw [Polynomial.coeff_coe]; exact coeff_eq_zero_of_lt_natTrailingDegree hi

lemma order_shiftK (Q : K[X]) (hQ : Q ≠ 0) (ξ : K) : (shiftK Q ξ).order = Q.rootMultiplicity ξ := by
  rw [shiftK, order_coe_poly _ (by rw [← taylor_apply]; exact (taylor_eq_zero ξ Q).not.2 hQ),
    rootMultiplicity_eq_natTrailingDegree]

lemma ofENat_natCast (m : ℕ) : ofENat (m : ℕ∞) = ((m : ℤ) : WithTop ℤ) := rfl

lemma ofENat_nonneg (o : ℕ∞) : 0 ≤ ofENat o := by
  cases o with
  | top => exact le_top
  | coe m => exact WithTop.coe_le_coe.2 (Int.natCast_nonneg m)

/-- At a branch point the order is the norm's root multiplicity. -/
lemma ordK_branch_eq (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ : K) (hN : nrmK n F b ≠ 0) :
    ordK n F b (some (ξ, 0)) = (((nrmK n F b).rootMultiplicity ξ : ℤ) : WithTop ℤ) := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false, order_shiftK _ hN]
  rfl

lemma ordK_nonneg_aff (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) :
    0 ≤ ordK n F b (some (ξ, η)) := by
  simp only [ordK]
  split_ifs <;> exact ofENat_nonneg _

variable [DecidableEq K]

/-- The points of `yⁿ = F` over a finite set of `x`-values. -/
noncomputable def ptsOver (n : ℕ) (F : K[X]) (S : Finset K) : Finset (PtK K) :=
  S.biUnion fun ξ => (nthRoots n (F.eval ξ)).toFinset.image fun η => some (ξ, η)

lemma mem_ptsOver (n : ℕ) (hn : 0 < n) (F : K[X]) (S : Finset K) (ξ η : K) (hξ : ξ ∈ S)
    (hη : η ^ n = F.eval ξ) : some (ξ, η) ∈ ptsOver n F S := by
  classical
  rw [ptsOver, Finset.mem_biUnion]
  exact ⟨ξ, hξ, Finset.mem_image.2 ⟨η, Multiset.mem_toFinset.2 ((mem_nthRoots hn).2 hη), rfl⟩⟩

variable [IsAlgClosed K]

/-- **The orders over `ξ` add up to the norm's root multiplicity at `ξ`.** -/
theorem sum_fibre (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0)
    (ξ : K) :
    ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, ordK n F b (some (ξ, η)) =
      (((nrmK n F b).rootMultiplicity ξ : ℤ) : WithTop ℤ) := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  by_cases h0 : F.eval ξ = 0
  · rw [h0, nthRoots_zero_right, Multiset.toFinset_replicate, if_neg (by omega),
      Finset.sum_singleton, ordK_branch_eq n F b ξ hN]
  · obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval ξ) hn1
    have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hη; exact h0 hη.symm
    have : NeZero (n : K) := ⟨hn⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    have hnd := hζ.nthRoots_nodup h0
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd,
      hζ.nthRoots_eq hη, Multiset.map_map]
    rw [show (Multiset.range n) = (Finset.range n).val from rfl, ← Finset.sum_eq_multiset_sum,
      Finset.sum_range]
    simp only [Function.comp_apply]
    rw [ordK_fibre n hn F b ξ η hη0 hη ζ hζ, order_shiftK _ hN]
    rfl

end Field

end Risch.G5
