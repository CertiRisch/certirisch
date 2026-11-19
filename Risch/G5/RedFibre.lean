import Risch.G5.RedInt
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# G5c milestone 2 (C2a): orders summed over full fibres

Over an algebraically closed field `K` with `n ≠ 0` in `K`:
* `ordK_branch_eq`: at a branch point the order is the norm's root multiplicity;
* `ordK_nonneg_aff`: orders at affine points are `≥ 0`;
* `sum_fibre`: the orders over the points above `ξ` add up to the norm's root multiplicity at `ξ`
  (`ordK_fibre` off the branch points, the definition at them);
* `finsum_fullFibres`: summed over all points of the curve whose `x` satisfies `D`, the orders give
  the number of roots of the norm satisfying `D` (with multiplicity).
-/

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

lemma sum_ptsOver {M : Type*} [AddCommMonoid M] (n : ℕ) (F : K[X]) (S : Finset K) (g : PtK K → M) :
    ∑ P ∈ ptsOver n F S, g P = ∑ ξ ∈ S, ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, g (some (ξ, η)) := by
  classical
  rw [ptsOver, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ξ _ => Finset.sum_image fun a _ b _ h => ?_
    simpa using h
  · intro ξ _ ξ' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨η', -, h⟩ := Finset.mem_image.1 hP'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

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

/-- **Orders summed over full fibres.** If the points selected by `cond` are exactly the points of
`yⁿ = F` (plus, possibly, `∞`) whose `x` satisfies `D`, the sum of the orders over them is the
number of roots of the norm satisfying `D`, plus the order at `∞` if `∞` is selected. -/
theorem finsum_fullFibres (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) (cond : PtK K → Prop) (D : K → Prop) [DecidablePred D]
    (hcond : ∀ ξ η, cond (some (ξ, η)) ↔ (η ^ n = F.eval ξ ∧ D ξ)) [Decidable (cond none)] :
    ∑ᶠ (P : PtK K) (_ : cond P), ordK n F b P =
      (if cond none then ordK n F b none else 0) +
        ((((nrmK n F b).roots.filter D).card : ℤ) : WithTop ℤ) := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  set N := nrmK n F b
  set S := (N.roots.filter D).toFinset
  set T : Finset (PtK K) := insert none (ptsOver n F S)
  have hnoneT : none ∉ ptsOver n F S := by
    intro h
    rw [ptsOver, Finset.mem_biUnion] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 h
    exact Option.some_ne_none _ h
  -- off the roots of the norm, the orders vanish
  have hzero : ∀ ξ η, η ^ n = F.eval ξ → ξ ∉ N.roots → ordK n F b (some (ξ, η)) = 0 := by
    intro ξ η hη hξ
    have hm : N.rootMultiplicity ξ = 0 := by
      rw [← count_roots]; exact Multiset.count_eq_zero.2 hξ
    have hs := sum_fibre n hn F b hN ξ
    rw [hm, Nat.cast_zero, WithTop.coe_zero] at hs
    have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset :=
      Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hη)
    exact le_antisymm ((Finset.single_le_sum (fun i _ => ordK_nonneg_aff n F b ξ i) hmem).trans
      hs.le) (ordK_nonneg_aff n F b ξ η)
  have hsupp : Function.support (fun P => ∑ᶠ (_ : cond P), ordK n F b P) ⊆ ↑T := by
    intro P hP
    rw [Function.mem_support, finsum_eq_if] at hP
    split_ifs at hP with hc
    · rcases P with _ | ⟨ξ, η⟩
      · exact Finset.mem_insert_self _ _
      · obtain ⟨hη, hD⟩ := (hcond ξ η).1 hc
        have hξ : ξ ∈ N.roots := by
          by_contra hξ; exact hP (hzero ξ η hη hξ)
        exact Finset.mem_insert_of_mem (mem_ptsOver n hn1 F S ξ η
          (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨hξ, hD⟩)) hη)
    · exact absurd rfl hP
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insert hnoneT, finsum_eq_if]
  congr 1
  rw [sum_ptsOver]
  have hS : ∀ ξ ∈ S, ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, ∑ᶠ (_ : cond (some (ξ, η))),
      ordK n F b (some (ξ, η)) = ((N.rootMultiplicity ξ : ℤ) : WithTop ℤ) := by
    intro ξ hξ
    have hD := (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hξ)).2
    rw [← sum_fibre n hn F b hN ξ]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [finsum_eq_if, if_pos ((hcond ξ η).2 ⟨(mem_nthRoots hn1).1 (Multiset.mem_toFinset.1 hη), hD⟩)]
  rw [Finset.sum_congr rfl hS, ← WithTop.coe_sum, ← Nat.cast_sum]
  congr 2
  rw [← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [Multiset.count_filter_of_pos (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hξ)).2,
    count_roots]

end Field

end Risch.G5
