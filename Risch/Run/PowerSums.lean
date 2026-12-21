import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Lemmas
import Risch.Lint.DroppedHyp

/-!
# Power sums of the roots, computed by Newton's identities (ADR 0005 P10b, S14′)

S14′'s trace `Σⱼ pⱼ(R)·gⱼ` needs the power sums `pⱼ = Σ_{R(α)=0} αʲ` (with multiplicity) from the
coefficients of `R ∈ ℚ[z]`, without roots. `psList` computes them by Newton's identities
(Mathlib's `MvPolynomial.psum_eq_mul_esymm_sub_sum`), from `eᵢ = (−1)ⁱ·r_{n−i}/lc r` (Vieta,
`Polynomial.coeff_eq_esymm_roots_of_card`).

* `mpsum_newton`: Newton's identities for a multiset (from Mathlib's `MvPolynomial` version);
* `psList_spec`: the list agrees with the power sums when `eᵢ` are the elementary symmetric
  functions;
* `esymmQ_eq`: Vieta, for `r ∈ ℚ[z]` over an algebraically closed `C`;
* `powerSumsQ_spec`: the computed power sums of `r` are `Σ_{α ∈ roots} αʲ` in `C`.
-/

namespace Risch.Run

open Polynomial Finset

/-- The `k`-th power sum of a multiset. -/
def mpsum {C : Type*} [CommSemiring C] (s : Multiset C) (k : ℕ) : C := (s.map (· ^ k)).sum

/-- **Newton's identities for a multiset.** -/
theorem mpsum_newton {C : Type*} [CommRing C] (s : Multiset C) (k : ℕ) (hk : 0 < k) :
    mpsum s k = (-1) ^ (k + 1) * k * s.esymm k -
      ∑ i ∈ range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * s.esymm i * mpsum s (k - i) else 0 := by
  set l := s.toList
  let x : Fin l.length → C := l.get
  have hs : s = (Finset.univ.val.map x) := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have key := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) C k hk)
  have hps : ∀ j, MvPolynomial.aeval x (MvPolynomial.psum (Fin l.length) C j) = mpsum s j := by
    intro j
    rw [MvPolynomial.psum, map_sum, mpsum, hs, Multiset.map_map]
    simp [Finset.sum_eq_multiset_sum]
  have hes : ∀ j, MvPolynomial.aeval x (MvPolynomial.esymm (Fin l.length) C j) = s.esymm j := by
    intro j
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hs]
  rw [hps, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hes, map_sum] at key
  rw [key]
  congr 1
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Set.mem_Ioo]
  split_ifs
  · rw [map_mul, map_mul, map_pow, map_neg, map_one, hes, hps]
  · rfl

/-- One Newton step. -/
def psNext (e : ℕ → ℚ) (n k : ℕ) (ps : List ℚ) : ℚ :=
  if k = 0 then (n : ℚ) else
    (-1) ^ (k + 1) * k * e k -
      ∑ i ∈ range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * e i * ps.getD (k - i) 0 else 0

/-- The first `k` power sums. -/
def psList (e : ℕ → ℚ) (n : ℕ) : ℕ → List ℚ
  | 0 => []
  | k + 1 => psList e n k ++ [psNext e n k (psList e n k)]

theorem length_psList (e : ℕ → ℚ) (n : ℕ) : ∀ k, (psList e n k).length = k
  | 0 => rfl
  | k + 1 => by simp [psList, length_psList e n k]

/-- **The list is the power sums** when `e` gives the elementary symmetric functions and `n` the
cardinality. -/
theorem psList_spec {C : Type*} [Field C] [CharZero C] (s : Multiset C) (e : ℕ → ℚ) (n : ℕ)
    (hn : s.card = n) (he : ∀ i, (e i : C) = s.esymm i) :
    ∀ k j, j < k → (((psList e n k).getD j 0 : ℚ) : C) = mpsum s j
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    have ih := psList_spec s e n hn he k
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · rw [psList, List.getD_append _ _ 0 j (by rw [length_psList]; exact hjk)]
      exact ih j hjk
    · rw [psList, List.getD_append_right _ _ 0 j (by rw [length_psList]), length_psList,
        Nat.sub_self, List.getD_cons_zero, psNext]
      by_cases hk : j = 0
      · subst hk
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        show ((n : ℚ) : C) = (s.map (fun x => x ^ 0)).sum
        simp [hn]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mpsum_newton s j (Nat.pos_of_ne_zero hk)]
        rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, he, Rat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, he,
            ih (j - i) (by omega)]
        · exact Rat.cast_zero

/-- `eᵢ = (−1)ⁱ·r_{n−i}/lc r`. -/
noncomputable def esymmQ (r : ℚ[X]) (i : ℕ) : ℚ :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

/-- **Vieta**: over an algebraically closed `C`, `esymmQ r i` is the `i`-th elementary symmetric
function of the roots of `r`, for `i ≤ deg r`. -/
theorem esymmQ_eq {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] (r : ℚ[X]) (hr : r ≠ 0)
    (i : ℕ) (hi : i ≤ r.natDegree) :
    ((esymmQ r i : ℚ) : C) = (r.map (algebraMap ℚ C)).roots.esymm i := by
  set P := r.map (algebraMap ℚ C)
  have hdeg : P.natDegree = r.natDegree := natDegree_map_eq_of_injective (algebraMap ℚ C).injective _
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hv := coeff_eq_esymm_roots_of_card hcard (k := r.natDegree - i) (by omega)
  rw [hdeg, show r.natDegree - (r.natDegree - i) = i by omega, coeff_map,
    leadingCoeff_map_of_injective (algebraMap ℚ C).injective] at hv
  have hlc : (algebraMap ℚ C) r.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hr)
  rw [esymmQ, ite_eq_left_iff.mpr (fun h => absurd hi h)]
  have h1 : ((-1 : C) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [show (((-1 : ℚ) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff : ℚ) : C) =
      (-1) ^ i * algebraMap ℚ C (r.coeff (r.natDegree - i)) / algebraMap ℚ C r.leadingCoeff by
    rw [eq_ratCast, eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one], hv, div_eq_iff hlc]
  linear_combination (P.roots.esymm i * algebraMap ℚ C r.leadingCoeff) * h1

/-- The computed power sums `p₀ … p_{N−1}` of `r`. -/
noncomputable def powerSumsQ (r : ℚ[X]) (N : ℕ) : List ℚ := psList (esymmQ r) r.natDegree N

/-- **The computed power sums are the sums over the roots** (with multiplicity), for `j < deg r`. -/
theorem powerSumsQ_spec {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] (r : ℚ[X])
    (hr : r ≠ 0) (j : ℕ) (hj : j < r.natDegree) :
    (((powerSumsQ r r.natDegree).getD j 0 : ℚ) : C) = mpsum (r.map (algebraMap ℚ C)).roots j := by
  have hcard : (r.map (algebraMap ℚ C)).roots.card = r.natDegree := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _)]
    exact natDegree_map_eq_of_injective (algebraMap ℚ C).injective _
  refine psList_spec _ _ _ hcard (fun i => ?_) _ _ hj
  by_cases hi : i ≤ r.natDegree
  · exact esymmQ_eq r hr i hi
  · rw [esymmQ, ite_eq_right_iff.mpr (fun h => absurd h hi), Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
    simp

end Risch.Run
