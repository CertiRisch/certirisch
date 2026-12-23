import Risch.Run.RootSum

/-!
# ADR 0065 GK group 4 (over a field `K`): power sums of the roots by Newton's identities

Ported from `Risch/Run/PowerSums.lean` and `Risch/Run/RootSum.lean` (ADR 0065 §28.49, route R): `psNext`, `psList`,
`length_psList`, `psList_spec`, `esymmQ`, `esymmQ_eq`, `powerSumsQ`, `powerSumsQ_spec`, `esymmC`, `esymmC_eq`,
`powerSumsC`, `powerSumsC_eq`, with a constant field `K` for `ℚ` and roots in any algebraically closed `K`-algebra
field `C` (casts `ℚ → C` become `algebraMap K C`); same bodies and proofs. Reused generic twins: `Risch.Run.mpsum`,
`Risch.Run.mpsum_newton`. The ℚ files are unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.Run

open Polynomial Finset Risch.Run

variable {K : Type} [Field K]

/-- One Newton step. -/
def psNext (e : ℕ → K) (n k : ℕ) (ps : List K) : K :=
  if k = 0 then (n : K) else
    (-1) ^ (k + 1) * k * e k -
      ∑ i ∈ range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * e i * ps.getD (k - i) 0 else 0

/-- The first `k` power sums. -/
def psList (e : ℕ → K) (n : ℕ) : ℕ → List K
  | 0 => []
  | k + 1 => psList e n k ++ [psNext e n k (psList e n k)]

theorem length_psList (e : ℕ → K) (n : ℕ) : ∀ k, (psList e n k).length = k
  | 0 => rfl
  | k + 1 => by simp [psList, length_psList e n k]

/-- **The list is the power sums** when `e` gives the elementary symmetric functions and `n` the
cardinality. -/
theorem psList_spec {C : Type*} [Field C] [Algebra K C] (s : Multiset C) (e : ℕ → K) (n : ℕ)
    (hn : s.card = n) (he : ∀ i, algebraMap K C (e i) = s.esymm i) :
    ∀ k j, j < k → algebraMap K C ((psList e n k).getD j 0) = mpsum s j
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
        show algebraMap K C (n : K) = (s.map (fun x => x ^ 0)).sum
        simp [hn]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mpsum_newton s j (Nat.pos_of_ne_zero hk)]
        rw [map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, he, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [map_mul, map_mul, map_pow, map_neg, map_one, he, ih (j - i) (by omega)]
        · exact map_zero _

/-- `eᵢ = (−1)ⁱ·r_{n−i}/lc r`. -/
noncomputable def esymmQ (r : K[X]) (i : ℕ) : K :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

/-- **Vieta**: over an algebraically closed `C`, `esymmQ r i` is the `i`-th elementary symmetric
function of the roots of `r`, for `i ≤ deg r`. -/
theorem esymmQ_eq {C : Type*} [Field C] [IsAlgClosed C] [Algebra K C] (r : K[X]) (hr : r ≠ 0)
    (i : ℕ) (hi : i ≤ r.natDegree) :
    algebraMap K C (esymmQ r i) = (r.map (algebraMap K C)).roots.esymm i := by
  set P := r.map (algebraMap K C)
  have hdeg : P.natDegree = r.natDegree := natDegree_map_eq_of_injective (algebraMap K C).injective _
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hv := coeff_eq_esymm_roots_of_card hcard (k := r.natDegree - i) (by omega)
  rw [hdeg, show r.natDegree - (r.natDegree - i) = i by omega, coeff_map,
    leadingCoeff_map_of_injective (algebraMap K C).injective] at hv
  have hlc : (algebraMap K C) r.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hr)
  rw [esymmQ, ite_eq_left_iff.mpr (fun h => absurd hi h)]
  have h1 : ((-1 : C) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [show algebraMap K C ((-1 : K) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff) =
      (-1) ^ i * algebraMap K C (r.coeff (r.natDegree - i)) / algebraMap K C r.leadingCoeff by
    rw [map_div₀, map_mul, map_pow, map_neg, map_one], hv, div_eq_iff hlc]
  linear_combination (P.roots.esymm i * algebraMap K C r.leadingCoeff) * h1

/-- The computed power sums `p₀ … p_{N−1}` of `r`. -/
noncomputable def powerSumsQ (r : K[X]) (N : ℕ) : List K := psList (esymmQ r) r.natDegree N

/-- **The computed power sums are the sums over the roots** (with multiplicity), for `j < deg r`. -/
theorem powerSumsQ_spec {C : Type*} [Field C] [IsAlgClosed C] [Algebra K C] (r : K[X])
    (hr : r ≠ 0) (j : ℕ) (hj : j < r.natDegree) :
    algebraMap K C ((powerSumsQ r r.natDegree).getD j 0) = mpsum (r.map (algebraMap K C)).roots j := by
  have hcard : (r.map (algebraMap K C)).roots.card = r.natDegree := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _)]
    exact natDegree_map_eq_of_injective (algebraMap K C).injective _
  refine psList_spec _ _ _ hcard (fun i => ?_) _ _ hj
  by_cases hi : i ≤ r.natDegree
  · exact esymmQ_eq r hr i hi
  · rw [esymmQ, ite_eq_right_iff.mpr (fun h => absurd h hi), Multiset.esymm,
      Multiset.powersetCard_eq_empty _ (by omega)]
    simp

variable [DecidableEq K]

/-- `eᵢ`, computed. -/
def esymmC (r : Poly K) (i : ℕ) : K :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

theorem esymmC_eq (r : Poly K) : esymmC r = esymmQ (CompPoly.CPolynomial.toPoly r) := by
  funext i
  simp only [esymmC, esymmQ, CompPoly.CPolynomial.natDegree_toPoly,
    CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.leadingCoeff_toPoly]

/-- The power sums `p₀ … p_{n−1}` of `R` (`n = deg R`), computed. -/
def powerSumsC (r : Poly K) : List K := psList (esymmC r) r.natDegree r.natDegree

theorem powerSumsC_eq (r : Poly K) :
    powerSumsC r = powerSumsQ (CompPoly.CPolynomial.toPoly r)
      (CompPoly.CPolynomial.toPoly r).natDegree := by
  rw [powerSumsC, powerSumsQ, esymmC_eq, CompPoly.CPolynomial.natDegree_toPoly]

end Risch.GK.Run
