import Risch.JacK.Defs
import Risch.JacK.PowerSums
import Risch.Jac.CantorValid

/-!
# ADR 0027 T7, part 2: the checker's traces are sums over roots (stage K4)

For a monic `u` over a field `K` and `φ : K →+* L` into an algebraically closed field, the
checker's power sums (`psums`, Newton's identities as a list fold) map to the power sums of the
roots of `φ u`, and `tr u h` maps to `Σ_{α} (φ h)(α)`. Route: `psums` satisfies the recursion of
`newton` (PowerSums.lean), whose `psR W n = resP W (Xⁿ W′)` is `Σ αⁿ` for a split monic `W`
(`W′ = Σᵢ ∏_{j ≠ i}(X − αⱼ)`, and `Xⁿ ≡ αᵢⁿ` modulo `X − αᵢ`).
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.Jac Risch.Jac.Padic CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-! ## `psR` of a split monic polynomial -/

section Split

variable {L : Type*} [Field L]

lemma resP_prod_erase [DecidableEq L] (s : Multiset L) (i : L) (hi : i ∈ s) :
    resP (s.map (fun a => X - C a)).prod ((s.erase i).map (fun a => X - C a)).prod = 1 := by
  set W := (s.map (fun a => X - C a)).prod
  set Q := ((s.erase i).map (fun a => X - C a)).prod
  have hW : W.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hQ : Q.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hWQ : W = (X - C i) * Q := by
    simp only [W, Q]
    rw [← Multiset.prod_cons, ← Multiset.map_cons (fun a => X - C a), Multiset.cons_erase hi]
  have hdegW : W.natDegree = Q.natDegree + 1 := by
    rw [hWQ, (monic_X_sub_C i).natDegree_mul hQ, natDegree_X_sub_C]; ring
  rw [resP_def, (modByMonic_eq_self_iff hW).2 ?_, hdegW, Nat.add_sub_cancel, hQ.coeff_natDegree]
  rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hW.ne_zero, hdegW]
  exact_mod_cast Nat.lt_succ_self _

lemma psR_split (s : Multiset L) (n : ℕ) :
    psR (s.map (fun a => X - C a)).prod n = (s.map fun a => a ^ n).sum := by
  classical
  set W := (s.map (fun a => X - C a)).prod
  have hW : W.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  rw [psR, derivative_prod]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  rw [← Multiset.sum_map_mul_left, show resP W = resL W from rfl, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i hi => ?_
  simp only [Function.comp_apply]
  set Q := ((s.erase i).map (fun a => X - C a)).prod
  have hWQ : W = (X - C i) * Q := by
    simp only [W, Q]
    rw [← Multiset.prod_cons, ← Multiset.map_cons (fun a => X - C a), Multiset.cons_erase hi]
  -- `Xⁿ Q = (Xⁿ − iⁿ) Q + iⁿ Q`, and `(X − i) ∣ Xⁿ − iⁿ`
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow X (C i) n
  have : X ^ n * Q = r * W + C (i ^ n) * Q := by
    rw [hWQ, C_pow]; linear_combination Q * hr
  rw [show resL W (X ^ n * Q) = resP W (X ^ n * Q) from rfl, this, resP_add,
    resP_mul_self hW, resP_C_mul, zero_add, resP_prod_erase s i hi, mul_one]

end Split

/-! ## The checker's list fold -/

section Fold

variable {K : Type} [Field K] [DecidableEq K]

omit [DecidableEq K] in
lemma sum_range_list (f : ℕ → K) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := rfl

/-- The `k`-th entry of the checker's power-sum list. -/
def psv (u : Poly K) (k : ℕ) : K := (psums u k).getD k 0

lemma psums_succ (u : Poly K) (N : ℕ) :
    psums u (N + 1) = psums u N ++
      [-((if N + 1 ≤ u.natDegree then ((N + 1 : ℕ) : K) * u.coeff (u.natDegree - (N + 1)) else 0) +
        ((List.range (min N u.natDegree)).map fun i =>
          u.coeff (u.natDegree - (i + 1)) * (psums u N).getD (N + 1 - (i + 1)) 0).sum)] := by
  simp only [psums, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.add_sub_cancel]

lemma psums_length (u : Poly K) (N : ℕ) : (psums u N).length = N + 1 := by
  induction N with
  | zero => simp [psums]
  | succ N ih => rw [psums_succ, List.length_append, ih]; rfl

lemma psums_getD (u : Poly K) {k N : ℕ} (hk : k ≤ N) : (psums u N).getD k 0 = psv u k := by
  induction N with
  | zero => rw [Nat.le_zero.1 hk]; rfl
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [psums_succ, List.getD_append _ _ _ _ (by rw [psums_length]; omega), ih (by omega)]
    · rw [h]; rfl

lemma psv_zero (u : Poly K) : psv u 0 = u.natDegree := by simp [psv, psums]

lemma psv_succ (u : Poly K) (N : ℕ) :
    psv u (N + 1) =
      -((if N + 1 ≤ u.natDegree then ((N + 1 : ℕ) : K) * u.coeff (u.natDegree - (N + 1)) else 0) +
        ∑ i ∈ Finset.range (min N u.natDegree),
          u.coeff (u.natDegree - (i + 1)) * psv u (N - i)) := by
  have h := psums_succ u N
  rw [psv, h, List.getD_append_right _ _ _ _ (by rw [psums_length])]
  simp only [psums_length, Nat.sub_self, List.getD_cons_zero]
  congr 2
  rw [sum_range_list]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  rw [psums_getD u (by omega), show N + 1 - (i + 1) = N - i by omega]

end Fold

/-! ## Newton's recursion for `psR`, and the map to the roots -/

section Map

variable {L : Type*} [Field L]

lemma psR_rec {W : L[X]} (hW : W.Monic) (hk : 1 ≤ W.natDegree) (N : ℕ) :
    psR W (N + 1) =
      -((if N + 1 ≤ W.natDegree then ((N + 1 : ℕ) : L) * W.coeff (W.natDegree - (N + 1)) else 0) +
        ∑ i ∈ Finset.range (min N W.natDegree), W.coeff (W.natDegree - (i + 1)) * psR W (N - i)) := by
  have h := newton hW hk (N + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
  simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, add_zero, Nat.sub_self, Nat.sub_zero] at h
  simp only [coeff_reverse' W 0, zero_le, ↓reduceIte, Nat.sub_zero, hW.coeff_natDegree,
    one_mul] at h
  have hmid : ∑ b ∈ Finset.range N, W.reverse.coeff (N + 1 - (b + 1)) * psR W (b + 1) =
      ∑ i ∈ Finset.range (min N W.natDegree), W.coeff (W.natDegree - (i + 1)) * psR W (N - i) := by
    rw [← Finset.sum_range_reflect]
    have hre : ∀ j ∈ Finset.range N, W.reverse.coeff (N + 1 - (N - 1 - j + 1)) * psR W (N - 1 - j + 1)
        = (if j + 1 ≤ W.natDegree then W.coeff (W.natDegree - (j + 1)) * psR W (N - j) else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show N + 1 - (N - 1 - j + 1) = j + 1 by omega, show N - 1 - j + 1 = N - j by omega,
        coeff_reverse']
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hre]
    symm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_range, Finset.mem_filter, lt_min_iff]
    omega
  rw [hmid, coeff_reverse'] at h
  have h2 : ((N + 1 : ℕ) : L) * (if N + 1 ≤ W.natDegree then W.coeff (W.natDegree - (N + 1)) else 0) =
      (if N + 1 ≤ W.natDegree then ((N + 1 : ℕ) : L) * W.coeff (W.natDegree - (N + 1)) else 0) := by
    split_ifs <;> simp
  rw [h2] at h
  push_cast at h ⊢
  linear_combination h

/-- The power sums of the roots. -/
noncomputable def rootPS (U : L[X]) (k : ℕ) : L := (U.roots.map fun a => a ^ k).sum

lemma rootPS_eq_psR [IsAlgClosed L] {U : L[X]} (hU : U.Monic) (k : ℕ) : rootPS U k = psR U k := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU IsAlgClosed.card_roots_eq_natDegree
  rw [rootPS, ← psR_split U.roots k, h]

end Map

section Tr

variable {K : Type} [Field K] [DecidableEq K] {L : Type*} [Field L] [IsAlgClosed L]

lemma psv_map (φ : K →+* L) {u : Poly K} (hu : (tp u).Monic) (hk : 1 ≤ u.natDegree) (k : ℕ) :
    φ (psv u k) = rootPS ((tp u).map φ) k := by
  set U := (tp u).map φ
  have hUm : U.Monic := hu.map φ
  have hn : U.natDegree = u.natDegree := by rw [hu.natDegree_map, CPolynomial.natDegree_toPoly]
  have hc : ∀ j, U.coeff j = φ (u.coeff j) := fun j => by
    rw [coeff_map, CPolynomial.coeff_toPoly]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [rootPS_eq_psR hUm]
    rcases k with _ | N
    · rw [psv_zero, map_natCast, psR, pow_zero, one_mul, resP_def,
        (modByMonic_eq_self_iff hUm).2 (degree_derivative_lt hUm.ne_zero), coeff_derivative,
        Nat.sub_add_cancel (hn ▸ hk), hUm.coeff_natDegree, one_mul, hn]
      norm_cast
      rw [Nat.sub_add_cancel hk]
    · rw [psR_rec hUm (hn ▸ hk), psv_succ, hn]
      simp only [map_neg, map_add, map_sum, map_mul, apply_ite φ, map_natCast, map_zero, hc]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (N - i) (by omega), rootPS_eq_psR hUm]

omit [IsAlgClosed L] in
lemma sum_mul_rootPS (U : L[X]) (c : ℕ → L) (n : ℕ) :
    ∑ k ∈ Finset.range n, c k * rootPS U k =
      (U.roots.map fun a => ∑ k ∈ Finset.range n, c k * a ^ k).sum := by
  simp only [rootPS]
  induction U.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Finset.sum_add_distrib, mul_add, ih]

/-- **The checker's trace is the sum over the roots.** -/
theorem tr_map (φ : K →+* L) {u : Poly K} (hu : (tp u).Monic) (hk : 1 ≤ u.natDegree) (h : Poly K) :
    φ (tr u h) = (((tp u).map φ).roots.map fun a => ((tp h).map φ).eval a).sum := by
  have hl : tr u h = ∑ k ∈ Finset.range (h.natDegree + 1), h.coeff k * psv u k := by
    rw [tr, sum_range_list]
    refine congrArg List.sum (List.map_congr_left fun k hk' => ?_)
    rw [List.mem_range] at hk'
    rw [psums_getD u (by omega)]
  rw [hl, map_sum]
  simp only [map_mul, psv_map φ hu hk]
  rw [sum_mul_rootPS]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  rw [eval_eq_sum_range' (n := h.natDegree + 1)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, CPolynomial.coeff_toPoly]
  · calc ((tp h).map φ).natDegree ≤ (tp h).natDegree := natDegree_map_le
      _ = h.natDegree := (CPolynomial.natDegree_toPoly h).symm
      _ < h.natDegree + 1 := Nat.lt_succ_self _

end Tr

end Risch.JacK
