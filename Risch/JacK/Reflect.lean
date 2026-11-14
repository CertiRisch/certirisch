import Risch.JacK.PairDisc

/-!
# ADR 0027 K5 (T8): the disc at `∞` as a Weierstrass disc of the reflected model

`eval_reflect_of_ne`, `roots_reverse` (the roots of `U*` are the inverses of the nonzero roots of `U`),
and `reflected_facts`: with `deg A ≤ K`, `deg B ≤ K − (g+1)`, `N·deg U = 2K` (`N` even, see T8's
assembly), the divisor facts F1–F4 hold for `A*, B*, f*, V* = reflect` and the monic `U*`
normalization, so `wdisc_pkg` at `z = 0` applies to the disc at `∞`.
-/

open Polynomial

namespace Risch.JacK

variable {k : Type*} [Field k]

lemma eval_reflect_of_ne {z : k} (hz : z ≠ 0) {M : ℕ} {P : k[X]} (hP : P.natDegree ≤ M) :
    (reflect M P).eval z = z ^ M * P.eval z⁻¹ := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (RingHom.id k) z⁻¹ M P hP
  rw [invOf_eq_inv, inv_inv] at h
  change (reflect M P).eval z * z⁻¹ ^ M = P.eval z⁻¹ at h
  rw [← h, inv_pow]; field_simp

lemma reverse_X_sub_C' (α : k) : (X - C α).reverse = 1 - C α * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]; simp
  · rw [revAt_le (by omega)]; simp [coeff_X, coeff_one]
  · rw [revAt_eq_self_of_lt (by omega), coeff_sub, coeff_sub, coeff_X, coeff_C, coeff_one,
      coeff_C_mul, coeff_X]
    simp

open Classical in
lemma reverse_X_sub_C (α : k) :
    (X - C α).reverse = if α = 0 then 1 else C (-α) * (X - C α⁻¹) := by
  rw [reverse_X_sub_C']
  split_ifs with h
  · rw [h, C_0, zero_mul, sub_zero]
  · rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ h, C_neg, C_neg, C_1]
    ring

open Classical in
lemma roots_reverse_prod (M : Multiset k) :
    ((M.map fun α => X - C α).prod).reverse.roots = (M.filter (· ≠ 0)).map (·⁻¹) := by
  induction M using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero, show (1 : k[X]).reverse = 1 by
      rw [← C_1, reverse_C]]; simp
  | cons a M ih =>
    have hne : (M.map fun α => X - C α).prod.reverse ≠ 0 := by
      rw [Ne, reverse_eq_zero]
      exact (monic_multiset_prod_of_monic _ _ fun α _ => monic_X_sub_C α).ne_zero
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C]
    by_cases ha : a = 0
    · rw [if_pos ha, one_mul, ih, Multiset.filter_cons_of_neg _ (by simpa using ha)]
    · rw [if_neg ha, roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.2 (neg_ne_zero.2 ha))
        (X_sub_C_ne_zero _)) hne), ih, roots_C_mul _ (neg_ne_zero.2 ha), roots_X_sub_C,
        Multiset.filter_cons_of_pos _ (by simpa using ha), Multiset.map_cons, Multiset.singleton_add]

open Classical in
/-- The reverse of a split monic polynomial: its roots are the inverses of the nonzero roots. -/
lemma roots_reverse [IsAlgClosed k] {U : k[X]} (hU : U.Monic) :
    U.reverse.roots = (U.roots.filter (· ≠ 0)).map (·⁻¹) := by
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU IsAlgClosed.card_roots_eq_natDegree]
  exact roots_reverse_prod _

/-- **The divisor facts in the reflected model** (the disc at `∞`). -/
theorem reflected_facts [IsAlgClosed k] {A B f U V : k[X]} {g K N : ℕ} (hK : g + 1 ≤ K)
    (hA : A.natDegree ≤ K) (hB : B.natDegree ≤ K - (g + 1)) (hf : f.natDegree ≤ 2 * g + 2)
    (hV : V.natDegree ≤ g + 1) (hU : U.Monic) (hUK : N * U.natDegree = 2 * K)
    {κ : k} (hκ : κ ≠ 0)
    (hF1 : A ^ 2 - B ^ 2 * f = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, A.eval α + B.eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬(A.eval α = 0 ∧ B.eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = f.eval α) :
    let Ur := C (U.reverse.leadingCoeff)⁻¹ * U.reverse
    Ur.Monic ∧ (∃ κ' : k, κ' ≠ 0 ∧
      (A.reflect K) ^ 2 - (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2) = C κ' * Ur ^ N) ∧
    (∀ z ∈ Ur.roots, (A.reflect K).eval z + (B.reflect (K - (g + 1))).eval z * (V.reflect (g + 1)).eval z = 0) ∧
    (∀ z ∈ Ur.roots, (V.reflect (g + 1)).eval z ≠ 0 →
      ¬((A.reflect K).eval z = 0 ∧ (B.reflect (K - (g + 1))).eval z = 0)) ∧
    (∀ z ∈ Ur.roots, (V.reflect (g + 1)).eval z ^ 2 = (f.reflect (2 * g + 2)).eval z) := by
  classical
  intro Ur
  have hrev0 : U.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact hU.ne_zero
  have hl : U.reverse.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hrev0
  have hUr : Ur.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  have hUrev : U.reverse = C U.reverse.leadingCoeff * Ur := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
  have hroots : Ur.roots = (U.roots.filter (· ≠ 0)).map (·⁻¹) := by
    rw [roots_C_mul _ (inv_ne_zero hl), roots_reverse hU]
  -- the points
  have hz : ∀ z ∈ Ur.roots, ∃ α ∈ U.roots, α ≠ 0 ∧ z = α⁻¹ := by
    intro z hz
    rw [hroots] at hz
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨α, (Multiset.mem_filter.1 hα).1, (Multiset.mem_filter.1 hα).2, rfl⟩
  have hev : ∀ {α : k}, α ≠ 0 → ∀ {M : ℕ} {P : k[X]}, P.natDegree ≤ M →
      (P.reflect M).eval α⁻¹ = α⁻¹ ^ M * P.eval α := fun hα M P hP => by
    rw [eval_reflect_of_ne (inv_ne_zero hα) hP, inv_inv]
  have hKg : K - (g + 1) + (g + 1) = K := by omega
  refine ⟨hUr, ⟨κ * U.reverse.leadingCoeff ^ N, mul_ne_zero hκ (pow_ne_zero _ hl), ?_⟩, ?_, ?_, ?_⟩
  · have h1 : (A.reflect K) ^ 2 = (A ^ 2).reflect (2 * K) := by
      rw [pow_two, pow_two, show 2 * K = K + K by ring, reflect_mul _ _ hA hA]
    have h2 : (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2) = (B ^ 2 * f).reflect (2 * K) := by
      rw [pow_two, pow_two, show 2 * K = (K - (g + 1) + (K - (g + 1))) + (2 * g + 2) by omega,
        reflect_mul _ _ (natDegree_mul_le.trans (by omega)) hf, reflect_mul _ _ hB hB]
    rw [h1, h2, ← reflect_sub, hF1, reflect_C_mul, ← hUK]
    have hdeg : (U ^ N).natDegree = N * U.natDegree := by rw [hU.natDegree_pow]
    rw [← hdeg, ← reverse, reverse_pow_of_domain, hUrev, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      ← hUrev]
  · intro z hz'
    obtain ⟨α, hα, hα0, rfl⟩ := hz z hz'
    rw [hev hα0 hA, hev hα0 hB, hev hα0 hV]
    have := hF2 α hα
    calc α⁻¹ ^ K * A.eval α + α⁻¹ ^ (K - (g + 1)) * B.eval α * (α⁻¹ ^ (g + 1) * V.eval α) =
        α⁻¹ ^ K * (A.eval α + B.eval α * V.eval α) := by
          rw [show α⁻¹ ^ K = α⁻¹ ^ (K - (g + 1)) * α⁻¹ ^ (g + 1) by rw [← pow_add, hKg]]; ring
      _ = 0 := by rw [this, mul_zero]
  · intro z hz' hVz hAB
    obtain ⟨α, hα, hα0, rfl⟩ := hz z hz'
    rw [hev hα0 hV] at hVz
    rw [hev hα0 hA, hev hα0 hB] at hAB
    have hp : ∀ M, α⁻¹ ^ M ≠ 0 := fun M => pow_ne_zero _ (inv_ne_zero hα0)
    exact hF3 α hα (right_ne_zero_of_mul hVz)
      ⟨(mul_eq_zero.1 hAB.1).resolve_left (hp _), (mul_eq_zero.1 hAB.2).resolve_left (hp _)⟩
  · intro z hz'
    obtain ⟨α, hα, hα0, rfl⟩ := hz z hz'
    rw [hev hα0 hV, hev hα0 hf, mul_pow, hF4 α hα, ← pow_mul]
    ring_nf

/-- **The degree bounds at `∞`**: `A² − B²f` of degree `2K`, `deg f = 2g + 1` odd: the two terms
have degrees of different parity, so `deg A ≤ K` and `deg B ≤ K − (g + 1)`. -/
theorem deg_bounds {R : Type*} [CommRing R] [IsDomain R] {A B f : R[X]} {g K : ℕ}
    (hf : f.natDegree = 2 * g + 1) (hQ : (A ^ 2 - B ^ 2 * f).natDegree = 2 * K)
    (hQ0 : A ^ 2 - B ^ 2 * f ≠ 0) :
    A.natDegree ≤ K ∧ B.natDegree ≤ K - (g + 1) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  by_cases hB : B = 0
  · subst hB
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hQ hQ0
    rw [natDegree_pow] at hQ
    refine ⟨by omega, by simp⟩
  by_cases hA : A = 0
  · subst hA
    have : (B ^ 2 * f).natDegree = 2 * B.natDegree + (2 * g + 1) := by
      rw [natDegree_mul (pow_ne_zero 2 hB) hf0, natDegree_pow, hf]
    rw [zero_pow two_ne_zero, zero_sub, natDegree_neg, this] at hQ
    omega
  have h1 : (A ^ 2).natDegree = 2 * A.natDegree := by rw [natDegree_pow]
  have h2 : (B ^ 2 * f).natDegree = 2 * B.natDegree + (2 * g + 1) := by
    rw [natDegree_mul (pow_ne_zero 2 hB) hf0, natDegree_pow, hf]
  have hne : (A ^ 2).natDegree ≠ (B ^ 2 * f).natDegree := by rw [h1, h2]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, h2] at hQ
    rw [h1, h2] at hlt
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hgt, h1] at hQ
    rw [h1, h2] at hgt
    omega

end Risch.JacK
