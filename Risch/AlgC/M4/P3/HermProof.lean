import Risch.AlgC.M4.P3.HermP

/-!
# ADR 0062 P3: P3-S2 `checkHerm_hermP` (H4–H7)

`g = h′ + r` in `FF C` for `hermP`'s output: each step `A/V^{k+1} = (B/V^k)′ + A′/V^k` (the derivative by `deriv_val`
and the derivative matrix `derivP`), the loop by induction, Cramer's rule modulo `V` correct because `det` is coprime to
`V` (H3, `det_coprime`); then `checkHerm`'s coordinate identities by the independence of `1, y, …, yⁿ⁻¹`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open CompPoly Risch.GC Risch.GCInt Polynomial
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032): `FF C` carries Mathlib's derivation on `AdjoinRoot`, which needs `f` monic. -/
local instance instFactMonicP3 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Val

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "tp" => CPolynomial.toPoly

lemma bE_powB {j : ℕ} (hj : j < C.n) : bE C (powB C.n) j = yF C ^ j := by
  rw [bE, Risch.AlgC.M1.yval_powB_num j hj, Risch.AlgC.M1.lget_powB_den _ _ hj, CPolynomial.toPoly_one, map_one,
    inv_one, mul_one]

/-- `Σᵢ Xᵢ yⁱ / V^m`. -/
noncomputable def vval (V : PQ) (X : List PQ) (m : ℕ) : FF C := BElt.val C (powB C.n) ⟨X, V ^ m⟩

lemma vval_eq (V : PQ) (X : List PQ) (m : ℕ) :
    vval (C := C) V X m = (∑ i ∈ Finset.range C.n, ιA (tp (lget X i)) * yF C ^ i) * (ιA (tp V) ^ m)⁻¹ := by
  rw [vval, BElt.val, CPolynomial.toPoly_pow, map_pow]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [bE_powB (Finset.mem_range.1 hi)]

/-- The step's subtracted numerator `Sᵢ = V·Bᵢ′ − k·V′·Bᵢ + T·Σⱼ Bⱼ Mⱼᵢ`. -/
def stepS (n : ℕ) (V T : PQ) (M : Mat) (k : ℕ) (B : List PQ) : List PQ :=
  (List.range n).map fun i =>
    V * CPolynomial.derivative (lget B i) - pC (k : ℚ) * CPolynomial.derivative V * lget B i +
      T * ((List.range n).map fun j => lget B j * mget M j i).sum

lemma lget_stepS (n : ℕ) (V T : PQ) (M : Mat) (k : ℕ) (B : List PQ) {i : ℕ} (hi : i < n) :
    lget (stepS n V T M k B) i = V * CPolynomial.derivative (lget B i) - pC (k : ℚ) * CPolynomial.derivative V *
      lget B i + T * ((List.range n).map fun j => lget B j * mget M j i).sum := by
  simp [stepS, lget, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- **H5 (one step's derivative).** `(B/V^k)′ = S/V^{k+1}` for `k ≥ 1`, `T·E = V`. -/
theorem deriv_vval {w : DerivW} (hw : checkDeriv C (powB C.n) w = true) (V T : PQ) (hV : V ≠ 0)
    (hTE : tp T * tp w.E = tp V) (k : ℕ) (hk : 1 ≤ k) (B : List PQ) :
    (vval (C := C) V B k)′ = vval (C := C) V (stepS C.n V T w.M k B) (k + 1) := by
  have hE := checkDeriv_E hw
  have hVk : V ^ k ≠ 0 := fun h => by
    have := congrArg CPolynomial.toPoly h
    rw [CPolynomial.toPoly_pow, CPolynomial.toPoly_zero] at this
    exact hV (CPolynomial.toPoly_injective (by rw [pow_eq_zero_iff (by omega)] at this; rw [this,
      CPolynomial.toPoly_zero]))
  have h1 := deriv_val hw ⟨B, V ^ k⟩ hVk
  have hE0 : ιA (tp w.E) ≠ 0 := ιA_ne hE
  have hV0 : ιA (tp V) ≠ 0 := ιA_ne hV
  -- `dcoordᵢ = V^{k−1}·E·Sᵢ`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hd : ∀ i ∈ Finset.range C.n, tp (dcoord C.n w ⟨B, V ^ (k' + 1)⟩ i) =
      tp V ^ k' * tp w.E * tp (lget (stepS C.n V T w.M (k' + 1) B) i) := fun i hi => by
    rw [tp_dcoord, lget_stepS _ _ _ _ _ _ (Finset.mem_range.1 hi)]
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.derivative_toPoly, toPoly_list_sum, List.map_map, Function.comp_def, pC, CPolynomial.C_toPoly,
      Polynomial.derivative_pow]
    rw [list_sum_range]
    simp only [CPolynomial.toPoly_mul, Finset.mul_sum]
    rw [← hTE]
    push_cast
    have hs : ∑ j ∈ Finset.range C.n, (tp T * tp w.E) ^ (k' + 1) * (tp (lget B j) * tp (mget w.M j i)) =
        (tp T * tp w.E) ^ k' * tp w.E * ∑ j ∈ Finset.range C.n, tp T * (tp (lget B j) * tp (mget w.M j i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]; ring
  have h2 : ∑ i ∈ Finset.range C.n, ιA (tp (dcoord C.n w ⟨B, V ^ (k' + 1)⟩ i)) * bE C (powB C.n) i =
      ιA (tp V) ^ k' * ιA (tp w.E) *
        ∑ i ∈ Finset.range C.n, ιA (tp (lget (stepS C.n V T w.M (k' + 1) B) i)) * yF C ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd i hi, bE_powB (Finset.mem_range.1 hi)]
    simp only [map_mul, map_pow]; ring
  rw [h2] at h1
  change (BElt.val C (powB C.n) ⟨B, V ^ (k' + 1)⟩)′ = _
  rw [vval_eq]
  simp only [CPolynomial.toPoly_pow, map_pow] at h1
  apply mul_left_cancel₀ (mul_ne_zero hE0 (pow_ne_zero 2 (pow_ne_zero (k' + 1) hV0)))
  rw [h1]
  field_simp
  ring

lemma vval_split (V : PQ) (hV : V ≠ 0) (A S A' : List PQ) (k : ℕ)
    (h : ∀ i < C.n, tp (lget A i) = tp (lget S i) + tp V * tp (lget A' i)) :
    vval (C := C) V A (k + 1) = vval (C := C) V S (k + 1) + vval (C := C) V A' k := by
  have hV0 : ιA (tp V) ≠ 0 := ιA_ne hV
  rw [vval_eq, vval_eq, vval_eq]
  rw [Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]]
  simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib]
  field_simp
  rw [add_mul]; congr 1
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma vval_nil (V : PQ) (k : ℕ) : vval (C := C) V [] k = 0 := by
  rw [vval_eq]; simp [lget]

lemma vval_ladd (V : PQ) (hV : V ≠ 0) (B H : List PQ) (k : ℕ) :
    vval (C := C) V (ladd B (lscale V H)) (k + 1) = vval (C := C) V B (k + 1) + vval (C := C) V H k := by
  refine vval_split V hV _ _ _ k fun i _ => ?_
  rw [lget_ladd, lget_lscale, CPolynomial.toPoly_add, CPolynomial.toPoly_mul]

/-- **H6 (the loop).** If every step's solution is correct modulo `V`, the loop gives `A/V^{K+1} = h′ + A_fin/V`. -/
theorem loop_val {w : DerivW} (hw : checkDeriv C (powB C.n) w = true) (V T : PQ) (hV : V ≠ 0)
    (hTE : tp T * tp w.E = tp V)
    (hsolve : ∀ (k : ℕ), 1 ≤ k → ∀ A : List PQ, ∀ i < C.n,
      tp V ∣ tp (lget A i) - tp (lget (stepS C.n V T w.M k (hermStep C.n V T w.M k A).1) i)) :
    ∀ (K : ℕ) (A : List PQ), vval (C := C) V A (K + 1) =
      (vval (C := C) V (hermLoop C.n V T w.M K A).1 K)′ + vval (C := C) V (hermLoop C.n V T w.M K A).2 1 := by
  intro K
  induction K with
  | zero => intro A; simp only [hermLoop]; rw [vval_nil, Derivation.map_zero]; simp
  | succ K ih =>
    intro A
    set st := hermStep C.n V T w.M (K + 1) A with hst
    have hS : ∀ i < C.n, tp (lget A i) = tp (lget (stepS C.n V T w.M (K + 1) st.1) i) + tp V * tp (lget st.2 i) := by
      intro i hi
      obtain ⟨q, hq⟩ := hsolve (K + 1) (by omega) A i hi
      rw [← hst] at hq
      have h2 : lget st.2 i = (lget A i - lget (stepS C.n V T w.M (K + 1) st.1) i) / V := by
        simp [hst, hermStep, stepS, lget, List.getD_eq_getElem?_getD, List.getElem?_range hi]
      rw [h2, Risch.Poly.toPoly_div', CPolynomial.toPoly_sub, hq, mul_div_cancel_left₀ _ (by
        intro h0; exact hV (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))]
      linear_combination hq
    rw [vval_split V hV _ _ _ (K + 1) hS, ← deriv_vval hw V T hV hTE (K + 1) (by omega) st.1, ih st.2]
    simp only [hermLoop, ← hst]
    rw [vval_ladd V hV, Derivation.map_add]
    ring

end Val

/-! ### H4: Cramer's rule modulo `V` -/

section Solve

open Matrix

local notation "tp" => CPolynomial.toPoly

lemma normXgcd_one {p q : PQ} (h : IsCoprime (tp p) (tp q)) : (CPolynomial.normXgcd p q).1 = 1 :=
  CPolynomial.toPoly_injective (by
    rw [CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one]
    exact normalize_eq_one.2 (EuclideanDomain.gcd_isUnit_iff.2 h))

lemma normXgcd_inv {p q : PQ} (h : IsCoprime (tp p) (tp q)) :
    tp (CPolynomial.normXgcd p q).2.1 * tp p + tp (CPolynomial.normXgcd p q).2.2 * tp q = 1 := by
  have hb := CPolynomial.normXgcd_bezout p q 0
  have h1 := normXgcd_one h
  change (CPolynomial.normXgcd p q 0).1 = 1 at h1
  change tp (CPolynomial.normXgcd p q 0).2.1 * tp p + tp (CPolynomial.normXgcd p q 0).2.2 * tp q = 1
  rcases hN : CPolynomial.normXgcd p q 0 with ⟨g, s, t⟩
  rw [hN] at hb h1
  simp only [CPolynomial.Bezout] at hb
  simp only at h1 ⊢
  rw [h1] at hb
  have := congrArg CPolynomial.toPoly hb
  rw [CPolynomial.toPoly_one, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul] at this
  exact this.symm

lemma toMat_colReplV (A : Mat) (n : ℕ) (i : Fin n) (v : List PQ) :
    toMat (colReplV A n i v) n = (toMat A n).updateCol i (fun r => tp (lget v r)) := by
  ext r c
  simp only [toMat, Matrix.of_apply, Matrix.updateCol_apply, colReplV, mget, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range r.2, List.getElem?_range c.2, Option.map_some, Option.getD_some]
  by_cases hc : c = i
  · subst hc; simp
  · rw [ite_eq_right (fun h => hc (Fin.ext h)), ite_eq_right hc]

lemma lget_solveModV (n : ℕ) (Nm : Mat) (A : List PQ) (V : PQ) {j : ℕ} (hj : j < n) :
    lget (solveModV n Nm A V) j = (mdet (colReplV Nm n j A) n * (CPolynomial.normXgcd (mdet Nm n) V).2.1) % V := by
  simp [solveModV, lget, List.getD_eq_getElem?_getD, List.getElem?_range hj]

lemma toMat_sysMat (n k : ℕ) (V T : PQ) (M : Mat) (i j : Fin n) :
    toMat (sysMat n k V T M) n i j =
      (if (j : ℕ) = i then -(((k : ℕ) : ℚ[X]) * derivative (tp V)) else 0) + tp T * tp (mget M j i) := by
  simp only [toMat, Matrix.of_apply, sysMat, mget, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  split_ifs <;> simp [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_neg, pC,
    CPolynomial.C_toPoly, CPolynomial.derivative_toPoly, mget, List.getD_eq_getElem?_getD]

/-- **H4.** Cramer's rule modulo `V` solves system (11): `V ∣ Aᵢ − Sᵢ(B)` for `B` the step's solution. -/
theorem solve_correct (n k : ℕ) (V T : PQ) (M : Mat) (hVm : (tp V).Monic)
    (hdet : IsCoprime (toMat (sysMat n k V T M) n).det (tp V)) (A : List PQ) (i : ℕ) (hi : i < n) :
    tp V ∣ tp (lget A i) - tp (lget (stepS n V T M k (hermStep n V T M k A).1) i) := by
  classical
  set N := toMat (sysMat n k V T M) n with hN
  set a : Fin n → ℚ[X] := fun j => tp (lget A j)
  set B := (hermStep n V T M k A).1 with hB
  set dinv := (CPolynomial.normXgcd (mdet (sysMat n k V T M) n) V).2.1
  let q := Ideal.Quotient.mk (Ideal.span {tp V})
  have hinv : q (tp dinv) * q N.det = 1 := by
    have h := normXgcd_inv (p := mdet (sysMat n k V T M) n) (q := V) (by rw [toPoly_mdet]; exact hdet)
    rw [toPoly_mdet] at h
    have := congrArg q h
    rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero,
      add_zero, map_one] at this
    exact this
  have hBq : ∀ j : Fin n, q (tp (lget B j)) = q (Matrix.cramer N a j) * q (tp dinv) := fun j => by
    rw [hB, hermStep, lget_solveModV _ _ _ _ j.2, Risch.GC.toPoly_mod_monic hVm, ← map_mul]
    rw [Matrix.cramer_apply, ← toMat_colReplV, ← toPoly_mdet, ← CPolynomial.toPoly_mul]
    rw [Ideal.Quotient.eq.2]
    rw [Ideal.mem_span_singleton]
    exact ⟨-(tp (mdet (colReplV (sysMat n k V T M) n (↑j) A) n * dinv) / tp V), by
      rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  -- `Sᵢ = V·Bᵢ′ + (N·B)ᵢ`
  have hS : tp (lget (stepS n V T M k B) i) =
      tp V * derivative (tp (lget B i)) + (N *ᵥ fun j => tp (lget B j)) ⟨i, hi⟩ := by
    rw [lget_stepS _ _ _ _ _ _ hi]
    simp only [Matrix.mulVec, dotProduct, toMat_sysMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
      pC, CPolynomial.C_toPoly, toPoly_list_sum, List.map_map, Function.comp_def]
    rw [list_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => tp (lget B j) * tp (mget M j i)), Finset.mul_sum]
    simp only [map_natCast, hN, toMat_sysMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ite_eq_right (fun h => hj (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    have : ∑ x : Fin n, tp T * tp (mget M x i) * tp (lget B x) = ∑ x : Fin n, tp T * (tp (lget B x) * tp (mget M x i)) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this]; ring
  have hmv := congrFun (Matrix.mulVec_cramer N a) ⟨i, hi⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hS, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, zero_add]
  have : q ((N *ᵥ fun j => tp (lget B j)) ⟨i, hi⟩) = q (tp dinv) * q ((N *ᵥ Matrix.cramer N a) ⟨i, hi⟩) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hBq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hmv, Pi.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, hinv, one_mul, sub_self]

end Solve

/-! ### The denominator `V` -/

section V

local notation "tp" => CPolynomial.toPoly

/-- The number of prime factors (with multiplicity) of a nonzero polynomial is at most its degree. -/
lemma card_normalizedFactors_le (D : ℚ[X]) (hD : D ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors D).card ≤ D.natDegree := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hD
  have h0 : (0 : ℚ[X]) ∉ UniqueFactorizationMonoid.normalizedFactors D := UniqueFactorizationMonoid.zero_notMem_normalizedFactors _
  have hdeg : D.natDegree = ((UniqueFactorizationMonoid.normalizedFactors D).map natDegree).sum := by
    conv_lhs => rw [← hu]
    rw [natDegree_mul (Multiset.prod_ne_zero h0) u.ne_zero, natDegree_multiset_prod _ h0,
      natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  rw [hdeg]
  calc (UniqueFactorizationMonoid.normalizedFactors D).card
      = ((UniqueFactorizationMonoid.normalizedFactors D).map fun _ => 1).sum := by simp
    _ ≤ _ := Multiset.sum_map_le_sum_map _ _ fun p hp =>
      Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp))

/-- `D ∣ Vᴺ` when every prime factor of `D` divides `V`, for `N > deg D`. -/
lemma dvd_pow_of_primes (D V : ℚ[X]) (hD : D ≠ 0) (hV : V ≠ 0)
    (h : ∀ p : ℚ[X], Prime p → p ∣ D → p ∣ V) (N : ℕ) (hN : D.natDegree < N) : D ∣ V ^ N := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hD (pow_ne_zero _ hV),
    UniqueFactorizationMonoid.normalizedFactors_pow]
  have hsub : UniqueFactorizationMonoid.normalizedFactors D ⊆ UniqueFactorizationMonoid.normalizedFactors V := by
    intro p hp
    have hpp := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hV hpp.irreducible
      (h p hpp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp))
    have hpn := UniqueFactorizationMonoid.normalize_normalized_factor p hp
    have hqn := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    rw [← hpn, normalize_eq_normalize hpq.dvd hpq.symm.dvd, hqn]; exact hq
  calc UniqueFactorizationMonoid.normalizedFactors D
      ≤ (UniqueFactorizationMonoid.normalizedFactors D).card • UniqueFactorizationMonoid.normalizedFactors V :=
        Multiset.le_card_smul_iff_subset.2 hsub
    _ ≤ N • UniqueFactorizationMonoid.normalizedFactors V :=
        nsmul_le_nsmul_left (Multiset.zero_le _) (le_trans (card_normalizedFactors_le D hD) hN.le)

end V

end Risch.AlgC.M4.P3
