import Risch.AlgC.M4.P3.HermProof
import Risch.GK.M4.P3.HermP

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0062 P3: P3-S2 `checkHerm_hermP` (H4–H7)

Ported from `Risch/AlgC/M4/P3/HermProof.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`;
same bodies and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its
original description follows.

`g = h′ + r` in `FF C` for `hermP`'s output: each step `A/V^{k+1} = (B/V^k)′ + A′/V^k` (the derivative by `deriv_val`
and the derivative matrix `derivP`), the loop by induction, Cramer's rule modulo `V` correct because `det` is coprime to
`V` (H3, `det_coprime`); then `checkHerm`'s coordinate identities by the independence of `1, y, …, yⁿ⁻¹`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P3

open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le dvd_pow_of_primes lget_map_mul lget_solveModV lget_stepS ne_of_tp normXgcd_inv normXgcd_one solve_correct stepS toMat_colReplV toMat_sysMat tp_ne


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch.GC.K Risch.GK.GCInt Polynomial
open Risch.GC hiding toMat toPoly_mdet
open scoped Differential Risch

section Val

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "tp" => CPolynomial.toPoly

/-- The step's subtracted numerator `Sᵢ = V·Bᵢ′ − k·V′·Bᵢ + T·Σⱼ Bⱼ Mⱼᵢ`. -/
def stepS (n : ℕ) (V T : (Poly K)) (M : Mat K) (k : ℕ) (B : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun i =>
    V * CPolynomial.derivative (lget B i) - pCK (k : K) * CPolynomial.derivative V * lget B i +
      T * ((List.range n).map fun j => lget B j * mget M j i).sum

lemma lget_stepS (n : ℕ) (V T : (Poly K)) (M : Mat K) (k : ℕ) (B : List (Poly K)) {i : ℕ} (hi : i < n) :
    lget (stepS n V T M k B) i = V * CPolynomial.derivative (lget B i) - pCK (k : K) * CPolynomial.derivative V *
      lget B i + T * ((List.range n).map fun j => lget B j * mget M j i).sum := by
  simp [stepS, lget, List.getD_eq_getElem?_getD, List.getElem?_range hi]

end Val

/-! ### H4: Cramer's rule modulo `V` -/

section Solve

open Matrix

local notation "tp" => CPolynomial.toPoly

lemma normXgcd_one {p q : (Poly K)} (h : IsCoprime (tp p) (tp q)) : (CPolynomial.normXgcd p q).1 = 1 :=
  CPolynomial.toPoly_injective (by
    rw [CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one]
    exact normalize_eq_one.2 (EuclideanDomain.gcd_isUnit_iff.2 h))

lemma normXgcd_inv {p q : (Poly K)} (h : IsCoprime (tp p) (tp q)) :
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

lemma toMat_colReplV (A : Mat K) (n : ℕ) (i : Fin n) (v : List (Poly K)) :
    toMat (colReplV A n i v) n = (toMat A n).updateCol i (fun r => tp (lget v r)) := by
  ext r c
  simp only [toMat, Matrix.of_apply, Matrix.updateCol_apply, colReplV, mget, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range r.2, List.getElem?_range c.2, Option.map_some, Option.getD_some]
  by_cases hc : c = i
  · subst hc; simp
  · rw [ite_eq_right (fun h => hc (Fin.ext h)), ite_eq_right hc]

lemma lget_solveModV (n : ℕ) (Nm : Mat K) (A : List (Poly K)) (V : (Poly K)) {j : ℕ} (hj : j < n) :
    lget (solveModV n Nm A V) j = (mdet (colReplV Nm n j A) n * (CPolynomial.normXgcd (mdet Nm n) V).2.1) % V := by
  simp [solveModV, lget, List.getD_eq_getElem?_getD, List.getElem?_range hj]

lemma toMat_sysMat (n k : ℕ) (V T : (Poly K)) (M : Mat K) (i j : Fin n) :
    toMat (sysMat n k V T M) n i j =
      (if (j : ℕ) = i then -(((k : ℕ) : K[X]) * derivative (tp V)) else 0) + tp T * tp (mget M j i) := by
  simp only [toMat, Matrix.of_apply, sysMat, mget, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  split_ifs <;> simp [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_neg, pCK,
    CPolynomial.C_toPoly, CPolynomial.derivative_toPoly]

/-- **H4.** Cramer's rule modulo `V` solves system (11): `V ∣ Aᵢ − Sᵢ(B)` for `B` the step's solution. -/
theorem solve_correct (n k : ℕ) (V T : (Poly K)) (M : Mat K) (hVm : (tp V).Monic)
    (hdet : IsCoprime (toMat (sysMat n k V T M) n).det (tp V)) (A : List (Poly K)) (i : ℕ) (hi : i < n) :
    tp V ∣ tp (lget A i) - tp (lget (stepS n V T M k (hermStep n V T M k A).1) i) := by
  classical
  set N := toMat (sysMat n k V T M) n with hN
  set a : Fin n → K[X] := fun j => tp (lget A j)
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
    simp only [Matrix.mulVec, dotProduct, 
]
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
      pCK, CPolynomial.C_toPoly, Risch.GC.toPoly_list_sum, List.map_map, Function.comp_def]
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
lemma card_normalizedFactors_le (D : K[X]) (hD : D ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors D).card ≤ D.natDegree := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hD
  have h0 : (0 : K[X]) ∉ UniqueFactorizationMonoid.normalizedFactors D := UniqueFactorizationMonoid.zero_notMem_normalizedFactors _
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
lemma dvd_pow_of_primes (D V : K[X]) (hD : D ≠ 0) (hV : V ≠ 0)
    (h : ∀ p : K[X], Prime p → p ∣ D → p ∣ V) (N : ℕ) (hN : D.natDegree < N) : D ∣ V ^ N := by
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

/-! ### P3-S2 -/

section Top

local notation "tp" => CPolynomial.toPoly

lemma tp_ne {p : (Poly K)} (h : p ≠ 0) : tp p ≠ 0 := fun h0 =>
  h (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

lemma ne_of_tp {p : (Poly K)} (h : tp p ≠ 0) : p ≠ 0 := fun h0 => h (by rw [h0, CPolynomial.toPoly_zero])

lemma lget_map_mul (c : List (Poly K)) (q : (Poly K)) (i : ℕ) : lget (c.map fun a => a * q) i = lget c i * q := by
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c[i]? with
  | none => apply CPolynomial.toPoly_injective; simp [CPolynomial.toPoly_zero]
  | some a => rfl

end Top

end Risch.GK.M4.P3
