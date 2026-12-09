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
    simp only [Finset.mul_sum]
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

lemma val_mul_d (H : BElt) (hH : H.d ≠ 0) :
    H.val C (powB C.n) * ιA (tp H.d) = ∑ k ∈ Finset.range C.n, ιA (tp (lget H.c k)) * yF C ^ k := by
  rw [BElt.val, mul_assoc, inv_mul_cancel₀ (ιA_ne hH), mul_one]
  exact Finset.sum_congr rfl fun k hk => by rw [bE_powB (Finset.mem_range.1 hk)]

/-- **The converse of `herm_sound` on the power basis:** `g = h′ + r` in `FF C` gives `checkHerm`'s coordinate
identities. -/
theorem checkHerm_of_val (hv : C.low.length = C.n) {w : DerivW} (hw : checkDeriv C (powB C.n) w = true)
    (g : BElt) (W : HermW) (hg : g.d ≠ 0) (hH : W.h.d ≠ 0) (hR : W.r.d ≠ 0)
    (hbz : W.s * W.r.d + W.t * CPolynomial.derivative W.r.d = 1)
    (hval : g.val C (powB C.n) = (W.h.val C (powB C.n))′ + W.r.val C (powB C.n)) :
    checkHerm C (powB C.n) w g W = true := by
  have hE := checkDeriv_E hw
  unfold checkHerm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨hw, hg⟩, hH⟩, hR⟩, hbz⟩, fun k hk => ?_⟩
  set Δ : ℕ → ℚ[X] := fun k => tp (lget g.c k) * (tp W.h.d * tp W.h.d * tp w.E * tp W.r.d) -
    (tp g.d * tp W.r.d * tp (dcoord C.n w W.h k) + tp (lget W.r.c k) * (tp g.d * tp W.h.d * tp W.h.d * tp w.E))
    with hΔ
  have hsum : ∑ i ∈ Finset.range C.n, ιA (Δ i) * yF C ^ i = 0 := by
    have hd := deriv_val hw W.h hH
    rw [Finset.sum_congr rfl fun k hk => by rw [bE_powB (C := C) (Finset.mem_range.1 hk)]] at hd
    have hg' := val_mul_d (C := C) g hg
    have hr' := val_mul_d (C := C) W.r hR
    simp only [hΔ, map_sub, map_add, map_mul, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have e1 : ∑ i ∈ Finset.range C.n, ιA (tp (lget g.c i)) * (ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) *
        ιA (tp W.r.d)) * yF C ^ i = ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) * ιA (tp W.r.d) *
        (g.val C (powB C.n) * ιA (tp g.d)) := by
      rw [hg', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ Finset.range C.n, ιA (tp g.d) * ιA (tp W.r.d) * ιA (tp (dcoord C.n w W.h i)) * yF C ^ i =
        ιA (tp g.d) * ιA (tp W.r.d) * (ιA (tp w.E) * ιA (tp W.h.d) ^ 2 * (W.h.val C (powB C.n))′) := by
      rw [hd, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i ∈ Finset.range C.n, ιA (tp (lget W.r.c i)) * (ιA (tp g.d) * ιA (tp W.h.d) * ιA (tp W.h.d) *
        ιA (tp w.E)) * yF C ^ i = ιA (tp g.d) * ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) *
        (W.r.val C (powB C.n) * ιA (tp W.r.d)) := by
      rw [hr', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, hval]; ring
  let G : ℕ → RatFunc ℚ := fun i => algebraMap ℚ[X] (RatFunc ℚ) (Δ i)
  have hG : ∑ i ∈ Finset.range C.n, G i • yF C ^ i = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h0 := powers_indep C hv G hG k hk
  have hΔk : Δ k = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by
    change G k = algebraMap ℚ[X] (RatFunc ℚ) 0; rw [h0, map_zero])
  apply CPolynomial.toPoly_injective
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add]
  exact sub_eq_zero.1 hΔk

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
    CPolynomial.C_toPoly, CPolynomial.derivative_toPoly]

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
    simp only [Matrix.mulVec, dotProduct, 
]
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

/-! ### P3-S2 -/

section Top

local notation "tp" => CPolynomial.toPoly

lemma tp_ne {p : PQ} (h : p ≠ 0) : tp p ≠ 0 := fun h0 =>
  h (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

lemma ne_of_tp {p : PQ} (h : tp p ≠ 0) : p ≠ 0 := fun h0 => h (by rw [h0, CPolynomial.toPoly_zero])

lemma lget_map_mul (c : List PQ) (q : PQ) (i : ℕ) : lget (c.map fun a => a * q) i = lget c i * q := by
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c[i]? with
  | none => apply CPolynomial.toPoly_injective; simp [CPolynomial.toPoly_zero]
  | some a => rfl

/-- **P3-S2 (top-level; signed off 2026-12-09).** On class P, `hermP`'s witness passes ADR 0032's Hermite check
(`g = h′ + r`, `r.d` squarefree) for every integrand with a nonzero denominator. -/
theorem checkHerm_hermP (C : Curve) [Fact (Irreducible C.toPolyK)] (hC : ClassP C) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivP C) g (hermP C g) = true := by
  have hS1 := checkDeriv_derivP C hC
  obtain ⟨hshape, -, hsm⟩ := hC
  have hv : C.low.length = C.n := hshape.2.1
  have hn3 : 3 ≤ C.n := hshape.1
  obtain ⟨M, hM, hMeq⟩ := derivP_eq_matId (C := C) hv (by omega) hsm
  set w := derivP C with hw
  have hE0 : tp w.E ≠ 0 := tp_ne (checkDeriv_E hS1)
  have hEsq : Squarefree (tp w.E) := by
    change Squarefree (tp (radP (resP C))); rw [toPoly_radP]
    exact Risch.AlgC.M1.SqfPart.squarefree_sq (resP_ne (C := C) hv (by omega))
  have hgd := tp_ne hg
  set F := tp g.d * tp w.E with hF
  have hF0 : F ≠ 0 := mul_ne_zero hgd hE0
  set R := radP (g.d * w.E) with hR
  have hRt : tp R = Risch.AlgC.M1.SqfPart.sq F := by rw [hR, toPoly_radP, CPolynomial.toPoly_mul]
  have hRsq : Squarefree (tp R) := hRt ▸ Risch.AlgC.M1.SqfPart.squarefree_sq hF0
  set V := hermV C g.d with hVdef
  have hVt : tp V = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    rw [hVdef, hermV, CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly]
  have hlc : (tp R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hRsq.ne_zero
  have hVm : (tp V).Monic := hVt ▸ monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hV0 : tp V ≠ 0 := hVm.ne_zero
  have hVne : V ≠ 0 := ne_of_tp hV0
  have hVsq : Squarefree (tp V) := by
    rw [hVt, (associated_unit_mul_left _ _ (isUnit_C.2 (inv_ne_zero hlc).isUnit)).squarefree_iff]; exact hRsq
  have hVcop : IsCoprime (tp V) (derivative (tp V)) := PerfectField.separable_iff_squarefree.2 hVsq
  have hdvdV : ∀ p : ℚ[X], p ∣ tp R → p ∣ tp V := fun p hp => hVt ▸ dvd_mul_of_dvd_right hp _
  -- `E ∣ V`, `T·E = V`
  have hEV : tp w.E ∣ tp V := hdvdV _ (hRt ▸ Risch.AlgC.M1.SqfPart.dvd_sq_of_squarefree hF0 hEsq (dvd_mul_left _ _))
  set T := V / w.E with hT
  have hTE : tp T * tp w.E = tp V := by
    rw [hT, Risch.Poly.toPoly_div', mul_comm]; exact EuclideanDomain.mul_div_cancel' hE0 hEV
  -- `g.d ∣ V^N`
  set K := g.d.natDegree with hK
  have hgV : tp g.d ∣ tp V ^ (K + 1) := dvd_pow_of_primes _ _ hgd hV0
    (fun p hp hpd => hdvdV p (hRt ▸ Risch.AlgC.M1.SqfPart.prime_dvd_sq hF0 hp (dvd_mul_of_dvd_left hpd _)))
    (K + 1) (by rw [hK, CPolynomial.natDegree_toPoly]; omega)
  set A0 := g.c.map fun c => c * (V ^ (K + 1) / g.d) with hA0
  -- the system's determinant is coprime to `V`
  have hsolve : ∀ (k : ℕ), 1 ≤ k → ∀ A : List PQ, ∀ i < C.n,
      tp V ∣ tp (lget A i) - tp (lget (stepS C.n V T w.M k (hermStep C.n V T w.M k A).1) i) := by
    intro k hk A i hi
    refine solve_correct C.n k V T w.M hVm ?_ A i hi
    have hmat : toMat (sysMat C.n k V T w.M) C.n = trMat 1 (tp V) (tp T) M k := by
      refine Matrix.ext fun a b => ?_
      rw [toMat_sysMat, trMat, hMeq b a, mul_one]
      congr 1
      by_cases hab : (b : ℕ) = a
      · rw [ite_eq_left hab, ite_eq_left (Fin.ext hab)]
      · rw [ite_eq_right hab, ite_eq_right fun h => hab (congrArg Fin.val h)]
    rw [hmat]
    exact det_coprime C hsm 1 (tp V) (tp T) (tp w.E) hV0 hVcop isCoprime_one_left (by rw [hTE, one_mul]) M hM k hk
  have hloop := loop_val (C := C) hS1 V T hVne hTE hsolve K A0
  -- `g = A0 / V^{K+1}`
  have hgA : g.val C (powB C.n) = vval (C := C) V A0 (K + 1) := by
    obtain ⟨q, hq⟩ := hgV
    have hdiv : tp (V ^ (K + 1) / g.d) = q := by
      rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_pow, hq, mul_div_cancel_left₀ _ hgd]
    have hgd0 : algebraMap ℚ[X] (FF C) (tp g.d) ≠ 0 := ιA_ne hg
    have hV0' : algebraMap ℚ[X] (FF C) (tp V) ≠ 0 := ιA_ne hVne
    rw [vval_eq, BElt.val]
    simp only [hA0, lget_map_mul, CPolynomial.toPoly_mul, hdiv]
    have hq' : algebraMap ℚ[X] (FF C) q = algebraMap ℚ[X] (FF C) (tp V) ^ (K + 1) * (algebraMap ℚ[X] (FF C) (tp g.d))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hgd0, ← map_pow, ← map_mul, mul_comm, ← hq]
    simp only [map_mul, hq']
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [bE_powB (Finset.mem_range.1 hi)]
    field_simp
  -- the Bézout pair
  have hbz := normXgcd_inv (p := V) (q := CPolynomial.derivative V) (by rw [CPolynomial.derivative_toPoly]; exact hVcop)
  refine checkHerm_of_val hv hS1 g (hermP C g) hg ?_ hVne ?_ ?_
  · change V ^ K ≠ 0
    exact ne_of_tp (by rw [CPolynomial.toPoly_pow]; exact pow_ne_zero _ hV0)
  · change _ * V + _ * CPolynomial.derivative V = 1
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one]; exact hbz
  · change g.val C (powB C.n) = (BElt.val C (powB C.n) ⟨(hermLoop C.n V T w.M K A0).1, V ^ K⟩)′ +
      BElt.val C (powB C.n) ⟨(hermLoop C.n V T w.M K A0).2, V⟩
    rw [hgA, hloop]
    have hr : BElt.val C (powB C.n) ⟨(hermLoop C.n V T w.M K A0).2, V⟩ =
        vval (C := C) V (hermLoop C.n V T w.M K A0).2 1 := by
      rw [vval, pow_one]
    rw [hr]; rfl

end Top

end Risch.AlgC.M4.P3
