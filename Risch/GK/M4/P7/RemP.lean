import Risch.GK.GCInt.Herm
import Risch.Algebraic.Generic.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0065 GK group 4 (over a field `K`): P7's inverses on `powB` (`mulMatP`, `invNumP`, `invDenP`, `y′`)

Ported from `Risch/AlgC/M4/P7/RemP.lean` (ADR 0065 §28.49, route R): the declarations class C's run and its
completeness proof use — `mulMatP`, `invNumP`, `invDenP`, `fyP`, `fxP`, `yDerNumP` and the lemmas `vecL_monoUK`,
`vecL_mul_coords`, `vecL_mul_invNum`, `invDen_ne`, `vecL_neg`, `yval_eq_vecL`, `lget_ldx_ge`, `lget_ldy_ge`,
`length_fL`, `lget_fL_n`, `pq_mul_ne` — with a constant field `K` for `ℚ`; same bodies and proofs. Reused generic
twins: `Risch.AlgC.M4.P6.{mcPowP, coords_uniqueP}`, `Risch.AlgC.M2.monoUK`, `Risch.GC.K.{vecL, vecL_powB,
vecL_cmul, yval, toPolyY, coeff_toPolyY, lget_eq_zero}`, `Risch.GK.GCInt.{ldx, ldy, fL, lget_ldx, lget_ldy}`. P7's
`ldP`/`remP` and their value lemmas are not in the run's closure and are not ported. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P7

open Polynomial CompPoly Risch Risch.GC Risch.GK.GCInt Risch.AlgC.M4.P6 Matrix

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Definitions -/

/-- Multiplication by `b` on `powB`: column `j` holds the coordinates of `b·yʲ`. -/
def mulMatP (C : Curve K) (b : List (Poly K)) : Matrix (Fin C.n) (Fin C.n) (Poly K) :=
  fun i j => lget (cmul (mcPowP C) C.n b (Risch.AlgC.M2.monoUK C.n j 0)) i

/-- `adj(M_b)·e₀`: the numerator of `1/b` (`b·w = det M_b`). -/
def invNumP (C : Curve K) (b : List (Poly K)) : List (Poly K) :=
  (List.range C.n).map fun i => if h : i < C.n ∧ 0 < C.n then (mulMatP C b).adjugate ⟨i, h.1⟩ ⟨0, h.2⟩ else 0

/-- `det M_b`: the denominator of `1/b`. -/
def invDenP (C : Curve K) (b : List (Poly K)) : Poly K := (mulMatP C b).det

/-- `F_y` in coordinates. -/
def fyP (C : Curve K) : List (Poly K) := ldy (fL C)

/-- `F_x` in coordinates. -/
def fxP (C : Curve K) : List (Poly K) := ldx (fL C)

/-- `y′ = yDerNumP / det M_{F_y}`: `−F_x·adj(M_{F_y})e₀`. -/
def yDerNumP (C : Curve K) : List (Poly K) := (cmul (mcPowP C) C.n (fxP C) (invNumP C (fyP C))).map Neg.neg

/-! ## In the function field -/

section FF

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_monoUK (j : ℕ) (hj : j < C.n) :
    Risch.GC.K.vecL (powBK C.n) C (Risch.AlgC.M2.monoUK C.n j 0) = yF C ^ j := by
  rw [Risch.GC.K.vecL_powB]
  rw [Finset.sum_eq_single j (fun k hk hkj => ?_) (fun h => absurd (Finset.mem_range.2 hj) h)]
  · simp [Risch.AlgC.M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range hj, CPolynomial.toPoly_one]
  · have hk' := Finset.mem_range.1 hk
    simp [Risch.AlgC.M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk', hkj, CPolynomial.toPoly_zero]

/-- `b · Σⱼ vⱼ yʲ = Σᵢ (M_b v)ᵢ yⁱ`. -/
lemma vecL_mul_coords (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (b : List (Poly K))
    (v : Fin C.n → Polynomial K) :
    Risch.GC.K.vecL (powBK C.n) C b * ∑ j : Fin C.n, ιA (v j) * yF C ^ (j : ℕ) =
      ∑ i : Fin C.n, ιA (∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) * v j) * yF C ^ (i : ℕ) := by
  have hcol : ∀ j : Fin C.n, Risch.GC.K.vecL (powBK C.n) C b * yF C ^ (j : ℕ) =
      ∑ i : Fin C.n, ιA (CPolynomial.toPoly (mulMatP C b i j)) * yF C ^ (i : ℕ) := fun j => by
    rw [← vecL_monoUK j j.2, ← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB,
      ← Fin.sum_univ_eq_sum_range (fun i => ιA (CPolynomial.toPoly (lget (cmul (mcPowP C) C.n b
        (Risch.AlgC.M2.monoUK C.n j 0)) i)) * yF C ^ i)]
    rfl
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (Risch.GC.K.vecL (powBK C.n) C b), hcol, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]; ring

/-- **`b · (adj(M_b)·e₀) = det M_b`.** -/
lemma vecL_mul_invNum (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (hn : 0 < C.n) (b : List (Poly K)) :
    Risch.GC.K.vecL (powBK C.n) C b * Risch.GC.K.vecL (powBK C.n) C (invNumP C b) =
      ιA (CPolynomial.toPoly (invDenP C b)) := by
  have hw : Risch.GC.K.vecL (powBK C.n) C (invNumP C b) = ∑ j : Fin C.n,
      ιA (CPolynomial.toPoly ((mulMatP C b).adjugate j ⟨0, hn⟩)) * yF C ^ (j : ℕ) := by
    rw [Risch.GC.K.vecL_powB, ← Fin.sum_univ_eq_sum_range (fun i => ιA (CPolynomial.toPoly
      (lget (invNumP C b) i)) * yF C ^ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [invNumP, lget, List.getD_eq_getElem?_getD, List.getElem?_range j.2, j.2, hn]
  rw [hw, vecL_mul_coords hmax]
  have hrow : ∀ i : Fin C.n, ∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) *
      CPolynomial.toPoly ((mulMatP C b).adjugate j ⟨0, hn⟩) =
      CPolynomial.toPoly (if i = ⟨0, hn⟩ then invDenP C b else 0) := fun i => by
    have h := congrArg CPolynomial.ringEquiv (congrFun (congrFun (Matrix.mul_adjugate (mulMatP C b)) i) ⟨0, hn⟩)
    rw [Matrix.mul_apply, map_sum] at h
    simp only [map_mul, CPolynomial.ringEquiv_apply] at h
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [invDenP]
  simp_rw [hrow]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi => by rw [if_neg hi, CPolynomial.toPoly_zero, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_mk, pow_zero, mul_one]

/-- **`det M_b ≠ 0` for `b ≠ 0`.** -/
lemma invDen_ne (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (b : List (Poly K))
    (hb : Risch.GC.K.vecL (powBK C.n) C b ≠ 0) : invDenP C b ≠ 0 := by
  classical
  intro h0
  set M' : Matrix (Fin C.n) (Fin C.n) (Polynomial K) :=
    (CPolynomial.ringEquiv : Poly K ≃+* Polynomial K).toRingHom.mapMatrix (mulMatP C b) with hM'
  have hdet : M'.det = 0 := by
    rw [hM', ← RingHom.map_det]; unfold invDenP at h0; rw [h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hsum := vecL_mul_coords hmax b v
  have hz : ∀ i : Fin C.n, ∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) * v j = 0 := fun i => by
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, hM'] using this
  simp_rw [hz, map_zero, zero_mul, Finset.sum_const_zero] at hsum
  have hv' : ∑ j : Fin C.n, ιA (v j) * yF C ^ (j : ℕ) = 0 := (mul_eq_zero.1 hsum).resolve_left hb
  apply hv0
  funext j
  have := coords_uniqueP hmax (fun k => if h : k < C.n then v ⟨k, h⟩ else 0) (fun _ => 0) (by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ιA (if h : k < C.n then v ⟨k, h⟩ else 0) * yF C ^ k)]
    simp only [Fin.is_lt, dif_pos, Fin.eta, map_zero, zero_mul, Finset.sum_const_zero]
    exact hv') j j.2
  simpa [j.2] using this

lemma vecL_neg (u : List (Poly K)) :
    Risch.GC.K.vecL (powBK C.n) C (u.map Neg.neg) = -Risch.GC.K.vecL (powBK C.n) C u := by
  rw [Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := List.getD_map u 0 (n := k) Neg.neg
  rw [neg_zero] at h
  rw [show lget (u.map Neg.neg) k = -lget u k from h, CPolynomial.toPoly_neg, map_neg, neg_mul]

lemma yval_eq_vecL (hn : 1 ≤ C.n) (u : List (Poly K)) (hu : ∀ i, C.n ≤ i → lget u i = 0) :
    Risch.GC.K.yval C u = Risch.GC.K.vecL (powBK C.n) C u := by
  rw [Risch.GC.K.vecL_powB, Risch.GC.K.yval, Polynomial.eval₂_eq_sum_range' _ (n := C.n)]
  · exact Finset.sum_congr rfl fun k _ => by rw [Risch.GC.K.coeff_toPolyY]
  · by_cases h0 : Risch.GC.K.toPolyY u = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rw [Risch.GC.K.coeff_toPolyY, hu m (by exact_mod_cast hm), CPolynomial.toPoly_zero]

lemma lget_ldx_ge (u : List (Poly K)) (i : ℕ) (hu : u.length ≤ i) : lget (ldx u) i = 0 := by
  rw [lget_ldx, Risch.GC.K.lget_eq_zero hu]; exact CPolynomial.derivative_zero

lemma lget_ldy_ge (u : List (Poly K)) (i : ℕ) (hu : u.length ≤ i + 1) : lget (ldy u) i = 0 := by
  rw [lget_ldy, Risch.GC.K.lget_eq_zero hu, mul_zero]

lemma length_fL (hv : C.low.length = C.n) : (fL C).length = C.n + 1 := by simp [fL, hv]

lemma lget_fL_n (hv : C.low.length = C.n) : lget (fL C) C.n = 1 := by
  simp [fL, lget, List.getD_eq_getElem?_getD, List.getElem?_append_right, hv]

end FF

lemma pq_mul_ne {a b : Poly K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h' := congrArg CPolynomial.toPoly h
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h'
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact ha (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  · exact hb (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

end Risch.GK.M4.P7
