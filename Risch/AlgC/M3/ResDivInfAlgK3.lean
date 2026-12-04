import Risch.AlgC.M3.ResDivInfAlg3
import Risch.AlgC.M3.ResDivNF3Basic

/-!
# ADR 0060 stage S3: the separator element at infinity over `Kᵢ` (for `res_resDivNFU3`)

**Cyclic-specific.** `ResDivInfAlg3` over a field `K` for the base change `C_K = C.baseChange K`: the
elements of `biInf` (base-changed) are `wʲ/t^{aⱼ}`, `phiInf` sends `yᵉ/x^{d'}` to `wᵉ/t^{r'}`, and for
`deg q < g` the element `q(yᵉ/x^{d'})` has coordinates `coordsInf3 q` (mapped).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve} [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- The base-changed `biInf`'s basis elements: `wʲ/t^a` when the `j`-th denominator is `Xᵃ`. -/
lemma biInf_elemK (j : Fin (C.baseChange K).atInf.n) (a : ℕ) (ha : tp (lget (biInf C).den j) = X ^ a) :
    (OrderBasis.bc (K := K) (biInf C)).elem (C.baseChange K).atInf j =
      yF (C.baseChange K).atInf ^ (j : ℕ) * ((xF (C.baseChange K).atInf) ^ a)⁻¹ := by
  have hjn : (j : ℕ) < C.n := j.2
  have hnum : ∀ k, lget (((OrderBasis.bc (K := K) (biInf C)).num.getD j [])) k =
      if (j : ℕ) = k ∧ k < C.n then 1 else 0 := by
    intro k
    simp only [OrderBasis.bc, biInf, powB, lget, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hjn, Option.map_some, Option.getD_some]
    by_cases hk : k < C.n
    · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
      split_ifs <;> simp_all [mapP]
    · simp [hk]
  have hden : tp (lget ((OrderBasis.bc (K := K) (biInf C)).den) j) = X ^ a := by
    simp only [OrderBasis.bc, lget, List.getD_eq_getElem?_getD, List.getElem?_map] at ha ⊢
    cases h : (biInf C).den[(j : ℕ)]? with
    | none => simp only [h, Option.getD_none, CPolynomial.toPoly_zero] at ha; exact absurd ha.symm (pow_ne_zero _ X_ne_zero)
    | some d =>
      simp only [h, Option.getD_some] at ha
      simp only [Option.map_some, Option.getD_some]
      rw [ebc_toPoly_mapP, ha, Polynomial.map_pow, Polynomial.map_X]
  have hsum : (∑ i ∈ Finset.range (C.baseChange K).atInf.n,
      algebraMap (RatFunc K) (FF (C.baseChange K).atInf) (algebraMap (Polynomial K) (RatFunc K)
        (tp (lget ((OrderBasis.bc (K := K) (biInf C)).num.getD j []) i))) * yF (C.baseChange K).atInf ^ i) =
        yF (C.baseChange K).atInf ^ (j : ℕ) := by
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [hnum]; simp [hjn]
    · intro i _ hij
      rw [hnum, if_neg (by omega), CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_range.2 j.2) hj
  rw [OrderBasis.elem, hsum, hden, Risch.GC.K.xF_eq_algebraMap (C := (C.baseChange K).atInf), map_pow, map_pow,
    IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF (C.baseChange K).atInf)]

/-- `phiInf u = wᵉ/t^{r'}` for `u = yᵉ/x^{d'}`, over `K`. -/
lemma phiInf_uK (h : kumSqf C = true) {T : PQ} (hT : superF C = some T) :
    Risch.GC.K.phiInf (C.baseChange K) (yF (C.baseChange K) ^ (infData3 C).e *
      ((xF (C.baseChange K)) ^ (T.natDegree / (infData3 C).g))⁻¹) =
      yF (C.baseChange K).atInf ^ (infData3 C).e * ((xF (C.baseChange K).atInf) ^ (infData3 C).r')⁻¹ := by
  obtain ⟨T', hT', hn2, hd2, hdk, hD⟩ := infData3_facts h
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  obtain ⟨hg1, heg, hrg, he1, -, -, -⟩ := inf3_arith (E := C.infExp) hn2 hdk
  have hgd : Nat.gcd C.n T'.natDegree ∣ T'.natDegree := Nat.gcd_dvd_right _ _
  have hd' : T'.natDegree / Nat.gcd C.n T'.natDegree * Nat.gcd C.n T'.natDegree = T'.natDegree :=
    Nat.div_mul_cancel hgd
  rw [hD]
  simp only
  set g := Nat.gcd C.n T'.natDegree
  set e := C.n / g
  set r' := (C.n * C.infExp - T'.natDegree) / g
  set d' := T'.natDegree / g
  have hE : e * C.infExp = r' + d' := by
    have h1 : (e * C.infExp) * g = (r' + d') * g := by
      rw [add_mul, hrg, hd', mul_right_comm, heg]; omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have hx0 : xF (C.baseChange K).atInf ≠ 0 := Risch.GC.K.xF_ne_zero _
  rw [map_mul, map_pow, map_inv₀, map_pow, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, infExp_baseChange, mul_pow,
    inv_pow, ← pow_mul, mul_comm C.infExp e, hE, pow_add, inv_pow, inv_inv]
  field_simp

/-- **The separator element at infinity over `K`.** -/
lemma vecL_coordsInf3K (h : kumSqf C = true)
    (hmax : Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc (K := K) (biInf C)) (MaxCert.bc (mcInf C)))
    (q : PQ) (hq : q.natDegree < (infData3 C).g) :
    Risch.GC.K.vecL (OrderBasis.bc (K := K) (biInf C)) (C.baseChange K).atInf ((coordsInf3 (infData3 C) q).map mapP) =
      (tp q).eval₂ (algebraMap ℚ (FF (C.baseChange K).atInf))
        (yF (C.baseChange K).atInf ^ (infData3 C).e * ((xF (C.baseChange K).atInf) ^ (infData3 C).r')⁻¹) := by
  obtain ⟨hn2, hDn, he1, heg, -, -, -, -, -, -, -, -, -, hdenT, -, hmul, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have hnC : (C.baseChange K).atInf.n = C.n := rfl
  set u := yF (C.baseChange K).atInf ^ D.e * ((xF (C.baseChange K).atInf) ^ D.r')⁻¹ with hu
  have hterm : ∀ i : Fin (C.baseChange K).atInf.n, tp (lget ((coordsInf3 D q).map (mapP (K := K))) i) •
      (OrderBasis.bc (K := K) (biInf C)).elem (C.baseChange K).atInf i =
      (if (i : ℕ) % D.e = 0 then algebraMap ℚ (FF (C.baseChange K).atInf) ((tp q).coeff ((i : ℕ) / D.e)) *
        u ^ ((i : ℕ) / D.e) else 0) := by
    intro i
    have hi : (i : ℕ) < C.n := i.2
    have hc : lget ((coordsInf3 D q).map (mapP (K := K))) i =
        if (i : ℕ) % D.e = 0 then mapP (pC (q.coeff ((i : ℕ) / D.e))) else mapP 0 := by
      simp only [coordsInf3, lget, List.getD_eq_getElem?_getD, List.getElem?_map, hDn, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      split_ifs <;> rfl
    rw [hc]
    split_ifs with hdiv
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k * D.e :=
        ⟨(i : ℕ) / D.e, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
      rw [biInf_elemK i (k * D.r') (by rw [hdenT i hi, hk, hmul]), ebc_toPoly_mapP, Risch.NumField.toPoly_pC,
        Polynomial.map_C, Algebra.smul_def, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) (FF (C.baseChange K).atInf), hk,
        Nat.mul_div_cancel _ (by omega), CPolynomial.coeff_toPoly, hu, mul_pow, inv_pow, ← pow_mul, ← pow_mul,
        mul_comm D.e k, mul_comm D.r' k]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℚ K (FF (C.baseChange K).atInf)]; rfl
    · rw [show (mapP (K := K) (0 : PQ)) = 0 from map_zero _, CPolynomial.toPoly_zero, zero_smul]
  rw [Risch.GC.K.vecL, Risch.GC.K.bv_eq_elem hmax, Finset.sum_congr rfl fun i _ => hterm i,
    Fin.sum_univ_eq_sum_range (fun i => if i % D.e = 0 then
      algebraMap ℚ (FF (C.baseChange K).atInf) ((tp q).coeff (i / D.e)) * u ^ (i / D.e) else 0) (C.baseChange K).atInf.n,
    show (C.baseChange K).atInf.n = D.g * D.e by rw [hnC, ← hDn, ← heg, mul_comm],
    sum_range_mul_ite D.e D.g he1 (fun k => algebraMap ℚ (FF (C.baseChange K).atInf) ((tp q).coeff k) * u ^ k)]
  rw [eval₂_eq_sum_range' _ (n := D.g) (by rw [← CPolynomial.natDegree_toPoly]; exact hq)]

end Risch.AlgC.M3
