import Risch.AlgC.M3.ResDivSupp3
import Risch.AlgC.M3.FibreInf3Arith

/-!
# ADR 0060 stage S3: the separator element at infinity in `FF C` (for `resDiv_forall3`)

**Cyclic-specific.** With `u = yᵉ/x^{d'}` (`g = gcd(n, d)`, `e = n/g`, `d' = d/g`), `phiInf` sends `u` to
`wᵉ/t^{r'}` (`r' = eE − d'`), the basis element of `biInf` of index `e`; so for `deg q < g` the element
`q(u)` of `FF C` has coordinates `coordsInf3 q` in `biInf` (`phiInf_qu`). M3-D12's separators are
these elements.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- `biInf`'s basis elements: `wʲ/t^a` when `biInf`'s `j`-th denominator is `Xᵃ`. -/
lemma biInf_elem (j : Fin C.atInf.n) (a : ℕ) (ha : tp (lget (biInf C).den j) = X ^ a) :
    (biInf C).elem C.atInf j = yF C.atInf ^ (j : ℕ) * ((xF C.atInf) ^ a)⁻¹ := by
  have hnum : ∀ i, lget ((biInf C).num.getD j []) i = if (j : ℕ) = i ∧ i < C.n then 1 else 0 := by
    intro i
    have hj : (j : ℕ) < C.n := j.2
    simp only [biInf, powB, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    by_cases hi : i < C.n
    · simp [hi]
    · simp [hi]
  have hsum : (∑ i ∈ Finset.range C.atInf.n,
      algebraMap (RatFunc ℚ) (FF C.atInf) (algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (tp (lget ((biInf C).num.getD j []) i))) * yF C.atInf ^ i) = yF C.atInf ^ (j : ℕ) := by
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [hnum]; simp [show (j : ℕ) < C.n from j.2]
    · intro i _ hij
      rw [hnum, if_neg (by omega), CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_range.2 j.2) hj
  rw [OrderBasis.elem, hsum, ha, xF_eq_algebraMap (C := C.atInf), map_pow, map_pow,
    IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf)]

/-- `phiInf u = wᵉ/t^{r'}` for `u = yᵉ/x^{d'}`. -/
lemma phiInf_u (h : kumSqf C = true) {T : PQ} (hT : superF C = some T) :
    phiInf C (yF C ^ (infData3 C).e * ((xF C) ^ (T.natDegree / (infData3 C).g))⁻¹) =
      yF C.atInf ^ (infData3 C).e * ((xF C.atInf) ^ (infData3 C).r')⁻¹ := by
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
  have hx0 : xF C.atInf ≠ 0 := by
    rw [xF_eq_algebraMap (C := C.atInf)]; intro h0
    exact X_ne_zero (algebraMap_injective C.atInf (h0.trans (map_zero _).symm))
  rw [map_mul, map_pow, map_inv₀, map_pow, phiInf_yF, phiInf_xF, mul_pow, inv_pow, ← pow_mul,
    mul_comm C.infExp e, hE, pow_add, inv_pow, inv_inv]
  field_simp

/-- **The separator element at infinity:** for `deg q < g`, `q(wᵉ/t^{r'})` has coordinates
`coordsInf3 q` in `biInf`. -/
lemma vecL_coordsInf3 (h : kumSqf C = true) (hmax : BasisFacts C.atInf (biInf C) (mcInf C)) (q : PQ)
    (hq : q.natDegree < (infData3 C).g) :
    vecL (biInf C) C.atInf (coordsInf3 (infData3 C) q) =
      (tp q).eval₂ (algebraMap ℚ (FF C.atInf)) (yF C.atInf ^ (infData3 C).e * ((xF C.atInf) ^ (infData3 C).r')⁻¹) := by
  obtain ⟨hn2, hDn, he1, heg, -, -, -, -, -, -, -, -, -, hdenT, -, hmul, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have hnC : C.atInf.n = C.n := rfl
  set u := yF C.atInf ^ D.e * ((xF C.atInf) ^ D.r')⁻¹ with hu
  have hterm : ∀ i : Fin C.atInf.n, tp (lget (coordsInf3 D q) i) • (biInf C).elem C.atInf i =
      (if (i : ℕ) % D.e = 0 then algebraMap ℚ (FF C.atInf) ((tp q).coeff ((i : ℕ) / D.e)) * u ^ ((i : ℕ) / D.e)
        else 0) := by
    intro i
    have hi : (i : ℕ) < C.n := i.2
    have hc : lget (coordsInf3 D q) i = if (i : ℕ) % D.e = 0 then pC (q.coeff ((i : ℕ) / D.e)) else 0 := by
      simp [coordsInf3, lget, List.getD_eq_getElem?_getD, hDn, hi]
    rw [hc]
    split_ifs with hdiv
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k * D.e :=
        ⟨(i : ℕ) / D.e, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
      rw [biInf_elem i (k * D.r') (by rw [hdenT i hi, hk, hmul]), Risch.NumField.toPoly_pC,
        Algebra.smul_def, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (FF C.atInf), hk,
        Nat.mul_div_cancel _ (by omega), CPolynomial.coeff_toPoly, hu, mul_pow, inv_pow, ← pow_mul, ← pow_mul,
        mul_comm D.e k, mul_comm D.r' k]
    · rw [CPolynomial.toPoly_zero, zero_smul]
  rw [vecL, bv_eq_elem hmax, Finset.sum_congr rfl fun i _ => hterm i,
    Fin.sum_univ_eq_sum_range (fun i => if i % D.e = 0 then
      algebraMap ℚ (FF C.atInf) ((tp q).coeff (i / D.e)) * u ^ (i / D.e) else 0) C.atInf.n,
    show C.atInf.n = D.g * D.e by rw [hnC, ← hDn, ← heg, mul_comm],
    sum_range_mul_ite D.e D.g he1 (fun k => algebraMap ℚ (FF C.atInf) ((tp q).coeff k) * u ^ k)]
  rw [eval₂_eq_sum_range' _ (n := D.g) (by rw [← CPolynomial.natDegree_toPoly]; exact hq)]

end Risch.AlgC.M3
