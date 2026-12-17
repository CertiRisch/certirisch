import Risch.GC.C5c.NonWeierP

/-!
# ADR 0065 C5c-5, S11 (part 1): A's character on `O`, over `ℚ`

`chiA : O →+* ℚ`, `z ↦ Σᵢ zᵢ(x_A)·aᵢ` (C5b's `coordO`, then `checkPtA`'s table identity): `x ↦ x_A`, `wᵢ ↦ aᵢ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

section Char

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : ℚ) (a : List ℚ) (ha : checkPtA C.n mc xA a = true)

/-- A's character on C1's table algebra over `ℚ[x]`. -/
noncomputable def chiTab : TabAlg (tab1 hA) →+* ℚ where
  toFun u := ∑ i, (TabAlg.coord u i).eval xA * a.getD i 0
  map_one' := by
    simp only [TabAlg.coord_one]
    rw [Finset.sum_eq_single (tab1 hA).z (fun b _ hb => by rw [if_neg hb, eval_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, eval_one, one_mul]
    exact (checkPtA_spec xA a ha).1
  map_mul' u v := by
    simp only [TabAlg.coord_mul, eval_finset_sum, eval_mul, Finset.sum_mul]
    have hab : ∀ i j : Fin C.n, ∑ m, ((tab1 hA).T i j m).eval xA * a.getD m 0 = a.getD i 0 * a.getD j 0 := by
      intro i j
      rw [(checkPtA_spec xA a ha).2 i j]
      rfl
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hab i j
    calc ∑ m, (TabAlg.coord u i).eval xA * (TabAlg.coord v j).eval xA * ((tab1 hA).T i j m).eval xA * a.getD m 0
        = (TabAlg.coord u i).eval xA * (TabAlg.coord v j).eval xA *
            ∑ m, ((tab1 hA).T i j m).eval xA * a.getD m 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [this]; ring
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

/-- **A's character on `O`.** -/
noncomputable def chiA : Risch.GC.K.OC C →+* ℚ := (chiTab hA xA a ha).comp (coordO hA)

lemma chiA_algebraMap (q : ℚ[X]) : chiA hA xA a ha (algebraMap ℚ[X] (Risch.GC.K.OC C) q) = q.eval xA := by
  rw [chiA, RingHom.comp_apply, coordO_algebraMap, Algebra.algebraMap_eq_smul_one]
  show ∑ i, (TabAlg.coord (q • (1 : TabAlg (tab1 hA))) i).eval xA * a.getD i 0 = _
  simp only [TabAlg.coord_smul, TabAlg.coord_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (tab1 hA).z (fun b _ hb => by rw [if_neg hb, eval_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [show a.getD ((tab1 hA).z : ℕ) 0 = 1 from (checkPtA_spec xA a ha).1, mul_one]

lemma chiA_elemR (i : Fin C.n) :
    chiA hA xA a ha ⟨B.elemR C i, elemR_mem_OC hA i⟩ = a.getD i 0 := by
  have h : InB C B (B.elemR C i) (fun j => if j = i then 1 else 0) := by
    unfold InB
    rw [Finset.sum_eq_single i (fun b _ hb => by simp only [if_neg hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, one_smul]
  rw [chiA, RingHom.comp_apply, coordO_eq hA h]
  show ∑ j, (TabAlg.coord (TabAlg.ofCoord _ : TabAlg (tab1 hA)) j).eval xA * a.getD j 0 = _
  simp only [TabAlg.coord_ofCoord]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, eval_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, eval_one, one_mul]

end Char

end Risch.GC.C5c
