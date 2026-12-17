import Risch.GC.C6.C5c5.C3FF
import Risch.GC.C6.C5b.C9
import Risch.GC.C6.C5b.BJ

/-!
# ADR 0065 C6-7de (C5c-5 over `K`), S11 (part 1): A's character on `O`, for a `K`-rational `A`

`chiA : O →+* K`, `z ↦ Σᵢ zᵢ(x_A)·aᵢ` (C5b's `coordO`, then `checkPtAK`'s table identity): `x ↦ x_A`, `wᵢ ↦ aᵢ`.
A copy of `Risch.GC.C5c`'s `BranchA` with `ℚ` replaced by `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (TabAlg)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section Char

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K) (ha : checkPtAK C.n mc xA a = true)

/-- A's character on C1's table algebra over `K[x]`. -/
noncomputable def chiTab : TabAlg (tab1 hA) →+* K where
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
noncomputable def chiA : Risch.GC.K.OC C →+* K := (chiTab hA xA a ha).comp (coordO hA)

lemma chiA_algebraMap (q : K[X]) : chiA hA xA a ha (algebraMap K[X] (Risch.GC.K.OC C) q) = q.eval xA := by
  rw [chiA, RingHom.comp_apply, coordO_algebraMap, Algebra.algebraMap_eq_smul_one]
  show ∑ i, (TabAlg.coord (q • (1 : TabAlg (tab1 hA))) i).eval xA * a.getD i 0 = _
  simp only [TabAlg.coord_smul, TabAlg.coord_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (tab1 hA).z (fun b _ hb => by rw [if_neg hb, eval_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [show a.getD ((tab1 hA).z : ℕ) 0 = 1 from (checkPtA_spec xA a ha).1, mul_one]

lemma chiA_elemR (i : Fin C.n) :
    chiA hA xA a ha ⟨B.elemR C i, elemR_mem_OC hA i⟩ = a.getD i 0 := by
  have h : InBK C B (B.elemR C i) (fun j => if j = i then 1 else 0) := by
    unfold InBK
    rw [Finset.sum_eq_single i (fun b _ hb => by simp only [if_neg hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, one_smul]
  rw [chiA, RingHom.comp_apply, coordO_eq hA h]
  show ∑ j, (TabAlg.coord (TabAlg.ofCoord _ : TabAlg (tab1 hA)) j).eval xA * a.getD j 0 = _
  simp only [TabAlg.coord_ofCoord]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, eval_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, eval_one, one_mul]

end Char

end Risch.GC.C5c.OverK
