import Risch.AlgC.M2.RB.RemTailNE
import Risch.GK.Defs

/-!
# ADR 0065 GK group 4 (over a field `K`): subtracting log blocks keeps elementary integrability

Ported from `Risch/AlgC/M2/RB/RemTailNE.lean` (ADR 0065 §28.49, route R): `hasElem_sub_blockVal`,
`hasElem_sub_blocks` (the declarations of the file in class C's completeness proof that are specific to `ℚ`), for
D-K0's `blockValK` over `AlgRealK` (roots `rootsZK`, coefficients `cvalK`); same proofs (`Risch.Run.hasElemAny_sub_list`,
`hasElemAny_sub_listSum` are generic). `remTail_notElem` (on `superM1` curves) is not in the run's closure. The ℚ
file is unchanged.
-/

namespace Risch.GK.M2

open Risch Risch.GC Risch.AlgCK CompPoly Polynomial
open scoped Differential

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {K : Type} [Field K] [DecidableEq K]
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L]

/-- Subtracting one block's value keeps elementary integrability (constant coefficients). -/
lemma hasElem_sub_blockVal {J : AlgInputK K} (R : AlgRealK J Ck L) (X : L) (b : Poly K × List (Poly K × AEltK K)) :
    HasElementaryIntegralAnyConstants L (X - blockValK R b) ↔ HasElementaryIntegralAnyConstants L X := by
  classical
  unfold blockValK
  induction (rootsZK Ck b.1) using Finset.induction_on generalizing X with
  | empty => simp
  | insert ρ s hρ ih =>
    rw [Finset.sum_insert hρ, ← sub_sub, ih]
    have := Risch.Run.hasElemAny_sub_list X
      (b.2.map fun cu => (algebraMap Ck L (cvalK ρ cu.1), R.eval ρ cu.2))
      (fun p hp => by obtain ⟨cu, -, rfl⟩ := List.mem_map.1 hp; exact R.const _)
    rw [List.map_map] at this
    convert this using 3
    refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
    simp only [Function.comp_apply, Differential.logDeriv, mul_div_assoc]

lemma hasElem_sub_blocks {J : AlgInputK K} (R : AlgRealK J Ck L) (X : L)
    (bs : List (Poly K × List (Poly K × AEltK K))) :
    HasElementaryIntegralAnyConstants L (X - (bs.map (blockValK R)).sum) ↔
      HasElementaryIntegralAnyConstants L X :=
  Risch.Run.hasElemAny_sub_listSum X bs _ fun b _ Y => hasElem_sub_blockVal R Y b

end Risch.GK.M2
