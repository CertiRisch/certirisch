import Risch.AlgC.M2.RB.RemTail
import Risch.AlgC.M1.RunNE
import Risch.AlgC.M1.RunM1Total
import Risch.AlgC.M1.ResZeroIff
import Risch.Run.RischSound
import Risch.Monomial.ElemExtend

/-!
# ADR 0058 part B, B5 (for M2-S1): the remainder tail's `notElementary` answers

`remTail_notElem`: if `solveRest2` on the remainder `J' = remIn J (bReduce (remBlocks J bs))` answers
`notElementary` and `J'` is residue-free, the input has no elementary integral: `gcert` is inconsistent
on `J'` (`solveRest2_notElem_incons`), so `J'` has none (M1's `notElem_upper`, through `resZero_iff`), and
the input differs from `J'` by `Σ blockVal` (log derivatives with constant coefficients) and `v₀′`
(M2-S18, M2-S15).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `solveRest2`'s `notElementary` comes from an inconsistent `y^{≥1}` system. -/
lemma solveRest2_notElem_incons {inp J : AlgInput} {extra : List (PQ × List (PQ × AElt))}
    (h : solveRest2 inp J extra = .notElementary) : ∃ lam, (gcertOf J).lin = .incons lam := by
  unfold solveRest2 at h
  split at h
  · unfold solveRest at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i lam hl
        exact ⟨lam, hl⟩
  · split at h
    · cases h
    · rename_i lam hl
      exact ⟨lam, hl⟩

/-- Subtracting one block's value keeps elementary integrability (constant coefficients). -/
lemma hasElem_sub_blockVal {J : AlgInput} (R : AlgReal J Ck L) (X : L) (b : PQ × List (PQ × AElt)) :
    HasElementaryIntegralAnyConstants L (X - blockVal R b) ↔ HasElementaryIntegralAnyConstants L X := by
  classical
  unfold blockVal
  induction (rootsZ Ck b.1) using Finset.induction_on generalizing X with
  | empty => simp
  | insert ρ s hρ ih =>
    rw [Finset.sum_insert hρ, ← sub_sub, ih]
    have := Risch.Run.hasElemAny_sub_list X
      (b.2.map fun cu => (algebraMap Ck L (cval ρ cu.1), R.eval ρ cu.2))
      (fun p hp => by obtain ⟨cu, -, rfl⟩ := List.mem_map.1 hp; exact R.const _)
    rw [List.map_map] at this
    convert this using 3
    refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
    simp only [Function.comp_apply, Differential.logDeriv, mul_div_assoc]

lemma hasElem_sub_blocks {J : AlgInput} (R : AlgReal J Ck L) (X : L) (bs : List (PQ × List (PQ × AElt))) :
    HasElementaryIntegralAnyConstants L (X - (bs.map (blockVal R)).sum) ↔
      HasElementaryIntegralAnyConstants L X :=
  Risch.Run.hasElemAny_sub_listSum X bs _ fun b _ Y => hasElem_sub_blockVal R Y b

/-- **The remainder tail's `notElementary` answers hold** (given that the remainder is residue-free). -/
theorem remTail_notElem {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt))) (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hrf : ResidueFree (remIn (red inp) (bReduce (remBlocks (red inp) bs))))
    (h : solveRest2 inp (remIn (red inp) (bReduce (remBlocks (red inp) bs)))
      ((ratPart2 (red inp)).2 ++ bs) = .notElementary) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  set R' := R.toRed
  have hb' : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R'.kx ρ cu.2.den ≠ 0 ∧ R'.eval ρ cu.2 ≠ 0 := hb
  have hed := remBlocks_d_ne hS' hd' bs R' hb'
  obtain ⟨hbd, -⟩ := eVal_bReduce hS' R' (remBlocks (red inp) bs) hed
  obtain ⟨lam, hl⟩ := solveRest2_notElem_incons h
  have hJS : superM1 (remIn (red inp) (bReduce (remBlocks (red inp) bs))).C = true := hS
  have hz := (resZero_iff _ hJS hbd).2 hrf
  simp only [resZero, Bool.and_eq_true, red_remIn] at hz
  have hlen : (remIn (red inp) (bReduce (remBlocks (red inp) bs))).num.length ≤
      (remIn (red inp) (bReduce (remBlocks (red inp) bs))).C.n := by simp [remIn]
  have hne := notElem_upper hJS hbd hlen hz.2 lam hl (R'.toRem (bReduce (remBlocks (red inp) bs)))
  intro hel
  apply hne
  obtain ⟨-, -, -, hg0⟩ := ratPart2_sound hS' hd' R'
  rw [gVal_remIn_bReduce hS' R' _ hed, gVal_remBlocks hS' hd' (length_red inp) bs R' hb', hg0]
  have e : R'.gVal - (bs.map (blockVal R')).sum -
      ((R'.eval 0 (ratV2 (red inp)))′ + ((ratPart2 (red inp)).2.map (blockVal R')).sum -
        (R'.eval 0 (ratV2 (red inp)))′) =
      R'.gVal - (bs.map (blockVal R')).sum - ((ratPart2 (red inp)).2.map (blockVal R')).sum := by ring
  rw [e, hasElem_sub_blocks, hasElem_sub_blocks, gVal_red hS R]
  exact hel

end Risch.AlgC.M2
