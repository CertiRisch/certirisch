import Risch.AlgC.M2.RB.Solve2Sound
import Risch.AlgC.M2.RB.RemBlocks
import Risch.AlgC.M2.RB.RemReduce

/-!
# ADR 0058 part B, B5 (for M2-S1): the remainder tail's `integral` answers

Both residue paths end with `solveRest2 inp (remIn J (bReduce (remBlocks J bs))) ((ratPart2 J).2 ++ bs)`
(`J = red inp`): R-B with `bs = logBlocks …`, the rational-residue path's `ratTail2` with one block.
`remTail_holds`: when the blocks `bs` are monic irreducible and meet the block conditions, such an
`integral` answer holds (M2-S18, M2-S15, `solveRest2_holds`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `remBlocks`' denominator is nonzero (M2-S18's start and fold). -/
lemma remBlocks_d_ne {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt))) (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (remBlocks J bs).d ≠ 0 := by
  obtain ⟨T, hT, -⟩ := infData_facts hS
  rw [remBlocks]
  simp only [hT, Option.getD_some]
  rw [← List.foldl_flatMap]
  set terms : PQ × List (PQ × AElt) → List (BElt × ℚ) := fun b =>
    (factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu with hterms
  have hts : ∀ t ∈ bs.flatMap terms, t.1.d ≠ 0 := fun t ht => by
    obtain ⟨b, hb', ht⟩ := List.mem_flatMap.1 ht
    exact (block_terms hS hT R b (hb b hb')).1 t ht
  obtain ⟨hq0, -⟩ := ratLd2_val hS hd R
  have hq0' : (ratLd2 J).2 ≠ 0 := fun h => hq0 (by rw [h]; simp [AlgReal.vx, CPolynomial.toPoly_zero])
  have hgd : (gFull J).d ≠ 0 := hd
  have hstart : (bsub J.C.n (gFull J) (ratB J.C.n (ratLd2 J)) 1).d ≠ 0 := pq_mul_ne hgd hq0'
  exact (eVal_foldl_bsub hS R (bs.flatMap terms) hts _ hstart).1

/-- **The remainder tail's `integral` answers hold.** -/
theorem remTail_holds {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt)))
    (hmi : ∀ b ∈ bs, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1))
    (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (a : AlgAntider2)
    (h : solveRest2 inp (remIn (red inp) (bReduce (remBlocks (red inp) bs)))
      ((ratPart2 (red inp)).2 ++ bs) = .integral a) :
    (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  set R' := R.toRed
  have hb' : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R'.kx ρ cu.2.den ≠ 0 ∧ R'.eval ρ cu.2 ≠ 0 :=
    hb
  have hed := remBlocks_d_ne hS' hd' bs R' hb'
  obtain ⟨hbd, -⟩ := eVal_bReduce hS' R' (remBlocks (red inp) bs) hed
  obtain ⟨hden, l, hl, hlmi, hlbc, hval⟩ := solveRest2_holds (inp := inp)
    (J := remIn (red inp) (bReduce (remBlocks (red inp) bs))) hS hbd _ a h
    (R'.toRem (bReduce (remBlocks (red inp) bs)))
  obtain ⟨hrmi, -, hrbc, hg0⟩ := ratPart2_sound hS' hd' R'
  have hrem := gVal_remBlocks hS' hd' (length_red inp) bs R' hb'
  have hredu := gVal_remIn_bReduce hS' R' (remBlocks (red inp) bs) hed
  have hgr := gVal_red hS R
  refine ⟨fun b hb0 => ?_, hden, fun b hb0 => ?_, ?_⟩
  · rw [hl] at hb0
    rcases List.mem_append.1 hb0 with h1 | h1
    · exact hlmi b h1
    rcases List.mem_append.1 h1 with h2 | h2
    · exact hrmi b h2
    · exact hmi b h2
  · rw [hl] at hb0
    rcases List.mem_append.1 hb0 with h1 | h1
    · exact hlbc b h1
    rcases List.mem_append.1 h1 with h2 | h2
    · exact hrbc b h2
    · exact hb b h2
  · rw [hl, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have e1 : (R'.toRem (bReduce (remBlocks (red inp) bs))).gVal =
        R'.gVal - (bs.map (blockVal R')).sum - (g0Val R' - (R'.eval 0 (ratV2 (red inp)))′) := by
      rw [hredu, hrem]
    rw [e1] at hval
    have e2 : (R'.toRem (bReduce (remBlocks (red inp) bs))).eval 0 a.v = R'.eval 0 a.v := rfl
    have e3 : l.map (blockVal (R'.toRem (bReduce (remBlocks (red inp) bs)))) = l.map (blockVal R') := rfl
    rw [e2, e3] at hval
    rw [← hgr]
    show R'.gVal = (R'.eval 0 a.v)′ + ((l.map (blockVal R')).sum +
      (((ratPart2 (red inp)).2.map (blockVal R')).sum + (bs.map (blockVal R')).sum))
    linear_combination hval + hg0

end Risch.AlgC.M2
