import Risch.GK.C6c5.RBK1
import Risch.GK.C6c.RBKExits

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the exits of the root-block run at genus ≥ 1

The exit decomposition of `rbCoreC1K` / `rbBranchC1K` (as `Risch/GK/C6c/RBKExits.lean` at genus 0) and of the dispatch
`logBranchC1K`: the core refuses only when `psiOf` has no answer or some factor answers `noOrder`; it answers `notElem`
only from a factor's `notPrin`; its blocks are `logBlocksC0K` of the factors' `ok`; the branch refuses only with
`outOfScope` from its core, answers `notElementary` only from a factor or the tail, `integral` only as the tail does.
Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

section Core

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
  (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
  (hd : inp.den ≠ 0)

/-- The factors' outcomes. -/
abbrev outsK1 : List (Risch.GK.M2.RBOut K) :=
  (List.range (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
    (rbAtC1K inp B mc Bi mci δ hA hn hl hd)

lemma any_noOrder_iff1 :
    (outsK1 inp B mc Bi mci δ hA hn hl hd).any Risch.GK.M2.RBOut.isNoOrder = true ↔
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length, rbAtC1K inp B mc Bi mci δ hA hn hl hd i = .noOrder := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hoN⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    refine ⟨i, List.mem_range.1 hi, ?_⟩
    revert hoN
    cases rbAtC1K inp B mc Bi mci δ hA hn hl hd i <;> simp [Risch.GK.M2.RBOut.isNoOrder]
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by rw [h]; rfl⟩

lemma any_notPrin_iff1 :
    (outsK1 inp B mc Bi mci δ hA hn hl hd).any Risch.GK.M2.RBOut.isNotPrin = true ↔
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length, rbAtC1K inp B mc Bi mci δ hA hn hl hd i = .notPrin := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hoN⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    refine ⟨i, List.mem_range.1 hi, ?_⟩
    revert hoN
    cases rbAtC1K inp B mc Bi mci δ hA hn hl hd i <;> simp [Risch.GK.M2.RBOut.isNotPrin]
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by rw [h]; rfl⟩

/-- **The core refuses** only when `psiOf` has no answer or some factor answers `noOrder`. -/
theorem rbCoreC1K_refused (h : rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .refused) :
    Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) = none ∨
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length, rbAtC1K inp B mc Bi mci δ hA hn hl hd i = .noOrder := by
  unfold rbCoreC1K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
  · exact Or.inl rfl
  · rw [hp] at h
    dsimp only at h
    by_cases hno : (outsK1 inp B mc Bi mci δ hA hn hl hd).any Risch.GK.M2.RBOut.isNoOrder = true
    · exact Or.inr ((any_noOrder_iff1 inp B mc Bi mci δ hA hn hl hd).1 hno)
    · rw [if_neg hno] at h
      split_ifs at h

/-- **The core answers `notElem`** only when no factor answers `noOrder` and some factor answers `notPrin`. -/
theorem rbCoreC1K_notElem (h : rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .notElem) :
    ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length, rbAtC1K inp B mc Bi mci δ hA hn hl hd i = .notPrin := by
  unfold rbCoreC1K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hno hnp
    exact (any_notPrin_iff1 inp B mc Bi mci δ hA hn hl hd).1 hnp

/-- **The core's blocks**: `psiOf` answered, no factor is `noOrder` or `notPrin`, and the blocks are
`logBlocksC0K` of the factors' outcomes. -/
theorem rbCoreC1K_blocks (lb : List (Poly K × List (Poly K × AEltK K)))
    (h : rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .blocks lb) :
    ∃ cs, Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs ∧
      (∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
        rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder ∧ rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin) ∧
      lb = logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.mOf) ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.NOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.gsOf) ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.usOf) := by
  unfold rbCoreC1K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hno hnp
    cases h
    refine ⟨cs, rfl, fun i hi => ⟨fun h0 => hno ((any_noOrder_iff1 inp B mc Bi mci δ hA hn hl hd).2 ⟨i, hi, h0⟩),
      fun h0 => hnp ((any_notPrin_iff1 inp B mc Bi mci δ hA hn hl hd).2 ⟨i, hi, h0⟩)⟩, rfl⟩

end Core

section Branch

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
  (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
  (hd : inp.den ≠ 0)

/-- **`rbBranchC1K` refuses** only with `outOfScope`, and only when its core refuses. -/
theorem rbBranchC1K_refused (why : Risch.AlgC.AlgRefuse) (h : rbBranchC1K inp B mc Bi mci δ hA hn hl hd = .refused why) :
    why = .outOfScope ∧ rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .refused := by
  unfold rbBranchC1K at h
  rcases hc : rbCoreC1K inp B mc Bi mci δ hA hn hl hd with _ | _ | lb
  · rw [hc] at h; exact ⟨(AlgResult2K.refused.inj h).symm, rfl⟩
  · rw [hc] at h; cases h
  · rw [hc] at h; exact absurd h (finishC_ne_refused inp B mc δ lb why)

/-- **`rbBranchC1K` answers `notElementary`** only from a factor's `notPrin` or from the tail. -/
theorem rbBranchC1K_notElementary (h : rbBranchC1K inp B mc Bi mci δ hA hn hl hd = .notElementary) :
    rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .notElem ∨
      ∃ lb, rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .blocks lb ∧ finishC inp B mc δ lb = .notElementary := by
  unfold rbBranchC1K at h
  rcases hc : rbCoreC1K inp B mc Bi mci δ hA hn hl hd with _ | _ | lb
  · rw [hc] at h; cases h
  · exact Or.inl rfl
  · rw [hc] at h; exact Or.inr ⟨lb, rfl, h⟩

/-- **`rbBranchC1K` answers `integral`** only as the tail does on the core's blocks. -/
theorem rbBranchC1K_integral (a : AlgAntider2K K) (h : rbBranchC1K inp B mc Bi mci δ hA hn hl hd = .integral a) :
    ∃ lb, rbCoreC1K inp B mc Bi mci δ hA hn hl hd = .blocks lb ∧ finishC inp B mc δ lb = .integral a := by
  unfold rbBranchC1K at h
  rcases hc : rbCoreC1K inp B mc Bi mci δ hA hn hl hd with _ | _ | lb
  · rw [hc] at h; cases h
  · rw [hc] at h; cases h
  · rw [hc] at h; exact ⟨lb, rfl, h⟩

end Branch


/-- **The genus ≥ 1 dispatch refuses** only through the rational branch (`ratBranchC1Ks`) or the root-block branch. -/
theorem logBranchC1K_refused (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (why : Risch.AlgC.AlgRefuse)
    (h : logBranchC1K inp B mc Bi mci δ hA hn hl hd = .refused why) :
    (Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true ∧ ratBranchC1Ks inp B mc Bi mci δ hA hn hl = .refused why) ∨
      rbBranchC1K inp B mc Bi mci δ hA hn hl hd = .refused why := by
  unfold logBranchC1K at h
  split_ifs at h with hz hr
  · exact absurd h (residueFreeC_ne_refused inp B mc δ why)
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr h

end Risch.GK.C6c
