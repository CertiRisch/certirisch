import Risch.GK.C6c5.RatK1
import Risch.GK.C6c.RatKExits

/-!
# ADR 0065 GK group 5: the generalized rational branch at genus ≥ 1 — its exits (run-side facts)

The failure-site decomposition of `ratBranchC1K`, for the proofs of soundness and completeness (which need the
semantic layer over `K`, not yet ported):

* `ratBranchC1K_refused`: a refusal comes only from a missing residue divisor, a failed support re-check, a base point
  failing `baseCheckC`, or a coordinate where `ordAtC` does not answer (the ℚ run's refusal sites; S5 `ordAtC_isSome`
  rules the last out on the run's data);
* `ratBranchC1K_notElementary`: the degree gate fails at a coordinate, or the run gets past the order step and
  `prinOfC` finds no vector for a coordinate's `N·m₁ⱼ`, or the tail answers `notElementary`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
  (hA : AC.checkAccept inp.C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
  (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K')

/-- The coordinate divisors of a shared part. -/
abbrev dsOf (sh : Risch.GK.C4.ResShared K) : List (Fin (ClassCBase.d K) × ℕ × Mults) :=
  coordDivs (K := K) ((List.finRange (ClassCBase.d K)).map (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh)))

/-- **Refusal exit** of `ratBranchC1K`. -/
theorem ratBranchC1K_refused (why : Risch.AlgC.AlgRefuse)
    (h : ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA = .refused why) :
    Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = none ∨
    ∃ sh, Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh ∧
      (∀ gd ∈ dsOf sh, Risch.AlgC.M2.degWK sh.s gd.2.2 = 0) ∧
      (Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs sh.s = false ∨
       Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA
         (Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA) = false ∨
       ∃ hcs : Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs sh.s = true,
       ∃ hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA
         (Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA) = true,
       haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
       haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
       ∃ gd ∈ dsOf sh, Risch.GC.C6c.D5.ordAtC D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s
         (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA _ hbase gd.2.2 = none) := by
  unfold ratBranchC1K at h
  split at h
  · left; assumption
  · rename_i sh hsh
    right
    refine ⟨sh, hsh, ?_⟩
    dsimp only at h
    split_ifs at h with h1 hcs hbase h3 h4
    all_goals first
      | (simp at h; done)
      | exact absurd h (finishC_ne_refused _ _ _ _ _ _)
      | skip
    all_goals refine ⟨fun gd hgd => ?_, ?_⟩
    all_goals first
      | (by_contra hc; exact h1 (List.any_eq_true.2 ⟨gd, hgd, by simpa using hc⟩))
      | skip
    · refine Or.inr (Or.inr ⟨hcs, hbase, ?_⟩)
      by_contra hc
      push Not at hc
      exact h3 (List.all_eq_true.2 fun u hu => by
        obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hu
        exact Option.isSome_iff_ne_none.2 (hc gd hgd))
    · exact Or.inr (Or.inl (by simpa using hbase))
    · exact Or.inl (by simpa using hcs)

/-- **`notElementary` exit** of `ratBranchC1K`: the degree gate fails at a coordinate; or, past the order step
(support re-check, base point, every `ordAtC` answering, `N ≥ 1` their lcm), `prinOfC` finds no vector for some
coordinate's `N·m₁ⱼ` on a lifted support; or the tail answers `notElementary` on some block list. -/
theorem ratBranchC1K_notElementary (h : ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA = .notElementary) :
    ∃ sh, Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh ∧
      ((∃ gd ∈ dsOf sh, Risch.AlgC.M2.degWK sh.s gd.2.2 ≠ 0) ∨
       (Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs sh.s = true ∧
        (∀ gd ∈ dsOf sh, Risch.AlgC.M2.degWK sh.s gd.2.2 = 0) ∧
        ((∃ (N : ℕ) (s' : Risch.GC.K.WSuppK K Unit), ∃ gd ∈ dsOf sh,
            prinOfC inp.C B mc Bi δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) = none) ∨
         ∃ bs, finishC inp B mc δ bs = .notElementary))) := by
  unfold ratBranchC1K at h
  split at h
  · cases h
  · rename_i sh hsh
    refine ⟨sh, hsh, ?_⟩
    dsimp only at h
    split_ifs at h with h1 hcs hbase h3 h4
    all_goals first
      | (simp at h; done)
      | skip
    · left
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 h1
      exact ⟨gd, hgd, by simpa using hne⟩
    all_goals refine Or.inr ⟨hcs, fun gd hgd => ?_, ?_⟩
    all_goals first
      | (by_contra hc; exact h1 (List.any_eq_true.2 ⟨gd, hgd, by simpa using hc⟩))
      | skip
    · exact Or.inr ⟨_, h⟩
    · left
      by_contra hc
      push Not at hc
      exact h4 (List.all_eq_true.2 fun u hu => by
        obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hu
        exact Option.isSome_iff_ne_none.2 (hc _ _ gd hgd))

end Risch.GK.C6c
