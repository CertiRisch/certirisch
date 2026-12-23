import Risch.GK.C6c.RatK
import Risch.AlgC.M2.RB.RBFactor

/-!
# ADR 0065 GK group 5: the generalized rational branch at genus 0 — run-side facts

Proved, for the proofs of soundness and completeness (which need the semantic layer over `K`, not yet ported):

* `residueFreeC_ne_refused`: the residue-free tail never refuses;
* `coord_sum` (**the residue of the log part**): at a residue `q` of the shared part, `Σⱼ basisⱼ·(eⱼ/m) = q` for the
  coordinate entries `eⱼ = m·coordQ(q)ⱼ`; `scale_entry`: dividing an entry by its divisor's scale and multiplying the
  coefficient by it changes nothing (`gⱼ/m · eⱼ/gⱼ = eⱼ/m`, `gⱼ ∣ eⱼ`);
* the exits of `ratBranchC0K` (the failure-site decomposition): `ratBranchC0K_refused` (only when there is no
  residue divisor), `ratBranchC0K_notElementary` (a coordinate fails the degree gate, or `prinOfC` finds no vector
  for a coordinate, or the tail answers `notElementary`), `ratBranchC0K_integral` (the answer is the tail's with the
  block appended, every coordinate's certificate from `prinOfC`, which passes G4a's `checkPrinRest`).
-/

set_option autoImplicit false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC prinOfC_check)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
lemma residueFreeC_ne_refused (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ)
    (why : Risch.AlgC.AlgRefuse) : residueFreeC inp B mc δ ≠ .refused why := by
  unfold residueFreeC
  dsimp only
  split <;> simp

variable [ClassCBase K]

lemma finishC_ne_refused (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ)
    (bs : List (Poly K × List (Poly K × AEltK K))) (why : Risch.AlgC.AlgRefuse) : finishC inp B mc δ bs ≠ .refused why := by
  unfold finishC
  split
  · simp
  · simp
  · exact absurd ‹_› (residueFreeC_ne_refused _ _ _ _ _)

/-- **The residue of the log part, by coordinates**: `Σⱼ basisⱼ·(eⱼ/m) = q` with `eⱼ = (coordQ(q)ⱼ·m).num`. -/
theorem coord_sum (sh : Risch.GK.C4.ResShared K) (q : K) (hq : q ∈ sh.qs.flatten ++ sh.qi) :
    ∑ j, ClassCBase.basis j *
      ((((ClassCBase.coordQ q j * (Risch.GK.C4.resDenK sh : ℚ)).num : ℚ) / (Risch.GK.C4.resDenK sh : ℚ) : ℚ) : K) = q := by
  conv_rhs => rw [Risch.GK.C4.coordQ_sum_basis q]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Risch.GK.C4.resCoordK_spec sh q hq j, mul_comm ((Risch.GK.C4.resDenK sh : ℚ)), mul_div_assoc,
    div_self (by have := Risch.GK.C4.resDenK_pos sh; positivity), mul_one, mul_comm]

omit [DecidableEq K] [CharZero K] [ClassCBase K] in
/-- **The scale changes nothing**: for an entry `a` of a divisor `Δ` with scale `g = scaleOf Δ`,
`(g/m)·(a/g) = a/m` (`g ∣ a`, `g ≥ 1`). -/
theorem scale_entry (Δ : Mults) (a : ℤ) (ha : a ∈ Δ.fin.flatten ++ Δ.inf) (m : ℚ) :
    ((Risch.AlgC.M2.scaleOf Δ : ℚ) / m) * (((a / (Risch.AlgC.M2.scaleOf Δ : ℤ) : ℤ)) : ℚ) = (a : ℚ) / m := by
  obtain ⟨k, hk⟩ := Risch.AlgC.M2.scaleOf_dvd Δ a ha
  have hg : (Risch.AlgC.M2.scaleOf Δ : ℤ) ≠ 0 := by exact_mod_cast (Risch.AlgC.M2.scaleOf_pos Δ).ne'
  rw [hk, Int.mul_ediv_cancel_left _ hg]
  push_cast
  ring

/-! ## The exits of `ratBranchC0K` -/

section Exits

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)

/-- The lifted support of the branch. -/
def liftedC0 (s : Risch.GC.K.WSuppK K Unit) (Δs : List Mults) : Risch.GC.K.WSuppK K Unit :=
  liftSuppC inp.C s (((coordDivs (K := K) Δs).map fun gd => precNC inp.C B Bi δ s gd.2.2).foldl max 0)

/-- The block of the branch from its certificates. -/
def blockC0 (m : ℕ) (s' : Risch.GC.K.WSuppK K Unit) (Δs : List Mults) (us : List (Option (PCert K))) :
    List (Poly K × List (Poly K × AEltK K)) :=
  [(pXK, ((coordDivs (K := K) Δs).zip us).map fun gu =>
    (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / (m : ℚ)),
      aeltOfB inp.C.n B ⟨(gu.2.getD default).u, piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]

/-- **Refusal exit:** only when there is no residue divisor (no pair at infinity, or a failed reading). -/
theorem ratBranchC0K_refused (why : Risch.AlgC.AlgRefuse) (h : ratBranchC0K inp B mc Bi δ = .refused why) :
    Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = none := by
  unfold ratBranchC0K at h
  split at h
  · assumption
  · dsimp only at h
    split_ifs at h
    unfold finishC at h
    split at h
    · cases h
    · cases h
    · exact absurd ‹_› (residueFreeC_ne_refused _ _ _ _ _)

/-- **`notElementary` exit:** the degree gate fails at a coordinate, or `prinOfC` finds no vector for a coordinate,
or the tail answers `notElementary`. -/
theorem ratBranchC0K_notElementary (h : ratBranchC0K inp B mc Bi δ = .notElementary) :
    ∃ m s Δs, Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs) ∧
      ((∃ gd ∈ coordDivs (K := K) Δs, Risch.AlgC.M2.degWK s gd.2.2 ≠ 0) ∨
       (∃ gd ∈ coordDivs (K := K) Δs, prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2 = none) ∨
       residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp
         (blockC0 inp B m (liftedC0 inp B Bi δ s Δs) Δs ((coordDivs (K := K) Δs).map fun gd =>
           prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2))))) B mc δ = .notElementary) := by
  unfold ratBranchC0K at h
  split at h
  · cases h
  · rename_i m s Δs hr
    refine ⟨m, s, Δs, hr, ?_⟩
    dsimp only at h
    split_ifs at h with h1 h2
    · left
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 h1
      exact ⟨gd, hgd, by simpa using hne⟩
    · right; right
      unfold finishC at h
      split at h
      · cases h
      · assumption
      · cases h
    · right; left
      obtain ⟨u, hu, hn⟩ : ∃ u ∈ (coordDivs (K := K) Δs).map (fun gd => prinOfC inp.C B mc Bi δ
          (liftedC0 inp B Bi δ s Δs) gd.2.2), ¬ u.isSome = true := by
        by_contra hc; push Not at hc; exact h2 (List.all_eq_true.2 hc)
      obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hu
      exact ⟨gd, hgd, by simpa using hn⟩

/-- **`integral` exit:** the degree gate passes, every coordinate's `prinOfC` answers (each certificate passes
G4a's `checkPrinRest` against the zero divisor, `prinOfC_check`), and the answer is the tail's with the block appended. -/
theorem ratBranchC0K_integral (a : AlgAntider2K K) (h : ratBranchC0K inp B mc Bi δ = .integral a) :
    ∃ m s Δs, Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs) ∧
      (∀ gd ∈ coordDivs (K := K) Δs, Risch.AlgC.M2.degWK s gd.2.2 = 0) ∧
      (∀ gd ∈ coordDivs (K := K) Δs, ∃ pc, prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2 = some pc ∧
        Risch.GC.K.checkPrinRest inp.C B mc (liftedC0 inp B Bi δ s Δs) gd.2.2
          (Risch.AlgC.M2.zeroOnK (liftedC0 inp B Bi δ s Δs)) pc = true) ∧
      ∃ a', residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp
          (blockC0 inp B m (liftedC0 inp B Bi δ s Δs) Δs ((coordDivs (K := K) Δs).map fun gd =>
            prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2))))) B mc δ = .integral a' ∧
        a = ⟨a'.v, a'.blocks ++ blockC0 inp B m (liftedC0 inp B Bi δ s Δs) Δs ((coordDivs (K := K) Δs).map fun gd =>
            prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2)⟩ := by
  unfold ratBranchC0K at h
  split at h
  · cases h
  · rename_i m s Δs hr
    refine ⟨m, s, Δs, hr, ?_⟩
    dsimp only at h
    split_ifs at h with h1 h2
    have hdeg : ∀ gd ∈ coordDivs (K := K) Δs, Risch.AlgC.M2.degWK s gd.2.2 = 0 := fun gd hgd => by
      by_contra hc
      exact h1 (List.any_eq_true.2 ⟨gd, hgd, by simpa using hc⟩)
    refine ⟨hdeg, fun gd hgd => ?_, ?_⟩
    · have hs := List.all_eq_true.1 h2 _ (List.mem_map.2 ⟨gd, hgd, rfl⟩)
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨pc, hpc, prinOfC_check _ _ _ _ _ _ _ pc hpc⟩
    · unfold finishC at h
      split at h
      · rename_i a' ha'
        cases h
        exact ⟨a', ha', rfl⟩
      · cases h
      · cases h

end Exits

end Risch.GK.C6c
