import Risch.AlgC.M3.PrinKTexts3
import Risch.AlgC.M3.PrinOf3
import Risch.AlgC.M3.PrinDesc3
import Risch.AlgC.M3.ResDivSupp3
import Risch.K0.DivToK
import Risch.GC.Div.G3a
import Risch.GC.Div.G4a

/-!
# ADR 0060 stage S5b1: `prinOf_spec3` (M3-K1-prinOf_spec v2) from `prinOfK_spec3` at `K = ℚ`

Under `checkSuppP3`, `prinOf3 C s mD = prinOfK3 C (toK s) mD` (`prinOf3_eq`): the bodies agree piece by piece
(`clearExp`, `condAll`, `condInf3`, `invOf` against their `K` versions at `toK s`), and the last test
`checkPrinP3` is `checkSuppP3 ∧ checkPrinRest`, the latter being the generic one at `toK s`. `precP3` gives
`precPK3` at `toK s` (`precP3_toK`). So the completeness half is `prinOfK_spec3`'s at `K = ℚ`, `S = irrQZ`,
`C₀ = C` (`baseChange_rat`), through K0's divisor bridges (`wdivFun_eq`, `PrincipalRel_iff`).

`invOf = invOfK` at `ℚ` (§11y): `rfl` and `with_reducible_and_instances rfl` fail (the two bodies' `match`
auxiliaries are distinct constants, and their `Zero`/`OfNat` instances take different paths); splitting both
matches and identifying the `solveF` results at default transparency closes it, with no body changed.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M1

lemma mcPow_eq3 (C : Curve) : mcPow C = M2.mcPowK C := by
  unfold mcPow M2.mcPowK; rw [Risch.K0.G5C.superF_eq]; cases Risch.G5.superF C <;> rfl
lemma superF_eq3 (C : Curve) : Risch.GC.K.superF C = Risch.G5.superF C := rfl
lemma fins_toK3 (s : WSupp) : (Risch.GC.K.WSupp.toK s).fins = s.fins.map Risch.GC.K.FibreW.toK := rfl
lemma inf_toK3 (s : WSupp) : (Risch.GC.K.WSupp.toK s).inf = Risch.GC.K.FibreW.toK s.inf := rfl
lemma places_toK3 (fw : FibreW) : (Risch.GC.K.FibreW.toK fw).places = fw.places.map Risch.GC.K.PlaceW.toK := rfl
lemma pi_toK3 (fw : FibreW) : (Risch.GC.K.FibreW.toK fw).π = fw.π := rfl
lemma clearExp_eq3 (fw : FibreW) (ds : List ℤ) : M2.clearExpK (Risch.GC.K.FibreW.toK fw) ds = clearExp fw ds := by
  unfold clearExp M2.clearExpK
  rw [places_toK3, List.zip_map_left, List.map_map]
  rfl
lemma condAll_eq3 (C : Curve) (s : WSupp) (mD : Mults) (u : List PQ) :
    M2.condAllK C (Risch.GC.K.WSupp.toK s) mD u = condAll C s mD u := by
  simp only [condAll, M2.condAllK, fins_toK3, places_toK3, List.zip_map_left, List.flatMap_map, Prod.map_fst,
    Prod.map_snd, id_eq, clearExp_eq3]
  rfl
lemma condInf3_eq3 (C : Curve) (s : WSupp) (mD : Mults) (dδ : ℕ) (c : ℕ × ℕ) :
    condInfK3 C (Risch.GC.K.WSupp.toK s) mD dδ c = condInf3 C s mD dδ c := by
  simp only [condInf3, condInfK3, inf_toK3, places_toK3, List.zip_map_left, List.flatMap_map, Prod.map_fst,
    Prod.map_snd, id_eq]
  rfl
lemma monoUK_eq3 (n a b : ℕ) : (M2.monoUK n a b : List PQ) = monoU n a b := rfl
lemma combUK_eq3 (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) : M2.combUK n us v = combU n us v := rfl
lemma maxDegK_eq3 (l : List PQ) : M2.maxDegK l = maxDeg l := rfl
lemma invOf_eq3 (C : Curve) (u : List PQ) (δ δ' : PQ) (d : ℤ) : M2.invOfK C u δ δ' d = invOf C u δ δ' d := by
  unfold invOf M2.invOfK
  rw [mcPow_eq3]
  simp only [maxDegK_eq3, monoUK_eq3, combUK_eq3, superF_eq3]
  split <;> rename_i h1 <;> split <;> rename_i h2
  · rfl
  · exact absurd (h1.symm.trans h2) (by simp)
  · exact absurd (h1.symm.trans h2) (by simp)
  · cases (h1.symm.trans h2); rfl
lemma checkPrinP3_eq (C : Curve) (s : WSupp) (mD mE : Mults) (pc : PCert) :
    checkPrinP3 C s mD mE pc = (checkSuppP3 C s && checkPrinRest C (powB C.n) (mcPow C) s mD mE pc) := by
  simp only [checkPrinP3, checkPrinRest, Bool.and_assoc]
lemma zeroOn_eq3 (s : WSupp) : M2.zeroOnK (Risch.GC.K.WSupp.toK s) = Mults.zeroOn s := by
  simp only [M2.zeroOnK, Mults.zeroOn, fins_toK3, inf_toK3, places_toK3, List.map_map, Function.comp_def,
]
/-- **`prinOf3` is `prinOfK3` at `toK s`** under `checkSuppP3`. -/
theorem prinOf3_eq (C : Curve) (s : WSupp) (mD : Mults) (hs : checkSuppP3 C s = true) :
    prinOfK3 C (Risch.GC.K.WSupp.toK s) mD = prinOf3 C s mD := by
  unfold prinOf3 prinOfK3
  simp -zeta only [superF_eq3, fins_toK3, List.map_map, Function.comp_def, pi_toK3, List.zip_map_left, Prod.map_fst,
    Prod.map_snd, id_eq, clearExp_eq3, condAll_eq3, condInf3_eq3, monoUK_eq3, combUK_eq3, invOf_eq3,
    ← mcPow_eq3, zeroOn_eq3, ← Risch.GC.checkPrinRest_toK, checkPrinP3_eq, hs, Bool.true_and]
  dsimp only
  split
  next h1 =>
    split
    next => rfl
    next v h2 => exact absurd (h1.symm.trans h2) (by simp)
  next v h1 =>
    split
    next h2 =>
      split
      next h3 => rfl
      next v' h3 =>
        obtain rfl : v = v' := Option.some.inj (h1.symm.trans h3)
        split
        next => rfl
        next u h4 => exact absurd (h2.symm.trans h4) (by simp)
    next u h2 =>
      split
      next hc =>
        split
        next h3 => exact absurd (h1.symm.trans h3) (by simp)
        next v' h3 =>
          obtain rfl : v = v' := Option.some.inj (h1.symm.trans h3)
          split
          next h4 => exact absurd (h2.symm.trans h4) (by simp)
          next u' h4 =>
            obtain rfl : u = u' := Option.some.inj (h2.symm.trans h4)
            exact (ite_eq_left hc).symm
      next hc =>
        split
        next h3 => exact absurd (h1.symm.trans h3) (by simp)
        next v' h3 =>
          obtain rfl : v = v' := Option.some.inj (h1.symm.trans h3)
          split
          next h4 => exact absurd (h2.symm.trans h4) (by simp)
          next u' h4 =>
            obtain rfl : u = u' := Option.some.inj (h2.symm.trans h4)
            exact (ite_eq_right hc).symm

lemma precP3_toK (C : Curve) (s : WSupp) (mD : Mults) (hp : precP3 C s mD = true) :
    precPK3 C (Risch.GC.K.WSupp.toK s) mD = true := by
  unfold precP3 at hp
  unfold precPK3
  simp -zeta only [superF_eq3, fins_toK3, inf_toK3, List.map_map, Function.comp_def, pi_toK3, List.zip_map_left,
    Prod.map_fst, Prod.map_snd, id_eq, clearExp_eq3, places_toK3, List.all_map] at hp ⊢
  exact hp

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix
open Risch.AlgC.M3
/-- **M3-K1-prinOf_spec v2 (S5).** `prinOf_spec3` on the rebuilt `prinOf3`, with `precP3` for `precP`. -/
theorem prinOf_spec3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : Risch.AlgC.M3.precP3 C s mD = true) :
    (∀ pc, Risch.AlgC.M3.prinOf3 C s mD = some pc →
      Risch.AlgC.M3.checkPrinP3 C s mD (Mults.zeroOn s) pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (Risch.AlgC.M3.prinOf3 C s mD).isSome) := by
  refine ⟨fun pc hpc => prinOf3_sound C s mD pc hpc, ?_⟩
  rintro ⟨E, a, hE, ha⟩
  obtain ⟨f, hf⟩ : ∃ f, G5.superF C = some f := by
    unfold kumSqf at h
    cases hsf : G5.superF C with
    | none => rw [hsf] at h; exact absurd h (by simp)
    | some f => exact ⟨f, rfl⟩
  have hK := (Risch.AlgC.M2.prinOfK_spec3 (Algebra.IsAlgebraic.of_finite ℚ ℚ) Risch.GC.K.irrQZ C C h
    (Risch.AlgC.M3.baseChange_rat C).symm f hf _ _ _ _ _ (Risch.GC.suppFacts_toK C (checkSuppP3_facts hs)) mD
    ((Risch.GC.K.checkMults_toK s mD).trans hm) (precP3_toK C s mD hp)).2
    ⟨E, a, hE.trans (Risch.K0.Wrap.wdivFun_eq C s mD).symm, (Risch.K0.Wrap.PrincipalRel_iff C _ _ _).2 ha⟩
  rwa [prinOf3_eq C s mD hs] at hK
end Risch.AlgC.M1
end
