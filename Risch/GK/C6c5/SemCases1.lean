import Risch.GK.C6c5.RatK1Exits
import Risch.GK.C6c.SemTors2
import Risch.Algebraic.Generic.AlgC.M1.PrinDefs
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.GC.C6c4.Defs
import Risch.Algebraic.Generic.GC.C6c5.Pair

/-!
# ADR 0065 GK group 5 (over a constant field `K`): `ratBranchC1K`'s answers past the order step

For the soundness and completeness of the genus ≥ 1 generalized rational branch (`Risch/GK/C6c5/RatK1.lean`):

* `liftedC1`, `usC1`, `blockC1`, `tailC1`: the branch's last step as a function of the order `N` (the support lifted
  for `N·m₁ⱼ`, `prinOfC` per coordinate, the block `(z, [(basisⱼ·gⱼ/(m·N), uⱼ/δⱼ)]ⱼ)`, the tail `finishC`);
* **`ratBranchC1K_cases`**: every non-refused answer of `ratBranchC1K` is `notElementary` from the degree gate, or,
  past the support re-check and the base point, `tailC1` at an `N ≥ 1` that every coordinate's `ordAtC` answer divides
  (the lcm, `coord_of_all`);
* `finiteDimensional_of_classCBase`, `isAlgebraic_of_classCBase`: `ClassCBase K` makes `K` finite-dimensional, hence
  algebraic, over `ℚ` (`coordQ` is an injective ℚ-linear map to `ℚ^d`); `torsion_step` needs the latter.

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **`ClassCBase K` makes `K` finite-dimensional over `ℚ`** (`coordQ` is an injective ℚ-linear map `K → ℚ^d`). -/
theorem finiteDimensional_of_classCBase : FiniteDimensional ℚ K := by
  let f : K →ₗ[ℚ] (Fin (ClassCBase.d K) → ℚ) := LinearMap.pi fun j => coordLin j
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact ClassCBase.coordQ_inj a (funext fun j => congrFun ha j)
  exact Module.Finite.of_injective f hf

/-- **`ClassCBase K` makes `K` algebraic over `ℚ`.** -/
theorem isAlgebraic_of_classCBase : Algebra.IsAlgebraic ℚ K := by
  have := finiteDimensional_of_classCBase (K := K)
  exact Algebra.IsAlgebraic.of_finite ℚ K

section Tail

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)

/-- The support lifted for every coordinate's `N·m₁ⱼ`. -/
def liftedC1 (s : Risch.GC.K.WSuppK K Unit) (ds : List (Fin (ClassCBase.d K) × ℕ × Mults)) (N : ℕ) :
    Risch.GC.K.WSuppK K Unit :=
  liftSuppC inp.C s ((ds.map fun gd => precNC inp.C B Bi δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)).foldl max 0)

/-- `prinOfC` per coordinate at `N·m₁ⱼ`. -/
def usC1 (s' : Risch.GC.K.WSuppK K Unit) (ds : List (Fin (ClassCBase.d K) × ℕ × Mults)) (N : ℕ) :
    List (Option (PCert K)) :=
  ds.map fun gd => prinOfC inp.C B mc Bi δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)

/-- The branch's block: `(z, [(basisⱼ·gⱼ/(m·N), uⱼ/δⱼ)]ⱼ)`. -/
def blockC1 (m N : ℕ) (s' : Risch.GC.K.WSuppK K Unit) (ds : List (Fin (ClassCBase.d K) × ℕ × Mults))
    (us : List (Option (PCert K))) : List (Poly K × List (Poly K × AEltK K)) :=
  [(pXK, (ds.zip us).map fun gu =>
    (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / ((m : ℚ) * N)),
      aeltOfB inp.C.n B ⟨(gu.2.getD default).u, piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]

/-- The branch's last step at the order `N`. -/
def tailC1 (m : ℕ) (s : Risch.GC.K.WSuppK K Unit) (ds : List (Fin (ClassCBase.d K) × ℕ × Mults)) (N : ℕ) :
    AlgResult2K K inp :=
  if (usC1 inp B mc Bi δ (liftedC1 inp B Bi δ s ds N) ds N).all Option.isSome then
    finishC inp B mc δ (blockC1 inp B m N (liftedC1 inp B Bi δ s ds N) ds
      (usC1 inp B mc Bi δ (liftedC1 inp B Bi δ s ds N) ds N))
  else .notElementary

end Tail

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
  (hA : AC.checkAccept inp.C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
  (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K')

/-- **The answers of `ratBranchC1K` that are not refusals**: `notElementary` from the degree gate, or, past the degree
gate, the support re-check and the base point, the last step `tailC1` at an `N ≥ 1` that every coordinate's `ordAtC`
answer divides. -/
theorem ratBranchC1K_cases (r : AlgResult2K K inp) (h : ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA = r)
    (hr : ∀ why, r ≠ .refused why) :
    ∃ sh, Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh ∧
      (((∃ gd ∈ dsOf sh, Risch.AlgC.M2.degWK sh.s gd.2.2 ≠ 0) ∧ r = .notElementary) ∨
       ((∀ gd ∈ dsOf sh, Risch.AlgC.M2.degWK sh.s gd.2.2 = 0) ∧
        ∃ hcs : Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs sh.s = true,
        ∃ hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA
          (Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA) = true,
        ∃ N : ℕ, 1 ≤ N ∧
          (haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
           haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
           ∀ gd ∈ dsOf sh, ∃ N₀, Risch.GC.C6c.D5.ordAtC D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s
             (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA _ hbase gd.2.2 = some N₀ ∧ N₀ ∣ N) ∧
          r = tailC1 inp B mc Bi δ (Risch.GK.C4.resDenK sh) sh.s (dsOf sh) N)) := by
  unfold ratBranchC1K at h
  split at h
  · exact absurd h.symm (hr _)
  rename_i sh hsh
  refine ⟨sh, hsh, ?_⟩
  dsimp only at h
  by_cases h1 : (dsOf sh).any (fun gd => Risch.AlgC.M2.degWK sh.s gd.2.2 != 0) = true
  · rw [ite_eq_left h1] at h
    left
    obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 h1
    exact ⟨⟨gd, hgd, by simpa using hne⟩, h.symm⟩
  rw [ite_eq_right h1] at h
  right
  refine ⟨fun gd hgd => ?_, ?_⟩
  · by_contra hc
    exact h1 (List.any_eq_true.2 ⟨gd, hgd, by simpa using hc⟩)
  by_cases hcs : Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs sh.s = true
  swap
  · rw [dite_eq_right hcs] at h; exact absurd h.symm (hr _)
  rw [dite_eq_left hcs] at h
  refine ⟨hcs, ?_⟩
  by_cases hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA
      (Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA) = true
  swap
  · rw [dite_eq_right hbase] at h; exact absurd h.symm (hr _)
  rw [dite_eq_left hbase] at h
  refine ⟨hbase, ?_⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  have : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  set F := fun gd : Fin (ClassCBase.d K) × ℕ × Mults => Risch.GC.C6c.D5.ordAtC D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s
    (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA _ hbase gd.2.2 with hF
  by_cases h3 : ((dsOf sh).map F).all Option.isSome = true
  swap
  · rw [ite_eq_right h3] at h; exact absurd h.symm (hr _)
  rw [ite_eq_left h3] at h
  have hpos : ∀ gd n, F gd = some n → 1 ≤ n := fun gd n hn =>
    (Risch.GC.C6c.D5.ordAtC_spec D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s _ xA yA _ hbase gd.2.2 n hn).1
  refine ⟨((dsOf sh).map F |>.map (·.getD 1)).foldl Nat.lcm 1, ?_, fun gd hgd => ?_, ?_⟩
  · by_cases h0 : dsOf sh = []
    · simp [h0]
    obtain ⟨-, -, -, hN⟩ := Risch.GC.C6c.D5.coord_of_all F (dsOf sh) h3 hpos 0 (List.length_pos_iff.2 h0)
    exact hN
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgd
    obtain ⟨N₀, h₀, hdvd, -⟩ := Risch.GC.C6c.D5.coord_of_all F (dsOf sh) h3 hpos k hk
    exact ⟨N₀, h₀, hdvd⟩
  · rw [← h]
    rfl

end Risch.GK.C6c
