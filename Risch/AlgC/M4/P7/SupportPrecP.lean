import Risch.AlgC.M4.P7.RunSpecP
import Risch.AlgC.M1.Transfer

/-!
# ADR 0062 P7: `supportP`'s divisor does not depend on the precision (internal)

At two precisions, `supportP`'s fibres have the same `π` and `sep`, and only the places' series differ. So C0-S1
(`rep_placeIs_of`) says they list the same places in the same order, and `wdivFun` and `checkMults` agree (as
milestone 1's `wdivFun_fibreOfN`). `ratBranchP` searches on `supportP … 0` and certifies on `supportP` at `precNP`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P6

variable {W : Type} [Inhabited W]

open Classical in
/-- Re-witnessed fibres give the same `wdivFun` terms. -/
lemma rep_zip_eq {S : IrrCertSystem ℚ W} {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] (B : OrderBasis ℚ)
    (mc : MaxCert ℚ) (hB : Risch.GC.K.BasisFacts D B mc) (fw₁ fw₂ : FibreWK ℚ W)
    (hrep : fw₂ = repFibre fw₁ (some fw₂.places)) (h₁ : checkFibreK S D B fw₁ = true)
    (h₂ : checkFibreK S D B fw₂ = true) (ms : List ℤ) (P : Ideal (Risch.GC.K.OC D)) :
    fw₂.places.length = fw₁.places.length ∧
    ((fw₂.places.zip ms).map fun wk => if Risch.GC.K.PlaceIs D wk.1 P then wk.2 else 0) =
      ((fw₁.places.zip ms).map fun wk => if Risch.GC.K.PlaceIs D wk.1 P then wk.2 else 0) := by
  have h₂' : checkFibreK S D B (repFibre fw₁ (some fw₂.places)) = true := hrep ▸ h₂
  obtain ⟨hlen, hiff⟩ := rep_placeIs_of B mc hB fw₁ fw₂.places h₁ h₂'
  refine ⟨hlen, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip]
    have hi : i < fw₂.places.length := by simp at h1; omega
    have := hiff ⟨i, hi⟩ P
    simp only [List.get_eq_getElem, Fin.coe_cast] at this
    rw [if_congr this rfl rfl]

lemma fibreP_rep (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N₁ N₂ : ℕ) :
    fibreP F S C π N₂ = repFibre (fibreP F S C π N₁) (some (fibreP F S C π N₂).places) := by
  unfold fibreP fibreQP fibreNFP
  split_ifs <;> rfl

lemma fibreQP_rep (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N₁ N₂ : ℕ) :
    fibreQP S C π N₂ = repFibre (fibreQP S C π N₁) (some (fibreQP S C π N₂).places) := rfl

open Classical in
/-- **`supportP`'s divisor and multiplicity check do not depend on the precision.** -/
theorem supportP_prec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassPShape inp.C) (hsq : (topF inp.C.n inp.C.toPoly).Separable)
    (hsm : SmoothProjP inp.C.n (inp.C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) (N₁ N₂ : ℕ)
    (m : Mults) :
    wdivFun inp.C (supportP F S inp N₂) m = wdivFun inp.C (supportP F S inp N₁) m ∧
      checkMults (supportP F S inp N₂) m = checkMults (supportP F S inp N₁) m := by
  have hF₁ := suppFacts_supportP F S inp hC hsq hsm N₁
  have hF₂ := suppFacts_supportP F S inp hC hsq hsm N₂
  -- the finite fibres, pairwise
  have hfin : ∀ πe ∈ factorQ (P3.hermP inp.C (P4.gP inp)).r.d, ∀ (ms : List ℤ) (P : Ideal (Risch.GC.K.OC inp.C)),
      (fibreP F S inp.C πe.1 N₂).places.length = (fibreP F S inp.C πe.1 N₁).places.length ∧
      (((fibreP F S inp.C πe.1 N₂).places.zip ms).map fun wk => if Risch.GC.K.PlaceIs inp.C wk.1 P then wk.2 else 0) =
        (((fibreP F S inp.C πe.1 N₁).places.zip ms).map fun wk => if Risch.GC.K.PlaceIs inp.C wk.1 P then wk.2 else 0) :=
    fun πe hπe ms P => rep_zip_eq _ _ hF₁.fin _ _ (fibreP_rep F S inp.C πe.1 N₁ N₂)
      (hF₁.fibs _ (List.mem_map.2 ⟨πe, hπe, rfl⟩)) (hF₂.fibs _ (List.mem_map.2 ⟨πe, hπe, rfl⟩)) ms P
  have hinf : ∀ (ms : List ℤ) (P : Ideal (Risch.GC.K.OC inp.C.atInf)),
      (fibreQP S inp.C.atInf pX N₂).places.length = (fibreQP S inp.C.atInf pX N₁).places.length ∧
      (((fibreQP S inp.C.atInf pX N₂).places.zip ms).map fun wk => if Risch.GC.K.PlaceIs inp.C.atInf wk.1 P then wk.2 else 0) =
        (((fibreQP S inp.C.atInf pX N₁).places.zip ms).map fun wk =>
          if Risch.GC.K.PlaceIs inp.C.atInf wk.1 P then wk.2 else 0) :=
    fun ms P => rep_zip_eq _ _ hF₁.inf _ _ (fibreQP_rep S inp.C.atInf pX N₁ N₂) hF₁.fibInf hF₂.fibInf ms P
  refine ⟨?_, ?_⟩
  · funext P
    cases P with
    | inl v =>
      simp only [Risch.GC.K.wdivFun, supportP]
      rw [M1.zip_map_left', M1.zip_map_left', List.flatMap_map, List.flatMap_map, List.map_flatMap,
        List.map_flatMap]
      congr 1
      exact List.flatMap_congr fun p hp => (hfin p.1 (List.of_mem_zip hp).1 p.2 v.asIdeal).2
    | inr w =>
      simp only [Risch.GC.K.wdivFun, supportP]
      rw [(hinf m.inf w.1.asIdeal).2]
  · unfold Risch.GC.K.checkMults supportP
    simp only [List.length_map]
    rw [M1.zip_map_left', M1.zip_map_left', List.all_map, List.all_map, (hinf [] ⊥).1]
    have hall : ((factorQ (P3.hermP inp.C (P4.gP inp)).r.d).zip m.fin).all
          ((fun fm : FibreWK ℚ W × List ℤ => fm.2.length == fm.1.places.length) ∘
            fun p => (fibreP F S inp.C p.1.1 N₂, p.2)) =
        ((factorQ (P3.hermP inp.C (P4.gP inp)).r.d).zip m.fin).all
          ((fun fm : FibreWK ℚ W × List ℤ => fm.2.length == fm.1.places.length) ∘
            fun p => (fibreP F S inp.C p.1.1 N₁, p.2)) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro hh p hp
        have := hh p hp
        simp only [Function.comp_apply, (hfin p.1 (List.of_mem_zip hp).1 [] ⊥).1] at this ⊢
        exact this
      · intro hh p hp
        have := hh p hp
        simp only [Function.comp_apply, (hfin p.1 (List.of_mem_zip hp).1 [] ⊥).1] at this ⊢
        exact this
    rw [hall]
