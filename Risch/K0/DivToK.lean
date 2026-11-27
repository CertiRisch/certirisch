import Risch.K0.CompatK
import Risch.GC.K.G4c
import Risch.GC.K.PrinComplete
import Risch.GC.Div.Defs

/-!
# Debt 21: the bridges between ℚ's divisor notions and the generic ones at `K = ℚ`

`phiInf`, `Place.val`, `LSpace`, `PrincipalRel`, `IsReducedAlong`, `PlaceIs`, `wdivFun`, `aElem`,
`basisL` (ℚ's, `Risch/GC/Div/Defs.lean`) against `Risch.GC.K`'s at `K = ℚ`, `S = irrQZ`, and the
transfer lemmas for expansions and the valuation bridge. Moved verbatim from `Risch/K0/Wrappers.lean`
(debt 21 S2, 2026-11-27), below the ℚ divisor proofs, which are proved from the generic ones through
these. They stay in `Risch.K0.Wrap`, so `Test/K0WrapperDeps.lean` checks them as before.
-/

namespace Risch.K0.Wrap

open Risch.GC CompPoly IsDedekindDomain

section S

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- Transfer of an expansion along `PlaceW.toK`. -/
lemma exp_transfer {w' : Risch.GC.K.PlaceWK ℚ (IrrCert × Option NumField.ZCert)}
    {w : PlaceW} (hw : w' = Risch.GC.K.PlaceW.toK w) {Q : Ideal (OC C)}
    (h : ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w'.μ)),
      Risch.GC.K.IsExpansion C w' (RingEquiv.refl _) ε ∧ Risch.GC.K.IsPlaceValuation C ε Q) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε Q := by
  subst hw
  obtain ⟨ε, h1, h2⟩ := h
  exact ⟨ε, (Risch.GC.K.isExpansion_toK C w _ ε).1 h1, h2⟩

lemma get_toK (fw : FibreW) (i : Fin fw.places.length) :
    (Risch.GC.K.FibreW.toK fw).places.get (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i) =
      Risch.GC.K.PlaceW.toK (fw.places.get i) := by
  simp [Risch.GC.K.FibreW.toK]; rfl

lemma exp_transfer_inf [Fact (Irreducible C.atInf.toPolyK)] (φ : FF C ≃+* FF C.atInf)
    {w' : Risch.GC.K.PlaceWK ℚ (IrrCert × Option NumField.ZCert)}
    {w : PlaceW} (hw : w' = Risch.GC.K.PlaceW.toK w) {Q : Ideal (OC C.atInf)}
    (h : ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w'.μ)),
      Risch.GC.K.IsExpansion C.atInf w' (RingEquiv.refl _) ε ∧
        Risch.GC.K.IsPlaceValuation C.atInf ε Q ∧ ε (φ (xF C)) * w'.xSeries = 1) :
    ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C.atInf w (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε Q ∧
        ε (φ (xF C)) * w.xSeries = 1 := by
  subst hw
  obtain ⟨ε, h1, h2, h3⟩ := h
  exact ⟨ε, (Risch.GC.K.isExpansion_toK C.atInf w _ ε).1 h1, h2, h3⟩

/-- The two `phiInf`s agree. Proved from the **generic** D-S0 at `K = ℚ` and ℚ's S5 spec (amendment
C's conjunct holds at ℚ by `eq_ratCast`), not from ℚ's `phiInf_unique`, so that no wrapper's proof
reaches a pinned ℚ theorem except through its statement's definitions (ADR 0057 amendments review
M-1; checked by `Test/K0WrapperDeps.lean`). -/
theorem phiInf_eq [Fact (Irreducible C.atInf.toPolyK)] : Risch.GC.K.phiInf C = phiInf C := by
  have hspec := Classical.choose_spec (Risch.GC.atInf_equiv (C := C))
  refine ((Risch.GC.K.phiInf_unique C (phiInf C)).1 ⟨hspec.1, hspec.2, fun a => ?_⟩).symm
  simp only [eq_ratCast, map_ratCast]

theorem placeVal_eq : Risch.GC.K.Place.val C = Place.val C := by
  funext p z
  cases p with
  | inl v => rfl
  | inr w => simp only [Risch.GC.K.Place.val, Place.val, phiInf_eq]

theorem LSpace_eq (D : Divisor C) : Risch.GC.K.LSpace C D = LSpace C D := by
  simp only [Risch.GC.K.LSpace, LSpace, placeVal_eq]; rfl

theorem PrincipalRel_iff (D E : Divisor C) (a : FF C) :
    Risch.GC.K.PrincipalRel C D E a ↔ PrincipalRel C D E a := by
  simp only [Risch.GC.K.PrincipalRel, PrincipalRel, placeVal_eq]; rfl

theorem IsReducedAlong_iff (A : Place C) (D : Divisor C) :
    Risch.GC.K.IsReducedAlong C A D ↔ IsReducedAlong C A D := by
  simp only [Risch.GC.K.IsReducedAlong, IsReducedAlong]
  have h := LSpace_eq C (D - Finsupp.single A 1)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h.symm.trans h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h.trans h2⟩

theorem placeIs_iff (w : PlaceW) (P : Ideal (OC C)) :
    Risch.GC.K.PlaceIs C (Risch.GC.K.PlaceW.toK w) P ↔ PlaceIs C w P := by
  constructor
  · rintro ⟨ε, h1, h2⟩; exact ⟨ε, (Risch.GC.K.isExpansion_toK C w _ ε).1 h1, h2⟩
  · rintro ⟨ε, h1, h2⟩; exact ⟨ε, (Risch.GC.K.isExpansion_toK C w _ ε).2 h1, h2⟩

theorem wdivFun_eq (s : WSupp) (m : Mults) :
    Risch.GC.K.wdivFun C (Risch.GC.K.WSupp.toK s) m = wdivFun C s m := by
  classical
  funext p
  cases p with
  | inl v =>
    simp only [Risch.GC.K.wdivFun, wdivFun, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
      List.zip_map_left, List.flatMap_map, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun fm _ => ?_
    simp only [Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map, Function.comp_def,
      Prod.map_fst, Prod.map_snd, id_eq, placeIs_iff]
  | inr w =>
    simp only [Risch.GC.K.wdivFun, wdivFun, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
      List.zip_map_left, List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
      placeIs_iff]

theorem isRational_iff (A : Place C) : Risch.GC.K.Place.IsRational C A ↔ Place.IsRational C A := by
  cases A <;> exact Iff.rfl

theorem aElem_eq (B : OrderBasis) (s : WSupp) (pc : PCert) :
    Risch.GC.K.aElem C B (Risch.GC.K.WSupp.toK s) pc = aElem C B s pc := by
  simp only [Risch.GC.K.aElem, aElem, Risch.GC.K.WSupp.toK, List.map_map, Function.comp_def]
  rfl

/-- Spans and linear independence over ℚ do not depend on the `Module ℚ` structure (unique). -/
lemma span_inst {M : Type*} [AddCommGroup M] (i1 i2 : Module ℚ M) (S : Set M) :
    ((@Submodule.span ℚ M _ _ i1 S : Set M)) = (@Submodule.span ℚ M _ _ i2 S : Set M) := by
  rw [Subsingleton.elim i1 i2]

lemma li_inst {M ι : Type*} [AddCommGroup M] (i1 i2 : Module ℚ M) (v : ι → M) :
    @LinearIndependent ι ℚ M v _ _ i1 ↔ @LinearIndependent ι ℚ M v _ _ i2 := by
  rw [Subsingleton.elim i1 i2]

theorem basisL_eq (B : OrderBasis) (s : WSupp) (lc : LCert) :
    Risch.GC.K.basisL C B (Risch.GC.K.WSupp.toK s) lc = basisL C B s lc := by
  funext ji
  simp only [Risch.GC.K.basisL, basisL, Risch.GC.K.vElem, vElem, Risch.GC.K.WSupp.toK, List.map_map,
    Function.comp_def]
  rfl

/-- `IsAlgebraic ℚ` under the two `Algebra ℚ (FF C)` instances. -/
lemma isAlgebraic_conv {D : Curve} [Fact (Irreducible D.toPolyK)] {z : FF D} (hz : IsAlgebraic ℚ z) :
    @IsAlgebraic ℚ (FF D) _ _
      (@AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ D.toPolyK _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) z := by
  convert hz using 1
  exact Subsingleton.elim _ _

lemma vb_transfer {w' : Risch.GC.K.PlaceWK ℚ (IrrCert × Option NumField.ZCert)} {w : PlaceW}
    (hw : w' = Risch.GC.K.PlaceW.toK w)
    (h : ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w'.μ))),
      Risch.GC.K.IsExpansion C w' (RingEquiv.refl _) ε ∧ Risch.GC.K.IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C w' v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C w v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  subst hw
  obtain ⟨v, ε, h1, h2, h3, h4⟩ := h
  exact ⟨v, ε, (Risch.GC.K.isExpansion_toK C w _ ε).1 h1, h2,
    fun v' => (placeIs_iff C w _).symm.trans (h3 v'), h4⟩

lemma vbi_transfer [Fact (Irreducible C.atInf.toPolyK)]
    {w' : Risch.GC.K.PlaceWK ℚ (IrrCert × Option NumField.ZCert)} {w : PlaceW}
    (hw : w' = Risch.GC.K.PlaceW.toK w)
    (h : ∃ (u : Risch.GC.K.InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly w'.μ))),
      Risch.GC.K.IsExpansion C.atInf w' (RingEquiv.refl _) ε ∧
        Risch.GC.K.IsPlaceValuation C.atInf ε u.1.asIdeal ∧
      (∀ u' : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf w' u'.1.asIdeal ↔ u' = u) ∧
      ∀ (z : FF C) (k : ℤ), Risch.GC.K.Place.val C (.inr u) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (Risch.GC.K.phiInf C z)).orderTop) :
    ∃ (u : InfPlace C) (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))),
      IsExpansion C.atInf w (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε u.1.asIdeal ∧
      (∀ u' : InfPlace C, PlaceIs C.atInf w u'.1.asIdeal ↔ u' = u) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr u) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  subst hw
  obtain ⟨u, ε, h1, h2, h3, h4⟩ := h
  refine ⟨u, ε, (Risch.GC.K.isExpansion_toK C.atInf w _ ε).1 h1, h2,
    fun u' => (placeIs_iff C.atInf w _).symm.trans (h3 u'), fun z k => ?_⟩
  have := h4 z k
  rw [placeVal_eq, phiInf_eq] at this
  exact this

end S

end Risch.K0.Wrap
