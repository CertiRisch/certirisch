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

/-- Debt 21: prove a ℚ statement from the generic one named, at `K = ℚ` (`S = irrQZ` where it has
one), when the two statements agree up to unfolding. -/
syntax (name := k0wrap) "k0wrap " ident : tactic

macro_rules
  | `(tactic| k0wrap $t) => `(tactic| first
      | exact $t ..
      | exact $t (K := ℚ) ..
      | (apply $t <;> assumption)
      | (apply $t (K := ℚ) <;> assumption)
      | (apply $t (S := Risch.GC.K.irrQZ) <;> assumption)
      | exact $t (S := Risch.GC.K.irrQZ) ..)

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

/-! ### Debt 21 S2: the order, place and expansion facts -/

section Facts

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

instance factToK (w : PlaceW) [h : Fact (Irreducible (CPolynomial.toPoly w.μ))] :
    Fact (Irreducible (CPolynomial.toPoly (Risch.GC.K.PlaceW.toK w).μ)) := h

theorem orderFacts_toK {B : OrderBasis} {mc : MaxCert} (h : OrderFacts C B mc) :
    Risch.GC.K.OrderFacts C B mc := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem basisFacts_toK {B : OrderBasis} {mc : MaxCert} (h : BasisFacts C B mc) :
    Risch.GC.K.BasisFacts C B mc := ⟨orderFacts_toK h.1, h.2⟩

theorem orderFacts_ofK {B : OrderBasis} {mc : MaxCert} (h : Risch.GC.K.OrderFacts C B mc) :
    OrderFacts C B mc := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem basisFacts_ofK {B : OrderBasis} {mc : MaxCert} (h : Risch.GC.K.BasisFacts C B mc) :
    BasisFacts C B mc := ⟨orderFacts_ofK h.1, h.2⟩

theorem placeCheck_toK {B : OrderBasis} {π : PQ} {w : PlaceW} (h : PlaceCheck C B π w) :
    Risch.GC.K.PlaceCheck Risch.GC.K.irrQZ C B π (Risch.GC.K.PlaceW.toK w) :=
  ⟨Risch.GC.K.leadingCoeff_of_checkIrrQZ h.πIrr, Risch.GC.K.leadingCoeff_of_checkIrrQZ h.μIrr, h.πIrr,
    h.μIrr, h.e_pos, h.α_root, h.c_unit, h.unif, h.resgen⟩

theorem isExp_toK {w : PlaceW} {R : Type} [CommRing R] {ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R}
    {ε : FF C →+* LaurentSeries R} (h : IsExpansion C w ι ε) :
    Risch.GC.K.IsExpansion C (Risch.GC.K.PlaceW.toK w) ι ε :=
  (Risch.GC.K.isExpansion_toK C w ι ε).2 h

/-- `aeval` under the two `Algebra ℚ (FF D)` instances (ℚ's canonical one, and `AdjoinRoot`'s over
`RatFunc ℚ`, which the generic statements at `K = ℚ` carry). -/
theorem aeval_conv {D : Curve} [Fact (Irreducible D.toPolyK)] (x : FF D) (q : Polynomial ℚ) :
    @Polynomial.aeval ℚ (FF D) _ _
      (@AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ D.toPolyK _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) x q =
      Polynomial.aeval x q := by
  show Polynomial.eval₂ _ x q = Polynomial.eval₂ _ x q
  exact congrArg (fun f => Polynomial.eval₂ f x q) (RingHom.ext_rat _ _)

theorem placeW_toK {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε) :
    placeW hε = Risch.GC.K.placeW (isExp_toK hε) := rfl

end Facts

/-! ### Debt 21 S2: the `L(D)` check's pieces at `toK` (as in `checkL_toK`'s proof) -/

theorem psiFin_toK (C : Curve) (B : OrderBasis) (N : Mat) (δ : PQ) (fw : FibreW) (ms : List ℤ) :
    Risch.GC.K.psiFin C B N δ (Risch.GC.K.FibreW.toK fw) ms = psiFin C B N δ fw ms := by
  have hpl : (Risch.GC.K.FibreW.toK fw).places = fw.places.map Risch.GC.K.PlaceW.toK := rfl
  have hπ : (Risch.GC.K.FibreW.toK fw).π = fw.π := rfl
  have hband : ∀ δ w m u, Risch.GC.K.bandFin C B δ (Risch.GC.K.PlaceW.toK w) m u = bandFin C B δ w m u :=
    fun _ _ _ _ => rfl
  simp only [Risch.GC.K.psiFin, psiFin, hpl, hπ, List.zip_map_left, List.flatMap_map, Prod.map_fst,
    Prod.map_snd, id_eq, hband]
  rfl

theorem psiInf_toK (C : Curve) (S : ℤ) (As : List (List PQ)) (fw : FibreW) (ms : List ℤ) :
    Risch.GC.K.psiInf C S As (Risch.GC.K.FibreW.toK fw) ms = psiInf C S As fw ms := by
  have hpl : (Risch.GC.K.FibreW.toK fw).places = fw.places.map Risch.GC.K.PlaceW.toK := rfl
  simp only [Risch.GC.K.psiInf, psiInf, hpl, List.zip_map_left, List.flatMap_map, Prod.map_fst,
    Prod.map_snd, id_eq]
  rfl

end Risch.K0.Wrap
