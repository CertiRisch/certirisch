import Risch.GC.K.PrinComplete
import Risch.GC.K.G4c
import Risch.K0.CompatK
import Risch.K0.Compat
import Risch.GC.Div.G4c
import Risch.G5.PrinComplete

/-!
# K0-2b: the signed-off ℚ statements as instances of the generic ones (ADR 0057 decision (1) on v1)

Each theorem below has the text of a pinned ℚ statement (ADR 0025 S3–S9, ADR 0029 D-S0–D-S10,
ADR 0038 C4-S1) and is proved from the generic statement of `Risch.GC.K` at `K = ℚ`, `S = irrQZ`,
through `Risch.K0.Compat`'s conversions. The pinned theorems themselves keep their ℚ proofs: the
generic chain imports the ℚ one (through `Risch.GC.Generic`), so they cannot be re-proved in place
without a module cycle (ADR 0057 build notes). `Test/K0Wrappers.lean` checks each wrapper's type
against the pinned theorem's (`type_of% … = type_of% …`).
-/

namespace Risch.K0.Wrap

open Risch.GC CompPoly IsDedekindDomain

section S

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

theorem mem_span_of_checkMaxAt (B : OrderBasis) (c : MaxCert) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial ℚ) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C :=
  Risch.GC.K.mem_span_of_checkMaxAt C B c h z hz hk

theorem span_eq_integralClosure (B : OrderBasis) (c : MaxCert) (h : checkMax C B c = true) :
    B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule :=
  Risch.GC.K.span_eq_integralClosure C B c h

theorem irreducible_atInf : Irreducible C.atInf.toPolyK := Risch.GC.K.irreducible_atInf C

theorem atInf_equiv [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  obtain ⟨φ, h1, h2, -⟩ := Risch.GC.K.atInf_equiv C
  exact ⟨φ, h1, h2⟩

theorem exists_expansion (B : OrderBasis) (π : PQ) (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  rw [Risch.GC.K.checkPlace_toK] at h
  obtain ⟨ε, hε⟩ := Risch.GC.K.exists_expansion Risch.GC.K.irrQZ C B π _ h
  exact ⟨ε, (Risch.GC.K.isExpansion_toK C w _ ε).1 hε⟩

theorem place_ideal (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (π : PQ)
    (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial ℚ) = w.e ∧
      P.inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  rw [Risch.GC.K.checkPlace_toK] at h
  obtain ⟨ε, P, h1, h2, h3⟩ := Risch.GC.K.place_ideal Risch.GC.K.irrQZ C B mc hB π _ h
  exact ⟨ε, P, (Risch.GC.K.isExpansion_toK C w _ ε).1 h1, h2, h3⟩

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

theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  rw [Risch.GC.K.checkFibre_toK] at h
  obtain ⟨P, hinj, hexp, hfac, hall⟩ := Risch.GC.K.fibre_complete Risch.GC.K.irrQZ C B mc hB _ h
  have hl : (Risch.GC.K.FibreW.toK fw).places.length = fw.places.length := by
    simp [Risch.GC.K.FibreW.toK]
  let e : Fin fw.places.length → Fin (Risch.GC.K.FibreW.toK fw).places.length := Fin.cast hl.symm
  refine ⟨fun i => P (e i), fun a b hab => ?_, fun i => ?_, fun i => ?_, fun Q hQ hQl => ?_⟩
  · exact Fin.cast_injective hl.symm (hinj hab)
  · exact exp_transfer C (get_toK fw i) (hexp (e i))
  · obtain ⟨h1, h2, h3, h4⟩ := hfac (e i)
    rw [get_toK fw i] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨j, hj⟩ := hall Q hQ hQl
    exact ⟨Fin.cast hl j, by rw [hj]; rfl⟩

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

theorem fibre_complete_atInf [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C.atInf B mc = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (OC C.atInf), Q.IsPrime → Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) →
        ∃ i, Q = P i := by
  rw [Risch.GC.K.checkFibre_toK] at h
  obtain ⟨φ, P, hx, hy, -, hinj, hexp, hfac, hall⟩ :=
    Risch.GC.K.fibre_complete_atInf Risch.GC.K.irrQZ C B mc hB _ (by show fw.π = _; rw [hπ]; rfl) h
  have hl : (Risch.GC.K.FibreW.toK fw).places.length = fw.places.length := by
    simp [Risch.GC.K.FibreW.toK]
  let e : Fin fw.places.length → Fin (Risch.GC.K.FibreW.toK fw).places.length := Fin.cast hl.symm
  refine ⟨φ, fun i => P (e i), hx, hy, fun a b hab => ?_, fun i => ?_, fun i => ?_, fun Q hQ hQl => ?_⟩
  · exact Fin.cast_injective hl.symm (hinj hab)
  · exact exp_transfer_inf C φ (get_toK fw i) (hexp (e i))
  · obtain ⟨h1, h2, h3, h4⟩ := hfac (e i)
    rw [get_toK fw i] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨j, hj⟩ := hall Q hQ hQl
    exact ⟨Fin.cast hl j, by rw [hj]; rfl⟩

/-! ### ADR 0029's statements: the bridges -/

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

/-! ### ADR 0029's statements -/

theorem phiInf_unique' (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔
      φ = phiInf C := by
  rw [← phiInf_eq]
  refine ⟨fun ⟨hx, hy⟩ => (Risch.GC.K.phiInf_unique C φ).1 ⟨hx, hy, fun a => ?_⟩,
    fun h => ⟨((Risch.GC.K.phiInf_unique C φ).2 h).1, ((Risch.GC.K.phiInf_unique C φ).2 h).2.1⟩⟩
  simp only [eq_ratCast, map_ratCast]

theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  rw [← Risch.GC.K.checkMults_toK] at hm
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists Risch.GC.K.irrQZ C B mc Bi mci _ m hs hm
  exact ⟨D, hD.trans (wdivFun_eq C s m)⟩

theorem prin_sound (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) (h : checkPrin C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  rw [Risch.GC.K.checkPrin_toK] at h
  obtain ⟨D, E, hD, hE, hP⟩ := Risch.GC.K.prin_sound Risch.GC.K.irrQZ C B mc Bi mci _ mD mE pc h
  refine ⟨D, E, hD.trans (wdivFun_eq C s mD), hE.trans (wdivFun_eq C s mE), ?_⟩
  rw [← aElem_eq]
  exact (PrincipalRel_iff C D E _).1 hP

theorem L_eq_bot (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  rw [Risch.GC.K.checkL_toK] at h
  obtain ⟨D, hD, hL⟩ := Risch.GC.K.L_eq_bot Risch.GC.K.irrQZ C B mc Bi mci _ m lc h hd
  exact ⟨D, hD.trans (wdivFun_eq C s m), (LSpace_eq C D).symm.trans hL⟩

theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ :=
  Risch.GC.K.reduced_unique C A ((isRational_iff C A).2 hA) D₁ D₂ ((IsReducedAlong_iff C A D₁).2 h₁)
    ((IsReducedAlong_iff C A D₂).2 h₂) r₁ r₂ a ((PrincipalRel_iff C _ _ a).2 ha)

theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 :=
  Risch.GC.K.reduced_principal C A ((isRational_iff C A).2 hA) D ((IsReducedAlong_iff C A D).2 hD) r a
    ((PrincipalRel_iff C _ _ a).2 ha)

theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  have hz' : @IsAlgebraic ℚ (FF C) _ _
      (@AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ C.toPolyK _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) z := by
    convert hz using 1
    exact Subsingleton.elim _ _
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_eq_rat C A ((isRational_iff C A).2 hA) z hz'
  refine ⟨q, hq.trans ?_⟩
  simp only [eq_ratCast]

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

theorem L_basis (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧
      LinearIndependent ℚ (basisL C B s lc) := by
  rw [Risch.GC.K.checkL_toK] at h
  obtain ⟨D, hD, hL, hI⟩ := Risch.GC.K.L_basis Risch.GC.K.irrQZ C B mc Bi mci _ m lc h
  rw [basisL_eq] at hL hI
  exact ⟨D, hD.trans (wdivFun_eq C s m), (LSpace_eq C D).symm.trans (hL.trans (span_inst (M := FF C) _ _ _)),
    (li_inst (M := FF C) _ _ _).1 hI⟩

theorem reduced_of_check (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert)
    (h : checkRed C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  rw [Risch.GC.K.checkRed_toK] at h
  obtain ⟨D, p, hD, hp, hrat, hred⟩ := Risch.GC.K.reduced_of_check Risch.GC.K.irrQZ C B mc Bi mci _ m A lc h
  refine ⟨D, p, hD.trans (wdivFun_eq C s m), ?_, (isRational_iff C p).1 hrat,
    (IsReducedAlong_iff C p D).1 hred⟩
  rw [Risch.GC.K.placeAt_toK] at hp
  split_ifs at hp ⊢
  · obtain ⟨w, hw, hP⟩ := hp; exact ⟨w, hw, (placeIs_iff C.atInf _ _).1 hP⟩
  · obtain ⟨v, hv, hP⟩ := hp; exact ⟨v, hv, (placeIs_iff C _ _).1 hP⟩

/-- `IsAlgebraic ℚ` under the two `Algebra ℚ (FF C)` instances. -/
lemma isAlgebraic_conv {D : Curve} [Fact (Irreducible D.toPolyK)] {z : FF D} (hz : IsAlgebraic ℚ z) :
    @IsAlgebraic ℚ (FF D) _ _
      (@AdjoinRoot.instAlgebra (RatFunc ℚ) ℚ _ D.toPolyK _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) z := by
  convert hz using 1
  exact Subsingleton.elim _ _

theorem constField_of_checkFibre (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hdeg' : ((Risch.GC.K.FibreW.toK fw).places.get
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i)).μ.natDegree = 1 := by rw [get_toK]; exact hdeg
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_of_checkFibre (S := Risch.GC.K.irrQZ) C B mc hB _ h _ hdeg' z
    (isAlgebraic_conv hz)
  exact ⟨q, hq.trans (by simp only [eq_ratCast])⟩

theorem constField_of_checkFibre_inf (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf Bi fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hdeg' : ((Risch.GC.K.FibreW.toK fw).places.get
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i)).μ.natDegree = 1 := by rw [get_toK]; exact hdeg
  obtain ⟨q, hq⟩ := Risch.GC.K.constField_of_checkFibre_inf (S := Risch.GC.K.irrQZ) C Bi mci hBi _
    (by show fw.π = _; rw [hπ]; rfl) h _ hdeg' z (isAlgebraic_conv hz)
  exact ⟨q, hq.trans (by simp only [eq_ratCast])⟩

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

theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)
    (h : checkFibre C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  rw [Risch.GC.K.checkFibre_toK] at h
  exact vb_transfer C (get_toK fw i)
    (Risch.GC.K.val_bridge Risch.GC.K.irrQZ C B mc hB _ h (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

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

theorem val_bridge_inf (Bi : OrderBasis) (mci : MaxCert) (hBi : checkMaxAt C.atInf Bi mci = true)
    (fw : FibreW) (hπ : fw.π = pX) (h : checkFibre C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  rw [Risch.GC.K.checkFibre_toK] at h
  exact vbi_transfer C (get_toK fw i)
    (Risch.GC.K.val_bridge_inf Risch.GC.K.irrQZ C Bi mci hBi _ (by show fw.π = _; rw [hπ]; rfl) h
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

/-! ### ADR 0038 C4-S1 -/

theorem checkPrin_complete (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : G5.SRep, checkSupp C B mc Bi mci (G5.repS s r) = true →
      G5.precAtLeast (G5.repS s r) N₀ = true →
        ∃ pc : PCert, checkPrin C B mc Bi mci (G5.repS s r) mD mE pc = true := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  rw [← Risch.GC.K.checkMults_toK] at hmD hmE
  obtain ⟨N₀, hN⟩ := Risch.GC.K.checkPrin_complete Risch.GC.K.irrQZ (C := C) B mc Bi mci _ hs hone mD mE hmD hmE
    D E (hD.trans (wdivFun_eq C s mD).symm) (hE.trans (wdivFun_eq C s mE).symm) a
    ((PrincipalRel_iff C D E a).2 ha)
  refine ⟨N₀, fun r hr hp => ?_⟩
  rw [Risch.GC.K.checkSupp_toK, ← Risch.GC.K.repS_toK] at hr
  rw [← Risch.GC.K.precAtLeast_toK, ← Risch.GC.K.repS_toK] at hp
  obtain ⟨pc, hpc⟩ := hN (Risch.GC.K.SRep.toK r) hr hp
  refine ⟨pc, ?_⟩
  rw [Risch.GC.K.checkPrin_toK, ← Risch.GC.K.repS_toK]
  exact hpc

end S

end Risch.K0.Wrap
