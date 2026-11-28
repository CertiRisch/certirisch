import Risch.K0.DivToK
import Risch.GC.Div.Bridge
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Divisors: the G3a statements (ADR 0029, D-S0–D-S3)

D-S0 `phiInf_unique`; D-S1 `wdiv_exists`; D-S2 `val_bridge`; D-S3 `val_bridge_inf`. Statements
verbatim from ADR 0029, Appendix A (checked by `Test/Adr29Statements.lean`).
-/

namespace Risch.GC

open IsDedekindDomain Polynomial CompPoly

section Helper

variable {D : Curve} [Fact (Irreducible D.toPolyK)]

/-- The common core of D-S2 and D-S3: for a fibre checked against a basis checked by
`checkMaxAt`, each listed witness names a unique height-one prime, containing `π`, at which the
valuation is `exp (-ord_t ∘ ε)`. -/
lemma fibre_place (B : OrderBasis) (mc : MaxCert) (hmax : BasisFacts D B mc) (fw : FibreW)
    (h : checkFibre D B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC D)) (ε : FF D →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion D (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation D ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC D), PlaceIs D (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      (∀ (z : FF D) (k : ℤ), v.valuation (FF D) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop) ∧
      algebraMap (Polynomial ℚ) (OC D) (CPolynomial.toPoly fw.π) ∈ v.asIdeal := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have key := Risch.GC.K.fibre_place (S := Risch.GC.K.irrQZ) B mc (Risch.K0.Wrap.basisFacts_toK hmax) _ h
    (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i)
  rw [Risch.K0.Wrap.get_toK] at key
  obtain ⟨v, ε, h1, h2, h3, h4, h5⟩ := key
  exact ⟨v, ε, (Risch.GC.K.isExpansion_toK D _ _ ε).1 h1, h2,
    fun v' => (Risch.K0.Wrap.placeIs_iff D _ _).symm.trans (h3 v'), h4, h5⟩

end Helper

section Support

variable {D : Curve} [Fact (Irreducible D.toPolyK)]

/-- The prime of a checked place's witness contains the fibre's `π`. -/
lemma pi_mem_of_placeIs {B : OrderBasis} {π : PQ} {w : PlaceW} (h : checkPlace D B π w = true)
    {P : Ideal (OC D)} (hP : PlaceIs D w P) :
    algebraMap (Polynomial ℚ) (OC D) (CPolynomial.toPoly π) ∈ P := by
  rw [Risch.GC.K.checkPlace_toK] at h
  exact Risch.GC.K.pi_mem_of_placeIs h ((Risch.K0.Wrap.placeIs_iff D w P).2 hP)

/-- Finitely many height-one primes contain a nonzero element. -/
lemma finite_setOf_mem {R : Type*} [CommRing R] [IsDedekindDomain R] {r : R} (hr : r ≠ 0) :
    {v : HeightOneSpectrum R | r ∈ v.asIdeal}.Finite :=
  Risch.GC.K.finite_setOf_mem hr

end Support

section Statements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **D-S0 (G3a).** `phiInf` is S5's isomorphism, and the only one. -/
theorem phiInf_unique (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔
      φ = phiInf C := by
  rw [← Risch.K0.Wrap.phiInf_eq]
  refine ⟨fun ⟨hx, hy⟩ => (Risch.GC.K.phiInf_unique C φ).1 ⟨hx, hy, fun a => ?_⟩,
    fun h => ⟨((Risch.GC.K.phiInf_unique C φ).2 h).1, ((Risch.GC.K.phiInf_unique C φ).2 h).2.1⟩⟩
  simp only [eq_ratCast, map_ratCast]

/-- What `checkSupp` gives, semantically: (c0)–(c1)'s facts on both bases, the span equality (the
global maximality, S4), the checked fibres, `π∞ = t`, distinct `π`s. The lemmas below read only
these, so ADR 0054's entry point on the closed-form bases (`checkSuppP`) reaches them too. -/
structure SuppFacts (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) :
    Prop where
  fin : BasisFacts C B mc
  span : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule
  inf : BasisFacts C.atInf Bi mci
  fibs : ∀ fw ∈ s.fins, checkFibre C B fw = true
  fibInf : checkFibre C.atInf Bi s.inf = true
  piInf : s.inf.π = pX
  dist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
    (s.fins[j]?.map (·.π)).getD 0

omit [Fact (Irreducible C.toPolyK)] in
lemma getD_fins_toK (s : WSupp) (i : ℕ) :
    ((Risch.GC.K.WSupp.toK s).fins[i]?.map (·.π)).getD 0 = (s.fins[i]?.map (·.π)).getD 0 := by
  simp only [Risch.GC.K.WSupp.toK, List.getElem?_map, Option.map_map]; rfl

/-- ℚ's `SuppFacts` and the generic one at `toK s` (debt 21 S2). -/
lemma suppFacts_toK {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
    (h : SuppFacts C B mc Bi mci s) :
    Risch.GC.K.SuppFacts Risch.GC.K.irrQZ C B mc Bi mci (Risch.GC.K.WSupp.toK s) := by
  refine ⟨Risch.K0.Wrap.basisFacts_toK h.fin, h.span, Risch.K0.Wrap.basisFacts_toK h.inf, fun fw hfw => ?_,
    (by show Risch.GC.K.checkFibreK _ C.atInf Bi (Risch.GC.K.FibreW.toK s.inf) = true
        rw [← Risch.GC.K.checkFibre_toK]; exact h.fibInf), by show s.inf.π = _; rw [h.piInf]; rfl,
    fun i j hi hj hij => ?_⟩
  · simp only [Risch.GC.K.WSupp.toK, List.mem_map] at hfw
    obtain ⟨fw0, h0, rfl⟩ := hfw
    rw [← Risch.GC.K.checkFibre_toK]; exact h.fibs fw0 h0
  · simp only [Risch.GC.K.WSupp.toK, List.length_map] at hi hj
    rw [getD_fins_toK, getD_fins_toK]; exact h.dist i j hi hj hij

lemma suppFacts_ofK {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
    (h : Risch.GC.K.SuppFacts Risch.GC.K.irrQZ C B mc Bi mci (Risch.GC.K.WSupp.toK s)) :
    SuppFacts C B mc Bi mci s := by
  refine ⟨Risch.K0.Wrap.basisFacts_ofK h.fin, h.span, Risch.K0.Wrap.basisFacts_ofK h.inf, fun fw hfw => ?_,
    by rw [Risch.GC.K.checkFibre_toK]; exact h.fibInf, by have := h.piInf; exact this,
    fun i j hi hj hij => ?_⟩
  · rw [Risch.GC.K.checkFibre_toK]
    exact h.fibs _ (by simp only [Risch.GC.K.WSupp.toK, List.mem_map]; exact ⟨fw, hfw, rfl⟩)
  · have := h.dist i j (by simpa [Risch.GC.K.WSupp.toK] using hi) (by simpa [Risch.GC.K.WSupp.toK] using hj) hij
    rwa [getD_fins_toK, getD_fins_toK] at this

lemma checkSupp_facts {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
    (hs : checkSupp C B mc Bi mci s = true) : SuppFacts C B mc Bi mci s := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  exact suppFacts_ofK C (Risch.GC.K.checkSupp_facts C hs)

/-- D-S1 from `SuppFacts` (ADR 0054). -/
theorem wdiv_exists_of (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  rw [← Risch.GC.K.checkMults_toK] at hm
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of (S := Risch.GC.K.irrQZ) C B mc Bi mci _ m (suppFacts_toK C hs) hm
  exact ⟨D, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m)⟩

/-- **D-S1 (G3a).** A checked support and well-shaped multiplicities denote a divisor: the function
`wdivFun` has finite support. -/
theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  rw [← Risch.GC.K.checkMults_toK] at hm
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists Risch.GC.K.irrQZ C B mc Bi mci _ m hs hm
  exact ⟨D, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m)⟩

/-- D-S2 for a basis with (c0)–(c1)'s facts only (ADR 0054). -/
theorem val_bridge_of (B : OrderBasis) (mc : MaxCert) (hB : BasisFacts C B mc) (fw : FibreW)
    (h : checkFibre C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  rw [Risch.GC.K.checkFibre_toK] at h
  exact Risch.K0.Wrap.vb_transfer C (Risch.K0.Wrap.get_toK fw i)
    (Risch.GC.K.val_bridge_of (S := Risch.GC.K.irrQZ) C B mc (Risch.K0.Wrap.basisFacts_toK hB) _ h
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

/-- **D-S2 (G3a), the valuation bridge (finite places).** Each place of a checked fibre is a unique
height-one prime `v`, and at `v` Mathlib's valuation is `exp (-ord_t ∘ ε)`. -/
theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)
    (h : checkFibre C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  rw [Risch.GC.K.checkFibre_toK] at h
  exact Risch.K0.Wrap.vb_transfer C (Risch.K0.Wrap.get_toK fw i)
    (Risch.GC.K.val_bridge Risch.GC.K.irrQZ C B mc hB _ h (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

/-- D-S3 at infinity for a basis with (c0)–(c1)'s facts only (ADR 0054). -/
theorem val_bridge_inf_of (Bi : OrderBasis) (mci : MaxCert) (hBi : BasisFacts C.atInf Bi mci)
    (fw : FibreW) (hπ : fw.π = pX) (h : checkFibre C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  rw [Risch.GC.K.checkFibre_toK] at h
  exact Risch.K0.Wrap.vbi_transfer C (Risch.K0.Wrap.get_toK fw i)
    (Risch.GC.K.val_bridge_inf_of (S := Risch.GC.K.irrQZ) C Bi mci (Risch.K0.Wrap.basisFacts_toK hBi) _
      (by show fw.π = _; rw [hπ]; rfl) h (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

/-- **D-S3 (G3a), the valuation bridge (infinite places).** The same at infinity, through `phiInf`. -/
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
  exact Risch.K0.Wrap.vbi_transfer C (Risch.K0.Wrap.get_toK fw i)
    (Risch.GC.K.val_bridge_inf Risch.GC.K.irrQZ C Bi mci hBi _ (by show fw.π = _; rw [hπ]; rfl) h
      (Fin.cast (by simp [Risch.GC.K.FibreW.toK]) i))

end Statements

end Risch.GC
