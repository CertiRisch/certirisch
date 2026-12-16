import Risch.GC.K.Bridge
import Risch.GC.K.Sep
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Divisors: the G3a statements (ADR 0029, D-S0–D-S3)

D-S0 `phiInf_unique`; D-S1 `wdiv_exists`; D-S2 `val_bridge`; D-S3 `val_bridge_inf`. Statements
verbatim from ADR 0029, Appendix A (checked by `Test/Adr29Statements.lean`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open IsDedekindDomain Polynomial CompPoly

section Helper

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]

/-- The common core of D-S2 and D-S3: for a fibre checked against a basis checked by
`checkMaxAt`, each listed witness names a unique height-one prime, containing `π`, at which the
valuation is `exp (-ord_t ∘ ε)`. -/
lemma fibre_place (B : OrderBasis K) (mc : MaxCert K) (hmax : BasisFacts D B mc) (fw : (FibreWK K W))
    (h : checkFibreK S D B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC D)) (ε : FF D →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion D (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation D ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC D), PlaceIs D (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      (∀ (z : FF D) (k : ℤ), v.valuation (FF D) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop) ∧
      algebraMap (Polynomial K) (OC D) (CPolynomial.toPoly fw.π) ∈ v.asIdeal := by
  obtain ⟨P, -, hP, hfacts, hcomp⟩ := fibre_complete_of_basis B mc hmax fw h
  obtain ⟨ε, hε, hv⟩ := hP i
  obtain ⟨hmx, hlo, -, -⟩ := hfacts i
  have pc : PlaceCheck S D B fw.π (fw.places.get i) := placeCheck_of ((checkFibre_spec h).1 _ (List.get_mem _ i))
  haveI : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) :=
    ⟨S.sound _ _ pc.μIrr⟩
  have hπ0 : CPolynomial.toPoly fw.π ≠ 0 := (S.sound _ _ pc.πIrr).ne_zero
  have hmem : algebraMap (Polynomial K) (OC D) (CPolynomial.toPoly fw.π) ∈ P i := by
    have : CPolynomial.toPoly fw.π ∈ (P i).under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.subset_span rfl
    exact this
  have hne : P i ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hmem
    exact hπ0 ((algebraMap_OC_injective D) (hmem.trans (map_zero _).symm))
  refine ⟨⟨P i, hmx.isPrime, hne⟩, ε, hε, hv, fun v' => ⟨fun ⟨ε', hε', hv'⟩ => ?_, ?_⟩,
    valuation_le_iff _ hv (orderTop_nonneg hε), hmem⟩
  · have := eq_of_expansion hmax fw h P hP hcomp i hε' hv'
    cases v'
    simp only at this
    subst this
    rfl
  · rintro rfl
    exact ⟨ε, hε, hv⟩

end Helper

section Support

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]

/-- The prime of a checked place's witness contains the fibre's `π`. -/
lemma pi_mem_of_placeIs {B : OrderBasis K} {π : (Poly K)} {w : (PlaceWK K W)} (h : checkPlaceK S D B π w = true)
    {P : Ideal (OC D)} (hP : PlaceIs D w P) :
    algebraMap (Polynomial K) (OC D) (CPolynomial.toPoly π) ∈ P := by
  obtain ⟨ε, hε, hv⟩ := hP
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have h1 := hv (algebraMap (Polynomial K) (OC D) (CPolynomial.toPoly π)) 1
  rw [pow_one] at h1
  refine h1.2 ?_
  have hX : PowerSeries.X ^ 1 ∣ rhoW w (CPolynomial.toPoly π) := (X_pow_dvd_rho_pi pc 1).2 pc.e_pos
  have := (ofPS_order_iff (rhoW w (CPolynomial.toPoly π)) 1).2 hX
  rwa [← eps_algebraMap hε] at this

/-- Finitely many height-one primes contain a nonzero element. -/
lemma finite_setOf_mem {R : Type*} [CommRing R] [IsDedekindDomain R] {r : R} (hr : r ≠ 0) :
    {v : HeightOneSpectrum R | r ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span {r} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hr
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  exact hv

end Support

section Statements

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- **D-S0 (G3a).** `phiInf` is S5's isomorphism, and the only one. -/
theorem phiInf_unique_sep (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ↔
      φ = phiInf C := by
  have hspec := Classical.choose_spec (atInf_equiv_any C)
  constructor
  · rintro ⟨hx, hy, hK⟩
    apply RingEquiv.toRingHom_injective
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) ?_
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · -- amendment C: both are `K`-linear (over ℚ this was `Subsingleton (ℚ →+* _)`)
        have e : ∀ ψ : FF C →+* FF C.atInf, ψ (AdjoinRoot.of C.toPolyK
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a))) = ψ (algebraMap K (FF C) a) :=
          fun ψ => by
            rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq,
              RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        simp only [RingHom.comp_apply]
        rw [e φ.toRingHom, e (phiInf C).toRingHom]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hK]
        exact (hspec.2.2 a).symm
      · have hxC : AdjoinRoot.of C.toPolyK (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = xF C := by
          rw [xF, AdjoinRoot.algebraMap_eq, RatFunc.algebraMap_X]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hxC]
        rw [hx]; exact hspec.1.symm
    · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show AdjoinRoot.root C.toPolyK = yF C from rfl, hy]; exact hspec.2.1.symm
  · rintro rfl
    exact hspec

variable (S) in
/-- What `checkSupp` gives, semantically: (c0)–(c1)'s facts on both bases, the span equality (the
global maximality, S4), the checked fibres, `π∞ = t`, distinct `π`s. The lemmas below read only
these, so ADR 0054's entry point on the closed-form bases (`checkSuppP`) reaches them too. -/
structure SuppFacts (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) :
    Prop where
  fin : BasisFacts C B mc
  span : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule
  inf : BasisFacts C.atInf Bi mci
  fibs : ∀ fw ∈ s.fins, checkFibreK S C B fw = true
  fibInf : checkFibreK S C.atInf Bi s.inf = true
  piInf : s.inf.π = pXK
  dist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
    (s.fins[j]?.map (·.π)).getD 0

lemma checkSupp_facts {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : (WSuppK K W)}
    (hs : checkSuppK S C B mc Bi mci s = true) : SuppFacts S C B mc Bi mci s := by
  simp only [checkSuppK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  refine ⟨checkMaxAt_basis (checkMaxAt_of_checkMax h1), span_eq_integralClosure C B mc h1,
    checkMaxAt_basis h2, h3, h4, h5, fun i j hi hj hij => ?_⟩
  have := h6 i (by simpa using hi) j (by simpa using hj)
  simp only [hij, false_or] at this
  simpa [lget, List.getD_eq_getElem?_getD, List.getElem?_map] using this

/-- D-S1 from `SuppFacts` (ADR 0054). -/
theorem wdiv_exists_of (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (m : Mults) (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  have hfib := hs.fibs
  -- the finite places named by a listed witness contain its fibre's `π` (nonzero)
  set T1 : Set (HeightOneSpectrum (OC C)) := ⋃ fw ∈ {fw | fw ∈ s.fins}, ⋃ w ∈ {w | w ∈ fw.places},
    {v | algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly fw.π) ∈ v.asIdeal} with hT1
  have hT1f : T1.Finite := by
    refine Set.Finite.biUnion s.fins.finite_toSet fun fw hfw => ?_
    refine Set.Finite.biUnion fw.places.finite_toSet fun w hw => finite_setOf_mem ?_
    have pc := placeCheck_of ((checkFibre_spec (hfib fw hfw)).1 w hw)
    exact fun h0 => (S.sound _ _ pc.πIrr).ne_zero
      ((algebraMap_OC_injective C) (h0.trans (map_zero _).symm))
  have hX0 : algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero ((algebraMap_OC_injective C.atInf) (h0.trans (map_zero _).symm))
  haveI : Finite (InfPlace C) := (finite_setOf_mem hX0).to_subtype
  have hfin : (Function.support (wdivFun C s m)).Finite := by
    refine ((hT1f.image Sum.inl).union (Set.finite_univ.image (Sum.inr : InfPlace C → Place C))).subset ?_
    rintro (v | w) hp
    · left
      refine ⟨v, ?_, rfl⟩
      simp only [Function.mem_support, wdivFun] at hp
      obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hp
      obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
      obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
      have hPl : PlaceIs C wk.1 v.asIdeal := by
        by_contra hn; exact hx0 (if_neg hn)
      obtain ⟨fw, ms⟩ := fm
      obtain ⟨w, k⟩ := wk
      have hfw : fw ∈ s.fins := (List.of_mem_zip hfm).1
      have hw : w ∈ fw.places := (List.of_mem_zip hwk').1
      simp only [hT1, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨fw, hfw, w, hw, pi_mem_of_placeIs ((checkFibre_spec (hfib fw hfw)).1 w hw) hPl⟩
    · right; exact ⟨w, Set.mem_univ _, rfl⟩
  exact ⟨Finsupp.ofSupportFinite _ hfin, Finsupp.ofSupportFinite_coe⟩

variable (S) in
/-- **D-S1 (G3a).** A checked support and well-shaped multiplicities denote a divisor: the function
`wdivFun` has finite support. -/
theorem wdiv_exists (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (m : Mults) (hs : checkSuppK S C B mc Bi mci s = true) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m :=
  wdiv_exists_of C B mc Bi mci s m (checkSupp_facts C hs) hm

/-- D-S2 for a basis with (c0)–(c1)'s facts only (ADR 0054). -/
theorem val_bridge_of (B : OrderBasis K) (mc : MaxCert K) (hB : BasisFacts C B mc) (fw : (FibreWK K W))
    (h : checkFibreK S C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  obtain ⟨v, ε, hε, hv, huniq, hbr, -⟩ := fibre_place B mc hB fw h i
  exact ⟨v, ε, hε, hv, huniq, hbr⟩

variable (S) in
/-- **D-S2 (G3a), the valuation bridge (finite places).** Each place of a checked fibre is a unique
height-one prime `v`, and at `v` Mathlib's valuation is `exp (-ord_t ∘ ε)`. -/
theorem val_bridge (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true) (fw : (FibreWK K W))
    (h : checkFibreK S C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  obtain ⟨v, ε, hε, hv, huniq, hbr, -⟩ := fibre_place B mc (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) fw h i
  exact ⟨v, ε, hε, hv, huniq, hbr⟩

/-- D-S3 at infinity for a basis with (c0)–(c1)'s facts only (ADR 0054). -/
theorem val_bridge_inf_of (Bi : OrderBasis K) (mci : MaxCert K) (hBi : BasisFacts C.atInf Bi mci)
    (fw : (FibreWK K W)) (hπ : fw.π = pXK) (h : checkFibreK S C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  obtain ⟨v, ε, hε, hv, huniq, hbr, hmem⟩ := fibre_place Bi mci hBi fw h i
  have hX : algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ∈ v.asIdeal := by
    rwa [hπ, pXK, CPolynomial.X_toPoly] at hmem
  refine ⟨⟨v, hX⟩, ε, hε, hv, fun w' => ?_, fun z k => hbr (phiInf C z) k⟩
  rw [huniq w'.1]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

variable (S) in
/-- **D-S3 (G3a), the valuation bridge (infinite places).** The same at infinity, through `phiInf`. -/
theorem val_bridge_inf (Bi : OrderBasis K) (mci : MaxCert K) (hBi : checkMaxAt C.atInf Bi mci = true)
    (fw : (FibreWK K W)) (hπ : fw.π = pXK) (h : checkFibreK S C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop :=
  val_bridge_inf_of C Bi mci (checkMaxAt_basis hBi) fw hπ h i

end Statements

/-- The signed-off text (ADR 0057 amendment C; pinned by `Test/Adr57Statements.lean`), over a field of characteristic 0: ADR 0065 C5c-1 (D-C5c-1) generalized the proof to `phiInf_unique_sep`. -/
theorem phiInf_unique {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ↔
      φ = Risch.GC.K.phiInf C :=
  phiInf_unique_sep C φ

end Risch.GC.K
