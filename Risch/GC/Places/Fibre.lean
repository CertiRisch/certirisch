import Risch.GC.Places.Ideal
import Risch.GC.Infinity
import Risch.GC.K.Fibre
import Risch.K0.CompatPl

/-!
# S8 and S9: complete fibres (ADR 0025, stage G2b)

A passing fibre witness lists every place over `(π)` exactly once:
* each place witness passes `checkPlace`, so S7's construction gives its ideal `Pᵢ` (`placeOf`);
* the separators put `zᵤ` in `Pᵢ` and outside `Pⱼ`, so the `Pᵢ` are distinct;
* `Σᵢ eᵢ fᵢ = n` (the check) and Mathlib's fundamental identity
  `Σ_{Q ∣ (π)} e_Q f_Q = rank_{ℚ[x]} O = n` (`Ideal.sum_ramification_inertia_eq_finrank`), with
  `e_Q, f_Q ≥ 1`, leave no other prime.
S9 is the same for the curve at infinity over `t`, with S5's isomorphism.
-/

namespace Risch.K0.Wrap

open Risch.GC CompPoly

/-! ### Debt 21 S3: the expansion transfers along `toK` (moved verbatim from `Risch.K0.DivToK`) -/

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

end S

end Risch.K0.Wrap

namespace Risch.GC

open CompPoly Polynomial

section PlaceOf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {π : PQ}

/-- The place ideal of a passing witness (S7's construction, with the expansion of S6). -/
noncomputable def placeOf (w : PlaceW) (h : checkPlace C B π w = true) : Ideal (OC C) :=
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ (placeCheck_of h).μIrr⟩
  placeW (Classical.choose_spec (exists_expansion C B π w h))

lemma placeOf_spec {mc : MaxCert} (hmax : BasisFacts C B mc) (w : PlaceW)
    (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (placeOf w h) ∧
      (placeOf w h).IsMaximal ∧ (placeOf w h).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      (placeOf w h).ramificationIdx (Polynomial ℚ) = w.e ∧
      (placeOf w h).inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hε := Classical.choose_spec (exists_expansion C B π w h)
  haveI := placeW_isMaximal hε pc
  haveI := placeW_liesOver hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  have hf : (placeW hε).inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
    have hε' := Risch.K0.Wrap.isExp_toK hε
    have pc' := Risch.K0.Wrap.placeCheck_toK pc
    haveI := Risch.GC.K.placeW_isMaximal hε' pc'
    haveI := Risch.GC.K.placeW_liesOver hε' pc'
    exact Risch.GC.K.placeW_inertiaDeg hε' (Risch.K0.Wrap.basisFacts_toK hmax) pc'
  exact ⟨_, hε, isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2,
    placeW_isMaximal hε pc, placeW_liesOver hε pc, placeW_ramificationIdx hε hmax pc, hf⟩

end PlaceOf

/-! ## The pairs of the fibre check -/

/-- The pairs `i < j` the fibre check enumerates. -/
def fibrePairs (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)

lemma exists_sep {r : ℕ} {sep : List (List PQ)} (hlen : (fibrePairs r).length = sep.length)
    {i j : ℕ} (hij : i < j) (hj : j < r) : ∃ u, ((i, j), u) ∈ (fibrePairs r).zip sep := by
  k0wrapH Risch.GC.K.exists_sep

/-! ## S8 -/

section Fibre

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- The fibre check, unpacked. -/
lemma checkFibre_spec {B : OrderBasis} {fw : FibreW} (h : checkFibre C B fw = true) :
    (∀ w ∈ fw.places, checkPlace C B fw.π w = true) ∧
    (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)).sum = C.n ∧
    (fibrePairs fw.places.length).length = fw.sep.length ∧
    ∀ x ∈ (fibrePairs fw.places.length).zip fw.sep,
      ((sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).2 +
          1 < (fw.places.getD x.1.1 default).ys.length ∧
        sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).2 <
        sord (fw.places.getD x.1.1 default).μ
          (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.1 default)
            (max ((fw.places.getD x.1.1 default).M + 1) ((fw.places.getD x.1.1 default).ys.length + 1)) x.2).1) ∧
        sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).2 <
        (fw.places.getD x.1.2 default).ys.length) ∧
      sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).1 =
        sord (fw.places.getD x.1.2 default).μ
          (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1))
          (PlaceW.elemSeries C B (fw.places.getD x.1.2 default)
            (max ((fw.places.getD x.1.2 default).M + 1) ((fw.places.getD x.1.2 default).ys.length + 1)) x.2).2 := by
  simp only [checkFibre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun w hw => (h1 w hw).1, h2, h3, h4⟩

/-- S8's conclusions for a basis with (c0)–(c1)'s facts only (S9 uses it at `t`; ADR 0054 on the
closed-form bases). -/
theorem fibre_complete_of_basis (B : OrderBasis) (mc : MaxCert) (hmax : BasisFacts C B mc)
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
  obtain ⟨P, hinj, hexp, hfac, hall⟩ := Risch.GC.K.fibre_complete_of_basis (S := Risch.GC.K.irrQZ) B mc
    (Risch.K0.Wrap.basisFacts_toK hmax) _ h
  have hl : (Risch.GC.K.FibreW.toK fw).places.length = fw.places.length := by
    simp [Risch.GC.K.FibreW.toK]
  let e : Fin fw.places.length → Fin (Risch.GC.K.FibreW.toK fw).places.length := Fin.cast hl.symm
  refine ⟨fun i => P (e i), fun a b hab => ?_, fun i => ?_, fun i => ?_, fun Q hQ hQl => ?_⟩
  · exact Fin.cast_injective hl.symm (hinj hab)
  · exact Risch.K0.Wrap.exp_transfer C (Risch.K0.Wrap.get_toK fw i) (hexp (e i))
  · obtain ⟨h1, h2, h3, h4⟩ := hfac (e i)
    rw [Risch.K0.Wrap.get_toK fw i] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨j, hj⟩ := hall Q hQ hQl
    exact ⟨Fin.cast hl j, by rw [hj]; rfl⟩

end Fibre

/-! ## S8, S9 -/

section Statements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **S8 (G2).** A passing fibre witness lists every place over `(π)` exactly once: the place
ideals (with S7's expansion, valuation, `e` and `f`) are pairwise distinct, and every prime of `O`
over `(π)` is one of them. (Proof: `Ideal.sum_ramification_inertia_eq_finrank` with
`finrank_{ℚ[x]} O = n`, S7, and `Σ eᵢ fᵢ = n`.) -/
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
  · exact Risch.K0.Wrap.exp_transfer C (Risch.K0.Wrap.get_toK fw i) (hexp (e i))
  · obtain ⟨h1, h2, h3, h4⟩ := hfac (e i)
    rw [Risch.K0.Wrap.get_toK fw i] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨j, hj⟩ := hall Q hQ hQl
    exact ⟨Fin.cast hl j, by rw [hj]; rfl⟩

/-- **S9 (G2).** Places at infinity: a fibre witness over `t` for the curve at infinity, with a
basis maximal at `t`, lists every place of `C.atInf` over `t = 0` exactly once, with S8's
expansions, valuations, `e` and `f`. The link to `FF C` is the isomorphism `φ` (S5) in the same
statement: `ε ∘ φ` is the expansion of `FF C` at the place. The conjunct `ε(φ x) · (α + c tᵉ) = 1`
records `x ↦ 1/t` and follows from `IsExpansion` and `φ x = t⁻¹` (sign-off review N-5). (v2, review
M-4: the same conjuncts as S8.) (v3, lead 2026-11-14: the unused hypothesis `hp : mc.p = pX`
dropped, a strengthening.) -/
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
  · exact Risch.K0.Wrap.exp_transfer_inf C φ (Risch.K0.Wrap.get_toK fw i) (hexp (e i))
  · obtain ⟨h1, h2, h3, h4⟩ := hfac (e i)
    rw [Risch.K0.Wrap.get_toK fw i] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨j, hj⟩ := hall Q hQ hQl
    exact ⟨Fin.cast hl j, by rw [hj]; rfl⟩

end Statements

end Risch.GC
