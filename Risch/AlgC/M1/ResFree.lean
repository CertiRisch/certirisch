import Risch.AlgC.M1.P4
import Risch.Super.Units
import Risch.Hyp.Units
import Risch.GCInt.GIS4
import Risch.GCRoute.Bridge
import Risch.Exp.Spec.BaseLevelSpec
import Risch.Build.Embed

/-!
# ADR 0054 stage P4 (M1⁰): the residue-free decision (M1-S8)

M1-S8 (`elementary_iff_of_residueFree`, statement verbatim from ADR 0054 Appendix A v3):
`GCInt.residueFree_of_family` over every `DPlace`. Its completeness hypothesis ("no zeros or poles
⇒ constant") comes from ADR 0019's `const_of_noPole` (`n ≥ 3`) and ADR 0011's `const_of_orders`
(`n = 2`): a realization of a G5 curve gives a `SupRealization`/`HypRealization` (`algReal_base`,
`algReal_gen`, the Bézout transport `lofP_bezout`, `D0_lofP`), whose places are `DPlace`s
(`SPlace.toD`, `HPlace.toD`).
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.Super Polynomial Laurent Risch.GCInt
open scoped Differential

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]

lemma ld_ne_zero_of_transc {s : LaurentSeries C} (hs : IsTransc s) : ld s ≠ 0 := by
  intro h0
  have hc : ∀ n : ℤ, n ≠ 0 → s.coeff n = 0 := by
    intro n hn
    have := congrArg (fun f : LaurentSeries C => f.coeff (n - 1)) h0
    simp only [ld, Laurent.coeff_derivative, HahnSeries.coeff_zero, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hn)
  have hsC : s = HahnSeries.C (s.coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [hc n hn]; simp [HahnSeries.C_apply, hn]
  apply hs (X - Polynomial.C (s.coeff 0)) (X_sub_C_ne_zero _)
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero, ← Risch.GCInt.C_eq_algebraMap']
  exact hsC

section SupC

variable {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)

/-- A Super place as a GI `DPlace`. -/
noncomputable def SPlace.toD (p : SPlace inp C) : DPlace C L where
  φ := p.phi hc R
  φ_C k := by
    rw [SPlace.phi_algebraMap, ← Risch.GCInt.C_eq_algebraMap']
  w := ld p.s
  w_ne := ld_ne_zero_of_transc p.hs
  deriv z := SPlace.ld_phi hc R p z

include hc R in
/-- **Completeness on `yⁿ = T` (`n ≥ 3`):** no zeros or poles at any `DPlace` ⇒ constant. -/
theorem sup_complete {w : L} (hw : w ≠ 0) (hord : ∀ p : DPlace C L, (p.φ w).order = 0) : w′ = 0 := by
  obtain ⟨γ, rfl⟩ := const_of_noPole hc R (w := w) fun q _ => by
    rw [noPole_iff]
    intro _
    have := hord (SPlace.toD hc R q)
    simp only [SPlace.toD] at this
    rw [this]
  exact R.const γ

end SupC

section HypC

variable {inp : HypInput} {c : HypCert} (hc : Risch.Hyp.checkCurve inp c = true)
  (R : HypRealization inp C L)

/-- A Hyp place as a GI `DPlace`. -/
noncomputable def HPlace.toD (p : Risch.Hyp.Place inp C) : DPlace C L where
  φ := p.phi hc R
  φ_C k := by rw [Risch.Hyp.Place.phi_algebraMap, ← Risch.GCInt.C_eq_algebraMap']
  w := ld p.s
  w_ne := ld_ne_zero_of_transc p.hs
  deriv z := Risch.Hyp.Place.ld_phi hc R p z

lemma HPlace.toD_φ (p : Risch.Hyp.Place inp C) : (HPlace.toD hc R p).φ = p.phi hc R := rfl

include hc R in
/-- **Completeness on `y² = P`:** no zeros or poles at any `DPlace` ⇒ constant. -/
theorem hyp_complete {w : L} (hw : w ≠ 0) (hord : ∀ p : DPlace C L, (p.φ w).order = 0) : w′ = 0 := by
  have h : ∀ p : Risch.Hyp.Place inp C, Risch.Hyp.IsExplicit hc p →
      (p.phi hc R w).order = 0 ∧ (p.neg.phi hc R w).order = 0 := by
    intro p _
    have h1 := hord (HPlace.toD hc R p)
    have h2 := hord (HPlace.toD hc R p.neg)
    rw [HPlace.toD_φ] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨γ, rfl⟩ := Risch.Hyp.const_of_orders hc R h
  exact R.const γ

end HypC

section Glue

open Risch.GCRoute CompPoly

lemma D0_lofP (p : Risch.GC.PQ) : Risch.Hyp.D0 (lofP p) = lofP (CPolynomial.derivative p) := by
  apply eRF.injective
  rw [eRF_ofP, Risch.Hyp.D0]
  have h := Risch.Exp.toRF_D (Frac.ofP p)
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, monomialDerivation_algebraMap_polynomial] at h
  refine h.trans ?_
  rw [CPolynomial.C_toPoly, CPolynomial.derivative_toPoly]
  simp only [Polynomial.C_1, map_one, one_mul]
  have h0 : ∀ (inst : Differential ℚ), (∀ q : ℚ, q′ = 0) →
      @Differential.mapCoeffs ℚ _ inst (CPolynomial.toPoly p) = 0 := by
    intro inst hq
    ext i
    rw [Differential.coeff_mapCoeffs, Polynomial.coeff_zero]
    exact hq _
  rw [h0 _ (fun q => rfl), map_zero, zero_add]

end Glue

section Real

open Risch.GCRoute CompPoly

lemma isPoly_lofP (p : Risch.GC.PQ) : Risch.Hyp.isPoly (lofP p) = true := by
  simp [Risch.Hyp.isPoly, Frac.ofP, RatFn.ofPoly]

lemma pdeg_lofP (p : Risch.GC.PQ) : Risch.Hyp.pdeg (lofP p) = p.natDegree := rfl

lemma lofP_bezout {s t T : Risch.GC.PQ} (h : s * T + t * CPolynomial.derivative T = 1) :
    lofP s * lofP T + lofP t * Risch.Hyp.D0 (lofP T) = 1 := by
  rw [D0_lofP]
  apply eRF.injective
  rw [map_add, map_mul, map_mul, eRF_ofP, eRF_ofP, eRF_ofP, eRF_ofP, map_one, ← map_mul, ← map_mul,
    ← map_add, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, h,
    CPolynomial.toPoly_one, map_one]

/-- `ev : ℚ(x) → L` with `x ↦ R.x`, and `y^n = T(x)`, from a realization of a G5 curve. -/
lemma algReal_base {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) {T : Risch.GC.PQ} (hT : Risch.G5.superF inp.C = some T) :
    ∃ ev : Lvl 0 →+* L, ev (Lvl.x 0) = R.x ∧ R.y ^ inp.C.n = ev (lofP T) := by
  obtain ⟨ev, -, hx⟩ := Risch.Build.exists_base R.x R.x_deriv
  refine ⟨ev, hx, ?_⟩
  rw [ev_ofP ev hx]
  have hc := R.curve
  rw [Risch.G5.toPoly_of_superF inp.C hT, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at hc
  rw [hc]; rfl

lemma algReal_gen {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (ev : Lvl 0 →+* L) (hx : ev (Lvl.x 0) = R.x) :
    IntermediateField.adjoin Ck (Set.range ev ∪ {R.y}) = ⊤ := by
  refine top_le_iff.1 (R.gen ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro z (rfl | rfl)
  · exact Or.inl ⟨_, hx⟩
  · exact Or.inr rfl

end Real

section S8

open Risch.GCRoute CompPoly

/-- G5's curves: `T`, a Bézout pair for `T, T′`, and the degree bounds. -/
lemma superM1_data {C : Risch.GC.Curve} (h : superM1 C = true) :
    ∃ T s t : Risch.GC.PQ, Risch.G5.superF C = some T ∧ s * T + t * CPolynomial.derivative T = 1 ∧
      2 ≤ C.n ∧ 2 ≤ T.natDegree ∧ (C.n = 2 → 3 ≤ T.natDegree) := by
  obtain ⟨T, hT, hn2, hd2, hgcd, -, -⟩ := infData_facts h
  have hsq : sqfreeQ T = true := by
    unfold superM1 at h; simp only [hT, Bool.and_eq_true] at h; exact h.2
  have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
  simp only [CPolynomial.Bezout] at hb
  unfold sqfreeQ at hsq; rw [beq_iff_eq] at hsq
  refine ⟨T, _, _, hT, (hb.symm.trans hsq :), hn2, hd2, fun h2 => ?_⟩
  rw [h2] at hgcd
  by_contra hlt
  have : T.natDegree = 2 := by omega
  rw [this] at hgcd; norm_num at hgcd

/-- `superM1`'s inputs to the residue chain's `_of` lemmas (ADR 0060 S3). -/
lemma superM1_in {C : Risch.GC.Curve} (h : superM1 C = true) :
    ∃ T s t : Risch.GC.PQ, Risch.G5.superF C = some T ∧ Squarefree (CPolynomial.toPoly T) ∧
      1 ≤ T.natDegree ∧ s * T + t * CPolynomial.derivative T = 1 := by
  obtain ⟨T, s, t, hT, hbez, -, hd2, -⟩ := superM1_data h
  obtain ⟨T', hT', hsq⟩ := squarefree_of_superM1 h
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  exact ⟨T', s, t, hT, hsq, by omega, hbez⟩

/-- **M1-S8 (the residue-free decision, semantic).** -/
theorem elementary_iff_of_residueFree {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  constructor
  · intro he
    obtain ⟨T, s, t, hT, hst, hn2, hd2, hd3⟩ := superM1_data hS
    obtain ⟨ev, hx, hrad⟩ := algReal_base R hT
    have hgen := algReal_gen R ev hx
    have hxd : (ev (Lvl.x 0))′ = 1 := by rw [hx]; exact R.x_deriv
    have hcomplete : ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, True → (p.φ w).order = 0) → w′ = 0 := by
      intro w hw hord
      by_cases hn3 : 3 ≤ inp.C.n
      · let SI : SupInput := ⟨inp.C.n, lofP T, .x, []⟩
        let SC : SupCert := ⟨lofP s, lofP t, []⟩
        have hc : Super.checkCurve SI SC = true := by
          simp only [Super.checkCurve, SI, SC, isPoly_lofP, pdeg_lofP, lofP_bezout hst, Bool.and_eq_true,
            decide_eq_true_eq, and_true, true_and]
          exact ⟨hn3, decide_eq_true hd2⟩
        let SR : SupRealization SI Ck L := ⟨ev, R.y, hxd, hrad, R.const, R.constants, hgen⟩
        exact sup_complete hc SR hw (fun p => hord p trivial)
      · have h2 : inp.C.n = 2 := by omega
        let HI : HypInput := ⟨lofP T, .x, 0, 0⟩
        let HC : HypCert := ⟨lofP s, lofP t, 0, .sol 0⟩
        have hc : Risch.Hyp.checkCurve HI HC = true := by
          simp only [Risch.Hyp.checkCurve, HI, HC, isPoly_lofP, pdeg_lofP, lofP_bezout hst, Bool.and_eq_true,
            decide_eq_true_eq, and_true, true_and]
          exact decide_eq_true (hd3 h2)
        let HR : HypRealization HI Ck L := ⟨ev, R.y, hxd, by rw [← h2]; exact hrad, R.const, R.constants, hgen⟩
        exact hyp_complete hc HR hw (fun p => hord p trivial)
    exact residueFree_of_family (fun _ => True) R.const R.constants hcomplete (fun p _ => h0 p) he
  · rintro ⟨v, hv⟩
    exact (hasElementaryIntegral_of_eq_deriv hv).anyConstants

end S8

end Risch.AlgC.M1
