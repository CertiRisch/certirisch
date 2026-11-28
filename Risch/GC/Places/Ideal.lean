import Risch.GC.Places.Place
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Risch.GC.K.Ideal
import Risch.K0.CompatPl

/-!
# S7: the place ideal, `e` and `f` (ADR 0025, stage G2b)

For a passing place witness and any `ε` with `IsExpansion`:
* `π(α) = 0` (`ev2_pi`), and `π(x(t))` has `t`-order exactly `e`, since `π′(α) ≠ 0` (`π` is
  irreducible over `ℚ`, hence separable): `ρ(π) = π′(α)·c·tᵉ + O(t^{2e})`;
* `P` is maximal, lies over `(π)`, has the valuation of `ε` (the uniformizer), ramification index
  `e`, and residue field `O/P ≅ ℚ(θ)` (the residue generator), so `f = deg μ / deg π`.
-/

namespace Risch.GC

open CompPoly Polynomial

section Pi

variable {w : PlaceW}

/-- Evaluation of `ℚ[x]` at `α ∈ ℚ(θ)`. -/
noncomputable def ev2 (w : PlaceW) (p : ℚ[X]) : Kμ w.μ :=
  p.eval₂ (algebraMap ℚ (Kμ w.μ)) (ev w.μ w.α)

/-- `aeval` at a constant series is the constant of `ev2`. -/
lemma aeval_C_eq (p : ℚ[X]) :
    Polynomial.aeval (PowerSeries.C (ev w.μ w.α)) p = PowerSeries.C (ev2 w p) := by
  exact Risch.GC.K.aeval_C_eq (w := Risch.GC.K.PlaceW.toK w) p

/-- The constant coefficient of `ρ(p)` is `p(α)`. -/
lemma constantCoeff_rhoW (he : 1 ≤ w.e) (p : ℚ[X]) :
    PowerSeries.constantCoeff (rhoW w p) = ev2 w p := by
  exact Risch.GC.K.constantCoeff_rhoW (w := Risch.GC.K.PlaceW.toK w) he p

lemma head!_eq_lget (l : List PQ) : l.head! = lget l 0 := by
  exact Risch.GC.K.head!_eq_lget (K := ℚ) l

/-- **`π(α) = 0`** from the check's conjunct. -/
lemma ev2_pi {π : PQ} (hμ : (CPolynomial.toPoly w.μ).Monic)
    (hα : nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0) : ev2 w (CPolynomial.toPoly π) = 0 := by
  exact Risch.GC.K.ev2_pi (w := Risch.GC.K.PlaceW.toK w) hμ hα

/-- **`π(x(t))` has `t`-order exactly `e`:** `tᵏ ∣ ρ(π) ↔ k ≤ e`. -/
lemma X_pow_dvd_rhoW_pi_iff {π : PQ} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hirr : Irreducible (CPolynomial.toPoly π)) (he : 1 ≤ w.e) (hc : ev w.μ w.c ≠ 0)
    (h0 : ev2 w (CPolynomial.toPoly π) = 0) (k : ℕ) :
    PowerSeries.X ^ k ∣ rhoW w (CPolynomial.toPoly π) ↔ k ≤ w.e := by
  exact Risch.GC.K.X_pow_dvd_rhoW_pi_iff (w := Risch.GC.K.PlaceW.toK w) hirr he hc h0 k

end Pi

/-! ## The place ideal of a passing witness -/

section Facts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : BasisFacts C B mc) (h : checkPlace C B π w = true)

instance instTorsionFreeOC : Module.IsTorsionFree ℚ[X] (OC C) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_OC_injective C)

/-- The conjuncts of `checkPlace` that S7 uses. -/
structure PlaceCheck (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW) : Prop where
  πIrr : checkIrrQZ π w.πIrr w.πZ = true
  μIrr : checkIrrQZ w.μ w.μIrr w.μZ = true
  e_pos : 1 ≤ w.e
  α_root : nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0
  c_unit : nred w.μ (w.c * w.cinv) = 1
  unif : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1 < w.ys.length ∧
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1
  resgen : (sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2 < w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1 ≥
        sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) ∧
    nred w.μ (lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) -
      pX * lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2)) = 0

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CPolynomial.toPoly w.μ))] in
lemma placeCheck_of (h : checkPlace C B π w = true) : PlaceCheck C B π w := by
  have k := Risch.GC.K.placeCheck_of (S := Risch.GC.K.irrQZ) (C := C) (B := B) (π := π)
    (w := Risch.GC.K.PlaceW.toK w) (by rw [← Risch.GC.K.checkPlace_toK]; exact h)
  exact ⟨k.πIrr, k.μIrr, k.e_pos, k.α_root, k.c_unit, k.unif, k.resgen⟩

/-- Debt 21 S3: moved verbatim from `Risch.K0.DivToK`. -/
theorem _root_.Risch.K0.Wrap.placeCheck_toK {B : OrderBasis} {π : PQ} {w : PlaceW} (h : PlaceCheck C B π w) :
    Risch.GC.K.PlaceCheck Risch.GC.K.irrQZ C B π (Risch.GC.K.PlaceW.toK w) :=
  ⟨Risch.GC.K.leadingCoeff_of_checkIrrQZ h.πIrr, Risch.GC.K.leadingCoeff_of_checkIrrQZ h.μIrr, h.πIrr,
    h.μIrr, h.e_pos, h.α_root, h.c_unit, h.unif, h.resgen⟩

variable (pc : PlaceCheck C B π w)

include pc in
lemma X_pow_dvd_rho_pi (k : ℕ) : PowerSeries.X ^ k ∣ rhoW w (CPolynomial.toPoly π) ↔ k ≤ w.e := by
  exact Risch.GC.K.X_pow_dvd_rho_pi (pc := Risch.K0.Wrap.placeCheck_toK pc) k

include pc in
lemma placeW_isMaximal : (placeW hε).IsMaximal := by
  exact Risch.GC.K.placeW_isMaximal (hε := Risch.K0.Wrap.isExp_toK hε) (pc := Risch.K0.Wrap.placeCheck_toK pc)

include pc hmax in
lemma unif_facts : PowerSeries.X ∣ sigmaW hε (zOC hmax w.unif) ∧
    ¬ PowerSeries.X ^ 2 ∣ sigmaW hε (zOC hmax w.unif) := by
  exact Risch.GC.K.unif_facts (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (pc := Risch.K0.Wrap.placeCheck_toK pc)

include pc in
lemma placeW_liesOver : (placeW hε).LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  exact Risch.GC.K.placeW_liesOver (hε := Risch.K0.Wrap.isExp_toK hε) (pc := Risch.K0.Wrap.placeCheck_toK pc)

include pc hmax in
lemma placeW_ramificationIdx : (placeW hε).ramificationIdx ℚ[X] = w.e := by
  exact Risch.GC.K.placeW_ramificationIdx (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (pc := Risch.K0.Wrap.placeCheck_toK pc)

/-- The residue map `O → ℚ(θ)`, `z ↦ σ(z)(0)`. -/
noncomputable abbrev resW : OC C →+* Kμ w.μ := PowerSeries.constantCoeff.comp (sigmaW hε)

lemma ker_resW : RingHom.ker (resW hε) = placeW hε := by
  exact Risch.GC.K.ker_resW (hε := Risch.K0.Wrap.isExp_toK hε)

include pc hmax in
lemma resW_surjective : Function.Surjective (resW hε) := by
  exact Risch.GC.K.resW_surjective (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (pc := Risch.K0.Wrap.placeCheck_toK pc)

end Facts

/-! ## S7 -/

section S7

lemma checkMaxAt_of_checkMax {C : Curve} {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) :
    checkMaxAt C B mc = true := by
  exact Risch.GC.K.checkMaxAt_of_checkMax (K := ℚ) hB

/-- S7's conclusions for a basis with (c0)–(c1)'s facts only (S9 uses it at `t`; ADR 0054 on the
closed-form bases). -/
theorem place_ideal_of_basis {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis)
    (mc : MaxCert) (hmax : BasisFacts C B mc) (π : PQ) (w : PlaceW)
    (h : checkPlace C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial ℚ) = w.e ∧
      P.inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  rw [Risch.GC.K.checkPlace_toK] at h
  obtain ⟨ε, P, h1, h2, h3⟩ := Risch.GC.K.place_ideal_of_basis (S := Risch.GC.K.irrQZ) B mc
    (Risch.K0.Wrap.basisFacts_toK hmax) π _ h
  exact ⟨ε, P, (Risch.GC.K.isExpansion_toK C w _ ε).1 h1, h2, h3⟩

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **S7 (G2).** With a maximal basis, a passing place witness gives the expansion `ε` (S6's
coefficients) and a maximal ideal `P` of `O` over `(π)` whose valuation is `ord_t ∘ ε`, with
ramification index `e` and inertia degree `deg μ / deg π`. (v2: no divisibility hypothesis, and
`π`'s irreducibility is certified by the place check, review H-1.) -/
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

end S7

end Risch.GC
