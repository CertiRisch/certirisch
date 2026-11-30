import Risch.GC.Places.Elem
import Risch.GC.K.Place
import Risch.K0.CompatPl

/-!
# A passing place witness and its place (ADR 0025 S7, stage G2b)

For a place witness `w` that passes `checkPlace`, a basis `B` that passes `checkMaxAt`, and any `ε`
with `IsExpansion C w (RingEquiv.refl _) ε` (S6):
* `ε` sends `ℚ[x]` into `K⟦t⟧` by `ρ = aeval (x(t))` (`eps_algebraMap`), so `σ : O → K⟦t⟧` and
  `P = σ⁻¹(t)` exist (`Valuation.lean`);
* the element with coordinates `u` satisfies `σ(z_u) · ρ(D) = Σᵢ ρ(numᵢ) Yⁱ` with `Y = σ(y)`
  (`sigma_zOC_mul`), which the checker's series approximate (`Elem.lean`);
* hence the uniformizer has order exactly 1, the residue generator has value `θ`, and `π(x(t))`
  has order exactly `e` (`π` is separable).
-/

namespace Risch.GC

open CompPoly Polynomial

/-! ## Power series facts -/

section PS

variable {K : Type} [Field K]

/-- If `a·b = c`, the constant coefficient of `a` times `b`'s coefficient at its order `o` is `c`'s
coefficient at `o`. -/
lemma constantCoeff_mul_coeff {a b c : PowerSeries K} (h : a * b = c) {o : ℕ}
    (hb : ∀ j < o, PowerSeries.coeff j b = 0) :
    PowerSeries.constantCoeff a * PowerSeries.coeff o b = PowerSeries.coeff o c := by
  k0wrapH Risch.GC.K.constantCoeff_mul_coeff

end PS

/-! ## The place of a passing witness -/

section Place

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}

/-- `ρ = aeval (x(t)) : ℚ[x] → K⟦t⟧`. -/
noncomputable def rhoW (w : PlaceW) : ℚ[X] →+* PowerSeries (Kμ w.μ) :=
  (Polynomial.aeval (xPS w)).toRingHom

lemma eps_algebraMap {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (a : ℚ[X]) : ε (algebraMap ℚ[X] (FF C) a) = HahnSeries.ofPowerSeries ℤ _ (rhoW w a) := by
  exact Risch.GC.K.eps_algebraMap (hε := Risch.K0.Wrap.isExp_toK hε) a

end Place

/-! ## Elements of `O` -/

section Elements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma isIntegral_yF : IsIntegral ℚ[X] (yF C) := by
  k0wrapH Risch.GC.K.isIntegral_yF

/-- `y` as an element of `O`. -/
noncomputable def yOC : OC C := ⟨yF C, isIntegral_yF C⟩

variable {C} {B : OrderBasis} {mc : MaxCert}

lemma ord_fg (hmax : BasisFacts C B mc) : (ord hmax).toSubmodule.FG := by
  exact Risch.GC.K.ord_fg (hmax := Risch.K0.Wrap.basisFacts_toK hmax)

/-- The element with coordinates `u` (in the basis `B`), in `O`. -/
noncomputable def zOC (hmax : BasisFacts C B mc) (u : List PQ) : OC C :=
  ⟨vecL B C u, IsIntegral.of_mem_of_fg (ord hmax) (ord_fg hmax) _ (vecL_mem hmax u)⟩

end Elements

section PlaceSigma

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

/-- `σ` for the expansion. -/
noncomputable abbrev sigmaW : OC C →+* PowerSeries (Kμ w.μ) := sigma ε (rhoW w) (eps_algebraMap hε)

/-- The place ideal for the expansion. -/
noncomputable abbrev placeW : Ideal (OC C) := placeIdeal ε (rhoW w) (eps_algebraMap hε)

/-- `y`'s first `N` coefficients are the witnessed ones. -/
lemma coeff_sigma_yOC (k : ℕ) (hk : k < w.ys.length) :
    PowerSeries.coeff k (sigmaW hε (yOC C)) = ev w.μ (lget w.ys k) := by
  exact Risch.GC.K.coeff_sigma_yOC (hε := Risch.K0.Wrap.isExp_toK hε) k hk

/-- **The element identity:** `σ(z_u) · ρ(D) = Σᵢ ρ(numᵢ) · σ(y)ⁱ`. -/
lemma sigma_zOC_mul (hmax : BasisFacts C B mc) (u : List PQ) :
    sigmaW hε (zOC hmax u) * rhoW w (CPolynomial.toPoly (denExcept B C.n C.n)) =
      ∑ i ∈ Finset.range C.n, rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) *
        sigmaW hε (yOC C) ^ i := by
  exact Risch.GC.K.sigma_zOC_mul (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) u

end PlaceSigma

section Conjuncts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : BasisFacts C B mc) (hμm : (CPolynomial.toPoly w.μ).Monic)

include hμm in
/-- The numerator and denominator series of an element, against the checker's. -/
lemma elem_approx (T : ℕ) (hT : w.ys.length ≤ T) (u : List PQ) :
    Approx w.μ w.ys.length (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) ∧
    Approx w.μ T (w.elemSeries C B T u).2 (rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))) := by
  exact Risch.GC.K.elem_approx (B := B) (hε := Risch.K0.Wrap.isExp_toK hε) (hμm := hμm) T hT u

include hmax hμm in
/-- **The uniformizer conjunct:** `σ(z_u)` has order exactly 1. -/
lemma uniformizer_order {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2 + 1) :
    PowerSeries.X ∣ sigmaW hε (zOC hmax u) ∧ ¬ PowerSeries.X ^ 2 ∣ sigmaW hε (zOC hmax u) := by
  exact Risch.GC.K.uniformizer_order (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (hμm := hμm) hT u h1 h2

include hmax hμm in
/-- **The residue-generator conjunct:** `σ(z_u)` has value `θ` at `t = 0`. -/
lemma resgen_value {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (h3 : nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -
      pX * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0) :
    PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) = AdjoinRoot.root (CPolynomial.toPoly w.μ) := by
  exact Risch.GC.K.resgen_value (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (hμm := hμm) hT u h1 h3

include hmax hμm in
/-- **A separator at its own place:** numerator order above the denominator's puts `z_u` in `P`. -/
lemma sep_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 > sord w.μ T (w.elemSeries C B T u).2) :
    zOC hmax u ∈ placeW hε := by
  exact Risch.GC.K.sep_mem (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (hμm := hμm) hT u h1 h2

include hmax hμm in
/-- **A separator at the other place:** equal orders make `z_u` a unit there, so not in `P`. -/
lemma sep_not_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (h2 : sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2) :
    zOC hmax u ∉ placeW hε := by
  exact Risch.GC.K.sep_not_mem (hε := Risch.K0.Wrap.isExp_toK hε) (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (hμm := hμm) hT u h1 h2

end Conjuncts

end Risch.GC
