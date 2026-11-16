import Risch.GCInt.Cover
import Risch.GC.Places.Expansion
import Risch.GC.Div.InfLocal

/-!
# ADR 0032 stage GI2: the witnessed places (Decisions 4)

G2's expansion `ε : FF C → ℚ(θ)((t))` of a passing place witness (ADR 0025 S6, `exists_expansion`),
composed with an embedding `θ ↦ θⱼ ∈ Ck` of the residue field, gives a place of `L` through
`GReal.placeOf`: `x ↦ ρ(α) + ρ(c) tᵉ`, `y ↦ ρ(ε y)`.

Two generic tools: `lmap` (a ring hom on coefficients, as a ring hom of Laurent series) and
`isTransc_of_ne_C` (over an algebraically closed field, a non-constant Laurent series is
transcendental).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC Risch.Hyp

/-- A ring hom on coefficients, as a ring hom of Laurent series. -/
noncomputable def lmap {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun z := HahnSeries.map z ρ
  map_one' := HahnSeries.map_one (ρ : R →*₀ S)
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* S)
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add (ρ : R →+ S)

lemma lmap_coeff {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (z : LaurentSeries R) (n : ℤ) :
    (lmap ρ z).coeff n = ρ (z.coeff n) := HahnSeries.map_coeff ..

/-- **Over an algebraically closed field, a non-constant Laurent series is transcendental.** -/
lemma isTransc_of_ne_C {Ck : Type u} [Field Ck] [IsAlgClosed Ck] {s : LaurentSeries Ck}
    (h : ∀ r : Ck, s ≠ algebraMap Ck _ r) : IsTransc s := by
  intro p hp
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree, map_mul,
    aeval_C, map_multiset_prod, Multiset.map_map]
  refine mul_ne_zero ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hp)) ?_
  intro h0
  rw [Multiset.prod_eq_zero_iff] at h0
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C] at hr
  exact h r (sub_eq_zero.1 hr)

/-- The curve in `FF C`, as `f(x, y) = 0`. -/
lemma eval₂_curve_xF (C : Curve) :
    C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C)) (yF C) = 0 := by
  have h : algebraMap ℚ[X] (FF C) = Polynomial.eval₂RingHom (algebraMap ℚ (FF C)) (xF C) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · rw [coe_eval₂RingHom, eval₂_C]
      exact congrArg (· q) (Subsingleton.elim ((algebraMap ℚ[X] (FF C)).comp Polynomial.C)
        (algebraMap ℚ (FF C)))
    · rw [coe_eval₂RingHom, eval₂_X, xF, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C),
        RatFunc.algebraMap_X]
  rw [← h]; exact eval₂_curve_yF C

/-- Ring homs out of `FF C` agreeing on `x` and `y` are equal. -/
lemma ffHom_ext {C : Curve} {T : Type*} [Field T] {g h : FF C →+* T} (hx : g (xF C) = h (xF C))
    (hy : g (yF C) = h (yF C)) : g = h := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (Polynomial.ringHom_ext (fun q => ?_) ?_)
  · exact congrArg (· q) (Subsingleton.elim ((g.comp (AdjoinRoot.of _)).comp ((algebraMap ℚ[X] _).comp
      Polynomial.C)) ((h.comp (AdjoinRoot.of _)).comp ((algebraMap ℚ[X] _).comp Polynomial.C)))
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
    exact hx

/-- A witnessed expansion's `x(t) = α + c tᵉ` is not a constant after `θ ↦ θⱼ` (`c ≠ 0`, `e ≥ 1`). -/
lemma lmap_xF_ne_C {Ck : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {C : Curve}
    [Fact (Irreducible C.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion C w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (r : Ck) :
    (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε (xF C) ≠ algebraMap Ck _ r := by
  set ρ := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ
  intro hr
  have h1 := congrArg (fun z : LaurentSeries Ck => z.coeff (w.e : ℤ)) hr
  have hne : (w.e : ℤ) ≠ 0 := by omega
  simp only [RingHom.comp_apply, lmap_coeff, hε.1, HahnSeries.map_coeff, PlaceW.xSeries] at h1
  rw [← C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne] at h1
  rw [map_add, HahnSeries.coeff_add, HahnSeries.ofPowerSeries_apply_coeff,
    HahnSeries.ofPowerSeries_apply_coeff] at h1
  simp only [PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, ite_true,
    show w.e ≠ 0 by omega, ite_false, zero_add] at h1
  have : ρ (ev w.μ w.c) = 0 := by rw [ev_apply]; exact h1
  exact hc ((map_eq_zero_iff ρ ρ.injective).1 this)

section Witnessed

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

lemma GReal.toFF_xF : R.toFF (xF inp.C) = R.x := by
  rw [xF, AdjoinRoot.algebraMap_eq, R.toFF_of, ← RatFunc.algebraMap_X, R.Φ₀_algebraMap, aeval_X]

/-- **A place from an expansion of `FF C`:** a ring hom `g : FF C → Ck((t))` with `g(x)` not a
constant gives a place `p` of `L` with `p.φ ∘ R.toFF = g`. -/
theorem GReal.exists_place_of_hom (g : FF inp.C →+* LaurentSeries Ck)
    (hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck _ r) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = g := by
  have hy : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (g (xF inp.C)))
      (g (yF inp.C)) = 0 := by
    rw [← map_eval₂₂, eval₂_curve_xF, map_zero]
  refine ⟨R.placeOf _ (isTransc_of_ne_C hs) _ hy, ffHom_ext ?_ ?_⟩
  · rw [RingHom.comp_apply, R.toFF_xF]; exact R.placeOf_x _ _ _ _
  · rw [RingHom.comp_apply, show R.toFF (yF inp.C) = R.y from R.toFF_root]
    exact R.placeOf_y _ _ _ _

/-- **A witnessed place:** G2's expansion `ε` of a place witness `w` (`IsExpansion`), and a root
`θ ∈ Ck` of `μ`, give a place `p` of `L` with `p.φ ∘ R.toFF = ρ ∘ ε` (`ρ : θ ↦ θ`); so
`x ↦ ρ(α) + ρ(c) tᵉ`. -/
theorem GReal.exists_witnessedPlace [Fact (Irreducible inp.C.toPolyK)] {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion inp.C w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε := by
  exact R.exists_place_of_hom _ (lmap_xF_ne_C ε hε hc he θ hθ)

/-- **A place over `∞`:** an expansion `g` of `FF C.atInf` with `g(t)` non-constant (`t = 1/x`), composed
with S5's `phiInf`, gives a place `p` of `L` with `p.φ ∘ R.toFF = g ∘ phiInf`. -/
theorem GReal.exists_place_of_homInf [Fact (Irreducible inp.C.toPolyK)]
    (g : FF inp.C.atInf →+* LaurentSeries Ck) (hs : ∀ r : Ck, g (xF inp.C.atInf) ≠ algebraMap Ck _ r) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = g.comp (phiInf inp.C).toRingHom := by
  refine R.exists_place_of_hom _ fun r hr => hs r⁻¹ ?_
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀] at hr
  rw [map_inv₀ (algebraMap Ck (LaurentSeries Ck)), ← hr, inv_inv]

/-- **A witnessed place over `∞`:** G2's expansion of a place witness `w` of `C.atInf` (S9's fibre),
composed with a root `θ ∈ Ck` of `μ` and with `phiInf`. -/
theorem GReal.exists_witnessedPlaceInf [Fact (Irreducible inp.C.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom := by
  exact R.exists_place_of_homInf _ (lmap_xF_ne_C ε hε hc he θ hθ)

end Witnessed

end Risch.GCInt
