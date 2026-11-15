import Risch.GCInt.Cover
import Risch.GC.Places.Expansion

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

section Witnessed

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **A witnessed place:** G2's expansion `ε` of a place witness `w` (`IsExpansion`), and a root
`θ ∈ Ck` of `μ`, give a place of `L` with `x ↦ ρ(α) + ρ(c) tᵉ`, `y ↦ ρ(ε y)` (`ρ : θ ↦ θ`). -/
theorem GReal.exists_witnessedPlace [Fact (Irreducible inp.C.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion inp.C w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    ∃ p : DPlace Ck L,
      p.φ R.x = lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ) (ε (xF inp.C)) ∧
      p.φ R.y = lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ) (ε (yF inp.C)) := by
  set ρ := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ
  set g := (lmap ρ).comp ε
  have hy : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (g (xF inp.C)))
      (g (yF inp.C)) = 0 := by
    rw [← map_eval₂₂, eval₂_curve_xF, map_zero]
  have hs : IsTransc (g (xF inp.C)) := by
    refine isTransc_of_ne_C fun r hr => ?_
    have h1 := congrArg (fun z : LaurentSeries Ck => z.coeff (w.e : ℤ)) hr
    have hne : (w.e : ℤ) ≠ 0 := by omega
    simp only [g, RingHom.comp_apply, lmap_coeff, hε.1, HahnSeries.map_coeff, PlaceW.xSeries] at h1
    rw [← C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne] at h1
    rw [map_add, HahnSeries.coeff_add, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff] at h1
    simp only [Int.toNat_natCast, PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, if_true,
      show w.e ≠ 0 by omega, if_false, zero_add] at h1
    have : ρ (ev w.μ w.c) = 0 := by rw [ev_apply]; exact h1
    exact hc ((map_eq_zero_iff ρ ρ.injective).1 this)
  exact ⟨R.placeOf _ hs _ hy, R.placeOf_x _ _ _ _, R.placeOf_y _ _ _ _⟩

end Witnessed

end Risch.GCInt
