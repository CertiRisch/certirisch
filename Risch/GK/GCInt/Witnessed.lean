import Risch.GK.GCInt.PlaceOf
import Risch.GK.GCInt.Coords
import Risch.GC.K.InfLocal
import Risch.Algebraic.Generic.GCInt.Family
import Risch.Algebraic.Generic.GCInt.PlaceOf
import Risch.Algebraic.Generic.GCInt.Witnessed

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI2: the witnessed places (Decisions 4)

Ported from `Risch/GCInt/Witnessed.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

G2's expansion `ε : FF C → K(θ)((t))` of a passing place witness (ADR 0025 S6, `exists_expansion`),
composed with an embedding `θ ↦ θⱼ ∈ Ck` of the residue field, gives a place of `L` through
`GReal.placeOf`: `x ↦ ρ(α) + ρ(c) tᵉ`, `y ↦ ρ(ε y)`.

Two generic tools: `lmap` (a ring hom on coefficients, as a ring hom of Laurent series) and
`isTransc_of_ne_C` (over an algebraically closed field, a non-constant Laurent series is
transcendental).
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (C_eq_algebraMap DPlace isTransc_of_ne_C lmap lmap_coeff)

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

open Risch.Hyp
open Risch.GC hiding IsExpansion ev ev_apply eval₂_curve_yF exists_expansion phiInf phiInf_xF

/-- The curve in `FF C`, as `f(x, y) = 0`. -/
lemma eval₂_curve_xF (C : Curve K) :
    C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K (FF C)) (xF C)) (yF C) = 0 := by
  have h : algebraMap K[X] (FF C) = Polynomial.eval₂RingHom (algebraMap K (FF C)) (xF C) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · rw [coe_eval₂RingHom, eval₂_C]
      exact (IsScalarTower.algebraMap_apply K K[X] (FF C) q).symm
    · rw [coe_eval₂RingHom, eval₂_X, xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C),
        RatFunc.algebraMap_X]
  rw [← h]; exact eval₂_curve_yF C

/-- Ring homs out of `FF C` agreeing on `x` and `y` are equal. -/
lemma ffHom_ext {C : Curve K} {T : Type*} [Field T] {g h : FF C →+* T}
    (hK : ∀ a : K, g (algebraMap K (FF C) a) = h (algebraMap K (FF C) a)) (hx : g (xF C) = h (xF C))
    (hy : g (yF C) = h (yF C)) : g = h := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (Polynomial.ringHom_ext (fun q => ?_) ?_)
  · have e : ∀ a : K, (AdjoinRoot.of C.toPolyK) ((algebraMap K[X] (RatFunc K)) (Polynomial.C a)) =
        algebraMap K (FF C) a := fun a => by
      rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact (IsScalarTower.algebraMap_apply K K[X] (FF C) a).symm
    simp only [RingHom.comp_apply, e]
    exact hK q
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
    exact hx

/-- A witnessed expansion's `x(t) = α + c tᵉ` is not a constant after `θ ↦ θⱼ` (`c ≠ 0`, `e ≥ 1`). -/
lemma lmap_xF_ne_C {Ck : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] {C : Curve K}
    [Fact (Irreducible C.toPolyK)] {w : (PlaceWK K W)}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion C w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap K Ck) θ = 0) (r : Ck) :
    (lmap (AdjoinRoot.lift (algebraMap K Ck) θ hθ)).comp ε (xF C) ≠ algebraMap Ck _ r := by
  set ρ := AdjoinRoot.lift (algebraMap K Ck) θ hθ
  intro hr
  have h1 := congrArg (fun z : LaurentSeries Ck => z.coeff (w.e : ℤ)) hr
  have hne : (w.e : ℤ) ≠ 0 := by omega
  simp only [RingHom.comp_apply, lmap_coeff, hε.1, HahnSeries.map_coeff, PlaceWK.xSeries] at h1
  rw [← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne] at h1
  rw [map_add, HahnSeries.coeff_add, HahnSeries.ofPowerSeries_apply_coeff,
    HahnSeries.ofPowerSeries_apply_coeff] at h1
  simp only [PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, ite_true,
    show w.e ≠ 0 by omega, ite_false, zero_add] at h1
  have : ρ (ev w.μ w.c) = 0 := by rw [ev_apply]; exact h1
  exact hc ((map_eq_zero_iff ρ ρ.injective).1 this)

section Witnessed

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

lemma GReal.toFF_xF : R.toFF (xF inp.C) = R.x := by
  rw [xF, AdjoinRoot.algebraMap_eq, R.toFF_of, ← RatFunc.algebraMap_X, R.Φ₀_algebraMap, aeval_X]

/-- `Φ` fixes `K` (over `ℚ` automatic). -/
lemma GReal.toFF_algebraMap_K (a : K) : R.toFF (algebraMap K (FF inp.C) a) = algebraMap K L a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (FF inp.C), R.toFF_algebraMap_poly, ← Polynomial.C_eq_algebraMap,
    aeval_C]

lemma lmap_C' {A B : Type*} [CommRing A] [CommRing B] (ρ : A →+* B) (z : A) :
    lmap ρ (HahnSeries.C z) = HahnSeries.C (ρ z) := by
  ext n
  rw [lmap_coeff, HahnSeries.C_apply, HahnSeries.C_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [HahnSeries.coeff_single_of_ne h]

/-- **A place from an expansion of `FF C`:** a ring hom `g : FF C → Ck((t))` with `g(x)` not a
constant gives a place `p` of `L` with `p.φ ∘ R.toFF = g`. -/
theorem GReal.exists_place_of_hom (g : FF inp.C →+* LaurentSeries Ck)
    (hgK : ∀ a : K, g (algebraMap K (FF inp.C) a) = algebraMap K (LaurentSeries Ck) a)
    (hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck _ r) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = g := by
  have hy : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) (g (xF inp.C)))
      (g (yF inp.C)) = 0 := by
    rw [← map_eval₂₂ _ (RingHom.ext hgK), eval₂_curve_xF, map_zero]
  refine ⟨R.placeOf _ (isTransc_of_ne_C hs) _ hy, ffHom_ext (fun a => ?_) ?_ ?_⟩
  · rw [RingHom.comp_apply, R.toFF_algebraMap_K, hgK]
    exact place_algebraMap_K _ (R.placeOf _ (isTransc_of_ne_C hs) _ hy).φ_C a
  · rw [RingHom.comp_apply, R.toFF_xF]; exact R.placeOf_x _ _ _ _
  · rw [RingHom.comp_apply, show R.toFF (yF inp.C) = R.y from R.toFF_root]
    exact R.placeOf_y _ _ _ _

/-- **A witnessed place:** G2's expansion `ε` of a place witness `w` (`IsExpansion`), and a root
`θ ∈ Ck` of `μ`, give a place `p` of `L` with `p.φ ∘ R.toFF = ρ ∘ ε` (`ρ : θ ↦ θ`); so
`x ↦ ρ(α) + ρ(c) tᵉ`. -/
theorem GReal.exists_witnessedPlace [Fact (Irreducible inp.C.toPolyK)] {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion inp.C w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap K Ck) θ = 0) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap K Ck) θ hθ)).comp ε := by
  refine R.exists_place_of_hom _ (fun a => ?_) (lmap_xF_ne_C ε hε hc he θ hθ)
  rw [RingHom.comp_apply, hε.2.2.2, RingEquiv.refl_apply, lmap_C', AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    laurent_algebraMap_K]

/-- **A place over `∞`:** an expansion `g` of `FF C.atInf` with `g(t)` non-constant (`t = 1/x`), composed
with S5's `phiInf`, gives a place `p` of `L` with `p.φ ∘ R.toFF = g ∘ phiInf`. -/
theorem GReal.exists_place_of_homInf [Fact (Irreducible inp.C.toPolyK)]
    (g : FF inp.C.atInf →+* LaurentSeries Ck)
    (hgK : ∀ a : K, g (algebraMap K (FF inp.C.atInf) a) = algebraMap K (LaurentSeries Ck) a)
    (hs : ∀ r : Ck, g (xF inp.C.atInf) ≠ algebraMap Ck _ r) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF = g.comp (phiInf inp.C).toRingHom := by
  refine R.exists_place_of_hom _ (fun a => by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_const, hgK]) fun r hr =>
    hs r⁻¹ ?_
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀] at hr
  rw [map_inv₀ (algebraMap Ck (LaurentSeries Ck)), ← hr, inv_inv]

/-- **A witnessed place over `∞`:** G2's expansion of a place witness `w` of `C.atInf` (S9's fibre),
composed with a root `θ ∈ Ck` of `μ` and with `phiInf`. -/
theorem GReal.exists_witnessedPlaceInf [Fact (Irreducible inp.C.toPolyK)] {w : (PlaceWK K W)}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε) (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap K Ck) θ = 0) :
    ∃ p : DPlace Ck L, p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap K Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom := by
  refine R.exists_place_of_homInf _ (fun a => ?_) (lmap_xF_ne_C ε hε hc he θ hθ)
  rw [RingHom.comp_apply, hε.2.2.2, RingEquiv.refl_apply, lmap_C', AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    laurent_algebraMap_K]

end Witnessed

end Risch.GK.GCInt
