import Risch.Tower.Level
import Risch.Monomial.Constants
import Risch.Rational.Hermite

/-!
# Regularity of towers (ADR 0005, S13)

Sufficient conditions for `IsRegularTower` (no new constants), from Phase 2's
`modelNoNewConstants_of_primitive` (one direction of Bronstein Thm 5.1.1, p.130):

* `IsRegularTower.base`: the constants of `ℚ(x)` are `ℚ`;
* `IsRegularTower.snoc_log`: adjoining `log u` to a regular tower keeps it regular
  when `u′/u` is not a derivative in the level below.
* `IsRegularTower.of_snoc`: a prefix of a regular tower is regular (ADR 0005 P7.5, L-1; moved
  from the P7.5 scratch drafts after the P10 design review, M-3(d)).

`Tower.base_D_ne_inv_x`: `1/x` is not a derivative in `ℚ(x)` (Phase 1's
`not_exists_deriv_eq_inv_X`), so `log x` is regular. The decision procedure (the
converse, P7) is not here.
-/

namespace Risch

open scoped Differential

/-- The constants of `ℚ(x)` are `ℚ`. -/
theorem IsRegularTower.base : IsRegularTower Tower.base := by
  intro a ha
  let _ : Differential ℚ := ⟨0⟩
  have hprim : ∀ v : ℚ, v′ ≠ (1 : ℚ) := fun _ h => one_ne_zero (h.symm.trans rfl)
  have hD : Frac.toRF (Tower.base.D a) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF a) := Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C 1))
      (Frac.toRF a) = 0 := by
    have e : Frac.tpRF (CompPoly.CPolynomial.C (1 : ℚ)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C 1) := by
      rw [Frac.tpRF, CompPoly.CPolynomial.C_toPoly]
    rw [monomialDerivation_apply, ← e]
    exact hD.symm
  obtain ⟨q, hq⟩ := modelNoNewConstants_of_primitive (1 : ℚ) hprim _ hz
  refine ⟨q, Frac.toRF_injective ?_⟩
  change Frac.toRF a = Frac.toRF (Frac.cst (q : ℚ))
  rw [← hq, Frac.toRF_cst, RatFunc.algebraMap_eq_C]

/-- **A prefix of a regular tower is regular.** A constant `a` of `T` lifts to the constant
`Lvl.up a` of `T.snoc s`, which is rational; `Lvl.up` is injective. -/
theorem IsRegularTower.of_snoc {n : ℕ} {T : Tower n} {s : Step n}
    (h : IsRegularTower (T.snoc s)) : IsRegularTower T := fun a ha => by
  obtain ⟨q, hq⟩ := h (Lvl.up a) (by rw [Tower.D_up, ha, map_zero])
  exact ⟨q, Lvl.up_injective (by rw [hq, map_ratCast])⟩

/-- Adjoining `log u` keeps a tower regular when `u′/u` is not a derivative in the
level below. -/
theorem IsRegularTower.snoc_log {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {u : Lvl n}
    (hu : u ≠ 0) (hprim : ∀ v : Lvl n, T.D v ≠ T.D u / u) :
    IsRegularTower (T.snoc (.log u hu)) := by
  intro a ha
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hD : Frac.toRF ((T.snoc (.log u hu)).D a) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T.D u / u))) (Frac.toRF a) :=
    Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
      (Polynomial.C (T.D u / u))) (Frac.toRF a) = 0 := by
    have e : Frac.tpRF (CompPoly.CPolynomial.C (T.D u / u)) =
        algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n)) (Polynomial.C (T.D u / u)) := by
      rw [Frac.tpRF, CompPoly.CPolynomial.C_toPoly]
    rw [monomialDerivation_apply, ← e]
    exact hD.symm
  obtain ⟨c, hc⟩ := modelNoNewConstants_of_primitive (T.D u / u) hprim _ hz
  have hac : a = Lvl.up c := Frac.toRF_injective (by
    change Frac.toRF a = Frac.toRF (Frac.C c)
    rw [← hc, Frac.toRF_C, RatFunc.algebraMap_eq_C])
  have hc0 : T.D c = 0 := by
    apply Lvl.up_injective
    rw [map_zero, ← Tower.D_up T (.log u hu), ← hac, ha]
  obtain ⟨q, hq⟩ := hT c hc0
  exact ⟨q, by rw [hac, hq, map_ratCast]⟩

/-- `1/x` is not a derivative in `ℚ(x)`. -/
theorem Tower.base_D_ne_inv_x (v : Lvl 0) : Tower.base.D v ≠ 1 / Lvl.x 0 := by
  intro h
  let _ : Differential ℚ := ⟨0⟩
  have : Fact (∀ c : ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  apply not_exists_deriv_eq_inv_X (K := ℚ)
  refine ⟨Frac.toRF v, ?_⟩
  have hD : Frac.toRF (Tower.base.D v) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF v) := Frac.toRF_derivation _ v
  rw [Frac.tpRF_C, map_one] at hD
  erw [h] at hD
  have hx : Frac.toRF (1 / Lvl.x 0) = RatFunc.X⁻¹ := by
    erw [Frac.toRF_div, Frac.toRF_one, Frac.toRF_X]
    exact one_div _
  change ratDeriv (Frac.toRF v) = _
  have e2 : ratDeriv (Frac.toRF v) = monomialDeriv 1 (Frac.toRF v) := by
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  exact e2.trans (hD.symm.trans hx)

end Risch
