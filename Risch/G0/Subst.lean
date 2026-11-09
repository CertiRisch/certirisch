import Risch.G0.Defs
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# G0-Q: the substitution transfer (ADR 0009, stage S2)

The executable level 0 (`Frac ℚ`) against Mathlib's `ℚ(x)`: `toR0 = Frac.toRFHom`.
* `substRF u` is the substitution `x ↦ u` on `k(x)` for a non-constant `u` (`RatFunc.liftAlgHom`
  of `aeval u`; `u` is transcendental, `RatFunc.transcendental_of_ne_C`).
* `toR0_subst`: the executable `subst X g` is `substRF (toR0 X) (toR0 g)` when `degX X ≥ 1`.
* `degX_eq`: `degX` is Mathlib's `max (num.natDegree) (denom.natDegree)` (reduced
  representatives: `num_denom_of_coprime`).
-/

namespace Risch.G0

open Polynomial
open scoped Differential

section General
variable {k : Type*} [Field k]

/-- `x ↦ u` on `k(x)`, for a non-constant `u` (transcendental over `k`). -/
noncomputable def substRF (u : RatFunc k) (hu : ¬∃ c, u = RatFunc.C c) :
    RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (Polynomial.aeval u) (by
    intro p hp
    have hinj := (transcendental_iff_injective).mp (RatFunc.transcendental_of_ne_C u hu)
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact nonZeroDivisors.ne_zero hp (hinj (h0.trans (map_zero _).symm)))

lemma substRF_div (u : RatFunc k) (hu : ¬∃ c, u = RatFunc.C c) (p q : k[X]) :
    substRF u hu (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      aeval u p / aeval u q :=
  RatFunc.liftAlgHom_apply_div _ _ p q

lemma substRF_algebraMap (u : RatFunc k) (hu : ¬∃ c, u = RatFunc.C c) (p : k[X]) :
    substRF u hu (algebraMap k[X] (RatFunc k) p) = aeval u p := by
  have h := substRF_div u hu p 1
  rwa [map_one, div_one, map_one, div_one] at h

lemma substRF_X (u : RatFunc k) (hu : ¬∃ c, u = RatFunc.C c) : substRF u hu RatFunc.X = u := by
  rw [← RatFunc.algebraMap_X, substRF_algebraMap, aeval_X]

/-- A coprime fraction with monic denominator is its own `num`/`denom`. -/
lemma num_denom_of_coprime {p q : k[X]} (hq : q.Monic) (hpq : IsCoprime p q) :
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).num = p ∧
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).denom = q := by
  classical
  have hg : gcd p q = 1 := by
    rw [← normalize_gcd]
    exact normalize_eq_one.mpr (gcd_isUnit_iff_isRelPrime.mpr hpq.isRelPrime)
  constructor
  · rw [RatFunc.num_div, hg, EuclideanDomain.div_one, EuclideanDomain.div_one, hq.leadingCoeff,
      inv_one, map_one, one_mul]
  · rw [RatFunc.denom_div p hq.ne_zero, hg, EuclideanDomain.div_one, hq.leadingCoeff, inv_one,
      map_one, one_mul]

end General

/-! ## The executable level 0 against `RatFunc ℚ` -/

section Frac
open CompPoly CompPoly.CPolynomial

local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)

/-- Level 0 as Mathlib's `ℚ(x)` (`Frac.toRFHom`, as in `emb`). -/
noncomputable def toR0 : Lvl 0 →+* RatFunc ℚ := Frac.toRFHom

lemma toR0_injective : Function.Injective toR0 := Frac.toRFHom_injective

lemma toR0_eq (g : Lvl 0) :
    toR0 g = ι ((show Frac ℚ from g).1.num : ℚ[X]) / ι ((show Frac ℚ from g).1.den : ℚ[X]) := rfl

lemma toR0_num_denom (g : Lvl 0) :
    (toR0 g).num = ((show Frac ℚ from g).1.num : ℚ[X]) ∧
    (toR0 g).denom = ((show Frac ℚ from g).1.den : ℚ[X]) := by
  rw [toR0_eq]
  obtain ⟨⟨n, d, hd⟩, hm, hgc⟩ := (show Frac ℚ from g)
  exact num_denom_of_coprime ((monic_toPoly_iff d).mp hm)
    (Risch.Poly.isCoprime_of_gcdMonic_eq_one hgc)

/-- `degX` is Mathlib's degree of the rational function. -/
lemma degX_eq (X : Lvl 0) :
    degX X = max (toR0 X).num.natDegree (toR0 X).denom.natDegree := by
  obtain ⟨h1, h2⟩ := toR0_num_denom X
  rw [h1, h2, degX, natDegree_toPoly, natDegree_toPoly]

/-- Positive degree: not a constant. -/
lemma not_const_of_degX (X : Lvl 0) (h : 1 ≤ degX X) : ¬∃ c, toR0 X = RatFunc.C c := by
  rintro ⟨c, hc⟩
  rw [degX_eq, hc, RatFunc.num_C, RatFunc.denom_C, Polynomial.natDegree_C,
    Polynomial.natDegree_one] at h
  simp at h

lemma toR0_eval₂ (p : Poly ℚ) (z : Lvl 0) :
    toR0 (p.eval₂ (Rat.castHom (Lvl 0)) z) = aeval (toR0 z) (p : ℚ[X]) := by
  rw [CPolynomial.eval₂_toPoly, aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- **The transfer:** `subst` at a non-constant `X` is Mathlib's substitution `x ↦ X`. -/
theorem toR0_subst (X g : Lvl 0) (hX : 1 ≤ degX X) :
    toR0 (subst X g) = substRF _ (not_const_of_degX X hX) (toR0 g) := by
  rw [toR0_eq g, substRF_div]
  unfold subst
  rw [map_div₀, toR0_eval₂, toR0_eval₂]
  simp only [aeval_def]
  congr 2 <;> exact RingHom.ext_rat _ _

end Frac

end Risch.G0
