import Risch.GK.BC.Under
import Risch.GK.BC.DivBC

/-!
# Base change over `φ`: every place of `CM.mapC φ C` lies over a place of `C` (M2-S7a, M2-S7Kd)

ADR 0065 §28.53 decision 2 (group 5): M2's `exists_place_over` (`ℚ → K`) and `exists_place_overK`
(`K → K'`) written once over a general `φ : K₀ →+* K` with `K` algebraic over `K₀` through `φ`; the ℚ
files re-prove theirs as instances.

* `isAlgebraic_of_rat`: `K` algebraic over ℚ is algebraic over `K₀` through any `φ`;
* `exists_place_over`: at a finite place, `exists_under` for `bcMap`; at an infinite place, `exists_under` for
  `bcMapInf` on the charts at infinity (`phiInf_bcMap`), whose contraction contains `1/x`.
-/

namespace Risch.GK.BC

open Polynomial CompPoly Risch.GC IsDedekindDomain

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]

/-- `K` algebraic over ℚ is algebraic over `K₀` through any `φ` (the ℚ-structures agree). -/
theorem isAlgebraic_of_rat (φ : K₀ →+* K) (hK : Algebra.IsAlgebraic ℚ K) :
    letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K := by
  let _ := φ.toAlgebra
  have : IsScalarTower ℚ K₀ K := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, eq_ratCast, eq_ratCast, map_ratCast]
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) K₀

/-- **Every place of `CM.mapC φ C` lies over a place of `C`**, with an index `e ≥ 1`, along any `ιF` with
`x ↦ x`, `y ↦ y` agreeing with `φ` on the constants (it is `bcMap φ C`, `bcMap_unique`). -/
theorem exists_place_over (φ : K₀ →+* K) (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (ιF : FF C →+* FF (CM.mapC φ C)) (hx : ιF (xF C) = xF (CM.mapC φ C))
    (hy : ιF (yF C) = yF (CM.mapC φ C))
    (hc : ∀ a : K₀, ιF (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C)) (algebraMap K[X] (RatFunc K) (Polynomial.C (φ a))))
    (Q : Risch.GC.K.Place (CM.mapC φ C)) :
    ∃ (P : Risch.GC.K.Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val (CM.mapC φ C) Q (ιF z) = Risch.GC.K.Place.val C P z ^ e := by
  rw [bcMap_unique φ C ιF hc hx hy]
  rcases Q with v | w
  · obtain ⟨P, e, he, -, hval⟩ := exists_under φ hK C (CM.mapC φ C) (bcMap φ C) (bcMap_algebraMap φ C) v
    exact ⟨.inl P, e, he, hval⟩
  · have hψ : ∀ r : RatFunc K₀, bcMapInf φ C (algebraMap (RatFunc K₀) (FF C.atInf) r) =
        algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf) (ratBC φ r) := fun r =>
      AdjoinRoot.lift_of (eval₂_bcInf_root φ C)
    obtain ⟨P, e, he, hmem, hval⟩ :=
      exists_under φ hK C.atInf (CM.mapC φ C).atInf (bcMapInf φ C) hψ w.1
    have hX : algebraMap K₀[X] (Risch.GC.K.OC C.atInf) X ∈ P.asIdeal := by
      rw [hmem, ← xF_eq_algebraMap, bcMapInf_x, xF_eq_algebraMap]
      exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    refine ⟨.inr ⟨P, hX⟩, e, he, fun z => ?_⟩
    have hc' := RingHom.congr_fun (phiInf_bcMap φ C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc'
    simp only [Risch.GC.K.Place.val, hc']
    exact hval _

end Risch.GK.BC
