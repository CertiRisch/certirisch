import Risch.AlgC.M2.DivBC
import Risch.AlgC.M2.Under

/-!
# ADR 0058 part A, S3: every place of the base change lies over a place of `C` (M2-S7a)

**M2-S7a `exists_place_over`** (`K` algebraic over ℚ): at a finite place, `exists_under` for `bcMap`;
at an infinite place, `exists_under` for `bcMapInf` on the charts at infinity (`phiInf_bcMap`), whose
contraction contains `t = 1/x` (so it is an infinite place of `C`).
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

lemma xF_eq_algebraMapK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] :
    xF D = algebraMap (Risch.GC.K.OC D) (FF D) (algebraMap K[X] (Risch.GC.K.OC D) X) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF D),
    RatFunc.algebraMap_X]
  rfl

/-- **M2-S7a (new; every place of the base change lies over a place of `C`, review M-5).** `ι` is
the map `FF C → FF (C.baseChange K)` with `x ↦ x`, `y ↦ y` (unique: a ring map out of a field of
characteristic 0 fixes ℚ). `Q` lies over `P` with index `e` iff `v_Q ∘ ι = v_P^e`. `K` algebraic over ℚ (confirmation M-A2: for
`K = ℚ(t)` a place over `x − t` is trivial on `ℚ(C)`). -/
theorem exists_place_over (K : Type) [Field K] [DecidableEq K] [CharZero K]
    (hK : Algebra.IsAlgebraic ℚ K) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) (Q : Risch.GC.K.Place (C.baseChange K)) :
    ∃ (P : Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e := by
  rw [bcMap_unique K C ι hx hy]
  rcases Q with v | w
  · obtain ⟨P, e, he, -, hval⟩ := exists_under hK C (C.baseChange K) (bcMap K C)
      (bcMap_algebraMap K C) v
    exact ⟨.inl P, e, he, hval⟩
  · have hψ : ∀ r : RatFunc ℚ, bcMapInf K C (algebraMap (RatFunc ℚ) (FF C.atInf) r) =
        algebraMap (RatFunc K) (FF (C.baseChange K).atInf) (ratBC K r) := fun r =>
      AdjoinRoot.lift_of (eval₂_bcInf_root K C)
    obtain ⟨P, e, he, hmem, hval⟩ := exists_under hK C.atInf (C.baseChange K).atInf (bcMapInf K C) hψ w.1
    have hX : algebraMap ℚ[X] (OC C.atInf) X ∈ P.asIdeal := by
      rw [hmem, ← xF_eq_algebraMap, bcMapInf_x, xF_eq_algebraMapK]
      exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    refine ⟨.inr ⟨P, hX⟩, e, he, fun z => ?_⟩
    have hc := RingHom.congr_fun (phiInf_bcMap K C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc
    simp only [Risch.GC.K.Place.val, Place.val, hc]
    exact hval _

end Risch.AlgC.M2
