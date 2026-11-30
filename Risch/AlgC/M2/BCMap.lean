import Risch.GC.K.BaseChange
import Risch.GC.K.DivDefs
import Risch.GC.Div.Defs

/-!
# ADR 0058 part A, S3: the base-change map of function fields (for `divBC`, M2-D10)

`bcMap K C : FF C →+* FF (C.baseChange K)`, `x ↦ x`, `y ↦ y`: `ℚ(x) → K(x)` (`ratBC`) followed by
`AdjoinRoot.lift` at `y` (`f`'s coefficients map to the base change's, `toPolyK_baseChange`). It is the
only ring hom with `x ↦ x`, `y ↦ y` (`bcMap_unique`): a ring hom out of `ℚ(x)` is fixed by `x` (ring
homs out of ℚ agree), and one out of `AdjoinRoot` by the base and the root. So the `ι` of M2-S7a,
M2-S7b is `bcMap`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

lemma mapRingHom_nonZeroDivisors_le :
    nonZeroDivisors ℚ[X] ≤ Submonoid.comap
      ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
      (nonZeroDivisors (RatFunc K)) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  refine (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 ?_
  rw [Polynomial.coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff (Rat.castHom K).injective).2 hp

/-- `ℚ(x) → K(x)`, `x ↦ x`. -/
noncomputable def ratBC : RatFunc ℚ →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
    (mapRingHom_nonZeroDivisors_le K)

lemma ratBC_algebraMap (p : ℚ[X]) :
    ratBC K (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap K[X] (RatFunc K) (p.map (Rat.castHom K)) := by
  have h := RatFunc.liftRingHom_apply_div
    ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
    (mapRingHom_nonZeroDivisors_le K) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

lemma ratBC_X : ratBC K RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratBC_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

lemma toPolyK_baseChange (C : Curve) :
    C.toPolyK.map (ratBC K) = (C.baseChange K).toPolyK := by
  unfold Curve.toPolyK
  rw [Polynomial.map_map, toPoly_baseChange, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => by
    simp only [RingHom.comp_apply, ratBC_algebraMap, Polynomial.coe_mapRingHom]

variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

lemma eval₂_bc_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (ratBC K))
      (yF (C.baseChange K)) C.toPolyK = 0 := by
  rw [← Polynomial.eval₂_map, toPolyK_baseChange]
  exact AdjoinRoot.eval₂_root _

/-- **The base-change map** `FF C → FF (C.baseChange K)`: `x ↦ x`, `y ↦ y`. -/
noncomputable def bcMap : FF C →+* FF (C.baseChange K) :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (ratBC K))
    (yF (C.baseChange K)) (eval₂_bc_root K C)

lemma bcMap_y : bcMap K C (yF C) = yF (C.baseChange K) :=
  AdjoinRoot.lift_root _

lemma bcMap_algebraMap (r : RatFunc ℚ) :
    bcMap K C (algebraMap (RatFunc ℚ) (FF C) r) =
      algebraMap (RatFunc K) (FF (C.baseChange K)) (ratBC K r) :=
  AdjoinRoot.lift_of _

lemma bcMap_x : bcMap K C (xF C) = xF (C.baseChange K) := by
  unfold xF
  rw [bcMap_algebraMap, ratBC_X]

/-- **`bcMap` is the only ring hom with `x ↦ x`, `y ↦ y`.** -/
theorem bcMap_unique (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) : ι = bcMap K C := by
  refine AdjoinRoot.ringHom_ext ?_ (by rw [show AdjoinRoot.root C.toPolyK = yF C from rfl, hy, bcMap_y])
  -- both agree on `ℚ(x)`: a ring hom out of `RatFunc ℚ` is fixed by `X`
  have hpoly : (ι.comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap ℚ[X] (RatFunc ℚ)) =
      ((bcMap K C).comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap ℚ[X] (RatFunc ℚ)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_rat
        ((ι.comp (AdjoinRoot.of C.toPolyK)).comp ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))
        (((bcMap K C).comp (AdjoinRoot.of C.toPolyK)).comp
          ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))) a
    · have hX : (AdjoinRoot.of C.toPolyK) (algebraMap ℚ[X] (RatFunc ℚ) X) = xF C := by
        rw [RatFunc.algebraMap_X]; rfl
      simp only [RingHom.comp_apply, hX, hx, bcMap_x]
  exact IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) hpoly

end Risch.AlgC.M2
