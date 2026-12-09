import Risch.AlgC.M4.Step56d
import Risch.AlgC.M4.Lemma34

/-!
# ADR 0062 PK′, step 6 (part e): the sheets over `x_A` as embeddings `FF C → L((s))`

For a field `L`, `φ : K →+* L` and `ξ ∈ L`: `shPoly q = q(ξ + s)`, `ι₀ : K(x) → L((s))` (`x ↦ ξ + s`), and for a
branch `Y ∈ L⟦s⟧` of `F^φ(ξ + s, Y) = 0` the sheet `FF C → L((s))`, `y ↦ Y`. On `R = K[x][y]/F` it is
`Q ↦ Q(ξ + s, Y(s))`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

section Sheets

variable {K : Type} [Field K] {L : Type} [Field L] (φ : K →+* L) (ξ : L)

/-- `q ↦ q(ξ + s)`. -/
noncomputable def shPoly : K[X] →+* PowerSeries L :=
  eval₂RingHom (PowerSeries.C.comp φ) (PowerSeries.C ξ + PowerSeries.X)

theorem shPoly_eq_coe (q : K[X]) :
    shPoly φ ξ q = (((q.map φ).comp (X + Polynomial.C ξ) : L[X]) : PowerSeries L) := by
  have : shPoly φ ξ = (Polynomial.coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C ξ))).comp
      (mapRingHom φ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [shPoly]
    · simp [shPoly, add_comm]
  rw [this]; rfl

theorem shPoly_ne_zero (q : K[X]) (hq : q ≠ 0) : shPoly φ ξ q ≠ 0 := by
  rw [shPoly_eq_coe, Ne, Polynomial.coe_eq_zero_iff, comp_X_add_C_eq_zero_iff]
  exact (Polynomial.map_ne_zero_iff φ.injective).2 hq

/-- `x ↦ ξ + s` on `K(x)`. -/
noncomputable def iota0 : RatFunc K →+* LaurentSeries L :=
  RatFunc.liftRingHom ((HahnSeries.ofPowerSeries ℤ L).comp (shPoly φ ξ)) (by
    intro q hq
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 (shPoly_ne_zero φ ξ q hq))

theorem iota0_algebraMap (q : K[X]) :
    iota0 φ ξ (algebraMap K[X] (RatFunc K) q) = HahnSeries.ofPowerSeries ℤ L (shPoly φ ξ q) := by
  have := RatFunc.liftRingHom_apply_div ((HahnSeries.ofPowerSeries ℤ L).comp (shPoly φ ξ)) (by
    intro q hq
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 (shPoly_ne_zero φ ξ q hq)) q 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

theorem iota0_comp : (iota0 φ ξ).comp (algebraMap K[X] (RatFunc K)) =
    (HahnSeries.ofPowerSeries ℤ L).comp (shPoly φ ξ) :=
  RingHom.ext fun q => iota0_algebraMap φ ξ q

theorem eval₂_shPoly (Q : K[X][X]) (Y : PowerSeries L) :
    eval₂ (shPoly φ ξ) Y Q = evalSerL (Q.map (mapRingHom φ)) (PowerSeries.C ξ + PowerSeries.X) Y := by
  rw [evalSerL, Polynomial.map_map, eval_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [shPoly]

variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (C : Curve K') [Fact (Irreducible C.toPolyK)]
  (φ' : K' →+* L)

/-- The sheet through a branch `Y`. -/
noncomputable def sheetL (Y : PowerSeries L)
    (hY : evalSerL (C.toPoly.map (mapRingHom φ')) (PowerSeries.C ξ + PowerSeries.X) Y = 0) :
    FF C →+* LaurentSeries L :=
  AdjoinRoot.lift (iota0 φ' ξ) (HahnSeries.ofPowerSeries ℤ L Y) (by
    rw [Curve.toPolyK, eval₂_map, iota0_comp, ← hom_eval₂, eval₂_shPoly, hY, map_zero])

omit [DecidableEq K'] [CharZero K'] in
theorem sheetL_algebraMap (Y : PowerSeries L)
    (hY : evalSerL (C.toPoly.map (mapRingHom φ')) (PowerSeries.C ξ + PowerSeries.X) Y = 0) (r : RatFunc K') :
    sheetL ξ C φ' Y hY (algebraMap (RatFunc K') (FF C) r) = iota0 φ' ξ r :=
  AdjoinRoot.lift_of _

omit [DecidableEq K'] [CharZero K'] in
theorem sheetL_yF (Y : PowerSeries L)
    (hY : evalSerL (C.toPoly.map (mapRingHom φ')) (PowerSeries.C ξ + PowerSeries.X) Y = 0) :
    sheetL ξ C φ' Y hY (yF C) = HahnSeries.ofPowerSeries ℤ L Y :=
  AdjoinRoot.lift_root _

/-- On `R`: `Q ↦ Q(ξ + s, Y(s))`. -/
theorem sheetL_toFFK (Y : PowerSeries L)
    (hY : evalSerL (C.toPoly.map (mapRingHom φ')) (PowerSeries.C ξ + PowerSeries.X) Y = 0) (Q : K'[X][X]) :
    sheetL ξ C φ' Y hY (toFFK C (AdjoinRoot.mk C.toPoly Q)) =
      HahnSeries.ofPowerSeries ℤ L (evalSerL (Q.map (mapRingHom φ')) (PowerSeries.C ξ + PowerSeries.X) Y) := by
  rw [toFFK, AdjoinRoot.lift_mk, hom_eval₂, ← eval₂_shPoly, hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply K'[X] (RatFunc K') (FF C), sheetL_algebraMap, iota0_algebraMap]
  · exact sheetL_yF ξ C φ' Y hY

end Sheets

end Risch.AlgC.M4
