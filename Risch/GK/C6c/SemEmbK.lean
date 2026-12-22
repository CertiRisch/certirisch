import Risch.GK.C6c.SemRes
import Risch.GK.BC.BCMap

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the embedding of `FF(C_{Kᵢ})` in a realization over `K`

Port of `Risch/AlgC/M2/RB/ChainK.lean` (`embRK`, M2-D19; `eval₂_x_ne_zero`, `eval₂_y_baseChange`) and of its value
lemmas (`embRK_poly`, `embRK_y`, `embRK_C`, `embRK_xF`, `embRK_const`, `embRK_bcMap`; `ResDivKPt`, `DescKOver`,
`SemRes4`, `ResDivKRes`) over `K`, with decision 7 (lead, 2026-12-22, §28.53): the curve over `K' = Kᵢ` is `CM.mapC ι
inp.C` for a field hom `ι : K →+* K'` (the run's `presHom`), and `τ : K' →+* Ck` extends the realization's
`algebraMap K Ck` (`hτ`; e.g. `embP`). Internal, unsigned.

* **`embRKK R ι τ hτ`**: `FF (CM.mapC ι inp.C) →+* L`, `x ↦ R.x`, `y ↦ R.y`, `c ↦ τ c`;
* `embRKK_poly`, `embRKK_C`, `embRKK_const`, `embRKK_y`, `embRKK_xF`;
* `embRKK_bcMap`: `embRKK ∘ bcMap ι = phiK R hC`.

M2-D20's `DOverK` at `Kᵢ` is the generic `DOverG (embRKK R ι τ hτ)` (C6c's `SemTorsDesc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K')
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)

/-- `x ↦ R.x` through `τ` sends nonzero polynomials over `K'` to nonzero values. -/
lemma eval₂_x_ne_zeroK (τ : K' →+* Ck) {p : K'[X]} (hp : p ≠ 0) : p.eval₂ ((algebraMap Ck L).comp τ) R.x ≠ 0 := by
  have h := R.aeval_x_ne_zero_Ck (p := p.map τ) ((Polynomial.map_ne_zero_iff τ.injective).2 hp)
  rwa [aeval_def, eval₂_map] at h

/-- The mapped curve's polynomial vanishes at `R.y` (through `x ↦ R.x`, `τ`), when `τ` extends `algebraMap K Ck`. -/
lemma eval₂_y_mapC (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) :
    (CM.mapC ι inp.C).toPoly.eval₂ (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x) R.y = 0 := by
  rw [Risch.GK.BC.toPoly_mapC, eval₂_map]
  convert R.curve using 2
  ext q
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, coe_eval₂RingHom, eval₂_map, eval₂_C, hτ,
      ← IsScalarTower.algebraMap_apply]
  · simp

variable [Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]

/-- **M2-D19 over `K` (`embRKK`).** The embedding of `FF(C_{K'})` through `τ` (`x ↦ R.x`, `y ↦ R.y`, `c ↦ τ c`). -/
noncomputable def embRKK (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) : FF (CM.mapC ι inp.C) →+* L :=
  AdjoinRoot.lift
    (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
      (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zeroK R τ (nonZeroDivisors.ne_zero hp))))
    R.y (by
      rw [Curve.toPolyK, eval₂_map]
      have hc : (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zeroK R τ
            (nonZeroDivisors.ne_zero hp)))).comp (algebraMap K'[X] (RatFunc K')) =
            Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x := by
        refine RingHom.ext fun q => ?_
        have := RatFunc.liftRingHom_apply_div (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zeroK R τ
            (nonZeroDivisors.ne_zero hp))) q 1
        rw [map_one, div_one, map_one, div_one] at this
        exact this
      rw [hc]
      exact eval₂_y_mapC ι R τ hτ)

variable (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k)

lemma embRKK_poly (q : K'[X]) :
    embRKK ι R τ hτ (algebraMap K'[X] (FF (CM.mapC ι inp.C)) q) = q.eval₂ ((algebraMap Ck L).comp τ) R.x := by
  rw [IsScalarTower.algebraMap_apply K'[X] (RatFunc K') (FF (CM.mapC ι inp.C))]
  unfold embRKK
  rw [show algebraMap (RatFunc K') (FF (CM.mapC ι inp.C)) = AdjoinRoot.of _ from rfl, AdjoinRoot.lift_of]
  have := RatFunc.liftRingHom_apply_div (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
    (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zeroK R τ (nonZeroDivisors.ne_zero hp))) q 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma embRKK_y : embRKK ι R τ hτ (yF (CM.mapC ι inp.C)) = R.y := AdjoinRoot.lift_root _

lemma embRKK_C (c : K') :
    embRKK ι R τ hτ (algebraMap K'[X] (FF (CM.mapC ι inp.C)) (Polynomial.C c)) = algebraMap Ck L (τ c) := by
  rw [embRKK_poly, eval₂_C, RingHom.comp_apply]

lemma embRKK_const (c : K') :
    embRKK ι R τ hτ (algebraMap K' (FF (CM.mapC ι inp.C)) c) = algebraMap Ck L (τ c) := by
  rw [IsScalarTower.algebraMap_apply K' K'[X] (FF (CM.mapC ι inp.C)), Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, embRKK_C]

lemma embRKK_xF : embRKK ι R τ hτ (xF (CM.mapC ι inp.C)) = R.x := by
  rw [Risch.GC.K.xF_eq_algebraMap, embRKK_poly, eval₂_X]

lemma embRKK_ne_zero {a : FF (CM.mapC ι inp.C)} (ha : a ≠ 0) : embRKK ι R τ hτ a ≠ 0 :=
  (map_ne_zero_iff _ (embRKK ι R τ hτ).injective).2 ha

variable [Differential K] [Fact (∀ c : K, c′ = 0)] [Fact (Irreducible inp.C.toPolyK)]

/-- **`embRKK ∘ bcMap ι = phiK`** (`ffHom_ext`: both send `x ↦ R.x`, `y ↦ R.y`, and agree on `K` by `hτ`). -/
lemma embRKK_bcMap (hC : CHypK inp.C) (z : FF inp.C) :
    embRKK ι R τ hτ (Risch.GK.BC.bcMap ι inp.C z) = phiK R hC z := by
  have h : (embRKK ι R τ hτ).comp (Risch.GK.BC.bcMap ι inp.C) = phiK R hC := by
    refine Risch.GK.BC.ffHom_ext inp.C _ _ (fun a => ?_) ?_ ?_
    · rw [RingHom.comp_apply, Risch.GK.BC.bcMap_const, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, embRKK_C, hτ, phiK_const]
    · rw [RingHom.comp_apply, Risch.GK.BC.bcMap_x, embRKK_xF, Risch.GC.K.xF_eq_algebraMap, phiK_alg, aeval_X]
    · rw [RingHom.comp_apply, Risch.GK.BC.bcMap_y, embRKK_y, phiK_yF]
  exact DFunLike.congr_fun h z

end Risch.GK.C6c
