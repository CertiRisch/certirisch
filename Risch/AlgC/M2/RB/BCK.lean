import Risch.AlgC.M2.BCMap
import Risch.GC.K.InfLocal

/-!
# ADR 0058 part B, B5: the relative base-change map `FF C → FF C'` along `ι : K →+* K'` (M2-S7Ke)

Part A's `BCMap.lean` one level up (ℚ → `K` becomes `K → K'`): `ratBCK ι : K(x) → K'(x)`,
`curveMap ι C` (the curve with coefficients mapped by `ι`; `C.baseChange K` is `curveMap` at the cast),
`bcMapK ι C : FF C → FF (curveMap ι C)` (`x ↦ x`, `y ↦ y`, `c ↦ ι c`), its uniqueness
(`ffHom_extK`: a ring hom out of `FF C` is fixed by `x`, `y` and the constants), and the same on the
charts at infinity (`bcMapInfK`, `phiInf_bcMapK`).

**M2-S7Ke `exists_bcMapK`** (signed text verbatim): `C'` is `curveMap ι C` by `hC`, and `bcMapK`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC

set_option linter.unusedSectionVars false

section RatBC

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K')

lemma mapRingHom_nonZeroDivisors_leK :
    nonZeroDivisors K[X] ≤ Submonoid.comap
      ((algebraMap K'[X] (RatFunc K')).comp (Polynomial.mapRingHom ι))
      (nonZeroDivisors (RatFunc K')) :=
  Risch.GK.BC.mapRingHom_nonZeroDivisors_le ι

/-- `K(x) → K'(x)`, `x ↦ x`, `c ↦ ι c`. -/
noncomputable def ratBCK : RatFunc K →+* RatFunc K' :=
  RatFunc.liftRingHom ((algebraMap K'[X] (RatFunc K')).comp (Polynomial.mapRingHom ι))
    (mapRingHom_nonZeroDivisors_leK ι)

lemma ratBCK_algebraMap (p : K[X]) :
    ratBCK ι (algebraMap K[X] (RatFunc K) p) = algebraMap K'[X] (RatFunc K') (p.map ι) :=
  Risch.GK.BC.ratBC_algebraMap ι p

lemma ratBCK_X : ratBCK ι RatFunc.X = RatFunc.X :=
  Risch.GK.BC.ratBC_X ι

lemma ratBCK_C (c : K) : ratBCK ι (RatFunc.C c) = RatFunc.C (ι c) := by
  rw [← RatFunc.algebraMap_C, ratBCK_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

/-- The curve with coefficients mapped by `ι`. -/
def curveMap (C : Curve K) : Curve K' := ⟨C.n, C.low.map (CPolynomial.mapRingHom ι)⟩

lemma curve_eq_curveMap (C : Curve K) (C' : Curve K')
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) : C' = curveMap ι C := by
  cases C'
  simp only [curveMap, Curve.mk.injEq]
  exact hC

lemma toPoly_curveMap (C : Curve K) :
    (curveMap ι C).toPoly = C.toPoly.map (Polynomial.mapRingHom ι) :=
  Risch.GK.BC.toPoly_mapC ι C

lemma toPolyK_curveMap (C : Curve K) :
    C.toPolyK.map (ratBCK ι) = (curveMap ι C).toPolyK :=
  Risch.GK.BC.toPolyK_mapC ι C

lemma natDegree_mapRingHomK (f : Poly K) :
    (CPolynomial.mapRingHom ι f).natDegree = f.natDegree :=
  Risch.GK.BC.natDegree_mapRingHom ι f

lemma coeff_mapRingHomK (f : Poly K) (i : ℕ) :
    (CPolynomial.mapRingHom ι f).coeff i = ι (f.coeff i) :=
  Risch.GK.BC.coeff_mapRingHom ι f i

lemma mapRingHom_eq_zero_iffK (a : Poly K) : CPolynomial.mapRingHom ι a = 0 ↔ a = 0 :=
  Risch.GK.BC.mapRingHom_eq_zero_iff ι a

lemma infExp_curveMap (C : Curve K) : (curveMap ι C).infExp = C.infExp :=
  Risch.GK.BC.infExp_mapC ι C

lemma recip_mapK (a : Poly K) (k : ℕ) :
    recip (CPolynomial.mapRingHom ι a) k = CPolynomial.mapRingHom ι (recip a k) :=
  Risch.GK.BC.recip_map ι a k

/-- The chart at infinity commutes with `curveMap`. -/
lemma atInf_curveMap (C : Curve K) : (curveMap ι C).atInf = curveMap ι C.atInf :=
  Risch.GK.BC.atInf_mapC ι C

end RatBC

section BCMapK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (curveMap ι C).toPolyK)]

lemma eval₂_bcK_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K') (FF (curveMap ι C))).comp (ratBCK ι))
      (yF (curveMap ι C)) C.toPolyK = 0 := by
  rw [← Polynomial.eval₂_map, toPolyK_curveMap]
  exact AdjoinRoot.eval₂_root _

/-- **The relative base-change map** `FF C → FF (curveMap ι C)`: `x ↦ x`, `y ↦ y`, `c ↦ ι c`. -/
noncomputable def bcMapK : FF C →+* FF (curveMap ι C) :=
  AdjoinRoot.lift ((algebraMap (RatFunc K') (FF (curveMap ι C))).comp (ratBCK ι))
    (yF (curveMap ι C)) (eval₂_bcK_root ι C)

lemma bcMapK_y : bcMapK ι C (yF C) = yF (curveMap ι C) :=
  AdjoinRoot.lift_root _

lemma bcMapK_algebraMap (r : RatFunc K) :
    bcMapK ι C (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF (curveMap ι C)) (ratBCK ι r) :=
  AdjoinRoot.lift_of _

lemma bcMapK_x : bcMapK ι C (xF C) = xF (curveMap ι C) := by
  unfold xF
  rw [bcMapK_algebraMap, ratBCK_X]

lemma bcMapK_const (c : K) :
    bcMapK ι C (algebraMap K (FF C) c) = algebraMap K' (FF (curveMap ι C)) (ι c) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), bcMapK_algebraMap,
    IsScalarTower.algebraMap_apply K' (RatFunc K') (FF (curveMap ι C))]
  congr 1
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratBCK_C]

omit [Fact (Irreducible (curveMap ι C).toPolyK)] in
/-- A ring hom out of `FF C` is fixed by the images of `x`, `y` and the constants. -/
theorem ffHom_extK {T : Type*} [Semiring T] (ψ₁ ψ₂ : FF C →+* T) (hx : ψ₁ (xF C) = ψ₂ (xF C))
    (hy : ψ₁ (yF C) = ψ₂ (yF C))
    (hc : ∀ c : K, ψ₁ (algebraMap K (FF C) c) = ψ₂ (algebraMap K (FF C) c)) : ψ₁ = ψ₂ :=
  Risch.GK.BC.ffHom_ext C ψ₁ ψ₂ (fun a => by simp only [Risch.GK.BC.const_eq]; exact hc a) hx hy

/-- **`bcMapK` is the only ring hom with `x ↦ x`, `y ↦ y`, `c ↦ ι c`.** -/
theorem bcMapK_unique (ιF : FF C →+* FF (curveMap ι C)) (hx : ιF (xF C) = xF (curveMap ι C))
    (hy : ιF (yF C) = yF (curveMap ι C))
    (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF (curveMap ι C)) (ι c)) :
    ιF = bcMapK ι C :=
  ffHom_extK C _ _ (by rw [hx, bcMapK_x]) (by rw [hy, bcMapK_y])
    (fun c => by rw [hc, bcMapK_const])

lemma eval₂_bcInfK_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K') (FF (curveMap ι C).atInf)).comp (ratBCK ι))
      (yF (curveMap ι C).atInf) C.atInf.toPolyK = 0 := by
  rw [← Polynomial.eval₂_map, toPolyK_curveMap, ← atInf_curveMap]
  exact AdjoinRoot.eval₂_root _

/-- **The relative base-change map on the charts at infinity.** -/
noncomputable def bcMapInfK : FF C.atInf →+* FF (curveMap ι C).atInf :=
  AdjoinRoot.lift ((algebraMap (RatFunc K') (FF (curveMap ι C).atInf)).comp (ratBCK ι))
    (yF (curveMap ι C).atInf) (eval₂_bcInfK_root ι C)

lemma bcMapInfK_y : bcMapInfK ι C (yF C.atInf) = yF (curveMap ι C).atInf :=
  AdjoinRoot.lift_root _

lemma bcMapInfK_algebraMap (r : RatFunc K) :
    bcMapInfK ι C (algebraMap (RatFunc K) (FF C.atInf) r) =
      algebraMap (RatFunc K') (FF (curveMap ι C).atInf) (ratBCK ι r) :=
  AdjoinRoot.lift_of _

lemma bcMapInfK_x : bcMapInfK ι C (xF C.atInf) = xF (curveMap ι C).atInf := by
  unfold xF
  rw [bcMapInfK_algebraMap, ratBCK_X]

lemma bcMapInfK_const (c : K) :
    bcMapInfK ι C (algebraMap K (FF C.atInf) c) = algebraMap K' (FF (curveMap ι C).atInf) (ι c) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C.atInf), bcMapInfK_algebraMap,
    IsScalarTower.algebraMap_apply K' (RatFunc K') (FF (curveMap ι C).atInf)]
  congr 1
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratBCK_C]

/-- **`bcMapK` and the charts at infinity commute** (`phiInf` on both sides). -/
theorem phiInf_bcMapK :
    (Risch.GC.K.phiInf (curveMap ι C)).toRingHom.comp (bcMapK ι C) =
      (bcMapInfK ι C).comp (Risch.GC.K.phiInf C).toRingHom :=
  haveI : Fact (Irreducible (CM.mapC ι C).toPolyK) := ‹Fact (Irreducible (curveMap ι C).toPolyK)›
  Risch.GK.BC.phiInf_bcMap ι C

end BCMapK

/-- **M2-S7Ke (new; `bcMap` (part A) relative to `K ⊆ K'`; the confirmation's nit: the map that
M2-S7Kc and M2-S7Kd quantify over exists, so `divBCK_spec`'s pin is unconditional).** With `C'` the
curve whose coefficients are `C`'s mapped by `ι`, the coefficient map `FF C → FF C'` (`ι` on
constants, `x ↦ x`, `y ↦ y`). -/
theorem exists_bcMapK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) :
    ∃ ιF : FF C →+* FF C', ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧
      ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c) := by
  obtain rfl := curve_eq_curveMap ι C C' hC
  exact ⟨bcMapK ι C, bcMapK_x ι C, bcMapK_y ι C, bcMapK_const ι C⟩

end Risch.AlgC.M2
