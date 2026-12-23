import Risch.GK.BC.Data
import Risch.GC.K.DivDefs
import Risch.GC.K.InfLocal

/-!
# ADR 0065 GK group 4: the base-change map of function fields along `φ : K₀ →+* K`

Generic form of `Risch/AlgC/M2/BCMap.lean` (decision: base change written over a general `φ`, the ℚ results its
instances at `φ = Rat.castHom K`): `ratBC φ : K₀(x) →+* K(x)`, `bcMap φ C : FF C →+* FF (mapC φ C)` (`x ↦ x`,
`y ↦ y`), `bcMapInf φ C` on the charts at infinity, and `phiInf_bcMap`.

The one ℚ-specific step of the ℚ file — a ring hom out of `ℚ` is unique (`RingHom.ext_rat`), used in
`bcMap_unique`/`ffHom_ext_Q` — becomes a hypothesis: the two homs agree on the constants `K₀` (`ffHom_ext`,
`bcMap_unique`). The ℚ lemmas discharge it by `RingHom.ext_rat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC

open Polynomial CompPoly Risch.GC

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)

lemma mapRingHom_nonZeroDivisors_le :
    nonZeroDivisors K₀[X] ≤ Submonoid.comap
      ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom φ))
      (nonZeroDivisors (RatFunc K)) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  refine (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 ?_
  rw [Polynomial.coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff φ.injective).2 hp

/-- `K₀(x) → K(x)`, `x ↦ x`. -/
noncomputable def ratBC : RatFunc K₀ →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom φ))
    (mapRingHom_nonZeroDivisors_le φ)

lemma ratBC_algebraMap (p : K₀[X]) :
    ratBC φ (algebraMap K₀[X] (RatFunc K₀) p) = algebraMap K[X] (RatFunc K) (p.map φ) := by
  have h := RatFunc.liftRingHom_apply_div
    ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom φ)) (mapRingHom_nonZeroDivisors_le φ) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

lemma ratBC_X : ratBC φ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratBC_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

lemma toPoly_mapC (C : Curve K₀) : (CM.mapC φ C).toPoly = C.toPoly.map (Polynomial.mapRingHom φ) := by
  simp only [Curve.toPoly, CM.mapC, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (0 : Poly K) = CM.pm φ 0 := (map_zero _).symm
  rw [CM.LM, h0, List.getD_map, CM.pm, CPolynomial.toPoly_mapRingHom]
  rfl

lemma toPolyK_mapC (C : Curve K₀) : C.toPolyK.map (ratBC φ) = (CM.mapC φ C).toPolyK := by
  unfold Curve.toPolyK
  rw [Polynomial.map_map, toPoly_mapC, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => by simp only [RingHom.comp_apply, ratBC_algebraMap, Polynomial.coe_mapRingHom]

variable (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]

lemma eval₂_bc_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K) (FF (CM.mapC φ C))).comp (ratBC φ))
      (yF (CM.mapC φ C)) C.toPolyK = 0 := by
  rw [← Polynomial.eval₂_map, toPolyK_mapC]
  exact AdjoinRoot.eval₂_root _

/-- **The base-change map** `FF C → FF (mapC φ C)`: `x ↦ x`, `y ↦ y`. -/
noncomputable def bcMap : FF C →+* FF (CM.mapC φ C) :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (CM.mapC φ C))).comp (ratBC φ)) (yF (CM.mapC φ C))
    (eval₂_bc_root φ C)

lemma bcMap_y : bcMap φ C (yF C) = yF (CM.mapC φ C) := AdjoinRoot.lift_root _

lemma bcMap_algebraMap (r : RatFunc K₀) :
    bcMap φ C (algebraMap (RatFunc K₀) (FF C) r) = algebraMap (RatFunc K) (FF (CM.mapC φ C)) (ratBC φ r) :=
  AdjoinRoot.lift_of _

lemma bcMap_x : bcMap φ C (xF C) = xF (CM.mapC φ C) := by
  unfold xF
  rw [bcMap_algebraMap, ratBC_X]

lemma bcMap_const (a : K₀) :
    bcMap φ C (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C)) (algebraMap K[X] (RatFunc K) (Polynomial.C (φ a))) := by
  rw [bcMap_algebraMap, ratBC_algebraMap, Polynomial.map_C]

omit [Fact (Irreducible (CM.mapC φ C).toPolyK)] in
/-- **A ring hom out of `FF C` is fixed by the images of the constants, `x` and `y`** (ℚ's `ffHom_ext_Q`, whose
constants are automatic). -/
theorem ffHom_ext {T : Type*} [Semiring T] (ψ₁ ψ₂ : FF C →+* T)
    (hc : ∀ a : K₀, ψ₁ (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      ψ₂ (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))))
    (hx : ψ₁ (xF C) = ψ₂ (xF C)) (hy : ψ₁ (yF C) = ψ₂ (yF C)) : ψ₁ = ψ₂ := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  have hpoly : (ψ₁.comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap K₀[X] (RatFunc K₀)) =
      (ψ₂.comp (AdjoinRoot.of C.toPolyK)).comp (algebraMap K₀[X] (RatFunc K₀)) := by
    refine Polynomial.ringHom_ext (fun a => hc a) ?_
    have hX : (AdjoinRoot.of C.toPolyK) (algebraMap K₀[X] (RatFunc K₀) X) = xF C := by
      rw [RatFunc.algebraMap_X]; rfl
    simp only [RingHom.comp_apply, hX, hx]
  exact IsLocalization.ringHom_ext (nonZeroDivisors K₀[X]) hpoly

/-- **`bcMap` is the only ring hom with `x ↦ x`, `y ↦ y` agreeing with `φ` on the constants.** -/
theorem bcMap_unique (ι : FF C →+* FF (CM.mapC φ C))
    (hc : ∀ a : K₀, ι (algebraMap (RatFunc K₀) (FF C) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C)) (algebraMap K[X] (RatFunc K) (Polynomial.C (φ a))))
    (hx : ι (xF C) = xF (CM.mapC φ C)) (hy : ι (yF C) = yF (CM.mapC φ C)) : ι = bcMap φ C :=
  ffHom_ext C ι (bcMap φ C) (fun a => by rw [hc, bcMap_const]) (by rw [hx, bcMap_x]) (by rw [hy, bcMap_y])

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] in
lemma mapRingHom_eq_zero_iff (a : Poly K₀) : CPolynomial.mapRingHom φ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply CPolynomial.toPoly_injective
    have := congrArg CPolynomial.toPoly h
    rw [CPolynomial.toPoly_mapRingHom] at this
    rw [CPolynomial.toPoly_zero] at this ⊢
    exact (Polynomial.map_eq_zero_iff φ.injective).1 this
  · rintro rfl; exact map_zero _

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] in
lemma infExp_mapC : (CM.mapC φ C).infExp = C.infExp := by
  unfold Curve.infExp CM.mapC
  simp only
  congr 1
  funext acc i
  have h0 : (0 : Poly K) = CPolynomial.mapRingHom φ 0 := (map_zero _).symm
  rw [CM.LM, CM.pm, h0, List.getD_map, natDegree_mapRingHom, ← h0]
  simp only [beq_iff_eq, mapRingHom_eq_zero_iff]

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] in
lemma recip_map (a : Poly K₀) (k : ℕ) :
    recip (CPolynomial.mapRingHom φ a) k = CPolynomial.mapRingHom φ (recip a k) := by
  unfold recip
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, coeff_mapRingHom, pCK, pXK,
    CPolynomial.mapRingHom_C, CPolynomial.mapRingHom_X]

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] in
/-- The chart at infinity commutes with base change. -/
lemma atInf_mapC : (CM.mapC φ C).atInf = CM.mapC φ C.atInf := by
  unfold Curve.atInf
  rw [infExp_mapC]
  simp only [CM.mapC, CM.LM, CM.pm, List.map_map, Curve.mk.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  have h0 : (0 : Poly K) = CPolynomial.mapRingHom φ 0 := (map_zero _).symm
  simp only [Function.comp_apply]
  rw [h0, List.getD_map, recip_map]

lemma eval₂_bcInf_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf)).comp (ratBC φ))
      (yF (CM.mapC φ C).atInf) C.atInf.toPolyK = 0 := by
  rw [← Polynomial.eval₂_map, toPolyK_mapC, ← atInf_mapC]
  exact AdjoinRoot.eval₂_root _

/-- **The base-change map on the charts at infinity** `FF C.atInf → FF (mapC φ C).atInf`. -/
noncomputable def bcMapInf : FF C.atInf →+* FF (CM.mapC φ C).atInf :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf)).comp (ratBC φ))
    (yF (CM.mapC φ C).atInf) (eval₂_bcInf_root φ C)

lemma bcMapInf_y : bcMapInf φ C (yF C.atInf) = yF (CM.mapC φ C).atInf := AdjoinRoot.lift_root _

lemma bcMapInf_x : bcMapInf φ C (xF C.atInf) = xF (CM.mapC φ C).atInf := by
  unfold xF
  exact (AdjoinRoot.lift_of (eval₂_bcInf_root φ C) (x := RatFunc.X)).trans
    (by rw [RingHom.comp_apply, ratBC_X])

lemma bcMapInf_const (a : K₀) :
    bcMapInf φ C (algebraMap (RatFunc K₀) (FF C.atInf) (algebraMap K₀[X] (RatFunc K₀) (Polynomial.C a))) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf) (algebraMap K[X] (RatFunc K) (Polynomial.C (φ a))) := by
  exact (AdjoinRoot.lift_of (eval₂_bcInf_root φ C)).trans (by rw [RingHom.comp_apply, ratBC_algebraMap, Polynomial.map_C])

lemma const_eq {L : Type} [Field L] [DecidableEq L] (D : Curve L) (a : L) :
    algebraMap (RatFunc L) (FF D) (algebraMap L[X] (RatFunc L) (Polynomial.C a)) = algebraMap L (FF D) a := by
  rw [IsScalarTower.algebraMap_apply L (RatFunc L) (FF D), RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **`bcMap` and the charts at infinity commute** (`phiInf` on both sides). -/
theorem phiInf_bcMap [Fact (Irreducible C.atInf.toPolyK)] [Fact (Irreducible (CM.mapC φ C).atInf.toPolyK)] :
    (Risch.GC.K.phiInf (CM.mapC φ C)).toRingHom.comp (bcMap φ C) =
      (bcMapInf φ C).comp (Risch.GC.K.phiInf C).toRingHom := by
  refine ffHom_ext C _ _ (fun a => ?_) ?_ ?_
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, bcMap_const]
    rw [const_eq, Risch.GC.K.phiInf_const, const_eq, Risch.GC.K.phiInf_const, ← const_eq (D := C.atInf),
      bcMapInf_const, const_eq]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, bcMap_x,
      Risch.GC.K.phiInf_xF, map_inv₀, bcMapInf_x]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, bcMap_y,
      Risch.GC.K.phiInf_yF, map_mul, map_inv₀, map_pow, bcMapInf_x, bcMapInf_y, infExp_mapC]

end Risch.GK.BC
