import Risch.GK.GCInt.Places
import Risch.Algebraic.Generic.GCInt.Family
import Risch.Algebraic.Generic.GCInt.PlaceOf

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI2: a place of `L` from series data

Ported from `Risch/GCInt/PlaceOf.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

Given `s ∈ Ck((t))` transcendental over `Ck` and `yp` with `f(s, yp) = 0`, the substitution
`x ↦ s`, `y ↦ yp` is a ring hom `φ : L → Ck((t))` (`L = Kc′(y)`, `f` the minimal polynomial of `y`
over `Kc′ = Ck(x)`: `GReal.minpoly_y`), and `ld ∘ φ = (φ ∘ ′)·ld s` (`deriv_eq_of_adjoin` on
`{x, y}`, the value at `y` by the bivariate chain rule on both sides). So `(φ, ld s)` is a `DPlace`.

Base-specific (recorded for the integrator spike): the construction uses `L = Ck(x)[Y]/(f)`, i.e.
GReal's `deg` and `gen`; the `DPlace` it produces is base-agnostic.
-/

set_option autoImplicit false

universe u

open Polynomial
open scoped Differential Risch

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (C_eq_algebraMap DPlace IsTransc.ld_ne_zero ofPowerSeries_shift)

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.Hyp Risch.Hyp.Laurent
open Risch.GC

/-- Ring homs between `K`-algebras commute with evaluating `P ∈ K[X][Y]`. -/
lemma map_eval₂₂ {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (g : A →+* B)
    (hg : g.comp (algebraMap K A) = algebraMap K B) (P : K[X][X]) (a b : A) :
    g (P.eval₂ (Polynomial.eval₂RingHom (algebraMap K A) a) b) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K B) (g a)) (g b) := by
  rw [hom_eval₂]
  congr 1
  refine Polynomial.ringHom_ext (fun q => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact congrArg (· q) hg
  · simp

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-! ## The substitution `x ↦ s`, `y ↦ yp` -/

omit [IsAlgClosed Ck] [CharZero Ck] in
lemma algebraMap_laurent_K (q : K) :
    algebraMap K (LaurentSeries Ck) q = algebraMap Ck (LaurentSeries Ck) (algebraMap K Ck q) := by
  rw [laurent_algebraMap_K, HahnSeries.algebraMap_apply' ℤ, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

lemma ld_algebraMap_rat (q : K) : ld (algebraMap K (LaurentSeries Ck) q) = 0 := by
  rw [algebraMap_laurent_K, ld_C]

/-- `f_y(x, y) ≠ 0` in `L` (`f` is separable: the minimal polynomial of `y`, characteristic 0). -/
lemma GReal.fy_ne_zero :
    (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K L) R.x) R.y ≠ 0 := by
  have hsep : (minpoly R.Kx R.y).Separable :=
    (minpoly.irreducible R.y_isIntegral).separable
  have h := hsep.aeval_derivative_ne_zero (minpoly.aeval R.Kx R.y)
  rwa [R.minpoly_y, GReal.fK, derivative_map, aeval_def, eval₂_map,
    show (algebraMap R.Kx L).comp R.σ = Polynomial.eval₂RingHom (algebraMap K L) R.x from
      RingHom.ext fun p => R.σ_val p] at h

/-- The implicit derivative with the derivation as a value: `f_x(x,y)·x′ + f_y(x,y)·y′ = 0`
(no use of `x′ = 1`; §4.3 item 1, proof-internal). -/
lemma GReal.implicit_gen :
    (dx2 inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K L) R.x) R.y * R.x′ +
      (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K L) R.x) R.y * R.y′ = 0 := by
  have h := D_eval₂₂ (fun z : L => z′) (fun a b => map_add _ a b)
    (fun a b => by simp only [Derivation.leibniz, smul_eq_mul]) R.deriv_algebraMap_L inp.C.toPoly R.x R.y
  rw [R.curve, map_zero] at h
  exact h.symm

section Subst

variable (s : LaurentSeries Ck) (hs : IsTransc s)

/-- `Kc′ → Ck((t))`, `x ↦ s`. -/
noncomputable def GReal.φK : R.Kx →+* LaurentSeries Ck := (expand s hs).comp R.eψ.symm.toRingHom

lemma GReal.φK_eψ (r : RatFunc Ck) : R.φK s hs (R.eψ r) = expand s hs r := by
  simp [GReal.φK]

lemma GReal.φK_comp_σ : (R.φK s hs).comp R.σ = Polynomial.eval₂RingHom (algebraMap K _) s := by
  refine RingHom.ext fun p => ?_
  rw [RingHom.comp_apply, GReal.σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    R.φK_eψ, RingHom.comp_apply, expand_algebraMap, coe_mapRingHom, aeval_def, eval₂_map,
    coe_eval₂RingHom]
  congr 1
  exact RingHom.ext fun a => by rw [RingHom.comp_apply, algebraMap_laurent_K]

/-- `Kc′(y) ≅ Kc′[Y]/(minpoly y)`, with `L = Kc′(y)`. -/
noncomputable def GReal.eL : AdjoinRoot (minpoly R.Kx R.y) ≃ₐ[R.Kx] L :=
  (IntermediateField.adjoinRootEquivAdjoin R.Kx R.y_isIntegral).trans
    ((IntermediateField.equivOfEq R.adjoin_y_eq_top).trans IntermediateField.topEquiv)

omit hs in
lemma GReal.eL_root : R.eL (AdjoinRoot.root _) = R.y := by
  simp only [GReal.eL, AlgEquiv.trans_apply, IntermediateField.adjoinRootEquivAdjoin_apply_root,
    IntermediateField.equivOfEq_apply]
  rfl

variable (yp : LaurentSeries Ck)
  (hy : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) s) yp = 0)
include hy

lemma GReal.eval₂_minpoly : (minpoly R.Kx R.y).eval₂ (R.φK s hs) yp = 0 := by
  rw [R.minpoly_y, GReal.fK, eval₂_map, R.φK_comp_σ]; exact hy

/-- **The place map:** `φ : L → Ck((t))`, `x ↦ s`, `y ↦ yp`. -/
noncomputable def GReal.φP : L →+* LaurentSeries Ck :=
  (AdjoinRoot.lift (R.φK s hs) yp (R.eval₂_minpoly s hs yp hy)).comp R.eL.symm.toRingHom

lemma GReal.φP_Kx (a : R.Kx) : R.φP s hs yp hy a = R.φK s hs a := by
  have : R.eL.symm (a : L) = AdjoinRoot.of _ a := by
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.commutes]; rfl
  show AdjoinRoot.lift _ _ (R.eval₂_minpoly s hs yp hy) (R.eL.symm (a : L)) = _
  rw [this, AdjoinRoot.lift_of]

lemma GReal.φP_y : R.φP s hs yp hy R.y = yp := by
  have : R.eL.symm R.y = AdjoinRoot.root _ := (AlgEquiv.symm_apply_eq _).2 R.eL_root.symm
  show AdjoinRoot.lift _ _ (R.eval₂_minpoly s hs yp hy) (R.eL.symm R.y) = _
  rw [this, AdjoinRoot.lift_root]

lemma GReal.φP_x : R.φP s hs yp hy R.x = s := by
  have h := R.φP_Kx s hs yp hy (R.eψ RatFunc.X)
  rwa [R.eψ_apply, R.ψ_X, R.φK_eψ, Hyp.expand_X] at h

lemma GReal.φP_C (k : Ck) : R.φP s hs yp hy (algebraMap Ck L k) = HahnSeries.C k := by
  have h := R.φP_Kx s hs yp hy (R.eψ (RatFunc.C k))
  rw [R.eψ_apply, R.ψ_C, R.φK_eψ, Hyp.expand_C] at h
  rw [h, HahnSeries.algebraMap_apply']
  first
  | exact HahnSeries.ofPowerSeries_C _
  | simp [HahnSeries.ofPowerSeries_C]

omit hs in
/-- The series side: `f_x(s,yp)·ld s + f_y(s,yp)·ld yp = 0`. -/
lemma implicit_series :
    (dx2 inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) s) yp * ld s +
      (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) s) yp *
        ld yp = 0 := by
  have h := D_eval₂₂ (ld (C := Ck)) ld_add (fun a b => ld_mul a b) ld_algebraMap_rat inp.C.toPoly s yp
  rw [hy] at h
  rw [← h]
  have : ld (0 : LaurentSeries Ck) = 0 := map_zero _
  exact this

/-- **Derivation compatibility, with the derivation as a value** (§4.3 item 1, proof-internal): for
any `w` with `ld s = φ(x′)·w`, `ld (φ z) = φ(z′)·w`. No use of `x′ = 1`. -/
lemma GReal.φP_deriv_gen (w : LaurentSeries Ck) (hw : ld s = R.φP s hs yp hy (R.x′) * w) (z : L) :
    ld (R.φP s hs yp hy z) = R.φP s hs yp hy (z′) * w := by
  set φ := R.φP s hs yp hy
  have hφK : φ.comp (algebraMap K L) = algebraMap K (LaurentSeries Ck) :=
    RingHom.ext (place_algebraMap_K φ (R.φP_C s hs yp hy))
  have key := deriv_eq_of_adjoin (F := Ck) R.gen φ (fun z => ld (φ z)) (fun z => φ (z′) * w)
    (fun a b => by rw [map_add, ld_add]) (fun a b => by rw [map_mul, ld_mul])
    (fun a b => by rw [map_add, map_add, add_mul])
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring)
    (fun c => by rw [R.φP_C, Risch.GCInt.C_eq_algebraMap, ld_C])
    (fun c => by rw [R.const, map_zero, zero_mul])
    (fun v hv => by
      rcases hv with rfl | hv
      · rw [R.φP_x]; exact hw
      · rw [Set.mem_singleton_iff] at hv; subst hv
        have hL := congrArg φ R.implicit_gen
        rw [map_zero, map_add, map_mul, map_mul, map_eval₂₂ _ hφK, map_eval₂₂ _ hφK, R.φP_x, R.φP_y] at hL
        have hS := implicit_series s yp hy
        have hne : (derivative inp.C.toPoly).eval₂
            (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) s) yp ≠ 0 := by
          have := (map_ne_zero φ).2 R.fy_ne_zero
          rwa [map_eval₂₂ _ hφK, R.φP_x, R.φP_y] at this
        rw [R.φP_y]
        apply mul_left_cancel₀ hne
        rw [hw] at hS
        linear_combination hS - w * hL)
  exact congrFun key z

/-- **Where `x′ = 1` is used** (§4.3 item 6): `ld s = φ(x′)·ld s`. -/
lemma GReal.ld_s_eq : ld s = R.φP s hs yp hy (R.x′) * ld s := by
  rw [R.x_deriv, map_one, one_mul]

/-- **Derivation compatibility:** `ld (φ z) = φ(z′)·ld s`. -/
lemma GReal.φP_deriv (z : L) : ld (R.φP s hs yp hy z) = R.φP s hs yp hy (z′) * ld s :=
  R.φP_deriv_gen s hs yp hy (ld s) (R.ld_s_eq s hs yp hy) z

/-- **The place of `L` given by series data** `(s, yp)`: `φ = (x ↦ s, y ↦ yp)`, `w = ld s`. -/
noncomputable def GReal.placeOf : DPlace Ck L where
  φ := R.φP s hs yp hy
  φ_C := R.φP_C s hs yp hy
  w := ld s
  w_ne := IsTransc.ld_ne_zero hs
  deriv := R.φP_deriv s hs yp hy

lemma GReal.placeOf_x : (R.placeOf s hs yp hy).φ R.x = s := R.φP_x s hs yp hy
lemma GReal.placeOf_y : (R.placeOf s hs yp hy).φ R.y = yp := R.φP_y s hs yp hy

end Subst

/-! ## Hensel places: `x = α + t` over a simple root -/

section Hensel

/-- **Hensel lifting at `x = α + t`.** A simple root `β` of `P(α, Y)` lifts to `Y(t) ∈ Ck⟦t⟧` with
`P(α + t, Y(t)) = 0` and `Y(0) = β` (`PowerSeries.exists_root_hensel`, G2). Generic in `P`. -/
lemma exists_hensel_lift (P : K[X][X]) (α β : Ck)
    (hβ : P.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β = 0)
    (hd : (derivative P).eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β ≠ 0) :
    ∃ Z : PowerSeries Ck, PowerSeries.constantCoeff Z = β ∧
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K (LaurentSeries Ck)) (algebraMap Ck _ α + T))
        (HahnSeries.ofPowerSeries ℤ Ck Z) = 0 := by
  set F := P.map (Polynomial.eval₂RingHom (algebraMap K (PowerSeries Ck)) (PowerSeries.C α + PowerSeries.X))
  have hcc : (PowerSeries.constantCoeff (R := Ck)).comp
      (Polynomial.eval₂RingHom (algebraMap K (PowerSeries Ck)) (PowerSeries.C α + PowerSeries.X)) =
      Polynomial.eval₂RingHom (algebraMap K Ck) α := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [powerSeries_algebraMap_K, PowerSeries.constantCoeff_C]
    · simp
  have hFm : F.map PowerSeries.constantCoeff = P.map (Polynomial.eval₂RingHom (algebraMap K Ck) α) := by
    rw [Polynomial.map_map, hcc]
  obtain ⟨Z, hZ, hZ0⟩ := PowerSeries.exists_root_hensel F β
    (by rw [hFm, eval_map]; exact hβ) (by rw [hFm, derivative_map, eval_map]; exact hd)
  refine ⟨Z, hZ0, ?_⟩
  have h0 : P.eval₂ (Polynomial.eval₂RingHom (algebraMap K (PowerSeries Ck))
      (PowerSeries.C α + PowerSeries.X)) Z = 0 := by
    rw [← eval_map]; exact hZ
  have := congrArg (HahnSeries.ofPowerSeries ℤ Ck) h0
  rwa [map_zero, map_eval₂₂ _ (RingHom.ext fun a => by
    rw [RingHom.comp_apply, powerSeries_algebraMap_K, HahnSeries.ofPowerSeries_C, laurent_algebraMap_K]),
    ofPowerSeries_shift] at this

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- **A Hensel place** over `α`, through the simple root `β` of `f(α, Y)`: `x ↦ α + t`, `y ↦ Y(t)`
with `Y(0) = β`. -/
lemma GReal.exists_henselPlace (α β : Ck)
    (hβ : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β = 0)
    (hd : (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β ≠ 0) :
    ∃ (p : DPlace Ck L) (Z : PowerSeries Ck), PowerSeries.constantCoeff Z = β ∧
      p.φ R.x = algebraMap Ck _ α + T ∧ p.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z ∧ p.w = 1 := by
  obtain ⟨Z, hZ0, hZ⟩ := exists_hensel_lift inp.C.toPoly α β hβ hd
  exact ⟨R.placeOf _ (isTransc_shift α) _ hZ, Z, hZ0, R.placeOf_x _ _ _ _, R.placeOf_y _ _ _ _,
    ld_shift α⟩

end Hensel

end Risch.GK.GCInt
