import Risch.GCInt.Herm

/-!
# ADR 0032 stage GI1: from `FF C` to a realization

For a realization `R : GReal inp Ck L` of a curve with an irreducible `f`, the differential ring hom
`Φ : FF C → L` with `x ↦ R.x`, `y ↦ R.y` (`R.toFF`), and its values on G1's basis. Helpers for
GI-S2 and GI-S3 (untrusted, proved):
* `x` is transcendental over `ℚ` in `L` (a root of its minimal polynomial `q` would have
  `q′(x)·x′ = 0` with `x′ = 1`, against separability);
* `Φ₀ : ℚ(x) → L` (`RatFunc.liftRingHom`) commutes with the derivations;
* `Φ = AdjoinRoot.lift Φ₀ y` commutes with them (`deriv_aeval_eq` on both sides; `f(y) = 0`
  pins `y′`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential Risch

namespace Risch.GCInt

open Risch.GC

variable {inp : GInput} {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-! ## The derivation of `L` over `ℚ` -/

lemma deriv_ratCast_L (q : ℚ) : ((q : L))′ = 0 := by
  have hden : ((q.den : ℚ) : L) ≠ 0 := by exact_mod_cast q.den_nz
  have h : (q : L) * (q.den : L) = (q.num : L) := by
    have := Rat.mul_den_eq_num q
    exact_mod_cast congrArg (fun r : ℚ => (r : L)) this
  have h2 := congrArg (fun z : L => z′) h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have hn : ((q.num : L))′ = 0 := by
    rw [show ((q.num : L)) = algebraMap ℤ L q.num from (eq_intCast _ _).symm]; exact Derivation.map_algebraMap _ _
  have hd : ((q.den : L))′ = 0 := by
    rw [show ((q.den : L)) = algebraMap ℤ L q.den by simp]; exact Derivation.map_algebraMap _ _
  rw [hn, hd, mul_zero, zero_add] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast q.den_nz)

/-- The derivation of `L`, as a `ℚ`-derivation. -/
noncomputable def DQ : Derivation ℚ L L where
  toFun z := z′
  map_add' a b := Derivation.map_add _ a b
  map_smul' q z := by
    simp only [RingHom.id_apply]
    rw [Rat.smul_def, Derivation.leibniz, deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul, Rat.smul_def]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' a b := Derivation.leibniz _ a b

lemma DQ_apply (z : L) : DQ z = z′ := rfl

/-! ## `x` is transcendental over `ℚ`; the lift `Φ₀ : ℚ(x) → L` -/

variable (R : GReal inp Ck L)

lemma GReal.deriv_aeval_x (p : ℚ[X]) : (aeval R.x p)′ = aeval R.x (derivative p) := by
  rw [← DQ_apply, Derivation.map_aeval, DQ_apply, R.x_deriv, smul_eq_mul, mul_one]

lemma GReal.aeval_x_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  have hint : IsIntegral ℚ R.x := (show IsAlgebraic ℚ R.x from ⟨p, hp, h0⟩).isIntegral
  have hsep := (minpoly.irreducible hint).separable
  have hq := minpoly.aeval ℚ R.x
  have h1 := congrArg (fun z : L => z′) hq
  simp only [R.deriv_aeval_x, Derivation.map_zero] at h1
  exact hsep.aeval_derivative_ne_zero hq h1

/-- `Φ₀ : ℚ(x) → L`, `x ↦ R.x`. -/
noncomputable def GReal.Φ₀ : RatFunc ℚ →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero (nonZeroDivisors.ne_zero hp))

lemma GReal.Φ₀_algebraMap (p : ℚ[X]) : R.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma GReal.Φ₀_deriv (r : RatFunc ℚ) : R.Φ₀ (r′) = (R.Φ₀ r)′ := by
  induction r using RatFunc.induction_on with
  | f p q hq =>
    have hq' : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hq
    have hqL : aeval R.x q ≠ 0 := R.aeval_x_ne_zero hq
    have hd : ∀ s : ℚ[X], (algebraMap ℚ[X] (RatFunc ℚ) s)′ = algebraMap ℚ[X] (RatFunc ℚ) (derivative s) :=
      fun s => ratDeriv_algebraMap s
    rw [Derivation.leibniz_div, map_div₀, R.Φ₀_algebraMap, R.Φ₀_algebraMap, Derivation.leibniz_div,
      hd, hd, R.deriv_aeval_x, R.deriv_aeval_x]
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, R.Φ₀_algebraMap]

/-! ## `Φ : FF C → L` -/

lemma monic_toPolyK' (C : Curve) : C.toPolyK.Monic := monic_toPolyK C

/-- GI-D6 (a local instance in the proof files, the lead 2026-11-15). -/
local instance instFactMonicR (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

lemma GReal.Φ₀_comp : R.Φ₀.comp (algebraMap ℚ[X] (RatFunc ℚ)) = Polynomial.eval₂RingHom (algebraMap ℚ L) R.x :=
  RingHom.ext fun p => (R.Φ₀_algebraMap p).trans (aeval_def _ _)

lemma GReal.eval₂_toPolyK : (inp.C.toPolyK).eval₂ R.Φ₀ R.y = 0 := by
  rw [Curve.toPolyK, eval₂_map, R.Φ₀_comp]; exact R.curve

/-- `Φ : FF C → L`, `x ↦ R.x`, `y ↦ R.y`. -/
noncomputable def GReal.toFF : FF inp.C →+* L := AdjoinRoot.lift R.Φ₀ R.y R.eval₂_toPolyK

lemma GReal.toFF_of (r : RatFunc ℚ) : R.toFF (AdjoinRoot.of _ r) = R.Φ₀ r := AdjoinRoot.lift_of _

lemma GReal.toFF_root : R.toFF (AdjoinRoot.root _) = R.y := AdjoinRoot.lift_root _

lemma GReal.toFF_aeval (q : (RatFunc ℚ)[X]) :
    R.toFF (aeval (AdjoinRoot.root inp.C.toPolyK) q) = q.eval₂ R.Φ₀ R.y := by
  rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.lift_mk _ _

/-- The derivative of `q(y)` in `L`, `q ∈ ℚ(x)[Y]` read through `Φ₀`. -/
lemma GReal.deriv_eval₂ (q : (RatFunc ℚ)[X]) :
    (q.eval₂ R.Φ₀ R.y)′ = (Differential.mapCoeffs q).eval₂ R.Φ₀ R.y +
      (derivative q).eval₂ R.Φ₀ R.y * R.y′ := by
  letI : Algebra (RatFunc ℚ) L := R.Φ₀.toAlgebra
  haveI : DifferentialAlgebra (RatFunc ℚ) L := ⟨fun a => (R.Φ₀_deriv a).symm⟩
  exact Differential.deriv_aeval_eq R.y q

variable [Fact (Irreducible inp.C.toPolyK)]

lemma GReal.toFF_injective : Function.Injective R.toFF := R.toFF.injective

lemma GReal.toFF_root_deriv : R.toFF ((AdjoinRoot.root inp.C.toPolyK)′) = R.y′ := by
  set f := inp.C.toPolyK
  have hFF := Differential.deriv_aeval_eq (AdjoinRoot.root f) f
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, Derivation.map_zero] at hFF
  have hL := R.deriv_eval₂ f
  rw [R.eval₂_toPolyK, Derivation.map_zero] at hL
  have h1 := congrArg R.toFF hFF
  rw [map_zero, map_add, map_mul, R.toFF_aeval, R.toFF_aeval] at h1
  have hne : (derivative f).eval₂ R.Φ₀ R.y ≠ 0 := by
    rw [← R.toFF_aeval]
    refine (map_ne_zero_iff _ R.toFF_injective).2 ?_
    exact (Fact.out : Irreducible f).separable.aeval_derivative_ne_zero (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have h2 : (derivative f).eval₂ R.Φ₀ R.y * (R.toFF ((AdjoinRoot.root f)′) - R.y′) = 0 := by
    linear_combination hL - h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne)

/-- **`Φ` is differential.** -/
theorem GReal.toFF_deriv (z : FF inp.C) : R.toFF (z′) = (R.toFF z)′ := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq, Differential.deriv_aeval_eq, map_add, map_mul, R.toFF_aeval, R.toFF_aeval,
    R.toFF_root_deriv, R.toFF_aeval, R.deriv_eval₂]

/-! ## Values of G1's objects under `Φ` -/

local notation "ιA" => algebraMap (Polynomial ℚ) (FF inp.C)

lemma GReal.toFF_ιA (p : PQ) : R.toFF (ιA (CPolynomial.toPoly p)) = R.vx p := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF inp.C), AdjoinRoot.algebraMap_eq,
    R.toFF_of, R.Φ₀_algebraMap, aeval_def]
  rfl

lemma GReal.toFF_yval (u : List PQ) : R.toFF (yval inp.C u) = R.vy u := by
  rw [yval, hom_eval₂, toPolyY, eval₂_finset_sum, GReal.vy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, R.toFF_ιA]
  congr 1
  exact congrArg (· ^ i) R.toFF_root

lemma GReal.toFF_bE (B : OrderBasis) (j : ℕ) : R.toFF (bE inp.C B j) = R.bL B j := by
  rw [bE, map_mul, map_inv₀, R.toFF_yval, R.toFF_ιA, GReal.bL, div_eq_mul_inv]

lemma GReal.toFF_val (B : OrderBasis) (e : BElt) : R.toFF (e.val inp.C B) = R.eVal B e := by
  rw [BElt.val, map_mul, map_inv₀, map_sum, GReal.eVal, div_eq_mul_inv, R.toFF_ιA]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]

end Risch.GCInt
