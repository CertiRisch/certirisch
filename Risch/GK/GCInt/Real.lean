import Risch.GK.GCInt.Herm

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI1: from `FF C` to a realization

Ported from `Risch/GCInt/Real.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

For a realization `R : GReal inp Ck L` of a curve with an irreducible `f`, the differential ring hom
`Φ : FF C → L` with `x ↦ R.x`, `y ↦ R.y` (`R.toFF`), and its values on G1's basis. Helpers for
GI-S2 and GI-S3 (untrusted, proved):
* `x` is transcendental over `K` in `L` (a root of its minimal polynomial `q` would have
  `q′(x)·x′ = 0` with `x′ = 1`, against separability);
* `Φ₀ : K(x) → L` (`RatFunc.liftRingHom`) commutes with the derivations;
* `Φ = AdjoinRoot.lift Φ₀ y` commutes with them (`deriv_aeval_eq` on both sides; `f(y) = 0`
  pins `y′`).
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly
open scoped Differential Risch

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Risch.GC hiding bE toPolyY yval

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra K L]
  [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]

/-! ## The derivation of `L` over `K` -/

variable (R : GReal inp Ck L)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- The constants `K` have derivative `0` in `L` (through `Ck`: `K → Ck → L`). Over `ℚ` this needs no realization. -/
lemma GReal.deriv_algebraMap_L (R : GReal inp Ck L) (q : K) : (algebraMap K L q)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply K Ck L]; exact R.const _

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- The derivation of `L`, as a `K`-derivation. -/
noncomputable def GReal.DQ (R : GReal inp Ck L) : Derivation K L L where
  toFun z := z′
  map_add' a b := Derivation.map_add _ a b
  map_smul' q z := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Derivation.leibniz, R.deriv_algebraMap_L, smul_zero, add_zero, smul_eq_mul,
      Algebra.smul_def]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' a b := Derivation.leibniz _ a b

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.DQ_apply (R : GReal inp Ck L) (z : L) : R.DQ z = z′ := rfl

/-! ## `x` is transcendental over `K`; the lift `Φ₀ : K(x) → L` -/

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.deriv_aeval_x (p : K[X]) : (aeval R.x p)′ = aeval R.x (derivative p) := by
  rw [← R.DQ_apply, Derivation.map_aeval, R.DQ_apply, R.x_deriv, smul_eq_mul, mul_one]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.aeval_x_ne_zero {p : K[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  have hint : IsIntegral K R.x := (show IsAlgebraic K R.x from ⟨p, hp, h0⟩).isIntegral
  have hsep := (minpoly.irreducible hint).separable
  have hq := minpoly.aeval K R.x
  have h1 := congrArg (fun z : L => z′) hq
  simp only [R.deriv_aeval_x, Derivation.map_zero] at h1
  exact hsep.aeval_derivative_ne_zero hq h1

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `Φ₀ : K(x) → L`, `x ↦ R.x`. -/
noncomputable def GReal.Φ₀ : RatFunc K →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero (nonZeroDivisors.ne_zero hp))

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.Φ₀_algebraMap (p : K[X]) : R.Φ₀ (algebraMap K[X] (RatFunc K) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma GReal.Φ₀_deriv (r : RatFunc K) : R.Φ₀ (r′) = (R.Φ₀ r)′ := by
  induction r using RatFunc.induction_on with
  | f p q hq =>
    have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq
    have hqL : aeval R.x q ≠ 0 := R.aeval_x_ne_zero hq
    have hd : ∀ s : K[X], (algebraMap K[X] (RatFunc K) s)′ = algebraMap K[X] (RatFunc K) (derivative s) :=
      fun s => ratDeriv_algebraMap s
    rw [Derivation.leibniz_div, map_div₀, R.Φ₀_algebraMap, R.Φ₀_algebraMap, Derivation.leibniz_div,
      hd, hd, R.deriv_aeval_x, R.deriv_aeval_x]
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, R.Φ₀_algebraMap]

/-! ## `Φ : FF C → L` -/

/-- GI-D6 (a local instance in the proof files, the lead 2026-11-15). -/
local instance instFactMonicR (C : Curve K) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.Φ₀_comp : R.Φ₀.comp (algebraMap K[X] (RatFunc K)) = Polynomial.eval₂RingHom (algebraMap K L) R.x :=
  RingHom.ext fun p => (R.Φ₀_algebraMap p).trans (aeval_def _ _)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.eval₂_toPolyK : (inp.C.toPolyK).eval₂ R.Φ₀ R.y = 0 := by
  rw [Curve.toPolyK, eval₂_map, R.Φ₀_comp]; exact R.curve

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `Φ : FF C → L`, `x ↦ R.x`, `y ↦ R.y`. -/
noncomputable def GReal.toFF : FF inp.C →+* L := AdjoinRoot.lift R.Φ₀ R.y R.eval₂_toPolyK

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_of (r : RatFunc K) : R.toFF (AdjoinRoot.of _ r) = R.Φ₀ r := AdjoinRoot.lift_of _

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_root : R.toFF (AdjoinRoot.root _) = R.y := AdjoinRoot.lift_root _

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_aeval (q : (RatFunc K)[X]) :
    R.toFF (aeval (AdjoinRoot.root inp.C.toPolyK) q) = q.eval₂ R.Φ₀ R.y := by
  rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.lift_mk _ _

/-- The derivative of `q(y)` in `L`, `q ∈ K(x)[Y]` read through `Φ₀`. -/
lemma GReal.deriv_eval₂ (q : (RatFunc K)[X]) :
    (q.eval₂ R.Φ₀ R.y)′ = (Differential.mapCoeffs q).eval₂ R.Φ₀ R.y +
      (derivative q).eval₂ R.Φ₀ R.y * R.y′ := by
  letI : Algebra (RatFunc K) L := R.Φ₀.toAlgebra
  haveI : DifferentialAlgebra (RatFunc K) L := ⟨fun a => (R.Φ₀_deriv a).symm⟩
  exact Differential.deriv_aeval_eq R.y q

variable [Fact (Irreducible inp.C.toPolyK)]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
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

local notation "ιA" => algebraMap (Polynomial K) (FF inp.C)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_ιA (p : (Poly K)) : R.toFF (ιA (CPolynomial.toPoly p)) = R.vx p := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF inp.C), AdjoinRoot.algebraMap_eq,
    R.toFF_of, R.Φ₀_algebraMap, aeval_def]
  rfl

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_yval (u : List (Poly K)) : R.toFF (yval inp.C u) = R.vy u := by
  rw [yval, hom_eval₂, toPolyY, eval₂_finset_sum, GReal.vy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, R.toFF_ιA]
  congr 1
  exact congrArg (· ^ i) R.toFF_root

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_bE (B : OrderBasis K) (j : ℕ) : R.toFF (bE inp.C B j) = R.bL B j := by
  rw [bE, map_mul, map_inv₀, R.toFF_yval, R.toFF_ιA, GReal.bL, div_eq_mul_inv]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma GReal.toFF_val (B : OrderBasis K) (e : BElt K) : R.toFF (e.val inp.C B) = R.eVal B e := by
  rw [BElt.val, map_mul, map_inv₀, map_sum, GReal.eVal, div_eq_mul_inv, R.toFF_ιA]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]

/-! ## Places through `Ck` fix `K` (over `ℚ` automatic: every ring hom fixes `ℚ`) -/

omit [DecidableEq K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma laurent_algebraMap_K (a : K) : algebraMap K (LaurentSeries Ck) a = HahnSeries.C (algebraMap K Ck a) := by
  rw [HahnSeries.algebraMap_apply' ℤ a, IsScalarTower.algebraMap_apply K Ck (PowerSeries Ck), PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]

omit [DecidableEq K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma powerSeries_algebraMap_K (a : K) : algebraMap K (PowerSeries Ck) a = PowerSeries.C (algebraMap K Ck a) := by
  rw [IsScalarTower.algebraMap_apply K Ck (PowerSeries Ck), PowerSeries.algebraMap_eq]

omit [DecidableEq K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- A place `σ : L → Ck((t))` fixing `Ck` fixes `K`. -/
lemma place_algebraMap_K (σ : L →+* LaurentSeries Ck) (hσ : ∀ c, σ (algebraMap Ck L c) = HahnSeries.C c) (a : K) :
    σ (algebraMap K L a) = algebraMap K (LaurentSeries Ck) a := by
  rw [IsScalarTower.algebraMap_apply K Ck L, hσ, laurent_algebraMap_K]

end Risch.GK.GCInt
