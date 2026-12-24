import Risch.GK.GCInt.Defs
import Risch.GC.K.Maximal
import Risch.Rational.Derivation
import Mathlib.FieldTheory.Differential.Basic

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI1: the Hermite certificate in `FF C`

Ported from `Risch/GCInt/Herm.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

The integration spike's proofs (`spike/gc-integrate`, `lean/HermCert.lean`), ported unchanged
except for the namespace and GI-D6's local instance: `deriv_bE` (the derivative matrix),
`deriv_val`, `herm_sound` (`g = h′ + r` in `FF C`, `r.d` squarefree), `mem_prime_of_checkNil`.
-/

set_option autoImplicit false

open Polynomial CompPoly
open scoped Differential Risch

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Risch.GC hiding BasisFacts algebraMap_injective bE coeff_toPolyY coeff_toPoly_curve eval₂_curve_yF hk
  lget_eq_zero natDegree_toPolyK toPolyY toPoly_denAll toPoly_denExcept_mul yval yval_eq_of_leqN yval_foldl_ladd
  yval_ladd yval_lmul yval_lscale yval_yreduce

/-! ## The Mathlib side -/

local notation "tp" => CPolynomial.toPoly
local notation "alg" => algebraMap (Polynomial K) (RatFunc K)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `f` is monic by construction (needed by Mathlib's `Differential (AdjoinRoot p)`). -/
lemma monic_toPolyK (C : Curve K) : C.toPolyK.Monic := by
  unfold Curve.toPolyK Curve.toPoly
  refine Polynomial.Monic.map _ (Polynomial.monic_X_pow_add ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (tp (C.low.getD i 0)) * Polynomial.X ^ i)]
  exact Polynomial.degree_sum_fin_lt _

/-- **GI-D6 (ADR 0032; the lead, 2026-11-15: a local instance in the proof files).** `FF C` carries
Mathlib's derivation on `AdjoinRoot` (the unique extension of `d/dx`), which needs `f` monic. -/
local instance instFactMonic (C : Curve K) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma lget_ldx (u : List (Poly K)) (i : ℕ) : lget (ldx u) i = CPolynomial.derivative (lget u i) := by
  have h := List.getD_map u 0 (n := i) CPolynomial.derivative
  rw [CPolynomial.derivative_zero] at h
  exact h

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma lget_ldy (u : List (Poly K)) (i : ℕ) : lget (ldy u) i = pCK ((i + 1 : ℕ) : K) * lget u (i + 1) := by
  by_cases h : i < u.length - 1
  · simp [ldy, lget, List.getD_eq_getElem?_getD, h]
  · rw [lget, List.getD_eq_default _ _ (by simp [ldy]; omega), lget_eq_zero (by omega), mul_zero]

/-- `d/dx` on `K(x)` restricted to polynomials. -/
lemma deriv_alg (p : Polynomial K) : (alg p)′ = alg (Polynomial.derivative p) :=
  Risch.ratDeriv_algebraMap p

lemma map_toPolyY_ldx (u : List (Poly K)) :
    (toPolyY (ldx u)).map alg = Differential.mapCoeffs ((toPolyY u).map alg) := by
  ext i
  rw [Polynomial.coeff_map, coeff_toPolyY, Differential.coeff_mapCoeffs, Polynomial.coeff_map,
    coeff_toPolyY, lget_ldx, CPolynomial.derivative_toPoly, deriv_alg]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma map_toPolyY_ldy (u : List (Poly K)) :
    (toPolyY (ldy u)).map alg = Polynomial.derivative ((toPolyY u).map alg) := by
  ext i
  rw [Polynomial.coeff_map, coeff_toPolyY, Polynomial.coeff_derivative, Polynomial.coeff_map,
    coeff_toPolyY, lget_ldy, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, map_mul, mul_comm]
  simp

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma toPolyY_fL (C : Curve K) (hv : C.low.length = C.n) : toPolyY (fL C) = C.toPoly := by
  ext j
  rw [coeff_toPolyY, coeff_toPoly_curve C hv]
  rcases lt_trichotomy j C.n with hj | rfl | hj
  · rw [if_neg hj.ne, lget, lget, fL, List.getD_append _ _ _ _ (by omega)]
  · rw [if_pos rfl, lget, fL, List.getD_append_right _ _ _ _ (by omega)]
    simp [hv, CPolynomial.toPoly_one]
  · rw [if_neg hj.ne', lget_eq_zero (by simp [fL]; omega), lget_eq_zero (by omega)]

section Deriv

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιK" => algebraMap (RatFunc K) (FF C)

lemma deriv_ιA (p : Polynomial K) : (ιA p)′ = ιA (Polynomial.derivative p) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C),
    DifferentialAlgebra.deriv_algebraMap, deriv_alg, ← IsScalarTower.algebraMap_apply]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma yval_eq_aeval (u : List (Poly K)) : yval C u = Polynomial.aeval (yF C) ((toPolyY u).map alg) := by
  rw [yval, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]

/-- `(Σ uᵢ yⁱ)′ = Σ uᵢ′ yⁱ + (Σ i uᵢ yⁱ⁻¹)·y′`. -/
lemma deriv_yval (u : List (Poly K)) :
    (yval C u)′ = yval C (ldx u) + yval C (ldy u) * (yF C)′ := by
  rw [yval_eq_aeval, yval_eq_aeval, yval_eq_aeval, Differential.deriv_aeval_eq, map_toPolyY_ldx,
    map_toPolyY_ldy]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma yval_fL (hv : C.low.length = C.n) : yval C (fL C) = 0 := by
  rw [yval, toPolyY_fL C hv, eval₂_curve_yF]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma yval_fy_ne (hv : C.low.length = C.n) (hn : 2 ≤ C.n) : yval C (ldy (fL C)) ≠ 0 := by
  rw [yval_eq_aeval, map_toPolyY_ldy, toPolyY_fL C hv]
  change Polynomial.aeval (AdjoinRoot.root C.toPolyK) (Polynomial.derivative C.toPolyK) ≠ 0
  rw [AdjoinRoot.aeval_eq, Ne, AdjoinRoot.mk_eq_zero]
  have hd : C.toPolyK.natDegree = C.n := natDegree_toPolyK C hv
  have hlt := Polynomial.natDegree_derivative_lt (p := C.toPolyK) (by omega)
  refine Polynomial.not_dvd_of_natDegree_lt ?_ hlt
  intro h0
  have := Polynomial.derivative_eq_zero.mp h0
  omega

/-- `f_y(y)·y′ = −f_x(y)`. -/
lemma yprime (hv : C.low.length = C.n) :
    yval C (ldy (fL C)) * (yF C)′ = -yval C (ldx (fL C)) := by
  have h := congrArg (fun z : FF C => z′) (yval_fL (C := C) hv)
  simp only [deriv_yval, Derivation.map_zero] at h
  linear_combination h

end Deriv

section Val

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- The value `Σ_{j<n} cⱼ bⱼ / d` in `FF C`. -/
noncomputable def BElt.val (e : BElt K) : FF C :=
  (∑ j ∈ Finset.range C.n, algebraMap (Polynomial K) (FF C) (tp (lget e.c j)) * bE C B j) *
    (algebraMap (Polynomial K) (FF C) (tp e.d))⁻¹

end Val

section Sound

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma ιA_ne {p : (Poly K)} (hp : p ≠ 0) : ιA (tp p) ≠ 0 := fun h0 =>
  hp (CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_zero]; exact (algebraMap_injective C) (by rw [h0, map_zero])))

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma yval_lsum (n : ℕ) (g : ℕ → List (Poly K)) :
    yval C (lsum n g) = ∑ k ∈ Finset.range n, yval C (g k) := yval_foldl_ladd C g n

/-- **Soundness of the derivative matrix.** -/
theorem deriv_bE {w : DerivW K} (h : checkDeriv C B w = true) {i : ℕ} (hi : i < C.n) :
    ιA (tp w.E) * (bE C B i)′ = ∑ k ∈ Finset.range C.n, ιA (tp (mget w.M i k)) * bE C B k := by
  simp only [checkDeriv, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hn2, hlow⟩, -⟩, -⟩, hE⟩, hden⟩, hrow⟩ := h
  have hv : C.low.length = C.n := hlow
  have hc := yval_eq_of_leqN C (hrow i hi)
  rw [yval_yreduce C hv, yval_yreduce C hv] at hc
  simp only [yval_lscale, yval_ladd, yval_lmul, yval_lsum, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_neg, CPolynomial.derivative_toPoly, map_mul, map_neg] at hc
  set N := B.num.getD i []
  set d := tp (lget B.den i)
  set dall := tp (denExcept B C.n C.n) with hdall
  set Yfy := yval C (ldy (fL C))
  set Yfx := yval C (ldx (fL C))
  have hd0 : ιA d ≠ 0 := ιA_ne (hden i hi).1
  have hdall0 : ιA dall ≠ 0 := by
    have : ∀ k < C.n, ιA (tp (lget B.den k)) ≠ 0 := fun k hk => ιA_ne (hden k hk).1
    rw [hdall, toPoly_denAll, map_list_prod, List.map_map]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      exact fun k hk h0 => this k hk h0)
  have hfy0 : Yfy ≠ 0 := yval_fy_ne hv hn2
  -- `bₖ · dall = yval Nₖ · denExceptₖ`
  have hbk : ∀ k < C.n, ιA dall * bE C B k = yval C (B.num.getD k []) * ιA (tp (denExcept B C.n k)) :=
    fun k hk => by
      have hk0 : ιA (tp (lget B.den k)) ≠ 0 := ιA_ne (hden k hk).1
      rw [bE, hdall, ← toPoly_denExcept_mul B C.n k hk, map_mul]
      field_simp
  have hsum : ιA dall * ∑ k ∈ Finset.range C.n, ιA (tp (mget w.M i k)) * bE C B k =
      ∑ k ∈ Finset.range C.n, ιA (tp (mget w.M i k)) * ιA (tp (denExcept B C.n k)) *
        yval C (B.num.getD k []) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [mul_left_comm, hbk k hk]; ring
  have h2 : bE C B i * ιA d = yval C N := by
    rw [bE, mul_assoc, inv_mul_cancel₀ (ιA_ne (hden i hi).1), mul_one]
  have h1 : (bE C B i)′ * ιA d + bE C B i * ιA (Polynomial.derivative d) =
      yval C (ldx N) + yval C (ldy N) * (yF C)′ := by
    rw [← deriv_ιA, ← deriv_yval, ← h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hy := yprime (C := C) hv
  rw [← hsum] at hc
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hfy0 (pow_ne_zero 2 hd0)) hdall0)
  linear_combination (ιA (tp w.E) * ιA dall) *
    (Yfy * ιA d * h1 + ιA d * yval C (ldy N) * hy - Yfy * ιA (Polynomial.derivative d) * h2) + hc

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma tp_dcoord (n : ℕ) (w : DerivW K) (H : BElt K) (k : ℕ) :
    tp (dcoord n w H k) = tp w.E * (Polynomial.derivative (tp (lget H.c k)) * tp H.d -
      tp (lget H.c k) * Polynomial.derivative (tp H.d)) +
      tp H.d * ∑ j ∈ Finset.range n, tp (lget H.c j) * tp (mget w.M j k) := by
  unfold dcoord
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly, CPolynomial.derivative_toPoly,
    CPolynomial.toPoly_mul, GC.toPoly_list_sum, List.map_map, GC.list_sum_range]
  simp only [Function.comp_def, CPolynomial.toPoly_mul]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma checkDeriv_E {w : DerivW K} (h : checkDeriv C B w = true) : w.E ≠ 0 := by
  simp only [checkDeriv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h.1.1.2

/-- **The derivative of an element by coordinates:** `E·h.d²·h′ = Σₖ dcoordₖ · bₖ`. -/
theorem deriv_val {w : DerivW K} (hw : checkDeriv C B w = true) (H : BElt K) (hH : H.d ≠ 0) :
    ιA (tp w.E) * ιA (tp H.d) ^ 2 * (H.val C B)′ =
      ∑ k ∈ Finset.range C.n, ιA (tp (dcoord C.n w H k)) * bE C B k := by
  set S := ∑ j ∈ Finset.range C.n, ιA (tp (lget H.c j)) * bE C B j with hS
  have hd0 : ιA (tp H.d) ≠ 0 := ιA_ne hH
  have hval : H.val C B * ιA (tp H.d) = S := by
    rw [BElt.val, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  have hder : (H.val C B)′ * ιA (tp H.d) + H.val C B * ιA (Polynomial.derivative (tp H.d)) = S′ := by
    rw [← deriv_ιA, ← hval, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hS' : ιA (tp w.E) * S′ = ∑ k ∈ Finset.range C.n,
      (ιA (tp w.E) * ιA (Polynomial.derivative (tp (lget H.c k))) +
        ιA (∑ j ∈ Finset.range C.n, tp (lget H.c j) * tp (mget w.M j k))) * bE C B k := by
    have hj : ∀ j ∈ Finset.range C.n, ιA (tp w.E) * (ιA (tp (lget H.c j)) * bE C B j)′ =
        ιA (tp w.E) * ιA (Polynomial.derivative (tp (lget H.c j))) * bE C B j +
          ∑ k ∈ Finset.range C.n, ιA (tp (lget H.c j)) * ιA (tp (mget w.M j k)) * bE C B k := by
      intro j hjm
      rw [Finset.mem_range] at hjm
      have hb := deriv_bE hw hjm
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_ιA]
      have e : ιA (tp w.E) * (ιA (tp (lget H.c j)) * (bE C B j)′ +
          bE C B j * ιA (Polynomial.derivative (tp (lget H.c j)))) =
          ιA (tp (lget H.c j)) * (ιA (tp w.E) * (bE C B j)′) +
            ιA (tp w.E) * ιA (Polynomial.derivative (tp (lget H.c j))) * bE C B j := by ring
      rw [e, hb, Finset.mul_sum, add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm)
    rw [hS, map_sum, Finset.mul_sum, Finset.sum_congr rfl hj, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.range C.n) (t := Finset.range C.n), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]
  have hfin : ∑ k ∈ Finset.range C.n, ιA (tp (dcoord C.n w H k)) * bE C B k =
      ιA (tp H.d) * (ιA (tp w.E) * S′) - ιA (tp w.E) * ιA (Polynomial.derivative (tp H.d)) * S := by
    rw [hS', hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tp_dcoord]
    simp only [map_add, map_mul, map_sub]
    ring
  rw [hfin, ← hder, ← hval]
  ring

/-- **Soundness of the Hermite certificate:** `g = h′ + r` in `FF C` (with Mathlib's derivation),
and `r.d` is squarefree (`IsCoprime r.d r.d′`). -/
theorem herm_sound {w : DerivW K} {g : BElt K} {hw : HermW K} (h : checkHerm C B w g hw = true) :
    g.val C B = (hw.h.val C B)′ + hw.r.val C B ∧
      IsCoprime (tp hw.r.d) (Polynomial.derivative (tp hw.r.d)) := by
  simp only [checkHerm, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hD, hg0⟩, hH0⟩, hR0⟩, hbez⟩, hk⟩ := h
  refine ⟨?_, ⟨tp hw.s, tp hw.t, ?_⟩⟩
  swap
  · have := congrArg CPolynomial.toPoly hbez
    rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
      CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this
  set H := hw.h
  set R := hw.r
  have hE0 : ιA (tp w.E) ≠ 0 := ιA_ne (checkDeriv_E hD)
  have hg : ιA (tp g.d) ≠ 0 := ιA_ne hg0
  have hHd : ιA (tp H.d) ≠ 0 := ιA_ne hH0
  have hRd : ιA (tp R.d) ≠ 0 := ιA_ne hR0
  have hdv := deriv_val hD H hH0
  -- multiply through by `g.d · H.d² · E · R.d`
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hg (pow_ne_zero 2 hHd)) hE0) hRd)
  have hcoord : ∀ k ∈ Finset.range C.n,
      ιA (tp (lget g.c k)) * (ιA (tp H.d) ^ 2 * ιA (tp w.E) * ιA (tp R.d)) * bE C B k =
        (ιA (tp g.d) * ιA (tp R.d) * ιA (tp (dcoord C.n w H k)) +
          ιA (tp (lget R.c k)) * (ιA (tp g.d) * ιA (tp H.d) ^ 2 * ιA (tp w.E))) * bE C B k := by
    intro k hkm
    rw [Finset.mem_range] at hkm
    have := congrArg (fun p => ιA (tp p)) (hk k hkm)
    simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add, map_mul, map_add] at this
    rw [show ιA (tp H.d) ^ 2 = ιA (tp H.d) * ιA (tp H.d) by ring, this]
    ring
  have hsum := Finset.sum_congr rfl hcoord
  simp only [add_mul, Finset.sum_add_distrib] at hsum
  have e1 : ∑ k ∈ Finset.range C.n, ιA (tp (lget g.c k)) *
      (ιA (tp H.d) ^ 2 * ιA (tp w.E) * ιA (tp R.d)) * bE C B k =
      (ιA (tp H.d) ^ 2 * ιA (tp w.E) * ιA (tp R.d)) *
        ∑ k ∈ Finset.range C.n, ιA (tp (lget g.c k)) * bE C B k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range C.n, ιA (tp g.d) * ιA (tp R.d) * ιA (tp (dcoord C.n w H k)) *
      bE C B k = ιA (tp g.d) * ιA (tp R.d) *
        (ιA (tp w.E) * ιA (tp H.d) ^ 2 * (H.val C B)′) := by
    rw [hdv, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ k ∈ Finset.range C.n, ιA (tp (lget R.c k)) *
      (ιA (tp g.d) * ιA (tp H.d) ^ 2 * ιA (tp w.E)) * bE C B k =
      (ιA (tp g.d) * ιA (tp H.d) ^ 2 * ιA (tp w.E)) *
        ∑ k ∈ Finset.range C.n, ιA (tp (lget R.c k)) * bE C B k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3] at hsum
  unfold BElt.val at hsum ⊢
  have u1 := mul_inv_cancel₀ hg
  have u2 := mul_inv_cancel₀ hRd
  linear_combination hsum +
    (ιA (tp H.d) ^ 2 * ιA (tp w.E) * ιA (tp R.d) *
      ∑ k ∈ Finset.range C.n, ιA (tp (lget g.c k)) * bE C B k) * u1 -
    (ιA (tp g.d) * ιA (tp H.d) ^ 2 * ιA (tp w.E) *
      ∑ k ∈ Finset.range C.n, ιA (tp (lget R.c k)) * bE C B k) * u2

end Sound

section Nil

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {c : MaxCert K}
  (h : BasisFacts C B c)
include h

end Nil

end Risch.GK.GCInt
