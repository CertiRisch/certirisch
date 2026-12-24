import Risch.GK.C3.Defs
import Risch.GK.C3.Trager
import Risch.GK.M4.P3.HermProof
import Risch.GK.M1.P2
import Risch.GK.C3.Lcm

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3-S1, C3-S2: the derivative matrix on C1's basis

Ported from `Risch/GC/C3/DerivC.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `yval_wnum` (A1): `yval(P_j) = R·d_j²·b_j′` (`F_y·Q = R`, the derivative of `N/d`);
* `cramer_sum` (A2): `Σₖ det(Nmᵀ with column k := P)·N_k(y) = det Nm·P(y)`;
* the gcd reduction and the lcm fold (A3);
* **`derivC_matId`**: `E·bᵢ′ = Σₖ Mᵢₖ bₖ`; **C3-S1 `checkDeriv_derivC`**; **C3-S2 `squarefree_derivC_E`** (Lemma [1]).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding checkDeriv_derivC coord_facts cramer_sum den0_ne derivC_E_facts derivC_matId detN_ne mget_derivC mget_nmT shape_of_checkMax yval_wnum


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly Risch.GK.GCInt Risch.GK.M4.P3
open Risch.GC hiding algebraMap_injective bE hk toMat toPoly_denExcept_mul toPoly_mdet yval yval_eq_sum yval_ladd yval_lmul yval_lscale yval_yreduce
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3d (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **A1.** `yval(P_j) = R·d_j²·b_j′`. -/
lemma yval_wnum (hv : C.low.length = C.n) (hn : 2 ≤ C.n) (j : ℕ) (hd : tp (lget B.den j) ≠ 0) :
    yval C (wnum C B j) = ιA (tp (resP C)) * ιA (tp (lget B.den j)) ^ 2 * (bE C B j)′ := by
  set N := B.num.getD j []
  set d := tp (lget B.den j)
  have hd0 : ιA d ≠ 0 := fun h => hd ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  have hQ := fy_mul_qP (C := C) hv (by omega)
  have hy := yprime (C := C) hv
  have h2 : bE C B j * ιA d = yval C N := by
    rw [bE, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  have h1 : (bE C B j)′ * ιA d + bE C B j * ιA (Polynomial.derivative d) =
      yval C (ldx N) + yval C (ldy N) * (yF C)′ := by
    rw [← deriv_ιA, ← deriv_yval, ← h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  simp only [wnum]
  rw [yval_yreduce C hv]
  simp only [yval_lscale, yval_ladd, yval_lmul, yval_yreduce C hv, CPolynomial.toPoly_neg,
    CPolynomial.derivative_toPoly, map_neg]
  linear_combination (-(ιA (tp (resP C)) * ιA d)) * h1 + (ιA (tp (resP C)) * ιA (Polynomial.derivative d)) * h2 +
    (-(ιA d * yval C (ldy N) * yval C (qP C))) * hy + (ιA d * yval C (ldy N) * (yF C)′) * hQ

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma mget_nmT {n l k : ℕ} (hl : l < n) (hk : k < n) : mget (nmT B n) l k = lget (B.num.getD k []) l := by
  simp [nmT, mget, List.getD_eq_getElem?_getD, List.getElem?_range hl, List.getElem?_range hk]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **A2 (Cramer).** `Σₖ det(Nmᵀ with column k := P)·N_k(y) = det Nm·P(y)`. -/
lemma cramer_sum (hlen : ∀ k < C.n, (B.num.getD k []).length ≤ C.n) (P : List (Poly K)) (hP : P.length ≤ C.n) :
    ∑ k ∈ Finset.range C.n, ιA (tp (mdet (colReplV (nmT B C.n) C.n k P) C.n)) * yval C (B.num.getD k []) =
      ιA (tp (mdet (nmT B C.n) C.n)) * yval C P := by
  classical
  set n := C.n
  set A := toMat (nmT B n) n
  set b : Fin n → K[X] := fun l => tp (lget P l)
  have hcr := Matrix.mulVec_cramer A b
  have hck : ∀ k : Fin n, tp (mdet (colReplV (nmT B n) n k P) n) = A.cramer b k := by
    intro k
    rw [Matrix.cramer_apply, toPoly_mdet, toMat_colReplV]
  have hA : ∀ l k : Fin n, A l k = tp (lget (B.num.getD k []) l) := fun l k => by
    simp only [A, toMat, Matrix.of_apply, mget_nmT l.2 k.2]
  have hyv : ∀ u : List (Poly K), u.length ≤ n → yval C u = ∑ l : Fin n, ιA (tp (lget u l)) * yF C ^ (l : ℕ) :=
    fun u hu => by rw [yval_eq_sum C u n hu, Fin.sum_univ_eq_sum_range (fun l => ιA (tp (lget u l)) * yF C ^ l)]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (mdet (colReplV (nmT B n) n k P) n)) *
    yval C (B.num.getD k [])), hyv P hP, Finset.mul_sum]
  have hk : ∀ k : Fin n, ιA (tp (mdet (colReplV (nmT B n) n k P) n)) * yval C (B.num.getD k []) =
      ∑ l : Fin n, ιA (A l k * A.cramer b k) * yF C ^ (l : ℕ) := by
    intro k
    rw [hyv _ (hlen k k.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hck, hA, map_mul]; ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := congrFun hcr l
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hl
  rw [← Finset.sum_mul, ← map_sum, hl, map_mul, toPoly_mdet]
  ring

section Matrix

variable {mc : MaxCert K}

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma detN_ne (hmax : Risch.GC.K.BasisFacts C B mc) : tp (mdet (nmT B C.n) C.n) ≠ 0 :=
  Risch.Poly.toPoly_ne_zero hmax.det

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `coord`'s denominator before reduction. -/
lemma den0_ne (hmax : Risch.GC.K.BasisFacts C B mc) {j : ℕ} (hj : j < C.n) :
    tp (resP C * lget B.den j * lget B.den j * mdet (nmT B C.n) C.n) ≠ 0 := by
  have hd := Risch.Poly.toPoly_ne_zero (hmax.order.den_ne j hj)
  simp only [CPolynomial.toPoly_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (resP_ne (C := C) hmax.order.valid.1 hmax.order.valid.2) hd) hd)
    (detN_ne hmax)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma coord_facts (hmax : Risch.GC.K.BasisFacts C B mc) {j : ℕ} (hj : j < C.n) (k : ℕ) :
    tp (coord C B j k).2 ≠ 0 ∧
      tp (coord C B j k).1 * tp (resP C * lget B.den j * lget B.den j * mdet (nmT B C.n) C.n) =
        tp (lget B.den k * mdet (colReplV (nmT B C.n) C.n k (wnum C B j)) C.n) * tp (coord C B j k).2 ∧
      IsCoprime (tp (coord C B j k).1) (tp (coord C B j k).2) :=
  red_facts _ _ (den0_ne hmax hj)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma derivC_E_facts (hmax : Risch.GC.K.BasisFacts C B mc) :
    tp (derivC C B).E ≠ 0 ∧ (∀ j < C.n, ∀ k < C.n, tp (coord C B j k).2 ∣ tp (derivC C B).E) ∧
      ∀ D, (∀ j < C.n, ∀ k < C.n, tp (coord C B j k).2 ∣ D) → tp (derivC C B).E ∣ D := by
  have hrows : ∀ row ∈ (List.range C.n).map (fun j => (List.range C.n).map fun k => coord C B j k),
      ∀ c ∈ row, tp c.2 ≠ 0 := by
    intro row hrow c hc
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨j, hj, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact (coord_facts hmax hj k).1
  obtain ⟨h1, -, h3, h4⟩ := fold2_facts _ 1 (by rw [CPolynomial.toPoly_one]; exact one_ne_zero) hrows
  refine ⟨h1, fun j hj k hk => h3 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) _
    (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), fun D hD => h4 D (by rw [CPolynomial.toPoly_one]; exact one_dvd _)
    fun row hrow c hc => ?_⟩
  simp only [List.mem_map, List.mem_range] at hrow
  obtain ⟨j, hj, rfl⟩ := hrow
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact hD j hj k hk

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma mget_derivC {j k : ℕ} (hj : j < C.n) (hk : k < C.n) :
    mget (derivC C B).M j k = (coord C B j k).1 * (derivC C B).E / (coord C B j k).2 := by
  simp [derivC, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    List.getElem?_range hk]

/-- **`E·bⱼ′ = Σₖ Mⱼₖ bₖ`** for `derivC` on C1's basis. -/
theorem derivC_matId (hmax : Risch.GC.K.BasisFacts C B mc) {j : ℕ} (hj : j < C.n) :
    ιA (tp (derivC C B).E) * (bE C B j)′ =
      ∑ k ∈ Finset.range C.n, ιA (tp (mget (derivC C B).M j k)) * bE C B k := by
  obtain ⟨hl, hn⟩ := hmax.order.valid
  obtain ⟨hE0, hEd, -⟩ := derivC_E_facts hmax
  set E := tp (derivC C B).E
  set den0 := tp (resP C * lget B.den j * lget B.den j * mdet (nmT B C.n) C.n)
  have hden0 : ιA den0 ≠ 0 := fun h => den0_ne hmax hj ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  -- each term
  have hterm : ∀ k < C.n, ιA (tp (mget (derivC C B).M j k)) * bE C B k =
      ιA E * (ιA den0)⁻¹ * (ιA (tp (mdet (colReplV (nmT B C.n) C.n k (wnum C B j)) C.n)) *
        yval C (B.num.getD k [])) := by
    intro k hk
    obtain ⟨hc2, hcross, -⟩ := coord_facts hmax hj k
    have hdk := Risch.Poly.toPoly_ne_zero (hmax.order.den_ne k hk)
    have hc2' : ιA (tp (coord C B j k).2) ≠ 0 := fun h => hc2 ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
    have hdk' : ιA (tp (lget B.den k)) ≠ 0 := fun h => hdk ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
    have hM : tp (mget (derivC C B).M j k) * tp (coord C B j k).2 = tp (coord C B j k).1 * E := by
      rw [mget_derivC hj hk, Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, mul_comm]
      exact EuclideanDomain.mul_div_cancel' hc2 (dvd_mul_of_dvd_right (hEd j hj k hk) _)
    have hMF := congrArg ιA hM
    have hcF := congrArg ιA hcross
    simp only [map_mul, CPolynomial.toPoly_mul] at hMF hcF
    have hb : ιA (tp (lget B.den k)) * bE C B k = yval C (B.num.getD k []) := by
      rw [bE, mul_comm, mul_assoc, inv_mul_cancel₀ hdk', mul_one]
    have hm0 : ιA (tp (mget (derivC C B).M j k)) * ιA den0 =
        ιA E * (ιA (tp (lget B.den k)) * ιA (tp (mdet (colReplV (nmT B C.n) C.n k (wnum C B j)) C.n))) := by
      apply mul_right_cancel₀ hc2'
      simp only [den0, CPolynomial.toPoly_mul, map_mul] at hcF ⊢
      linear_combination (ιA (tp (resP C)) * ιA (tp (lget B.den j)) * ιA (tp (lget B.den j)) *
        ιA (tp (mdet (nmT B C.n) C.n))) * hMF + (ιA E) * hcF
    rw [← hb, eq_div_of_mul_eq hden0 hm0]
    field_simp
  rw [Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.1 hk), ← Finset.mul_sum,
    cramer_sum hmax.order.len _ (by unfold wnum; rw [length_yreduce]), yval_wnum hl hn j
      (Risch.Poly.toPoly_ne_zero (hmax.order.den_ne j hj))]
  have hD : ιA den0 = ιA (tp (resP C)) * ιA (tp (lget B.den j)) ^ 2 * ιA (tp (mdet (nmT B C.n) C.n)) := by
    simp only [den0, CPolynomial.toPoly_mul, map_mul]; ring
  rw [hD] at hden0 ⊢
  have hne : ∀ p : K[X], p ≠ 0 → ιA p ≠ 0 := fun p hp h => hp ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  have h1 := hne _ (resP_ne (C := C) hl hn)
  have h2 := hne _ (Risch.Poly.toPoly_ne_zero (hmax.order.den_ne j hj))
  have h3 := hne _ (detN_ne hmax)
  field_simp

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `checkMax`'s shape conjuncts. -/
lemma shape_of_checkMax (hB : checkMax C B mc = true) :
    C.Valid = true ∧ B.num.length = C.n ∧ B.den.length = C.n := by
  simp only [checkMax, checkMaxAt, Bool.and_eq_true, beq_iff_eq] at hB
  exact ⟨hB.1.1.1.1.1.1.1.1.1.1, hB.1.1.1.1.1.1.1.1.1.2, hB.1.1.1.1.1.1.1.1.2⟩

/-- **C3-S1.** On C1's basis, the derivative matrix passes `checkDeriv`. -/
theorem checkDeriv_derivC (hB : checkMax C B mc = true) : checkDeriv C B (derivC C B) = true := by
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨hl, hn⟩ := hmax.order.valid
  obtain ⟨hV, hnl, hdl⟩ := shape_of_checkMax hB
  obtain ⟨hE0, -, -⟩ := derivC_E_facts hmax
  unfold checkDeriv
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hV, hnl⟩, hdl⟩, fun h => hE0 (by rw [h, CPolynomial.toPoly_zero])⟩,
    fun j hj => ⟨hmax.order.den_ne j hj, hmax.order.len j hj⟩⟩, fun i hi => ?_⟩
  have hyr : ∀ u, (yreduce C.n C.low u).length = C.n := fun u => length_yreduce _ _ _
  refine Risch.GK.M1.leqN_of_yval hl (hyr _).le (hyr _).le ?_
  rw [yval_yreduce C hl, yval_yreduce C hl]
  simp only [yval_lscale, yval_ladd, yval_lmul, yval_lsum, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_neg, CPolynomial.derivative_toPoly, map_mul, map_neg]
  set N := B.num.getD i []
  set d := tp (lget B.den i)
  set dall := tp (denExcept B C.n C.n) with hdall
  have hd0 : ιA d ≠ 0 := fun h => (Risch.Poly.toPoly_ne_zero (hmax.order.den_ne i hi))
    ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  have hbk : ∀ k < C.n, ιA dall * bE C B k = yval C (B.num.getD k []) * ιA (tp (denExcept B C.n k)) :=
    fun k hk => by
      have hk0 : ιA (tp (lget B.den k)) ≠ 0 := fun h => (Risch.Poly.toPoly_ne_zero (hmax.order.den_ne k hk))
        ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
      rw [bE, hdall, ← toPoly_denExcept_mul B C.n k hk, map_mul]
      field_simp
  have h2 : bE C B i * ιA d = yval C N := by
    rw [bE, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  have h1 : (bE C B i)′ * ιA d + bE C B i * ιA (Polynomial.derivative d) =
      yval C (ldx N) + yval C (ldy N) * (yF C)′ := by
    rw [← deriv_ιA, ← deriv_yval, ← h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hy := yprime (C := C) hl
  have hM := derivC_matId hmax hi
  have hsum : ∑ k ∈ Finset.range C.n, ιA (tp (mget (derivC C B).M i k)) * ιA (tp (denExcept B C.n k)) *
      yval C (B.num.getD k []) = ιA dall * (ιA (tp (derivC C B).E) * (bE C B i)′) := by
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_left_comm, hbk k (Finset.mem_range.1 hk)]; ring
  rw [hsum]
  linear_combination (ιA (tp (derivC C B).E) * ιA dall) *
    (-(yval C (ldy (fL C)) * ιA d * h1) - ιA d * yval C (ldy N) * hy +
      yval C (ldy (fL C)) * ιA (Polynomial.derivative d) * h2)

end Matrix

end Risch.GK.C3
