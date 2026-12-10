import Risch.AlgC.M4.P3.H1
import Risch.AlgC.M1.Herm
import Risch.AlgC.M1.HermExist

/-!
# ADR 0062 P3: P3-D1 `derivP`, the derivative matrix for class P (signed off 2026-12-09)

`R = det(A)` for `A` the matrix of multiplication by `F_y` on `ℚ(x)[y]/F` in the power basis (the norm of `F_y`);
`Q = Σ qₖ yᵏ` with `qₖ = det(A with column k := e₀)` (Cramer), so `F_y·Q ≡ R (mod F)`; `E = R / gcd(R, R′)`, the
squarefree part; `Mᵢⱼ = Wᵢⱼ·E/R` with `Wᵢ` the coordinates of `−i·yⁱ⁻¹·F_x·Q mod F` (`E·(yⁱ)′ = (E/R)·Wᵢ`; the division
is exact by H1).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open CompPoly Risch.GC Risch.GCInt

/-- `yʲ` as a coordinate list. -/
def ymon (j : ℕ) : List PQ := (List.range (j + 1)).map fun k => if k = j then 1 else 0

/-- Multiplication by `F_y` modulo `F` on the power basis: column `j` holds the coordinates of `yʲ·F_y mod F`. -/
def fyMat (C : Curve) : Mat :=
  (List.range C.n).map fun i => (List.range C.n).map fun j =>
    lget (yreduce C.n C.low (lmul (ymon j) (ldy (fL C)))) i

/-- `R = det(A)`. -/
def resP (C : Curve) : PQ := mdet (fyMat C) C.n

/-- `A` with column `k` replaced by `e₀`. -/
def colRepl (A : Mat) (n k : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if j = k then (if i = 0 then 1 else 0) else mget A i j

/-- Cramer's `Q`: `qₖ = det(A with column k := e₀)`, so `A·q = R·e₀`. -/
def qP (C : Curve) : List PQ := (List.range C.n).map fun k => mdet (colRepl (fyMat C) C.n k) C.n

/-- The squarefree part `R / gcd(R, R′)`. -/
def radP (R : PQ) : PQ := R / (CPolynomial.normXgcd R (CPolynomial.derivative R)).1

/-- The coordinates of `−i·yⁱ⁻¹·F_x·Q mod F`. -/
def wP (C : Curve) (i : ℕ) : List PQ :=
  yreduce C.n C.low (lscale (-(pC (i : ℚ))) (lmul (ymon (i - 1)) (lmul (ldx (fL C)) (qP C))))

/-- **P3-D1 (top-level).** The derivative matrix of class P on the power basis: `E·(yⁱ)′ = Σⱼ Mᵢⱼ yʲ`. -/
def derivP (C : Curve) : DerivW :=
  let R := resP C
  let E := radP R
  ⟨E, (List.range C.n).map fun i => (List.range C.n).map fun j => lget (wP C i) j * E / R⟩

/-! ### The identities in `FF C` -/

section Proofs

open Polynomial Matrix

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "tp" => CPolynomial.toPoly

lemma lget_ymon (j k : ℕ) : lget (ymon j) k = if k = j then 1 else 0 := by
  by_cases hk : k < j + 1
  · simp [ymon, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  · rw [lget_eq_zero (by simp [ymon]; omega), ite_eq_right (by omega)]

lemma yval_ymon (j : ℕ) : yval C (ymon j) = yF C ^ j := by
  rw [yval_eq_sum C _ (j + 1) (by simp [ymon]), Finset.sum_eq_single j]
  · rw [lget_ymon, ite_eq_left rfl, CPolynomial.toPoly_one, map_one, one_mul]
  · intro k _ hk; rw [lget_ymon, ite_eq_right hk, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma length_yreduce (n : ℕ) (low u : List PQ) : (yreduce n low u).length = n := by
  rw [yreduce_eq]; simp

lemma mget_fyMat {i j : ℕ} (hi : i < C.n) (hj : j < C.n) :
    mget (fyMat C) i j = lget (yreduce C.n C.low (lmul (ymon j) (ldy (fL C)))) i := by
  simp [mget, fyMat, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj, lget]

variable (hv : C.low.length = C.n)
include hv

/-- Column `j` of `A`: `F_y·yʲ = Σᵢ Aᵢⱼ yⁱ`. -/
lemma fy_mul_ymon (j : ℕ) (hj : j < C.n) :
    yval C (ldy (fL C)) * yF C ^ j = ∑ i ∈ Finset.range C.n, ιA (tp (mget (fyMat C) i j)) * yF C ^ i := by
  rw [← yval_ymon (C := C) j, mul_comm, ← yval_lmul, ← yval_yreduce C hv,
    yval_eq_sum C _ C.n (length_yreduce _ _ _).le]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mget_fyMat (Finset.mem_range.1 hi) hj]

omit hv in
lemma toMat_colRepl (A : Mat) (n : ℕ) (hn : 0 < n) (k : Fin n) :
    toMat (colRepl A n k) n = (toMat A n).updateCol k (Pi.single ⟨0, hn⟩ 1) := by
  ext i j
  simp only [toMat, Matrix.of_apply, Matrix.updateCol_apply, colRepl, mget, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]
  · rw [ite_eq_right (fun h => hjk (Fin.ext h)), ite_eq_right hjk]

omit hv in
lemma lget_qP {k : ℕ} (hk : k < C.n) : lget (qP C) k = mdet (colRepl (fyMat C) C.n k) C.n := by
  simp [qP, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk]

omit hv in
/-- Cramer: `Σₖ Aᵢₖ qₖ = R·δᵢ₀`. -/
lemma cramer_row (hn : 0 < C.n) (i : Fin C.n) :
    ∑ k : Fin C.n, tp (mget (fyMat C) i k) * tp (lget (qP C) k) = if (i : ℕ) = 0 then tp (resP C) else 0 := by
  have h := congrFun (Matrix.mulVec_cramer (toMat (fyMat C) C.n) (Pi.single ⟨0, hn⟩ 1)) i
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  rw [resP, toPoly_mdet]
  convert h using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [lget_qP k.2, toPoly_mdet, toMat_colRepl _ _ hn k]; rfl
  · simp [Fin.ext_iff]

/-- `F_y·Q = R` in `FF C`. -/
lemma fy_mul_qP (hn : 0 < C.n) : yval C (ldy (fL C)) * yval C (qP C) = ιA (tp (resP C)) := by
  rw [yval_eq_sum C (qP C) C.n (by simp [qP]), Finset.mul_sum]
  have : ∀ k ∈ Finset.range C.n, yval C (ldy (fL C)) * (ιA (tp (lget (qP C) k)) * yF C ^ k) =
      ∑ i ∈ Finset.range C.n, ιA (tp (mget (fyMat C) i k) * tp (lget (qP C) k)) * yF C ^ i := fun k hk => by
    rw [mul_left_comm, fy_mul_ymon hv k (Finset.mem_range.1 hk), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  rw [Finset.sum_eq_single 0]
  · have := cramer_row (C := C) hn ⟨0, hn⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => tp (mget (fyMat C) 0 k) * tp (lget (qP C) k))] at this
    simp only at this
    rw [this, if_pos trivial, pow_zero, mul_one]
  · intro i hi hi0
    have := cramer_row (C := C) hn ⟨i, Finset.mem_range.1 hi⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => tp (mget (fyMat C) i k) * tp (lget (qP C) k))] at this
    simp only at this
    rw [this, ite_eq_right hi0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

/-- `F_y·Σ vₖ yᵏ = Σᵢ (A·v)ᵢ yⁱ`. -/
lemma fy_mulVec (v : Fin C.n → ℚ[X]) :
    yval C (ldy (fL C)) * ∑ k : Fin C.n, ιA (v k) * yF C ^ (k : ℕ) =
      ∑ i : Fin C.n, ιA ((toMat (fyMat C) C.n *ᵥ v) i) * yF C ^ (i : ℕ) := by
  rw [Finset.mul_sum]
  have : ∀ k : Fin C.n, yval C (ldy (fL C)) * (ιA (v k) * yF C ^ (k : ℕ)) =
      ∑ i : Fin C.n, ιA (toMat (fyMat C) C.n i k * v k) * yF C ^ (i : ℕ) := fun k => by
    rw [mul_left_comm, fy_mul_ymon hv k k.2, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => ιA (v k) * (ιA (tp (mget (fyMat C) i k)) * yF C ^ i))]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; simp only [toMat, Matrix.of_apply]; ring
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← map_sum]; rfl

/-- `R ≠ 0`: `A` is invertible over `ℚ(x)` because `F_y ≠ 0` in `FF C`. -/
lemma resP_ne (hn : 2 ≤ C.n) : tp (resP C) ≠ 0 := by
  intro h0
  rw [resP, toPoly_mdet] at h0
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hsum := fy_mulVec hv v
  rw [hAv] at hsum
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hsum
  have hS := (mul_eq_zero.1 hsum).resolve_left (yval_fy_ne hv hn)
  let g : ℕ → RatFunc ℚ := fun i => if h : i < C.n then algebraMap ℚ[X] (RatFunc ℚ) (v ⟨i, h⟩) else 0
  have hg : ∑ i ∈ Finset.range C.n, g i • yF C ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i • yF C ^ i), ← hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, i.2, ↓reduceDIte, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  apply hv0
  funext i
  have := powers_indep C hv g hg i i.2
  simp only [g, i.2, ↓reduceDIte] at this
  exact IsFractionRing.injective _ _ (by rw [this, Pi.zero_apply, map_zero])

omit hv in
lemma toPoly_radP (R : PQ) : tp (radP R) = Risch.AlgC.M1.SqfPart.sq (tp R) := by
  rw [radP, Risch.Poly.toPoly_div', CPolynomial.normXgcd_fst_toPoly, CPolynomial.derivative_toPoly]; rfl

omit hv in
lemma toPolyY_ldy (u : List PQ) : toPolyY (ldy u) = derivative (toPolyY u) := by
  ext1 i
  rw [coeff_toPolyY, lget_ldy, Polynomial.coeff_derivative, coeff_toPolyY, CPolynomial.toPoly_mul, pC,
    CPolynomial.C_toPoly, mul_comm]
  simp

omit hv in
lemma toPolyY_ldx (u : List PQ) : toPolyY (ldx u) = dXL (toPolyY u) := by
  ext1 i
  rw [coeff_toPolyY, lget_ldx, Risch.AlgC.M4.coeff_dXL', coeff_toPolyY, CPolynomial.derivative_toPoly]

omit hv in
lemma toFFB_eq_yval (u : List PQ) : toFFB C (toPolyY u) = yval C u := by
  simp only [toFFB, RingHom.comp_apply, Risch.G5.K.toFFK, AdjoinRoot.lift_mk, yval]

/-- The cofactors for H1: `F·P + F_y·Q = R` with `Q = Σ qₖ yᵏ`. -/
lemma exists_PQ (hn : 0 < C.n) : ∃ P : ℚ[X][X],
    C.toPoly * P + derivative C.toPoly * toPolyY (qP C) = Polynomial.C (tp (resP C)) := by
  have h := fy_mul_qP hv hn
  rw [← toFFB_eq_yval, ← toFFB_eq_yval, toPolyY_ldy, toPolyY_fL C hv, ← map_mul] at h
  have h2 : toFFB C (derivative C.toPoly * toPolyY (qP C) - Polynomial.C (tp (resP C))) = 0 := by
    rw [map_sub, h]
    simp [toFFB, Risch.G5.K.toFFK, AdjoinRoot.lift_mk]
  have h3 : AdjoinRoot.mk C.toPoly (derivative C.toPoly * toPolyY (qP C) - Polynomial.C (tp (resP C))) = 0 :=
    toFFK_injective C (by rw [map_zero]; exact h2)
  obtain ⟨s, hs⟩ := AdjoinRoot.mk_eq_zero.1 h3
  exact ⟨-s, by linear_combination hs⟩

omit hv in
lemma mget_derivP {i j : ℕ} (hi : i < C.n) (hj : j < C.n) :
    mget (derivP C).M i j = lget (wP C i) j * radP (resP C) / resP C := by
  simp [derivP, mget, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj]

lemma yval_wP (i : ℕ) :
    yval C (wP C i) = -(ιA (tp (pC (i : ℚ)))) * yF C ^ (i - 1) * yval C (ldx (fL C)) * yval C (qP C) := by
  rw [wP, yval_yreduce C hv, yval_lscale, yval_lmul, yval_lmul, yval_ymon, CPolynomial.toPoly_neg, map_neg]
  ring

/-- **Exactness of `derivP`'s divisions** (by H1): `toPoly Mᵢⱼ` is H1's matrix. -/
theorem derivP_eq_matId (hn : 2 ≤ C.n)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) :
    ∃ M : Fin C.n → Fin C.n → ℚ[X], MatId C (tp (radP (resP C))) M ∧
      ∀ i j : Fin C.n, tp (mget (derivP C).M i j) = M i j := by
  classical
  have hR := resP_ne hv hn
  obtain ⟨P, hPQ⟩ := exists_PQ hv (by omega)
  have hE0 : tp (radP (resP C)) ≠ 0 := by rw [toPoly_radP]; exact (Risch.AlgC.M1.SqfPart.squarefree_sq hR).ne_zero
  have hEsq : IsCoprime (tp (radP (resP C))) (derivative (tp (radP (resP C)))) := by
    rw [toPoly_radP]
    exact PerfectField.separable_iff_squarefree.2 (Risch.AlgC.M1.SqfPart.squarefree_sq hR)
  have hRE : ∀ V : ℚ[X], Prime V → V ∣ tp (resP C) → V ∣ tp (radP (resP C)) := fun V hV hVR => by
    rw [toPoly_radP]; exact Risch.AlgC.M1.SqfPart.prime_dvd_sq hR hV hVR
  obtain ⟨M, hM⟩ := exists_matId C hsm _ _ P _ hPQ hR hRE hEsq
  refine ⟨M, hM, fun i j => ?_⟩
  -- `R·Σ Mᵢⱼ yʲ = E·Wᵢ` in `FF C`
  have hfy := yval_fy_ne hv hn
  have hrow : ιA (tp (resP C)) * ∑ j : Fin C.n, ιA (M i j) * yF C ^ (j : ℕ) =
      ιA (tp (radP (resP C))) * yval C (wP C i) := by
    obtain ⟨q, hq⟩ := hM i
    have h := congrArg (toFFB C) hq
    rw [show toFFB C (C.toPoly * q) = 0 by
      rw [map_mul, show toFFB C C.toPoly = 0 by rw [← toPolyY_fL C hv, toFFB_eq_yval, yval_fL hv], zero_mul]] at h
    simp only [map_sub, map_mul, map_pow, map_neg, map_sum] at h
    have eC : ∀ r : ℚ[X], toFFB C (Polynomial.C r) = ιA r := fun r => by
      simp [toFFB, Risch.G5.K.toFFK, AdjoinRoot.lift_mk]
    have eX : toFFB C X = yF C := by simp [toFFB, Risch.G5.K.toFFK, AdjoinRoot.lift_mk]
    simp only [eC, eX] at h
    rw [show toFFB C (dXL C.toPoly) = yval C (ldx (fL C)) by rw [← toPolyY_fL C hv, ← toPolyY_ldx, toFFB_eq_yval],
      show toFFB C (derivative C.toPoly) = yval C (ldy (fL C)) by
        rw [← toPolyY_fL C hv, ← toPolyY_ldy, toFFB_eq_yval]] at h
    apply mul_left_cancel₀ hfy
    rw [yval_wP hv, ← fy_mul_qP hv (by omega)]
    have hi : ιA (tp (pC ((i : ℕ) : ℚ))) = ιA ((i : ℕ) : ℚ[X]) := by simp [pC, CPolynomial.C_toPoly]
    rw [hi]
    linear_combination (-(yval C (ldy (fL C)) * yval C (qP C))) * h
  -- coordinates
  have hW : yval C (wP C i) = ∑ j : Fin C.n, ιA (tp (lget (wP C i) j)) * yF C ^ (j : ℕ) := by
    rw [yval_eq_sum C _ C.n (by rw [wP, length_yreduce]),
      ← Fin.sum_univ_eq_sum_range (fun j => ιA (tp (lget (wP C i) j)) * yF C ^ j)]
  let g : ℕ → RatFunc ℚ := fun j => if h : j < C.n then
    algebraMap ℚ[X] (RatFunc ℚ) (tp (resP C) * M i ⟨j, h⟩ - tp (radP (resP C)) * tp (lget (wP C i) j)) else 0
  have hg : ∑ k ∈ Finset.range C.n, g k • yF C ^ k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g k • yF C ^ k)]
    have : ∀ k : Fin C.n, g k • yF C ^ (k : ℕ) = ιA (tp (resP C)) * (ιA (M i k) * yF C ^ (k : ℕ)) -
        ιA (tp (radP (resP C))) * (ιA (tp (lget (wP C i) k)) * yF C ^ (k : ℕ)) := fun k => by
      simp only [g, k.2, ↓reduceDIte, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, map_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow,
      hW, sub_self]
  have hc := powers_indep C hv g hg j j.2
  simp only [g, j.2, ↓reduceDIte] at hc
  have hc' : tp (resP C) * M i j = tp (radP (resP C)) * tp (lget (wP C i) j) := by
    exact sub_eq_zero.1 ((map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).1 hc)
  rw [mget_derivP i.2 j.2, Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, mul_comm, ← hc',
    mul_div_cancel_left₀ _ hR]

omit hv in
lemma yval_ldy_powB (i : ℕ) (hi : i < C.n) :
    yval C (ldy ((powB C.n).num.getD i [])) = ιA ((i : ℕ) : ℚ[X]) * yF C ^ (i - 1) := by
  rw [yval_eq_sum C _ C.n (le_trans (Risch.AlgC.M1.length_ldy_le _) (Risch.AlgC.M1.length_powB_num C.n i hi).le)]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [Finset.sum_eq_zero fun j _ => by
      rw [lget_ldy, Risch.AlgC.M1.lget_powB_num _ _ _ hi, ite_eq_right (by omega), mul_zero,
        CPolynomial.toPoly_zero, map_zero, zero_mul]]
    simp
  · rw [Finset.sum_eq_single (i - 1)]
    · rw [lget_ldy, Risch.AlgC.M1.lget_powB_num _ _ _ hi, ite_eq_left ⟨by omega, by omega⟩, mul_one,
        show i - 1 + 1 = i by omega, pC, CPolynomial.C_toPoly]
      simp
    · intro j _ hj
      rw [lget_ldy, Risch.AlgC.M1.lget_powB_num _ _ _ hi, ite_eq_right (by omega), mul_zero,
        CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h


end Proofs

section Top

open Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **P3-S1 (top-level; signed off 2026-12-09).** `derivP` passes the derivative-matrix check on class P. -/
theorem checkDeriv_derivP (C : Curve) [Fact (Irreducible C.toPolyK)] (hC : ClassP C) :
    checkDeriv C (powB C.n) (derivP C) = true := by
  obtain ⟨hshape, -, hsm⟩ := hC
  have hn3 : 3 ≤ C.n := hshape.1
  have hv : C.low.length = C.n := hshape.2.1
  obtain ⟨M, hM, hMeq⟩ := derivP_eq_matId (C := C) hv (by omega) hsm
  have hR := resP_ne (C := C) hv (by omega)
  have hE : (derivP C).E ≠ 0 := fun h0 => by
    have : tp (radP (resP C)) = 0 := by
      change tp (derivP C).E = 0; rw [h0, CPolynomial.toPoly_zero]
    rw [toPoly_radP] at this
    exact (Risch.AlgC.M1.SqfPart.squarefree_sq hR).ne_zero this
  have hlen : (powB C.n).num.length = C.n := by simp [powB]
  have hdlen : (powB C.n).den.length = C.n := by simp [powB]
  have hd1 : CPolynomial.derivative (1 : PQ) = 0 := CPolynomial.toPoly_injective (by
    rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_one, Polynomial.derivative_one, CPolynomial.toPoly_zero])
  unfold checkDeriv
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨by simp [Curve.Valid, hv]; omega, hlen⟩, hdlen⟩, hE⟩,
    fun j hj => ⟨?_, decide_eq_true (Risch.AlgC.M1.length_powB_num C.n j hj).le⟩⟩, fun i hi => ?_⟩
  · rw [Risch.AlgC.M1.lget_powB_den _ _ hj]; exact one_ne_zero
  · have hyr : ∀ u, (yreduce C.n C.low u).length = C.n := fun u => length_yreduce _ _ _
    refine Risch.AlgC.M1.leqN_of_yval hv (hyr _).le (hyr _).le ?_
    rw [yval_yreduce C hv, yval_yreduce C hv]
    have hlN : (ldx ((powB C.n).num.getD i [])).length ≤ C.n := by
      simp only [ldx, List.length_map]; exact (Risch.AlgC.M1.length_powB_num C.n i hi).le
    have hNx : yval C (ldx ((powB C.n).num.getD i [])) = 0 := by
      rw [yval_eq_sum C _ C.n hlN]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lget_ldx, Risch.AlgC.M1.lget_powB_num _ _ _ hi]
      split_ifs
      · rw [hd1, CPolynomial.toPoly_zero, map_zero, zero_mul]
      · rw [CPolynomial.derivative_zero, CPolynomial.toPoly_zero, map_zero, zero_mul]
    have hsum : ∑ k ∈ Finset.range C.n, yval C (lscale (mget (derivP C).M i k *
        denExcept (powB C.n) C.n k) ((powB C.n).num.getD k [])) =
        ∑ k : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (M ⟨i, hi⟩ k) * yF C ^ (k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => yval C (lscale (mget (derivP C).M i k *
        denExcept (powB C.n) C.n k) ((powB C.n).num.getD k [])))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [yval_lscale, Risch.AlgC.M1.yval_powB_num k k.2, CPolynomial.toPoly_mul,
        Risch.AlgC.M1.toPoly_denExcept_powB, mul_one, ← hMeq ⟨i, hi⟩ k]
    rw [yval_lscale, yval_ladd, yval_lmul, yval_ladd, yval_lscale, yval_lscale, yval_lscale, yval_lmul,
      yval_lscale, yval_lmul, yval_lsum, hsum, hNx, Risch.AlgC.M1.lget_powB_den _ _ hi, hd1, neg_zero,
      yval_ldy_powB (C := C) i hi]
    simp only [CPolynomial.toPoly_mul, Risch.AlgC.M1.toPoly_denExcept_powB, CPolynomial.toPoly_neg,
      CPolynomial.toPoly_one, CPolynomial.toPoly_zero, map_mul, map_neg, map_one, map_zero, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul]
    -- `MatId` in `FF C`
    obtain ⟨q, hq⟩ := hM ⟨i, hi⟩
    have h := congrArg (toFFB C) hq
    rw [show toFFB C (C.toPoly * q) = 0 by
      rw [map_mul, show toFFB C C.toPoly = 0 by rw [← toPolyY_fL C hv, toFFB_eq_yval, yval_fL hv], zero_mul]] at h
    have eC : ∀ r : ℚ[X], toFFB C (Polynomial.C r) = algebraMap (Polynomial ℚ) (FF C) r := fun r => by
      simp [toFFB, Risch.G5.K.toFFK, AdjoinRoot.lift_mk]
    have eX : toFFB C X = yF C := by simp [toFFB, Risch.G5.K.toFFK, AdjoinRoot.lift_mk]
    simp only [map_sub, map_mul, map_pow, map_neg, map_sum, eC, eX] at h
    rw [show toFFB C (dXL C.toPoly) = yval C (ldx (fL C)) by rw [← toPolyY_fL C hv, ← toPolyY_ldx, toFFB_eq_yval],
      show toFFB C (derivative C.toPoly) = yval C (ldy (fL C)) by
        rw [← toPolyY_fL C hv, ← toPolyY_ldy, toFFB_eq_yval]] at h
    change algebraMap (Polynomial ℚ) (FF C) (tp (radP (resP C))) * _ = _
    linear_combination h

end Top

end Risch.AlgC.M4.P3
