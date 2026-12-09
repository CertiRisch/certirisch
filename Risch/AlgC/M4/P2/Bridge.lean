import Risch.AlgC.M4.P2.Taylor
import Risch.AlgC.M4.P2.CheckI
import Risch.AlgC.M4.C2

/-!
# ADR 0062 P2, I1–I5: the list bridges (§2.22)

Bivariate polynomials as lists of `y`-coefficients (`bivL`, from `Taylor.lean`): sums, products, `∂_x`, equality
(`addL`, `mulL`, `dxL`, `eqL`). The computable forms of T1's inputs: the top forms `F_n(1, Y)`, `F_{n−1}(1, Y)`
(`topK`, `subTopK`), the fibre at `x_A` (`fibK`), evaluation at a point (`evalK`), the shape (`shapeK`, I1) and
integrality (`curveIntK`). Each with its `toPoly` reading.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Polynomial Risch.GC.K Risch.G5.K CompPoly
open Risch.GC (pXK pCK Curve lget)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ### Bivariate lists -/

lemma coeff_bivL (cs : List (Poly K)) (i : ℕ) : (bivL cs).coeff i = CPolynomial.toPoly (cs.getD i 0) := by
  rw [bivL, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i < cs.length
  · rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (Ne.symm hj)) (fun h => absurd (Finset.mem_range.2 hi) h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (by rw [Finset.mem_range] at hj; omega)),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

lemma bivL_ext {a b : List (Poly K)} (h : ∀ i, a.getD i 0 = b.getD i 0) : bivL a = bivL b := by
  ext1 i; rw [coeff_bivL, coeff_bivL, h]

/-- Sum. -/
def addL (a b : List (Poly K)) : List (Poly K) :=
  (List.range (max a.length b.length)).map fun i => a.getD i 0 + b.getD i 0

/-- Product (convolution). -/
def mulL (a b : List (Poly K)) : List (Poly K) :=
  (List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

/-- `∂_x`, coefficientwise. -/
def dxL (a : List (Poly K)) : List (Poly K) := a.map CPolynomial.derivative

/-- Equality of the bivariate polynomials two lists denote. -/
def eqL (a b : List (Poly K)) : Bool :=
  (List.range (max a.length b.length)).all fun i => a.getD i 0 == b.getD i 0

lemma getD_range_map {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (i : ℕ) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

lemma getD_zero_of_le {a : List (Poly K)} {i : ℕ} (h : a.length ≤ i) : a.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma bivL_addL (a b : List (Poly K)) : bivL (addL a b) = bivL a + bivL b := by
  ext1 i
  rw [coeff_add, coeff_bivL, coeff_bivL, coeff_bivL, addL, getD_range_map, ← CPolynomial.toPoly_add]
  split_ifs with h
  · rfl
  · rw [getD_zero_of_le (by omega), getD_zero_of_le (by omega)]; simp

lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma toPoly_sum_range (n : ℕ) (f : ℕ → Poly K) :
    CPolynomial.toPoly (((List.range n).map f).sum) = ∑ i ∈ Finset.range n, CPolynomial.toPoly (f i) := by
  rw [← CPolynomial.ringEquiv_apply, map_list_sum, List.map_map, list_sum_map_range]; rfl

lemma bivL_mulL (a b : List (Poly K)) : bivL (mulL a b) = bivL a * bivL b := by
  ext1 k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_bivL, mulL, getD_range_map]
  simp only [coeff_bivL]
  split_ifs with h
  · rw [toPoly_sum_range]
    exact Finset.sum_congr rfl fun i _ => CPolynomial.toPoly_mul _ _
  · rw [CPolynomial.toPoly_zero]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [Finset.mem_range] at hi
    by_cases ha : i < a.length
    · rw [getD_zero_of_le (show b.length ≤ k - i by omega), CPolynomial.toPoly_zero, mul_zero]
    · rw [getD_zero_of_le (show a.length ≤ i by omega), CPolynomial.toPoly_zero, zero_mul]

lemma bivL_dxL (a : List (Poly K)) : bivL (dxL a) = dXL (bivL a) := by
  ext1 i
  rw [coeff_bivL, dXL, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right hj) (fun h => by
      rw [mem_support_iff, not_not] at h; simp [h]), ite_eq_left rfl, coeff_bivL, dxL,
    ← CPolynomial.derivative_toPoly]
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    simp [List.getElem?_eq_getElem hi]
  · rw [getD_zero_of_le (by simpa [dxL] using hi), getD_zero_of_le (by omega)]
    simp

lemma eqL_iff (a b : List (Poly K)) : eqL a b = true ↔ bivL a = bivL b := by
  rw [eqL, List.all_eq_true]
  constructor
  · intro h
    refine bivL_ext fun i => ?_
    by_cases hi : i < max a.length b.length
    · simpa using h i (List.mem_range.2 hi)
    · rw [getD_zero_of_le (by omega), getD_zero_of_le (by omega)]
  · intro h i _
    have := congrArg (fun F => F.coeff i) h
    simp only [coeff_bivL] at this
    simpa using CPolynomial.toPoly_injective this

/-! ### The curve's forms -/

lemma csC_getD (C : Curve K) (i : ℕ) :
    (csC C).getD i 0 = if i < C.n then C.low.getD i 0 else if i = C.n then 1 else 0 := by
  rw [csC, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simpa using h1)]; simp [List.getElem?_range h1]
  · subst h2; rw [List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

lemma coeff_toPoly_C (C : Curve K) (i : ℕ) :
    C.toPoly.coeff i = if i < C.n then CPolynomial.toPoly (C.low.getD i 0) else if i = C.n then 1 else 0 := by
  rw [← bivL_csC, coeff_bivL, csC_getD]
  split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]

/-- `F_n(1, Y)`, computable. -/
def topK (C : Curve K) : Poly K :=
  ((List.range (C.n + 1)).map fun i => pCK (((csC C).getD i 0).coeff (C.n - i)) * pXK ^ i).sum

/-- `F_{n−1}(1, Y)`, computable. -/
def subTopK (C : Curve K) : Poly K :=
  ((List.range C.n).map fun i => pCK (((csC C).getD i 0).coeff (C.n - 1 - i)) * pXK ^ i).sum

lemma toPoly_pC_mul_X_pow (a : K) (i : ℕ) : CPolynomial.toPoly (pCK a * pXK ^ i) = monomial i a := by
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK, CPolynomial.C_toPoly, CPolynomial.X_toPoly,
    C_mul_X_pow_eq_monomial]

lemma toPoly_topK (C : Curve K) : CPolynomial.toPoly (topK C) = topF C.n C.toPoly := by
  rw [topK, toPoly_sum_range, topF, ← bivL_csC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toPoly_pC_mul_X_pow, coeff_bivL, CPolynomial.coeff_toPoly]

lemma toPoly_subTopK (C : Curve K) : CPolynomial.toPoly (subTopK C) = subTopF C.n C.toPoly := by
  rw [subTopK, toPoly_sum_range, subTopF, ← bivL_csC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toPoly_pC_mul_X_pow, coeff_bivL, CPolynomial.coeff_toPoly]

/-- `F(x_A, Y)`, computable. -/
def fibK (C : Curve K) (xA : K) : Poly K :=
  ((List.range (csC C).length).map fun i => pCK (((csC C).getD i 0).eval xA) * pXK ^ i).sum

lemma toPoly_fibK (C : Curve K) (xA : K) : CPolynomial.toPoly (fibK C xA) = fibre C xA := by
  rw [fibK, toPoly_sum_range, fibre, ← bivL_csC, bivL, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toPoly_pC_mul_X_pow, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    coe_evalRingHom, CPolynomial.eval_toPoly, C_mul_X_pow_eq_monomial]

/-- `G(x, y)` for `G = bivL cs`, computable. -/
def evalK (cs : List (Poly K)) (x y : K) : K := sgetK (sBivK 1 cs [x] [y]) 0

lemma evalK_eq (cs : List (Poly K)) (x y : K) : evalK cs x y = evalAt (bivL cs) x y := by
  have hc : ∀ a : K, Ag 1 [a] (PowerSeries.C a) := fun a i hi => by
    obtain rfl : i = 0 := by omega
    simp [sgetK]
  rw [evalK, ag_biv cs (hc x) (hc y) 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_evalSerL]
  simp

/-! ### I1: the shape; integrality -/

/-- **I1 (computable).** `3 ≤ n`, `n` lower coefficients, and `deg_x Fᵢ + i ≤ n`. -/
def shapeK (C : Curve K) : Bool :=
  3 ≤ C.n && C.low.length == C.n && (List.range C.n).all fun i => (C.low.getD i 0).natDegree + i ≤ C.n

/-- **I1.** -/
theorem shapeK_iff (C : Curve K) : shapeK C = true ↔ ClassPShape C := by
  rw [shapeK, ClassPShape]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h3, hl⟩, hd⟩
    refine ⟨h3, hl, fun i j hij => ?_⟩
    rw [coeff_toPoly_C] at hij
    split_ifs at hij with h1 h2
    · have := le_natDegree_of_ne_zero hij
      rw [CPolynomial.toPoly_natDegree] at this
      have := hd i h1; omega
    · subst h2
      have : j = 0 := by by_contra hj; exact hij (by simp [coeff_one, hj])
      omega
    · simp at hij
  · rintro ⟨h3, hl, hs⟩
    refine ⟨⟨h3, hl⟩, fun i hi => ?_⟩
    by_cases h0 : CPolynomial.toPoly (C.low.getD i 0) = 0
    · have : (C.low.getD i 0).natDegree = 0 := by rw [← CPolynomial.toPoly_natDegree, h0, natDegree_zero]
      omega
    · have := hs i (CPolynomial.toPoly (C.low.getD i 0)).natDegree (by
        rw [coeff_toPoly_C, ite_eq_left hi]; exact (leadingCoeff_ne_zero.2 h0))
      rw [CPolynomial.toPoly_natDegree] at this; omega

/-- H1's integrality, computable: every lower coefficient is `p`-integral. -/
def curveIntK (R : DegOnePrime K) (C : Curve K) : Bool := C.low.all (polyIntK R)

theorem bivIntK_of (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K)
    (h : curveIntK R C = true) : BivIntK R C.toPoly := by
  intro i j
  rw [coeff_toPoly_C]
  have h0 := (isInt_zero_res_zeroσ R hR).1
  have h1 : R.isInt 1 = true := (hR.isInt_iff 1).2 (by simp)
  split_ifs with hi hn
  · have hl : i < C.low.length ∨ C.low.length ≤ i := lt_or_ge _ _
    rcases hl with hl | hl
    · have := List.all_eq_true.1 h _ (List.getElem_mem hl)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact (polyIntK_iff R hR _).1 this j
    · rw [getD_zero_of_le hl, CPolynomial.toPoly_zero, coeff_zero]; exact h0
  · rw [coeff_one]; split_ifs; exacts [h1, h0]
  · rw [coeff_zero]; exact h0

/-! ### I2: Bézout gives separability -/

/-- `s·f + t·f′ = 1`, computable. -/
def bezK (f : Poly K) (st : Poly K × Poly K) : Bool := st.1 * f + st.2 * CPolynomial.derivative f == 1

/-- **I2.** -/
theorem separable_of_bezK {f : Poly K} {st : Poly K × Poly K} (h : bezK f st = true) :
    (CPolynomial.toPoly f).Separable := by
  rw [bezK, beq_iff_eq] at h
  refine ⟨CPolynomial.toPoly st.1, CPolynomial.toPoly st.2, ?_⟩
  have := congrArg CPolynomial.toPoly h
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
    CPolynomial.toPoly_one] at this

/-! ### I3: H4's identities give smoothness mod `p` -/

/-- Every coefficient of a bivariate list is `p`-integral. -/
def listIntK (R : DegOnePrime K) (a : List (Poly K)) : Bool := a.all (polyIntK R)

/-- H4, affine: `a·F + b·F_x + c·F_y = 1`, computable. -/
def affK (C : Curve K) (abc : List (Poly K) × List (Poly K) × List (Poly K)) : Bool :=
  eqL (addL (addL (mulL abc.1 (csC C)) (mulL abc.2.1 (dxL (csC C)))) (mulL abc.2.2 (csD (csC C)))) [1]

/-- H4, at infinity: `u·F_n + v·F_n′ + w·F_{n−1} = 1`, computable. -/
def infK (C : Curve K) (uvw : Poly K × Poly K × Poly K) : Bool :=
  uvw.1 * topK C + uvw.2.1 * CPolynomial.derivative (topK C) + uvw.2.2 * subTopK C == 1

lemma bivL_one : bivL ([1] : List (Poly K)) = 1 := by
  simp [bivL, CPolynomial.toPoly_one]

lemma affK_eq {C : Curve K} {abc : List (Poly K) × List (Poly K) × List (Poly K)} (h : affK C abc = true) :
    bivL abc.1 * C.toPoly + bivL abc.2.1 * dXL C.toPoly + bivL abc.2.2 * derivative C.toPoly = 1 := by
  rw [affK, eqL_iff, bivL_addL, bivL_addL, bivL_mulL, bivL_mulL, bivL_mulL, bivL_dxL, bivL_csD, bivL_csC,
    bivL_one] at h
  exact h

lemma infK_eq {C : Curve K} {uvw : Poly K × Poly K × Poly K} (h : infK C uvw = true) :
    CPolynomial.toPoly uvw.1 * topF C.n C.toPoly + CPolynomial.toPoly uvw.2.1 * derivative (topF C.n C.toPoly) +
      CPolynomial.toPoly uvw.2.2 * subTopF C.n C.toPoly = 1 := by
  rw [infK, beq_iff_eq] at h
  have := congrArg CPolynomial.toPoly h
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly, toPoly_topK, toPoly_subTopK,
    CPolynomial.toPoly_one] at this

section Red

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
include hR

lemma intB_of_int {P : K[X][X]} (h : ∀ i j, R.isInt ((P.coeff i).coeff j) = true) : IntB σ P :=
  fun i j => (hR.isInt_iff _).1 (h i j)

lemma intB_bivL {a : List (Poly K)} (h : listIntK R a = true) : IntB σ (bivL a) := by
  refine intB_of_int R hR fun i j => ?_
  rw [coeff_bivL]
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (polyIntK_iff R hR _).1 (List.all_eq_true.1 h _ (List.getElem_mem hi)) j
  · rw [getD_zero_of_le (by omega), CPolynomial.toPoly_zero, coeff_zero]; exact (isInt_zero_res_zeroσ R hR).1

lemma intB_mapC {u : K[X]} (h : ∀ j, R.isInt (u.coeff j) = true) : IntB σ (u.map Polynomial.C) := by
  refine intB_of_int R hR fun i j => ?_
  rw [coeff_map, coeff_C]
  split_ifs
  · exact h i
  · exact (isInt_zero_res_zeroσ R hR).1

/-- **I3.** H4's two identities, with integral certificates and an integral `F`, give `SmoothProjP` mod `p`. -/
theorem smoothProjP_of (C : Curve K) (hint : curveIntK R C = true)
    {abc : List (Poly K) × List (Poly K) × List (Poly K)} (ha : affK C abc = true)
    (hai : listIntK R abc.1 = true) (hbi : listIntK R abc.2.1 = true) (hci : listIntK R abc.2.2 = true)
    {uvw : Poly K × Poly K × Poly K} (hu : infK C uvw = true)
    (hui : polyIntK R uvw.1 = true) (hvi : polyIntK R uvw.2.1 = true) (hwi : polyIntK R uvw.2.2 = true) :
    SmoothProjP C.n (redBivσ σ C.toPoly) := by
  have hF : IntB σ C.toPoly := intB_of_int R hR (bivIntK_of R hR C hint)
  have hT : IntB σ ((topF C.n C.toPoly).map Polynomial.C) := intB_mapC R hR fun j => by
    rw [topF, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact bivIntK_of R hR C hint _ _
    · exact (isInt_zero_res_zeroσ R hR).1
  have hS : IntB σ ((subTopF C.n C.toPoly).map Polynomial.C) := intB_mapC R hR fun j => by
    rw [subTopF, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact bivIntK_of R hR C hint _ _
    · exact (isInt_zero_res_zeroσ R hR).1
  have hpi : ∀ {u : Poly K}, polyIntK R u = true → IntB σ ((CPolynomial.toPoly u).map Polynomial.C) :=
    fun hu => intB_mapC R hR ((polyIntK_iff R hR _).1 hu)
  refine ⟨fun ξ η h0 => ?_, fun β hβ => ?_⟩
  · exact smooth_aff_red σ C.toPoly _ _ _ (affK_eq ha) hF (intB_bivL R hR hai) (intB_bivL R hR hbi)
      (intB_bivL R hR hci) ξ η h0
  · exact smooth_inf_red σ C.n C.toPoly _ _ _ (infK_eq hu) hT hS (hpi hui) (hpi hvi) (hpi hwi) β hβ

end Red

end Risch.AlgC.M4.P2
