import Risch.AlgC.M4.BranchA
import Risch.AlgC.M2.Normal

/-!
# ADR 0062 P2, I10: the Taylor matrix, computable (§2.22)

Truncated power series over `K` as lists (`Ag N a A`: `a` agrees with `A` below `N`): constants, sums, scalars,
products (`sMulK`), powers, polynomial and bivariate evaluation (`sBivK`), inverses (`sInvK`). A's branch by its
recurrence `Y_k = −[sᵏ] F(x_A + s, Y_{<k}) / F_y(A)` (`branchK`, `branchK_eq`: first-order Taylor in `Y`). **I10**
`taylorPK_eq`: at a point of `C` with `F_y(A) ≠ 0`, `taylorPK C x_A y_A d = taylorP C x_A y_A d`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Polynomial Risch.GC.K CompPoly
open Risch.GC (pXK pCK Curve)

variable {K : Type} [Field K] [DecidableEq K]

/-! ### Lists agreeing with power series below `N` -/

/-- `a` agrees with `A` below `N`. -/
def Ag (N : ℕ) (a : List K) (A : PowerSeries K) : Prop := ∀ i < N, sgetK a i = PowerSeries.coeff i A

/-- The constant `c`, to `N` terms. -/
def sConstK (N : ℕ) (c : K) : List K := (List.range N).map fun k => if k = 0 then c else 0
/-- Sum, to `N` terms. -/
def sAddK (N : ℕ) (a b : List K) : List K := (List.range N).map fun k => sgetK a k + sgetK b k
/-- Scalar multiple, to `N` terms. -/
def sScaleK (N : ℕ) (c : K) (a : List K) : List K := (List.range N).map fun k => c * sgetK a k
/-- Power, to `N` terms. -/
def sPowK (N : ℕ) (a : List K) : ℕ → List K
  | 0 => sConstK N 1
  | m + 1 => sMulK N (sPowK N a m) a
/-- `q(a)` for `q ∈ K[x]`, to `N` terms. -/
def sPolyK (N : ℕ) (q : Poly K) (a : List K) : List K :=
  (List.range (q.natDegree + 1)).foldl (fun acc i => sAddK N acc (sScaleK N (q.coeff i) (sPowK N a i)))
    (sConstK N 0)
/-- The inverse of a series with nonzero constant term, to `N` terms. -/
def sInvK (N : ℕ) (a : List K) : List K :=
  (List.range N).foldl (fun s k =>
    if k = 0 then [ (sgetK a 0)⁻¹ ]
    else s ++ [-(sgetK a 0)⁻¹ * ((List.range k).map fun i => sgetK a (i + 1) * sgetK s (k - 1 - i)).sum]) []

lemma sgetK_range (N : ℕ) (g : ℕ → K) (k : ℕ) (hk : k < N) : sgetK ((List.range N).map g) k = g k :=
  Risch.AlgC.M2.nm_sgetK_range N g k hk

lemma ag_const (N : ℕ) (c : K) : Ag N (sConstK N c) (PowerSeries.C c) := by
  intro i hi
  rw [sConstK, sgetK_range N _ i hi, PowerSeries.coeff_C]

lemma ag_add {N : ℕ} {a b : List K} {A B : PowerSeries K} (ha : Ag N a A) (hb : Ag N b B) :
    Ag N (sAddK N a b) (A + B) := by
  intro i hi
  rw [sAddK, sgetK_range N _ i hi, ha i hi, hb i hi, map_add]

lemma ag_scale {N : ℕ} (c : K) {a : List K} {A : PowerSeries K} (ha : Ag N a A) :
    Ag N (sScaleK N c a) (PowerSeries.C c * A) := by
  intro i hi
  rw [sScaleK, sgetK_range N _ i hi, ha i hi, PowerSeries.coeff_C_mul]

lemma ag_mul {N : ℕ} {a b : List K} {A B : PowerSeries K} (ha : Ag N a A) (hb : Ag N b B) :
    Ag N (sMulK N a b) (A * B) :=
  Risch.AlgC.M2.nm_sMulK N a b A B ha hb

lemma ag_pow {N : ℕ} {a : List K} {A : PowerSeries K} (ha : Ag N a A) : ∀ m, Ag N (sPowK N a m) (A ^ m)
  | 0 => by rw [sPowK, pow_zero, ← map_one PowerSeries.C]; exact ag_const N 1
  | m + 1 => by rw [sPowK, pow_succ]; exact ag_mul (ag_pow ha m) ha

lemma ag_poly {N : ℕ} (q : Poly K) {a : List K} {A : PowerSeries K} (ha : Ag N a A) :
    Ag N (sPolyK N q a) ((CPolynomial.toPoly q).eval₂ PowerSeries.C A) := by
  have key : ∀ m, Ag N ((List.range m).foldl (fun acc i => sAddK N acc (sScaleK N (q.coeff i) (sPowK N a i)))
      (sConstK N 0)) (∑ i ∈ Finset.range m, PowerSeries.C ((CPolynomial.toPoly q).coeff i) * A ^ i) := by
    intro m
    induction m with
    | zero => simpa using ag_const N (0 : K)
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
        ← CPolynomial.coeff_toPoly]
      exact ag_add ih (ag_scale _ (ag_pow ha m))
  have h := key ((CPolynomial.toPoly q).natDegree + 1)
  rw [← Polynomial.eval₂_eq_sum_range] at h
  rwa [sPolyK, CPolynomial.natDegree_toPoly]

/-- The coefficient recurrence of an inverse. -/
lemma coeff_inv_succ (A : PowerSeries K) (h0 : PowerSeries.constantCoeff A ≠ 0) (k : ℕ) :
    PowerSeries.coeff (k + 1) A⁻¹ = -(PowerSeries.constantCoeff A)⁻¹ *
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (i + 1) A * PowerSeries.coeff (k - i) A⁻¹ := by
  have hm := PowerSeries.mul_inv_cancel A h0
  have hc := congrArg (PowerSeries.coeff (k + 1)) hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right_iff.2 (fun h => by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hc
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, Nat.sub_zero] at hc
  have e : ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (i + 1) A * PowerSeries.coeff (k + 1 - (i + 1)) A⁻¹ =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (i + 1) A * PowerSeries.coeff (k - i) A⁻¹ :=
    Finset.sum_congr rfl fun i _ => by rw [show k + 1 - (i + 1) = k - i by omega]
  rw [e] at hc
  field_simp
  linear_combination hc

lemma ag_inv {N : ℕ} {a : List K} {A : PowerSeries K} (ha : Ag N a A) (h0 : PowerSeries.constantCoeff A ≠ 0) :
    Ag N (sInvK N a) A⁻¹ := by
  -- after `m ≥ 1` steps the list is exactly the first `m` coefficients
  have key : ∀ m, m ≤ N → 1 ≤ m →
      (List.range m).foldl (fun s k =>
        if k = 0 then [ (sgetK a 0)⁻¹ ]
        else s ++ [-(sgetK a 0)⁻¹ * ((List.range k).map fun i => sgetK a (i + 1) * sgetK s (k - 1 - i)).sum]) [] =
      (List.range m).map fun k => PowerSeries.coeff k A⁻¹ := by
    intro m hm h1
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append]
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp only [List.range_zero, List.foldl_nil, ite_true, List.map_nil, List.nil_append, List.map_cons]
        rw [ha 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_inv]
      · rw [ih (by omega) hpos, ite_eq_right_iff.2 (fun h => by omega)]
        congr 1
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [coeff_inv_succ A h0 k, ha 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply,
          Risch.AlgC.M2.nm_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ha (i + 1) (by omega), sgetK_range _ _ _ (by omega), show k + 1 - 1 - i = k - i by omega]
  intro i hi
  rw [sInvK, key N le_rfl (by omega), sgetK_range N _ i hi]

/-! ### Bivariate evaluation -/

/-- `Σ C(csᵢ) Yⁱ ∈ K[x][y]`. -/
noncomputable def bivL (cs : List (Poly K)) : K[X][X] :=
  ∑ i ∈ Finset.range cs.length, Polynomial.C (CPolynomial.toPoly (cs.getD i 0)) * Polynomial.X ^ i

/-- `F(xs, ys)` to `N` terms, `F = bivL cs`. -/
def sBivK (N : ℕ) (cs : List (Poly K)) (xs ys : List K) : List K :=
  (List.range cs.length).foldl (fun acc i => sAddK N acc (sMulK N (sPolyK N (cs.getD i 0) xs) (sPowK N ys i)))
    (sConstK N 0)

lemma ag_biv {N : ℕ} (cs : List (Poly K)) {xs ys : List K} {Xs Ys : PowerSeries K} (hx : Ag N xs Xs)
    (hy : Ag N ys Ys) : Ag N (sBivK N cs xs ys) (evalSerL (bivL cs) Xs Ys) := by
  have key : ∀ m, Ag N ((List.range m).foldl
      (fun acc i => sAddK N acc (sMulK N (sPolyK N (cs.getD i 0) xs) (sPowK N ys i))) (sConstK N 0))
      (∑ i ∈ Finset.range m, (CPolynomial.toPoly (cs.getD i 0)).eval₂ PowerSeries.C Xs * Ys ^ i) := by
    intro m
    induction m with
    | zero => simpa using ag_const N (0 : K)
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      exact ag_add ih (ag_mul (ag_poly _ hx) (ag_pow hy m))
  have h := key cs.length
  convert h using 1
  · rfl
  simp only [evalSerL_eq, evalHomL, bivL, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]

/-! ### The branch -/

/-- `x_A + s`, as a list. -/
def xsK (xA : K) : List K := [xA, 1]

lemma ag_xs (N : ℕ) (xA : K) : Ag N (xsK xA) (PowerSeries.C xA + PowerSeries.X) := by
  intro i _
  rcases i with _ | _ | i
  · simp [xsK, sgetK]
  · simp [xsK, sgetK, PowerSeries.coeff_X]
  · simp [xsK, sgetK, PowerSeries.coeff_X]

/-- The branch `Y` with `F(x_A + s, Y) = 0`, `Y(0) = y_A`, to `N` terms: `Y_k = −[sᵏ] F(x_A + s, Y_{<k}) / F_y(A)`.
`fy` is `F_y(A)`. -/
def branchK (N : ℕ) (cs : List (Poly K)) (xA yA fy : K) : List K :=
  (List.range N).foldl (fun ys k =>
    if k = 0 then [yA] else ys ++ [-(sgetK (sBivK (k + 1) cs (xsK xA) ys) k) / fy]) []

/-- The `k`-th coefficient of `Y` from the truncation `T = Y_{<k}`: first-order Taylor in `Y`. -/
lemma coeff_branch_step (F : K[X][X]) (Xs Y : PowerSeries K) (hY : evalSerL F Xs Y = 0) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff k (evalSerL F Xs (PowerSeries.trunc k Y)) +
      PowerSeries.constantCoeff (evalSerL (derivative F) Xs (PowerSeries.trunc k Y)) * PowerSeries.coeff k Y = 0 := by
  set G : (PowerSeries K)[X] := F.map (eval₂RingHom PowerSeries.C Xs)
  set T : PowerSeries K := (PowerSeries.trunc k Y : PowerSeries K)
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion G T (Y - T)
  have hGY : G.eval Y = 0 := hY
  have hdvd : PowerSeries.X ^ k ∣ Y - T := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hi, sub_self]
  obtain ⟨U, hU⟩ := hdvd
  have hU0 : PowerSeries.constantCoeff U = PowerSeries.coeff k Y := by
    have := congrArg (PowerSeries.coeff k) hU
    rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    simp [T, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  have hder : G.derivative.eval T = evalSerL (derivative F) Xs T := by
    rw [evalSerL, Polynomial.derivative_map]
  have hGT : G.eval T = evalSerL F Xs T := rfl
  rw [add_sub_cancel, hGY, hder, hGT, hU] at hq
  have h2 : PowerSeries.coeff k (q * (PowerSeries.X ^ k * U) ^ 2) = 0 := by
    rw [show q * (PowerSeries.X ^ k * U) ^ 2 = PowerSeries.X ^ (2 * k) * (q * U ^ 2) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have h1 : PowerSeries.coeff k (evalSerL (derivative F) Xs T * (PowerSeries.X ^ k * U)) =
      PowerSeries.constantCoeff (evalSerL (derivative F) Xs T) * PowerSeries.coeff k Y := by
    rw [show evalSerL (derivative F) Xs T * (PowerSeries.X ^ k * U) =
        PowerSeries.X ^ k * (evalSerL (derivative F) Xs T * U) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, hU0]
  have := congrArg (PowerSeries.coeff k) hq
  rw [map_zero, map_add, map_add, h1, h2, add_zero] at this
  exact this.symm

lemma ag_trunc_list (Y : PowerSeries K) (m : ℕ) :
    Ag (m + 1) ((List.range m).map fun k => PowerSeries.coeff k Y) (PowerSeries.trunc m Y : PowerSeries K) := by
  intro i hi
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases him : i < m
  · rw [sgetK_range m _ i him, ite_eq_left him]
  · have : i = m := by omega
    subst this
    rw [ite_eq_right (lt_irrefl _)]
    simp [sgetK]

/-- **The branch, computed.** -/
theorem branchK_eq (cs : List (Poly K)) (xA yA fy : K) (Y : PowerSeries K)
    (hY : evalSerL (bivL cs) (PowerSeries.C xA + PowerSeries.X) Y = 0) (hY0 : PowerSeries.constantCoeff Y = yA)
    (hfy : fy = evalAt (derivative (bivL cs)) xA yA) (hfy0 : fy ≠ 0) :
    ∀ m, branchK m cs xA yA fy = (List.range m).map fun k => PowerSeries.coeff k Y := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [branchK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← branchK, ih,
      List.map_append]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]
    · rw [ite_eq_right (by omega)]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hag := ag_biv cs (ag_xs (m + 1) xA) (ag_trunc_list Y m)
      rw [hag m (by omega)]
      have hstep := coeff_branch_step (bivL cs) _ Y hY m hpos
      have hc0 : PowerSeries.constantCoeff (evalSerL (derivative (bivL cs)) (PowerSeries.C xA + PowerSeries.X)
          (PowerSeries.trunc m Y : PowerSeries K)) = fy := by
        rw [constantCoeff_evalSerL, hfy, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          add_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
          PowerSeries.coeff_trunc, ite_eq_left hpos, PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]
      rw [hc0] at hstep
      rw [div_eq_iff hfy0]
      linear_combination (-1 : K) * hstep

/-! ### The curve's coefficient lists -/

/-- `F`'s coefficients in `y`: `low₀, …, low_{n−1}, 1`. -/
def csC (C : Curve K) : List (Poly K) := (List.range C.n).map (fun i => C.low.getD i 0) ++ [1]

/-- The coefficients of `∂_y` of `bivL cs`. -/
def csD (cs : List (Poly K)) : List (Poly K) :=
  (List.range (cs.length - 1)).map fun (i : ℕ) => pCK (((i : ℕ) : K) + 1) * cs.getD (i + 1) 0

lemma bivL_csC (C : Curve K) : bivL (csC C) = C.toPoly := by
  rw [bivL, Curve.toPoly, csC, List.length_append, List.length_map, List.length_range, List.length_singleton,
    Finset.sum_range_succ, add_comm]
  congr 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [CPolynomial.toPoly_one]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_range hi, List.getD_eq_getElem?_getD]

lemma bivL_csD (cs : List (Poly K)) : bivL (csD cs) = derivative (bivL cs) := by
  rw [bivL, bivL, derivative_sum]
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · simp [csD, h0]
  obtain ⟨L, hL⟩ : ∃ L, cs.length = L + 1 := ⟨cs.length - 1, by omega⟩
  rw [hL, Finset.sum_range_succ', csD, List.length_map, List.length_range, hL, Nat.add_sub_cancel]
  simp only [derivative_C_mul_X_pow, pow_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly,
    Nat.add_sub_cancel, map_mul]
  push_cast
  simp only [map_add, map_one, map_natCast]
  ring

/-! ### The Taylor matrix, computed -/

/-- **P2's Taylor matrix (computable).** -/
def taylorPK (C : Curve K) (xA yA : K) (d : ℕ) : List (List K) :=
  let cs := csC C
  let fy := sgetK (sBivK 1 (csD cs) (xsK xA) [yA]) 0
  let Y := branchK d cs xA yA fy
  let inv := sInvK d (sBivK d (csD cs) (xsK xA) Y)
  (holoIdxP C.n).map fun ij => (List.range d).map fun k =>
    sgetK (sMulK d (sMulK d (sPowK d (xsK xA) ij.1) (sPowK d Y ij.2)) inv) k

lemma fy_eq (C : Curve K) (xA yA : K) :
    sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0 = evalAt (derivative C.toPoly) xA yA := by
  have hy : Ag 1 [yA] (PowerSeries.C yA) := by
    intro i hi; obtain rfl : i = 0 := by omega
    simp [sgetK]
  rw [ag_biv _ (ag_xs 1 xA) hy 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_evalSerL, bivL_csD, bivL_csC]
  simp

/-- **I10.** At a point of `C` with `F_y(A) ≠ 0`, the computed Taylor matrix is `taylorP`. -/
theorem taylorPK_eq (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0) (d : ℕ) : taylorPK C xA yA d = taylorP C xA yA d := by
  obtain ⟨hB, hB0⟩ := branchA_spec C xA yA hA hfy
  set B := branchA C xA yA
  set Xs : PowerSeries K := PowerSeries.C xA + PowerSeries.X
  have hY : branchK d (csC C) xA yA (sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0) =
      (List.range d).map fun k => PowerSeries.coeff k B :=
    branchK_eq _ xA yA _ B (by rw [bivL_csC]; exact hB) hB0 (by rw [fy_eq, bivL_csC])
      (by rw [fy_eq]; exact hfy) d
  have hagY : Ag d ((List.range d).map fun k => PowerSeries.coeff k B) B := fun i hi => sgetK_range d _ i hi
  have hFy : Ag d (sBivK d (csD (csC C)) (xsK xA) ((List.range d).map fun k => PowerSeries.coeff k B))
      (evalSerL (derivative C.toPoly) Xs B) := by
    have := ag_biv (csD (csC C)) (ag_xs d xA) hagY
    rwa [bivL_csD, bivL_csC] at this
  have hc0 : PowerSeries.constantCoeff (evalSerL (derivative C.toPoly) Xs B) ≠ 0 := by
    rw [constantCoeff_evalSerL, hB0]; simpa [Xs] using hfy
  have hinv := ag_inv hFy hc0
  simp only [taylorPK, taylorP, hY]
  refine List.map_congr_left fun ij _ => List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [ag_mul (ag_mul (ag_pow (ag_xs d xA) ij.1) (ag_pow hagY ij.2)) hinv k hk, taylorEntry]
  congr 2
  rw [evalSerL_eq, evalHomL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial, map_one, one_mul]

end Risch.AlgC.M4.P2
