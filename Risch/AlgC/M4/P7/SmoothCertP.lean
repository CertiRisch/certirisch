import Risch.AlgC.M4.P7.TorsionP
import Risch.AlgC.M4.P2.Bridge
import Risch.Run.GcdWitSpec

/-!
# ADR 0062 P7 (C, step 1): the smoothness-certificate producer `smoothCertP` (part 1: list determinants)

A Laplace determinant over lists for any commutative ring (`detR`), equal to `Matrix.det` on square lists
(`detR_eq_det_toMatR`; milestone 2's `detK_eq_det_toMatK` for any commutative ring).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

section ListDet

variable {R : Type*} [CommRing R]

/-- The `j`-th entry, `0` outside the list. -/
def sgetR (a : List R) (k : ℕ) : R := a.getD k 0

/-- **The Laplace determinant over lists**, along the first row. -/
def detR : List (List R) → R
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : R) else -1) * sgetR r j * detR (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

/-- A list matrix as a `k × k` matrix. -/
def toMatR (k : ℕ) (L : List (List R)) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => sgetR (L.getD i []) j

lemma sget_eraseIdxR (a : List R) (j l : ℕ) (hj : j < a.length) :
    sgetR (a.eraseIdx j) l = sgetR a (if l < j then l else l + 1) := by
  unfold sgetR
  by_cases hl : l < (a.eraseIdx j).length
  · rw [List.getD_eq_getElem _ _ hl, List.getElem_eraseIdx]
    rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true hj)] at hl
    split_ifs with h
    · rw [List.getD_eq_getElem]
    · rw [List.getD_eq_getElem]
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true hj)] at hl
    split_ifs with h
    · omega
    · rw [List.getD_eq_default _ _ (by omega)]

lemma sum_range_listR (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma sign_eqR (j : ℕ) : (if j % 2 = 0 then (1 : R) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.even_iff.1 h)), h.neg_one_pow]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := Nat.odd_iff.1 h; omega)), h.neg_one_pow]

/-- **`detR = det`** on square lists. -/
theorem detR_eq_det_toMatR : ∀ (k : ℕ) (L : List (List R)), L.length = k → (∀ r ∈ L, r.length = k) →
    detR L = (toMatR k L).det
  | 0, [], _, _ => by simp [detR]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], h, _ => by simp at h
  | k + 1, r :: rs, hlen, hrow => by
    have hr : r.length = k + 1 := hrow r List.mem_cons_self
    rw [Matrix.det_succ_row_zero, detR, hr, sum_range_listR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sign_eqR]
    have hrs : rs.length = k := by simpa using hlen
    rw [detR_eq_det_toMatR k (rs.map fun row => row.eraseIdx j) (by simpa using hrs) ?_]
    · congr 1
      congr 1
      ext a b
      simp only [toMatR, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ,
        List.getD_cons_succ]
      have ha : (a : ℕ) < rs.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha,
        List.getElem_map]
      have hrow' : (rs[(a : ℕ)]).length = k + 1 :=
        hrow _ (List.mem_cons_of_mem _ (List.getElem_mem ha))
      rw [sget_eraseIdxR _ _ _ (by rw [hrow']; exact j.2)]
      congr 1
      rcases Fin.lt_or_le (b.castSucc) j with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left_of_eq_true _ _ (eq_true (by simpa [Fin.lt_def] using h))]; rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ h, ite_eq_right_of_eq_false _ _ (eq_false (by simp [Fin.le_def] at h; omega))]; rfl
    · intro row hrow2
      simp only [List.mem_map] at hrow2
      obtain ⟨r', hr', rfl⟩ := hrow2
      have := hrow r' (List.mem_cons_of_mem _ hr')
      rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      omega

/-- Deleting row `r` and column `0` of a list matrix is the submatrix. -/
lemma toMatR_erase (m : ℕ) (M : List (List R)) (hM : M.length = m + 1) (hrow : ∀ row ∈ M, row.length = m + 1)
    (r : Fin (m + 1)) :
    toMatR m ((M.eraseIdx r).map fun row => row.eraseIdx 0) = (toMatR (m + 1) M).submatrix r.succAbove Fin.succ := by
  ext a b
  simp only [toMatR, Matrix.of_apply, Matrix.submatrix_apply]
  have ha : (a : ℕ) < (M.eraseIdx r).length := by
    rw [List.length_eraseIdx, if_pos (by rw [hM]; exact r.2), hM]; omega
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_eraseIdx]
  rcases lt_or_ge (a : ℕ) r with h | h
  · rw [dif_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    have hlen : (M[(a : ℕ)]'(by omega)).length = m + 1 := hrow _ (List.getElem_mem _)
    rw [sget_eraseIdxR _ _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by simp [hM])]
    simp
  · rw [dif_neg (by omega), Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    have hlen : (M[(a : ℕ) + 1]'(by omega)).length = m + 1 := hrow _ (List.getElem_mem _)
    rw [sget_eraseIdxR _ _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by simp [hM])]
    simp

end ListDet

section Div

open Polynomial CompPoly Risch.AlgC.M4.P2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `y^m · c · L`. -/
def shiftScaleL (m : ℕ) (c : Poly K) (L : List (Poly K)) : List (Poly K) :=
  List.replicate m 0 ++ L.map (c * ·)

/-- `a − b`. -/
def subL (a b : List (Poly K)) : List (Poly K) := addL a (b.map (- ·))

lemma getD_replicate_append (m : ℕ) (L : List (Poly K)) (i : ℕ) :
    (List.replicate m (0 : Poly K) ++ L).getD i 0 = if i < m then 0 else L.getD (i - m) 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_replicate, h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simpa using h)]
    simp

lemma bivL_shiftScaleL (m : ℕ) (c : Poly K) (L : List (Poly K)) :
    bivL (shiftScaleL m c L) = Polynomial.C (CPolynomial.toPoly c) * X ^ m * bivL L := by
  ext1 i
  rw [coeff_bivL, shiftScaleL, getD_replicate_append, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · omega
  · simp
  · rw [coeff_bivL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases h : L[i - m]? with _ | x <;> simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero]
  · omega

lemma bivL_subL (a b : List (Poly K)) : bivL (subL a b) = bivL a - bivL b := by
  rw [subL, bivL_addL, sub_eq_add_neg]
  congr 1
  ext1 i
  rw [coeff_neg, coeff_bivL, coeff_bivL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rcases b[i]? with _ | x
  · simp [CPolynomial.toPoly_zero]
  · simp [CPolynomial.toPoly_neg]

lemma bivL_take (L : List (Poly K)) (k : ℕ) (h : ∀ i, k ≤ i → L.getD i 0 = 0) : bivL (L.take k) = bivL L := by
  ext1 i
  rw [coeff_bivL, coeff_bivL, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD]
  · rw [h i (by omega)]; simp

/-- **Division by a monic `F` of `y`-degree `n`**, on lists: `(quotient, remainder)`. -/
def divModL (n : ℕ) (F : List (Poly K)) : ℕ → List (Poly K) → List (Poly K) × List (Poly K)
  | 0, A => ([], A)
  | fuel + 1, A =>
    if A.length ≤ n then ([], A) else
      let k := A.length - 1
      let c := A.getD k 0
      let A' := (subL A (shiftScaleL (k - n) c F)).take k
      let QR := divModL n F fuel A'
      (addL QR.1 (shiftScaleL (k - n) c [1]), QR.2)

lemma bivL_nil : bivL ([] : List (Poly K)) = 0 := by simp [bivL]

lemma bivL_single_one : bivL ([1] : List (Poly K)) = 1 := by simp [bivL, CPolynomial.toPoly_one]

/-- **`divModL` divides.** -/
theorem divModL_spec (n : ℕ) (F : List (Poly K)) (hFl : F.length = n + 1) (hFm : F.getD n 0 = 1) :
    ∀ (fuel : ℕ) (A : List (Poly K)), A.length ≤ fuel + n →
      bivL A = bivL (divModL n F fuel A).1 * bivL F + bivL (divModL n F fuel A).2 ∧
        (divModL n F fuel A).2.length ≤ n
  | 0, A, hA => ⟨by simp [divModL, bivL_nil], by simpa [divModL] using hA⟩
  | fuel + 1, A, hA => by
    by_cases h : A.length ≤ n
    · simp [divModL, h, bivL_nil]
    simp only [divModL, h, if_false]
    set k := A.length - 1 with hk
    set c := A.getD k 0
    set D := subL A (shiftScaleL (k - n) c F) with hD
    have hDb : bivL D = bivL A - Polynomial.C (CPolynomial.toPoly c) * X ^ (k - n) * bivL F := by
      rw [hD, bivL_subL, bivL_shiftScaleL]
    have hDz : ∀ i, k ≤ i → D.getD i 0 = 0 := by
      intro i hi
      have hc := congrArg (fun P => P.coeff i) hDb
      rw [coeff_bivL, coeff_sub, coeff_bivL, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_bivL] at hc
      apply (CPolynomial.toPoly_eq_zero_iff _).1
      rw [hc]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [if_pos (by omega), show k - (k - n) = n by omega, hFm, CPolynomial.toPoly_one, mul_one]
        simp [c]
      · rw [List.getD_eq_default _ _ (by omega), if_pos (by omega),
          List.getD_eq_default _ _ (by omega)]
        simp [CPolynomial.toPoly_zero]
    have hlen : (D.take k).length ≤ fuel + n := by
      rw [List.length_take]; omega
    obtain ⟨ih1, ih2⟩ := divModL_spec n F hFl hFm fuel (D.take k) hlen
    refine ⟨?_, ih2⟩
    rw [bivL_take D k hDz, hDb] at ih1
    rw [bivL_addL, bivL_shiftScaleL, bivL_single_one, mul_one]
    linear_combination ih1

end Div

section Cert

open Polynomial CompPoly Risch.AlgC.M4.P2 Risch.GC.K
open Risch.GC (Curve)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Row `k` of C2's `certMat`: `y^{k/2}·G mod F` with `G = F_x` (`k` even) or `F_y` (`k` odd), with its quotient. -/
def rowQR (C : Curve K) (k : ℕ) : List (Poly K) × List (Poly K) :=
  let G := if k % 2 = 0 then dxL (csC C) else csD (csC C)
  let A := shiftScaleL (k / 2) 1 G
  divModL C.n (csC C) A.length A

/-- Row `k`'s coordinates (the remainder's first `n` coefficients). -/
def rowCo (C : Curve K) (k : ℕ) : List (Poly K) := (List.range C.n).map fun t => (rowQR C k).2.getD t 0

/-- The row choices of the maximal minors: the increasing `n`-subsets of the `2n` rows. -/
def minorSets (C : Curve K) : List (List ℕ) := (List.range (2 * C.n)).sublistsLen C.n

/-- A minor. -/
def minorDet (C : Curve K) (o : List ℕ) : Poly K := detR (o.map (rowCo C))

/-- The first row of the minor's adjugate (cofactors along column `0`). -/
def minorCof (C : Curve K) (o : List ℕ) : List (Poly K) :=
  (List.range C.n).map fun r =>
    (if r % 2 = 0 then 1 else -1) * detR (((o.map (rowCo C)).eraseIdx r).map fun row => row.eraseIdx 0)

/-- Bézout coefficients along a list: `(g, cs)` with `Σ csᵢ·mᵢ = g`, `g` associated to the gcd. -/
def bezChain : List (Poly K) → Poly K × List (Poly K)
  | [] => (0, [])
  | m :: ms =>
    let gc := bezChain ms
    let x := Risch.Run.xgcdUFuel (gc.1.val.size + m.val.size + 1) gc.1 m 1 0 0 1
    (x.1, x.2.2 :: gc.2.map (x.2.1 * ·))

/-- The chain made monic. -/
def bezMonic (ms : List (Poly K)) : Poly K × List (Poly K) :=
  let gc := bezChain ms
  let u := CPolynomial.C (gc.1.leadingCoeff)⁻¹
  (gc.1 * u, gc.2.map (u * ·))

/-- Sum of a list of bivariates. -/
def sumL (ls : List (List (Poly K))) : List (Poly K) := ls.foldr addL []

/-- One minor's share of the certificate, weighted by `e`: `Σ_r e·cof_r·(−Q, y^i or 0, 0 or y^i)`. -/
def minorShare (C : Curve K) (o : List ℕ) (e : Poly K) :
    List (Poly K) × List (Poly K) × List (Poly K) :=
  let w : ℕ → Poly K := fun r => e * (minorCof C o).getD r 0
  let rs := List.range C.n
  (sumL (rs.map fun r => shiftScaleL 0 (-w r) (rowQR C (o.getD r 0)).1),
    sumL (rs.map fun r => if (o.getD r 0) % 2 = 0 then shiftScaleL ((o.getD r 0) / 2) (w r) [1] else []),
    sumL (rs.map fun r => if (o.getD r 0) % 2 = 0 then [] else shiftScaleL ((o.getD r 0) / 2) (w r) [1]))

/-- **The affine smoothness certificate** `(a, b, c)`, `a·F + b·F_x + c·F_y = 1` on smooth curves. -/
def smoothAffP (C : Curve K) : List (Poly K) × List (Poly K) × List (Poly K) :=
  let os := minorSets C
  let gc := bezMonic (os.map (minorDet C))
  let sh := (os.zip gc.2).map fun oe => minorShare C oe.1 oe.2
  (sumL (sh.map (·.1)), sumL (sh.map (·.2.1)), sumL (sh.map (·.2.2)))

/-- **The certificate at infinity** `(u, v, 0)`: `u·F_n + v·F_n′ = 1` when `F_n(1, ·)` is separable. -/
def smoothInfP (C : Curve K) : Poly K × Poly K × Poly K :=
  let x := Risch.Run.gcdWit (topK C) (CPolynomial.derivative (topK C))
  (x.s, x.t, 0)

/-- **`smoothCertP`**: both certificates. -/
def smoothCertP (C : Curve K) :
    (List (Poly K) × List (Poly K) × List (Poly K)) × (Poly K × Poly K × Poly K) :=
  (smoothAffP C, smoothInfP C)

/-- A `gcdWit` of coprime inputs has `g = 1`. -/
lemma gcdWit_g_eq_one (a b : Poly K) (hab : a ≠ 0 ∨ b ≠ 0)
    (hcop : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) : (Risch.Run.gcdWit a b).g = 1 := by
  obtain ⟨-, hass⟩ := Risch.Run.gcdWit_check a b
  have hu : IsUnit (EuclideanDomain.gcd (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :=
    EuclideanDomain.gcd_isUnit_iff.2 hcop
  have hgu : IsUnit (CPolynomial.toPoly (Risch.Run.gcdWit a b).g) := hass.symm.isUnit hu
  have hm : (CPolynomial.toPoly (Risch.Run.gcdWit a b).g).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, Risch.Run.gcdWit_monic a b hab]
  apply CPolynomial.toPoly_injective
  rw [hm.eq_one_of_isUnit hgu, CPolynomial.toPoly_one]

/-- **The certificate at infinity passes** when `F_n(1, ·)` is separable. -/
theorem smoothInfP_ok (C : Curve K) (hsq : (topF C.n C.toPoly).Separable) :
    infK C (smoothInfP C) = true := by
  have hT : CPolynomial.toPoly (topK C) = topF C.n C.toPoly := toPoly_topK C
  have hT0 : topK C ≠ 0 := fun h => by
    have := hsq.ne_zero; rw [← hT, h, CPolynomial.toPoly_zero] at this; exact this rfl
  have hcop : IsCoprime (CPolynomial.toPoly (topK C)) (CPolynomial.toPoly (CPolynomial.derivative (topK C))) := by
    rw [CPolynomial.derivative_toPoly, hT]; exact hsq
  have hg := gcdWit_g_eq_one _ _ (Or.inl hT0) hcop
  obtain ⟨hchk, -⟩ := Risch.Run.gcdWit_check (topK C) (CPolynomial.derivative (topK C))
  simp only [Risch.Run.GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hg] at hchk
  simp only [infK, smoothInfP, zero_mul, add_zero, hchk.2, beq_self_eq_true]

lemma csC_length (C : Curve K) : (csC C).length = C.n + 1 := by simp [csC]

lemma csC_getD_n (C : Curve K) : (csC C).getD C.n 0 = 1 := by
  rw [csC, List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- `G_k`: `F_x` for even `k`, `F_y` for odd `k`. -/
noncomputable def Gk (C : Curve K) (k : ℕ) : K[X][X] := if k % 2 = 0 then dXL C.toPoly else derivative C.toPoly

/-- **Row `k`**: `y^{k/2}·G_k = Q_k·F + R_k`, `deg_y R_k < n`. -/
theorem rowQR_spec (C : Curve K) (k : ℕ) :
    X ^ (k / 2) * Gk C k = bivL (rowQR C k).1 * C.toPoly + bivL (rowQR C k).2 ∧ (rowQR C k).2.length ≤ C.n := by
  set G := if k % 2 = 0 then dxL (csC C) else csD (csC C) with hG
  set A := shiftScaleL (k / 2) 1 G with hA
  have h := divModL_spec C.n (csC C) (csC_length C) (csC_getD_n C) A.length A (by omega)
  have hAb : bivL A = X ^ (k / 2) * Gk C k := by
    rw [hA, bivL_shiftScaleL, CPolynomial.toPoly_one, map_one, one_mul, hG, Gk]
    split_ifs
    · rw [bivL_dxL, bivL_csC]
    · rw [bivL_csD, bivL_csC]
  rw [← hAb, ← bivL_csC C]
  exact h

/-- The remainder's coefficients are `rowCo`. -/
lemma coeff_bivL_rowR (C : Curve K) (k t : ℕ) :
    (bivL (rowQR C k).2).coeff t = if t < C.n then CPolynomial.toPoly ((rowCo C k).getD t 0) else 0 := by
  rw [coeff_bivL]
  split_ifs with ht
  · rw [rowCo, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range ht]
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by have := (rowQR_spec C k).2; omega), CPolynomial.toPoly_zero]

lemma rowCo_length (C : Curve K) (k : ℕ) : (rowCo C k).length = C.n := by simp [rowCo]

/-- **The minor identity**: the first-row cofactors combine the rows into the determinant. -/
theorem minor_identity (C : Curve K) (hn : 1 ≤ C.n) (o : List ℕ) (ho : o.length = C.n) :
    ∑ r ∈ Finset.range C.n, Polynomial.C (CPolynomial.toPoly ((minorCof C o).getD r 0)) *
      bivL (rowQR C (o.getD r 0)).2 = Polynomial.C (CPolynomial.toPoly (minorDet C o)) := by
  obtain ⟨m, hm⟩ : ∃ m, C.n = m + 1 := ⟨C.n - 1, by omega⟩
  set M := o.map (rowCo C) with hMdef
  have hML : M.length = m + 1 := by rw [hMdef, List.length_map, ho, hm]
  have hrow : ∀ row ∈ M, row.length = m + 1 := fun row hr => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr; rw [rowCo_length, hm]
  set N := toMatR (m + 1) M with hN
  have hdet : minorDet C o = N.det := detR_eq_det_toMatR (m + 1) M hML hrow
  have hent : ∀ (r t : Fin (m + 1)), N r t = (rowCo C (o.getD r 0)).getD t 0 := fun r t => by
    have hr : (r : ℕ) < o.length := by rw [ho, hm]; exact r.2
    rw [hN, toMatR, Matrix.of_apply, sgetR]
    congr 1
    rw [hMdef, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr,
      List.getD_eq_getElem?_getD (l := o), List.getElem?_eq_getElem hr]
    rfl
  have hcof : ∀ r : Fin (m + 1), (minorCof C o).getD r 0 = N.adjugate 0 r := fun r => by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, ← toMatR_erase m M hML hrow r,
      ← detR_eq_det_toMatR m _ (by rw [List.length_map, List.length_eraseIdx, if_pos (by rw [hML]; exact r.2), hML]; rfl)
        (fun row hr => by
          obtain ⟨row', hr', rfl⟩ := List.mem_map.1 hr
          have := hrow row' (List.mem_of_mem_eraseIdx hr')
          rw [List.length_eraseIdx, if_pos (by have := r.2; omega), this]; rfl),
      minorCof, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range, hm]; exact r.2),
      List.getElem_map, List.getElem_range, sign_eqR]
    simp [hMdef]
  rw [hdet]
  ext1 t
  rw [finsetSum_coeff, coeff_C]
  simp only [coeff_C_mul, coeff_bivL_rowR]
  rw [hm, ← Fin.sum_univ_eq_sum_range (fun r => CPolynomial.toPoly ((minorCof C o).getD r 0) *
    if t < m + 1 then CPolynomial.toPoly ((rowCo C (o.getD r 0)).getD t 0) else 0) (m + 1)]
  by_cases ht : t < m + 1
  · simp only [if_pos ht]
    have hterm : ∀ x : Fin (m + 1), CPolynomial.toPoly ((minorCof C o).getD (x : ℕ) 0) *
        CPolynomial.toPoly ((rowCo C (o.getD (x : ℕ) 0)).getD t 0) =
          CPolynomial.ringEquiv (N.adjugate 0 x * N x ⟨t, ht⟩) := fun x => by
      rw [map_mul, CPolynomial.ringEquiv_apply, CPolynomial.ringEquiv_apply, ← hcof x, hent x ⟨t, ht⟩]
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul,
      Matrix.smul_apply, Matrix.one_apply, CPolynomial.ringEquiv_apply]
    by_cases h0 : t = 0
    · subst h0
      simp
    · rw [if_neg (fun h => h0 (by simpa [Fin.ext_iff] using h.symm)), if_neg h0, smul_zero,
        CPolynomial.toPoly_zero]
  · simp only [if_neg ht, mul_zero, Finset.sum_const_zero]
    rw [if_neg (by omega)]

lemma bivL_sumL (ls : List (List (Poly K))) : bivL (sumL ls) = (ls.map bivL).sum := by
  induction ls with
  | nil => simp [sumL, bivL_nil]
  | cons l ls ih => rw [sumL, List.foldr_cons, bivL_addL, List.map_cons, List.sum_cons, ← ih]; rfl

lemma list_sum_range (n : ℕ) (f : ℕ → K[X][X]) : ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **One minor's share**: `a·F + b·F_x + c·F_y = e·det`. -/
theorem minorShare_identity (C : Curve K) (hn : 1 ≤ C.n) (o : List ℕ) (ho : o.length = C.n) (e : Poly K) :
    bivL (minorShare C o e).1 * C.toPoly + bivL (minorShare C o e).2.1 * dXL C.toPoly +
      bivL (minorShare C o e).2.2 * derivative C.toPoly =
        Polynomial.C (CPolynomial.toPoly (e * minorDet C o)) := by
  simp only [minorShare, bivL_sumL, List.map_map, list_sum_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [CPolynomial.toPoly_mul, Polynomial.C_mul, ← minor_identity C hn o ho, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  set k := o.getD r 0
  obtain ⟨hrow, -⟩ := rowQR_spec C k
  have hR : bivL (rowQR C k).2 = X ^ (k / 2) * Gk C k - bivL (rowQR C k).1 * C.toPoly := by
    rw [hrow]; ring
  dsimp only [Function.comp_apply]
  rw [hR, Gk]
  split_ifs with h
  · rw [bivL_shiftScaleL, bivL_shiftScaleL, bivL_nil, bivL_single_one, CPolynomial.toPoly_neg,
      CPolynomial.toPoly_mul, map_neg, Polynomial.C_mul]
    ring
  · rw [bivL_shiftScaleL, bivL_shiftScaleL, bivL_nil, bivL_single_one, CPolynomial.toPoly_neg,
      CPolynomial.toPoly_mul, map_neg, Polynomial.C_mul]
    ring

/-- **The Bézout chain.** -/
theorem bezChain_spec : ∀ ms : List (Poly K),
    (List.map (fun p : Poly K × Poly K => p.1 * p.2) ((bezChain ms).2.zip ms)).sum = (bezChain ms).1 ∧
      (∀ m ∈ ms, CPolynomial.toPoly (bezChain ms).1 ∣ CPolynomial.toPoly m) ∧ (bezChain ms).2.length = ms.length
  | [] => by simp [bezChain]
  | m :: ms => by
    obtain ⟨ih1, ih2, ih3⟩ := bezChain_spec ms
    set gc := bezChain ms with hgc
    obtain ⟨hb, ha⟩ := Risch.Run.xgcdUFuel_spec gc.1 m _ gc.1 m 1 0 0 1 (by ring) (by ring)
      (Risch.Run.gcdWit_fuel gc.1 m)
    set x := Risch.Run.xgcdUFuel (gc.1.val.size + m.val.size + 1) gc.1 m 1 0 0 1
    have hd1 : CPolynomial.toPoly x.1 ∣ CPolynomial.toPoly gc.1 := ha.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hd2 : CPolynomial.toPoly x.1 ∣ CPolynomial.toPoly m := ha.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · show (List.map (fun p : Poly K × Poly K => p.1 * p.2) ((x.2.2 :: gc.2.map (x.2.1 * ·)).zip (m :: ms))).sum = x.1
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ← hb, ← ih1]
      have : ((gc.2.map (x.2.1 * ·)).zip ms).map (fun p => p.1 * p.2) =
          (gc.2.zip ms).map (fun p => x.2.1 * (p.1 * p.2)) := by
        rw [List.zip_map_left, List.map_map]
        exact List.map_congr_left fun p _ => by simp [mul_assoc]
      rw [this, List.sum_map_mul_left]
      ring
    · intro m' hm'
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hd2
      · exact hd1.trans (ih2 m' hm')
    · show (x.2.2 :: gc.2.map (x.2.1 * ·)).length = (m :: ms).length
      simp [ih3]

/-- The monic chain. -/
theorem bezMonic_spec (ms : List (Poly K)) :
    (List.map (fun p : Poly K × Poly K => p.1 * p.2) ((bezMonic ms).2.zip ms)).sum = (bezMonic ms).1 ∧
      (bezMonic ms).2.length = ms.length := by
  obtain ⟨h1, -, h3⟩ := bezChain_spec ms
  refine ⟨?_, by simp [bezMonic, h3]⟩
  simp only [bezMonic]
  rw [List.zip_map_left, List.map_map]
  have : ((fun p : Poly K × Poly K => p.1 * p.2) ∘ Prod.map
      (CPolynomial.C ((bezChain ms).1.leadingCoeff)⁻¹ * ·) id) =
      fun p => CPolynomial.C ((bezChain ms).1.leadingCoeff)⁻¹ * (p.1 * p.2) := by
    funext p; simp [mul_assoc]
  rw [this, List.sum_map_mul_left, h1, mul_comm]

lemma mem_minorSets_length (C : Curve K) {o : List ℕ} (ho : o ∈ minorSets C) : o.length = C.n :=
  (List.mem_sublistsLen.1 ho).2

/-- **The certificate's identity**: `a·F + b·F_x + c·F_y` is the monic chain gcd of the minors. -/
theorem smoothAffP_identity (C : Curve K) (hn : 1 ≤ C.n) :
    bivL (smoothAffP C).1 * C.toPoly + bivL (smoothAffP C).2.1 * dXL C.toPoly +
      bivL (smoothAffP C).2.2 * derivative C.toPoly =
        Polynomial.C (CPolynomial.toPoly (bezMonic ((minorSets C).map (minorDet C))).1) := by
  set os := minorSets C
  set gc := bezMonic (os.map (minorDet C))
  set Z := os.zip gc.2
  have hZ : ∀ oe ∈ Z, oe.1.length = C.n := fun oe h => mem_minorSets_length C (List.of_mem_zip h).1
  simp only [smoothAffP, bivL_sumL, List.map_map]
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add,
    ← List.sum_map_add]
  rw [List.map_congr_left (l := Z) (g := fun oe => Polynomial.C (CPolynomial.toPoly (oe.2 * minorDet C oe.1)))
    fun oe h => by simpa [Function.comp] using minorShare_identity C hn oe.1 (hZ oe h) oe.2]
  obtain ⟨hsum, hlen⟩ := bezMonic_spec (os.map (minorDet C))
  rw [← hsum]
  have hcomm : (List.map (fun p : Poly K × Poly K => p.1 * p.2) (gc.2.zip (os.map (minorDet C)))) =
      Z.map fun oe => oe.2 * minorDet C oe.1 := by
    rw [List.zip_map_right, List.map_map]
    simp only [Z]
    rw [← List.zip_swap, List.map_map]
    exact List.map_congr_left fun p _ => by simp
  rw [hcomm, ← CPolynomial.ringEquiv_apply, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1

/-- The remainder is C2's `certRow`. -/
lemma rowR_eq_certRow (C : Curve K) (hdegC : C.toPoly.natDegree = C.n) (hmon : C.toPoly.Monic) (k : ℕ) :
    bivL (rowQR C k).2 = certRow C.toPoly (Gk C k) (k / 2) := by
  obtain ⟨h1, -⟩ := rowQR_spec C k
  have hdeg : (bivL (rowQR C k).2).degree < C.toPoly.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdegC]
    refine (degree_lt_iff_coeff_zero _ _).2 fun t ht => ?_
    rw [coeff_bivL_rowR, if_neg (by exact_mod_cast not_lt.2 ht)]
  rw [certRow, modByMonic_eq_of_dvd_sub hmon (p₂ := bivL (rowQR C k).2) ⟨bivL (rowQR C k).1, by rw [h1]; ring⟩,
    (modByMonic_eq_self_iff hmon).2 hdeg]

lemma ofFn_mem_minorSets (C : Curve K) (o : Fin C.n ↪o Fin (2 * C.n)) :
    List.ofFn (fun i => (o i : ℕ)) ∈ minorSets C := by
  refine List.mem_sublistsLen.2 ⟨?_, by simp⟩
  refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.2 ⟨?_, fun ix => ?_⟩
  · exact (Fin.castOrderIso (by simp)).toOrderEmbedding.trans
      (o.trans (Fin.castOrderIso (by simp)).toOrderEmbedding)
  · simp
    rfl

/-- **The listed minors are C2's.** -/
lemma toPoly_minorDet (C : Curve K) (hdegC : C.toPoly.natDegree = C.n) (hmon : C.toPoly.Monic)
    (o : Fin C.n ↪o Fin (2 * C.n)) :
    CPolynomial.toPoly (minorDet C (List.ofFn fun i => (o i : ℕ))) =
      ((certMat C.toPoly C.n).submatrix o id).det := by
  set L := (List.ofFn fun i => (o i : ℕ)).map (rowCo C)
  have hL : L.length = C.n := by simp [L]
  have hrow : ∀ r ∈ L, r.length = C.n := fun r hr => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr; exact rowCo_length C k
  rw [minorDet, detR_eq_det_toMatR C.n L hL hrow, ← CPolynomial.ringEquiv_apply,
    show CPolynomial.ringEquiv (toMatR C.n L).det = (CPolynomial.ringEquiv.toRingHom : Poly K →+* K[X]) (toMatR C.n L).det from rfl,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i t => ?_
  show CPolynomial.ringEquiv (toMatR C.n L i t) = (certMat C.toPoly C.n) (o i) t
  rw [CPolynomial.ringEquiv_apply, certMat, Matrix.of_apply, toMatR, Matrix.of_apply, sgetR]
  have hgi : L.getD i [] = rowCo C (o i) := by
    rw [List.getD_eq_getElem _ _ (by rw [hL]; exact i.2)]
    simp [L]
  rw [hgi, show (if ((o i : Fin (2 * C.n)) : ℕ) % 2 = 0 then dXL C.toPoly else derivative C.toPoly) =
      Gk C (o i) from rfl, ← rowR_eq_certRow C hdegC hmon, coeff_bivL_rowR, if_pos t.2]

/-- **The monic gcd of the minors is `1`** on a smooth curve. -/
theorem bezMonic_eq_one (C : Curve K) (hdegC : C.toPoly.natDegree = C.n) (hmon : C.toPoly.Monic) (hn : 1 ≤ C.n)
    (hsm : ∀ ξ η : AlgebraicClosure K,
      evalAt (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ξ η = 0 →
        evalAt (dXL (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) ξ η ≠ 0 ∨
          evalAt (derivative (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) ξ η ≠ 0) :
    (bezMonic ((minorSets C).map (minorDet C))).1 = 1 := by
  set ms := (minorSets C).map (minorDet C)
  obtain ⟨-, hdvd, -⟩ := bezChain_spec ms
  set g := (bezChain ms).1
  have hspan : (1 : K[X]) ∈ Ideal.span ((ms.map CPolynomial.toPoly).toFinset : Set K[X]) := by
    refine Risch.AlgC.M4.one_mem_span_of_no_common_root _ fun ξ => ?_
    obtain ⟨o, ho⟩ := exists_minor_eval_ne_zero C.toPoly hmon C.n hdegC hn hsm ξ
    refine ⟨_, ?_, by rw [← toPoly_minorDet C hdegC hmon o] at ho; exact ho⟩
    rw [List.coe_toFinset]
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, ofFn_mem_minorSets C o, rfl⟩, rfl⟩
  have hg1 : CPolynomial.toPoly g ∣ 1 := by
    refine (Ideal.span_le.2 fun q hq => ?_) hspan |> Ideal.mem_span_singleton.1
    simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    exact Ideal.mem_span_singleton.2 (hdvd m hm)
  have hu : IsUnit (CPolynomial.toPoly g) := isUnit_of_dvd_one hg1
  obtain ⟨c, hc0, hc⟩ := Polynomial.isUnit_iff.1 hu
  apply CPolynomial.toPoly_injective
  rw [bezMonic, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, ← hc, CPolynomial.leadingCoeff_toPoly, ← hc,
    leadingCoeff_C, ← Polynomial.C_mul, mul_inv_cancel₀ (hc0.ne_zero), CPolynomial.toPoly_one, map_one]

/-- **The affine certificate passes** on a smooth class P curve. -/
theorem smoothAffP_ok (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    affK C (smoothAffP C) = true := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hmon : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  have hdegC : C.toPoly.natDegree = C.n := by
    have := Risch.GC.K.natDegree_toPolyK C hC.2.1
    rwa [Curve.toPolyK, natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K))] at this
  have h := smoothAffP_identity C hn
  rw [bezMonic_eq_one C hdegC hmon hn hsm.1, CPolynomial.toPoly_one, map_one] at h
  rw [affK, eqL_iff, bivL_addL, bivL_addL, bivL_mulL, bivL_mulL, bivL_mulL, bivL_dxL, bivL_csD, bivL_csC,
    bivL_single_one]
  exact h

end Cert

end Risch.AlgC.M4.P7
