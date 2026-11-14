import Risch.GC.Div.FibreLocal

/-!
# Divisors: the key lemma's hypotheses at infinity (ADR 0029, stage G3b)

`phiInf` on `ℚ(x)` is `x ↦ 1/t` (`phiInf_algebraMap`); on a polynomial of degree `≤ K` it is
`t^{-K}` times the reversal (`phiInf_recip`). With these, `infCoords`' `A′ⱼ` are the coordinates of
`φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` over the power basis of `C.atInf` (`phiInf_basis`).
-/

namespace Risch.GC

open Polynomial CompPoly

section Phi

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma phiInf_xF : phiInf C (xF C) = (xF C.atInf)⁻¹ :=
  (Classical.choose_spec (atInf_equiv (C := C))).1

lemma phiInf_yF : phiInf C (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ :=
  (Classical.choose_spec (atInf_equiv (C := C))).2

/-- `φ` on `ℚ(x)`: `algebraMap ∘ sigK`. -/
lemma phiInf_algebraMap (r : RatFunc ℚ) :
    phiInf C (algebraMap (RatFunc ℚ) (FF C) r) = algebraMap (RatFunc ℚ) (FF C.atInf) (sigK r) := by
  have : (phiInf C : FF C →+* FF C.atInf).comp (algebraMap (RatFunc ℚ) (FF C)) =
      (algebraMap (RatFunc ℚ) (FF C.atInf)).comp sigK := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((((phiInf C : FF C →+* FF C.atInf).comp (algebraMap (RatFunc ℚ) (FF C))).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
        ((((algebraMap (RatFunc ℚ) (FF C.atInf)).comp sigK).comp
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)) a
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [RatFunc.algebraMap_X, sigK_X, map_inv₀]
      exact phiInf_xF C
  exact RingHom.congr_fun this r

/-- `φ` on a polynomial of degree `≤ K`: `ιI (recip p K) = t^K · φ(ιA p)`. -/
lemma phiInf_recip (p : PQ) (K : ℕ) (hK : (CPolynomial.toPoly p).natDegree ≤ K) :
    ιI (CPolynomial.toPoly (recip p K)) = (xF C.atInf) ^ K * phiInf C (ιA (CPolynomial.toPoly p)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf),
    IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C), phiInf_algebraMap]
  rw [show algebraMap (Polynomial ℚ) (RatFunc ℚ) (CPolynomial.toPoly (recip p K)) =
      (RatFunc.X : RatFunc ℚ) ^ K * sigK (algebraMap (Polynomial ℚ) (RatFunc ℚ) (CPolynomial.toPoly p)) from
    ι_recip p K hK, map_mul, map_pow]
  rfl

end Phi

section PowB

variable (D : Curve) [Fact (Irreducible D.toPolyK)]

/-- The power basis' elements evaluate to `Σ uᵢ(x) yⁱ` (no maximality certificate needed). -/
lemma vecL_powB (u : List PQ) :
    vecL (powB D.n) D u = ∑ i ∈ Finset.range D.n,
      algebraMap (Polynomial ℚ) (FF D) (CPolynomial.toPoly (lget u i)) * yF D ^ i := by
  rw [vecL, ← Fin.sum_univ_eq_sum_range (fun i => algebraMap (Polynomial ℚ) (FF D)
    (CPolynomial.toPoly (lget u i)) * yF D ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  congr 1
  have hrow : (powB D.n).num.getD i [] = (List.range D.n).map fun j => if (i : ℕ) = j then (1 : PQ) else 0 := by
    simp [powB, List.getD_eq_getElem?_getD, i.2]
  have hden : lget (powB D.n).den i = 1 := by simp [powB, lget, List.getD_eq_getElem?_getD, i.2]
  rw [bv, bE, hrow, hden, CPolynomial.toPoly_one, map_one, inv_one, mul_one,
    yval_eq_sum D _ D.n (by simp)]
  rw [Finset.sum_eq_single_of_mem (i : ℕ) (Finset.mem_range.2 i.2)]
  · simp [lget, List.getD_eq_getElem?_getD, i.2]
  · intro k hk hki
    simp [lget, List.getD_eq_getElem?_getD, Finset.mem_range.1 hk, Ne.symm hki]

end PowB

/-- A `foldl max` dominates every term. -/
lemma le_foldl_max_range (f : ℕ → ℕ) (n : ℕ) (a : ℕ) :
    ∀ i < n, f i ≤ (List.range n).foldl (fun acc k => max acc (f k)) a := by
  induction n generalizing a with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact le_trans (ih a i hi) (le_max_left _ _)
    · exact le_max_right _ _

lemma self_le_foldl_max (l : List ℤ) (a : ℤ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => rw [List.foldl_cons]; exact le_trans (le_max_left a b) (ih _)

lemma le_foldl_max_list (l : List ℤ) (a : ℤ) : ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => intro x hx; simp at hx
  | cons b l ih =>
    intro x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (self_le_foldl_max _ _)
    · exact ih _ x hx

section Identity

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma xF_ne_zero (D : Curve) [Fact (Irreducible D.toPolyK)] : xF D ≠ 0 := by
  rw [xF]; exact (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) (FF D)).injective).2 RatFunc.X_ne_zero

/-- Step 1: `φ` of a numerator `yval c` (`deg cᵢ + E·i ≤ K`). -/
lemma phiInf_yval (c : List PQ) (hc : c.length ≤ C.n) (K : ℕ)
    (hK : ∀ i < C.n, (CPolynomial.toPoly (lget c i)).natDegree + C.infExp * i ≤ K) :
    phiInf C (yval C c) * (xF C.atInf) ^ K = ∑ i ∈ Finset.range C.n,
      ιI (CPolynomial.toPoly (recip (lget c i) (K - C.infExp * i))) * yF C.atInf ^ i := by
  have ht := xF_ne_zero C.atInf
  rw [yval_eq_sum C c C.n hc, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have hKi := hK i hi
  rw [phiInf_recip C _ _ (by omega), map_mul, map_pow, phiInf_yF]
  have hsplit : (xF C.atInf) ^ K = (xF C.atInf) ^ (K - C.infExp * i) * ((xF C.atInf) ^ C.infExp) ^ i := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hsplit]
  field_simp
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ht))]

omit [Fact (Irreducible C.toPolyK)] in
lemma getD_map_range {α : Type*} (f : ℕ → α) (z : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j z = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

lemma ιI_X : ιI X = xF C.atInf := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf), RatFunc.algebraMap_X]; rfl

/-- **The identity at infinity:** `φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` has power-basis coordinates `A′ⱼ`
(`infCoords`). -/
lemma phiInf_basis (hmax : checkMaxAt C B mc = true) (N : Mat) (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0)
    (d : List ℤ) (j : ℕ) (hj : j < C.n) :
    phiInf C ((xF C) ^ (d.getD j 0) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) *
      (xF C.atInf) ^ (infCoords C B N δ d).1 *
      ιI (CPolynomial.toPoly (recip (δ * denExcept B C.n C.n) (δ * denExcept B C.n C.n).natDegree)) =
    vecL (powB C.atInf.n) C.atInf ((infCoords C B N δ d).2.getD j []) := by
  have ht := xF_ne_zero C.atInf
  set n := C.n with hn
  set E := C.infExp
  set Q := δ * denExcept B n n with hQdef
  set c := numPolyL B n (colN N n j) with hcdef
  set K := (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0 with hKdef
  set ss : List ℤ := (List.range n).map fun k =>
    ((((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
      (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD k 0 : ℤ) +
      d.getD k 0 - Q.natDegree with hss
  set S := ss.foldl max (ss.getD 0 0) with hSdef
  have hKj : (((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
      (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD j 0 = K := by
    rw [List.map_map, getD_map_range _ _ hj]; rfl
  set sj : ℤ := (K : ℤ) + d.getD j 0 - Q.natDegree with hsj
  have hssj : ss.getD j 0 = sj := by
    rw [hss, getD_map_range _ _ hj, hKj]
  have hSs : sj ≤ S := by
    rw [← hssj]
    refine le_foldl_max_list ss _ _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hss, hj])]
    exact List.getElem_mem _
  have hA : (infCoords C B N δ d).2.getD j [] = (List.range n).map fun i =>
      pX ^ (S - sj).toNat * recip (lget c i) (K - E * i) := by
    dsimp only [infCoords]
    rw [getD_map_range _ _ hj]
    refine List.map_congr_left fun i _ => ?_
    show pX ^ (S - ss.getD j 0).toNat *
        recip (lget (((List.range n).map fun j => numPolyL B n (colN N n j)).getD j []) i)
          ((((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
            (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD j 0 - E * i) = _
    rw [hssj, hKj, getD_map_range _ _ hj]
  have hc_len : c.length ≤ n := length_numPolyL hmax _
  have hK : ∀ i < n, (CPolynomial.toPoly (lget c i)).natDegree + E * i ≤ K := by
    intro i hi
    rw [← CPolynomial.natDegree_toPoly]
    exact le_foldl_max_range (fun i => (lget c i).natDegree + E * i) n 0 i hi
  have key1 := phiInf_yval C c hc_len K hK
  have h2 := vecL_mul_den hmax (colN N n j)
  have h3 := phiInf_recip C Q Q.natDegree (le_of_eq (CPolynomial.natDegree_toPoly Q).symm)
  rw [hQdef, CPolynomial.toPoly_mul, map_mul, map_mul] at h3
  set Sm := ∑ i ∈ Finset.range n,
    ιI (CPolynomial.toPoly (recip (lget c i) (K - E * i))) * yF C.atInf ^ i with hSm
  -- the right-hand side: t^m · Sm
  have hR : vecL (powB C.atInf.n) C.atInf ((infCoords C B N δ d).2.getD j []) =
      (xF C.atInf) ^ (S - sj).toNat * Sm := by
    rw [hA, vecL_powB C.atInf, hSm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show lget ((List.range n).map fun i => pX ^ (S - sj).toNat * recip (lget c i) (K - E * i)) i =
        pX ^ (S - sj).toNat * recip (lget c i) (K - E * i) from getD_map_range _ _ hi,
      CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly, map_mul, map_pow, ιI_X]
    ring
  have hS1 : (infCoords C B N δ d).1 = S := rfl
  rw [hR, hS1]
  -- the left-hand side
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have hφδ : phiInf C (ιA (CPolynomial.toPoly δ)) ≠ 0 := (map_ne_zero_iff _ (phiInf C).injective).2 hδA
  have hV : phiInf C (vecL B C (colN N n j)) * phiInf C (ιA (CPolynomial.toPoly (denExcept B n n))) *
      (xF C.atInf) ^ K = Sm := by
    rw [← map_mul, h2, key1]
  rw [h3, map_mul, map_zpow₀, map_div₀, phiInf_xF, inv_zpow']
  have hm : ((S - sj).toNat : ℤ) = S + Q.natDegree - d.getD j 0 - K := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  rw [show (xF C.atInf) ^ (S - sj).toNat = (xF C.atInf) ^ (((S - sj).toNat : ℕ) : ℤ) from
    (zpow_natCast _ _).symm, hm, ← hV]
  have htK : (xF C.atInf) ^ K = (xF C.atInf) ^ (K : ℤ) := (zpow_natCast _ _).symm
  have htQ : (xF C.atInf) ^ Q.natDegree = (xF C.atInf) ^ (Q.natDegree : ℤ) := (zpow_natCast _ _).symm
  rw [htK, htQ, zpow_sub₀ ht, zpow_sub₀ ht, zpow_add₀ ht, zpow_neg]
  field_simp

end Identity

end Risch.GC
