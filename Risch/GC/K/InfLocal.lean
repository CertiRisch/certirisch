import Risch.GC.K.FibreLocal
import Risch.GC.K.Sep

/-!
# Divisors: the key lemma's hypotheses at infinity (ADR 0029, stage G3b)

`phiInf` on `K(x)` is `x ↦ 1/t` (`phiInf_algebraMap`); on a polynomial of degree `≤ Kc` it is
`t^{-Kc}` times the reversal (`phiInf_recip`). With these, `infCoords`' `A′ⱼ` are the coordinates of
`φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` over the power basis of `C.atInf` (`phiInf_basis`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly

section Phi

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

lemma phiInf_xF : phiInf C (xF C) = (xF C.atInf)⁻¹ :=
  (Classical.choose_spec (atInf_equiv_any C)).1

lemma phiInf_yF : phiInf C (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ :=
  (Classical.choose_spec (atInf_equiv_any C)).2.1

/-- `phiInf` is `K`-linear (ADR 0057 amendment C). -/
lemma phiInf_const (a : K) : phiInf C (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a :=
  (Classical.choose_spec (atInf_equiv_any C)).2.2 a

/-- `φ` on `K(x)`: `algebraMap ∘ sigK`. -/
lemma phiInf_algebraMap (r : RatFunc K) :
    phiInf C (algebraMap (RatFunc K) (FF C) r) = algebraMap (RatFunc K) (FF C.atInf) (sigK r) := by
  have : (phiInf C : FF C →+* FF C.atInf).comp (algebraMap (RatFunc K) (FF C)) =
      (algebraMap (RatFunc K) (FF C.atInf)).comp sigK := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) ?_
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · -- amendment C (over ℚ: `Subsingleton (ℚ →+* _)`)
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
        phiInf_const, sigK_const, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [RatFunc.algebraMap_X, sigK_X, map_inv₀]
      exact phiInf_xF C
  exact RingHom.congr_fun this r

/-- `φ` on a polynomial of degree `≤ Kc`: `ιI (recip p Kc) = t^Kc · φ(ιA p)`. -/
lemma phiInf_recip (p : (Poly K)) (Kc : ℕ) (hK : (CPolynomial.toPoly p).natDegree ≤ Kc) :
    ιI (CPolynomial.toPoly (recip p Kc)) = (xF C.atInf) ^ Kc * phiInf C (ιA (CPolynomial.toPoly p)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
    IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), phiInf_algebraMap]
  rw [show algebraMap (Polynomial K) (RatFunc K) (CPolynomial.toPoly (recip p Kc)) =
      (RatFunc.X : RatFunc K) ^ Kc * sigK (algebraMap (Polynomial K) (RatFunc K) (CPolynomial.toPoly p)) from
    ι_recip p Kc hK, map_mul, map_pow]
  rfl

end Phi

section PowB

variable (D : Curve K) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]

/-- The power basis' elements evaluate to `Σ uᵢ(x) yⁱ` (no maximality certificate needed). -/
lemma vecL_powB (u : List (Poly K)) :
    vecL (powBK (K := K) D.n) D u = ∑ i ∈ Finset.range D.n,
      algebraMap (Polynomial K) (FF D) (CPolynomial.toPoly (lget u i)) * yF D ^ i := by
  rw [vecL, ← Fin.sum_univ_eq_sum_range (fun i => algebraMap (Polynomial K) (FF D)
    (CPolynomial.toPoly (lget u i)) * yF D ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  congr 1
  have hrow : (powBK (K := K) D.n).num.getD i [] = (List.range D.n).map fun j => if (i : ℕ) = j then (1 : (Poly K)) else 0 := by
    simp [powBK, List.getD_eq_getElem?_getD, i.2]
  have hden : lget (powBK (K := K) D.n).den i = 1 := by simp [powBK, lget, List.getD_eq_getElem?_getD, i.2]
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

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

lemma xF_ne_zero (D : Curve K) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] : xF D ≠ 0 := by
  rw [xF]; exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF D)).injective).2 RatFunc.X_ne_zero

/-- Step 1: `φ` of a numerator `yval c` (`deg cᵢ + E·i ≤ Kc`). -/
lemma phiInf_yval (c : List (Poly K)) (hc : c.length ≤ C.n) (Kc : ℕ)
    (hK : ∀ i < C.n, (CPolynomial.toPoly (lget c i)).natDegree + C.infExp * i ≤ Kc) :
    phiInf C (yval C c) * (xF C.atInf) ^ Kc = ∑ i ∈ Finset.range C.n,
      ιI (CPolynomial.toPoly (recip (lget c i) (Kc - C.infExp * i))) * yF C.atInf ^ i := by
  have ht := xF_ne_zero C.atInf
  rw [yval_eq_sum C c C.n hc, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have hKi := hK i hi
  rw [phiInf_recip C _ _ (by omega), map_mul, map_pow, phiInf_yF]
  have hsplit : (xF C.atInf) ^ Kc = (xF C.atInf) ^ (Kc - C.infExp * i) * ((xF C.atInf) ^ C.infExp) ^ i := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hsplit]
  field_simp
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ht))]

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma getD_map_range {α : Type*} (f : ℕ → α) (z : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j z = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

lemma ιI_X : ιI X = xF C.atInf := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf), RatFunc.algebraMap_X]; rfl

/-- **The identity at infinity:** `φ(x^{dⱼ} vⱼ) · t^S · Q̃(t)` has power-basis coordinates `A′ⱼ`
(`infCoords`). -/
lemma phiInf_basis (hmax : BasisFacts C B mc) (N : Mat K) (δ : (Poly K)) (hδ : CPolynomial.toPoly δ ≠ 0)
    (d : List ℤ) (j : ℕ) (hj : j < C.n) :
    phiInf C ((xF C) ^ (d.getD j 0) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) *
      (xF C.atInf) ^ (infCoords C B N δ d).1 *
      ιI (CPolynomial.toPoly (recip (δ * denExcept B C.n C.n) (δ * denExcept B C.n C.n).natDegree)) =
    vecL (powBK (K := K) C.atInf.n) C.atInf ((infCoords C B N δ d).2.getD j []) := by
  have ht := xF_ne_zero C.atInf
  set n := C.n with hn
  set E := C.infExp
  set Q := δ * denExcept B n n with hQdef
  set c := numPolyL B n (colN N n j) with hcdef
  set Kc := (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0 with hKdef
  set ss : List ℤ := (List.range n).map fun k =>
    ((((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
      (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD k 0 : ℤ) +
      d.getD k 0 - Q.natDegree with hss
  set S := ss.foldl max (ss.getD 0 0) with hSdef
  have hKj : (((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
      (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD j 0 = Kc := by
    rw [List.map_map, getD_map_range _ _ hj]; rfl
  set sj : ℤ := (Kc : ℤ) + d.getD j 0 - Q.natDegree with hsj
  have hssj : ss.getD j 0 = sj := by
    rw [hss, getD_map_range _ _ hj, hKj]
  have hSs : sj ≤ S := by
    rw [← hssj]
    refine le_foldl_max_list ss _ _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hss, hj])]
    exact List.getElem_mem _
  have hA : (infCoords C B N δ d).2.getD j [] = (List.range n).map fun i =>
      pXK ^ (S - sj).toNat * recip (lget c i) (Kc - E * i) := by
    dsimp only [infCoords]
    rw [getD_map_range _ _ hj]
    refine List.map_congr_left fun i _ => ?_
    show pXK ^ (S - ss.getD j 0).toNat *
        recip (lget (((List.range n).map fun j => numPolyL B n (colN N n j)).getD j []) i)
          ((((List.range n).map fun j => numPolyL B n (colN N n j)).map fun c =>
            (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD j 0 - E * i) = _
    rw [hssj, hKj, getD_map_range _ _ hj]
  have hc_len : c.length ≤ n := length_numPolyL hmax _
  have hK : ∀ i < n, (CPolynomial.toPoly (lget c i)).natDegree + E * i ≤ Kc := by
    intro i hi
    rw [← CPolynomial.natDegree_toPoly]
    exact le_foldl_max_range (fun i => (lget c i).natDegree + E * i) n 0 i hi
  have key1 := phiInf_yval C c hc_len Kc hK
  have h2 := vecL_mul_den hmax (colN N n j)
  have h3 := phiInf_recip C Q Q.natDegree (le_of_eq (CPolynomial.natDegree_toPoly Q).symm)
  rw [hQdef, CPolynomial.toPoly_mul, map_mul, map_mul] at h3
  set Sm := ∑ i ∈ Finset.range n,
    ιI (CPolynomial.toPoly (recip (lget c i) (Kc - E * i))) * yF C.atInf ^ i with hSm
  -- the right-hand side: t^m · Sm
  have hR : vecL (powBK (K := K) C.atInf.n) C.atInf ((infCoords C B N δ d).2.getD j []) =
      (xF C.atInf) ^ (S - sj).toNat * Sm := by
    rw [hA, vecL_powB C.atInf, hSm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show lget ((List.range n).map fun i => pXK ^ (S - sj).toNat * recip (lget c i) (Kc - E * i)) i =
        pXK ^ (S - sj).toNat * recip (lget c i) (Kc - E * i) from getD_map_range _ _ hi,
      CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, map_mul, map_pow, ιI_X]
    ring
  have hS1 : (infCoords C B N δ d).1 = S := rfl
  rw [hR, hS1]
  -- the left-hand side
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have hφδ : phiInf C (ιA (CPolynomial.toPoly δ)) ≠ 0 := (map_ne_zero_iff _ (phiInf C).injective).2 hδA
  have hV : phiInf C (vecL B C (colN N n j)) * phiInf C (ιA (CPolynomial.toPoly (denExcept B n n))) *
      (xF C.atInf) ^ Kc = Sm := by
    rw [← map_mul, h2, key1]
  rw [h3, map_mul, map_zpow₀, map_div₀, phiInf_xF, inv_zpow']
  have hm : ((S - sj).toNat : ℤ) = S + Q.natDegree - d.getD j 0 - Kc := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  rw [show (xF C.atInf) ^ (S - sj).toNat = (xF C.atInf) ^ (((S - sj).toNat : ℕ) : ℤ) from
    (zpow_natCast _ _).symm, hm, ← hV]
  have htK : (xF C.atInf) ^ Kc = (xF C.atInf) ^ (Kc : ℤ) := (zpow_natCast _ _).symm
  have htQ : (xF C.atInf) ^ Q.natDegree = (xF C.atInf) ^ (Q.natDegree : ℤ) := (zpow_natCast _ _).symm
  rw [htK, htQ, zpow_sub₀ ht, zpow_sub₀ ht, zpow_add₀ ht, zpow_neg]
  field_simp

end Identity

/-! ## The power basis' numerators -/

lemma denExcept_powB (n j : ℕ) : denExcept (powBK (K := K) n) n j = 1 := by
  have h1 : ∀ k < n, lget (powBK (K := K) n).den k = 1 := fun k hk => by
    simp [powBK, lget, List.getD_eq_getElem?_getD, hk]
  unfold denExcept
  have : ∀ (l : List ℕ), (∀ k ∈ l, k < n) → ∀ a : (Poly K), l.foldl (fun a k => a * lget (powBK (K := K) n).den k) a = a := by
    intro l hl a
    induction l generalizing a with
    | nil => rfl
    | cons k l ih =>
      rw [List.foldl_cons, h1 k (hl k (List.mem_cons_self ..)), mul_one]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) a
  exact this _ (fun k hk => List.mem_range.1 (List.mem_of_mem_filter hk)) 1

lemma lget_numPolyL_powB (n : ℕ) (a : List (Poly K)) (i : ℕ) (hi : i < n) :
    lget (numPolyL (powBK (K := K) n) n a) i = lget a i := by
  have key : ∀ m ≤ n, lget ((List.range m).foldl (fun acc j =>
      ladd acc (lscale (lget a j * denExcept (powBK (K := K) n) n j) ((powBK (K := K) n).num.getD j []))) []) i =
      if i < m then lget a i else 0 := by
    intro m hm
    induction m with
    | zero => simp [lget]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, ih (by omega),
        lget_lscale, denExcept_powB, mul_one]
      have hrow : lget ((powBK (K := K) n).num.getD m []) i = if m = i then 1 else 0 := by
        simp [powBK, lget, List.getD_eq_getElem?_getD, show m < n by omega, hi]
      rw [hrow]
      by_cases hmi : m = i
      · subst hmi; simp
      · by_cases h : i < m
        · simp [h, hmi, show i < m + 1 by omega]
        · simp [h, hmi, show ¬ i < m + 1 by omega]
  rw [numPolyL, key n le_rfl, if_pos hi]

/-! ## Orders through a Laurent denominator of exact order -/

lemma orderTop_iff_of_mulL {Kc : Type} [Field Kc] {z Qℓ : LaurentSeries Kc} {S : PowerSeries Kc} {o : ℤ}
    (hQ : Qℓ.orderTop = o) (hz : z * Qℓ = HahnSeries.ofPowerSeries ℤ Kc S) (k : ℤ) :
    (k : WithTop ℤ) ≤ z.orderTop ↔ ∀ j : ℕ, (j : ℤ) < k + o → PowerSeries.coeff j S = 0 := by
  have hord : (HahnSeries.ofPowerSeries ℤ Kc S).orderTop = z.orderTop + (o : WithTop ℤ) := by
    rw [← hz, HahnSeries.orderTop_mul, hQ]
  have step : (k : WithTop ℤ) ≤ z.orderTop ↔ ((k + o : ℤ) : WithTop ℤ) ≤
      (HahnSeries.ofPowerSeries ℤ Kc S).orderTop := by
    rw [hord]
    cases z.orderTop with
    | top => simp
    | coe a => rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
  rw [step, le_orderTop_iff_coeff]
  constructor
  · intro h j hj; rw [← coeff_ofPS_nat]; exact h j hj
  · intro h i hi
    rcases lt_or_ge i 0 with hn | hn
    · exact coeff_ofPS_neg S hn
    · lift i to ℕ using hn
      rw [coeff_ofPS_nat]; exact h i hi

end Risch.GC.K
