import Risch.AlgC.M1.GCert
import Risch.Super.Bound

/-!
# ADR 0054 stage P4 (M1⁰): the residue-free branch decides (M1-S24)

The pole and degree arguments behind M1-S24 (`←`), in `Ck(x)`: if
`n·T·W′ + k·T′·W = n·T·c/d` with `T`, `d` squarefree and `k < n`, then `W` is a polynomial
(`poly_of_Dk`; at a pole of order `m` the left side has order `−m + ord T − 1 < ord T − 1`), and
`deg W − 1 = deg c − deg d` (`deg_of_Dk`; at `x = t⁻¹`). These are ADR 0019's H6′ arguments
(`Super/Bound.lean`) with the right side `c/d` in place of `c/T`.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.Super Polynomial Laurent
open scoped Differential

section Poles

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C]

local notation "ι" => algebraMap C[X] (RatFunc C)

/-- A squarefree polynomial vanishes to order at most `1` at every point. -/
lemma order_expand_shift_le_one (α : C) {q : C[X]} (hq0 : q ≠ 0) (hqs : Squarefree q) :
    (expand _ (isTransc_shift α) (ι q)).order ≤ 1 := by
  rw [expand_shift_poly]
  by_cases h0 : q.eval α = 0
  · have hsep : q.Separable := (PerfectField.separable_iff_squarefree).2 hqs
    have h1 : q.derivative.eval α ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := α) (by rwa [Polynomial.coe_aeval_eq_eval])
      rwa [Polynomial.coe_aeval_eq_eval] at this
    apply HahnSeries.order_le_of_coeff_ne_zero
    rw [kap_eq, show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      Polynomial.coeff_coe, taylor_coeff_one]
    exact h1
  · rw [order_kap_eq_zero (by rwa [taylor_coeff_zero])]; omega

/-- **The pole argument.** If `n·T·W′ + k·T′·W = (n·T·c)/d` with `T`, `d` squarefree and `k < n`,
then `W` is a polynomial. -/
lemma poly_of_Dk (n k : ℕ) (hk : k < n) {Tp c d : C[X]} (hT0 : Tp ≠ 0) (hTs : Squarefree Tp)
    (hd0 : d ≠ 0) (hds : Squarefree d) (W : RatFunc C)
    (heq : (n : RatFunc C) * ι Tp * ratDeriv W + (k : RatFunc C) * ratDeriv (ι Tp) * W =
      ι ((n : C[X]) * Tp * c) / ι d) :
    ∃ q : C[X], W = ι q := by
  refine poly_of_no_finite_poles W fun α hW0 => ?_
  by_contra hneg
  rw [not_le] at hneg
  have hf : expand _ (isTransc_shift α) W ≠ 0 := (_root_.map_ne_zero _).mpr hW0
  have hTι : ι Tp ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0
  have hg : expand _ (isTransc_shift α) (ι Tp) ≠ 0 := (_root_.map_ne_zero _).mpr hTι
  have ho1 := order_expand_shift_le_one α hT0 hTs
  have ho0 : 0 ≤ (expand _ (isTransc_shift α) (ι Tp)).order := by
    rcases order_expand_shift_poly_nonneg α (q := Tp) with h | h
    · exact absurd h hg
    · exact h
  set m := (expand _ (isTransc_shift α) W).order
  set o := (expand _ (isTransc_shift α) (ι Tp)).order
  have hcond : (n : ℤ) * m + k * o ≠ 0 := by
    have h1 : (n : ℤ) * m ≤ -(n : ℤ) := by nlinarith
    have h2 : (k : ℤ) * o ≤ k := by nlinarith
    have h3 : (k : ℤ) < n := by exact_mod_cast hk
    omega
  obtain ⟨hX0, hXo⟩ := comboN_order n k hf hg hcond
  have hX := expand_lopK n k _ (isTransc_shift α) (ι Tp) W
  rw [heq, ld_shift, mul_one, map_div₀] at hX
  rw [← hX] at hX0 hXo
  have hdι : expand _ (isTransc_shift α) (ι d) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hd0)
  have hnum : expand _ (isTransc_shift α) (ι ((n : C[X]) * Tp * c)) ≠ 0 := by
    intro h0; rw [h0, zero_div, zero_mul] at hX0; exact hX0 rfl
  have hnc : (n : C[X]) * Tp * c ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hnum; exact hnum rfl
  have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hnc; exact hnc rfl
  have hn0 : (n : C[X]) ≠ 0 := by
    rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm]
    exact Polynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
  -- orders of the right side
  have hordnum : (expand _ (isTransc_shift α) (ι ((n : C[X]) * Tp * c))).order = o +
      (expand _ (isTransc_shift α) (ι c)).order := by
    rw [map_mul, map_mul, map_mul, map_mul, HahnSeries.order_mul, HahnSeries.order_mul]
    · rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm,
        expand_shift_poly, taylor_C, kap_eq]
      simp only [Polynomial.coe_C]
      rw [HahnSeries.ofPowerSeries_C, HahnSeries.order_C]
      ring
    all_goals
      first
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hn0)
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0)
      | exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hc0)
      | exact mul_ne_zero ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hn0))
          ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0))
  have hoc : 0 ≤ (expand _ (isTransc_shift α) (ι c)).order := by
    rcases order_expand_shift_poly_nonneg α (q := c) with h | h
    · exact absurd h ((_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hc0))
    · exact h
  have hod := order_expand_shift_le_one α hd0 hds
  rw [HahnSeries.order_mul (div_ne_zero hnum hdι) Hyp.T_ne_zero, order_T, order_div hnum hdι,
    hordnum] at hXo
  omega

/-- **The degree argument** (at `x = t⁻¹`): for a polynomial `q ≠ 0` with `k ≥ 1` or `deg q ≥ 1`,
`n·T·q′ + k·T′·q = (n·T·c)/d` forces `c ≠ 0` and `deg q − 1 = deg c − deg d`. -/
lemma deg_of_Dk (n k : ℕ) (hn : 0 < n) {Tp c d q : C[X]} (hT0 : Tp ≠ 0) (hTdeg : 1 ≤ Tp.natDegree)
    (hd0 : d ≠ 0) (hq0 : q ≠ 0) (hcond : 1 ≤ k ∨ 1 ≤ q.natDegree)
    (heq : (n : RatFunc C) * ι Tp * ratDeriv (ι q) + (k : RatFunc C) * ratDeriv (ι Tp) * ι q =
      ι ((n : C[X]) * Tp * c) / ι d) :
    c ≠ 0 ∧ (q.natDegree : ℤ) - 1 = c.natDegree - d.natDegree := by
  have hinj := RatFunc.algebraMap_injective C
  have hf : expand T⁻¹ isTransc_inv (ι q) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hq0)
  have hg : expand T⁻¹ isTransc_inv (ι Tp) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hT0)
  have hfo := order_expand_inv_poly (C := C) hq0
  have hgo := order_expand_inv_poly (C := C) hT0
  have hcond' : (n : ℤ) * (expand T⁻¹ isTransc_inv (ι q)).order +
      k * (expand T⁻¹ isTransc_inv (ι Tp)).order ≠ 0 := by
    rw [hfo, hgo]
    rcases hcond with h | h
    · have : (1 : ℤ) ≤ (k : ℤ) * Tp.natDegree := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast h
        have : (1 : ℤ) ≤ Tp.natDegree := by exact_mod_cast hTdeg
        nlinarith
      have : (0 : ℤ) ≤ (n : ℤ) * q.natDegree := by positivity
      nlinarith
    · have : (1 : ℤ) ≤ (n : ℤ) * q.natDegree := by
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn
        have : (1 : ℤ) ≤ q.natDegree := by exact_mod_cast h
        nlinarith
      have : (0 : ℤ) ≤ (k : ℤ) * Tp.natDegree := by positivity
      nlinarith
  obtain ⟨hX0, hXo⟩ := comboN_order n k hf hg hcond'
  have hX := expand_lopK n k T⁻¹ isTransc_inv (ι Tp) (ι q)
  rw [heq, map_div₀] at hX
  rw [← hX] at hX0 hXo
  have hdι : expand T⁻¹ isTransc_inv (ι d) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ hinj).mpr hd0)
  have hnum : expand T⁻¹ isTransc_inv (ι ((n : C[X]) * Tp * c)) ≠ 0 := by
    intro h0; rw [h0, zero_div, zero_mul, zero_mul] at hX0; exact hX0 rfl
  have hnc : (n : C[X]) * Tp * c ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hnum; exact hnum rfl
  have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hnc; exact hnc rfl
  refine ⟨hc0, ?_⟩
  have hT2 : (ld (T⁻¹ : LaurentSeries C)).order = -2 := by
    rw [ld_T_inv, HahnSeries.order_neg, order_T_inv_pow]; rfl
  have hT2' : ld (T⁻¹ : LaurentSeries C) ≠ 0 := by
    rw [ld_T_inv]; exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero Hyp.T_ne_zero))
  rw [HahnSeries.order_mul (mul_ne_zero (div_ne_zero hnum hdι) hT2') Hyp.T_ne_zero,
    HahnSeries.order_mul (div_ne_zero hnum hdι) hT2', order_div hnum hdι,
    order_expand_inv_poly hnc, order_expand_inv_poly hd0, hT2, order_T, hfo, hgo] at hXo
  have hn0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdeg : ((n : C[X]) * Tp * c).natDegree = Tp.natDegree + c.natDegree := by
    rw [show (n : C[X]) = Polynomial.C (n : C) from (map_natCast Polynomial.C _).symm, mul_assoc,
      natDegree_C_mul hn0, natDegree_mul hT0 hc0]
  rw [hdeg] at hXo
  push_cast at hXo
  omega

end Poles

/-! ### Coordinates over `Ck(x)` in a realization of a G5 curve -/

section Coords

open Risch.GC Risch.GCInt CompPoly

variable {inp : GInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (G : GReal inp Ck L)

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- `T` over `Ck`. -/
noncomputable def tCk (T : PQ) : Ck[X] := (CPolynomial.toPoly T).map (algebraMap ℚ Ck)

lemma _root_.Risch.GCInt.GReal.ψ_deriv (g : RatFunc Ck) : (G.ψ g)′ = G.ψ (ratDeriv g) := by
  rw [ratFunc_deriv_eq G.ψ (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [G.ψ_C, G.const]), G.ψ_X, G.x_deriv, mul_one]

lemma _root_.Risch.GCInt.GReal.vx_eq_ψ (p : PQ) : G.vx p = G.ψ (ι ((CPolynomial.toPoly p).map (algebraMap ℚ Ck))) := by
  rw [G.ψ_algebraMap, G.aeval_map_vx]

variable {T : PQ} (hT : Risch.G5.superF inp.C = some T)
include hT

lemma _root_.Risch.GCInt.GReal.y_pow : G.y ^ inp.C.n = G.ψ (ι (tCk T)) := by
  have hc := G.curve
  rw [Risch.G5.toPoly_of_superF inp.C hT, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at hc
  rw [hc, tCk, G.ψ_algebraMap, Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
  rfl

lemma tCk_ne_zero (hT0 : CPolynomial.toPoly T ≠ 0) : tCk (Ck := Ck) T ≠ 0 :=
  (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hT0

lemma _root_.Risch.GCInt.GReal.y_ne_zero (hT0 : CPolynomial.toPoly T ≠ 0) (hn : 1 ≤ inp.C.n) : G.y ≠ 0 := by
  intro h0
  have h := G.y_pow hT
  rw [h0, zero_pow (by omega)] at h
  exact tCk_ne_zero hT hT0 ((map_eq_zero_iff _ (RatFunc.algebraMap_injective Ck)).1
    ((map_eq_zero_iff G.ψ G.ψ.injective).1 h.symm))

/-- `y′ = (T′/(n·T))·y`. -/
lemma _root_.Risch.GCInt.GReal.y_deriv (hT0 : CPolynomial.toPoly T ≠ 0) (hn : 1 ≤ inp.C.n) :
    G.y′ = G.ψ (ratDeriv (ι (tCk T)) / ((inp.C.n : RatFunc Ck) * ι (tCk T))) * G.y := by
  have hy := G.y_ne_zero hT hT0 hn
  have h2 : (inp.C.n : L) * G.y ^ (inp.C.n - 1) * G.y′ = G.ψ (ratDeriv (ι (tCk T))) := by
    rw [← G.ψ_deriv, ← G.y_pow hT, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hn' : (inp.C.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyn : G.y ^ inp.C.n = G.y ^ (inp.C.n - 1) * G.y := by
    rw [← pow_succ]; congr 1; omega
  rw [map_div₀, map_mul, map_natCast, ← h2, ← G.y_pow hT, hyn]
  have hyp : G.y ^ (inp.C.n - 1) ≠ 0 := pow_ne_zero _ hy
  field_simp

/-- The derivative of `a·yᵏ`: `(a′ + (k/n)·(T′/T)·a)·yᵏ`. -/
lemma _root_.Risch.GCInt.GReal.deriv_mono (hT0 : CPolynomial.toPoly T ≠ 0) (hn : 1 ≤ inp.C.n) (a : RatFunc Ck) (k : ℕ) :
    (G.ψ a * G.y ^ k)′ = G.ψ (ratDeriv a +
      (k : RatFunc Ck) * ratDeriv (ι (tCk T)) / ((inp.C.n : RatFunc Ck) * ι (tCk T)) * a) * G.y ^ k := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, G.ψ_deriv, G.y_deriv hT hT0 hn]
  simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_div₀, map_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : G.y ^ k = G.y ^ (k - 1) * G.y := by rw [← pow_succ]; congr 1; omega
    rw [e]; ring

omit hT in
lemma _root_.Risch.GCInt.GReal.bL_powB (k : ℕ) (hk : k < inp.C.n) : G.bL (powB inp.C.n) k = G.y ^ k := by
  have hden : lget (powB inp.C.n).den k = 1 := by
    simp [powB, lget, List.getD_eq_getElem?_getD, hk]
  rw [GReal.bL, hden, GReal.vx, CPolynomial.toPoly_one, eval₂_one, div_one, GReal.vy]
  have hnum : (powB inp.C.n).num.getD k [] = (List.range inp.C.n).map fun j => if k = j then (1 : PQ) else 0 := by
    simp [powB, List.getD_eq_getElem?_getD, hk]
  rw [hnum, List.length_map, List.length_range, Finset.sum_eq_single k]
  · rw [lget, getD_map_range _ _ hk, if_pos rfl, GReal.vx, CPolynomial.toPoly_one, eval₂_one, one_mul]
  · intro j hj hjk
    rw [lget, getD_map_range _ _ (Finset.mem_range.1 hj), if_neg (Ne.symm hjk), GReal.vx,
      CPolynomial.toPoly_zero, eval₂_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

omit hT in
/-- **Coordinates**: every `z ∈ L` is `Σ_{k<n} ψ(Wₖ)·yᵏ`. -/
lemma _root_.Risch.GCInt.GReal.decomp [Fact (Irreducible inp.C.toPolyK)] {mc : MaxCert}
    (hmax : BasisFacts inp.C (powB inp.C.n) mc) (z : L) :
    ∃ W : ℕ → RatFunc Ck, z = ∑ k ∈ Finset.range inp.C.n, G.ψ (W k) * G.y ^ k := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun G.Kx).1 (G.bL_span hmax (Submodule.mem_top (x := z)))
  refine ⟨fun k => if hk : k < inp.C.n then G.eψ.symm (a ⟨k, hk⟩) else 0, ?_⟩
  rw [← ha, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dif_pos k.2]
  rw [Algebra.smul_def, G.bL_powB k k.2]
  congr 1
  rw [← G.eψ_apply, RingEquiv.apply_symm_apply]
  rfl

omit hT in
/-- **Uniqueness of coordinates.** -/
lemma _root_.Risch.GCInt.GReal.decomp_unique [Fact (Irreducible inp.C.toPolyK)] {mc : MaxCert}
    (hmax : BasisFacts inp.C (powB inp.C.n) mc) {a b : ℕ → RatFunc Ck}
    (h : ∑ k ∈ Finset.range inp.C.n, G.ψ (a k) * G.y ^ k = ∑ k ∈ Finset.range inp.C.n, G.ψ (b k) * G.y ^ k) :
    ∀ k < inp.C.n, a k = b k := by
  have hli := Fintype.linearIndependent_iff.1 (G.bL_indep hmax)
    (fun k => G.eψ (a k - b k)) (by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, G.bL_powB k k.2, IntermediateField.algebraMap_apply, G.eψ_apply, map_sub, sub_mul])
  intro k hk
  have := hli ⟨k, hk⟩
  rw [map_eq_zero_iff _ G.eψ.injective, sub_eq_zero] at this
  exact this

omit hT in
/-- A `BElt` over the power basis in coordinates. -/
lemma _root_.Risch.GCInt.GReal.eVal_powB (e : BElt) :
    G.eVal (powB inp.C.n) e = ∑ k ∈ Finset.range inp.C.n,
      G.ψ (ι ((CPolynomial.toPoly (lget e.c k)).map (algebraMap ℚ Ck)) /
        ι ((CPolynomial.toPoly e.d).map (algebraMap ℚ Ck))) * G.y ^ k := by
  rw [GReal.eVal, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [G.bL_powB k (Finset.mem_range.1 hk), map_div₀, ← G.vx_eq_ψ, ← G.vx_eq_ψ]
  ring

omit hT in
/-- `xⁱ vⱼ` on the closed-form certificate (`N = I`, no finite fibre) is `xⁱ yʲ`. -/
lemma _root_.Risch.GCInt.GReal.eVal_wElt_mid (fw : FibreW) (lc : LCert) (hN : lc.N = mid inp.C.n)
    (j i : ℕ) (hj : j < inp.C.n) :
    G.eVal (powB inp.C.n) (wElt inp.C.n ⟨[], fw⟩ lc (j, i)) = G.x ^ i * G.y ^ j := by
  rw [GReal.eVal, Finset.sum_eq_single j]
  · simp only [wElt, hN, piPow, List.map_nil, List.zip_nil_left, List.prod_nil, GReal.vx,
      CPolynomial.toPoly_one, eval₂_one, div_one]
    rw [G.bL_powB j hj, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [show (colN (mid inp.C.n) inp.C.n j)[j]? = some 1 by
      rw [List.getElem?_eq_getElem (by simp [colN]; exact hj)]
      congr 1
      simp only [colN, List.getElem_map, List.getElem_range]
      exact (mget_mid _ j j hj hj).trans (if_pos rfl)]
    simp [pX, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  · intro k hk hkj
    simp only [wElt, hN, GReal.vx]
    rw [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [show (colN (mid inp.C.n) inp.C.n j)[k]? = some 0 by
      rw [List.getElem?_eq_getElem (by simp [colN]; exact Finset.mem_range.1 hk)]
      congr 1
      simp only [colN, List.getElem_map, List.getElem_range]
      exact (mget_mid _ k j (Finset.mem_range.1 hk) hj).trans (if_neg hkj)]
    simp
  · intro h; exact absurd (Finset.mem_range.2 hj) h

end Coords

lemma heq_of_Dk {C : Type} [Field C] [CharZero C] (n k : ℕ) (hn : 0 < n) {Tp c d : C[X]} (hT0 : Tp ≠ 0)
    (W : RatFunc C)
    (h : ratDeriv W + (k : RatFunc C) * ratDeriv (algebraMap C[X] (RatFunc C) Tp) /
      ((n : RatFunc C) * algebraMap C[X] (RatFunc C) Tp) * W =
      algebraMap C[X] (RatFunc C) c / algebraMap C[X] (RatFunc C) d) :
    (n : RatFunc C) * algebraMap C[X] (RatFunc C) Tp * ratDeriv W +
      (k : RatFunc C) * ratDeriv (algebraMap C[X] (RatFunc C) Tp) * W =
      algebraMap C[X] (RatFunc C) ((n : C[X]) * Tp * c) / algebraMap C[X] (RatFunc C) d := by
  have hTι : algebraMap C[X] (RatFunc C) Tp ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr hT0
  have hn0 : (n : RatFunc C) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [map_mul, map_mul, map_natCast, mul_div_assoc, ← h]
  field_simp

/-! ### The bound: an antiderivative of `r` lies in `Ck + span {xⁱ yʲ : (j, i) ∈ gIdx}` -/

section Bound

open Risch.GC Risch.GCInt Risch.G5 CompPoly

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly

lemma squarefree_map_of_separable {p : ℚ[X]} (hp : p.Separable) :
    Squarefree (p.map (algebraMap ℚ Ck)) :=
  (hp.map (f := algebraMap ℚ Ck)).squarefree

/-- **GI-S5 for the run's certificate** (M1-S24's bound): an antiderivative `w` of the Hermite
remainder is a constant plus a `Ck`-combination of the closed-form `L(D∞)` basis. -/
theorem bound_gcertOf [Fact (Irreducible inp.C.toPolyK)] (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (G : GReal (gin inp) Ck L) (w : L)
    (hw : w′ = G.eVal (gcertOf inp).B (gcertOf inp).hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), w = algebraMap Ck L a +
      ((gIdx inp.C.n (gcertOf inp).lc).map fun ji => algebraMap Ck L (cs ji) *
        G.eVal (gcertOf inp).B (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc ji)).sum := by
  classical
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hdat⟩ := infData_facts hS
  have hT0 : tp T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn1 : 1 ≤ inp.C.n := by omega
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow inp.C hS)
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  set r := (gcertOf inp).hw.r with hrdef
  have hrd : tp r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  set dC : Ck[X] := (tp r.d).map (algebraMap ℚ Ck)
  set cC : ℕ → Ck[X] := fun k => (tp (lget r.c k)).map (algebraMap ℚ Ck)
  have hdC0 : dC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hrd
  have hdCs : Squarefree dC := squarefree_map_of_separable hcop
  have hTs : Squarefree (tCk (Ck := Ck) T) := by
    obtain ⟨T', hT', hsq⟩ := squarefree_of_superM1 hS
    rw [hT] at hT'; cases hT'
    exact squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq)
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  -- coordinates
  obtain ⟨W, hW⟩ := G.decomp hmax w
  have hT' : superF (gin inp).C = some T := hT
  have hwd : w′ = ∑ k ∈ Finset.range inp.C.n, G.ψ (ratDeriv (W k) + (k : RatFunc Ck) *
      ratDeriv (ι (tCk T)) / ((inp.C.n : RatFunc Ck) * ι (tCk T)) * W k) * G.y ^ k := by
    rw [hW, map_sum]
    exact Finset.sum_congr rfl fun k _ => G.deriv_mono hT' hT0 hn1 (W k) k
  have hrr := G.eVal_powB r
  have hDk := G.decomp_unique hmax (hwd.symm.trans (hw.trans hrr))
  -- every coordinate is a polynomial
  have hpoly : ∀ k < inp.C.n, ∃ q : Ck[X], W k = ι q := fun k hk =>
    poly_of_Dk inp.C.n k hk (tCk_ne_zero hT' hT0) hTs hdC0 hdCs (W k)
      (heq_of_Dk inp.C.n k (by omega) (tCk_ne_zero hT' hT0) (W k) (hDk k hk))
  choose! q hq using hpoly
  -- `D∞` and the certificate's exponents
  have sf := checkSuppP_facts (checkSuppP_fibreInfOf inp.C hS)
  have pc : PlaceCheck inp.C.atInf (biInf inp.C) pX (infWOf (infData inp.C)) :=
    placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (by simp [fibreInfOf]))
  haveI : Fact (Irreducible (tp (infWOf (infData inp.C)).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  obtain ⟨m, hdI, hm0, hmo⟩ := dInf_gcert0 inp hS hd
  have hlc : (gcertOf inp).lc = lcOf inp.C ⟨[], fibreInfOf inp.C⟩ ⟨[], [m]⟩ := by
    rw [gcertOf_lc]; simp only [gcertL, hdI]
  have hWe : (infWOf (infData inp.C)).e = inp.C.n := by simp only [hdat]
  -- the degree bound
  have hdeg : ∀ k < inp.C.n, q k ≠ 0 → (1 ≤ k ∨ 1 ≤ (q k).natDegree) →
      (inp.C.n : ℤ) * (q k).natDegree + T.natDegree * k ≤ m := by
    intro k hk hq0 hcond
    have heq := heq_of_Dk inp.C.n k (by omega) (tCk_ne_zero hT' hT0) (W k) (hDk k hk)
    rw [hq k hk] at heq
    obtain ⟨hc0, hdq⟩ := deg_of_Dk inp.C.n k (by omega) (tCk_ne_zero hT' hT0)
      (by rw [tCk, natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective, ← CPolynomial.natDegree_toPoly];
          omega) hdC0 hq0 hcond heq
    have hck : lget r.c k ≠ 0 := by
      intro h0; apply hc0; simp only [cC, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
    have hcdeg : (cC k).natDegree = (lget r.c k).natDegree := by
      simp only [cC]; rw [natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective, ← CPolynomial.natDegree_toPoly]
    have hddeg : dC.natDegree = r.d.natDegree := by
      simp only [dC]; rw [natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective, ← CPolynomial.natDegree_toPoly]
    rw [hcdeg, hddeg] at hdq
    obtain ⟨ε, hε⟩ : ∃ ε : FF inp.C.atInf →+* LaurentSeries (Kμ (infWOf (infData inp.C)).μ),
        IsExpansion inp.C.atInf (infWOf (infData inp.C)) (RingEquiv.refl _) ε := by
      obtain ⟨-, ε, hε, -⟩ := fibre_place (biInf inp.C) (mcInf inp.C) sf.inf (fibreInfOf inp.C) sf.fibInf
        ⟨0, by simp [fibreInfOf]⟩
      exact ⟨ε, hε⟩
    obtain ⟨o, hord, hom⟩ := hmo ⟨k, hk, hck⟩ ε hε
    obtain ⟨k₀, hk₀, hk₀0, hmax0, hordv⟩ := ord_phi_vec hε pc hT hT0 hgcd hWe (by omega) r.c ⟨k, hk, hck⟩
    have hordb : (ε (phiInf inp.C (vecL (powB inp.C.n) inp.C r.c / algebraMap (Polynomial ℚ) (FF inp.C)
        (tp r.d)))).orderTop = ((-((inp.C.n * (lget r.c k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) +
          inp.C.n * r.d.natDegree : ℤ) : WithTop ℤ) := by
      rw [map_div₀, map_div₀, vecL_powB, div_eq_mul_inv, HahnSeries.orderTop_mul, hordv, ← zpow_neg_one,
        orderTop_zpow (ord_phi_poly hε pc _ hrd), ← WithTop.coe_add, hWe, ← CPolynomial.natDegree_toPoly]
      congr 1; ring
    have hord' : (ε (phiInf inp.C (vecL (powB inp.C.n) inp.C r.c / algebraMap (Polynomial ℚ) (FF inp.C)
        (tp r.d)))).orderTop = o := hord
    rw [hordb, WithTop.coe_inj] at hord'
    have hord := hord' 
    have h1 := hmax0 k hk hck
    zify at h1
    rw [← hord] at hom
    have : ((q k).natDegree : ℤ) = (lget r.c k).natDegree - r.d.natDegree + 1 := by omega
    rw [this]; push_cast at hom; nlinarith
  -- assemble
  have hN : (gcertOf inp).lc.N = mid inp.C.n := by rw [hlc]; rfl
  have hdj : ∀ j < inp.C.n, (gcertOf inp).lc.d.getD j 0 = (m - T.natDegree * j) / inp.C.n := by
    intro j hj; rw [hlc]
    simp only [lcOf, lcExps, List.getD_cons_zero, getD_map_range _ _ hj, lcDeg, hT]
  have hcoef : ∀ j < inp.C.n, (∑ i ∈ Finset.range ((gcertOf inp).lc.d.getD j 0 + 1).toNat,
      algebraMap Ck L ((q j).coeff i) * G.x ^ i) =
      aeval G.x (q j) - if j = 0 ∧ (gcertOf inp).lc.d.getD 0 0 < 0 then algebraMap Ck L ((q 0).coeff 0) else 0 := by
    intro j hj
    by_cases hlt : (q j).natDegree < ((gcertOf inp).lc.d.getD j 0 + 1).toNat
    · rw [aeval_eq_sum_range' hlt]
      have : ¬ (j = 0 ∧ (gcertOf inp).lc.d.getD 0 0 < 0) := by
        rintro ⟨rfl, hneg⟩; omega
      rw [if_neg this, sub_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    · by_cases hq0 : q j = 0
      · rw [hq0]
        simp only [Polynomial.coeff_zero, map_zero, zero_mul, Finset.sum_const_zero]
        split_ifs with hc
        · rw [hc.1] at hq0; rw [hq0]; simp
        · simp
      have hcond : ¬ (1 ≤ j ∨ 1 ≤ (q j).natDegree) := by
        intro hc
        have h1 := hdeg j hj hq0 hc
        have h2 : ((q j).natDegree : ℤ) ≤ (m - T.natDegree * j) / inp.C.n := by
          rw [Int.le_ediv_iff_mul_le (by omega)]; linarith
        rw [hdj j hj] at hlt
        omega
      push Not at hcond
      obtain ⟨hj0, hdeg0⟩ := hcond
      have hj0' : j = 0 := by omega
      subst hj0'
      have hd0 : (gcertOf inp).lc.d.getD 0 0 < 0 := by omega
      rw [if_pos ⟨rfl, hd0⟩, Polynomial.eq_C_of_natDegree_eq_zero (by omega : (q 0).natDegree = 0), aeval_C,
        Polynomial.coeff_C_zero, sub_self]
      rw [show ((gcertOf inp).lc.d.getD 0 0 + 1).toNat = 0 by omega, Finset.sum_range_zero]
  refine ⟨if (gcertOf inp).lc.d.getD 0 0 < 0 then (q 0).coeff 0 else 0,
    fun ji => (q ji.1).coeff ji.2, ?_⟩
  rw [gIdx, List.map_flatMap, list_sum_flatMap_range]
  have hrow : ∀ j ∈ Finset.range inp.C.n, (((List.range ((gcertOf inp).lc.d.getD j 0 + 1).toNat).map
      fun i => (j, i)).map fun ji => algebraMap Ck L ((q ji.1).coeff ji.2) *
        G.eVal (gcertOf inp).B (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc ji)).sum =
      (aeval G.x (q j) - if j = 0 ∧ (gcertOf inp).lc.d.getD 0 0 < 0 then
        algebraMap Ck L ((q 0).coeff 0) else 0) * G.y ^ j := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    rw [← hcoef j hj, List.map_map, GC.list_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp]
    have he := G.eVal_wElt_mid (fibreInfOf inp.C) _ hN j i hj
    rw [show (gcertOf inp).B = powB inp.C.n from rfl, show (gcertOf inp).s = ⟨[], fibreInfOf inp.C⟩ from rfl]
    erw [he]
    ring
  have hfinal : w = ∑ k ∈ Finset.range inp.C.n, aeval G.x (q k) * G.y ^ k := by
    rw [hW]
    exact Finset.sum_congr rfl fun k hk => by rw [hq k (Finset.mem_range.1 hk), G.ψ_algebraMap]
  rw [Finset.sum_congr rfl hrow, hfinal]
  have h0mem : 0 ∈ Finset.range inp.C.n := Finset.mem_range.2 (by omega)
  have hite : (∑ j ∈ Finset.range inp.C.n, (if j = 0 ∧ (gcertOf inp).lc.d.getD 0 0 < 0 then
      algebraMap Ck L ((q 0).coeff 0) else 0) * G.y ^ j) =
      if (gcertOf inp).lc.d.getD 0 0 < 0 then algebraMap Ck L ((q 0).coeff 0) else 0 := by
    rw [Finset.sum_eq_single_of_mem 0 h0mem (fun j _ hj => by rw [if_neg (fun h => hj h.1), zero_mul])]
    simp
  rw [Finset.sum_congr rfl (fun j _ => sub_mul _ _ _), Finset.sum_sub_distrib, hite]
  split_ifs <;> simp
end Bound

/-! ### M1-S24 -/

section S24

open Risch.GC Risch.GCInt Risch.G5 CompPoly

local notation "tp" => CPolynomial.toPoly

lemma vy_upper {inp' : GInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (G : GReal inp' Ck L) (u : List PQ) :
    G.vy (0 :: u.drop 1) = G.vy u - G.vx (u.getD 0 0) := by
  cases u with
  | nil => simp [GReal.vy, GReal.vx, lget]
  | cons a t =>
    simp only [List.drop_succ_cons, List.drop_zero, GReal.vy, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero]
    simp [lget, GReal.vx]

/-- **The source:** the run's `BElt` is the `y^{≥1}` part of `g`. -/
lemma eVal_gOf {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hv : inp.C.low.length = inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (G : GReal (gin inp) Ck L) :
    G.eVal (powB inp.C.n) (gOf inp) = G.vy inp.num / G.vx inp.den - G.vx (inp.num.getD 0 0) / G.vx inp.den := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  have hlen : (yreduce inp.C.n inp.C.low (upper inp).num).length = inp.C.n := by simp [yreduce]
  have h1 : (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low (upper inp).num) j) *
      G.bL (powB (gin inp).C.n) j) = G.vy (yreduce inp.C.n inp.C.low (upper inp).num) := by
    rw [GReal.vy, hlen]
    exact Finset.sum_congr rfl fun j hj => by rw [G.bL_powB j (Finset.mem_range.1 hj)]
  show (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low (upper inp).num) j) *
      G.bL (powB (gin inp).C.n) j) / G.vx inp.den = _
  rw [h1, ← G.toFF_yval, show yval (gin inp).C (yreduce inp.C.n inp.C.low (upper inp).num) =
      yval (gin inp).C (upper inp).num from yval_yreduce (C := (gin inp).C) hv _, G.toFF_yval, upper,
    vy_upper, sub_div]

lemma low_length_of_superM1 {C : Curve} (h : superM1 C = true) : C.low.length = C.n := by
  obtain ⟨T, hT, -⟩ := squarefree_of_superM1 h
  obtain ⟨hV, -, -⟩ := superF_valid hT
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV
  exact hV.2

/-- **M1-S24 (the residue-free branch decides, in every realization;** review H-1: GI's
`lin_sol_deriv` and `checkLinG_incons_sound` assume `checkCurveG`, whose `checkMax` the closed-form
bases do not pass, so the branch's soundness is restated here through M1-S16/S17). On `S₁⁰` the
run's linear system has a solution iff the `y^{≥1}` part is a derivative in `L`. Residue-freeness
is not used: this form, with `superM1` and `den ≠ 0` only, serves M1g-b. -/
theorem linOf_iff₀ {inp : AlgInput} (hsup : superM1 inp.C = true) (hd : inp.den ≠ 0) (Ck L : Type)
    [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hsup)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := R.toG hsup
  obtain ⟨hdw, hh, hlin⟩ := gcertOf_checks inp hsup hd
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow inp.C hsup)
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin inp).C) hh
  have hHL : G.eVal (gcertOf inp).B (gcertOf inp).g =
      (G.eVal (gcertOf inp).B (gcertOf inp).hw.h)′ + G.eVal (gcertOf inp).B (gcertOf inp).hw.r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal (gcertOf inp).B (gcertOf inp).g = R.gVal - g0Val R := by
    rw [show (gcertOf inp).B = powB inp.C.n from rfl, show (gcertOf inp).g = gOf inp from rfl,
      eVal_gOf (low_length_of_superM1 hsup) G, AlgReal.gVal, g0Val]
    rfl
  have hδ : tp (piPow (((gcertOf inp).s.fins).map (·.π)) (gcertOf inp).lc.dexp) ≠ 0 := by
    rw [show (gcertOf inp).s.fins = [] from rfl]
    simp [piPow, CPolynomial.toPoly_one]
  have hlinOf : linOf inp.C.n (gcertOf inp) = (gcertOf inp).lin := rfl
  constructor
  · rintro ⟨cs, hcs⟩
    have hsol := G.lin_sol_deriv_of (gcertOf inp) hδ hh cs (hlinOf ▸ hcs) hlin
    refine ⟨G.eVal (gcertOf inp).B (gcertOf inp).hw.h + ((cs.zip (gIdx (gin inp).C.n (gcertOf inp).lc)).map
      fun cj => algebraMap ℚ L cj.1 * G.eVal (gcertOf inp).B
        (wElt (gin inp).C.n (gcertOf inp).s (gcertOf inp).lc cj.2)).sum, ?_⟩
    rw [map_add, hsol, ← hHL, hsrc]
  · rintro ⟨v, hv⟩
    rcases hl : linOf inp.C.n (gcertOf inp) with cs | lam
    · exact ⟨cs, rfl⟩
    · exfalso
      have hw : (v - G.eVal (gcertOf inp).B (gcertOf inp).hw.h)′ = G.eVal (gcertOf inp).B (gcertOf inp).hw.r := by
        rw [map_sub, show v′ = R.gVal - g0Val R from hv, ← hsrc, hHL]; ring
      obtain ⟨a, cs, hwcs⟩ := bound_gcertOf hsup hd G _ hw
      have hinc := checkLinG_incons_sound_of G (gcertOf inp) hmax hδ hdw hh lam (hlinOf ▸ hl) hlin cs
      apply hinc
      have hwcs' : v - G.eVal (gcertOf inp).B (gcertOf inp).hw.h = algebraMap Ck L a +
          ((gIdx (gin inp).C.n (gcertOf inp).lc).map fun ji => algebraMap Ck L (cs ji) *
            G.eVal (gcertOf inp).B (wElt (gin inp).C.n (gcertOf inp).s (gcertOf inp).lc ji)).sum := hwcs
      rw [← hw, hwcs', map_add, G.const, zero_add]

/-- **M1-S24 (the residue-free branch decides, in every realization;** review H-1: GI's
`lin_sol_deriv` and `checkLinG_incons_sound` assume `checkCurveG`, whose `checkMax` the closed-form
bases do not pass, so the branch's soundness is restated here through M1-S16/S17). On `S₁⁰` the
run's linear system has a solution iff the `y^{≥1}` part is a derivative in `L`. -/
theorem linOf_iff {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R :=
  linOf_iff₀ hS.1 hS.2.1 Ck L R

end S24

end Risch.AlgC.M1
