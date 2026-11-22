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

end Coords

end Risch.AlgC.M1
