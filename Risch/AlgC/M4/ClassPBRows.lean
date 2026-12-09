import Risch.AlgC.M4.ClassPBCore
import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.ReducedTube

/-!
# ADR 0062 `classPB_iff`: `classPB`'s lists as polynomials

* `yreduce` is reduction mod `F` (`toPolyY_yreduce`);
* `fList`, `fxList`, `fyList` are `F`, `∂F/∂x`, `∂F/∂y`; shifting by `i` zeros multiplies by `yⁱ`;
* the rows of `smoothRows` are `(yⁱ·F_x) mod F`, `(yⁱ·F_y) mod F`.
-/

open Polynomial Risch.GC Risch.GC.K CompPoly

namespace Risch.AlgC.M4.PB

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem coeff_toPolyY_eq_zero {u : List (Poly K)} {m : ℕ} (h : u.length ≤ m) : (toPolyY u).coeff m = 0 := by
  rw [Risch.GC.K.coeff_toPolyY, Risch.GC.K.lget_eq_zero h, CPolynomial.toPoly_zero]

theorem degree_toPolyY_lt (u : List (Poly K)) : (toPolyY u).degree < u.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  exact coeff_toPolyY_eq_zero (by exact_mod_cast hm)

/-- One step of the fold keeps `toPolyY` mod `F`. -/
theorem dvd_fold (C : Curve K) (hv : C.low.length = C.n) :
    ∀ k (w : List (Poly K)), w.length = C.n + k →
      C.toPoly ∣ toPolyY w - toPolyY ((List.range k).foldl (fun w _ => Risch.GC.K.yrStep C.n C.low w) w) ∧
        ((List.range k).foldl (fun w _ => Risch.GC.K.yrStep C.n C.low w) w).length = C.n := by
  intro k
  induction k with
  | zero => intro w hw; simp [hw]
  | succ k ih =>
    intro w hw
    rw [Risch.GC.K.foldl_range_succ_const]
    obtain ⟨h1, h2⟩ := ih (Risch.GC.K.yrStep C.n C.low w) (by rw [Risch.GC.K.length_yrStep C hv w (by omega)]; omega)
    refine ⟨?_, h2⟩
    have hs := Risch.GC.K.toPolyY_yrStep C hv w (by omega)
    have : toPolyY w - toPolyY ((List.range k).foldl (fun w _ => Risch.GC.K.yrStep C.n C.low w) (Risch.GC.K.yrStep C.n C.low w)) =
        (toPolyY w - toPolyY (Risch.GC.K.yrStep C.n C.low w)) +
          (toPolyY (Risch.GC.K.yrStep C.n C.low w) -
            toPolyY ((List.range k).foldl (fun w _ => Risch.GC.K.yrStep C.n C.low w) (Risch.GC.K.yrStep C.n C.low w))) := by ring
    rw [this]
    refine dvd_add ?_ h1
    rw [hs, sub_sub_cancel]
    exact dvd_mul_left _ _

/-- **`yreduce` is reduction mod `F`.** -/
theorem toPolyY_yreduce (C : Curve K) (hv : C.low.length = C.n) (u : List (Poly K)) :
    toPolyY (yreduce C.n C.low u) = toPolyY u %ₘ C.toPoly := by
  have hm := Risch.GC.K.toPoly_monic C
  have hdeg : (toPolyY (yreduce C.n C.low u)).degree < C.toPoly.degree := by
    rw [degree_eq_natDegree hm.ne_zero, Risch.GC.K.natDegree_curve C hv]
    refine (degree_toPolyY_lt _).trans_le ?_
    simp [yreduce]
  rw [← (modByMonic_eq_self_iff hm).2 hdeg]
  refine modByMonic_eq_of_dvd_sub hm ?_
  rw [Risch.GC.K.yreduce_eq]
  by_cases hu : u.length ≤ C.n
  · rw [show u.length - C.n = 0 by omega, List.range_zero, List.foldl_nil, Risch.GC.K.toPolyY_trunc C.n u hu, sub_self]
    exact dvd_zero _
  · obtain ⟨h1, h2⟩ := dvd_fold C hv (u.length - C.n) u (by omega)
    rw [Risch.GC.K.toPolyY_trunc C.n _ h2.le, ← neg_sub, dvd_neg]
    exact h1

section Q

theorem toPolyY_shift (i : ℕ) (u : List PQ) :
    Risch.GC.K.toPolyY (List.replicate i 0 ++ u) = X ^ i * Risch.GC.K.toPolyY u := by
  ext1 m
  rw [Risch.GC.K.coeff_toPolyY, coeff_X_pow_mul', Risch.GC.K.coeff_toPolyY]
  simp only [lget, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_right (by simpa using h), List.length_replicate]
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate]
    simp [show m < i by omega, CPolynomial.toPoly_zero]

theorem toPolyY_fList (C : Curve) (hv : C.low.length = C.n) : Risch.GC.K.toPolyY (fList C) = C.toPoly := by
  ext1 m
  rw [Risch.GC.K.coeff_toPolyY, Risch.GC.K.coeff_toPoly_curve C hv, fList]
  simp only [lget, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy m C.n with h | rfl | h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h, h.ne, lget]
  · rw [List.getElem?_append_right (by simp)]
    simp [CPolynomial.toPoly_one]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [h.ne', List.getElem?_eq_none (show C.low.length ≤ m by omega), CPolynomial.toPoly_zero]

theorem toPolyY_fxList (C : Curve) (hv : C.low.length = C.n) :
    Risch.GC.K.toPolyY (fxList C) = dXL C.toPoly := by
  ext1 m
  rw [coeff_dXL', ← toPolyY_fList C hv, Risch.GC.K.coeff_toPolyY, Risch.GC.K.coeff_toPolyY, fxList]
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (fList C)[m]? with _ | a
  · simp [CPolynomial.toPoly_zero]
  · simp [CPolynomial.derivative_toPoly]

theorem toPolyY_fyList (C : Curve) (hv : C.low.length = C.n) :
    Risch.GC.K.toPolyY (fyList C) = derivative C.toPoly := by
  ext1 m
  rw [coeff_derivative, ← toPolyY_fList C hv, Risch.GC.K.coeff_toPolyY, Risch.GC.K.coeff_toPolyY, fyList]
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : m < C.n
  · rw [List.getElem?_range h]
    simp [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pC, lget, List.getD_eq_getElem?_getD]
    ring
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [fList]; omega)]
    simp [CPolynomial.toPoly_zero]

end Q

theorem getD_flatMap_pair {α : Type*} (g : ℕ → List α) (hg : ∀ i, (g i).length = 2) (d : α) :
    ∀ N k, k < 2 * N → ((List.range N).flatMap g).getD k d = (g (k / 2)).getD (k % 2) d := by
  have hlen : ∀ N, ((List.range N).flatMap g).length = 2 * N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hg]; ring
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    rw [List.range_succ, List.flatMap_append]
    by_cases hk' : k < 2 * N
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hk'), ih k hk']
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show k / 2 = N by omega, show k - 2 * N = k % 2 by omega]

section Q2

/-- The `k`-th row of `smoothRows`. -/
theorem smoothRows_getD (C : Curve) (k : ℕ) (hk : k < 2 * C.n) :
    (smoothRows C).getD k [] = yreduce C.n C.low (List.replicate (k / 2) 0 ++
      (if k % 2 = 0 then fxList C else fyList C)) := by
  rw [smoothRows, getD_flatMap_pair _ (fun i => rfl) [] C.n k hk]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem toPolyY_row (C : Curve) (hv : C.low.length = C.n) (k : ℕ) (hk : k < 2 * C.n) :
    Risch.GC.K.toPolyY ((smoothRows C).getD k []) =
      (X ^ (k / 2) * (if k % 2 = 0 then dXL C.toPoly else derivative C.toPoly)) %ₘ C.toPoly := by
  rw [smoothRows_getD C k hk, toPolyY_yreduce C hv, toPolyY_shift]
  split_ifs
  · rw [toPolyY_fxList C hv]
  · rw [toPolyY_fyList C hv]

theorem length_row (C : Curve) (k : ℕ) (hk : k < 2 * C.n) : ((smoothRows C).getD k []).length = C.n := by
  rw [smoothRows_getD C k hk]; simp [yreduce]

end Q2

end Risch.AlgC.M4.PB
