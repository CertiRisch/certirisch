import Risch.TB.ExpVecsComplete

/-!
# ADR 0051 S2b-P1, part P3: at a good point, `decEntry` holds

A point is good for `bs ++ [κ]` when every value is defined and nonzero, and every multiplicative
relation `|q_κ|^N = Π |q_j|^{m_j}` among the values (`N > 0`) lifts to `κ^{2N} = (Π b_j^{m_j})²` in
`FQ k`. At such a point `decEntry` holds: either `κ`'s exponent vector is outside the span of the
others (`outSpanAt`), or `spanQS` returns coefficients `r`, which scaled by `N = denL r` give such a
relation among the values (the vectors are the values' exponents over a coprime base), so the
relation holds in `FQ k` and `relAt`'s exact check accepts it.
-/

namespace Risch.TB.FQOps

open Risch Risch.FF Risch.S2

/-! ### The exponent vectors' coefficients -/

/-- A level-`0` element `Σ_t c_t x^t` over `ℚ` is zero only if every `c_t` is. -/
theorem coeffs_eq_zero_of_sum {n : ℕ} (c : Fin n → ℚ)
    (h : ∑ t : Fin n, LvlK.cst 0 (c t) * LvlK.x 0 ^ (t : ℕ) = (0 : LvlK ℚ 0)) : c = 0 := by
  let φ : LvlK ℚ 0 →+* RatFunc ℚ := Frac.toRFHom (K := ℚ)
  have hC : ∀ a : ℚ, φ (LvlK.cst 0 a) = RatFunc.C a := fun a => Frac.toRF_C a
  have hX : φ (LvlK.x 0) = RatFunc.X := Frac.toRF_X
  have h1 := congrArg φ h
  rw [map_sum, map_zero] at h1
  have h2 : (∑ t : Fin n, φ (LvlK.cst 0 (c t) * LvlK.x 0 ^ (t : ℕ))) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∑ t : Fin n, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hC, hX]
  rw [h2, ← map_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h1
  have h3 := RatFunc.algebraMap_injective ℚ h1
  funext s
  have h4 := congrArg (fun p : Polynomial ℚ => p.coeff s) h3
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h4
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h).symm)])
    (by simp)] at h4
  simpa using h4


/-! ### Helpers: `denL`, and products over zipped lists -/

theorem den_dvd_denL {m : ℕ} (r : Fin m → ℚ) (j : Fin m) : (r j).den ∣ denL r := by
  unfold denL
  have : ∀ (l : List (Fin m)), j ∈ l →
      (r j).den ∣ l.foldr (fun j acc => Nat.lcm (r j).den acc) 1 := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact Nat.dvd_lcm_left _ _
      · exact (ih hl).trans (Nat.dvd_lcm_right _ _)
  exact this _ (List.mem_finRange j)

theorem denL_pos {m : ℕ} (r : Fin m → ℚ) : 0 < denL r := by
  unfold denL
  induction (List.finRange m) with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_pos (r a).den_pos ih

/-- `N · r` is an integer when `r`'s denominator divides `N`. -/
theorem num_cast_of_den_dvd {q : ℚ} {N : ℕ} (h : q.den ∣ N) : (((N : ℚ) * q).num : ℚ) = N * q := by
  obtain ⟨c, hc⟩ := h
  have : (N : ℚ) * q = ((c * q.num : ℤ) : ℚ) := by
    rw [hc]; push_cast
    rw [mul_comm (q.den : ℚ) c, mul_assoc, Rat.den_mul_eq_num]
  rw [this, Rat.num_intCast]

/-- A `foldr` over a zipped list is a product over `Fin`. -/
theorem foldr_zip_eq_prod {α β M : Type*} [CommMonoid M] (f : α → β → M) :
    ∀ (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length),
      (l₁.zip l₂).foldr (fun ab acc => f ab.1 ab.2 * acc) 1 =
        ∏ j : Fin l₁.length, f l₁[j] l₂[j.cast h]
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.zip_cons_cons, List.foldr_cons, List.length_cons]
    rw [Fin.prod_univ_succ, foldr_zip_eq_prod f l₁ l₂ (by simpa using h)]
    rfl


theorem zpow_finsum {n : ℕ} (a : ℚ) (ha : a ≠ 0) (f : Fin n → ℤ) :
    a ^ (∑ j, f j) = ∏ j, a ^ f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add₀ ha, ih]

/-! ### Span coefficients give a relation among the values -/

/-- The exponent vector of `q` over a base, as `expVecs` builds it. -/
def expVec {ps : List ℕ} (E : ℚ → Fin ps.length → ℤ) (q : ℚ) : LvlK ℚ 0 :=
  ∑ t : Fin ps.length, LvlK.cst 0 ((E q t : ℤ) : ℚ) * LvlK.x 0 ^ (t : ℕ)

theorem cst_eq_cast (a : ℚ) : LvlK.cst 0 a = (a : LvlK ℚ 0) := by
  rw [← map_ratCast (LvlK.cst (K := ℚ) 0) a, Rat.cast_id]

/-- **The values' relation from a span (core).** Over a base of numbers `> 1`, if `κ`'s exponent
vector is `Σ rⱼ` times the others', then with `N = denL r`, `|q_κ|^N = Π |qⱼ|^{N·rⱼ}`. -/
theorem rel_of_span_core {n : ℕ} {ps : List ℕ} (hgt : ∀ p ∈ ps, 1 < p) (E : ℚ → Fin ps.length → ℤ)
    (q : Fin n → ℚ) (qκ : ℚ) (hq : ∀ j, |q j| = ∏ t, ((ps.get t : ℕ) : ℚ) ^ E (q j) t)
    (hqκ : |qκ| = ∏ t, ((ps.get t : ℕ) : ℚ) ^ E qκ t) (r : Fin n → ℚ)
    (hr : ∑ j, (r j : LvlK ℚ 0) * expVec E (q j) = expVec E qκ) :
    |qκ| ^ denL r = ∏ j, |q j| ^ ((((denL r : ℕ) : ℚ) * r j).num) := by
  set N := denL r
  set m : Fin n → ℤ := fun j => (((N : ℕ) : ℚ) * r j).num
  have hm : ∀ j, ((m j : ℤ) : ℚ) = (N : ℚ) * r j := fun j => num_cast_of_den_dvd (den_dvd_denL r j)
  -- coefficientwise: `N·E(q_κ) = Σ mⱼ·E(qⱼ)`
  have hco : ∀ t, (N : ℤ) * E qκ t = ∑ j, m j * E (q j) t := by
    have h0 := coeffs_eq_zero_of_sum (n := ps.length)
      (fun t => ((N : ℤ) : ℚ) * E qκ t - ∑ j, ((m j : ℤ) : ℚ) * E (q j) t) ?_
    · intro t
      have := congrFun h0 t
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this
    · simp only [cst_eq_cast]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [sub_eq_zero]
      have e1 : ∑ t : Fin ps.length, (N : LvlK ℚ 0) * ((E qκ t : ℤ) : LvlK ℚ 0) *
          LvlK.x 0 ^ (t : ℕ) = (N : LvlK ℚ 0) * expVec E qκ := by
        unfold expVec; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [cst_eq_cast]; push_cast; ring
      rw [e1, ← hr, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmL : ((m j : ℤ) : LvlK ℚ 0) = (N : LvlK ℚ 0) * ((r j : ℚ) : LvlK ℚ 0) := by
        have := congrArg (fun a : ℚ => (a : LvlK ℚ 0)) (hm j)
        push_cast at this; exact this
      unfold expVec
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [cst_eq_cast, hmL]; push_cast; ring
  -- the products
  have hpos : ∀ t : Fin ps.length, ((ps.get t : ℕ) : ℚ) ≠ 0 := fun t => by
    have := hgt _ (List.get_mem ps t); exact_mod_cast (by omega : ps.get t ≠ 0)
  rw [hqκ, ← Finset.prod_pow]
  simp only [← zpow_natCast, ← zpow_mul]
  have hc : ∀ t, ((ps.get t : ℕ) : ℚ) ^ (E qκ t * ((N : ℕ) : ℤ)) =
      ∏ j, (((ps.get t : ℕ) : ℚ) ^ E (q j) t) ^ m j := by
    intro t
    rw [mul_comm, hco t, zpow_finsum _ (hpos t)]
    exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
  rw [Finset.prod_congr rfl fun t _ => hc t, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_zpow, ← hq j]

end Risch.TB.FQOps
