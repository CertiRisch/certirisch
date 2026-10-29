import Mathlib.RingTheory.Polynomial.RationalRoot
import Risch.Rational.HermiteReduce

/-!
# Rational roots of a polynomial over `ℚ` (task 8)

`rationalRoots R` lists the rational roots of `R ∈ ℚ[z]` with `R(0) ≠ 0`. By
the rational root theorem, every root is `±p/q` with `p ∣ N₀` and `q ∣ Nₙ`,
where `N₀`, `Nₙ` are the constant and leading coefficients of `L·R` and `L` is
the product of the coefficient denominators; the candidates are filtered by
evaluation.

* `mem_rationalRoots`: every element is a root (soundness).
* `mem_rationalRoots_of_eval_eq_zero`: every rational root is listed, if
  `R(0) ≠ 0` (completeness; via Mathlib's `num_dvd_of_is_root`,
  `den_dvd_of_is_root`).

**Performance note.** Divisors are enumerated by `divisorsList`, which tests
every `d ≤ n` (the definition behind `Nat.divisors`): time linear in the
coefficient size. Fine for the coefficients seen so far; if the task-11 corpus
has large ones, replace `divisorsList` by trial division up to `√n`, proving
the same membership lemma.
-/

namespace Risch.Poly

open CompPoly CPolynomial

/-- The positive divisors of `n` (empty for `n = 0`), as a list. Interface for
divisor enumeration; see the performance note in the module docstring. -/
def divisorsList (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => d != 0 && n % d == 0

lemma mem_divisorsList {n d : ℕ} : d ∈ divisorsList n ↔ d ∈ Nat.divisors n := by
  rw [Nat.mem_divisors, divisorsList, List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨hlt, hd, hmod⟩
    refine ⟨Nat.dvd_of_mod_eq_zero hmod, ?_⟩
    rintro rfl
    omega
  · rintro ⟨hdvd, hn⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd),
      fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd)), Nat.mod_eq_zero_of_dvd hdvd⟩

/-- The product of the denominators of the coefficients of `R`. -/
def denProd (R : Poly ℚ) : ℕ :=
  ((List.range (R.natDegree + 1)).map fun i => (R.coeff i).den).prod

/-- Candidates `±p/q`, `p ∣ N₀`, `q ∣ Nₙ`, from the constant and leading
coefficients of `L·R`. -/
def rootCandidates (R : Poly ℚ) : List ℚ :=
  let L : ℚ := denProd R
  let N₀ := ((L * R.coeff 0).num).natAbs
  let Nₙ := ((L * R.leadingCoeff).num).natAbs
  (divisorsList N₀).flatMap fun (p : ℕ) => (divisorsList Nₙ).flatMap fun (q : ℕ) =>
    [(p : ℚ) / q, -(p : ℚ) / q]

/-- The rational roots of `R` (complete when `R(0) ≠ 0`). -/
def rationalRoots (R : Poly ℚ) : List ℚ :=
  ((rootCandidates R).filter fun r => R.eval r == 0).dedup

/-- Soundness: every listed number is a root. -/
lemma mem_rationalRoots {R : Poly ℚ} {r : ℚ} (h : r ∈ rationalRoots R) :
    (toPoly R).eval r = 0 := by
  rw [rationalRoots, List.mem_dedup, List.mem_filter, beq_iff_eq, eval_toPoly] at h
  exact h.2

/-! ## Completeness -/

lemma den_dvd_denProd (R : Poly ℚ) (i : ℕ) : (R.coeff i).den ∣ denProd R := by
  by_cases hi : i ≤ R.natDegree
  · exact List.dvd_prod (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  · rw [coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← natDegree_toPoly]; omega)]
    simp

/-- `L·c` is an integer when `c.den ∣ L`. -/
lemma mul_isInt {L : ℕ} {c : ℚ} (h : c.den ∣ L) : ((L : ℚ) * c) = (((L : ℚ) * c).num : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  have : ((c.den * k : ℕ) : ℚ) * c = ((k * c.num : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  rw [this, Rat.num_intCast]

/-- Completeness: if `R(0) ≠ 0`, every rational root of `R` is listed. -/
theorem mem_rationalRoots_of_eval_eq_zero {R : Poly ℚ} (h0 : (toPoly R).eval 0 ≠ 0) {r : ℚ}
    (hr : (toPoly R).eval r = 0) : r ∈ rationalRoots R := by
  have hR : toPoly R ≠ 0 := fun h => h0 (by rw [h, Polynomial.eval_zero])
  set L := denProd R
  have hL : (L : ℚ) ≠ 0 := by
    have : L ≠ 0 := List.prod_ne_zero (by simp [Rat.den_ne_zero])
    exact_mod_cast this
  -- an integer polynomial `P` with `P = L·R`
  set Q := Polynomial.C (L : ℚ) * toPoly R
  have hQ : Q ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨((L : ℚ) * (R.coeff n)).num, ?_⟩
    rw [Polynomial.coeff_C_mul, eq_intCast, ← mul_isInt (den_dvd_denProd R n), coeff_toPoly]
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.mp hQ
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hroot : Polynomial.aeval r P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hP, Polynomial.eval_mul,
      Polynomial.eval_C, hr, MulZeroClass.mul_zero]
  have hcoeff : ∀ n, (P.coeff n : ℚ) = (L : ℚ) * R.coeff n := by
    intro n
    have := congrArg (fun p => p.coeff n) hP
    simp only [Polynomial.coeff_map, eq_intCast, Q, Polynomial.coeff_C_mul] at this
    rw [this, coeff_toPoly]
  have hlead : (P.leadingCoeff : ℚ) = (L : ℚ) * R.leadingCoeff := by
    rw [← eq_intCast (Int.castRingHom ℚ), ← Polynomial.leadingCoeff_map_of_injective hinj, hP,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_toPoly]
  -- the rational root theorem
  have hnum := num_dvd_of_is_root (A := ℤ) hroot
  have hden := den_dvd_of_is_root (A := ℤ) hroot
  have hP0 : P.coeff 0 = ((L : ℚ) * R.coeff 0).num := by
    have := hcoeff 0
    rw [mul_isInt (den_dvd_denProd R 0)] at this
    exact_mod_cast this
  have hPn : P.leadingCoeff = ((L : ℚ) * R.leadingCoeff).num := by
    have hl : R.leadingCoeff = R.coeff R.natDegree := by
      rw [leadingCoeff_toPoly, coeff_toPoly, natDegree_toPoly]; rfl
    rw [hl] at hlead ⊢
    rw [mul_isInt (den_dvd_denProd R _)] at hlead
    exact_mod_cast hlead
  have hc0 : R.coeff 0 ≠ 0 := by
    rwa [coeff_toPoly, Polynomial.coeff_zero_eq_eval_zero]
  have hcn : R.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hR
  set num := IsFractionRing.num ℤ r
  set den := (IsFractionRing.den ℤ r : ℤ)
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ r).2
  have hrnd : r = (num : ℚ) / (den : ℚ) := by
    conv_lhs => rw [← IsFractionRing.mk'_num_den ℤ r]
    rw [IsFractionRing.mk'_eq_div]
    rfl
  have hN0 : ((L : ℚ) * R.coeff 0).num ≠ 0 := by
    rw [Rat.num_ne_zero]; exact _root_.mul_ne_zero hL hc0
  have hNn : ((L : ℚ) * R.leadingCoeff).num ≠ 0 := by
    rw [Rat.num_ne_zero]; exact _root_.mul_ne_zero hL hcn
  have hnum0 : num ≠ 0 := by
    intro h
    apply h0
    rw [hrnd, h, Int.cast_zero, zero_div] at hr
    exact hr
  -- `r` is among the candidates
  rw [rationalRoots, List.mem_dedup, List.mem_filter, beq_iff_eq, eval_toPoly]
  refine ⟨?_, hr⟩
  rw [rootCandidates, List.mem_flatMap]
  refine ⟨num.natAbs, mem_divisorsList.mpr (Nat.mem_divisors.mpr ⟨?_, ?_⟩), ?_⟩
  · rw [← hP0]; exact Int.natAbs_dvd_natAbs.mpr hnum
  · exact Int.natAbs_ne_zero.mpr hN0
  rw [List.mem_flatMap]
  refine ⟨den.natAbs, mem_divisorsList.mpr (Nat.mem_divisors.mpr ⟨?_, ?_⟩), ?_⟩
  · rw [← hPn]; exact Int.natAbs_dvd_natAbs.mpr hden
  · exact Int.natAbs_ne_zero.mpr hNn
  -- `r = ±|num|/|den|`
  have key : (num : ℚ) / den = (num.natAbs : ℚ) / den.natAbs ∨
      (num : ℚ) / den = -(num.natAbs : ℚ) / den.natAbs := by
    rcases Int.natAbs_eq num with hn | hn <;> rcases Int.natAbs_eq den with hd | hd
    · left; conv_lhs => rw [hn, hd]
      simp [Nat.cast_natAbs, Int.cast_abs]
    · right; conv_lhs => rw [hn, hd]
      simp [Nat.cast_natAbs, Int.cast_abs, div_neg, neg_div]
    · right; conv_lhs => rw [hn, hd]
      simp [Nat.cast_natAbs, Int.cast_abs, neg_div]
    · left; conv_lhs => rw [hn, hd]
      simp [Nat.cast_natAbs, Int.cast_abs, neg_div_neg_eq]
  rw [hrnd]
  rcases key with h | h <;> rw [h] <;> simp

end Risch.Poly
