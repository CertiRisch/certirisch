import Mathlib.RingTheory.Polynomial.RationalRoot
import Risch.Rational.HermiteReduce

/-!
# Rational roots of a polynomial over `ℚ` (task 8)

`rationalRoots R` lists the rational roots of `R ∈ ℚ[z]` with `R(0) ≠ 0`. It
passes to the squarefree part `S = R / gcd(R, R′)` (same roots) and scales it
to a primitive integer polynomial `c·S` (`contentScale`). By the rational root
theorem every root is `±p/q` with `p ∣ N₀` and `q ∣ Nₙ`, the constant and
leading coefficients of `c·S`; the candidates are filtered by evaluation.

* `mem_rationalRoots`: every element is a root (soundness).
* `mem_rationalRoots_of_eval_eq_zero`: every rational root is listed, if
  `R(0) ≠ 0` (completeness; via Mathlib's `num_dvd_of_is_root`,
  `den_dvd_of_is_root`).

**Performance note.** Divisors are enumerated by `divisorsList`, trial division
up to `√n`: `O(√N₀ + √Nₙ)` divisions, memory proportional to the number of
divisors. This is still exponential in the bit size of the coefficients of
the primitive squarefree part, so very large resultant coefficients remain
out of reach (measured in `Test/Integrate.lean`).
-/

namespace Risch.Poly

open CompPoly CPolynomial

/-- Trial division: for each `j ≤ k` dividing `n`, add `j` and `n / j` to
`acc`. Tail-recursive. -/
def divisorsAux (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc =>
    divisorsAux n k (if n % (k + 1) = 0 then (k + 1) :: n / (k + 1) :: acc else acc)

/-- The positive divisors of `n` (empty for `n = 0`), by trial division up to
`√n`: `O(√n)` time, memory proportional to the number of divisors. Interface
for divisor enumeration; `mem_divisorsList` relates it to `Nat.divisors`. -/
def divisorsList (n : ℕ) : List ℕ :=
  if n = 0 then [] else divisorsAux n (Nat.sqrt n) []

lemma mem_divisorsAux {n d : ℕ} : ∀ (k : ℕ) (acc : List ℕ), d ∈ divisorsAux n k acc ↔
    d ∈ acc ∨ ∃ j, 1 ≤ j ∧ j ≤ k ∧ j ∣ n ∧ (d = j ∨ d = n / j) := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp only [divisorsAux]
    constructor
    · exact Or.inl
    · rintro (h | ⟨j, h1, h2, -⟩)
      · exact h
      · omega
  | succ k ih =>
    intro acc
    rw [divisorsAux, ih]
    by_cases h : n % (k + 1) = 0
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | rfl | hacc) | ⟨j, h1, h2, hj, hd⟩)
        · exact Or.inr ⟨k + 1, by omega, le_rfl, Nat.dvd_of_mod_eq_zero h, Or.inl rfl⟩
        · exact Or.inr ⟨k + 1, by omega, le_rfl, Nat.dvd_of_mod_eq_zero h, Or.inr rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨j, h1, by omega, hj, hd⟩
      · rintro (hacc | ⟨j, h1, h2, hj, hd⟩)
        · exact Or.inl (Or.inr (Or.inr hacc))
        · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
          · exact Or.inr ⟨j, h1, by omega, hj, hd⟩
          · have : j = k + 1 := by omega
            subst this
            rcases hd with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
    · simp only [h, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨j, h1, h2, hj, hd⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j, h1, by omega, hj, hd⟩
      · rintro (hacc | ⟨j, h1, h2, hj, hd⟩)
        · exact Or.inl hacc
        · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
          · exact Or.inr ⟨j, h1, by omega, hj, hd⟩
          · have : j = k + 1 := by omega
            subst this
            exact absurd (Nat.mod_eq_zero_of_dvd hj) h

lemma mem_divisorsList {n d : ℕ} : d ∈ divisorsList n ↔ d ∈ Nat.divisors n := by
  rw [Nat.mem_divisors, divisorsList]
  by_cases hn : n = 0
  · simp [hn]
  simp only [hn, ↓reduceIte]
  rw [mem_divisorsAux]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨j, -, -, hj, rfl | rfl⟩
    · exact ⟨hj, hn⟩
    · exact ⟨Nat.div_dvd_of_dvd hj, hn⟩
  · rintro ⟨hdvd, -⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
    by_cases hd : d ≤ Nat.sqrt n
    · exact ⟨d, hd0, hd, hdvd, Or.inl rfl⟩
    · refine ⟨n / d, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd0, ?_,
        Nat.div_dvd_of_dvd hdvd, Or.inr (Nat.div_div_self hdvd hn).symm⟩
      have hmul : n / d * d = n := Nat.div_mul_cancel hdvd
      have hlt : n < (Nat.sqrt n + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
      by_contra hj
      push Not at hd hj
      nlinarith

/-- The product of the denominators of the coefficients of `R`. -/
def denProd (R : Poly ℚ) : ℕ :=
  ((List.range (R.natDegree + 1)).map fun i => (R.coeff i).den).prod

/-- Candidates `±p/q`, `p ∣ N₀`, `q ∣ Nₙ`, where `N₀`, `Nₙ` are the constant
and leading coefficients of `c·S`. -/
def candidatesOf (c : ℚ) (S : Poly ℚ) : List ℚ :=
  let N₀ := ((c * S.coeff 0).num).natAbs
  let Nₙ := ((c * S.leadingCoeff).num).natAbs
  (divisorsList N₀).flatMap fun (p : ℕ) => (divisorsList Nₙ).flatMap fun (q : ℕ) =>
    [(p : ℚ) / q, -(p : ℚ) / q]

/-- The squarefree part `R / gcd(R, R′)`: the same roots, smaller coefficients. -/
def sqfPart (R : Poly ℚ) : Poly ℚ := R / gcdMonic R (derivative R)

/-- `c` with `c·S` a primitive integer polynomial: `L / g`, with `L` the
product of the denominators and `g` the gcd of the coefficients of `L·S`. -/
def contentScale (S : Poly ℚ) : ℚ :=
  let L : ℚ := denProd S
  let g := ((List.range (S.natDegree + 1)).map fun i => (L * S.coeff i).num.natAbs).foldl
    Nat.gcd 0
  L / g

/-- Candidates from the primitive part of the squarefree part of `R`. -/
def rootCandidates (R : Poly ℚ) : List ℚ :=
  candidatesOf (contentScale (sqfPart R)) (sqfPart R)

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

/-- The rational root theorem for `S`, scaled by any `c ≠ 0` making `c·S`
integral: every rational root is among `candidatesOf c S`, if `S(0) ≠ 0`. -/
theorem mem_candidatesOf {R : Poly ℚ} {c : ℚ} (hL : c ≠ 0)
    (hint : ∀ n, c * R.coeff n = ((c * R.coeff n).num : ℚ)) (h0 : (toPoly R).eval 0 ≠ 0)
    {r : ℚ} (hr : (toPoly R).eval r = 0) : r ∈ candidatesOf c R := by
  have hR : toPoly R ≠ 0 := fun h => h0 (by rw [h, Polynomial.eval_zero])
  -- an integer polynomial `P` with `P = L·R`
  set Q := Polynomial.C c * toPoly R
  have hQ : Q ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨(c * (R.coeff n)).num, ?_⟩
    rw [Polynomial.coeff_C_mul, eq_intCast, ← coeff_toPoly, ← hint n]
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.mp hQ
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hroot : Polynomial.aeval r P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hP, Polynomial.eval_mul,
      Polynomial.eval_C, hr, MulZeroClass.mul_zero]
  have hcoeff : ∀ n, (P.coeff n : ℚ) = c * R.coeff n := by
    intro n
    have := congrArg (fun p => p.coeff n) hP
    simp only [Polynomial.coeff_map, eq_intCast, Q, Polynomial.coeff_C_mul] at this
    rw [this, coeff_toPoly]
  have hlead : (P.leadingCoeff : ℚ) = c * R.leadingCoeff := by
    rw [← eq_intCast (Int.castRingHom ℚ), ← Polynomial.leadingCoeff_map_of_injective hinj, hP,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_toPoly]
  -- the rational root theorem
  have hnum := num_dvd_of_is_root (A := ℤ) hroot
  have hden := den_dvd_of_is_root (A := ℤ) hroot
  have hP0 : P.coeff 0 = (c * R.coeff 0).num := by
    have := hcoeff 0
    rw [hint 0] at this
    exact_mod_cast this
  have hPn : P.leadingCoeff = (c * R.leadingCoeff).num := by
    have hl : R.leadingCoeff = R.coeff R.natDegree := by
      rw [leadingCoeff_toPoly, coeff_toPoly, natDegree_toPoly]; rfl
    rw [hl] at hlead ⊢
    rw [hint _] at hlead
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
  have hN0 : (c * R.coeff 0).num ≠ 0 := by
    rw [Rat.num_ne_zero]; exact _root_.mul_ne_zero hL hc0
  have hNn : (c * R.leadingCoeff).num ≠ 0 := by
    rw [Rat.num_ne_zero]; exact _root_.mul_ne_zero hL hcn
  have hnum0 : num ≠ 0 := by
    intro h
    apply h0
    rw [hrnd, h, Int.cast_zero, zero_div] at hr
    exact hr
  -- `r` is among the candidates
  rw [candidatesOf, List.mem_flatMap]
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

/-! ## Content and squarefree part -/

lemma foldl_gcd_dvd : ∀ (l : List ℕ) (a : ℕ),
    l.foldl Nat.gcd a ∣ a ∧ ∀ x ∈ l, l.foldl Nat.gcd a ∣ x := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (Nat.gcd a x)
    refine ⟨h1.trans (Nat.gcd_dvd_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.trans (Nat.gcd_dvd_right _ _)
    · exact h2 y hy

/-- `contentScale S · S` has integer coefficients. -/
lemma contentScale_isInt (S : Poly ℚ) (n : ℕ) :
    contentScale S * S.coeff n = ((contentScale S * S.coeff n).num : ℚ) := by
  suffices h : ∃ k : ℤ, contentScale S * S.coeff n = k by
    obtain ⟨k, hk⟩ := h
    rw [hk, Rat.num_intCast]
  set L := denProd S
  set g := ((List.range (S.natDegree + 1)).map fun i => ((L : ℚ) * S.coeff i).num.natAbs).foldl
    Nat.gcd 0
  have hc : contentScale S = (L : ℚ) / g := rfl
  by_cases hg : g = 0
  · exact ⟨0, by rw [hc, hg, Nat.cast_zero, div_zero, MulZeroClass.zero_mul, Int.cast_zero]⟩
  set m := ((L : ℚ) * S.coeff n).num
  have hm : (L : ℚ) * S.coeff n = m := mul_isInt (den_dvd_denProd S n)
  have hgm : (g : ℤ) ∣ m := by
    by_cases hn : n ≤ S.natDegree
    · exact Int.natCast_dvd.mpr ((foldl_gcd_dvd _ 0).2 _
        (List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩))
    · have : S.coeff n = 0 := by
        rw [coeff_toPoly]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← natDegree_toPoly]; omega)
      simp [m, this]
  refine ⟨m / g, ?_⟩
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  rw [Int.cast_div hgm (by exact_mod_cast hg'), hc, div_mul_eq_mul_div, hm]
  push_cast
  rfl

lemma contentScale_ne_zero {S : Poly ℚ} (hS : toPoly S ≠ 0) : contentScale S ≠ 0 := by
  set L := denProd S
  have hL : (L : ℚ) ≠ 0 := by
    have : L ≠ 0 := List.prod_ne_zero (by simp [Rat.den_ne_zero])
    exact_mod_cast this
  set g := ((List.range (S.natDegree + 1)).map fun i => ((L : ℚ) * S.coeff i).num.natAbs).foldl
    Nat.gcd 0
  have hlead : S.coeff S.natDegree ≠ 0 := by
    rw [coeff_toPoly, natDegree_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.mpr hS
  have hx : ((L : ℚ) * S.coeff S.natDegree).num.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero, Rat.num_ne_zero]
    exact _root_.mul_ne_zero hL hlead
  have hg : g ≠ 0 := by
    intro h0
    have : g ∣ ((L : ℚ) * S.coeff S.natDegree).num.natAbs := (foldl_gcd_dvd _ 0).2 _
      (List.mem_map.mpr ⟨S.natDegree, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
    rw [h0] at this
    exact hx (Nat.eq_zero_of_zero_dvd this)
  show (L : ℚ) / g ≠ 0
  exact div_ne_zero hL (by exact_mod_cast hg)

/-- `R = sqfPart R · gcd(R, R′)`. -/
lemma sqfPart_mul (R : Poly ℚ) (hR : toPoly R ≠ 0) :
    toPoly (sqfPart R) * toPoly (gcdMonic R (derivative R)) = toPoly R := by
  have hG : toPoly (gcdMonic R (derivative R)) ≠ 0 := by
    rw [gcdMonic_toPoly_eq_normalize_gcd, Ne, normalize_eq_zero]
    exact fun h => hR (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  rw [sqfPart, toPoly_div', mul_comm]
  exact EuclideanDomain.mul_div_cancel' hG (gcdMonic_dvd_left _ _)

/-- Every root of `R` is a root of its squarefree part (characteristic 0). -/
lemma eval_sqfPart_eq_zero {R : Poly ℚ} (hR : toPoly R ≠ 0) {a : ℚ}
    (ha : (toPoly R).eval a = 0) : (toPoly (sqfPart R)).eval a = 0 := by
  have hmul := sqfPart_mul R hR
  have hS : toPoly (sqfPart R) ≠ 0 := left_ne_zero_of_mul (hmul ▸ hR)
  have hk := (Polynomial.rootMultiplicity_pos hR).mpr ha
  have hdeg : (toPoly R).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at ha
    exact hR (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ha, map_zero])
  have hR' : Polynomial.derivative (toPoly R) ≠ 0 := fun h =>
    hdeg (Polynomial.derivative_eq_zero.mp h)
  have hGdvd : toPoly (gcdMonic R (derivative R)) ∣ Polynomial.derivative (toPoly R) := by
    rw [← derivative_toPoly]; exact gcdMonic_dvd_right _ _
  have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hR' hGdvd a
  rw [Polynomial.derivative_rootMultiplicity_of_root ha] at hle
  have hsum := Polynomial.rootMultiplicity_mul (x := a) (hmul ▸ hR)
  rw [hmul] at hsum
  exact (Polynomial.rootMultiplicity_pos hS).mp (by omega)

/-- Completeness: if `R(0) ≠ 0`, every rational root of `R` is listed. -/
theorem mem_rationalRoots_of_eval_eq_zero {R : Poly ℚ} (h0 : (toPoly R).eval 0 ≠ 0) {r : ℚ}
    (hr : (toPoly R).eval r = 0) : r ∈ rationalRoots R := by
  have hR : toPoly R ≠ 0 := fun h => h0 (by rw [h, Polynomial.eval_zero])
  have hmul := sqfPart_mul R hR
  have hS : toPoly (sqfPart R) ≠ 0 := left_ne_zero_of_mul (hmul ▸ hR)
  have hS0 : (toPoly (sqfPart R)).eval 0 ≠ 0 := by
    intro h
    apply h0
    rw [← hmul, Polynomial.eval_mul, h, MulZeroClass.zero_mul]
  rw [rationalRoots, List.mem_dedup, List.mem_filter, beq_iff_eq, eval_toPoly]
  exact ⟨mem_candidatesOf (contentScale_ne_zero hS) (contentScale_isInt _) hS0
    (eval_sqfPart_eq_zero hR hr), hr⟩

end Risch.Poly
