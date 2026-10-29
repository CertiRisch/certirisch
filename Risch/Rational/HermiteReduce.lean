import Risch.Rational.Hermite
import Risch.Rational.RatFn
import Risch.Rational.Squarefree

/-!
# Executable Hermite reduction

`hermiteReduce f = (g, h)` with `f = g′ + h`, `h` having a squarefree
denominator, and the denominators of `g` and `h` dividing that of `f`
(`hermiteReduce_spec`, statement as approved in ADR 0003 §1; Bronstein,
*Symbolic Integration I*, 2nd ed., §2.2, pp.40–41).

**Algorithm.** Each step is Bronstein's quadratic variant (p.41): for
`D = U·Vᵏ` with `k ≥ 2` and `gcd(U·V′, V) = 1`, solve `B·U·V′·(1 − k) + C·V = A`
with `deg B < deg V` and replace `A/D` by `(C − U·B′)/(U·Vᵏ⁻¹)`, adding
`B/Vᵏ⁻¹` to `g`. Instead of a squarefree factorization (whose completeness,
task 4a, is not proved), `V` is found by gcds alone (`findSplit`): start from
`V = gcd(D, D′)` and replace `V` by `gcd(V, V′)` or by `gcd(U, V)` (with
`D = U·Vᵏ`, `k` maximal) until both are `1`. Throughout, `V` divides `D` and
`D′`; once `gcd(V, V′) = 1` this forces `V² ∣ D`, so `k ≥ 2`. Every
refinement lowers `deg V`, so the search terminates; `findSplit_spec` proves
it always succeeds.

The fuel arguments are degree bounds; the fallback branches are unreachable
(proved in `hermiteLoop_spec`).
-/

namespace Risch.Poly

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `(U', k')` with `U = U'·V^(k' − k)`: divide `V` out of `U` as often as
possible, at most `fuel` times, counting from `k`. -/
def splitPow (V : Poly K) : ℕ → Poly K → ℕ → Poly K × ℕ
  | 0, U, k => (U, k)
  | n + 1, U, k => if U / V * V = U then splitPow V n (U / V) (k + 1) else (U, k)

/-- Search for `(U, V, k)` with `D = U·Vᵏ`, `k ≥ 2`, `gcd(V, V′) = 1` and
`gcd(U, V) = 1`, starting from a candidate `V` dividing `D` and `D′`. -/
def findSplit (D : Poly K) : ℕ → Poly K → Option (Poly K × Poly K × ℕ)
  | 0, _ => none
  | n + 1, V =>
    let g₁ := gcdMonic V (derivative V)
    if g₁ ≠ 1 then findSplit D n g₁ else
      let Uk := splitPow V (D.natDegree + 1) D 0
      let g₂ := gcdMonic Uk.1 V
      if g₂ ≠ 1 then findSplit D n g₂ else
        if 2 ≤ Uk.2 then some (Uk.1, V, Uk.2) else none

/-- Normalized Bézout coefficients: `(a, b)` with `a·p + b·q = 1` when `p` and
`q` are coprime (`bezout_spec`). -/
def bezout (p q : Poly K) : Poly K × Poly K :=
  let st := (xgcd p q).2
  let r := st.1 * p + st.2 * q
  (C r.leadingCoeff⁻¹ * st.1, C r.leadingCoeff⁻¹ * st.2)

/-- One reduction step (Bronstein p.41) for `A/(U·Vᵏ)`: returns `(B, E)` with
`deg B < deg V` and `A/(U·Vᵏ) = (B/Vᵏ⁻¹)′ + E/(U·Vᵏ⁻¹)`. -/
def hermiteStep (A U V : Poly K) (k : ℕ) : Poly K × Poly K :=
  let ab := bezout (U * derivative V) V
  let m : K := ((k - 1 : ℕ) : K)
  let B₀ := C (-m⁻¹) * (ab.1 * A)
  let q := B₀ / V
  let B := B₀ - q * V
  let Cc := ab.2 * A - C m * q * U * derivative V
  (B, Cc - U * derivative B)

/-- The reduction loop on `A/D`; `fuel` bounds the number of steps. -/
def hermiteLoop : ℕ → (A D : Poly K) → D ≠ 0 → RatFn K × RatFn K
  | 0, A, D, hD => (0, ⟨A, D, hD⟩)
  | n + 1, A, D, hD =>
    if gcdMonic D (derivative D) = 1 then (0, ⟨A, D, hD⟩) else
      match findSplit D (D.natDegree + 1) (gcdMonic D (derivative D)) with
      | none => (0, ⟨A, D, hD⟩)
      | some (U, V, k) =>
        let BE := hermiteStep A U V k
        if hD' : U * V ^ (k - 1) = 0 then (0, ⟨A, D, hD⟩) else
          if hV : V ^ (k - 1) = 0 then (0, ⟨A, D, hD⟩) else
            let r := hermiteLoop n BE.2 (U * V ^ (k - 1)) hD'
            (⟨BE.1, V ^ (k - 1), hV⟩ + r.1, r.2)

end Risch.Poly

namespace Risch.RatFn

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Executable Hermite reduction** (Bronstein §2.2, pp.40–41): `(g, h)` with
`f = g′ + h` and `h` having a squarefree denominator. Both are normalized. -/
def hermiteReduce (f : RatFn K) : RatFn K × RatFn K :=
  let f' := f.normalize
  let r := Poly.hermiteLoop (f'.den.natDegree + 1) f'.num f'.den f'.den_ne_zero
  (r.1.normalize, r.2.normalize)

end Risch.RatFn

namespace Risch.Poly

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-! ## Helper lemmas through `toPoly` -/

lemma toPoly_div' (p q : Poly K) :
    CPolynomial.toPoly (p / q) = CPolynomial.toPoly p / CPolynomial.toPoly q :=
  div_toPoly_eq_div p q

lemma toPoly_ne_zero {p : Poly K} (hp : p ≠ 0) : CPolynomial.toPoly p ≠ 0 :=
  fun h0 => hp (toPoly_injective (h0.trans toPoly_zero.symm))

omit [DecidableEq K] in
lemma ne_zero_of_toPoly_ne_zero {p : Poly K} (hp : CPolynomial.toPoly p ≠ 0) : p ≠ 0 :=
  fun h0 => hp (h0 ▸ toPoly_zero)

lemma gcdMonic_dvd_left (p q : Poly K) :
    CPolynomial.toPoly (gcdMonic p q) ∣ CPolynomial.toPoly p := by
  rw [gcdMonic_toPoly_eq_normalize_gcd]
  exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)

lemma gcdMonic_dvd_right (p q : Poly K) :
    CPolynomial.toPoly (gcdMonic p q) ∣ CPolynomial.toPoly q := by
  rw [gcdMonic_toPoly_eq_normalize_gcd]
  exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)

/-- A `gcdMonic` other than `1` of a nonzero `p` has positive degree. -/
lemma natDegree_gcdMonic_pos {p q : Poly K} (hp : CPolynomial.toPoly p ≠ 0)
    (h : gcdMonic p q ≠ 1) : 0 < (CPolynomial.toPoly (gcdMonic p q)).natDegree := by
  have hG : EuclideanDomain.gcd (CPolynomial.toPoly p) (CPolynomial.toPoly q) ≠ 0 :=
    fun h0 => hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  rw [Nat.pos_iff_ne_zero, gcdMonic_toPoly_eq_normalize_gcd]
  intro h0
  apply h
  apply toPoly_injective
  rw [gcdMonic_toPoly_eq_normalize_gcd, toPoly_one]
  exact (Polynomial.monic_normalize hG).natDegree_eq_zero.mp h0

/-! ## `splitPow`, `findSplit`, `bezout`, `hermiteStep` -/

/-- `splitPow` keeps `U·Vᵏ` fixed and, given enough fuel, divides out all of
`V`. -/
lemma splitPow_spec (V : Poly K) (hV : 0 < (toPoly V).natDegree) :
    ∀ (n : ℕ) (U : Poly K) (k : ℕ), toPoly U ≠ 0 → (toPoly U).natDegree < n →
      toPoly U * toPoly V ^ k =
          toPoly (splitPow V n U k).1 * toPoly V ^ (splitPow V n U k).2 ∧
        ¬ toPoly V ∣ toPoly (splitPow V n U k).1 := by
  have hV0 : toPoly V ≠ 0 := fun h0 => by simp [h0] at hV
  intro n
  induction n with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro U k hU hdeg
    by_cases h : U / V * V = U
    · have hU' : toPoly U = toPoly (U / V) * toPoly V := by rw [← toPoly_mul, h]
      have hW : toPoly (U / V) ≠ 0 := fun h0 => hU (by rw [hU', h0, MulZeroClass.zero_mul])
      have hdeg' : (toPoly (U / V)).natDegree < n := by
        have := Polynomial.natDegree_mul hW hV0
        rw [← hU'] at this
        omega
      obtain ⟨h1, h2⟩ := ih (U / V) (k + 1) hW hdeg'
      simp only [splitPow, h, ↓reduceIte]
      refine ⟨?_, h2⟩
      rw [← h1, hU', pow_succ]
      ring
    · simp only [splitPow, h, ↓reduceIte]
      refine ⟨trivial, fun hdvd => h (toPoly_injective ?_)⟩
      rw [toPoly_mul, toPoly_div', mul_comm]
      exact EuclideanDomain.mul_div_cancel' hV0 hdvd

omit [DecidableEq K] in
/-- `a ∣ b`, `b ≠ 0` and `deg b ≤ deg a` give `b ∣ a`. -/
lemma dvd_of_dvd_of_natDegree_le {a b : Polynomial K} (hb : b ≠ 0) (hab : a ∣ b)
    (hdeg : b.natDegree ≤ a.natDegree) : b ∣ a := by
  obtain ⟨w, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hw : w ≠ 0 := right_ne_zero_of_mul hb
  have hw0 : w.natDegree = 0 := by
    have := Polynomial.natDegree_mul ha hw
    omega
  obtain ⟨c, rfl⟩ : ∃ c, w = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hw0⟩
  have hc : c ≠ 0 := fun h0 => hw (by rw [h0, map_zero])
  exact ⟨Polynomial.C c⁻¹, by
    rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, mul_one]⟩

variable [CharZero K]

omit [DecidableEq K] [CharZero K] in
/-- `V ∣ D`, `V ∣ D′` and `gcd(V, V′) = 1` give `V² ∣ D`. -/
lemma sq_dvd_of_dvd_derivative {V D : Polynomial K} (h1 : V ∣ D)
    (h2 : V ∣ Polynomial.derivative D) (hc : IsCoprime V (Polynomial.derivative V)) :
    V ^ 2 ∣ D := by
  obtain ⟨E, rfl⟩ := h1
  rw [Polynomial.derivative_mul] at h2
  have hE : V ∣ E := hc.dvd_of_dvd_mul_left
    ((dvd_add_left (dvd_mul_right V (Polynomial.derivative E))).mp h2)
  rw [pow_two]
  exact mul_dvd_mul_left V hE

/-- `findSplit` succeeds from any nonconstant `V` dividing `D` and `D′`, given
fuel above `deg V`. -/
lemma findSplit_spec (D : Poly K) (hD : toPoly D ≠ 0) :
    ∀ (n : ℕ) (V : Poly K), 0 < (toPoly V).natDegree → toPoly V ∣ toPoly D →
      toPoly V ∣ Polynomial.derivative (toPoly D) → (toPoly V).natDegree < n →
      ∃ U W k, findSplit D n V = some (U, W, k) ∧ toPoly D = toPoly U * toPoly W ^ k ∧
        2 ≤ k ∧ IsCoprime (toPoly U * Polynomial.derivative (toPoly W)) (toPoly W) ∧
        0 < (toPoly W).natDegree := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro V hV hVD hVD' hdeg
    have hV0 : toPoly V ≠ 0 := fun h0 => by simp [h0] at hV
    by_cases h1 : gcdMonic V (derivative V) = 1
    · have hcopV : IsCoprime (toPoly V) (Polynomial.derivative (toPoly V)) := by
        have := isCoprime_of_gcdMonic_eq_one h1
        rwa [derivative_toPoly] at this
      obtain ⟨hprod, hmax⟩ := splitPow_spec V hV (D.natDegree + 1) D 0 hD
        (by rw [natDegree_toPoly]; omega)
      rw [pow_zero, mul_one] at hprod
      set Uk := splitPow V (D.natDegree + 1) D 0 with hUk
      have hU0 : toPoly Uk.1 ≠ 0 := fun h0 => hD (by rw [hprod, h0, MulZeroClass.zero_mul])
      by_cases h2 : gcdMonic Uk.1 V = 1
      · have hsq := sq_dvd_of_dvd_derivative hVD hVD' hcopV
        have hk : 2 ≤ Uk.2 := by
          by_contra hk
          rw [hprod] at hsq
          interval_cases h : Uk.2
          · exact hmax ((dvd_pow_self _ two_ne_zero).trans (by simpa using hsq))
          · exact hmax ((mul_dvd_mul_iff_right hV0).mp (by simpa [pow_two] using hsq))
        refine ⟨Uk.1, V, Uk.2, ?_, hprod, hk, ?_, hV⟩
        · simp only [findSplit, h1, ne_eq, not_true_eq_false, ↓reduceIte, ← hUk, h2, hk]
        · exact (isCoprime_of_gcdMonic_eq_one h2).mul_left hcopV.symm
      · have hg := natDegree_gcdMonic_pos hU0 h2
        have hgV := gcdMonic_dvd_right Uk.1 V
        have hlt : (toPoly (gcdMonic Uk.1 V)).natDegree < (toPoly V).natDegree := by
          refine lt_of_le_of_ne (Polynomial.natDegree_le_of_dvd hgV hV0) fun heq => hmax ?_
          exact (dvd_of_dvd_of_natDegree_le hV0 hgV heq.ge).trans (gcdMonic_dvd_left _ _)
        obtain ⟨U, W, k, hfs, rest⟩ := ih _ hg (hgV.trans hVD) (hgV.trans hVD') (by omega)
        refine ⟨U, W, k, ?_, rest⟩
        simp only [findSplit, h1, ne_eq, not_true_eq_false, ↓reduceIte, ← hUk, h2,
          not_false_eq_true, hfs]
    · have hg := natDegree_gcdMonic_pos hV0 h1
      have hgV := gcdMonic_dvd_left V (derivative V)
      have hgV' := gcdMonic_dvd_right V (derivative V)
      rw [derivative_toPoly] at hgV'
      have hV' : Polynomial.derivative (toPoly V) ≠ 0 := fun h0 =>
        hV.ne' (Polynomial.derivative_eq_zero.mp h0)
      have hlt : (toPoly (gcdMonic V (derivative V))).natDegree < (toPoly V).natDegree :=
        (Polynomial.natDegree_le_of_dvd hgV' hV').trans_lt
          (Polynomial.natDegree_derivative_lt hV.ne')
      obtain ⟨U, W, k, hfs, rest⟩ := ih _ hg (hgV.trans hVD) (hgV.trans hVD') (by omega)
      refine ⟨U, W, k, ?_, rest⟩
      simp only [findSplit, ne_eq, h1, not_false_eq_true, ↓reduceIte, hfs]

omit [CharZero K] in
/-- `bezout` returns Bézout coefficients for coprime inputs. -/
lemma bezout_spec {p q : Poly K} (h : IsCoprime (toPoly p) (toPoly q)) :
    toPoly (bezout p q).1 * toPoly p + toPoly (bezout p q).2 * toPoly q = 1 := by
  have hx := xgcd_toPoly_eq_xgcd p q
  have hs : toPoly (xgcd p q).2.1 = EuclideanDomain.gcdA (toPoly p) (toPoly q) :=
    congrArg Prod.fst hx
  have ht : toPoly (xgcd p q).2.2 = EuclideanDomain.gcdB (toPoly p) (toPoly q) :=
    congrArg Prod.snd hx
  set r := (xgcd p q).2.1 * p + (xgcd p q).2.2 * q
  have hr : toPoly r = EuclideanDomain.gcd (toPoly p) (toPoly q) := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, toPoly_add, toPoly_mul, toPoly_mul, hs, ht]
    ring
  have hunit : IsUnit (toPoly r) := hr ▸
    h.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hC : toPoly r = Polynomial.C (toPoly r).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hl : (toPoly r).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hunit.ne_zero
  have hsum : toPoly r = toPoly (xgcd p q).2.1 * toPoly p + toPoly (xgcd p q).2.2 * toPoly q := by
    rw [toPoly_add, toPoly_mul, toPoly_mul]
  simp only [bezout]
  rw [toPoly_mul, toPoly_mul, C_toPoly, leadingCoeff_toPoly]
  calc Polynomial.C (toPoly r).leadingCoeff⁻¹ * toPoly (xgcd p q).2.1 * toPoly p +
        Polynomial.C (toPoly r).leadingCoeff⁻¹ * toPoly (xgcd p q).2.2 * toPoly q
      = Polynomial.C (toPoly r).leadingCoeff⁻¹ * toPoly r := by rw [hsum]; ring
    _ = 1 := by
      obtain ⟨l, hl'⟩ : ∃ l, (toPoly r).leadingCoeff = l := ⟨_, rfl⟩
      rw [hl'] at hC hl ⊢
      rw [hC, ← Polynomial.C_mul, inv_mul_cancel₀ hl, map_one]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- One step of `hermiteStep` is the reduction identity of `hermite_step_of_key`. -/
lemma hermiteStep_spec (A U V : Poly K) (n : ℕ) (hU : toPoly U ≠ 0) (hV : toPoly V ≠ 0)
    (hcop : IsCoprime (toPoly U * Polynomial.derivative (toPoly V)) (toPoly V)) :
    ι (toPoly A) / ι (toPoly U * toPoly V ^ (n + 2)) =
      ratDeriv (ι (toPoly (hermiteStep A U V (n + 2)).1) / ι (toPoly V ^ (n + 1))) +
        ι (toPoly (hermiteStep A U V (n + 2)).2) / ι (toPoly U * toPoly V ^ (n + 1)) := by
  have hab := bezout_spec (p := U * derivative V) (q := V)
    (by rwa [toPoly_mul, derivative_toPoly])
  rw [toPoly_mul, derivative_toPoly] at hab
  set a := (bezout (U * derivative V) V).1
  set b := (bezout (U * derivative V) V).2
  have hm : ((n + 2 - 1 : ℕ) : K) = ((n + 1 : ℕ) : K) := rfl
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hC : Polynomial.C ((n + 1 : ℕ) : K) * Polynomial.C (-((n + 1 : ℕ) : K)⁻¹) = -1 := by
    rw [← Polynomial.C_mul, mul_neg, mul_inv_cancel₀ hn, Polynomial.C_neg, map_one]
  simp only [hermiteStep, hm, toPoly_sub, toPoly_mul, C_toPoly, derivative_toPoly]
  refine hermite_step_of_key n hU hV ?_
  linear_combination (toPoly a * toPoly A * toPoly U * Polynomial.derivative (toPoly V)) * hC -
    toPoly A * hab

/-! ## The loop -/

/-- The invariant of `hermiteLoop` (cf. `exists_hermite_aux`): for `A/D` with
fuel above `deg D`, the output satisfies `A/D = g′ + h`, `h` has a squarefree
denominator, and `g`, `h` are fractions over `D`. -/
theorem hermiteLoop_spec : ∀ (n : ℕ) (A D : Poly K) (hD : D ≠ 0), (toPoly D).natDegree < n →
    ι (toPoly A) / ι (toPoly D) =
        ratDeriv (hermiteLoop n A D hD).1.toRatFunc + (hermiteLoop n A D hD).2.toRatFunc ∧
      Squarefree (hermiteLoop n A D hD).2.toRatFunc.denom ∧
      (∃ m, (hermiteLoop n A D hD).1.toRatFunc = ι m / ι (toPoly D)) ∧
      (∃ m, (hermiteLoop n A D hD).2.toRatFunc = ι m / ι (toPoly D)) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro A D hD hdeg
    have hD' := toPoly_ne_zero hD
    by_cases hR : gcdMonic D (derivative D) = 1
    · have hsq : Squarefree (toPoly D) := by
        have := isCoprime_of_gcdMonic_eq_one hR
        rw [derivative_toPoly] at this
        exact ((Polynomial.separable_def _).mpr this).squarefree
      simp only [hermiteLoop, hR, ↓reduceIte]
      refine ⟨?_, hsq.squarefree_of_dvd (RatFunc.denom_div_dvd _ _), ⟨0, ?_⟩, ⟨toPoly A, rfl⟩⟩
      · rw [RatFn.toRatFunc_zero, ratDeriv_zero, zero_add]
        rfl
      · rw [RatFn.toRatFunc_zero, map_zero, zero_div]
    · obtain ⟨U, W, k, hfs, hDUW, hk, hcop, hW⟩ :=
        findSplit_spec D hD' (D.natDegree + 1) _ (natDegree_gcdMonic_pos hD' hR)
          (gcdMonic_dvd_left _ _) (by rw [← derivative_toPoly]; exact gcdMonic_dvd_right _ _)
          (by
            rw [natDegree_toPoly]
            exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd (gcdMonic_dvd_left _ _) hD'))
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hW0 : toPoly W ≠ 0 := fun h0 => by simp [h0] at hW
      have hU0 : toPoly U ≠ 0 := fun h0 => hD' (by rw [hDUW, h0, MulZeroClass.zero_mul])
      have hD'' : U * W ^ (j + 2 - 1) ≠ 0 := ne_zero_of_toPoly_ne_zero (by
        rw [toPoly_mul, toPoly_pow]
        exact _root_.mul_ne_zero hU0 (pow_ne_zero _ hW0))
      have hWp : W ^ (j + 2 - 1) ≠ 0 := ne_zero_of_toPoly_ne_zero (by
        rw [toPoly_pow]
        exact pow_ne_zero _ hW0)
      have hlt : (toPoly (U * W ^ (j + 2 - 1))).natDegree < n := by
        have h1 : (toPoly D).natDegree = (toPoly U).natDegree + (j + 2) * (toPoly W).natDegree := by
          rw [hDUW, Polynomial.natDegree_mul hU0 (pow_ne_zero _ hW0), Polynomial.natDegree_pow]
        rw [toPoly_mul, toPoly_pow, Polynomial.natDegree_mul hU0 (pow_ne_zero _ hW0),
          Polynomial.natDegree_pow]
        have : j + 2 - 1 = j + 1 := rfl
        rw [this]
        nlinarith
      obtain ⟨hf₂, hsq₂, ⟨n₂, hn₂⟩, ⟨m₂, hm₂⟩⟩ :=
        ih (hermiteStep A U W (j + 2)).2 (U * W ^ (j + 2 - 1)) hD'' hlt
      have hstep := hermiteStep_spec A U W j hU0 hW0 hcop
      simp only [hermiteLoop, hR, ↓reduceIte, hfs, hD'', hWp, ↓reduceDIte]
      have e : j + 2 - 1 = j + 1 := rfl
      simp only [e, toPoly_mul, toPoly_pow] at hf₂ hn₂ hm₂ ⊢
      have hU' := RatFunc.algebraMap_ne_zero hU0
      have hW' := RatFunc.algebraMap_ne_zero hW0
      refine ⟨?_, hsq₂, ⟨toPoly (hermiteStep A U W (j + 2)).1 * toPoly U * toPoly W +
        n₂ * toPoly W, ?_⟩, ⟨m₂ * toPoly W, ?_⟩⟩
      · rw [RatFn.toRatFunc_add, ratDeriv_add, hDUW, hstep, hf₂, add_assoc]
        congr 2
        rw [RatFn.toRatFunc_def, toPoly_pow]
      · rw [RatFn.toRatFunc_add, hn₂, RatFn.toRatFunc_def, hDUW]
        simp only [toPoly_pow, map_mul, map_pow, map_add]
        field_simp
        ring
      · rw [hm₂, hDUW]
        simp only [map_mul, map_pow]
        field_simp
        ring

end Risch.Poly

namespace Risch.RatFn

open CompPoly CPolynomial
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]
  [Differential K] [Fact (∀ c : K, c′ = 0)]

open scoped Risch

/-- **Hermite reduction, executable** (ADR 0003 §1, as approved): the output
of `hermiteReduce` satisfies `f = g′ + h`, `h` has a squarefree denominator,
and the denominators of `g` and `h` divide that of `f`. -/
theorem hermiteReduce_spec (f : Risch.RatFn K) :
    let (g, h) := hermiteReduce f
    f.toRatFunc = g.toRatFunc′ + h.toRatFunc ∧
      Squarefree h.toRatFunc.denom ∧
      g.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      h.toRatFunc.denom ∣ f.toRatFunc.denom := by
  set f' := f.normalize with hf'
  have hfn : f.toRatFunc = algebraMap (Polynomial K) (RatFunc K) (toPoly f'.num) /
      algebraMap (Polynomial K) (RatFunc K) (toPoly f'.den) := by
    rw [← toRatFunc_normalize f, toRatFunc_def]
  have hred := normalize_isReduced f
  have hDdvd : toPoly f'.den ∣ f.toRatFunc.denom := by
    rw [hfn]
    exact dvd_denom_div_of_isCoprime (Poly.toPoly_ne_zero f'.den_ne_zero)
      (Poly.isCoprime_of_gcdMonic_eq_one hred.2)
  obtain ⟨heq, hsq, ⟨m, hg⟩, ⟨m', hh⟩⟩ :=
    Poly.hermiteLoop_spec (f'.den.natDegree + 1) f'.num f'.den f'.den_ne_zero
      (by rw [natDegree_toPoly]; omega)
  show f.toRatFunc = ratDeriv (hermiteReduce f).1.toRatFunc + (hermiteReduce f).2.toRatFunc ∧
    Squarefree (hermiteReduce f).2.toRatFunc.denom ∧
    (hermiteReduce f).1.toRatFunc.denom ∣ f.toRatFunc.denom ∧
    (hermiteReduce f).2.toRatFunc.denom ∣ f.toRatFunc.denom
  simp only [hermiteReduce, toRatFunc_normalize, ← hf']
  refine ⟨hfn.trans heq, hsq, ?_, ?_⟩
  · rw [hg]
    exact (RatFunc.denom_div_dvd _ _).trans hDdvd
  · rw [hh]
    exact (RatFunc.denom_div_dvd _ _).trans hDdvd

end Risch.RatFn
