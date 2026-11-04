import Risch.Exp.AnsOk
import Risch.Rde.Basic
import Risch.Monomial.Constants
import Risch.Monomial.Normal

/-! # P11a: the special denominator (p.190, Lemmas 6.2.1–6.2.3, Thm 5.1.2): `specialDenomExp_sound`, `specialDenomExp_poly`, `specialDenomExp_isSome`

Statements as in draft v5 (Appendix J), signed off with the stage definitions. -/

namespace Risch.Exp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Polynomial Risch Risch.Rde
open scoped Differential

section Model

open Classical

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η




/-! ## Helpers -/

/-- Lemma 6.2.2 (p.189), used for the `yes` answer. -/
theorem sd_m_unique {η : k} (hη : ¬ IsLogDerivRadical η) {α : k} {m m' : ℤ}
    {z z' : k} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : α = (m : k) * η + z′ / z)
    (h' : α = (m' : k) * η + z'′ / z') : m = m' := by
  by_contra hne
  apply hη
  refine ⟨m - m', z' / z, sub_ne_zero.mpr hne, div_ne_zero hz' hz, ?_⟩
  have key : (z' / z)′ / (z' / z) = z'′ / z' - z′ / z := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  rw [Differential.logDeriv, key]
  push_cast
  linear_combination h' - h

omit [CharZero k] in
/-- Thm 5.1.2 (p.130): with `Dt = η₀ t`, `η₀` not the log-derivative of a radical, a special
reduced denominator is a power of `t`. -/
theorem sd_denom_eq_X_pow {η₀ : k} (hη : ¬ IsLogDerivRadical η₀) {q : RatFunc k}
    (hq : HasSpecialDenom (C η₀ * X) q) : q.denom = X ^ q.denom.natDegree := by
  have hmonic := RatFunc.monic_denom q
  have hDd : (𝒟 (C η₀ * X)) q.denom = C (η₀ * q.denom.natDegree) * q.denom :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_sub hq (dvd_mul_left _ _))
      ((degree_implicitDeriv_C_mul_X_sub_lt η₀ hmonic).trans_le
        (degree_eq_natDegree hmonic.ne_zero).ge))
  ext i
  rw [coeff_X_pow]
  split_ifs with hi
  · rw [hi]; exact hmonic.leadingCoeff
  · exact coeff_eq_zero_of_implicitDeriv_eq η₀ hη hDd hi

omit [CharZero k] [Differential k] in
theorem sd_num_coeff_zero_ne {q : RatFunc k} {β : ℕ} (hd : q.denom = X ^ β) (hβ : 0 < β) :
    q.num.coeff 0 ≠ 0 := by
  intro h0
  have hXn : X ∣ q.num := X_dvd_iff.mpr h0
  have hXd : X ∣ q.denom := by rw [hd]; exact dvd_pow_self X hβ.ne'
  exact not_isUnit_X ((RatFunc.isCoprime_num_denom q).isUnit_of_dvd' hXn hXd)

omit [CharZero k] [Differential k] in
theorem sd_ordT_of_pos {q : RatFunc k} {β : ℕ} (hd : q.denom = X ^ β) (hβ : 0 < β) :
    ordT q = -β := by
  have h1 : q.num.rootMultiplicity 0 = 0 := by
    apply rootMultiplicity_eq_zero
    rw [IsRoot, ← coeff_zero_eq_eval_zero]; exact sd_num_coeff_zero_ne hd hβ
  have h2 : q.denom.rootMultiplicity 0 = β := by
    rw [hd]; simpa using rootMultiplicity_X_sub_C_pow (0 : k) β
  simp [ordT, h1, h2]

omit [CharZero k] [Differential k] in
theorem sd_ordT_nonneg {q : RatFunc k} (hd : q.denom = X ^ 0) : 0 ≤ ordT q := by
  have h2 : q.denom.rootMultiplicity 0 = 0 := by rw [hd]; simp
  simp [ordT, h2]

omit [CharZero k] [Differential k] in
theorem sd_min_ordT {q : RatFunc k} {β : ℕ} (hd : q.denom = X ^ β) : min 0 (ordT q) = -β := by
  rcases Nat.eq_zero_or_pos β with h | h
  · subst h; simp [sd_ordT_nonneg hd]
  · rw [sd_ordT_of_pos hd h]; simp

omit [CharZero k] [Differential k] in
theorem sd_eq_div {q : RatFunc k} {β : ℕ} (hd : q.denom = X ^ β) :
    q = φ q.num / (φ X) ^ β := by
  conv_lhs => rw [← RatFunc.num_div_denom q, hd, map_pow]

omit [CharZero k] [Differential k] in
theorem sd_mul_X_pow {q : RatFunc k} {β M : ℕ} (hd : q.denom = X ^ β) (h : β ≤ M) :
    q * φ (X ^ M) = φ (q.num * X ^ (M - β)) := by
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  conv_lhs => rw [sd_eq_div hd]
  rw [map_mul, map_pow, map_pow, ← Nat.sub_add_cancel h, pow_add]
  field_simp
  rw [Nat.add_sub_cancel]

omit [CharZero k] in
theorem sd_shape {η₀ : k} {a : k[X]} {b c : RatFunc k} {ans : ExpLogDerivAns k}
    {o : k[X] × RatFunc k × RatFunc k × ℤ} (ho : specialDenomExp η₀ a b c ans = some o) :
    ∃ (N : ℕ) (n : ℤ), o = (a * X ^ N,
      (b + (n : RatFunc k) * φ a * algebraMap k (RatFunc k) η₀) * φ (X ^ N),
      c * φ (X ^ (N + (-n).toNat)), n) ∧ n ≤ 0 ∧
    (c ≠ 0 → n ≤ ordT c - min 0 (ordT b)) ∧ (max 0 (-ordT b)).toNat ≤ N ∧
    (c ≠ 0 → n - ordT c ≤ N) ∧
    (b ≠ 0 → ordT b = 0 → ∀ m z, ans = .yes m z → n ≤ m) ∧
    (b ≠ 0 → ordT b = 0 → ans.yesOk η₀ (alphaSD a b) = true) := by
  unfold specialDenomExp at ho
  cases ans <;> simp only at ho <;> split_ifs at ho with h1 hc hask hask <;>
    obtain rfl := Option.some.inj ho <;>
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intro hb hb0) <;> (try intro m' z' hans) <;>
    simp only [ExpLogDerivAns.yes.injEq, reduceCtorEq] at * <;>
    (try obtain ⟨rfl, rfl⟩ := hans) <;>
    (try simp only [ExpLogDerivAns.yesOk, Bool.not_eq_false, hb, hb0, ne_eq, not_false_eq_true, and_self, true_and] at h1 ⊢) <;>
    first | omega | (exfalso; exact hask ⟨hb, hb0⟩) | (intro hcc; exact absurd hc hcc)

omit [CharZero k] in
/-- The change of variable `q = r / t^j`, `n = -j`, multiplied out (p.190). -/
theorem sd_key (η₀ : k) (a r : k[X]) (b : RatFunc k) (N j : ℕ) :
    φ (a * X ^ N) * (Δ (C η₀ * X)) (φ r) +
      (b + ((-(j : ℤ) : ℤ) : RatFunc k) * φ a * algebraMap k (RatFunc k) η₀) * φ (X ^ N) * φ r =
    φ (X ^ N) * φ (X ^ j) * (φ a * (Δ (C η₀ * X)) (φ r / φ (X ^ j)) + b * (φ r / φ (X ^ j))) := by
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  rw [map_pow φ X j, monomialDerivation_div_X_pow, monomialDerivation_algebraMap_eq_implicitDeriv]
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  field_simp
  simp only [map_natCast]
  push_cast
  ring

/-- **Lemma 6.2.3 (p.189)**: a pole of order `e > 0` of a solution `q` is bounded by the orders of
`b, c`, unless `ν_t(b) = 0` and `−b(0)/a(0) = −e·η₀ + Dq₀/q₀` (the element-form question). -/
theorem sd_bound {η₀ : k} (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (hat : a.eval 0 ≠ 0)
    (b c q : RatFunc k) {β γ e : ℕ} (hdb : b.denom = X ^ β) (hdc : c.denom = X ^ γ)
    (hdq : q.denom = X ^ e) (he : 0 < e) (heq : φ a * (Δ (C η₀ * X)) q + b * q = c) :
    (c ≠ 0 ∧ ordT c - min 0 (ordT b) ≤ -(e : ℤ)) ∨
      (b ≠ 0 ∧ ordT b = 0 ∧ q.num.coeff 0 ≠ 0 ∧
        alphaSD a b = ((-(e : ℤ) : ℤ) : k) * η₀ + (q.num.coeff 0)′ / q.num.coeff 0) := by
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  set Q := q.num
  set B := b.num
  set C0 := c.num
  have hQ0 : Q.coeff 0 ≠ 0 := sd_num_coeff_zero_ne hdq he
  rw [sd_eq_div hdq, sd_eq_div hdb, sd_eq_div hdc, monomialDerivation_div_X_pow] at heq
  set P := X ^ β * a * ((𝒟 (C η₀ * X)) Q - C (η₀ * e) * Q) + B * Q with hP
  have hpoly : X ^ γ * P = X ^ (e + β) * C0 := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simp only [hP, map_mul, map_pow, map_add, map_sub] at heq ⊢
    field_simp at heq
    rw [pow_add]
    linear_combination heq
  have hcoef := congrArg (fun p => p.coeff γ) hpoly
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at hcoef
  have hPc : P.coeff 0 = (if β ≤ 0 then a.coeff 0 * ((Q.coeff 0)′ - η₀ * e * Q.coeff 0) else 0) +
      B.coeff 0 * Q.coeff 0 := by
    rw [hP, coeff_add, mul_assoc, coeff_X_pow_mul', mul_coeff_zero]
    split_ifs with h
    · rw [show 0 - β = 0 by omega, mul_coeff_zero, coeff_sub, coeff_C_mul,
        coeff_implicitDeriv_C_mul_X]
      simp
    · rfl
  by_cases hP0 : P.coeff 0 = 0
  · right
    have hβ : β = 0 := by
      by_contra hβ
      have hB0 := sd_num_coeff_zero_ne hdb (Nat.pos_of_ne_zero hβ)
      rw [hPc, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_add] at hP0
      exact mul_ne_zero hB0 hQ0 hP0
    subst hβ
    simp only [hPc, le_refl, ite_true] at hP0
    have ha0 : a.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    have hB0 : B.coeff 0 ≠ 0 := by
      intro hB0
      rw [hB0, zero_mul, add_zero] at hP0
      apply hη
      refine ⟨e, Q.coeff 0, by exact_mod_cast he.ne', hQ0, ?_⟩
      rw [Differential.logDeriv]
      field_simp
      have := (mul_eq_zero.mp hP0).resolve_left ha0
      push_cast
      linear_combination -this
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hB0; simp [B]
    refine ⟨hb0, ?_, hQ0, ?_⟩
    · have h1 : B.rootMultiplicity 0 = 0 := by
        apply rootMultiplicity_eq_zero
        rw [IsRoot, ← coeff_zero_eq_eval_zero]; exact hB0
      simp [ordT, ← show B = b.num from rfl, h1, hdb]
    · unfold alphaSD
      rw [hdb, ← show B = b.num from rfl]
      simp only [pow_zero, ← coeff_zero_eq_eval_zero, coeff_one_zero, div_one]
      field_simp
      push_cast
      linear_combination -hP0
  · left
    rw [hcoef] at hP0
    split_ifs at hP0 with hle
    · have hC0 : C0 ≠ 0 := by rintro h; rw [h, coeff_zero] at hP0; exact hP0 rfl
      have hc0 : c ≠ 0 := by rintro rfl; apply hC0; simp [C0]
      refine ⟨hc0, ?_⟩
      rw [sd_ordT_of_pos hdc (by omega), sd_min_ordT hdb]
      omega
    · exact absurd rfl hP0

/-- **The special denominator, exp case** (Lemma 6.2.3, p.189; Thm 5.1.2 for `S^irr = {t}`).
`Dt = η₀·t`, `η₀` not the log-derivative of a radical, `t ∤ a`. In both regimes of `AnsOk`,
`a·Dq + b·q = c` has a solution in `k⟨t⟩` iff the output equation has one in `k[t]`. The
recovery direction holds for **any** answer. -/
theorem specialDenomExp_sound (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (ha : a ≠ 0)
    (hat : a.eval 0 ≠ 0) (b c : RatFunc k) (hb : HasSpecialDenom (C η₀ * X) b)
    (hc : HasSpecialDenom (C η₀ * X) c) (ans : ExpLogDerivAns k)
    (o : k[X] × RatFunc k × RatFunc k × ℤ) (ho : specialDenomExp η₀ a b c ans = some o) :
    ((b ≠ 0 → ordT b = 0 → AnsOk η₀ (alphaSD a b) ans) →
      RdeSolvableSpecial (C η₀ * X) a b c →
        ∃ r : k[X], φ o.1 * (Δ (C η₀ * X)) (φ r) + o.2.1 * φ r = o.2.2.1) ∧
    (∀ r : k[X], φ o.1 * (Δ (C η₀ * X)) (φ r) + o.2.1 * φ r = o.2.2.1 →
      φ a * (Δ (C η₀ * X)) (φ r / φ (X ^ (-o.2.2.2).toNat)) +
        b * (φ r / φ (X ^ (-o.2.2.2).toNat)) = c) := by
  have hX : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  obtain ⟨N, n, rfl, hn0, hn1, -, -, hn2, -⟩ := sd_shape ho
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) := ⟨(-n).toNat, by omega⟩
  simp only [neg_neg, Int.toNat_natCast]
  have hXNj : φ (X ^ N) * φ (X ^ j) ≠ 0 := by
    rw [map_pow, map_pow]; exact mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hX)
  refine ⟨fun hans ⟨q, hq, hqe⟩ => ?_, fun r hr => ?_⟩
  · -- the bound `ν_t(q) ≥ n` (Lemma 6.2.3)
    have hdq := sd_denom_eq_X_pow hη hq
    set e := q.denom.natDegree
    have hej : e ≤ j := by
      rcases Nat.eq_zero_or_pos e with he | he
      · omega
      rcases sd_bound hη a hat b c q (sd_denom_eq_X_pow hη hb) (sd_denom_eq_X_pow hη hc) hdq he
        hqe with ⟨hc0, hle⟩ | ⟨hb0, hbt, hQ0, hα⟩
      · have := hn1 hc0; omega
      · have hok := hans hb0 hbt
        cases ans with
        | yes m z =>
          obtain ⟨hz, hm⟩ := hok
          have := sd_m_unique hη hQ0 hz hα hm
          have := hn2 hb0 hbt m z rfl
          omega
        | no => exact absurd ⟨_, _, hQ0, hα⟩ hok
        | undecided => exact absurd ⟨_, _, hQ0, hα⟩ hok
    refine ⟨q.num * X ^ (j - e), ?_⟩
    have hqr : φ (q.num * X ^ (j - e)) / φ (X ^ j) = q := by
      conv_rhs => rw [sd_eq_div hdq]
      simp only [map_mul, map_pow]
      rw [← Nat.sub_add_cancel hej, pow_add]
      field_simp
      rw [Nat.add_sub_cancel]
    rw [sd_key, hqr, hqe, pow_add, map_mul φ (X ^ N) (X ^ j)]
    ring
  · rw [sd_key, pow_add, map_mul φ (X ^ N) (X ^ j)] at hr
    apply mul_left_cancel₀ hXNj
    rw [hr]; ring

/-- The outputs are polynomials (so P8's polynomial stages apply). **v4 (review 2 H-1):** `hη` added;
without it special denominators need not be powers of `t` (`η₀ = 0`, `b = 1/(t − 1)`:
`CE1.lean`). -/
theorem specialDenomExp_poly (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (b c : RatFunc k)
    (hb : HasSpecialDenom (C η₀ * X) b) (hc : HasSpecialDenom (C η₀ * X) c)
    (ans : ExpLogDerivAns k) (o : k[X] × RatFunc k × RatFunc k × ℤ)
    (ho : specialDenomExp η₀ a b c ans = some o) :
    o.2.1.denom = 1 ∧ o.2.2.1.denom = 1 := by
  obtain ⟨N, n, rfl, hn0, -, hN1, hN2, -, -⟩ := sd_shape ho
  have hdb := sd_denom_eq_X_pow hη hb
  have hdc := sd_denom_eq_X_pow hη hc
  have hβ : b.denom.natDegree ≤ N := by
    have := sd_min_ordT hdb; omega
  refine ⟨?_, ?_⟩
  · have : (b + (n : RatFunc k) * φ a * algebraMap k (RatFunc k) η₀) * φ (X ^ N) =
        φ (b.num * X ^ (N - b.denom.natDegree) + C ((n : k) * η₀) * a * X ^ N) := by
      rw [add_mul, sd_mul_X_pow hdb hβ, map_add]
      congr 1
      simp only [map_mul, map_intCast, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      ring
    simp only [this, RatFunc.denom_algebraMap]
  · by_cases hc0 : c = 0
    · simp [hc0]
    have hγ : c.denom.natDegree ≤ N + (-n).toNat := by
      rcases Nat.eq_zero_or_pos c.denom.natDegree with h | h
      · omega
      · have := sd_ordT_of_pos hdc h
        have := hN2 hc0
        omega
    simp only [sd_mul_X_pow hdc hγ, RatFunc.denom_algebraMap]

/-- An honest `yes` is never rejected. -/
theorem specialDenomExp_isSome (η₀ : k) (a : k[X]) (b c : RatFunc k) (ans : ExpLogDerivAns k)
    (h : b ≠ 0 → ordT b = 0 → ans.yesOk η₀ (alphaSD a b) = true) :
    (specialDenomExp η₀ a b c ans).isSome := by
  unfold specialDenomExp
  simp only
  split_ifs with h1
  · obtain ⟨⟨hb, hb0⟩, hf⟩ := h1
    rw [h hb hb0] at hf
    exact absurd hf (by decide)
  all_goals rfl

end Model

end Risch.Exp

