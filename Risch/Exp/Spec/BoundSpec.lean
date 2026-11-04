import Risch.Exp.AnsOk
import Risch.Rde.Basic

/-! # P11a: the degree bound (p.200, Lemma 6.3.4; Lemma 6.2.2): `expLogDeriv_m_unique`, `boundExp_sound`, `boundExp_isSome`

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



theorem expLogDeriv_m_unique (η : k) (hη : ¬ IsLogDerivRadical η) {α : k} {m m' : ℤ}
    {z z' : k} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : α = (m : k) * η + z′ / z)
    (h' : α = (m' : k) * η + z'′ / z') : m = m' := by
  by_contra hne
  apply hη
  refine ⟨m - m', z' / z, sub_ne_zero.mpr hne, div_ne_zero hz' hz, ?_⟩
  rw [Differential.logDeriv_div _ _ hz' hz]
  simp only [Differential.logDeriv]
  push_cast
  linear_combination h' - h

/-- With `Dt = η₀·t` and `η₀` not a radical log-derivative, a nonconstant `q` has
`Dq` of the same degree, with top coefficient `D(lc q) + deg(q)·η₀·lc q`. -/
theorem implicitDeriv_exp_natDegree (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (q : k[X])
    (hd : 1 ≤ q.natDegree) :
    ((𝒟 (C η₀ * X)) q).coeff q.natDegree ≠ 0 ∧
      ((𝒟 (C η₀ * X)) q).natDegree = q.natDegree := by
  have hq : q ≠ 0 := by rintro rfl; simp at hd
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hne : ((𝒟 (C η₀ * X)) q).coeff q.natDegree ≠ 0 := by
    rw [coeff_implicitDeriv_C_mul_X]
    intro h0
    apply hη
    refine ⟨q.natDegree, (q.leadingCoeff)⁻¹, by exact_mod_cast (by omega : q.natDegree ≠ 0),
      inv_ne_zero hlc, ?_⟩
    rw [inv_eq_one_div, Differential.logDeriv_div _ _ one_ne_zero hlc, Differential.logDeriv_one]
    simp only [Differential.logDeriv]
    change (q.coeff q.natDegree)′ + _ = 0 at h0
    rw [← leadingCoeff] at h0
    field_simp
    push_cast
    linear_combination h0
  refine ⟨hne, le_antisymm ?_ (le_natDegree_of_ne_zero hne)⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_implicitDeriv_C_mul_X, coeff_eq_zero_of_natDegree_lt hN]
  simp

/-- **Lemma 6.3.4 with the bound**, in both regimes of `AnsOk`. -/
theorem boundExp_sound (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a b c : k[X]) (ha : a ≠ 0)
    (ans : ExpLogDerivAns k)
    (hans : b ≠ 0 → a.natDegree = b.natDegree → AnsOk η₀ (-b.leadingCoeff / a.leadingCoeff) ans)
    (B : ℤ) (hB : boundExp η₀ a b c ans = some B)
    (q : k[X]) (hq : a * (𝒟 (C η₀ * X)) q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ B := by
  right
  set n : ℤ := if c = 0 then 0 else
    max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)))
    with hn
  -- what `hB` says about `B`
  have hBn : n ≤ B ∧ (b ≠ 0 → a.natDegree = b.natDegree → ∀ m z, ans = .yes m z → m ≤ B) := by
    dsimp only [boundExp] at hB
    rw [← hn] at hB
    by_cases h1 : b ≠ 0 ∧ a.natDegree = b.natDegree
    · rw [if_pos h1] at hB
      by_cases h2 : ans.yesOk η₀ (-b.leadingCoeff / a.leadingCoeff) = false
      · rw [if_pos h2] at hB; cases hB
      rw [if_neg h2] at hB
      cases ans with
      | yes m z =>
        simp only [Option.some.injEq] at hB; subst hB
        exact ⟨le_max_left _ _, fun _ _ m' z' he => by cases he; exact le_max_right _ _⟩
      | no => simp only [Option.some.injEq] at hB; subst hB; exact ⟨le_rfl, fun _ _ _ _ he => by cases he⟩
      | undecided => simp only [Option.some.injEq] at hB; subst hB; exact ⟨le_rfl, fun _ _ _ _ he => by cases he⟩
    · rw [if_neg h1] at hB
      simp only [Option.some.injEq] at hB; subst hB
      exact ⟨le_rfl, fun hb hab => absurd ⟨hb, hab⟩ h1⟩
  have hn0 : 0 ≤ n := by rw [hn]; split_ifs <;> simp
  rcases Nat.lt_or_ge q.natDegree 1 with hd | hd
  · have : q.natDegree = 0 := by omega
    rw [this]; push_cast; linarith [hBn.1]
  obtain ⟨hDne, hDdeg⟩ := implicitDeriv_exp_natDegree η₀ hη q hd
  have hq0 : q ≠ 0 := by rintro rfl; simp at hd
  have hlcq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hlca : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  set D := (𝒟 (C η₀ * X)) q with hD
  -- the key: a nonzero coefficient of `c` at `M + deg q`, `M = max(deg a, deg b)`
  have key : ∀ M : ℕ, (M : ℤ) = max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)) →
      c.coeff (M + q.natDegree) ≠ 0 → (q.natDegree : ℤ) ≤ B := by
    intro M hM hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have := le_natDegree_of_ne_zero hc
    have : (q.natDegree : ℤ) ≤ n := by
      rw [hn, if_neg hc0, ← hM]; omega
    linarith [hBn.1]
  have haD : (a * D).coeff (a.natDegree + q.natDegree) = a.leadingCoeff * D.coeff q.natDegree := by
    rw [← hDdeg, natDegree_add_coeff_mul]; rfl
  have hbq : b ≠ 0 → (b * q).coeff (b.natDegree + q.natDegree) = b.leadingCoeff * q.leadingCoeff :=
    fun _ => natDegree_add_coeff_mul b q
  by_cases hb : b = 0
  · subst hb
    refine key a.natDegree (by simp) ?_
    rw [← hq, zero_mul, add_zero, haD]
    exact mul_ne_zero hlca hDne
  rcases lt_trichotomy b.natDegree a.natDegree with hlt | heq | hgt
  · refine key a.natDegree (by simp [hb]; omega) ?_
    rw [← hq, coeff_add, haD, natDegree_lt_coeff_mul (by omega), add_zero]
    exact mul_ne_zero hlca hDne
  · have hbq' := hbq hb
    rw [heq] at hbq'
    have hDd : D.coeff q.natDegree =
        (q.leadingCoeff)′ + η₀ * (q.natDegree : k) * q.leadingCoeff := by
      rw [hD, coeff_implicitDeriv_C_mul_X]; rfl
    by_cases h0 : a.leadingCoeff * D.coeff q.natDegree + b.leadingCoeff * q.leadingCoeff = 0
    · rw [hDd] at h0
      have hE : (-b.leadingCoeff / a.leadingCoeff) = ((q.natDegree : ℤ) : k) * η₀ +
          (q.leadingCoeff)′ / q.leadingCoeff := by
        field_simp
        push_cast
        linear_combination -h0
      have hok := hans hb heq.symm
      cases ans with
      | yes m z =>
        obtain ⟨hz, hα⟩ := hok
        have hm := expLogDeriv_m_unique η₀ hη hz hlcq hα hE
        have := hBn.2 hb heq.symm m z rfl
        rw [hm] at this
        exact this
      | no => exact absurd ⟨_, _, hlcq, hE⟩ hok
      | undecided => exact absurd ⟨_, _, hlcq, hE⟩ hok
    · refine key a.natDegree (by simp [hb]; omega) ?_
      rw [← hq, coeff_add, haD, hbq']
      exact h0
  · refine key b.natDegree (by simp [hb]; omega) ?_
    rw [← hq, coeff_add, natDegree_lt_coeff_mul (p := a) (q := D) (by omega), zero_add, hbq hb]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hb) hlcq

omit [CharZero k] in
/-- **An honest `yes` is never rejected** (v4, review 2 M-1(a); failure-site row 14). -/
theorem boundExp_isSome (η₀ : k) (a b c : k[X]) (ans : ExpLogDerivAns k)
    (h : b ≠ 0 → a.natDegree = b.natDegree →
      ans.yesOk η₀ (-b.leadingCoeff / a.leadingCoeff) = true) :
    (boundExp η₀ a b c ans).isSome := by
  dsimp only [boundExp]
  by_cases h1 : b ≠ 0 ∧ a.natDegree = b.natDegree
  · rw [if_pos h1, if_neg (by simp [h h1.1 h1.2])]
    cases ans <;> rfl
  · rw [if_neg h1]; rfl

end Model

end Risch.Exp

