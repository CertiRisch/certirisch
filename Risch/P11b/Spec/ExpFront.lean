import Risch.P11b.Spec.OrdT
import Risch.P11b.Spec.CoreChain
import Risch.Exp.Spec.SpecialDenomSpec
import Risch.Exp.Spec.BoundSpec

/-!
# P11b: the front end of the exp level (`paramExpX0`), in the model

For a solution `y` of `Dy + f·y = Σ cᵢ·gᵢ` (`Dt = η₀·t`, `η₀` not a radical log-derivative, `f`
weakly normalized):
* `nd_exp_param` (ParamRdeNormalDenominator, p.219): `y·h` has no pole at any irreducible `π ≠ t`,
  for any `h` with the π-orders of `hND D E`, where `f.denom = tᵏ·D` and `E` clears the normal
  poles of every `gᵢ`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde Risch.Exp
open scoped Differential

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero k] [Differential k] [DecidableEq k] in
theorem val_const_le_one {π : k[X]} (hπ : Irreducible π) (c : k) :
    valuationAt hπ (algebraMap k (RatFunc k) c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le
  · rw [valuation_algebraMap_const hπ hc]

/-- **ParamRdeNormalDenominator at an exp level, local form.** -/
theorem nd_exp_param (η₀ : k) (hnc : ModelNoNewConstants (C η₀ * X)) (f : RatFunc k)
    (hwn : IsWeaklyNormalized (C η₀ * X) f) {m : ℕ} (g : Fin m → RatFunc k) (c : Fin m → k)
    (y : RatFunc k) (hy : (Δ (C η₀ * X)) y + f * y = ∑ i, algebraMap k (RatFunc k) (c i) * g i)
    (D E : k[X]) (kf : ℕ) (hfd : f.denom = X ^ kf * D) (hE : E ≠ 0)
    (hgE : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X → ∀ i,
      valuationAt hπ (g i) * valuationAt hπ (φ E) ≤ 1)
    (h : k[X]) (hh : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X → ∀ d e : ℤ,
      valuationAt hπ (φ D) = exp (-d) → valuationAt hπ (φ E) = exp (-e) →
      valuationAt hπ (φ h) = exp (-(max (e - 1) 0 - max (min d e - 1) 0)))
    (π : k[X]) (hπ : Irreducible π) (hπX : ¬ π ∣ X) :
    valuationAt hπ (y * φ h) ≤ 1 := by
  have hD : D ≠ 0 := by
    intro h0; have := RatFunc.denom_ne_zero f; rw [hfd, h0, mul_zero] at this; exact this rfl
  have hπn : IsNormalPoly (C η₀ * X) π :=
    (Irreducible.coprime_iff_not_dvd hπ).mpr (not_dvd_implicitDeriv_of_hyperexp η₀ hnc hπ hπX)
  have hXπ : valuationAt hπ (φ X) = 1 := (valuation_algebraMap_eq_one_iff hπ _).mpr hπX
  obtain ⟨d, -, hd⟩ := val_eq_exp_of_ne_zero hπ hD
  obtain ⟨e, he0, he⟩ := val_eq_exp_of_ne_zero hπ hE
  have hδ : valuationAt hπ (φ f.denom) = exp (-d) := by
    rw [hfd, map_mul, map_mul, map_pow, map_pow, hXπ, one_pow, one_mul, hd]
  have hgε : valuationAt hπ (∑ i, algebraMap k (RatFunc k) (c i) * g i) ≤ exp e := by
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' (val_const_le_one hπ _)).trans ?_
    have := hgE π hπ hπX i
    rw [he] at this
    calc valuationAt hπ (g i) = valuationAt hπ (g i) * exp (-e) * exp e := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ 1 * exp e := mul_le_mul_of_nonneg_right this zero_le
      _ = exp e := one_mul _
  refine valuation_mul_le_one_param _ f _ hwn y hy hπ hπn hδ hgε (φ h)
    (valuation_algebraMap_le_one hπ _) fun n hn hne => ?_
  rw [hh π hπ hπX d e hd he, exp_le_exp]
  omega

/-- **ParamRdeSpecialDenomExp (p.221), the bound on the pole at `t`**: if `q = Q/tᵉ` solves
`a·Dq + b·q = Σ cᵢ·Gᵢ`, then `n_s ≤ −e`, where `n_s ≤ n₀` and `n₀` is below every
`ordT Gᵢ − min(0, ordT b)`, and the question's `m` (if any) is at least `n_s`. -/
theorem sd_exp_param (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (ha0 : a.eval 0 ≠ 0)
    (b : RatFunc k) {β : ℕ} (hb : b.denom = X ^ β) {m : ℕ} (c : Fin m → k) (G : Fin m → RatFunc k)
    {γ : ℕ} (hcd : (∑ i, algebraMap k (RatFunc k) (c i) * G i).denom = X ^ γ)
    (q : RatFunc k) {e : ℕ} (hq : q.denom = X ^ e)
    (heq : φ a * (Δ (C η₀ * X)) q + b * q = ∑ i, algebraMap k (RatFunc k) (c i) * G i)
    (n0 nS : ℤ) (hn0 : n0 ≤ 0) (hnS : nS ≤ n0)
    (hG : ∀ i, G i ≠ 0 → n0 + min 0 (ordT b) ≤ ordT (G i))
    (hα : b ≠ 0 → ordT b = 0 → ∀ (m : ℤ) (z : k), z ≠ 0 →
      alphaSD a b = (m : k) * η₀ + z′ / z → nS ≤ m) :
    nS ≤ -(e : ℤ) := by
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [he]; omega
  rcases sd_bound hη a ha0 b _ q hb hcd hq he heq with ⟨hc0, hc⟩ | ⟨hb0, hbt, hz, hal⟩
  · have := ordT_sum_ge c G (n0 + min 0 (ordT b)) hG hc0
    omega
  · exact hα hb0 hbt _ _ hz hal

/-- **ParamRdeBoundDegreeExp (p.229)**, with the question abstracted: every `m` with
`−lc b/lc a = m·η₀ + Dz/z` is at most `B` (as `boundExp_sound`). -/
theorem degBound_exp (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a b c : k[X]) (ha : a ≠ 0) (B : ℤ)
    (hBn : (if c = 0 then 0 else max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ)
      (if b = 0 then 0 else (b.natDegree : ℤ)))) ≤ B)
    (hm : b ≠ 0 → a.natDegree = b.natDegree → ∀ (m : ℤ) (z : k), z ≠ 0 →
      -b.leadingCoeff / a.leadingCoeff = (m : k) * η₀ + z′ / z → m ≤ B)
    (q : k[X]) (hq : a * (𝒟 (C η₀ * X)) q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ B := by
  right
  set n : ℤ := if c = 0 then 0 else
    max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)))
    with hn
  have hn0 : 0 ≤ n := by rw [hn]; split_ifs <;> simp
  rcases Nat.lt_or_ge q.natDegree 1 with hd | hd
  · have : q.natDegree = 0 := by omega
    rw [this]; push_cast; linarith
  obtain ⟨hDne, hDdeg⟩ := implicitDeriv_exp_natDegree η₀ hη q hd
  have hq0 : q ≠ 0 := by rintro rfl; simp at hd
  have hlcq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hlca : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  set D := (𝒟 (C η₀ * X)) q with hD
  have key : ∀ M : ℕ, (M : ℤ) = max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)) →
      c.coeff (M + q.natDegree) ≠ 0 → (q.natDegree : ℤ) ≤ B := by
    intro M hM hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have := le_natDegree_of_ne_zero hc
    have : (q.natDegree : ℤ) ≤ n := by
      rw [hn, if_neg hc0, ← hM]; omega
    linarith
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
      exact hm hb heq.symm _ _ hlcq hE
    · refine key a.natDegree (by simp [hb]; omega) ?_
      rw [← hq, coeff_add, haD, hbq']
      exact h0
  · refine key b.natDegree (by simp [hb]; omega) ?_
    rw [← hq, coeff_add, natDegree_lt_coeff_mul (p := a) (q := D) (by omega), zero_add, hbq hb]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hb) hlcq

end Risch.P11b
