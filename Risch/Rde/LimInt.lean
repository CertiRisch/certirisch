import Risch.Rde.Param
import Risch.Rde.SpecialPrim

/-!
# The limited-integration path: stages (ADR 0005, P9; signed off 2026-11-02)

Bronstein §7.1–7.2 on the path of IntegratePrimitive over log towers (`f = 0`).
* `limIntNormalDenom_sound`: the parametric normal denominator with `f = 0` (Thm 7.1.1 /
  Thm 7.2.1(i), pp.218, 246). With `f = 0`, `h = gcd(e_n, De_n)` is Thm 7.2.1's `h_n`, and no
  weak-normality hypothesis is needed. Exact, with `q ↦ q/h`.
-/

namespace Risch.Rde

open Polynomial WithZero
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-- Witnesses for the parametric normal denominator (Thm 7.1.1, p.218): the splittings of `den f`
and of a common multiple `e` of the `gᵢ` denominators (`e ≠ 0`, quotients checked), the gcds
`c₀, c₁, c₂`, and `h` with `c₁ = h·c₂`. -/
structure ParamNormalDenomEv (k : Type*) [Field k] (m : ℕ) where
  sd : SplitEv k
  e : k[X]
  qe : Fin m → k[X]
  se : SplitEv k
  c₀ : GcdEv k
  c₁ : GcdEv k
  c₂ : GcdEv k
  h : k[X]

def ParamNormalDenomEv.Check (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) : Prop :=
  ev.e ≠ 0 ∧ ev.sd.Check η f.denom ∧ (∀ i, ev.e = (g i).denom * ev.qe i) ∧ ev.se.Check η ev.e ∧
    ev.c₀.Check ev.sd.dn ev.se.dn ∧ ev.c₁.Check ev.se.dn ((𝒟 η) ev.se.dn) ∧
    ev.c₂.Check ev.c₀.g ((𝒟 η) ev.c₀.g) ∧ ev.c₁.g = ev.h * ev.c₂.g

/-- **On the limited-integration path** the check also requires a **monic** `h` (option 1). -/
def ParamNormalDenomEv.CheckLI (η : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) : Prop :=
  ev.Check η 0 g ∧ ev.h.Monic

omit [CharZero k] [Differential k] in
/-- A divisor of a unit-valued polynomial has valuation `1`. -/
theorem valuation_eq_one_of_dvd_unit {p : k[X]} (hp : Irreducible p) {a u : k[X]} (hu : IsUnit u)
    (hau : a ∣ u) : valuationAt hp (φ a) = 1 :=
  (valuation_algebraMap_eq_one_iff hp a).mpr fun hpa =>
    hp.not_isUnit (isUnit_of_dvd_unit (hpa.trans hau) hu)

/-- **The local lemma (Thm 7.2.1(i), p.246)**: at every normal irreducible `π`, `ν_π(y·h) ≤ 1` for
every solution of `Dy = Σ cᵢ gᵢ`. A pole of `y` of order `n` gives `Dy` a pole of order `n + 1`,
hence some `gᵢ` and then `e_n` too, and `h` has order `≥ n`. -/
theorem limInt_valuation_mul_h_le_one (η : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) (hev : ev.Check η 0 g) (c : Fin m → k) (_hc : IsConstVec c)
    (y : RatFunc k) (hy : (Δ η) y = ∑ i, algebraMap k (RatFunc k) (c i) * g i)
    {π : k[X]} (hπ : Irreducible π) (hπn : IsNormalPoly η π) :
    valuationAt hπ (y * φ ev.h) ≤ 1 := by
  set ν := valuationAt hπ
  obtain ⟨he0, hsd, hqe, hse, hc0, hc1, hc2, hh⟩ := hev
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul, map_zero]; exact zero_le
  obtain ⟨ey, hey⟩ := exists_valuation_eq_exp hπ hy0
  have hhv : ν (φ ev.h) ≤ 1 := valuation_algebraMap_le_one hπ _
  by_cases hey0 : 0 ≤ ey
  · rw [map_mul, hey]
    exact mul_le_one' (by rw [← exp_zero, exp_le_exp]; omega) hhv
  push Not at hey0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, -ey = (r : ℤ) + 1 := ⟨(-ey - 1).toNat, by omega⟩
  have hDy : ν ((Δ η) y) = exp ((r : ℤ) + 2) :=
    valuation_deriv_of_pole hπ η (not_dvd_implicitDeriv_self hπ hπn) (by rw [hey, hr])
  -- some `gᵢ` has a pole of order `≥ r + 2`
  obtain ⟨i, hi⟩ : ∃ i, exp ((r : ℤ) + 2) ≤ ν (g i) := by
    by_contra hall
    push Not at hall
    have hle : ∀ i, ν (algebraMap k (RatFunc k) (c i) * g i) ≤ exp ((r : ℤ) + 1) := by
      intro i
      rw [map_mul]
      refine (mul_le_of_le_one_left' (valuation_algebraMap_const_le_one hπ _)).trans ?_
      by_cases hg0 : g i = 0
      · rw [hg0, map_zero]; exact zero_le
      obtain ⟨j, hj⟩ := exists_valuation_eq_exp hπ hg0
      have := hall i
      rw [hj, exp_lt_exp] at this
      rw [hj, exp_le_exp]; omega
    have := Valuation.map_sum_le ν (s := Finset.univ) fun i _ => hle i
    rw [← hy, hDy, exp_le_exp] at this
    omega
  -- so `π^{r+2}` divides `den gᵢ`, hence `e`, hence `e_n`
  have hden : ν (φ (g i).denom) ≤ exp (-((r : ℤ) + 2)) := by
    have hgv : ν (g i) ≤ (ν (φ (g i).denom))⁻¹ := by
      conv_lhs => rw [← RatFunc.num_div_denom (g i)]
      rw [map_div₀, div_eq_mul_inv]
      exact mul_le_of_le_one_left' (valuation_algebraMap_le_one hπ _)
    have h1 := hi.trans hgv
    have hd0 : ν (φ (g i).denom) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    obtain ⟨j, hj⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero
      (RatFunc.denom_ne_zero (g i)))
    rw [hj, ← exp_neg, neg_neg, exp_le_exp] at h1
    rw [hj, exp_le_exp]; omega
  have hen0 : ev.se.dn ≠ 0 := by
    intro h0; rw [hse.1, h0, mul_zero] at he0; exact he0 rfl
  have hes : ¬ π ∣ ev.se.ds := fun hdiv =>
    not_isSpecialPoly_of_normal hπ hπn ((SplitEv.sound hse).2.of_dvd hse.2.2.2.2.2 hdiv)
  have hev' : ν (φ ev.se.dn) ≤ exp (-((r : ℤ) + 2)) := by
    have h1 : ν (φ ev.e) ≤ exp (-((r : ℤ) + 2)) := by
      rw [hqe i, map_mul, map_mul]
      exact (mul_le_of_le_one_right' (valuation_algebraMap_le_one hπ _)).trans hden
    rwa [hse.1, map_mul, map_mul, (valuation_algebraMap_eq_one_iff hπ _).mpr hes, one_mul] at h1
  obtain ⟨ε, hε⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero hen0)
  have hεr : (r : ℤ) + 2 ≤ ε := by rw [hε, exp_le_exp] at hev'; omega
  -- `ν(c₁) = exp(−(ε − 1))`, `ν(c₂) = 1`, so `ν(h) = exp(−(ε − 1))`
  have hv1 : ν (φ ev.c₁.g) = exp (-(ε - 1)) := by
    rw [valuation_gcd hπ hc1, hε, valuation_implicitDeriv_poly hπ hπn hen0 hε (by omega)]
    exact max_eq_right (exp_le_exp.mpr (by omega))
  have hdn1 : IsUnit ev.sd.dn := by
    have := hsd.1
    rw [RatFunc.denom_zero] at this
    exact IsUnit.of_mul_eq_one_right ev.sd.ds this.symm
  have hc0u : IsUnit ev.c₀.g := isUnit_of_dvd_unit ⟨ev.c₀.qa, hc0.1⟩ hdn1
  have hv2 : ν (φ ev.c₂.g) = 1 :=
    valuation_eq_one_of_dvd_unit hπ hc0u ⟨ev.c₂.qa, hc2.1⟩
  have hvh : ν (φ ev.h) = exp (-(ε - 1)) := by
    have := congrArg (fun P => ν (φ P)) hh
    simp only [map_mul, hv2, mul_one] at this
    rw [← this, hv1]
  rw [map_mul, hey, hvh, ← exp_add, ← exp_zero, exp_le_exp]
  omega

/-- **The parametric normal denominator on the limited-integration path** (`f = 0`; Thm 7.1.1 and
Cor. 7.1.1, pp.218–219; Thm 7.2.1(i), p.246). Exact, with `T (c, q) = (c, q/h)`. -/
theorem limIntNormalDenom_sound (η : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) (hev : ev.Check η 0 g) :
    PSound (fun x : (Fin m → k) × RatFunc k => ParamRdeSol η 0 g x.1 x.2)
      (fun x : (Fin m → k) × RatFunc k => ParamRdeSolSpecial η (ev.sd.dn * ev.h)
        (φ (ev.sd.dn * ev.h) * 0 - φ (ev.sd.dn * (𝒟 η) ev.h))
        (fun i => φ (ev.sd.dn * ev.h ^ 2) * g i) x.1 x.2)
      (fun x => (x.1, x.2 / φ ev.h)) := by
  obtain ⟨he0, hsd, hqe, hse, hc0, hc1, hc2, hh⟩ := hev
  have hd0 : ev.sd.dn ≠ 0 := by
    intro h0; have := hsd.1; rw [RatFunc.denom_zero, h0, mul_zero] at this
    exact one_ne_zero this
  have hen0 : ev.se.dn ≠ 0 := by
    intro h0; rw [hse.1, h0, mul_zero] at he0; exact he0 rfl
  have hh0 : ev.h ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hh
    rw [hc1.1, hh, zero_mul] at hen0; exact hen0 rfl
  have hh' : φ ev.h ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  have hsum : ∀ c : Fin m → k, φ (ev.sd.dn * ev.h ^ 2) * ∑ i, algebraMap k (RatFunc k) (c i) * g i =
      ∑ i, algebraMap k (RatFunc k) (c i) * (φ (ev.sd.dn * ev.h ^ 2) * g i) := fun c => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rintro ⟨c, y⟩
  constructor
  · rintro ⟨hc, hy⟩
    refine ⟨(c, y * φ ev.h), ⟨hc, ?_, ?_⟩, by simp [mul_div_cancel_right₀ _ hh']⟩
    · apply isSpecialPoly_of_irreducible_factors
      intro π hπ hπd
      by_contra hns
      have hπn : IsNormalPoly η π := by
        by_contra hnn; exact hns (isSpecialPoly_of_irreducible_of_not_normal hπ hnn)
      rw [zero_mul, add_zero] at hy
      exact (valuation_le_one_iff hπ _).mp (limInt_valuation_mul_h_le_one η g ev
        ⟨he0, hsd, hqe, hse, hc0, hc1, hc2, hh⟩ c hc y hy hπ hπn) hπd
    · rw [← hsum]
      exact (normalDenom_eq_iff η 0 _ y hd0 hh0).mp hy
  · rintro ⟨⟨c', q⟩, ⟨hc, -, hq⟩, hT⟩
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    refine ⟨hc, (normalDenom_eq_iff η 0 _ (q / φ ev.h) hd0 hh0).mpr ?_⟩
    rw [div_mul_cancel₀ _ hh', hsum]
    exact hq

end Risch.Rde
