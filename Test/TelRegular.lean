import Risch

/-!
# `ℚ(x)(eˣ)(log x)` is a regular tower (P11b checklist item 6; lead's request 2026-11-05)

The mixed tower `Tel` of the P11b path tests (`Test/P11bMixed.lean`, `Scripts/SlowTests.lean`,
same definition) is regular, so the P11b headlines are non-vacuous on the new class and its `no`
answers follow from `runUW_no` / `risch'_sound` once those are proved (instead of only being
tested).

Proof (P11a's valuation method, `exists_liouville_form_hyperexp`'s first and last steps,
Rosenlicht 1972 §4, Bronstein SI-I Thm 5.1.2 p.130): `ℚ(x)(eˣ)` is regular
(`IsRegularTower.snoc_exp`). For the log step we need `Dv ≠ 1/x` for every `v ∈ ℚ(x)(eˣ)`. If
`Dv = 1/x ∈ ℚ(x)`, then `v` has no pole at any normal irreducible (`valuation_le_one_of_eq`), so
`v = q/tᵏ` (`exists_eq_div_X_pow_of_valuation_le_one`), and `v ∈ ℚ(x)`
(`mem_range_of_deriv_mem_range_of_hyperexp`); but `1/x` is not a derivative in `ℚ(x)`
(`Tower.base_D_ne_inv_x`).
-/

namespace Risch.Test.TelRegular

open Risch Polynomial
open scoped Differential

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)` (as in
`Test/P10cTotality.lean`). -/
theorem not_isLogDerivRadical_D_x :
    letI : Differential (Lvl 0) := ⟨T0.D⟩
    ¬ IsLogDerivRadical (T0.D x) := by
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (T0.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (T0.D x) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * T0.D x) = Frac.toRF (T0.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * T0.D x) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (T0.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

theorem isRegularTower_Texp : IsRegularTower Texp :=
  IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x

/-- **`1/x` is not a derivative in `ℚ(x)(eˣ)`.** -/
theorem Texp_D_ne_inv_x (v : Lvl 1) : Texp.D v ≠ 1 / Lvl.up x := by
  intro hv
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  set β : Lvl 0 := T0.D x
  have hnc : ModelNoNewConstants (C β * X) :=
    modelNoNewConstants_of_hyperexp β not_isLogDerivRadical_D_x
  -- the derivation of `Lvl 1` is the model's
  have hD : Frac.toRF (Texp.D v) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C β * CompPoly.CPolynomial.X))
        (Frac.toRF v) :=
    Frac.toRF_derivation _ v
  have e : algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0)) (C β * X) =
      RatFunc.C β * RatFunc.X := by
    rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  set A : Lvl 0 := 1 / x
  have hA : Frac.toRF (1 / Lvl.up x : Lvl 1) = algebraMap (Lvl 0) (RatFunc (Lvl 0)) A := by
    have hdiv1 : ∀ a b : Lvl 1, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
      fun a b => Frac.toRF_div a b
    have hu : Frac.toRF (Lvl.up x : Lvl 1) = RatFunc.C x := Frac.toRF_C x
    have h1 : Frac.toRF (1 : Lvl 1) = 1 := Frac.toRF_one
    rw [hdiv1, hu, h1, ← RatFunc.algebraMap_eq_C, ← map_one (algebraMap (Lvl 0) (RatFunc (Lvl 0))),
      ← map_div₀]
  have hΔ : monomialDerivation (algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0)) (C β * X))
      (Frac.toRF v) = algebraMap (Lvl 0) (RatFunc (Lvl 0)) A := by
    rw [monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X, ← hD, hv, hA]
  -- no normal poles, so `v = q/tᵏ`
  have h' : algebraMap (Lvl 0) (RatFunc (Lvl 0)) A =
      ∑ i : Empty, algebraMap (Lvl 0) (RatFunc (Lvl 0)) (Empty.elim i) *
        (monomialDerivation (algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0)) (C β * X))
          (Empty.elim i) / Empty.elim i) +
      monomialDerivation (algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0)) (C β * X))
        (Frac.toRF v) := by
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hΔ]
  obtain ⟨q, k, hqk⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX =>
    valuation_le_one_of_eq hp (not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX) A
      (Empty.elim) (Empty.elim) (Frac.toRF v) h'
  -- so `v ∈ ℚ(x)`
  obtain ⟨v₀, hv₀⟩ := mem_range_of_deriv_mem_range_of_hyperexp β hnc q k
    (by rw [← hqk, hΔ]; exact ⟨_, rfl⟩)
  rw [← hqk] at hv₀
  have hA' : A = v₀′ := by
    apply FaithfulSMul.algebraMap_injective (Lvl 0) (RatFunc (Lvl 0))
    rw [← hΔ, ← hv₀, monomialDerivation_algebraMap]
  exact Tower.base_D_ne_inv_x v₀ (hA'.symm.trans rfl)

/-- **`Tel = ℚ(x)(eˣ)(log x)` is regular.** -/
theorem isRegularTower_Tel : IsRegularTower Tel :=
  isRegularTower_Texp.snoc_log _ fun v => by
    change (T0.snoc (.exp x)).D v ≠ (T0.snoc (.exp x)).D (Lvl.up x) / Lvl.up x
    rw [Tower.D_up, show T0.D x = 1 from Tower.D_base_x, map_one]
    exact Texp_D_ne_inv_x v

/-- **Negative control** (rule 9): the same shape with `log eˣ` instead of `log x` is *not*
regular (`log eˣ − x` is a new constant), so the step above uses `u = x` essentially. -/
theorem not_isRegularTower_logExp :
    ¬ IsRegularTower (Texp.snoc (.log (Lvl.t 0) (Lvl.t_ne_zero 0))) := by
  apply not_isRegularTower_snoc_log (v := Lvl.up x)
  change (T0.snoc (.exp x)).D (Lvl.up x) = (T0.snoc (.exp x)).D (Lvl.t 0) / Lvl.t 0
  rw [Tower.D_up, Tower.D_exp_t, show T0.D x = 1 from Tower.D_base_x, map_one, one_mul,
    div_self (Lvl.t_ne_zero 0)]

end Risch.Test.TelRegular
