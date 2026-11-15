import Risch.NLM.Reduced
import Risch.Exp.Spec.BaseLevelSpec
import Risch.Rational.LogDeriv
import Risch.Trig.TransferLemmas

/-!
# ADR 0028 stage X3: the front end's guarantees and X-S5

`toG0X_spec` (from `toG0X`'s own checks), Lemma C on `ℚ(x)` (`Core.lvl0_eq_zero_of_D_eq`, from
`logDeriv_ne_algebraMap_polynomial`), and X-S5 (`g0x_side`), Appendix A's statement verbatim.
-/

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential Risch

/-- **Lemma C on `ℚ(x)`** (`Lvl 0`, `d/dx`): `g′ = c·g` with `c ∈ ℚ`, `c ≠ 0`, forces `g = 0`. -/
theorem Core.lvl0_eq_zero_of_D_eq {g : Lvl 0} {c : ℚ} (hc : c ≠ 0)
    (h : Tower.base.D g = (c : Lvl 0) * g) : g = 0 := by
  by_contra hg
  have hg' : Frac.toRF g ≠ 0 := fun h0 => hg (Frac.toRF_injective (h0.trans (Frac.toRF_zero (K := ℚ)).symm))
  apply logDeriv_ne_algebraMap_polynomial (K := ℚ) (Frac.toRF g)
    (r := Polynomial.C c) (Polynomial.C_ne_zero.mpr hc)
  have hD := toRF_D g
  rw [h] at hD
  rw [Differential.logDeriv]
  change ratDerivation (Frac.toRF g) / Frac.toRF g = _
  rw [← monomialDerivation_one]
  have h1 : (1 : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C (1 : ℚ))) := by simp
  rw [h1, ← hD]
  simp only [RatFunc.algebraMap_C]
  have hm : Frac.toRF ((c : Lvl 0) * g) = (c : RatFunc ℚ) * Frac.toRF g := by
    have h1 := map_mul (Frac.toRFHom (K := ℚ)) (c : Lvl 0) g
    have h2 := map_ratCast (Frac.toRFHom (K := ℚ)) c
    exact h1.trans (congrArg₂ (· * ·) h2 rfl)
  rw [hm, mul_div_cancel_right₀ _ hg']
  simp

/-- `chooseQ` on `thetaRs e` returns a nonzero exponent (`linExp?` never yields `0`). -/
theorem Core.chooseQ_ne_zero {e : Expr} {q : ℚ} (h : Trig.chooseQ (thetaRs e) = some q) :
    q ≠ 0 := by
  have hmem := (Trig.chooseQ_spec h).1
  simp only [thetaRs, List.mem_filterMap] at hmem
  obtain ⟨s, -, hs⟩ := hmem
  unfold linExp? at hs
  split at hs
  · cases hs; norm_num
  · split_ifs at hs with h0
    cases hs; exact h0
  · cases hs

/-- What the front end guarantees (from `toG0X`'s own checks): `q` is `chooseQ`'s, `n ≥ 2`,
`a ≠ 0`, `b ≠ 0`. -/
theorem toG0X_spec {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    Trig.chooseQ (thetaRs e) = some P.q ∧ 2 ≤ P.n ∧ P.a ≠ 0 ∧ P.b ≠ 0 := by
  simp only [toG0X, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨q, hq, A, hA, hall, hn, hrest⟩ := h
  split at hrest
  · simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, not_or] at hrest
    obtain ⟨ab, -, ⟨hab1, hab2⟩, hguard, s, -, F, -, hL, hPeq⟩ := hrest
    simp only [pure, Option.some.injEq] at hPeq
    subst hPeq
    exact ⟨hq, Nat.not_lt.mp hn, hab1, hab2⟩
  · cases hrest

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Side : Differential (Lvl 0) := ⟨Tower.base.D⟩

section Statements

open Polynomial

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S5. (F3) and the side conditions for every computed problem**: `n ≥ 2`, `β ≠ 0`,
`b ≠ 0`, `b′ = −nαb − nβ`, and no nonzero `f ∈ ℚ(x)` with `f′ = N·(−nα)·f` (`N ≥ 1`):
`−nα = a′/a + q` with `q ≠ 0` (Lemma C on `f/aᴺ`). -/
theorem g0x_side (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    2 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧
    Tower.base.D P.b = -(P.n : Lvl 0) * alphaOf P * P.b - (P.n : Lvl 0) * betaOf P ∧
    ∀ N : ℕ, 0 < N → ∀ f : Lvl 0,
      Tower.base.D f = (N : Lvl 0) * (-(P.n : Lvl 0) * alphaOf P) * f → f = 0 := by
  obtain ⟨hq, hn2, ha0, hb0⟩ := toG0X_spec hP
  have hq0 : P.q ≠ 0 := Core.chooseQ_ne_zero hq
  have hnK : (P.n : Lvl 0) ≠ 0 := by exact_mod_cast (show P.n ≠ 0 by omega)
  have hqK : (P.q : Lvl 0) ≠ 0 := by exact_mod_cast hq0
  set D := Tower.base.D
  have hα : -(P.n : Lvl 0) * alphaOf P = D P.a / P.a + (P.q : Lvl 0) := by
    simp only [alphaOf, D]; field_simp
  refine ⟨hn2, ?_, hb0, ?_, ?_⟩
  · -- β ≠ 0: otherwise `(b/a)′ = q·(b/a)`
    intro hβ
    have hgb : D (P.b / P.a) = (P.q : Lvl 0) * (P.b / P.a) := by
      have h0 : (D P.a / P.a + (P.q : Lvl 0)) * P.b - D P.b = 0 := by
        have := hβ; simp only [betaOf] at this
        rwa [div_eq_zero_iff, or_iff_left hnK] at this
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
      field_simp at h0
      linear_combination -h0
    exact hb0 ((div_eq_zero_iff.mp (Core.lvl0_eq_zero_of_D_eq hq0 hgb)).resolve_right ha0)
  · -- `b′ = −nαb − nβ`
    simp only [alphaOf, betaOf, D]
    field_simp
    ring
  · -- (F3): `g = f/aᴺ` has `g′ = N·q·g`
    intro N hN f hf
    have hNq : ((N : ℚ) * P.q) ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') hq0
    have hg : D (f / P.a ^ N) = (((N : ℚ) * P.q : ℚ) : Lvl 0) * (f / P.a ^ N) := by
      rw [hα] at hf
      rw [Derivation.leibniz_div, Derivation.leibniz_pow, hf]
      simp only [smul_eq_mul, nsmul_eq_mul]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    have := Core.lvl0_eq_zero_of_D_eq hNq hg
    rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero _ ha0)] at this

end Statements

end G0X

end Risch.NLM
