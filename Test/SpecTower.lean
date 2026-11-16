import Risch.Spec.Tower.Descent
import Risch.Rational.LogDeriv

/-! # ADR 0036 M1 tests: D11's non-vacuity and step controls, the classes' checkers and "Pess fails"
cases (Appendix A's E2c/E3e controls and Appendix B; the `libKind` guards move with E5g at M3). -/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

universe u

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide

/-- **A realization of ℚ(x) with d/dx exists** (v1's `exists_realization` + S21's `realOfRealization`). -/
theorem real_base_nonempty :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L),
      Nonempty (Real (towerLev Tower.base) (AlgebraicClosure ℚ) L) := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ :=
    exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
  exact ⟨L, i1, i2, i3, ⟨realOfRealization R⟩⟩

/-- **Regular control (M1):** `log x` over ℚ(x) is a regular `MonoStep`. -/
theorem logx_mono_regular : (logMono Tower.base x0 x0_ne).Regular :=
  logMono_regular _ _ _ (IsRegularTower.base.snoc_log x0_ne fun v => by
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    rw [hx]; exact Tower.base_D_ne_inv_x v)

/-- The argument `2x` of the second logarithm, at level 1. -/
theorem two_x_ne : Lvl.up (2 * x0) ≠ (0 : Lvl 1) := by
  exact (map_ne_zero _).mpr (mul_ne_zero two_ne_zero x0_ne)

/-- **Irregular control (M1):** `log(2x)` after `log x` is not a regular `MonoStep`: `θ − log x` is
a new constant (`MonoStep.not_regular`, with the witness checked against every lower element). -/
theorem log2x_mono_irregular :
    ¬ (logMono (Tower.base.snoc (.log x0 x0_ne)) (Lvl.up (2 * x0)) two_x_ne).Regular := by
  refine MonoStep.not_regular _ (Lvl.t 1 - Lvl.up (Lvl.t 0) : Lvl 2) ?_ fun b _ hb => ?_
  · show ((Tower.base.snoc (.log x0 x0_ne)).snoc (.log _ two_x_ne)).D
      (Lvl.t 1 - Lvl.up (Lvl.t 0)) = 0
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    have h2 : Tower.base.D (2 * x0) = 2 := by rw [two_mul, map_add, hx]; norm_num
    have hq : (2 : Lvl 0) / (2 * x0) = 1 / x0 := by field_simp [x0_ne]
    rw [map_sub, Tower.D_log_t, Tower.D_up, Tower.D_up, Tower.D_log_t, h2, hx, ← map_div₀, hq,
      sub_self]
  · let b' : Lvl 1 := b
    have hb' : (Lvl.t 1 : Lvl 2) - Lvl.up (Lvl.t 0) = Lvl.up b' := hb
    exact Lvl.t_ne_up (b' + Lvl.t 0) (by rw [map_add, ← hb']; ring)

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)` (Bronstein SI-I Def. 3.4.3,
p.97; via `not_isLogDerivRadical_algebraMap_polynomial`). -/
theorem not_isLogDerivRadical_D_x0 :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsLogDerivRadical (Tower.base.D x0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (Tower.base.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (Tower.base.D x0) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = Frac.toRF (Tower.base.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (Tower.base.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

/-- **Regular control (re-review M2):** `eˣ` over ℚ(x) is a regular `MonoStep`. -/
theorem expx_mono_regular : (expMono Tower.base x0).Regular :=
  expMono_regular _ _ (IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x0)

/-- **Irregular control (re-review M2):** `e^{x+1}` after `eˣ` is not a regular `MonoStep`:
`θ / eˣ` is a new constant (`MonoStep.not_regular`, checked against every lower element). -/
theorem expx1_mono_irregular :
    ¬ (expMono (Tower.base.snoc (.exp x0)) (Lvl.up (x0 + 1))).Regular := by
  have ht0 : (Lvl.t 0 : Lvl 1) ≠ 0 := fun h => Lvl.t_ne_up 0 (by rw [h, map_zero])
  have hu : Lvl.up (Lvl.t 0) ≠ (0 : Lvl 2) := (map_ne_zero _).mpr ht0
  refine MonoStep.not_regular _ (Lvl.t 1 / Lvl.up (Lvl.t 0) : Lvl 2) ?_ fun b _ hb => ?_
  · show ((Tower.base.snoc (.exp x0)).snoc (.exp (Lvl.up (x0 + 1)))).D
      (Lvl.t 1 / Lvl.up (Lvl.t 0)) = 0
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    have h1 : (Tower.base.snoc (.exp x0)).D (Lvl.up (x0 + 1)) = 1 := by
      rw [Tower.D_up, map_add, hx, Derivation.map_one_eq_zero, add_zero, map_one]
    rw [Derivation.leibniz_div, Tower.D_exp_t, h1, Tower.D_up, Tower.D_exp_t, hx]
    simp [mul_comm]
  · let b' : Lvl 1 := b
    have hb' : (Lvl.t 1 : Lvl 2) / Lvl.up (Lvl.t 0) = Lvl.up b' := hb
    exact Lvl.t_ne_up (b' * Lvl.t 0) (by
      rw [map_mul, ← hb', div_mul_cancel₀ _ hu])

/-- **Pess fails** where a solution exists (item 13: a question where `Pess` fails). -/
theorem rde_pess_fails : ¬ LPess.{0} Tower.base (.rde 0 [] 1) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine ⟨emb (AlgebraicClosure ℚ) 0 x0, ?_⟩
  show MD _ Tower.base (emb _ 0 x0) + _ = _
  rw [← emb_D, Tower.D_base_x]; simp [rdeCoeff]

theorem pld_pess_fails : ¬ LPess.{0} Tower.base (.pld 1 1) := by
  intro h
  apply h
  exact ⟨1, 1, one_ne_zero, by simp⟩

/-- **Pess fails** for `li` and `int` too (review M3): `1 = x′ + 0·0`; `∫ 1 = x`. -/
theorem li_pess_fails : ¬ LPess.{0} Tower.base (.li 1 0) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine ⟨emb (AlgebraicClosure ℚ) 0 x0, 0, map_zero _, ?_⟩
  show _ = MD _ Tower.base (emb _ 0 x0) + _
  rw [← emb_D, Tower.D_base_x]; simp

theorem int_pess_fails : ¬ LPess.{0} Tower.base (.int 1) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine (hasElementaryIntegral_of_eq_deriv (v := emb (AlgebraicClosure ℚ) 0 x0) ?_).anyConstants
  show MD _ Tower.base (emb _ 0 x0) = _
  rw [← emb_D, Tower.D_base_x]

/-- **The semantic no is not trivially true** (v3): on a solvable question it is false, for each
implemented class, so a correct strategy cannot answer `none` there. -/
theorem semantic_no_not_ok :
    ¬ LOk.{0} Tower.base (.li 1 0) none ∧ ¬ LOk.{0} Tower.base (.rde 0 [] 1) none ∧
      ¬ LOk.{0} Tower.base (.int 1) none :=
  ⟨li_pess_fails, rde_pess_fails, int_pess_fails⟩

/-- **Realization control:** no realization of level 0 sends `x` to a constant (`deriv`). -/
theorem real_x_not_const {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    (R : Real (towerLev Tower.base) C L) : (R.ρ x0)′ = 1 := by
  have h := R.deriv x0
  have hx : (towerLev Tower.base).D x0 = 1 := Tower.D_base_x
  rw [hx, map_one] at h
  exact h.symm

/-- **`real_x_not_const` is not vacuous** (review M1): a realization of level 0 exists, and it sends
`x` to an element with derivative `1`. -/
theorem real_x_not_const_nonvacuous :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (R : Real (towerLev Tower.base) (AlgebraicClosure ℚ) L), (R.ρ x0)′ = 1 := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ := real_base_nonempty
  exact ⟨L, i1, i2, i3, R, real_x_not_const R⟩


/-! ## "Pess holds" cases (ADR 0036 §7.6; `int`'s remains a stand-in, §12.4) -/

/-- **`rde` Pess holds** (§7.6, through E8): `y′ = 1/x` has no solution in any model. -/
theorem rde_pess_holds : LPess.{u} Tower.base (.rde 0 [] (1 / x0)) := by
  rcases rde_descent_qlog.{u} Tower.base IsRegularTower.base (rdeCoeff Tower.base 0 []) (1 / x0)
    (rdeCoeff_qlog Tower.base 0 []) with ⟨y, hy⟩ | h
  · exfalso
    simp only [rdeCoeff, map_zero, List.map_nil, List.sum_nil, add_zero, zero_mul] at hy
    exact Tower.base_D_ne_inv_x y hy
  · exact h

/-- **`li` Pess holds** (§7.6, through E8): `1/x = b′ + c` has no solution with `c′ = 0`
in any model. -/
theorem li_pess_holds : LPess.{u} Tower.base (.li (1 / x0) 1) := by
  rcases li_descent.{u} Tower.base IsRegularTower.base (1 / x0) 1 with ⟨b, c, hc, he⟩ | h
  · exfalso
    obtain ⟨q, rfl⟩ := IsRegularTower.base c hc
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    apply Tower.base_D_ne_inv_x (b + (q : Lvl 0) * x0)
    rw [map_add, he, Derivation.leibniz, hx, smul_eq_mul, smul_eq_mul, mul_one]
    have : Tower.base.D (q : Lvl 0) = 0 := by
      let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
      exact QLog.deriv_ratCast (k := Lvl 0) q
    rw [this, mul_zero, add_zero]
  · exact h

end Risch.S1


/-! # S1 tests (Appendix B): sanity tests, controls, and the "Pess fails" cases -/
namespace Risch.S1.T
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.B1
open scoped Differential


/-- `ℚ(x)(log x)` and `ℚ(x)(eˣ)`. -/
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)

-- E2 sanity (towers as levels): `x′ = 1`, constants have derivative 0, `(log x)′ = 1/x`, `(eˣ)′ = eˣ`
#guard (towerLev Tower.base).D x0 == 1
#guard (towerLev Tower.base).D (5 : Lvl 0) == 0
#guard (towerLev Tlog).D (LvlK.t 0) == LvlK.up (1 / x0)
#guard (towerLev Texp).D (LvlK.t 0) == LvlK.t 0
-- a non-constant: `x` is not a constant of level 0
#guard (towerLev Tower.base).D x0 != 0

-- E3 checkers: honest positives accepted, wrong positives rejected (item 12/13 controls)
#guard LChk Tower.base (.rde 0 [] 1) (some x0)                      -- y = x solves y′ = 1
#guard !LChk Tower.base (.rde 0 [] 1) (some 1)                     -- y = 1 does not
#guard LChk Tower.base (.rde x0 [] (x0 + 1)) (some x0)            -- g = x′ = 1: y = x solves y′ + y = x + 1
#guard !LChk Tower.base (.rde x0 [] 1) (some x0)                     -- but not y′ + y = 1 (g matters)
#guard LChk Tower.base (.li 1 0) (some (x0, 0))         -- 1 = (x)′ + 0·0
#guard !LChk Tower.base (.li 1 0) (some (0, 0))
#guard !LChk Tower.base (.li 1 1) (some (0, x0))         -- c = x is not a constant
#guard !LChk Tower.base (.li x0 1) (some (0, x0))        -- x = 0′ + x·1 holds, but c = x is not constant
#guard LChk Tower.base (.int 1) (some { v := x0, logs := [], roots := [] })
#guard !LChk Tower.base (.int 1) (some { v := 1, logs := [], roots := [] })
#guard LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 1)          -- 1 = 1·1 + (1)′/1
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 2 1)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.undecided
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 0)          -- `z = 0` rejected (the identity alone holds)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.no                 -- a `no` the oracle did not give (it says yes 1)
#guard LChk Tower.base (.int 0) (some { v := 0, logs := [], roots := [] })
#guard !LChk Tower.base (.int 1) (some { v := x0, logs := [((1 : ℚ), (0 : Lvl 0))], roots := [] })  -- a zero log argument

-- E3 (v3): the semantic no is never accepted, for each implemented class (rule 1: an implementation
-- returning `.ans none` would be passed through and cited, never trusted)
#guard !LChk Tower.base (.li 1 0) none
#guard !LChk Tower.base (.rde 0 [] (1 / x0)) none
#guard !LChk Tower.base (.int 1) none
-- the ℚ-log presentation: `rdeCoeff` computes the coefficient (`x′ + 2·x′/x = 1 + 2/x`), and a zero
-- `hᵢ` contributes nothing
#guard rdeCoeff Tower.base x0 [(2, x0)] == 1 + 2 / x0
#guard rdeCoeff Tower.base 0 [(5, 0)] == 0
#guard LChk Tower.base (.rde x0 [(-1, x0)] x0) (some x0)
#guard !LChk Tower.base (.rde x0 [] x0) (some x0)                  -- the log term matters

/-- **Irregular control (ADR 0034's `irregular_real`, at D11's final universe-polymorphic `Real`):**
an irregular level has a realization; `invalidTower` stays data-level. -/
noncomputable def kConst : Lev :=
  letI : DecidableEq (RatFunc ℚ) := Classical.decEq _
  { E := RatFunc ℚ, D := 0 }

abbrev C0 := AlgebraicClosure (RatFunc ℚ)

theorem irregular_real :
    letI : Differential C0 := ⟨0⟩
    Nonempty (Real kConst C0 C0) ∧
      ∃ a : kConst.E, kConst.D a = 0 ∧ ∀ q : ℚ, a ≠ RatFunc.C q := by
  let _ : Differential C0 := ⟨0⟩
  refine ⟨⟨Real.mk (algebraMap (RatFunc ℚ) C0) ?_ ?_ ?_ ?_⟩, ⟨RatFunc.X, rfl, fun q h => ?_⟩⟩
  · intro a
    change algebraMap (RatFunc ℚ) C0 0 = 0
    exact map_zero _
  · intro c; rfl
  · intro z _; exact ⟨z, rfl⟩
  · refine eq_top_iff.mpr (fun x _ => ?_)
    exact IntermediateField.algebraMap_mem _ x
  · have := congrArg RatFunc.intDegree h
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact one_ne_zero this

end Risch.S1.T
