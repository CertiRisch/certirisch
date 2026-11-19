import Risch.Const.CheckSpanK

/-!
# ADR 0039 M2: tests for S10 over `K₀` and the untrusted parameters (LI over `K₀`, the `ConstSpan`
tower check)

* **S10c's evidence:** `(risch T f).toK` and `rischK₀ RunParamsK.ofQ checkQ T f` agree (kinds), on
  regular and irregular log towers over `ℚ` (`rischK₀_ofQ` is the proof).
* **LI over `K₀`** (`limitedIntegrateXK`) on `ℚ(c)(x)`: solvable questions answer `sol` with a
  checked solution, an unsolvable one answers `no`; the answers are the ones today's
  `limitedIntegrateX` gives at `ℚ`.
* **The `ConstSpan` check** (`checkTowerS`) over `ℚ(c)`: regular towers answer `regular`, towers
  with a new constant (including one involving `c`) answer `relation`; at `ℚ` it agrees with
  `checkQ`.
* **The run over `ℚ(c)`** with `dyn`'s stages, `limitedIntegrateXK` and `checkTowerS`: elementary
  integrands answer `integral` (checked certificates), non-elementary ones `notElementary`, an
  irregular tower `invalidTower`; never `unknown` on the regular log towers tried (S10b's shape).
  The `notElementary` guards test the executable run only: no `notElementary` answer over
  `K₀ ≠ ℚ` is reported until `Sound.stage_no` for `dyn`'s stage is proved (the lead, 2026-11-19;
  ADR 0039 §16.3).
-/

namespace Risch.S2.T3
open Risch Risch.Run Risch.S2 Risch.P11b Risch.Rde

def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindCk {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n} :
    TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | .failed => "failed"

def kindLI {k : Type} : LIAnswer k → String
  | .sol .. => "sol" | .no => "no" | .fail => "fail"

/-! ## S10c's evidence at `ℚ` -/

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := LvlK.x_ne_zero 0
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
theorem x1_ne : (u (2 * x0)) ≠ 0 :=
  (map_ne_zero (LvlK.up (K := ℚ) (n := 0))).mpr (mul_ne_zero two_ne_zero x0_ne)
abbrev Tbad : Tower 2 := Tlog.snoc (.log (u (2 * x0)) x1_ne)

def sameQ {n : ℕ} (T : Tower n) (f : Lvl n) : Bool :=
  kindK (risch T f).toK == kindK (rischK₀ RunParamsK.ofQ checkQ T f)

#guard sameQ Tower.base (1 / x0)
#guard sameQ Tower.base (1 / (x0 ^ 2 + 1))
#guard sameQ Tlog t1
#guard sameQ Tlog (1 / t1)
#guard sameQ Tlog (1 / (u x0 * t1))
#guard sameQ Tlog (u (1 / (x0 + 1)) * t1)
#guard sameQ Tbad (LvlK.t 1)
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tbad (LvlK.t 1)) == "invalidTower"
-- non-vacuity of the comparison: different integrands, different kinds
#guard kindK (risch Tlog t1).toK != kindK (rischK₀ RunParamsK.ofQ checkQ Tlog (1 / t1))

/-! ## LI over `K₀` on `ℚ(c)(x)` -/

abbrev c : QT 0 := cvar 0 0
abbrev B : TowerK (QT 0) 0 := TowerK.base
abbrev X : LvlK (QT 0) 0 := LvlK.x 0
abbrev cc (a : QT 0) : LvlK (QT 0) 0 := LvlK.cst 0 a

/-- the answer's check `f = Db + c·w`, `Dc = 0` (what `Total.LI_sol_ok` and IPP need) -/
def liChecked {n : ℕ} (T : TowerK (QT 0) n) (f w : LvlK (QT 0) n) : String :=
  match limitedIntegrateXK T f w with
  | .sol b c' => if f = T.D b + c' * w && T.D c' = 0 then "sol-checked" else "sol-unchecked"
  | .no => "no"
  | .fail => "fail"

-- `c/x = 0' + c·(1/x)`; `1 = x' + 0·(1/x)`; `1/(x+1)` is neither (log(x+1) ∉ ℚ(c)(x) + C·log x)
#guard liChecked B (cc c / X) (1 / X) == "sol-checked"
#guard liChecked B 1 (1 / X) == "sol-checked"
#guard liChecked B (cc c / X + 1) (1 / X) == "sol-checked"
#guard liChecked B (1 / (X + 1)) (1 / X) == "no"
#guard liChecked B (1 / (X + cc c)) (1 / X) == "no"
-- the coefficient found is `c` itself (a constant of `ℚ(c)`, not a rational)
#guard (match limitedIntegrateXK B (cc c / X) (1 / X) with
  | .sol _ c' => c' == cc c | _ => false)
-- at `ℚ`, the same kinds as today's `limitedIntegrateX`
#guard kindLI (limitedIntegrateXK Tower.base (1 / x0) (1 / x0)) ==
  kindLI (limitedIntegrateX Tower.base (1 / x0) (1 / x0))
#guard kindLI (limitedIntegrateXK Tower.base (1 / (x0 + 1)) (1 / x0)) ==
  kindLI (limitedIntegrateX Tower.base (1 / (x0 + 1)) (1 / x0))
#guard kindLI (limitedIntegrateXK Tower.base (1 / (x0 + 1)) (1 / x0)) == "no"

/-! ## The `ConstSpan` tower check over `ℚ(c)` -/

theorem X_ne : X ≠ 0 := LvlK.x_ne_zero 0
theorem c_ne : (c : QT 0) ≠ 0 := LvlK.x_ne_zero (K := ℚ) 0
theorem cX_ne : cc c * X ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr c_ne) X_ne
theorem Xc_ne : X + cc c ≠ 0 := by
  intro h
  have := congrArg (B.D) h
  rw [map_add, StructureK.D_cst, add_zero, StructureK.D_x, map_zero] at this
  exact one_ne_zero this
abbrev TlogC : TowerK (QT 0) 1 := B.snoc (.log X X_ne)
theorem uc_ne : LvlK.up (cc c * X) ≠ 0 := (map_ne_zero _).mpr cX_ne
theorem uXc_ne : LvlK.up (X + cc c) ≠ 0 := (map_ne_zero _).mpr Xc_ne
/-- `log x`, then `log(c·x)`: `log(cx) − log x` is a new constant (irregular over `ℚ(c)`). -/
abbrev TbadC : TowerK (QT 0) 2 := TlogC.snoc (.log (LvlK.up (cc c * X)) uc_ne)
/-- `log x`, then `log(x + c)`: regular. -/
abbrev TgoodC : TowerK (QT 0) 2 := TlogC.snoc (.log (LvlK.up (X + cc c)) uXc_ne)
/-- `exp(c·x)`: regular. -/
abbrev TexpC : TowerK (QT 0) 1 := B.snoc (.exp (cc c * X))

#guard kindCk (checkTowerS B) == "regular"
#guard kindCk (checkTowerS TlogC) == "regular"
#guard kindCk (checkTowerS TgoodC) == "regular"
#guard kindCk (checkTowerS TexpC) == "regular"
#guard kindCk (checkTowerS TbadC) == "relation"
-- at `ℚ`, the same answers as `checkQ`
#guard kindCk (checkTowerS Tbad) == kindCk (checkQ Tbad)
#guard kindCk (checkTowerS Tlog) == kindCk (checkQ Tlog)

/-! ## The run over `ℚ(c)` -/

/-- `dyn`'s stages, LI over `K₀`. -/
def Pc : RunParamsK (QT 0) :=
  RunParamsK.ofFP (FactorProducer.dyn0 (QT 0)) (fun n => FactorProducer.dyn (QT 0) (LvlK (QT 0) n))
    (fun T lc w => limitedIntegrateXK T lc w)

abbrev tC : LvlK (QT 0) 1 := LvlK.t 0
abbrev uC (a : LvlK (QT 0) 0) : LvlK (QT 0) 1 := LvlK.up a

-- base: `∫ c/x = c log x`, `∫ 1/(x² − c)` (a root sum over `ℚ(c)`), `∫ x`
#guard kindK (rischK₀ Pc checkTowerS B (cc c / X)) == "integral"
#guard kindK (rischK₀ Pc checkTowerS B (1 / (X ^ 2 - cc c))) == "integral"
#guard kindK (rischK₀ Pc checkTowerS B X) == "integral"
-- level `log x`: `∫ c/(x log x) = c log log x`, `∫ c·log x / x = (c/2) log² x`,
-- `∫ 1/log x` and `∫ log x/(x + c)` are not elementary
#guard kindK (rischK₀ Pc checkTowerS TlogC (LvlK.cst 1 c / (uC X * tC))) == "integral"
#guard kindK (rischK₀ Pc checkTowerS TlogC (LvlK.cst 1 c * tC / uC X)) == "integral"
#guard kindK (rischK₀ Pc checkTowerS TlogC (1 / tC)) == "notElementary"
#guard kindK (rischK₀ Pc checkTowerS TlogC (uC (1 / (X + cc c)) * tC)) == "notElementary"
-- the irregular tower over `ℚ(c)`: `invalidTower`. The check's answer is tested first (`&&`
-- short-circuits), so a check that wrongly answers `regular` fails here instead of running the
-- integrator on an irregular tower (which does not finish in 30 min: mutant XM20).
#guard kindCk (checkTowerS TbadC) == "relation" &&
  kindK (rischK₀ Pc checkTowerS TbadC (LvlK.t 1)) == "invalidTower"

/-! ## Review P2 (Part 2 v2, H-2): `Sound` quantifies over every `(C, L)` (permanent negative
control, moved here with `Sound` at M2)

An `LI` answering `no` at level 0 only: the run with it answers `notElementary` on the elementary
`∫ (log x + 1) = x·log x`, so `Sound` must exclude it, and it does (`not_sound_P2`: `1 = (x)′ + 0·w`
in a realization of `ℚ(x)`). Today's parameters satisfy `Sound` (`ofQ_sound`, proved). -/

/-- `D(x·log x) = log x + 1`. -/
abbrev fE : Lvl 1 := Tlog.D (LvlK.x 1 * t1)

def lyingLI : {n : ℕ} → (T : TowerK ℚ n) → LvlK ℚ n → LvlK ℚ n → LIAnswer (LvlK ℚ n)
  | 0, _, _, _ => .no
  | _ + 1, T, lc, w => limitedIntegrateX T lc w

def P2 : RunParamsK ℚ := { RunParamsK.ofQ with LI := fun T lc w => lyingLI T lc w }

#guard kindK (rischK₀ P2 checkQ Tlog fE) == "notElementary"
-- honest control: today's parameters answer `integral`
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fE) == "integral"

theorem not_sound_P2 : ¬ RunParamsK.Sound.{0} P2 checkQ := by
  intro hS
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
  apply hS.LI_no Tower.base 1 1 trivial ((isRegularTowerK_rat_iff _).2 IsRegularTower.base) rfl
    (AlgebraicClosure ℚ) L R.toK
  refine ⟨R.ρ (LvlK.x 0), 0, by simp, ?_⟩
  rw [zero_mul, add_zero]
  have h := R.deriv (LvlK.x 0)
  rw [Tower.D_base_x] at h
  exact h

example : RunParamsK.Sound.{0} RunParamsK.ofQ checkQ := RunParamsK.ofQ_sound

end Risch.S2.T3
