import Risch.Structure.Switch

/-! ADR 0006's controls (Appendix A and C), moved unchanged from the draft.

Two guards, each ~210 s interpreted (`relNotRat`, a `ℚ`-span check, on a level-3 witness), are in
their own files so they run in parallel: `Test/StructureCheckLift.lean` (`T_lift`) and
`Test/StructureCheckAbove.lean` (an `exp` step above the irregular `T_logx2`). They copy the
definitions they need verbatim from this file, in the same namespace. -/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

/-! ## Controls (pre-sign-off checklist items 2–3, 5) -/

namespace Risch.Adr6Test

open Risch

def kindC {n : ℕ} {T : Tower n} : TowerCheck T → String
  | .regular => "regular"
  | .relation _ => "relation"
  | .failed => "failed"

/-- The witness, as the new constant itself. -/
def relA {n : ℕ} {T : Tower n} : TowerCheck T → Option (Lvl n)
  | .relation w => some w.a
  | _ => none

/-- Is the witness a constant? Decides `T.D a = 0` at the witness's own level. -/
def relConst {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => decide (T.D w.a = 0)
  | _ => false

/-- Is `a` outside `ℚ`? `a ∈ ℚ` iff `a ∈ span_ℚ{1}` (S5). -/
def notRat {n : ℕ} (a : Lvl n) : Bool := (spanQ ![(1 : Lvl n)] a).isNone

/-- Is the witness not rational? -/
def relNotRat {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => notRat w.a
  | _ => false

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def B : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
theorem hx : x ≠ 0 := Lvl.x_ne_zero 0
def X : Lvl 1 := Lvl.up x
def t1 : Lvl 1 := Lvl.t 0
theorem X_ne : X ≠ 0 := (map_ne_zero _).mpr hx

/-! ### D1 and D2 on small cases -/

def TL : Tower 1 := B.snoc (.log x hx)          -- ℚ(x)(log x)
def TE : Tower 1 := B.snoc (.exp x)             -- ℚ(x)(eˣ)
#guard TL.w 0 == 1 / X
#guard TE.w 0 == 1
#guard TL.theta 0 == t1
#guard TE.theta 0 == X
#guard decide (TL.D (TL.theta 0) = TL.w 0)
#guard decide (TE.D (TE.rad 0) = TE.w 0 * TE.rad 0)
-- spanQ: honest yes, honest no, zero target, empty family
#guard (spanQ TL.w (2 / X)).map (fun r => r 0) == some 2
#guard (spanQ TL.w (1 / (X + 1))) == none
#guard (spanQ TE.w (2 * X)).isNone
#guard (spanQ TL.w 0).map (fun r => r 0) == some 0
#guard (spanQ (k := 0) (Fin.elim0) (0 : Lvl 0)).isSome
#guard (spanQ (k := 0) (Fin.elim0) (1 : Lvl 0)).isNone
-- negative control: 1 = x·(1/x), a non-rational multiple of w₀
#guard (spanQ TL.w (1 : Lvl 1)).isNone

/-! ### The control helpers have their own controls -/

#guard notRat t1                                  -- log x is not rational
#guard !notRat (3 : Lvl 1)                        -- 3 is
#guard !notRat (0 : Lvl 1)                        -- 0 is
#guard !notRat (Lvl.up (Lvl.up (1 / 2 : Lvl 0)) : Lvl 2)   -- 1/2, lifted twice, is
#guard !(decide (TL.D t1 = 0))                    -- `relConst`'s test rejects a non-constant
#guard !(relConst (checkTower TL)) && !(relNotRat (checkTower TL))   -- `regular` gives false

/-! ### D3: negative controls (irregular). Each checks the exact witness `a`, that `D a = 0`
(decided at its level), and that `a ∉ ℚ` (v3, review of the controls) -/

-- exp 0: t′ = 0; r is empty, so N = 1, z = 1, a = t
def T_exp0 : Tower 1 := B.snoc (.exp 0)
#guard relA (checkTower T_exp0) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (checkTower T_exp0) && relNotRat (checkTower T_exp0)
-- log 1: t′ = 0; r is empty, so v = 0, a = t
def T_log1 : Tower 1 := B.snoc (.log 1 one_ne_zero)
#guard relA (checkTower T_log1) == some (Lvl.t 0 - Lvl.up 0)
#guard relConst (checkTower T_log1) && relNotRat (checkTower T_log1)
-- exp c, c ∈ ℚ: t′ = 0; a = t
def T_expc : Tower 1 := B.snoc (.exp 3)
#guard relA (checkTower T_expc) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (checkTower T_expc) && relNotRat (checkTower T_expc)
-- log x, log x²: κ = t₂ − 2t₁ (Test/IrregularTower.lean)
def T_logx2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
#guard relA (checkTower T_logx2) == some (Lvl.t 1 - Lvl.up (2 * t1))
#guard relConst (checkTower T_logx2) && relNotRat (checkTower T_logx2)
-- log x, log x (a repeated step): t₂ − t₁
def T_logxx : Tower 2 := TL.snoc (.log X X_ne)
#guard relA (checkTower T_logxx) == some (Lvl.t 1 - Lvl.up t1)
#guard relConst (checkTower T_logxx) && relNotRat (checkTower T_logxx)
-- exp x, exp(x/2): t₂²/t₁
def T_exphalf : Tower 2 := TE.snoc (.exp (X / 2))
#guard relA (checkTower T_exphalf) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
#guard relConst (checkTower T_exphalf) && relNotRat (checkTower T_exphalf)
-- exp x, exp(−x): t₂·t₁ (a negative exponent)
def T_expneg : Tower 2 := TE.snoc (.exp (-X))
#guard relA (checkTower T_expneg) == some (Lvl.t 1 ^ 1 / Lvl.up (t1 ^ (-1 : ℤ)))
#guard relConst (checkTower T_expneg) && relNotRat (checkTower T_expneg)
-- log x, exp(log x): t₂/x
def T_explog : Tower 2 := TL.snoc (.exp t1)
#guard relA (checkTower T_explog) == some (Lvl.t 1 / Lvl.up X)
#guard relConst (checkTower T_explog) && relNotRat (checkTower T_explog)
-- log x, exp(log(x)/2): t₂²/x (the review's example)
def T_explog2 : Tower 2 := TL.snoc (.exp (t1 / 2))
#guard relA (checkTower T_explog2) == some (Lvl.t 1 ^ 2 / Lvl.up X)
#guard relConst (checkTower T_explog2) && relNotRat (checkTower T_explog2)
-- exp x, log(eˣ): t₂ − x
def T_logexp : Tower 2 := TE.snoc (.log t1 (Lvl.t_ne_zero 0))
#guard relA (checkTower T_logexp) == some (Lvl.t 1 - Lvl.up X)
#guard relConst (checkTower T_logexp) && relNotRat (checkTower T_logexp)
-- an irregular step below a regular one: the witness is lifted
def T_lift : Tower 3 := T_logx2.snoc (.exp (Lvl.up (Lvl.up x)))
#guard relA (checkTower T_lift) == some (Lvl.up (Lvl.t 1 - Lvl.up (2 * t1)))
-- (`relConst`/`relNotRat` of this witness: `Test/StructureCheckLift.lean`, ~210 s)

/-! ### Rule 9b: forged span results fed to the step logic give `failed`, never `relation` (v3)

`stepFrom` is the step logic with the span answer as an argument. The honest `r` is shown first in
each group, then the forgeries: wrong value, zero, wrong sign, and a forged "yes" on a regular
step. -/

-- log x², over log x: honest r = 2
#guard relA (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2])) == some (Lvl.t 1 - Lvl.up (2 * t1))
#guard relConst (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2]))
#guard relNotRat (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2]))
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![3])) == "failed"
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![0])) == "failed"
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![-2])) == "failed"
-- exp(x/2), over eˣ: honest r = 1/2
#guard relA (stepFrom TE (.exp (X / 2)) (some ![1 / 2])) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
#guard relConst (stepFrom TE (.exp (X / 2)) (some ![1 / 2]))
#guard relNotRat (stepFrom TE (.exp (X / 2)) (some ![1 / 2]))
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![1])) == "failed"
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![0])) == "failed"
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![-1 / 2])) == "failed"
-- forged "yes" on regular steps
#guard kindC (stepFrom TL (.log (X + 1) (by decide +kernel)) (some ![1])) == "failed"
#guard kindC (stepFrom TE (.exp (X ^ 2)) (some ![2])) == "failed"
#guard kindC (stepFrom B (.exp x) (some Fin.elim0)) == "failed"       -- empty r, target 1
#guard kindC (stepFrom B (.log x hx) (some Fin.elim0)) == "failed"    -- empty r, target 1/x
-- the honest empty-r case still gives `relation` (exp 0, log 1)
#guard relA (stepFrom B (.exp 0) (some Fin.elim0)) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (stepFrom B (.exp 0) (some Fin.elim0)) && relNotRat (stepFrom B (.exp 0) (some Fin.elim0))
#guard relA (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0)) == some (Lvl.t 0 - Lvl.up 0)
#guard relConst (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0)) &&
  relNotRat (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0))

/-! ### S0c/S0d at `z = 0` (v3: `hz` dropped): the witness is `0`, and so is `tᴺ/0` -/

#guard expWitness 3 (0 : Lvl 0) == 0
#guard expWitness 3 (0 : Lvl 0) == Lvl.t 0 ^ 3 / Lvl.up 0
#guard expWitness 2 (0 : Lvl 1) == Lvl.t 1 ^ 2 / Lvl.up 0
#guard expWitness 2 (X + 1) == Lvl.t 1 ^ 2 / Lvl.up (X + 1)   -- an honest z
#guard expWitness 0 (X + 1) == 1 / Lvl.up (X + 1)             -- N = 0
-- `RatFn.ofPoly_isReduced` on the polynomials `expWitness` builds, including the zero one
#guard decide (RatFn.ofPoly (CompPoly.CPolynomial.monomial 3 (0 : Lvl 0))).IsReduced
#guard decide (RatFn.ofPoly (CompPoly.CPolynomial.monomial 2 ((X + 1)⁻¹ : Lvl 1))).IsReduced

/-! ### D3: honest controls (regular) -/

#guard kindC (checkTower B) == "regular"
#guard kindC (checkTower TL) == "regular"
#guard kindC (checkTower TE) == "regular"
-- log x, log(x+1)
def T_logx1 : Tower 2 := TL.snoc (.log (X + 1) (by decide +kernel))
#guard kindC (checkTower T_logx1) == "regular"
-- exp x, exp(x²)
def T_expx2 : Tower 2 := TE.snoc (.exp (X ^ 2))
#guard kindC (checkTower T_expx2) == "regular"
-- exp x, log(eˣ + 1) (log over exp)
def T_logexp1 : Tower 2 := TE.snoc (.log (t1 + 1) (by decide +kernel))
#guard kindC (checkTower T_logexp1) == "regular"
-- log x, xˣ = exp(x·log x)
def T_xx : Tower 2 := TL.snoc (.exp (X * t1))
#guard kindC (checkTower T_xx) == "regular"

/-! ### Item 2, outside the call-site shape: `stepCheck` over an irregular tower

`stepCheck_spec` assumes the tower below is regular. Over `T_logx2` (irregular) the step
`exp x` alone looks regular, although the extended tower is not: the hypothesis is needed, and
`checkTower` never asks `stepCheck` above an irregular level. -/
#guard kindC (stepCheck T_logx2 (.exp (Lvl.up X))) == "regular"
#guard relA (checkTower (T_logx2.snoc (.exp (Lvl.up X)))) == some (Lvl.up (Lvl.t 1 - Lvl.up (2 * t1)))
#guard relConst (checkTower (T_logx2.snoc (.exp (Lvl.up X))))
-- (`relNotRat` of this witness: `Test/StructureCheckAbove.lean`, ~210 s)

/-! ### Path test (checklist item 5): `rischV` on the irregular tower of `Test/IrregularTower.lean`
answers `invalidTower`; on a regular tower it is `risch`. -/

def κ : Lvl 2 := Lvl.t 1 - 2 * Lvl.up t1
#guard kind (risch' T_logx2 (κ / (Lvl.up X + 1))) == "notElementary"    -- v1's wrong answer (the unchecked run; since the switch `risch` is `rischV`)
#guard kind (risch T_logx2 (κ / (Lvl.up X + 1))) == "invalidTower"      -- `risch` after the switch
#guard kind (rischV T_logx2 (κ / (Lvl.up X + 1))) == "invalidTower"     -- fixed
#guard kind (rischV TL t1) == "integral"                                -- ∫ log x
#guard kind (rischV TE (Lvl.t 0 / X)) == "notElementary"                 -- ∫ eˣ/x

/-! ### Descent stages (v5): instances of the stage statements' hypotheses and conclusions

Each group checks one instance: S1's hypothesis at level `n+1`, then the stated conclusion's
descended equation with the witnesses the statement predicts. A negative control with a wrong
sign shows the check can fail. -/

-- exp_step_descent on `eˣ`, `N = 2`, `v = x/2`, `u = eˣ`: predicts `v₀ = x/2`, `w = 1`, `e = 1`
#guard decide (((2 : ℤ) : Lvl 1) * TE.D (X / 2) = TE.D t1 / t1)
#guard decide (((2 : ℤ) : Lvl 0) * B.D (x / 2 - (((1 : ℚ) / (2 : ℤ) : ℚ) : Lvl 0) * x) = B.D 1 / 1)
#guard !decide (((2 : ℤ) : Lvl 0) * B.D (x / 2 - (((-1 : ℚ) / (2 : ℤ) : ℚ) : Lvl 0) * x) =
  B.D 1 / 1)                                                       -- wrong sign of `e`
-- exp_step_descent with a nontrivial `w` and `v₀`: tower `log x, eˣ`, `N = 1`,
-- `v = up(t₁ + X)` (= log x + x), `u = up X · t₂` (= x·eˣ): `Dv = 1/x + 1 = Du/u`. Predicts
-- `v₀ = t₁ + X`, `w = X`, `e = 1`: `D(t₁ + X − X) = 1/x = D X / X`
def T_le : Tower 2 := TL.snoc (.exp X)
#guard decide (T_le.D (Lvl.up (t1 + X)) = T_le.D (Lvl.up X * Lvl.t 1) / (Lvl.up X * Lvl.t 1))
#guard decide (((1 : ℤ) : Lvl 1) * TL.D (t1 + X - (((1 : ℚ) / (1 : ℤ) : ℚ) : Lvl 1) * X) =
  TL.D X / X)
#guard !decide (((1 : ℤ) : Lvl 1) * TL.D (t1 + X - (((0 : ℚ) / (1 : ℤ) : ℚ) : Lvl 1) * X) =
  TL.D X / X)                                                      -- `e = 0` is wrong
-- log_step_descent on `log x`, `N = 2`, `v = t/2`, `u = x`: predicts `c = 1/2`, `v₀ = 0`,
-- `u₁ = x`, `M = 2·2 = 4`, `u₀ = x²·x^{−2} = 1`
#guard decide (((2 : ℤ) : Lvl 1) * TL.D ((1 / 2 : Lvl 1) * t1) = TL.D X / X)
#guard decide ((((2 : ℤ) * 2 : ℤ) : Lvl 0) * B.D 0 =
  B.D (x ^ (2 : ℤ) * x ^ (-((2 : ℤ) * 1))) / (x ^ (2 : ℤ) * x ^ (-((2 : ℤ) * 1))))
#guard !decide ((((2 : ℤ) * 2 : ℤ) : Lvl 0) * B.D 0 =
  B.D (x ^ (2 : ℤ) * x ^ ((2 : ℤ) * 1)) / (x ^ (2 : ℤ) * x ^ ((2 : ℤ) * 1)))   -- wrong sign
-- log_step_descent with `v₀ ≠ 0` one level down: tower `eˣ, log(x)`, `N = 1`,
-- `v = 2·t₂ + up X` (`X` = x lifted), `u = x²·eˣ`: `Dv = 2/x + 1 = Du/u`. Predicts `c = 2`,
-- `v₀ = x`, `u₁ = x²·eˣ`, `M = 1`, `u₀ = x²·eˣ·x^{−2} = eˣ`: `D x = 1 = D(eˣ)/eˣ`
def T_el : Tower 2 := TE.snoc (.log X X_ne)
#guard decide (T_el.D (2 * Lvl.t 1 + Lvl.up X) =
  T_el.D (Lvl.up (X ^ 2 * t1)) / Lvl.up (X ^ 2 * t1))
#guard decide ((((1 : ℤ) * 1 : ℤ) : Lvl 1) * TE.D X =
  TE.D ((X ^ 2 * t1) ^ (1 : ℤ) * X ^ (-((1 : ℤ) * 2))) /
    ((X ^ 2 * t1) ^ (1 : ℤ) * X ^ (-((1 : ℤ) * 2))))
-- combQ_snoc_theta on `log x, log x²` with `r = (3)`, `c = −1`
#guard combQ (Fin.snoc (![3] : Fin 1 → ℚ) (-1) : Fin 2 → ℚ) T_logx2.theta ==
  Lvl.up (combQ ![3] TL.theta) + ((-1 : ℚ) : Lvl 2) * T_logx2.theta (Fin.last 1)
-- … and on `eˣ, exp(x/2)` (an exp top step: `θ` is `up b`)
#guard combQ (Fin.snoc (![1 / 2] : Fin 1 → ℚ) 5 : Fin 2 → ℚ) T_exphalf.theta ==
  Lvl.up (combQ ![1 / 2] TE.theta) + ((5 : ℚ) : Lvl 2) * T_exphalf.theta (Fin.last 1)
#guard T_exphalf.theta (Fin.last 1) == Lvl.up (X / 2)
#guard T_logx2.theta (Fin.last 1) == Lvl.t 1

end Risch.Adr6Test
