import Risch

/-! # S1 (`structure_radical`) instances and the need for `hT` (ADR 0006 timebox, T3)

S1: on a regular tower, `N·Dv = Du/u` with `N ≠ 0` implies `v + Σ rᵢθᵢ ∈ ℚ`. Each instance
checks S1's hypothesis, then its conclusion with the witnesses `r`, `q` the descent predicts. The
last group shows that the regularity hypothesis is needed: on the irregular `log x, log x²`, the
new constant's square satisfies the hypothesis but not the conclusion. -/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

namespace Risch.StructureS1Test

def B : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
theorem hx : x ≠ 0 := Lvl.x_ne_zero 0
def X : Lvl 1 := Lvl.up x
theorem X_ne : X ≠ 0 := (map_ne_zero _).mpr hx
def t1 : Lvl 1 := Lvl.t 0
def TL : Tower 1 := B.snoc (.log x hx)          -- ℚ(x)(log x)
def TE : Tower 1 := B.snoc (.exp x)             -- ℚ(x)(eˣ)

-- `log x`, `N = 1`, `v = t`, `u = x`: hypothesis, then `r = (−1)`, `q = 0`
#guard decide (((1 : ℤ) : Lvl 1) * TL.D t1 = TL.D X / X)
#guard decide (t1 + combQ ![-1] TL.theta = ((0 : ℚ) : Lvl 1))
#guard !decide (t1 + combQ ![1] TL.theta = ((0 : ℚ) : Lvl 1))          -- wrong sign of `r`

-- `eˣ`, `N = 2`, `v = x/2`, `u = eˣ`: hypothesis, then `r = (−1/2)` (`θ = x`), `q = 0`
#guard decide (((2 : ℤ) : Lvl 1) * TE.D (X / 2) = TE.D t1 / t1)
#guard decide (X / 2 + combQ ![-1 / 2] TE.theta = ((0 : ℚ) : Lvl 1))
#guard !decide (X / 2 + combQ ![-1] TE.theta = ((0 : ℚ) : Lvl 1))       -- `e/N`, not `e`

-- a non-zero `q`: `log x`, `N = 2`, `v = t/2 + 3`, `u = x`: `r = (−1/2)`, `q = 3`
#guard decide (((2 : ℤ) : Lvl 1) * TL.D ((1 / 2 : Lvl 1) * t1 + 3) = TL.D X / X)
#guard decide ((1 / 2 : Lvl 1) * t1 + 3 + combQ ![-1 / 2] TL.theta = ((3 : ℚ) : Lvl 1))

-- `hT` is needed: on the irregular `log x, log x²`, `κ = t₂ − 2t₁` is a new constant;
-- `v = κ²`, `u = 1`, `N = 1` satisfies the hypothesis, but `κ² ∉ span_ℚ{t₁, t₂, 1}`
def T2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
def κ : Lvl 2 := Lvl.t 1 - 2 * Lvl.up t1
#guard decide (((1 : ℤ) : Lvl 2) * T2.D (κ ^ 2) = T2.D 1 / 1)
#guard (spanQ ![T2.theta 0, T2.theta 1, 1] (κ ^ 2)).isNone
-- control: `κ` itself is in that span, so the check can answer yes
#guard (spanQ ![T2.theta 0, T2.theta 1, 1] κ).isSome

end Risch.StructureS1Test
