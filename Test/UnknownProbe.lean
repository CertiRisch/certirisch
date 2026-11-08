import Risch

/-!
# Regression guards from the `unknown` probe (ADR 0007, "D3: open conjecture")

One input per tower shape from `scripts/probe_unknown.py` (the fastest of each), built to make B1
meet a root sum (`x² − 2` in the denominators). `risch` decides each, as the open conjecture
"`risch` never answers `unknown` on regular towers" predicts. The probe's fourth shape (an exp
step over a log over an exp, about 320 s) runs only in the opt-in script.
-/

namespace Risch.UnknownProbe

open Risch Risch.Exp Risch.Run

def k {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral .. => "integral" | .notElementary => "notElementary"
  | .unknown _ => "unknown" | .invalidTower _ => "invalidTower"

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0

-- exp over ℚ(x): ∫ e^{1/(x²−2)} (probe id a0; about 2 s)
def Ta : Tower 1 := T0.snoc (.exp (1 / (x ^ 2 - 2)))
#guard k (risch Ta (Lvl.t 0)) == "notElementary"

-- log over exp: ∫ 1/(log(x²−2)·(x²−2)) over ℚ(x)(eˣ)(log(x²−2)) (probe id b8; about 7 s)
def Te : Tower 1 := T0.snoc (.exp x)
def u : Lvl 1 := Lvl.up (x ^ 2 - 2)
theorem hu : u ≠ 0 := (_root_.map_ne_zero _).mpr (by decide +kernel)
def Tb : Tower 2 := Te.snoc (.log u hu)
def L : Lvl 2 := Lvl.t 1
def X : Lvl 2 := Lvl.up (Lvl.up x)
#guard k (risch Tb (1 / (L * (X ^ 2 - 2)))) == "notElementary"

-- exp over exp: ∫ e^{eˣ/(x²−2)} (probe id c0; about 8 s)
def Tc : Tower 2 := Te.snoc (.exp (Lvl.t 0 / (Lvl.up x ^ 2 - 2)))
#guard k (risch Tc (Lvl.t 1)) == "notElementary"

end Risch.UnknownProbe
