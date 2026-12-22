import Risch.Build.Builder

/-!
# fastpow F3: `powRatio`'s degree test (the lead, 2026-12-22)

`Risch.Build.powRatio_eq_powRatioD` (`@[csimp]`) makes compiled code test `b·deg v = a·deg h` before each
candidate's `ratOf (vᵇ / hᵃ)`. The reference here is a verbatim copy of `powRatio`'s body (`powRatioOld`), compiled in
this file without the test; the samples are pairs of `Lvl 0` and `Lvl 1` values, related (`v = κ·hᵃᐟᵇ` for several
`a/b`, signed) and unrelated. Controls: the degree test with the wrong sign, and with `a` and `b` swapped, each differ
from the reference on some sample.
-/

namespace Risch.Test.FastPowRatio

open Risch Risch.Build

/-- Verbatim copy of `powRatio`'s body. -/
def powRatioOld {m : ℕ} (h v : Lvl m) : Option ℚ :=
  if h = 0 ∨ v = 0 then none else
  let as : List ℤ := [1, 2, 3, 4, -1, -2, -3, -4]
  let cands := (List.range 4).flatMap fun b => as.map fun a => (a, (b + 1 : ℕ))
  (cands.find? fun ab => (ratOf (v ^ ab.2 / h ^ ab.1)).isSome).map fun ab => (ab.1 : ℚ) / ab.2

/-- A wrong degree test (`sgn = -1`: the sign flipped; `swap`: `a` and `b` exchanged). -/
def powRatioCtl (sgn : ℤ) (swap : Bool) {m : ℕ} (h v : Lvl m) : Option ℚ :=
  if h = 0 ∨ v = 0 then none else
  let as : List ℤ := [1, 2, 3, 4, -1, -2, -3, -4]
  let cands := (List.range 4).flatMap fun b => as.map fun a => (a, (b + 1 : ℕ))
  let dv := topDeg v
  let dh := topDeg h
  (cands.find? fun ab =>
      (if swap then ab.1 * dv == (ab.2 : ℤ) * dh else (ab.2 : ℤ) * dv == sgn * ab.1 * dh) &&
      (ratOf (v ^ ab.2 / h ^ ab.1)).isSome).map
    fun ab => (ab.1 : ℚ) / ab.2

def x : Lvl 0 := Lvl.x 0
def q (r : ℚ) : Lvl 0 := (r : Lvl 0)

/-- `Lvl 0` values: signed powers (with factors) of `1 + x` and of `x/(1 − x)`, an unrelated one, a constant, `0`. -/
def vals0 : List (Lvl 0) :=
  let u := 1 + x
  let w := x / (1 - x)
  [u, q 3 * u ^ 3, q (-2) * u ^ (-2 : ℤ), w, q 5 * w⁻¹, x ^ 2 + 1, q 7, 0]

def t1 : Lvl 1 := Lvl.t 0
def x1 : Lvl 1 := Lvl.x 1
/-- `Lvl 1` values: signed powers (with factors) of `t` and of `t + x`, and `x`. -/
def vals1 : List (Lvl 1) :=
  [t1, (2 : Lvl 1) * t1 ^ 3, t1 + x1, (t1 + x1) ^ (-2 : ℤ), x1]

def agree {m : ℕ} (f g : Lvl m → Lvl m → Option ℚ) (vs : List (Lvl m)) : Bool :=
  vs.all fun h => vs.all fun v => f h v == g h v

-- the compiled `powRatio` (through the `@[csimp]`) against the verbatim body
#guard agree powRatio powRatioOld vals0
#guard agree powRatio powRatioOld vals1
-- the samples are not vacuous: some related pairs (and some unrelated) on each level
#guard (vals0.flatMap fun h => vals0.filterMap fun v => powRatioOld h v).length ≥ 8
#guard (vals1.flatMap fun h => vals1.filterMap fun v => powRatioOld h v).length ≥ 4
#guard powRatio (1 + x) (q 3 * (1 + x) ^ 3) = some 3
#guard powRatio ((1 + x) ^ 2) ((1 + x)⁻¹) = some (-1/2)
#guard powRatio (1 + x) (x ^ 2 + 1) = none

/-! ### Controls -/
#guard !(agree (powRatioCtl (-1) false) powRatioOld vals0)
#guard !(agree (powRatioCtl 1 true) powRatioOld vals0)

end Risch.Test.FastPowRatio
