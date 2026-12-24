import Tool.DispCheck

/-!
# ADR 0077 B2: DispCheck's stretch rule

A formula undefined on a whole stretch where the integrand is defined is refused (the lead, 2026-12-23); a formula
undefined only at isolated points is not. The rule applies at a sample point only where the integrand is defined at
the same three points `x`, `x ± 10⁻³` and the formula at none of them.

* **Refused:** `arcsin(x) + 1/x` with the formula valid only for `x > 0`, `x·arcsin(x) + √(1 − x²) + log(x)` (the
  integrand is defined on `−1 < x < 0`, where `log(x)` is not).
* **Honest-input control:** the same with `log|x|` passes.
* **Accepted:** `tan(x/2)` at odd multiples of π, in `(2/√3)·arctan(tan(x/2)/√3)` for `1/(2 + cos(x))`: not a miss.
* **Domain edge:** a point where the integrand is undefined at `x − 10⁻³` is not a miss, even with the formula
  undefined at all three (`√x` near 0); the same formula well inside the domain is one.
-/

open Risch.Tool

namespace Risch.Tool.TestStretch

def src (s : String) : Src := match parse (DispCheck.prep s) with | .ok e => e | .error _ => .num "0"

def f1 : Src := src "asin(x) + 1/x"
def bad1 : String := "x*asin(x) + sqrt(1 - x^2) + log(x)"
def good1 : String := "x*asin(x) + sqrt(1 - x^2) + log|x|"

-- refused: misses on −1 < x < 0 (the sample point −0.61)
#guard DispCheck.stretchMiss (src bad1) f1 "x" (-0.61)
#guard DispCheck.stretchMisses (src bad1) f1 "x" SelfCheck.candidates > 0
#guard !DispCheck.check bad1 f1 "x"
#guard (DispCheck.counts bad1 f1 "x").2 > 0
-- honest-input control: log|x| passes, with no miss
#guard DispCheck.stretchMisses (src good1) f1 "x" SelfCheck.candidates = 0
#guard DispCheck.check good1 f1 "x"
#guard (DispCheck.counts good1 f1 "x").2 = 0

-- accepted: tan(x/2) at odd multiples of π is an isolated point
def f2 : Src := src "1/(2 + cos(x))"
def disp2 : Src := src "(2/sqrt(3))*atan(tan(x/2)/sqrt(3))"
def pi : Float := 3.141592653589793
#guard [-3 * pi, -pi, pi, 3 * pi, 5 * pi].all fun x => !DispCheck.stretchMiss disp2 f2 "x" x
#guard DispCheck.stretchMisses disp2 f2 "x" [-3 * pi, -pi, pi, 3 * pi, 5 * pi] = 0

-- domain edge: the integrand undefined at x − 10⁻³, so not a miss; inside its domain, a miss
def f3 : Src := src "sqrt(x)"
def disp3 : Src := src "log(x - 1)"
#guard !DispCheck.stretchMiss disp3 f3 "x" 0.0005
#guard DispCheck.stretchMiss disp3 f3 "x" 0.5

-- a principal root: the integrand x^(1/3) is NaN for x < 0 (not defined), so the formula's gap there is no miss
def f4 : Src := src "x^(1/3)"
#guard DispCheck.stretchMisses (src "(3/4)*(x^(1/3))^4") f4 "x" SelfCheck.candidates = 0
#guard DispCheck.check "(3/4)*(x^(1/3))^4" f4 "x"

end Risch.Tool.TestStretch
