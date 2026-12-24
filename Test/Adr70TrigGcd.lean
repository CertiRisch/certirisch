import Tool.Run

/-!
# ADR 0022 amendment T2-gcd through the tool: the neighbours of `sin(2x)·cos(3x)` (the lead, 2026-12-19)

Before T2-gcd, `chooseQ` took `q` among the input's multiples, so `sin(2x)·cos(3x)` (multiples 2 and 3, no element
dividing the other) was refused. With `q` the gcd of the multiples it is answered. Each expected antiderivative was
checked by hand with the product-to-sum identities:

- `sin 2x · cos 3x = (sin 5x − sin x)/2`, so `∫ = cos(x)/2 − cos(5x)/10`;
- `cos(x/2) · cos(x/3) = (cos(5x/6) + cos(x/6))/2`, so `∫ = 3·sin(x/6) + (3/5)·sin(5x/6)`;
- `sin 4x · cos 6x = (sin 10x − sin 2x)/2`, so `∫ = cos(2x)/4 − cos(10x)/20`;
- `sin x · sin 2x = (cos x − cos 3x)/2`, so `∫ = sin(x)/2 − sin(3x)/6` (S-T2c's case: answered before, unchanged).

`sin(2x)²·cos(x)` (q = 1 before and after) is answered as before; it took 85 s before `posNonneg` (`Tool.Conditions`).

**Not printed (pre-existing):** when the least `|r|` is negative, `q < 0` and the display cannot print the answer yet; it
is still proved elementary (`notAnswered`, "has an elementary antiderivative"). This was already so for
`sin(−x)·cos(2x)` and `sin(−2x)·cos(4x)` before T2-gcd; `sin(−2x)·cos(3x)` joins them. Guarded as it is today, so a
later display fix changes these pins on purpose (rule 14).
-/

open Risch.Tool

namespace Risch.Tool.TestTrigGcd

def res (s : String) : Result := (run s).toResult "cli"
def anti (s : String) : Option String := (res s).antiderivative.map (·.text)
def verdict (s : String) : String := (res s).verdict

-- the lead's input and its spellings
#guard anti "sin(2*x)*cos(3*x)" == some "(1/2)·cos(x) − (1/10)·cos(5x)"
#guard anti "sin(2x)cos(3x)" == anti "sin(2*x)*cos(3*x)"
#guard anti "sin(2x)* cos(3x)" == anti "sin(2*x)*cos(3*x)"
-- other gcd cases
#guard anti "cos(x/2)*cos(x/3)" == some "3·sin(x/6) + (3/5)·sin(5x/6)"
#guard anti "sin(4*x)*cos(6*x)" == some "(1/4)·cos(2x) − (1/20)·cos(10x)"
-- a negative multiple that is not the least |r|: the sign rule keeps q > 0
#guard anti "sin(2*x)*cos(-3*x)" == some "(1/2)·cos(x) − (1/10)·cos(5x)"
-- answered before T2-gcd: unchanged (S-T2c)
#guard anti "sin(x)*sin(2*x)" == some "(1/2)·sin(x) − (1/6)·sin(3x)"
#guard anti "sin(2*x)^2*cos(x)" == some "(1/2)·sin(x) − (1/12)·sin(3x) − (1/20)·sin(5x)"
-- q < 0: proved elementary, not printed yet (pre-existing for the first two)
#guard verdict "sin(-x)*cos(2*x)" == "notAnswered" && anti "sin(-x)*cos(2*x)" == none
#guard verdict "sin(-2*x)*cos(4*x)" == "notAnswered"
#guard verdict "sin(-2*x)*cos(3*x)" == "notAnswered"
-- (ADR 0077 B2, rule 14: case 3's statement headline; was the refusal message "This integral has an elementary
-- antiderivative (proved in Lean), but …")
#guard ((res "sin(-2*x)*cos(3*x)").toText).startsWith "Read as:  sin(−2x)·cos(3x)\n\n∫ sin(−2x)·cos(3x) dx has an elementary antiderivative, but this version can't print it yet."
-- control: a refused trig input stays refused (x outside the trig functions)
#guard verdict "x*sin(x)^(1/2)" != "integral"

end Risch.Tool.TestTrigGcd
