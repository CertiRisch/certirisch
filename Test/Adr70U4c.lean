import Tool.Run

/-!
# ADR 0070 U4c (§14.6): tan²x and sec x in textbook form; formulas that jump

- ∫tan²x prints `tan(x) − x`: each root term `c·arctan(tan θ)` (`θ = qx/2`, read exactly from the root sums'
  expansion) is `c·θ − c·π·⌊θ/π + 1/2⌋` (the lead, 2026-12-17); the rest of the answer is rewritten in sin and cos.
  The floor term is kept only if dropping it makes the formula jump where the integrand is continuous.
- ∫sec x prints `log|sec(x) + tan(x)|`: `(1 + t)/(1 − t) = sec x + tan x` for `t = tan(x/2)`.
- **The jump check** (`DispCheck.jumps`): at `x₀ = (2k + 1)π/q`, where `tan(qx/2)` is undefined, a printed formula
  whose one-sided values differ while the integrand is finite is not an antiderivative across `x₀`. The tool then adds
  the `⌊…⌋` term if that removes every jump, and otherwise says where the formula jumps.

Every printed form is checked by DispCheck. **Negative controls:** the jumping t-forms are caught by the jump check,
a removable gap (sec x's t-form) is not a jump, and near-miss rewrites fail DispCheck.
-/

open Risch.Tool

namespace Risch.Tool.TestU4c

def r (s : String) : Outcome := run s
def disp (s : String) : Option String := (r s).display

def src (f : String) : Option Src := match parse f with
  | .ok s => some s
  | .error _ => none

def dc (d f : String) : Bool := match src f with
  | some s => DispCheck.check d s "x"
  | none => false

def jumps (d f : String) (q : ℚ := 1) : List Int := match src f with
  | some s => DispCheck.jumps d s "x" q
  | none => [-99]

/-! ## The lead's two cases -/

#guard disp "tan(x)^2" == some "tan(x) − x"
#guard disp "sec(x)" == some "log|sec(x) + tan(x)|"
-- interval answers: since the trig stopgap proved as printed (rule 14, ADR 0070 §28.31: was unchecked,
-- `Explain.existsChecked`); ADR 0077 B2, rule 14: template 1, "Proved in Lean, exactly as shown, …"
#guard ["tan(x)^2", "sec(x)"].all fun s =>
  (r s).verdict == "integral" && (r s).checked && (r s).main.map (·.thm) == some rAtoms.thm &&
    (r s).toText.contains "Proved in Lean, exactly as shown"
-- tan(x/2) is gone, so the holds line no longer splits at its poles
#guard (r "sec(x)").holds ==
  "Holds on each interval where the integrand and the formula are defined (C may differ on each)."
-- other multiples
#guard disp "sec(2*x)" == some "(1/2)·log|sec(2x) + tan(2x)|"
#guard disp "tan(2*x)^2" == some "(1/2)·tan(2x) − x"
-- U4b's answers are unchanged
#guard disp "tan(x)" == some "−log|cos(x)|"
#guard disp "sec(x)^2" == some "tan(x)"
#guard disp "1/(1+sin(x))" == some "tan(x) − sec(x)"

/-! ## The jump check -/

-- the old tan²x display jumps by 2π at x = π (k = 0) and its translates; tan x − x does not
#guard jumps "−2·tan(x/2)/(tan(x/2)² − 1) − 2·arctan(tan(x/2))" "tan(x)^2" == [-3, -2, -1, 0, 1, 2, 3]
#guard jumps "tan(x) − x" "tan(x)^2" == []
-- a removable gap is not a jump: sec x's t-form is undefined at x = π with equal one-sided limits
#guard jumps "log|tan(x/2) + 1| − log|tan(x/2) − 1|" "sec(x)" == []
#guard jumps "log|sec(x) + tan(x)|" "sec(x)" == []
-- where the integrand is singular there is nothing to jump across: 1/sin x at x = π
#guard jumps "log|tan(x/2)|" "1/sin(x)" == []
-- whole line: the ⌊…⌋ term removes the arctan's jumps (and DispCheck now reads ⌊…⌋)
#guard jumps "(2/√3)·arctan(tan(x/2)/√3)" "1/(2+cos(x))" != []
#guard jumps "(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋" "1/(2+cos(x))" == []
#guard dc "(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋" "1/(2+cos(x))"
-- q ≠ 1: the poles of tan(x) are x = (2k + 1)π/2
#guard jumps "−arctan(tan(x))" "tan(2*x)^2" (2) != []

-- the floor correction: `tan(x) − x − (−π)·⌊…⌋` equals the proved t-form exactly (DispCheck passes either way, the
-- floor's derivative being 0 off its jumps), but it jumps at x = π where tan²x is continuous, so it is dropped
#guard dc "tan(x) − x + π·⌊(x + π)/(2π)⌋" "tan(x)^2"
#guard jumps "tan(x) − x + π·⌊(x + π)/(2π)⌋" "tan(x)^2" != []
#guard !((disp "tan(x)^2").getD "").contains "⌊"

/-! ## Negative controls: near misses fail DispCheck (rule 9) -/

#guard dc "tan(x) − x" "tan(x)^2"
#guard !dc "tan(x) + x" "tan(x)^2"
#guard !dc "tan(x) − 2x" "tan(x)^2"
#guard dc "log|sec(x) + tan(x)|" "sec(x)"
#guard !dc "log|sec(x) − tan(x)|" "sec(x)"
#guard !dc "−log|sec(x) + tan(x)|" "sec(x)"
#guard !dc "log|sec(x) + tan(x)|" "sec(2*x)"

end Risch.Tool.TestU4c
