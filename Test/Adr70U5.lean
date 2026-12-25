import Tool.Run

/-!
# ADR 0070 U5 (§8.2, signed off 2026-12-17): symbolic constants

The pins of §8.2's table (display, excluded values, special answers) and its negative controls. Decision 5's status
line on every answer. The numerical checks (D7) run inside the tool at the benchmark's values and a negative set; the
controls below show that they reject wrong formulas for reasons connected to what they test.
-/

open Risch.Tool

namespace Risch.Tool.TestU5

def r (s : String) : Outcome := run s
def txt (s : String) : String := (r s).toText
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

def src (f : String) : Option Src := match parse f with
  | .ok s => some s
  | .error _ => none

/-- The printed form `d`, with the parameters' values `vals`, against the integrand `f` (with the same values). -/
def dcAt (vals : List (String × ℚ)) (d f : String) : Bool := match src f with
  | some s => DispCheck.check (Param.substText vals d) (Param.substSrc vals s) "x"
  | none => false

/-! ## Pins (§8.2's table) -/

#guard has (txt "x^n") "∫ xⁿ dx = x^(n + 1)/(n + 1) + C" || has (txt "x^n") "= x^(n + 1)/(n + 1) + C"
-- (rule 14, the lead 2026-12-24: "n ≠ −1" and a Unicode minus; was "n + 1 ≠ 0" and "At n = -1")
#guard has (txt "x^n") "for all values of n with n ≠ −1" && has (txt "x^n") "At n = −1: log|x|"
#guard (r "exp(a*x)").display == some "exp(a*x)/a"
#guard has (txt "exp(a*x)") "for all values of a with a ≠ 0" && has (txt "exp(a*x)") "At a = 0: x"
#guard (r "1/(x^2+a^2)").display == some "arctan(x/a)/a"
#guard has (txt "1/(x^2+a^2)") "At a = 0: −1/x"
#guard has (txt "1/(x^2-a^2)") "for all values of a with a ≠ 0"
#guard (r "1/(x^2-a^2)").verdict == "integral" && !has ((r "1/(x^2-a^2)").display.getD "") "arctan"
-- the sum over the roots, with the sign note (decision 2), and the special answer at a = 0
#guard has ((r "1/(x^2+a)").display.getD "") "Σ_{"
#guard has (txt "1/(x^2+a)") "depends on the sign of a: logarithms when a < 0, an arctangent when a > 0"
#guard has (txt "1/(x^2+a)") "At a = 0: −1/x"
-- normalized (D1): the same answer as the merged exponential
#guard (r "exp(a*x)*exp(b*x)").display == (r "exp((a+b)*x)").display
#guard has (txt "exp(a*x)*exp(b*x)") "with a + b ≠ 0"
#guard has (txt "1/(a*x+b)") "with a ≠ 0" && has (txt "1/(a*x+b)") "At a = 0: x/b"
-- not elementary for generic n, with the small values where it is (§8.1)
#guard (r "x^n*exp(x)").verdict == "notElementary"
-- the headline is qualified and the note says what "symbolic" means (headline part (1), ADR 0070 §28.11; was
-- "Proved in Lean for n treated as a symbol; particular values can differ." under an unqualified headline)
-- (ADR 0077 B2, rule 14: the lead's text 6; was "For symbolic n, ∫ … is not an elementary function." and "Proved in
-- Lean for n treated as a symbol (…);")
#guard has (txt "x^n*exp(x)") "For a generic n, ∫ x^n·exp(x) dx cannot be written as an elementary formula."
#guard has (txt "x^n*exp(x)") "Proved in Lean, not a failed search, for n treated as a symbol"
#guard has (txt "x^n*exp(x)") "at n = 1, (x − 1)·exp(x)"

-- the status line on every integral answer: ADR 0073's claim (the wiring, ADR 0070 §28.10; was decision 5's "… treated
-- as a symbol; checked numerically …" with the main reading integrateE_sound)
-- (rule 14, the final claim (the lead, 2026-12-24): "exactly as shown" only where the one checker proves the shown
-- formula; otherwise template 2 with `loc_real`'s exception, "away from a discrete set of points"; ADR 0073's reading
-- stays among the readings either way; was template 1 from the route itself)
-- (rule 14, the lead's decision for Preview.4, 2026-12-24: only checkA proves these; 1/(x^2+a), a sum over roots, has no
-- claim and no reading; was template 2 with loc_real for it)
#guard ["x^n", "exp(a*x)", "1/(x^2+a^2)", "1/(a*x+b)"].all fun s =>
  has (txt s) "Proved in Lean, exactly as shown, for" && has (txt s) "for all values of"
#guard has (txt "1/(x^2+a)") "This formula is not proved. It was checked numerically at sample points." && ((r "1/(x^2+a)").main.toList ++ (r "1/(x^2+a)").also).isEmpty

/-! ## Negative controls -/

-- a value outside the excluded set is not re-run, and the generic answer specializes there (so a padded list would
-- be caught); at the excluded value it does not (non-vacuous)
#guard !has (txt "exp(a*x)") "At a = 2"
#guard dcAt [("a", 2)] ((r "exp(a*x)").display.getD "") "exp(a*x)"
#guard !dcAt [("a", 0)] ((r "exp(a*x)").display.getD "") "exp(a*x)"
-- the integrand's own undefined value is reported, not re-run
#guard has (txt "1/(a*x)") "At a = 0 the integrand is undefined." && !has (txt "1/(a*x)") "At a = 0: "
#guard has (txt "log(a*x)") "At a = 0 the integrand is undefined."
-- wrong displays are caught by the check (at the benchmark's value; the right ones pass)
#guard dcAt [("a", 7/5)] "arctan(x/a)/a" "1/(x^2+a^2)"
#guard !dcAt [("a", 7/5)] "(1/a)*arctan(x*a)" "1/(x^2+a^2)"
-- an arctangent for 1/(x² + a) is right at a > 0 and fails at the negative sample: the sign note is honest
#guard dcAt [("a", 7/5)] "arctan(x/sqrt(|a|))/sqrt(|a|)" "1/(x^2+a)"
#guard !dcAt [("a", -3/4)] "arctan(x/sqrt(|a|))/sqrt(|a|)" "1/(x^2+a)"
-- a sign slip
#guard dcAt [("a", 7/5), ("b", 3/2)] "exp((a + b)*x)/(a + b)" "exp(a*x)*exp(b*x)"
#guard !dcAt [("a", 7/5), ("b", 3/2)] "exp((a - b)*x)/(a - b)" "exp(a*x)*exp(b*x)"
-- no arctangent whose argument has x in a denominator (decision 3, restricted)
#guard ["1/(x^2+a^2)", "1/(x^2+a)", "1/(x^2+2*a*x+a^2+1)", "(a*x+b)/(x^2+c)", "x/(x^2+a^2)"].all fun s =>
  ((r s).display.getD "").splitOn "arctan(" |>.drop 1 |>.all fun t =>
    let arg := (t.splitOn ")").head!
    !((arg.splitOn "/").drop 1 |>.any (has · "x"))
-- normalization: x^n·x^m is one power; a merge that would drop a positivity obligation is not made
#guard (r "x^n*x^m").verdict == "integral" && has ((r "x^n*x^m").display.getD "") "x^(n + m + 1)"
#guard !(r "a*sqrt(x)^2").obligations.isEmpty
-- trig with a parameter stays refused, with the trig route's sentence (D1)
#guard (r "a*sin(x)").kind == "unsupported" &&
  (r "a*sin(x)").plainReason == some "Symbolic constants with trigonometric functions are not in this version."

/-! ## Conservativity (checklist 11): inputs without parameters take U1's path unchanged -/

#guard (r "x*exp(x)").route == "integrateExpr" && (r "1/(x^2+1)").route == "integrateExpr"
#guard (r "x*exp(x)").display == some "(x - 1)*exp(x)"

end Risch.Tool.TestU5
