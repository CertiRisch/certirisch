import Tool.Run

/-!
# ADR 0070 U4b (§14.5): special-function names on not-elementary answers

The four approved shapes get a name-only note (`Tool/Special.lean`). The formulas behind the names are checked
numerically, each with a wrong-formula control, by `scripts/check_special_names.py` (same inputs as below).
**Negative controls:** not-elementary integrands outside the four shapes get no note, and an elementary one
never does.
-/

open Risch.Tool

namespace Risch.Tool.TestU4b

def r (s : String) : Outcome := run s

/-- The special-function note of an input, if any. -/
def note (s : String) : Option String :=
  (r s).notes.find? fun n => (n.splitOn "a named special function").length == 2

def named (s name : String) : Bool := note s == some (Explain.special name)

-- the four shapes (the script's inputs)
#guard named "exp(-x^2)" "the error function erf"
#guard named "exp(x^2)" "the imaginary error function erfi"
#guard named "x^2*exp(x^2)" "the imaginary error function erfi"
#guard named "exp(x^3)" "the incomplete gamma function"
#guard named "x*exp(-2*x^3)" "the incomplete gamma function"
#guard named "x^2*exp(x^4)" "the incomplete gamma function"
#guard named "exp(x)/x" "the exponential integral Ei"
#guard named "exp(2*x+1)/(x-3)" "the exponential integral Ei"
#guard named "1/log(x)" "the logarithmic integral li"
#guard named "exp(exp(x))" "the exponential integral Ei, taken at e^x"
-- the same shape written differently: constant factors, e^ syntax, a negated linear factor
#guard named "3*e^(x^2)" "the imaginary error function erfi"
#guard named "2/log(x)" "the logarithmic integral li"
#guard named "exp(-x)/(3*x+1)" "the exponential integral Ei"
-- the note comes after the claim, the definition and the proof line, and every one is notElementary
#guard (r "exp(x^2)").notes == [Explain.notElemShort, Explain.elemDef, Explain.provedShort,
  Explain.special "the imaginary error function erfi"]
#guard ["exp(-x^2)", "exp(x^3)", "exp(x)/x", "1/log(x)", "exp(exp(x))"].all (fun s => (r s).verdict == "notElementary")
-- negative controls: not elementary, but outside the four shapes: no note
#guard (r "exp(x^2)/x").verdict == "notElementary" && note "exp(x^2)/x" == none
#guard (r "exp(x)/(x^2+1)").verdict == "notElementary" && note "exp(x)/(x^2+1)" == none
#guard (r "1/log(x+1)").verdict == "notElementary" && note "1/log(x+1)" == none
#guard (r "exp(x)*log(x)").verdict == "notElementary" && note "exp(x)*log(x)" == none
#guard (r "exp(x)/x^2").verdict == "notElementary" && note "exp(x)/x^2" == none
-- negative control: an elementary integrand of the same look gets no note
#guard (r "x*exp(x^2)").verdict == "integral" && note "x*exp(x^2)" == none
-- the matcher alone: wrong shapes are refused
#guard Special.name? (.exp (.zpow .x 2)) == some "the imaginary error function erfi"
#guard Special.name? (.exp .x) == none
#guard Special.name? (.mul (.exp (.zpow .x 2)) (.inv .x)) == none
#guard Special.name? (.inv (.log (.add .x (.rat 1)))) == none

end Risch.Tool.TestU4b
