import Risch

/-!
# ADR 0008, S6: the parser's sugar

`Risch/Build/Parse.lean` (untrusted): numbers read exactly, each sugar rule's expression and its
positivity obligations, and negative controls (bad numbers, unknown functions). `shape` runs the
builder and the checker on the desugared expression (as `Test/BuildShapes.lean`): the five
corpus entries that need sugar (ADR 0008, "Rule 14", the preprocessing entries) build.
-/

open Risch Risch.Build

namespace Risch.Test.BuildParse

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def shape (e : Expr) : String :=
  match build e with
  | .rep c => match repOf e c with
    | .ok o => s!"ok n={o.n}"
    | .error m => s!"rejected: {m}"
  | .report w => match checkReport e w with
    | .ok o => s!"report {kindS o.kind} at {o.pos}"
    | .error m => s!"rejected: {m}"
  | .failed m => s!"failed: {m}"

/-- The desugared expression, or the parser's error. -/
def ds (s : Sugar) : Except String Expr := (desugar s).map (·.expr)

/-- The obligations. -/
def obl (s : Sugar) : Except String (List Expr) := (desugar s).map (·.obligations)

def sh (s : Sugar) : String :=
  match desugar s with
  | .ok p => shape p.expr
  | .error m => s!"parse error: {m}"

open Sugar

/-! ## Numbers, exactly -/

#guard parseNum "3" == some 3
#guard parseNum "-1/2" == some (-1 / 2)
#guard parseNum "-0.1" == some (-1 / 10)
#guard parseNum "2.25" == some (9 / 4)
#guard parseNum "0.123456789" == some (123456789 / 10 ^ 9)
-- negative controls: a zero denominator, too many digits, junk, empty parts
#guard parseNum "1/0" == none
#guard parseNum "0.1234567891" == none
#guard parseNum "1e5" == none
#guard parseNum "--1" == none
#guard parseNum "" == none
#guard parseNum "1." == none
#guard parseNum "/2" == none

/-! ## The rules -/

#guard ds (sub x (num "1")) == .ok (.add .x (.neg (.rat 1)))
#guard ds (div (num "1") x) == .ok (.mul (.rat 1) (.inv .x))
#guard ds (pow x 2) == .ok (.zpow .x 2)
#guard obl (pow x 2) == .ok []
#guard ds (pow x (-3)) == .ok (.zpow .x (-3))
-- a non-integer power: exp(c·log a), obligation a
#guard ds (pow x (1 / 3)) == .ok (.exp (.mul (.rat (1 / 3)) (.log .x)))
#guard obl (pow x (1 / 3)) == .ok [.x]
#guard ds (sqrt (add x (num "1"))) == .ok (.exp (.mul (.rat (1 / 2)) (.log (.add .x (.rat 1)))))
#guard obl (sqrt (add x (num "1"))) == .ok [.add .x (.rat 1)]
-- a power with a non-numeric exponent: exp(b·log a), obligation a
#guard ds (powE (num "2") x) == .ok (.exp (.mul .x (.log (.rat 2))))
#guard obl (powE x x) == .ok [.x]
-- log of a power: c·log a, obligation a (integers included, as the prototype)
#guard ds (log (pow x 2)) == .ok (.mul (.rat 2) (.log .x))
#guard obl (log (pow x 2)) == .ok [.x]
#guard ds (log (sqrt x)) == .ok (.mul (.rat (1 / 2)) (.log .x))
#guard obl (log (sqrt x)) == .ok [.x]
-- a plain log adds no obligation (its condition is the expression's own)
#guard obl (log (add x (num "1"))) == .ok []
-- obligations collect from inside
#guard obl (mul (pow x (1 / 2)) (log (pow (add x (num "1")) (-1)))) ==
  .ok [.x, .add .x (.rat 1)]
-- hyperbolic functions
#guard ds (fn "sinh" x) == .ok (.mul (.rat (1 / 2)) (.add (.exp .x) (.neg (.exp (.neg .x)))))
#guard ds (fn "cosh" x) == .ok (.mul (.rat (1 / 2)) (.add (.exp .x) (.exp (.neg .x))))
#guard ds (fn "sech" x) == .ok (.mul (.rat 2) (.inv (.add (.exp .x) (.exp (.neg .x)))))
#guard obl (fn "tanh" x) == .ok []
-- negative controls: other functions and bad numbers are errors, not guesses
#guard ds (fn "sin" x) == .error "unsupported function sin"
#guard ds (fn "asinh" x) == .error "unsupported function asinh"
#guard ds (add x (num "1/0")) == .error "bad number 1/0"

/-! ## The entries that need sugar build -/

-- R-exp-302: x·e^{−0.1x}
#guard sh (mul x (exp (mul (num "-0.1") x))) == "ok n=1"
-- R-exp-1128: eˣ·sech(eˣ)
#guard sh (mul (exp x) (fn "sech" (exp x))) == "ok n=2"
-- R-log-403: log(tanh x)
#guard sh (log (fn "tanh" x)) == "ok n=2"
-- R-log-408: log(coth x)
#guard sh (log (fn "coth" x)) == "ok n=2"
-- R-log-423: log(cosh(x)²)·sinh x (the log-of-a-power rule, obligation cosh x)
#guard sh (mul (log (pow (fn "cosh" x) 2)) (fn "sinh" x)) == "ok n=2"
#guard obl (mul (log (pow (fn "cosh" x) 2)) (fn "sinh" x)) ==
  .ok [.mul (.rat (1 / 2)) (.add (.exp .x) (.exp (.neg .x)))]
-- H-exp-x-plus-logx: exp(x + log x) gives the hand tower log x, exp(x + t₁) (rule 14, L-4)
#guard sh (exp (add x (log x))) == "ok n=2"
-- a perfect power under its obligation: exp(log(x²)/2) is x for x > 0 (no report)
#guard sh (exp (mul (num "1/2") (log (pow x 2)))) == "ok n=1"
-- its control without the sugar rule (x² read as x·x): a root over a log step
#guard sh (exp (mul (num "1/2") (log (mul x x)))) == "report rootOverLog at 5"

end Risch.Test.BuildParse
