import Risch.Build.Expr

/-!
# ADR 0008, S6: the parser's sugar (untrusted)

`Expr` (D1) has `x`, rationals, `+ · −`, inverse, integer powers, `exp` and `log`. Everything
else a source writes is **sugar**, and lives here, outside the signed-off definitions (ADR 0008
A1; scoping note §3.1). Nothing here is trusted: the expression `desugar` returns is what the
checker, `integrateExpr` and every statement are about. What the sugar adds is a claim that the
source means that expression, and the claim may need **positivity obligations** (scoping note
§2.5): `log(aᶜ) = c·log a` and `aᶜ = exp(c·log a)` hold only where `a > 0`. `desugar` lists each
such `a`. In the exp/log meaning, an obligation `a` is the condition `logArg a` (`a ∈ P`), which
`Expr.conditions` of the result already lists, since `log a` is a subterm; the separate list says
which conditions the sugar introduced (the source itself may not mention `log a`).

The rules (those of the prototype `notes/research/tower-construction-proto.py`, `desugar`, which
produced the expressions of ADR 0008's cost runs):
* `a − b = a + (−b)`, `a / b = a·b⁻¹`;
* `aᶜ`, `c` an integer: `zpow a c`; `c` rational, not an integer: `exp(c·log a)`, obligation `a`;
  `√a = a^{1/2}`; `aᵇ` for an exponent `b` that is not a number: `exp(b·log a)`, obligation `a`
  (as the prototype, which rewrote every non-integer power);
* `log(aᶜ)` (`c` rational, integers included, or `√a`): `c·log a`, obligation `a`;
* `sinh a = (eᵃ − e⁻ᵃ)/2`, `cosh a = (eᵃ + e⁻ᵃ)/2`, `tanh a = (eᵃ − e⁻ᵃ)/(eᵃ + e⁻ᵃ)`,
  `coth` its inverse, `sech a = 2/(eᵃ + e⁻ᵃ)`, `csch a = 2/(eᵃ − e⁻ᵃ)`; no obligation;
* numbers: integers, fractions `p/q`, and short decimals (`-0.1`, at most 9 digits after the
  point), read exactly (`-0.1 = −1/10`).
-/

namespace Risch.Build

/-- A source expression, with sugar. Sums and products are binary (a front end folds longer
ones). -/
inductive Sugar where
  | x
  | num (s : String)
  | add (a b : Sugar) | mul (a b : Sugar) | sub (a b : Sugar) | div (a b : Sugar)
  | neg (a : Sugar) | inv (a : Sugar)
  | pow (a : Sugar) (c : ℚ)
  | powE (a b : Sugar)
  | sqrt (a : Sugar)
  | exp (a : Sugar) | log (a : Sugar)
  | fn (name : String) (a : Sugar)
  deriving Repr, Inhabited, DecidableEq

/-- An expression and the positivity obligations its sugar added. -/
structure Parsed where
  expr : Expr
  obligations : List Expr
  deriving Repr

/-- The digits of a natural number, if all are decimal digits (and there is at least one). -/
def natOfDigits? (s : String) : Option ℕ :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

/-- A number: an integer, a fraction `p/q` (`q ≠ 0`) or a short decimal, exactly. -/
def parseNum (s : String) : Option ℚ :=
  let (neg, body) := if s.startsWith "-" then (true, String.ofList (s.toList.drop 1)) else (false, s)
  let sign : ℚ := if neg then -1 else 1
  match body.splitOn "/" with
  | [p, q] => do
      let p ← natOfDigits? p
      let q ← natOfDigits? q
      if q = 0 then none else some (sign * ((p : ℚ) / q))
  | [d] =>
    match d.splitOn "." with
    | [i] => do let i ← natOfDigits? i; some (sign * i)
    | [i, f] => do
        let i ← natOfDigits? i
        let m ← natOfDigits? f
        if f.length > 9 then none else some (sign * (i + (m : ℚ) / 10 ^ f.length))
    | _ => none
  | _ => none

/-- `eᵃ` and `e⁻ᵃ`. -/
def expPair (a : Expr) : Expr × Expr := (.exp a, .exp (.neg a))

/-- The hyperbolic functions, written with `exp`. -/
def hyperbolic (name : String) (a : Expr) : Except String Expr :=
  let (p, m) := expPair a
  let half : Expr := .rat (1 / 2)
  match name with
  | "sinh" => pure (.mul half (.add p (.neg m)))
  | "cosh" => pure (.mul half (.add p m))
  | "tanh" => pure (.mul (.add p (.neg m)) (.inv (.add p m)))
  | "coth" => pure (.mul (.add p m) (.inv (.add p (.neg m))))
  | "sech" => pure (.mul (.rat 2) (.inv (.add p m)))
  | "csch" => pure (.mul (.rat 2) (.inv (.add p (.neg m))))
  | f => throw s!"unsupported function {f}"

/-- `aᶜ` for a rational `c`: an integer power, or `exp(c·log a)` with the obligation `a`. -/
def powQ (a : Expr) (c : ℚ) : Parsed :=
  if c.den = 1 then ⟨.zpow a c.num, []⟩ else ⟨.exp (.mul (.rat c) (.log a)), [a]⟩

/-- **The parser's sugar.** The expression, and the obligations (each `a` must be positive). -/
def desugar : Sugar → Except String Parsed
  | .x => pure ⟨.x, []⟩
  | .num s => match parseNum s with
    | some q => pure ⟨.rat q, []⟩
    | none => throw s!"bad number {s}"
  | .add a b => do
      let a ← desugar a; let b ← desugar b
      pure ⟨.add a.expr b.expr, a.obligations ++ b.obligations⟩
  | .mul a b => do
      let a ← desugar a; let b ← desugar b
      pure ⟨.mul a.expr b.expr, a.obligations ++ b.obligations⟩
  | .sub a b => do
      let a ← desugar a; let b ← desugar b
      pure ⟨.add a.expr (.neg b.expr), a.obligations ++ b.obligations⟩
  | .div a b => do
      let a ← desugar a; let b ← desugar b
      pure ⟨.mul a.expr (.inv b.expr), a.obligations ++ b.obligations⟩
  | .neg a => do let a ← desugar a; pure ⟨.neg a.expr, a.obligations⟩
  | .inv a => do let a ← desugar a; pure ⟨.inv a.expr, a.obligations⟩
  | .pow a c => do
      let a ← desugar a
      let r := powQ a.expr c
      pure ⟨r.expr, a.obligations ++ r.obligations⟩
  | .powE a b => do
      let a ← desugar a; let b ← desugar b
      pure ⟨.exp (.mul b.expr (.log a.expr)), a.obligations ++ b.obligations ++ [a.expr]⟩
  | .sqrt a => do
      let a ← desugar a
      let r := powQ a.expr (1 / 2)
      pure ⟨r.expr, a.obligations ++ r.obligations⟩
  | .exp a => do let a ← desugar a; pure ⟨.exp a.expr, a.obligations⟩
  | .log (.pow a c) => do
      let a ← desugar a
      pure ⟨.mul (.rat c) (.log a.expr), a.obligations ++ [a.expr]⟩
  | .log (.sqrt a) => do
      let a ← desugar a
      pure ⟨.mul (.rat (1 / 2)) (.log a.expr), a.obligations ++ [a.expr]⟩
  | .log a => do let a ← desugar a; pure ⟨.log a.expr, a.obligations⟩
  | .fn name a => do
      let a ← desugar a
      pure ⟨← hyperbolic name a.expr, a.obligations⟩

end Risch.Build
