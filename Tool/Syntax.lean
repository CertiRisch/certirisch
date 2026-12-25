import Risch.Build.Parse

/-!
# ADR 0070 U1: ordinary notation in, `Expr` out, and back (untrusted)

The friendly layer's parser and printer. Nothing here is trusted: what the run receives is the `Expr` that `lower`
returns, and the tool prints that `Expr` back ("read as", `printExpr`) so the user sees what was integrated.

* `parse` reads ordinary notation: `+ - * / ^` (also `**`), parentheses, numbers (integers and short decimals,
  read exactly by `Risch.Build.parseNum`), the variable `x`, `e` (`e^a = exp(a)`, bare `e = exp(1)`), and the
  functions `exp`, `log` (`ln`), `sqrt` (`√`), `inv`, and the hyperbolic ones. Forgiving (ADR 0070 §9): implicit
  multiplication (`2x`, `2(x+1)`, `(x+1)(x-1)`; but `name(…)` for a name that is not a function is refused with a
  suggestion, amendment 5), function application without parentheses for a power-level
  argument (`log x`, `sin x^2 = sin(x^2)`), `**` for `^`, Unicode `·`, `×`, `−`, and an optional `∫ … dx`. The
  "Read as" echo shows how the input was read.
* `lower` translates **exactly as written** (ADR 0070 §5, known debt 48's branch caveat): `a^k` with `k` an integer
  is `zpow`; `a^(p/q)` and `sqrt a` are the principal `exp((p/q)·log a)`, with the obligation `a > 0`; `a^b` with
  `b` not a number is `exp(b·log a)`, obligation `a`. Unlike `Risch.Build.desugar` (ADR 0008 S6), `log(a^c)` is
  **not** rewritten to `c·log a` (that identity holds only for `a > 0`: `log(x²)` is defined for `x < 0`). Literal
  folding, the only other rewrite: `-n` and `p/q` for integer literals `n`, `p`, `q ≠ 0` written directly (not in
  parentheses) are the rational numbers they denote.
* Trigonometric functions and parameters are recognized and refused with the stage that adds them (U4, U5).
* `printExpr` is a right inverse of `parse` then `lower` on every `Expr`: `lower (parse (printExpr e)) = e`
  (the round-trip test, `Test/Adr70RoundTrip.lean`, a gate step).
-/

namespace Risch.Tool

open Risch.Build

/-! ## Tokens -/

inductive Tok where
  | num (s : String)
  | ident (s : String)
  | op (c : Char)        -- one of `+ - * / ^ ( ) ,`
  deriving Repr, BEq, Inhabited

def Tok.show : Tok → String
  | .num s => s | .ident s => s | .op c => c.toString

/-- Unicode spellings accepted for the operators. -/
def normChar (c : Char) : Char :=
  if c == '·' || c == '×' || c == '⋅' then '*'
  else if c == '−' || c == '–' then '-'
  else c

/-- Letters of a name: ASCII letters, `_`, and Greek letters (`π`, `θ`, …). -/
def isNameStart (c : Char) : Bool := c.isAlpha || c == '_' || (0x370 ≤ c.val && c.val ≤ 0x3FF)

/-- A superscript digit's value. -/
def supVal (c : Char) : Option Char :=
  match c with
  | '⁰' => some '0' | '¹' => some '1' | '²' => some '2' | '³' => some '3' | '⁴' => some '4'
  | '⁵' => some '5' | '⁶' => some '6' | '⁷' => some '7' | '⁸' => some '8' | '⁹' => some '9'
  | _ => none

partial def lexAux (cs : List Char) (acc : Array Tok) : Except String (Array Tok) :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    let c := normChar c
    if c.isWhitespace || c == '∫' then lexAux rest acc
    else if c == '√' then lexAux rest (acc.push (.ident "sqrt"))
    -- `∛` is the real cube root (`cbrt`, as typed in ASCII), `∜` the fourth root of a radicand ≥ 0 (the lead, 2026-12-21)
    else if c == '∛' then lexAux rest (acc.push (.ident "cbrt"))
    else if c == '∜' then lexAux rest (acc.push (.ident "∜"))
    -- `⌊u⌋` (the floor, as trigonometric answers print it): read as `floor(u)`, refused by name (the lead, 2026-12-21)
    else if c == '⌊' then lexAux rest ((acc.push (.ident "floor")).push (.op '('))
    else if c == '⌋' then lexAux rest (acc.push (.op ')'))
    -- superscript exponents, as the display prints them (`x²`, `x⁻¹`; the lead, 2026-12-16: the parser reads
    -- back everything the default display prints)
    else if c == '⁻' || c == '⁺' || (supVal c).isSome then
      let neg := c == '⁻'
      let body := if c == '⁻' || c == '⁺' then rest else c :: rest
      let ds := body.takeWhile fun d => (supVal d).isSome
      if ds.isEmpty then throw s!"a superscript sign '{c}' must be followed by superscript digits" else
      let num := String.ofList (ds.filterMap supVal)
      let acc := acc.push (.op '^')
      let acc := if neg then (acc.push (.op '(')).push (.op '-') |>.push (.num num) |>.push (.op ')')
        else acc.push (.num num)
      lexAux (body.drop ds.length) acc
    else if c == '*' && rest.head? == some '*' then lexAux rest.tail (acc.push (.op '^'))
    else if "+-*/^(),".contains c then lexAux rest (acc.push (.op c))
    else if c.isDigit || c == '.' then
      let ds := (c :: rest).takeWhile (fun d => d.isDigit || d == '.')
      let after := (c :: rest).drop ds.length
      -- scientific notation `1e-3`, `2.5E4` (UT-2): read exactly as a power of ten, never as Euler's number
      match after with
      | e :: r1 =>
        if e == 'e' || e == 'E' then
          let (sgn, r2) := match r1 with
            | '-' :: r => ("-", r) | '+' :: r => ("", r) | '−' :: r => ("-", r) | r => ("", r)
          let ex := r2.takeWhile Char.isDigit
          if !ex.isEmpty && !((r2.drop ex.length).head?.any isNameStart) then
            let acc := ((acc.push (.op '(')).push (.num (String.ofList ds))).push (.op '*')
            let acc := ((acc.push (.num "10")).push (.op '^')).push (.op '(')
            let acc := (if sgn = "-" then acc.push (.op '-') else acc).push (.num (String.ofList ex))
            lexAux (r2.drop ex.length) ((acc.push (.op ')')).push (.op ')'))
          else lexAux after (acc.push (.num (String.ofList ds)))
        else lexAux after (acc.push (.num (String.ofList ds)))
      | [] => lexAux after (acc.push (.num (String.ofList ds)))
    else if isNameStart c then
      let ds := (c :: rest).takeWhile (fun d => isNameStart d || d.isDigit)
      lexAux ((c :: rest).drop ds.length) (acc.push (.ident (String.ofList ds)))
    else if c == '|' then
      throw "absolute values |…| are not supported as input yet (a later version will read them where they make sense)"
    else throw s!"unexpected character '{c}'"

def lex (s : String) : Except String (Array Tok) := lexAux s.toList #[]

/-! ## The source tree -/

/-- What the user wrote, before any translation. `paren` records parentheses (they block literal folding). -/
inductive Src where
  | num (s : String)
  | ident (s : String)
  | add (a b : Src) | sub (a b : Src) | mul (a b : Src) | div (a b : Src)
  | neg (a : Src)
  | pow (a b : Src)
  | app (f : String) (a : Src)
  | paren (a : Src)
  /-- `name(…)` with `name` not a known function: refused when lowered (ADR 0070 amendment 5, the lead) -/
  | call (name : String) (a : Src)
  deriving Repr, Inhabited

/-- The function names the parser applies (others are refused with a message). -/
def fnNames : List String :=
  ["exp", "log", "ln", "sqrt", "cbrt", "∜", "inv", "sinh", "cosh", "tanh", "coth", "sech", "csch",
   "sin", "cos", "tan", "cot", "sec", "csc", "asin", "acos", "atan", "arcsin", "arccos", "arctan", "arctanh", "artanh", "atanh", "abs", "floor"]

/-! ## The parser (recursive descent) -/

structure PState where
  toks : Array Tok
  pos : Nat

abbrev P := StateT PState (Except String)

def peek : P (Option Tok) := do let s ← get; pure s.toks[s.pos]?
def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def expect (c : Char) : P Unit := do
  match ← peek with
  | some (.op d) => if d == c then advance else throw s!"expected '{c}', found '{d}'"
  | some t => throw s!"expected '{c}', found '{t.show}'"
  | none => throw s!"expected '{c}' at the end of the input"

/-- The name an inverse written `f⁻¹` (`tan⁻¹`, `tan^-1`) is read under: `tan⁻¹` is `arctan`, input since ADR 0076
§13 (the lead, 2026-12-22), `sin⁻¹` and `cos⁻¹` are `arcsin` and `arccos`, input since §16, and `tanh⁻¹` is `arctanh`
(`arctanhDef`); the others keep their written name (`sinh⁻¹`), refused by name. -/
def invName (f : String) : String :=
  if f == "tan" then "arctan" else if f == "sin" then "arcsin" else if f == "cos" then "arccos" else
  if f == "tanh" then "arctanh" else f ++ "⁻¹"

/-- `atan`, `asin`, `acos`, `atanh` (`artanh`) are read as `arctan`, `arcsin`, `arccos`, `arctanh`: "Read as" shows the one
name. -/
def arcName (f : String) : String :=
  if f == "atan" then "arctan" else if f == "asin" then "arcsin" else if f == "acos" then "arccos" else
  if f == "atanh" || f == "artanh" then "arctanh" else f

mutual
  partial def pExpr : P Src := do
    let mut a ← pTerm
    repeat
      match ← peek with
      | some (.op '+') => advance; a := .add a (← pTerm)
      | some (.op '-') => advance; a := .sub a (← pTerm)
      | _ => break
    pure a

  partial def pTerm : P Src := do
    let mut a ← pUnary
    repeat
      match ← peek with
      | some (.op '*') => advance; a := .mul a (← pUnary)
      | some (.op '/') => advance; a := .div a (← pUnary)
      | some (.num _) | some (.ident _) | some (.op '(') => a := .mul a (← pPower)  -- implicit: `2x`, `2(x+1)`
      | _ => break
    pure a

  partial def pUnary : P Src := do
    match ← peek with
    | some (.op '-') => advance; pure (.neg (← pUnary))
    | some (.op '+') => advance; pUnary
    | _ => pPower

  /-- `a ^ b`, right associative; the exponent may carry a sign (`x^-1`). -/
  partial def pPower : P Src := do
    let a ← pAtom
    match ← peek with
    | some (.op '^') => advance; pure (.pow a (← pUnary))
    | _ => pure a

  partial def pAtom : P Src := do
    match ← peek with
    | some (.num s) => advance; pure (.num s)
    | some (.ident f) =>
      advance
      if f ∈ fnNames then
        match ← peek with
        | some (.op '(') =>
          advance
          let a ← pExpr
          expect ')'
          -- `atan` is read as `arctan`, so "Read as" shows the one name (the lead, 2026-12-22)
          pure (.app (arcName f) a)
        -- `tan⁻¹(x)`, `tan^-1 x`: the inverse function. `tan⁻¹` is read as `arctan` (the lead, 2026-12-22: "Read as"
        -- prints `arctan(…)`, so the reading is unambiguous); the others are kept under the name as written (`sin⁻¹`)
        -- and refused by name when lowered, with a plain reason (the lead, 2026-12-21), until arcsin/arccos are input;
        -- never a parse error
        | some (.op '^') =>
          let st ← get
          let ahead (n : Nat) : List Tok := (st.toks.extract st.pos (st.pos + n)).toList
          let n := if ahead 5 == [.op '^', .op '(', .op '-', .num "1", .op ')'] then 5
            else if ahead 3 == [.op '^', .op '-', .num "1"] then 3 else 0
          -- (the trigonometric and hyperbolic names, as `trigNames ++ hypNames` below)
          let inv := ["sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch"]
          if n == 0 || f ∉ inv then throw s!"'{f}' needs an argument, found '^'" else
          set { st with pos := st.pos + n }
          match ← peek with
          | some (.op '(') =>
            advance
            let a ← pExpr
            expect ')'
            pure (.app (invName f) a)
          | some (.op c) => throw s!"'{f}⁻¹' needs an argument, found '{c}'"
          | none => throw s!"'{f}⁻¹' needs an argument"
          | _ => pure (.app (invName f) (← pPower))
        | some (.op c) => throw s!"'{f}' needs an argument, found '{c}'"
        | none => throw s!"'{f}' needs an argument"
        | _ => pure (.app f (← pPower))       -- `log x`, `sqrt 2`, `sin x^2` = sin(x^2)
      else
        match ← peek with
        | some (.op '(') =>      -- `name(…)`: kept, and refused with a suggestion when lowered
          advance
          let a ← pExpr
          expect ')'
          pure (.call f a)
        | _ => pure (.ident f)
    | some (.op '(') =>
      advance
      let a ← pExpr
      expect ')'
      pure (.paren a)
    | some t => throw s!"unexpected '{t.show}'"
    | none => throw "unexpected end of input"
end

/-- The names that are never variables or parameters (ADR 0070 amendment 5): the reserved constants. -/
def reservedNames : List String := ["e", "i", "pi", "π"]

/-- A trailing differential: the input's last token, `d` followed directly by a name (`dt`, `dx`), after at least
one other token. Only that token is a differential (ADR 0070 amendment 5): `d*x`, `d x` and a non-trailing `dx`
are not. -/
def differential? (toks : Array Tok) : Option String :=
  if toks.size < 2 then none else
  match toks.back? with
  | some (.ident n) =>
    if n.startsWith "d" && n.length ≥ 2 && isNameStart (n.toList[1]!) then some (String.ofList (n.toList.drop 1))
    else none
  | _ => none

/-- **Parse** ordinary notation, and the trailing differential if there is one, as typed (no folding; for "Read as"). -/
def parseRawD (s : String) : Except String (Src × Option String) := do
  let toks ← lex s
  let d := differential? toks
  let toks := if d.isSome then toks.pop else toks
  if toks.isEmpty then throw "empty input"
  let (a, st) ← pExpr.run ⟨toks, 0⟩
  match st.toks[st.pos]? with
  | none => pure (a, d)
  | some t => throw s!"unexpected '{t.show}' after a complete expression"

/-- The names in a source tree, in order of first appearance (function names excluded). -/
partial def names : Src → List String
  | .ident n => [n]
  | .num _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => (names a ++ names b).eraseDups
  | .neg a | .paren a | .app _ a | .call _ a => names a

/-- A source tree as typed (for messages and for "Read as" when it could not be lowered). -/
partial def srcText : Src → String
  | .num s => s
  | .ident n => n
  | .add a b => s!"{srcText a} + {srcText b}"
  | .sub a b => s!"{srcText a} - {srcText b}"
  | .mul a b => s!"{srcText a}*{srcText b}"
  | .div a b => s!"{srcText a}/{srcText b}"
  | .neg a => s!"-{srcText a}"
  -- an exponent that is itself a power in brackets: `x^(2^3)`, never `x^2^3`, which the Unicode display would show as
  -- the adjacent superscripts `x²³` (the reviewer's finding, 2026-12-24)
  -- an exponent after `^` in brackets unless it is a single number or letter with no sign (the lead, 2026-12-24, after the
  -- final review: `x^(2^3)`, `x^(-2^3)`, `2^(-1)`; never `x^2^3` or `x^-2^3`, which have two readings once shown)
  | .pow a b => match b with
    | .num _ | .paren _ => s!"{srcText a}^{srcText b}"
    | .ident n => if n.length == 1 then s!"{srcText a}^{n}" else s!"{srcText a}^({n})"
    | _ => s!"{srcText a}^({srcText b})"
  | .app f a => s!"{f}({srcText a})"
  | .paren a => s!"({srcText a})"
  | .call n a => s!"{n}({srcText a})"

/-- A negative integer exponent `-k` (`^-k`, `^(-k)`, the superscript `⁻ᵏ`), as `k`. -/
partial def negPow? : Src → Option Nat
  | .paren e => negPow? e
  | .neg (.num k) => match k.toNat? with | some n => if n ≥ 1 then some n else none | none => none
  | _ => none

/-- A quotient in bracket-needing place (the divisor, a power's base or exponent) gets brackets: `readForm`'s `1/cos(x)`
for `cos(x)^-1` after a `/` (the final review 4: `cos(x)/x/cos(x)^-1` was shown `cos(x)/x/1/cos(x)`, which reads as
`1/x`). A quotient from the input itself is already in brackets there (`/` groups to the left). -/
def bracketDiv (s : Src) : Src :=
  -- through any number of minus signs (analytic, 2026-12-25: `x/-cos(x)^-1` was shown `x/−1/cos(x)`, and
  -- `x/--cos(x)^-1` `x/−−1/cos(x)`)
  let rec negDiv : Src → Bool
    | .div _ _ => true
    | .neg a => negDiv a
    | _ => false
  if negDiv s then .paren s else s

/-- **The "Read as" form** (display only; the lead, 2026-12-22): a reciprocal power of a trigonometric function is
written `1/tan(x)` (`1/tan(x)^k`), never `(tan(x))⁻¹`, which reads like the inverse `tan⁻¹`. The tree run is unchanged:
this is applied only where the input is printed back ("Read as", the `∫ … dx` line). -/
partial def readForm : Src → Src
  | .pow b e =>
    let base := match b with | .paren (.app f a) => some (f, a) | .app f a => some (f, a) | _ => none
    match base, negPow? e with
    | some (f, a), some k =>
      if f ∈ ["sin", "cos", "tan", "cot", "sec", "csc"] then
        let t := Src.app f (readForm a)
        .div (.num "1") (if k == 1 then t else .pow t (.num (toString k)))
      else .pow (bracketDiv (readForm b)) (bracketDiv (readForm e))
    | _, _ => .pow (bracketDiv (readForm b)) (bracketDiv (readForm e))
  | .add a b => .add (readForm a) (readForm b)
  | .sub a b => .sub (readForm a) (readForm b)
  | .mul a b => .mul (readForm a) (readForm b)
  | .div a b => .div (readForm a) (bracketDiv (readForm b))
  | .neg a => .neg (readForm a)
  | .paren a => .paren (readForm a)
  | .app f a => .app f (readForm a)
  | .call f a => .call f (readForm a)
  | s => s

/-- The input printed back for "Read as" and the `∫ … dx` line: `srcText` of `readForm`. -/
def readSrcText (s : Src) : String := srcText (readForm s)

/-! ## Lowering to `Expr`, exactly as written -/

/-- What `lower` refuses, with the stage that will accept it. -/
inductive Unsupported where
  | trig (f : String)
  | param (n : String)
  /-- several free letters, no `x`, no differential: the tool asks instead of guessing -/
  | needVar (letters : List String)
  /-- a reserved constant (`e`, `i`, `pi`) named as the variable of integration -/
  | reservedVar (n : String)
  /-- a function name named as the variable of integration -/
  | fnVar (n : String)
  | imag
  | pi
  /-- an inverse trigonometric function or `abs`, recognized but not read as input yet (stage U11) -/
  | notYetInput (name : String)
  /-- `name(…)` with `name` not a known function, and the argument as typed -/
  | notFunction (name arg : String)
  /-- a name of several letters that is not a function (UT-1, D14: never read as a variable) -/
  | unknownName (name : String)
  /-- LaTeX input (not read yet; the message gives the plain equivalent when it can be derived) -/
  | latex (input : String)
  /-- a constant root left after `foldConst` (`kind`: `negative`, `inexact` or `zeroNeg`), and the term as typed -/
  | constRoot (kind text : String)
  | other (msg : String)
  deriving Inhabited

def Unsupported.msg : Unsupported → String
  | .trig f => s!"trigonometric function '{f}': not yet in this tool"
  | .param n => s!"symbolic constant '{n}': not yet in this tool"
  | .needVar ls => s!"several letters ({", ".intercalate ls}), no x and no differential: the variable is not chosen"
  | .reservedVar n => s!"the reserved constant '{n}' named as the variable of integration"
  | .fnVar n => s!"the function name '{n}' named as the variable of integration"
  | .imag => "the imaginary unit i: not yet in this tool"
  | .notFunction n _ => s!"'{n}(…)': {n} is not a known function"
  | .notYetInput n => s!"{n}: not read as input yet"
  | .unknownName n => s!"'{n}': a name of more than one letter that is not a function"
  | .latex _ => "LaTeX input: not read yet"
  | .pi => "π: not yet in this tool (no route takes it)"
  | .constRoot k t => s!"{t}: a constant root ({k}), not read"
  | .other m => m

/-- An expression, and the positivity obligations the translation of powers introduced (each `a` must be
`> 0` on the real line: the principal branch of `a^c`). -/
structure Lowered where
  expr : Expr
  obligations : List Expr
  deriving Inhabited

def trigNames : List String := ["sin", "cos", "tan", "cot", "sec", "csc"]
/-- Names recognized but not read as input yet (ADR 0070 stage U11): the inverse trigonometric functions and
`abs`. Answers may still contain `arctan` (from root sums, U3). -/
def notYetInputNames : List String := ["abs", "floor"]

/-- A function refused by name as input: `notYetInputNames`, or an inverse written `f⁻¹` (`tan⁻¹`). -/
def notYetInput? (f : String) : Bool := f ∈ notYetInputNames || f.endsWith "⁻¹"
/-- The inverse trigonometric functions read as input, under every spelling. -/
def arcNames : List String := ["arctan", "atan", "arcsin", "asin", "arccos", "acos"]
def hypNames : List String := ["sinh", "cosh", "tanh", "coth", "sech", "csch"]

/-- An integer literal written directly (not in parentheses), possibly folded from `-n`. -/
def intLit? : Src → Option String
  | .num s => if s.all Char.isDigit then some s else none
  | .neg (.num s) => if s.all Char.isDigit then some ("-" ++ s) else none
  | _ => none

/-- A literal number written directly: `n`, `-n`, `p/q` (integers, `q ≠ 0`), or a decimal. -/
def lit? : Src → Option ℚ
  | .num s => parseNum s
  | .neg (.num s) => parseNum ("-" ++ s)
  | .div a b => do
      let p ← intLit? a
      let q ← intLit? b
      if q.startsWith "-" then none else
      let r ← parseNum (p ++ "/" ++ q)
      pure r
  | .paren a => match a with
      | .num s => parseNum s
      | _ => none
  | _ => none

/-- A number for an exponent: a literal, possibly in parentheses (`x^(1/2)`, `x^(-2)`), or an integer power of one. -/
partial def expLit? : Src → Option ℚ
  | .paren a => (lit? a).orElse fun _ => expLit? a
  -- an integer power of a number with a small integer exponent, evaluated when reading (`2^3` as `8`, `2^1` as `2`; the
  -- lead, 2026-12-24)
  | .pow a b => do
      let c ← expLit? a
      let k ← expLit? b
      if k.den ≠ 1 || k.num.natAbs > 64 || (c = 0 && k.num < 0) then none else
      -- only a small result (`x^2^64` stays `exp(2^64·log x)`: an integer power that large would be a polynomial of
      -- degree 2⁶⁴)
      let r := c ^ k.num
      if r.num.natAbs > 1000 || r.den > 1000 then none else pure r
  -- a negated one (`-2^2` is −4)
  | .neg a => (lit? (.neg a)).orElse fun _ => (expLit? a).map (- ·)
  | a => lit? a

/-- How a power `u^v` is read. -/
inductive PowRead where
  /-- an integer literal exponent: the integer power -/
  | int (k : ℤ)
  /-- a non-integer rational literal exponent: the rational power, `exp(q·log u)` for `u > 0` -/
  | rat (q : ℚ)
  /-- any other exponent (non-constant or symbolic): `exp(v·log u)`, for `u > 0` the definition of the power -/
  | expLog

/-- **The one rule for powers** (the lead, 2026-12-24), shared by the input reader (`Param.powP`) and the read-back of
the shown text (`ToDExpr.ofSrcP` with `powExp`): from the exponent's value as a literal, if it is one. -/
def powRead : Option ℚ → PowRead
  | some c => if c.den = 1 then .int c.num else .rat c
  | none => .expLog

/-- The largest `m` with `m ^ d ≤ n` (binary search). -/
def nthRootNat (n d : ℕ) : ℕ := Id.run do
  let mut lo := 0
  let mut hi := n + 1
  for _ in [0:256] do
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid ^ d ≤ n then lo := mid else hi := mid
  return lo

/-- `q ^ c` as an exact rational, when it is one: `q = 0` with `c > 0`, or `q > 0` with numerator and denominator
perfect `c.den`-th powers. -/
def ratRoot? (q c : ℚ) : Option ℚ :=
  if q = 0 then (if 0 < c then some 0 else none)
  else if q < 0 then none
  else
    let d := c.den
    let a := nthRootNat q.num.toNat d
    let b := nthRootNat q.den d
    if a ^ d = q.num.toNat && b ^ d = q.den then some (((a : ℚ) / b) ^ c.num) else none

/-- The real cube root of a rational, when it is rational (`∛(−8) = −2`, `∛(1/27) = 1/3`). -/
def realCbrt? (q : ℚ) : Option ℚ :=
  if q < 0 then (ratRoot? (-q) (1 / 3)).map (- ·) else ratRoot? q (1 / 3)

/-- A constant's value: number literals under `+ − × ÷` and integer powers, no names and no functions. -/
partial def constVal (s : Src) : Option ℚ :=
  match lit? s with
  | some q => some q
  | none =>
    match s with
    | .paren a => constVal a
    | .add a b => do pure ((← constVal a) + (← constVal b))
    | .sub a b => do pure ((← constVal a) - (← constVal b))
    | .mul a b => do pure ((← constVal a) * (← constVal b))
    | .div a b => do
        let d ← constVal b
        if d = 0 then none else pure ((← constVal a) / d)
    | .neg a => do pure (-(← constVal a))
    | .pow a b => do
        let c ← expLit? b
        if c.den ≠ 1 then none else
        let q ← constVal a
        if q = 0 && c.num < 0 then none else pure (q ^ c.num)
    | _ => none

/-- A rational as a source literal. -/
def ratSrc (r : ℚ) : Src :=
  let n : Src := .num (toString r.num.natAbs)
  let m : Src := if r.den = 1 then n else .paren (.div n (.num (toString r.den)))
  if r < 0 then .paren (.neg m) else m

/-- **`arctanh u` by its definition** (the lead, 2026-12-23): `(1/2)·(log(1 + u) − log(1 − u))`. For real `u` both logarithms
are defined exactly when `−1 < u < 1`, arctanh's real domain, so the answers' conditions carry it. Put in by `foldConst`, so
every route runs on it, while "Read as" (`parseRaw`) keeps the name, with `arctanhClause`. -/
def arctanhDef (u : Src) : Src :=
  let one := Src.num "1"
  .paren (.mul (.paren (.div one (.num "2")))
    (.paren (.sub (.app "log" (.add one (.paren u))) (.app "log" (.sub one (.paren u))))))

/-- Does `f(…)` occur in the input? -/
partial def usesApp (f : String) : Src → Bool
  | .app g a => g == f || usesApp f a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => usesApp f a || usesApp f b
  | .neg a | .paren a | .call _ a => usesApp f a
  | _ => false

/-- **Constant radicands are evaluated before any reading** (the lead, 2026-12-19): a root or fractional power of a
constant whose value is an exact rational becomes that rational (`√0 = 0`, `√4 = 2`, `8^(1/3) = 2`, `(9/4)^(1/2) = 3/2`,
`(1 − 1)^(1/2) = 0`), so the principal-root reading `exp(c·log a)`, undefined at `a = 0`, never sees it. Other constant
radicands (`√3`, `(−8)^(1/3)`) are left for the lowering, which refuses them in the input's terms. -/
partial def foldConst : Src → Src
  | .pow a b =>
    let a := foldConst a
    let b := foldConst b
    match expLit? b, constVal a with
    | some c, some q => if c.den = 1 then .pow a b else (ratRoot? q c).map ratSrc |>.getD (.pow a b)
    | _, _ => .pow a b
  | .app "sqrt" a =>
    let a := foldConst a
    match constVal a with
    | some q => (ratRoot? q (1 / 2)).map ratSrc |>.getD (.app "sqrt" a)
    | none => .app "sqrt" a
  -- the real cube root of a constant: `∛(−8) = −2`
  | .app "cbrt" a =>
    let a := foldConst a
    match constVal a with
    | some q => (realCbrt? q).map ratSrc |>.getD (.app "cbrt" a)
    | none => .app "cbrt" a
  | .app "∜" a =>
    let a := foldConst a
    match constVal a with
    | some q => (ratRoot? q (1 / 4)).map ratSrc |>.getD (.app "∜" a)
    | none => .app "∜" a
  | .app "arctanh" a => arctanhDef (foldConst a)
  | .app f a => .app f (foldConst a)
  | .call n a => .call n (foldConst a)
  | .add a b => .add (foldConst a) (foldConst b)
  | .sub a b => .sub (foldConst a) (foldConst b)
  | .mul a b => .mul (foldConst a) (foldConst b)
  | .div a b => .div (foldConst a) (foldConst b)
  | .neg a => .neg (foldConst a)
  | .paren a => .paren (foldConst a)
  | s => s

/-- **A constant root left after `foldConst`**, worded in the input's terms (never through the internal
`exp(c·log a)` reading): a root of a negative number, or of a number that is not an exact power (`√3`). -/
partial def constRootIssue : Src → Option (String × String)
  | .pow a b =>
    match expLit? b, constVal a with
    | some c, some q =>
      if c.den = 1 then none
      else if q < 0 then some ("negative", srcText (.pow a b))
      else if q = 0 then some ("zeroNeg", srcText (.pow a b))
      else some ("inexact", srcText (.pow a b))
    | _, _ => constRootIssue a <|> constRootIssue b
  | .app "sqrt" a =>
    match constVal a with
    | some q => some (if q < 0 then "negative" else "inexact", srcText (.app "sqrt" a))
    | none => constRootIssue a
  | .app "∜" a =>
    match constVal a with
    | some q => some (if q < 0 then "negative" else "inexact", srcText (.app "∜" a))
    | none => constRootIssue a
  -- a real cube root is defined for every constant: only an inexact one is left (`∛2`)
  | .app "cbrt" a =>
    match constVal a with
    | some _ => some ("inexact", srcText (.app "cbrt" a))
    | none => constRootIssue a
  | .app _ a | .call _ a | .neg a | .paren a => constRootIssue a
  | .add a b | .sub a b | .mul a b | .div a b => constRootIssue a <|> constRootIssue b
  | _ => none

/-- **Parse**, with constant radicands evaluated (`foldConst`): what every reading lowers. -/
def parseD (s : String) : Except String (Src × Option String) := do
  let (a, d) ← parseRawD s
  pure (foldConst a, d)

def parse (s : String) : Except String Src := (·.1) <$> parseD s

/-- The input as typed, for "Read as" (before `foldConst`). -/
def parseRaw (s : String) : Except String Src := (·.1) <$> parseRawD s


/-- `aᶜ`: an integer power, or the principal `exp(c·log a)` with the obligation `a`. -/
def powQ (a : Expr) (c : ℚ) : Lowered :=
  if c.den = 1 then ⟨.zpow a c.num, []⟩ else ⟨.exp (.mul (.rat c) (.log a)), [a]⟩

/-- The real cube root as an `Expr`: `a·(a²)^(−1/3)` = `a·exp((−1/3)·log(a²))` (for real `a ≠ 0`). -/
def cbrtE (a : Expr) : Expr := .mul a (.exp (.mul (.rat (-1 / 3)) (.log (.zpow a 2))))

partial def lowerIn (v : String) (s : Src) : Except Unsupported Lowered := do
  if let some q := lit? s then return ⟨.rat q, []⟩
  match s with
  | .num t => throw (.other s!"'{t}' is not a number this tool can read (use integers, fractions or short decimals).")
  | .ident n =>
    if n = v then pure ⟨.x, []⟩
    else if n = "e" then pure ⟨.exp (.rat 1), []⟩
    else if n = "i" then throw .imag
    else if n = "pi" || n = "π" then throw .pi
    else throw (.param n)
  | .paren a => lowerIn v a
  | .call n a => throw (.notFunction n (srcText a))
  | .add a b => do
      let a ← lowerIn v a; let b ← lowerIn v b
      pure ⟨.add a.expr b.expr, a.obligations ++ b.obligations⟩
  | .sub a b => do
      let a ← lowerIn v a; let b ← lowerIn v b
      pure ⟨.add a.expr (.neg b.expr), a.obligations ++ b.obligations⟩
  | .mul a b => do
      let a ← lowerIn v a; let b ← lowerIn v b
      pure ⟨.mul a.expr b.expr, a.obligations ++ b.obligations⟩
  | .div a b => do
      let a ← lowerIn v a; let b ← lowerIn v b
      pure ⟨.mul a.expr (.inv b.expr), a.obligations ++ b.obligations⟩
  | .neg a => do let a ← lowerIn v a; pure ⟨.neg a.expr, a.obligations⟩
  | .pow (.ident "e") b => do let b ← lowerIn v b; pure ⟨.exp b.expr, b.obligations⟩
  | .pow a b => do
      let a ← lowerIn v a
      match expLit? b with
      | some c => let r := powQ a.expr c; pure ⟨r.expr, a.obligations ++ r.obligations⟩
      | none =>
        let b ← lowerIn v b
        pure ⟨.exp (.mul b.expr (.log a.expr)), a.obligations ++ b.obligations ++ [a.expr]⟩
  | .app f a =>
    -- arctan goes the trig way, to the ℚ(i) route (ADR 0076 §13); arcsin and arccos to `ArcRoute` (§16)
    if f ∈ trigNames || f ∈ arcNames then throw (.trig f) else
    if notYetInput? f then throw (.notYetInput f) else
    let a ← lowerIn v a
    match f with
    | "exp" => pure ⟨.exp a.expr, a.obligations⟩
    | "log" | "ln" => pure ⟨.log a.expr, a.obligations⟩
    | "inv" => pure ⟨.inv a.expr, a.obligations⟩
    | "sqrt" => let r := powQ a.expr (1 / 2); pure ⟨r.expr, a.obligations ++ r.obligations⟩
    -- the real cube root (the lead, 2026-12-21): `∛a = a·(a²)^(−1/3)`, exact for every real `a ≠ 0` (both sides
    -- are `sign(a)·|a|^(1/3)`), with the obligation `a² > 0`; never the principal `exp((1/3)·log a)`
    | "cbrt" => pure ⟨cbrtE a.expr, a.obligations ++ [.zpow a.expr 2]⟩
    -- the fourth root, for radicands ≥ 0: as `a^(1/4)` (obligation `a > 0`)
    | "∜" => let r := powQ a.expr (1 / 4); pure ⟨r.expr, a.obligations ++ r.obligations⟩
    | g =>
      if g ∈ hypNames then
        match hyperbolic g a.expr with
        | .ok r => pure ⟨r, a.obligations⟩
        | .error m => throw (.other m)
      else throw (.other s!"'{g}' is not a function this tool knows. It knows exp, log (ln) and sinh, cosh, tanh, coth, sech, csch.")

/-- **The variable of integration** (ADR 0070 amendment 5): the differential's name if there is one (never a
reserved constant or a function name); otherwise `x` if it occurs; otherwise the single free letter; with no free
letter, `x`; with several and no `x`, none (the tool asks). -/
def chooseVar (d : Option String) (ns : List String) : Except Unsupported String :=
  match d with
  | some v =>
    if v ∈ reservedNames then .error (.reservedVar v)
    else if v ∈ fnNames then .error (.fnVar v)
    else .ok v
  | none =>
    if "x" ∈ ns then .ok "x" else
    match ns.filter (· ∉ reservedNames) with
    | [] => .ok "x"
    | [v] => .ok v
    | ls => .error (.needVar ls)

/-- A read input: the lowered expression, the variable, the symbolic constants and the reserved constants used. -/
structure Input where
  lowered : Lowered
  var : String
  params : List String
  reserved : List String
  /-- the variable was chosen by the rule (no differential) -/
  byRule : Bool := false

/-- What `analyze` found before lowering failed (for the messages): the variable if chosen, and the names. -/
structure Partial where
  var : Option String
  params : List String
  reserved : List String
  byRule : Bool := false

/-- **Read an input:** parse, choose the variable, lower. -/
def analyzeFrom (s : String) (pd : Except String (Src × Option String)) (userInput : Bool := false) :
    Except (Option Partial × (Unsupported ⊕ String)) Input :=
  if s.contains '\\' || s.contains '{' then .error (none, .inl (.latex s)) else
  match pd with
  | .error m => .error (none, .inr m)
  | .ok (src, d) =>
    -- only the user's input: the tool's own printed answers (read back by the self-check and the round trip) have
    -- constant roots such as √2 by design
    match (if userInput then constRootIssue src else none) with
    | some (k, t) => .error (none, .inl (.constRoot k t))
    | none =>
    let ns := names src
    let res := ns.filter (· ∈ reservedNames)
    let long := (ns ++ d.toList).filter fun n => n.length > 1 && n ∉ reservedNames && n ∉ fnNames
    match long with
    | n :: _ => .error (some ⟨none, [], res, d.isNone⟩, .inl (.unknownName n))
    | [] =>
    match chooseVar d ns with
    | .error u => .error (some ⟨none, [], res, d.isNone⟩, .inl u)
    | .ok v =>
      let ps := ns.filter fun n => n ≠ v ∧ n ∉ reservedNames
      let pa : Partial := ⟨some v, ps, res, d.isNone⟩
      match lowerIn v src with
      | .ok l => .ok ⟨l, v, ps, res, d.isNone⟩
      | .error u => .error (some pa, .inl u)


/-- `analyzeFrom` on the input's own parse (`parseD s`). The run parses once and calls `analyzeFrom` (ADR 0077 step
A); other callers keep this form. -/
def analyze (s : String) (userInput : Bool := false) : Except (Option Partial × (Unsupported ⊕ String)) Input :=
  analyzeFrom s (parseD s) userInput
/-- `lowerIn "x"` (the library's variable). -/
def lower (s : Src) : Except Unsupported Lowered := lowerIn "x" s

/-- Parse and lower with the variable rule; the error is a readable message. -/
def read (s : String) : Except String Lowered :=
  match analyze s with
  | .ok i => .ok i.lowered
  | .error (_, .inr m) => .error s!"parse error: {m}"
  | .error (_, .inl u) => .error u.msg

/-! ## Printing `Expr` (the echo, and the answers) -/

/-- A rational literal. Negative and non-integer ones are in parentheses unless at the top. -/
def ratStr (q : ℚ) (top : Bool) : String :=
  let body := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"
  if top || (q.den = 1 && 0 ≤ q.num) then body else s!"({body})"

/-- Precedences: 0 top, 1 sum, 2 product, 3 unary, 4 power base / atom. `printExpr` parenthesizes a subterm
whose own precedence is below the context's. -/
partial def pr (abs : Expr → Bool) (e : Expr) (ctx : Nat) (disp : Bool := false) (v : String := "x") : String :=
  let wrap (p : Nat) (s : String) := if p < ctx then s!"({s})" else s
  match e with
  | .x => v
  | .rat q =>
    if ctx ≥ 4 && !(q.den = 1 && 0 ≤ q.num) then s!"({ratStr q true})" else ratStr q (ctx == 0)
  | .add a (.neg b) => wrap 1 s!"{pr abs a 1 disp v} - {prAddend b}"
  -- display: a sum added to a sum needs no parentheses (`a + (b − c)` is `a + b − c`; Sonnet read, C3)
  | .add a (.add b c) =>
    if disp then pr abs (.add (.add a b) c) ctx disp v
    else wrap 1 s!"{pr abs a 1 disp v} + {prAddend (.add b c)}"
  | .add a b =>
    -- display: `a − b` for a negative addend, never `a + −b` (Sonnet read, C1)
    let bs := prAddend b
    if disp && bs.startsWith "-" then wrap 1 s!"{pr abs a 1 disp v} - {(bs.drop 1).toString}"
    else wrap 1 s!"{pr abs a 1 disp v} + {bs}"
  -- display only: a negative leading fraction as a minus sign (`-log|x|/(x - 1)`, not `-1*log|x|/(x - 1)`)
  | .mul (.mul (.rat q) a) (.inv b) =>
    if disp && q < 0 then pr abs (.neg (.mul (if q = -1 then a else .mul (.rat (-q)) a) (.inv b))) ctx disp v
    else wrap 2 s!"{pr abs (.mul (.rat q) a) 2 disp v}/{prDen b}"
  -- display only: a rational times √d in conventional form: `(√2/8)`, `1/√3`, `13/(7√7)` (the lead, 2026-12-16)
  | .mul (.rat q) (.exp (.mul (.rat h) (.log (.rat d)))) =>
    if disp && h = 1 / 2 && 0 < q && d.den = 1 && 0 < d then
      let r := s!"sqrt({d.num})"
      let dn := d.num.natAbs
      if q.den == dn then (if q.num = 1 then s!"(1/{r})" else s!"({q.num}/{r})")
      else
        -- `k*sqrt(d)` is a product: parenthesized as a denominator or a power's base (U6, §14.9: `(−6x)/(2√21)` printed
        -- `-6*x/2*sqrt(21)`, which DispCheck rejected)
        (if q.den = 1 then wrap 2 s!"{q.num}*{r}" else s!"({if q.num = 1 then r else s!"{q.num}*{r}"}/{q.den})")
    else wrap 2 s!"{pr abs (.rat q) 2 disp v}*{pr abs (.exp (.mul (.rat h) (.log (.rat d)))) 3 disp v}"
  | .mul a (.inv b) => wrap 2 s!"{pr abs a 2 disp v}/{prDen b}"
  -- display only: a negative rational factor as a minus sign, and a factor 1 left out
  | .mul (.rat q) a =>
    if disp && q < 0 then pr abs (.neg (if q = -1 then a else .mul (.rat (-q)) a)) ctx disp v
    else if disp && q = 1 then pr abs a ctx disp v
    else wrap 2 s!"{pr abs (.rat q) 2 disp v}*{pr abs a 3 disp v}"
  -- display only: `(1/u)*a` as `a/u` (UT-1, G25); the exact form keeps the tree's order for the round trip
  | .mul (.mul c (.inv b)) a =>
    if disp then
      let num : Expr := match c with
        | .rat 1 => a
        | .rat q => if q = -1 then .neg a else if q < 0 then .neg (.mul (.rat (-q)) a) else .mul c a
        | .neg (.rat 1) => .neg a
        | .neg c' => .neg (.mul c' a)
        | _ => .mul c a
      match num with
      | .neg n => pr abs (.neg (.mul n (.inv b))) ctx disp v
      | n => pr abs (.mul n (.inv b)) ctx disp v
    else wrap 2 s!"{pr abs (.mul c (.inv b)) 2 disp v}*{pr abs a 3 disp v}"
  | .mul (.inv b) a => if disp then wrap 2 s!"{pr abs a 2 disp v}/{prDen b}" else wrap 2 s!"{pr abs (.inv b) 2 disp v}*{pr abs a 3 disp v}"
  | .mul a b => wrap 2 s!"{pr abs a 2 disp v}*{pr abs b 3 disp v}"
  | .neg a => if disp then wrap 3 s!"-{pr abs a 2 disp v}" else wrap 3 s!"-{prNegArg a}"
  | .inv a => if disp then wrap 2 s!"1/{prDen a}" else s!"inv({pr abs a 0 disp v})"
  | .zpow a k => wrap 4 s!"{pr abs a 5 disp v}^{if k < 0 then s!"({k})" else toString k}"
  | .exp (.rat 1) => if disp then "e" else "exp(1)"
  | .exp (.mul (.rat q) (.log a)) =>
    if disp && q.den ≠ 1 then
      (if q = 1 / 2 then s!"sqrt({pr abs a 0 disp v})" else wrap 4 s!"{pr abs a 5 disp v}^({ratStr q true})")
    else s!"exp({pr abs (.mul (.rat q) (.log a)) 0 disp v})"
  | .exp (.mul b (.log a)) =>
    if disp then wrap 4 s!"{pr abs a 5 disp v}^{pr abs b 5 disp v}" else s!"exp({pr abs (.mul b (.log a)) 0 disp v})"
  | .exp a => s!"exp({pr abs a 0 disp v})"
  | .log a => if abs a then s!"log|{pr abs a 0 disp v}|" else s!"log({pr abs a 0 disp v})"
where
  /-- The right operand of a sum: a fraction without parentheses in the display (`x + 1/2`, not `x + (1/2)`). -/
  prAddend (b : Expr) : String :=
    match b with
    | .rat q => if disp && 0 ≤ q then ratStr q true else pr abs b 2 disp v
    | _ => pr abs b 2 disp v
  /-- A denominator: parenthesized when compound, and an integer literal too (so `p/(q)` is not folded). -/
  prDen (b : Expr) : String :=
    match b with
    | .rat q => if disp && q.den = 1 && 0 ≤ q then ratStr q true else s!"({ratStr q true})"
    | _ => pr abs b 3 disp v
  /-- After a unary minus: a literal goes in parentheses (so `-(2)` is not folded to the number `-2`). -/
  prNegArg (a : Expr) : String :=
    match a with
    | .rat q => s!"({ratStr q true})"
    | _ => pr abs a 3 disp v

/-- **The printer.** -/
def printExpr (e : Expr) : String := pr (fun _ => false) e 0

/-- The default output's form: the logarithms whose arguments are in `absArgs` are printed `log|u|` (the real
form, ADR 0050; `realForm_cross_unconditional`). Not read back by the parser (`|` is not input syntax). -/
def printReal (absArgs : List Expr) (e : Expr) (v : String := "x") : String :=
  pr (fun a => absArgs.contains a) e 0 true v

/-- The familiar form for the echo ("Read as"): `sqrt(a)`, `a^(p/q)`, `a^b`, `e`, `-a*b` (display only; the exact
form, which the parser reads back, is shown under `--details`). -/
def printFamiliar (e : Expr) (v : String := "x") : String := pr (fun _ => false) e 0 true v

end Risch.Tool
