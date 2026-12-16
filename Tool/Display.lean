/-!
# ADR 0070 U2r: the Unicode display and its ASCII fallback (untrusted)

The default output prints mathematics in Unicode (`x²`, `·`, `−`, `√`), with an ASCII fallback when the terminal
cannot show it (locale not UTF-8, `TERM=dumb`, or `--ascii`; ADR 0070 amendment 3, "Output formats", and §13.1's
decision on the "Read as" line). The exact form under `--details` and the JSON keep the printer's ASCII, which the
parser reads back.

Both directions are text rewrites of what `printFamiliar`/`printReal` print, which use only `+ - * / ^ ( )`,
names, numbers and `|`:

- `uniMath` rewrites one printed formula: integer exponents become superscripts (`x^2` → `x²`, `x^(-2)` → `x⁻²`),
  `*` becomes `·` (dropped after a number: `2*x` → `2x`), `-` becomes `−`, `sqrt(a)` becomes `√a` when `a` is a
  name or a number and `√(a)` otherwise. Rational exponents stay `^(1/3)`.
- `asciiText` rewrites a whole output (prose included) to ASCII: `−` → `-`, `≠` → `!=`, `√` → `sqrt`, `π` → `pi`,
  superscripts back to `^k`, `∫` → `int`, `…` → `...`, and so on. Characters it does not know become `?`, so the
  fallback never prints a byte the terminal cannot show.
-/

namespace Risch.Tool.Display

/-- How mathematics is shown. -/
inductive Style where
  | unicode
  | ascii
  deriving BEq, Repr, Inhabited

def supDigit (c : Char) : Char :=
  match c with
  | '0' => '⁰' | '1' => '¹' | '2' => '²' | '3' => '³' | '4' => '⁴'
  | '5' => '⁵' | '6' => '⁶' | '7' => '⁷' | '8' => '⁸' | '9' => '⁹'
  | c => c

def unSupDigit (c : Char) : Option Char :=
  match c with
  | '⁰' => some '0' | '¹' => some '1' | '²' => some '2' | '³' => some '3' | '⁴' => some '4'
  | '⁵' => some '5' | '⁶' => some '6' | '⁷' => some '7' | '⁸' => some '8' | '⁹' => some '9'
  | _ => none

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || (0x370 ≤ c.val && c.val ≤ 0x3FF)

/-- The digits at the head of `cs`, and the rest. -/
def spanDigits (cs : List Char) : List Char × List Char := (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)

/-- The text of a balanced parenthesized group starting after `(`: its contents and the rest after `)`. -/
partial def group (cs : List Char) (depth : Nat := 0) (acc : List Char := []) : Option (List Char × List Char) :=
  match cs with
  | [] => none
  | ')' :: r => if depth == 0 then some (acc.reverse, r) else group r (depth - 1) (')' :: acc)
  | '(' :: r => group r (depth + 1) ('(' :: acc)
  | c :: r => group r depth (c :: acc)

/-- **One printed formula in Unicode.** `prevNum`: the previous output character ends a number literal or a closing
parenthesis of a rational literal (so `*` after it is dropped before a name). -/
partial def uniAux (cs : List Char) (acc : List Char) : List Char :=
  match cs with
  | [] => acc.reverse
  | '^' :: '(' :: '-' :: r =>
    let (ds, r') := spanDigits r
    match r' with
    | ')' :: r'' => if ds.isEmpty then uniAux r ('−' :: '(' :: '^' :: acc)
                    else uniAux r'' ((ds.map supDigit).reverse ++ '⁻' :: acc)
    | _ => uniAux r ('−' :: '(' :: '^' :: acc)
  | '^' :: r =>
    let (ds, r') := spanDigits r
    if ds.isEmpty then uniAux r ('^' :: acc) else uniAux r' ((ds.map supDigit).reverse ++ acc)
  | '*' :: r =>
    -- `2*x` → `2x`, `(1/3)*x` → `(1/3)x`: after a number literal (or a parenthesized rational) and before a name.
    let afterNum := match acc with
      | c :: _ =>
        -- a number literal, not the radicand of `√2`
        -- (after a parenthesized fraction the `·` stays: `(1/2)·log`, the lead's example of 2026-12-16)
        (c.isDigit && (acc.dropWhile Char.isDigit).head? != some '√')
      | [] => false
    -- juxtapose only before a one-letter name (`2x`, `8α³`), not before a function (`2·log`; Sonnet read, C2)
    let beforeName := match r with
      | c :: rest => (c.isAlpha || (0x370 ≤ c.val && c.val ≤ 0x3FF)) &&
          !(rest.head?.any fun d => d.isAlpha)
      | [] => false
    if afterNum && beforeName then uniAux r acc else uniAux r ('·' :: acc)
  | '-' :: r => uniAux r ('−' :: acc)
  | 's' :: 'q' :: 'r' :: 't' :: '(' :: r =>
    let prevName := match acc with | c :: _ => c.isAlpha || c == '_' | [] => false
    if prevName then uniAux ('q' :: 'r' :: 't' :: '(' :: r) ('s' :: acc) else
    match group r with
    | some (inner, rest) =>
      let simple := !inner.isEmpty && inner.all isNameChar
      let body := uniAux inner []
      if simple then uniAux rest (body.reverse ++ '√' :: acc)
      else uniAux rest (')' :: body.reverse ++ '(' :: '√' :: acc)
    | none => uniAux r ('(' :: 't' :: 'r' :: 'q' :: 's' :: acc)
  | c :: r => uniAux r (c :: acc)
where
  /-- `acc` (reversed output) ends with `(p/q)` or `(-p/q)` written as a literal. -/
  literalParen (acc : List Char) : Bool :=
    let inner := (acc.drop 1).takeWhile (· != '(')
    !inner.isEmpty && inner.all (fun c => c.isDigit || c == '/' || c == '−') && (acc.drop (inner.length + 1)).head? == some '('

def uniMath (s : String) : String := String.ofList (uniAux s.toList [])

/-- One character in ASCII. -/
def asciiChar (c : Char) : String :=
  if c.val < 128 then c.toString else
  match unSupDigit c with
  | some d => "^" ++ d.toString
  | none =>
    match c with
    | '−' => "-" | '·' => "*" | '×' => "*" | '÷' => "/" | '≠' => "!=" | '≤' => "<=" | '≥' => ">="
    | '√' => "sqrt" | 'π' => "pi" | '∫' => "int" | '…' => "..." | '→' => "->" | '⁻' => "^-"
    | '‘' => "'" | '’' => "'" | '“' => "\"" | '”' => "\"" | '—' => "--" | '–' => "-" | 'Σ' => "sum"
    | '∞' => "inf" | '±' => "+/-"
    | _ => "?"

/-- **The ASCII fallback** of a whole output. Consecutive superscripts become one exponent (`x²³` → `x^23`,
`x⁻²` → `x^-2`). -/
partial def asciiAux (cs : List Char) (out : String) : String :=
  match cs with
  | [] => out
  | '⁻' :: r =>
    let ds := r.takeWhile (fun c => (unSupDigit c).isSome)
    asciiAux (r.drop ds.length) (out ++ "^(-" ++ String.ofList (ds.filterMap unSupDigit) ++ ")")
  | c :: r =>
    match unSupDigit c with
    | some _ =>
      let ds := cs.takeWhile (fun c => (unSupDigit c).isSome)
      asciiAux (cs.drop ds.length) (out ++ "^" ++ String.ofList (ds.filterMap unSupDigit))
    | none =>
      -- `√x` → `sqrt(x)` for a name or number, `√(` → `sqrt(`.
      if c == '√' then
        let nm := r.takeWhile isNameChar
        if nm.isEmpty then asciiAux r (out ++ "sqrt") else
        asciiAux (r.drop nm.length) (out ++ "sqrt(" ++ String.ofList nm ++ ")")
      else asciiAux r (out ++ asciiChar c)

/-- `Σ_{R = 0} …` as `sum[R = 0] …`, and `α` as `a` (the only braces in outputs are a root sum's). -/
def asciiText (s : String) : String :=
  asciiAux ((s.replace "Σ_{" "sum[").replace "}" "]" |>.replace "α" "a").toList ""

/-- The style for a math field. -/
def math (st : Style) (s : String) : String :=
  match st with
  | .unicode => uniMath s
  | .ascii => s

/-- Whether the locale is UTF-8 (`LC_ALL`, else `LC_CTYPE`, else `LANG`; the first one set and non-empty), and the
terminal can show it (`TERM` is not `dumb`). With no locale set at all the answer is no (the C locale). -/
def unicodeFromEnv (get : String → Option String) : Bool :=
  let loc := (["LC_ALL", "LC_CTYPE", "LANG"].filterMap fun k => (get k).filter (· ≠ "")).head?
  let utf8 := match loc with
    | some l => let l := l.toLower; (l.splitOn "utf-8").length > 1 || (l.splitOn "utf8").length > 1
    | none => false
  utf8 && get "TERM" != some "dumb"

def styleFromEnv : IO Style := do
  let mut env : List (String × Option String) := []
  for k in ["LC_ALL", "LC_CTYPE", "LANG", "TERM"] do
    env := (k, ← IO.getEnv k) :: env
  let get := fun k => (env.lookup k).join
  return if unicodeFromEnv get then .unicode else .ascii

end Risch.Tool.Display
