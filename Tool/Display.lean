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
    | '∞' => "inf" | '±' => "+/-" | '⌊' => "floor(" | '⌋' => ")"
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

/-! ## Wrapping (the lead, 2026-12-16): notes at word boundaries, formulas only at top-level `+`/`−` -/

/-- A line's width in columns (one per character; Unicode superscripts and `·` are one column). -/
def width (s : String) : Nat := s.length

/-- Word-wrap `text` to `w` columns, every line starting with `indent`. -/
def wrapWords (text : String) (w : Nat) (indent : String) : List String := Id.run do
  let words := (text.splitOn " ").filter (· ≠ "")
  let mut out : List String := []
  let mut cur := indent
  for wd in words do
    if cur.length > indent.length && cur.length + 1 + wd.length > w then
      out := out ++ [cur]
      cur := indent ++ wd
    else
      cur := if cur.length == indent.length then cur ++ wd else cur ++ " " ++ wd
  return out ++ [cur]

/-- The terms of a printed formula at bracket depth `d`: split at ` + ` and ` − ` where the depth (counting `()`,
`[]`, `{}`, and `|…|` as one more level) is exactly `d`; each piece after the first keeps its leading operator. -/
def termsAt (s : String) (d : Int) : List String := Id.run do
  let cs := s.toList.toArray
  let mut depth : Int := 0
  let mut bar := false
  let mut pieces : List String := []
  let mut cur : String := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if depth + (if bar then 1 else 0) == d && c == ' ' && i + 2 < cs.size && (cs[i+1]! == '+' || cs[i+1]! == '−' || cs[i+1]! == '-')
        && cs[i+2]! == ' ' && cur != "" then
      pieces := pieces ++ [cur]
      cur := String.ofList [cs[i+1]!]
      i := i + 2
    else
      if c == '(' || c == '[' || c == '{' then depth := depth + 1
      else if c == ')' || c == ']' || c == '}' then depth := depth - 1
      else if c == '|' then bar := !bar
      cur := cur.push c
      i := i + 1
  return pieces ++ [cur]

def topTerms (s : String) : List String := termsAt s 0

/-- Lay out `t` from column `col` within `w` columns: the first line continues where it starts; a piece that does
not fit is broken at the next bracket depth, continuation lines indented by `ind` (4 more for each level). -/
partial def layout (t : String) (col : Nat) (w : Nat) (ind : Nat) (d : Int) : List String :=
  if col + t.length ≤ w || d > 6 then [t] else
  let ps := termsAt t d
  if ps.length ≤ 1 then layout t col w ind (d + 1) else Id.run do
    let pad := String.ofList (List.replicate ind ' ')
    let mut out : List String := []
    let mut cur := ""
    let mut curCol := col
    for p in ps do
      let piece := if cur == "" then p else " " ++ p
      if cur != "" && curCol + piece.length > w then
        out := out ++ [cur]
        -- a continuation line; a piece still too long is broken one level down
        let sub := layout p ind w (ind + 4) (d + 1)
        out := out ++ (sub.dropLast.mapIdx fun k x => if k == 0 then pad ++ x else x)
        cur := (if sub.length == 1 then pad else "") ++ sub.getLast!
        curCol := cur.length
      else if cur == "" && col + p.length > w then
        let sub := layout p col w (ind + 4) (d + 1)
        out := out ++ sub.dropLast
        cur := sub.getLast!
        curCol := cur.length
      else
        cur := cur ++ piece
        curCol := curCol + piece.length
    return out ++ [cur]

/-- **Break a long formula line** (`head` is e.g. `∫ f dx = `) to `w` columns: between top-level terms first,
then inside a term at its own `+`/`−` one bracket level down, continuation lines indented (under the first term, or
by 4 when `head` is long). The terminal's own wrapping then never splits a formula unless a single term with no
`+`/`−` is wider than the line. -/
def breakFormula (head body : String) (w : Nat) : List String :=
  if head.length + body.length ≤ w then [head ++ body] else
  let ind := if head.length ≤ w / 2 then head.length else 4
  match layout body head.length w ind 0 with
  | [] => [head]
  | first :: rest => (head ++ first) :: rest

end Risch.Tool.Display
