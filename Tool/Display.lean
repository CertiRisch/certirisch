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
  name or a number and `√(a)` otherwise; likewise `cbrt(a)` (the real cube root, typed input only) becomes `∛a` and
  `∜(a)` becomes `∜a`. A power of a root keeps its parentheses: `sqrt(x)^7` becomes `(√x)⁷`, not `√x⁷` (which reads
  as `√(x⁷)`; the lead, 2026-12-24). Rational exponents stay `^(1/3)` (the principal root: never shown as `∛`).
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
  -- a command-line option (`--details`, `--time-limit`) stays ASCII (ADR 0077 B2's sentences name them)
  | '-' :: '-' :: c :: r =>
    if c.isAlpha then
      -- the whole option word, its own hyphens included (`--time-limit`)
      let w := (c :: r).takeWhile fun d => d.isAlphanum || d == '-'
      uniAux ((c :: r).drop w.length) (w.reverse ++ '-' :: '-' :: acc)
    else uniAux ('-' :: c :: r) ('−' :: acc)
  | '^' :: '(' :: '-' :: r =>
    let (ds, r') := spanDigits r
    let afterSup := match acc with | c :: _ => (unSupDigit c).isSome || c == '⁻' | [] => false
    match r' with
    | ')' :: r'' => if ds.isEmpty || afterSup then uniAux r ('−' :: '(' :: '^' :: acc)
                    else uniAux r'' ((ds.map supDigit).reverse ++ '⁻' :: acc)
    | _ => uniAux r ('−' :: '(' :: '^' :: acc)
  -- an unbracketed negative integer exponent (`x^-2`, as a typed curve's text has it) is a superscript too, `x⁻²`, unless
  -- another power follows (the one display rule, 2026-12-24)
  | '^' :: '-' :: r =>
    let (ds, r') := spanDigits r
    let afterSup := match acc with | c :: _ => (unSupDigit c).isSome || c == '⁻' | [] => false
    if ds.isEmpty || afterSup then uniAux r ('−' :: '^' :: acc)
    else if r'.head? == some '^' then
      -- a chain `x^-2^3`: the whole exponent in brackets, `x^(−2³)`
      let rec chain (cs : List Char) (got : List Char) : List Char × List Char :=
        match cs with
        | '^' :: c :: rest => if c.isDigit then
            let (d2, rest') := spanDigits (c :: rest)
            chain rest' (got ++ '^' :: d2) else (got, cs)
        | _ => (got, cs)
      let (ch, rest) := chain r' ds
      uniAux (['^', '(', '-'] ++ ch ++ [')'] ++ rest) acc
    else uniAux r' ((ds.map supDigit).reverse ++ '⁻' :: acc)
  | '^' :: r =>
    let (ds, r') := spanDigits r
    -- never a superscript right after a superscript (`x²³` would read as x to the 23rd; the reviewer's finding,
    -- 2026-12-24): the caret and digits stay as they are
    let afterSup := match acc with | c :: _ => (unSupDigit c).isSome || c == '⁻' | [] => false
    if ds.isEmpty || afterSup then uniAux r ('^' :: acc) else uniAux r' ((ds.map supDigit).reverse ++ acc)
  | '*' :: r =>
    -- a bare fraction literal before a product in brackets: `(1/2)x`, `(1/2)·√x`, never `1/2x`, which reads as 1/(2x)
    -- (the final review, 2026-12-24)
    let acc := match bareFrac acc with
      | some k => ')' :: acc.take k ++ '(' :: acc.drop k
      | none => acc
    -- `2*x` → `2x`, `(1/3)*x` → `(1/3)x`: after a number literal (or a parenthesized rational) and before a name.
    -- the one rule (the final review 3, 2026-12-24): a factor follows without `·` only after a plain number or a bracketed
    -- fraction literal, never inside an exponent or a denominator (`2^−1·x`, `x^(1/2)·y`, `x/2·y`; never `2^−1x`)
    let afterNum := plainBefore acc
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
      -- a power of the root is printed `(√x)⁷`, never `√x⁷`, which reads as `√(x⁷)` (the lead, 2026-12-24)
      let pw := rest.head? == some '^'
      let acc0 := if pw then '(' :: acc else acc
      let root := if simple then body.reverse ++ '√' :: acc0 else ')' :: body.reverse ++ '(' :: '√' :: acc0
      uniAux rest (if pw then ')' :: root else root)
    | none => uniAux r ('(' :: 't' :: 'r' :: 'q' :: 's' :: acc)
  -- the real cube root `cbrt(a)` as `∛a` / `∛(a)`, and `∜(a)` as `∜a` for a name or number (as `√`)
  | 'c' :: 'b' :: 'r' :: 't' :: '(' :: r =>
    let prevName := match acc with | c :: _ => c.isAlpha || c == '_' | [] => false
    if prevName then uniAux ('b' :: 'r' :: 't' :: '(' :: r) ('c' :: acc) else
    rootSign '∛' r acc ('(' :: 't' :: 'r' :: 'b' :: 'c' :: acc)
  | '∜' :: '(' :: r => rootSign '∜' r acc ('(' :: '∜' :: acc)
  | c :: r => uniAux r (c :: acc)
where
  /-- A root sign before the group after `(`: `∛x` for a name or number, `∛(…)` otherwise (`fallback` if unbalanced). -/
  rootSign (sign : Char) (r acc fallback : List Char) : List Char :=
    match group r with
    | some (inner, rest) =>
      let simple := !inner.isEmpty && inner.all isNameChar
      let body := uniAux inner []
      -- a power of the root: `(∛x)²`, never `∛x²` (as `√`)
      let pw := rest.head? == some '^'
      let acc0 := if pw then '(' :: acc else acc
      let root := if simple then body.reverse ++ sign :: acc0 else ')' :: body.reverse ++ '(' :: sign :: acc0
      uniAux rest (if pw then ')' :: root else root)
    | none => uniAux r fallback
  /-- `acc` (reversed output) ends with a bare fraction literal `p/q` (digits, `/`, digits) standing alone (at the start or
  after a space, `(`, a sign, `·`, `=`, `,`, `|`): its length. -/
  bareFrac (acc : List Char) : Option Nat :=
    let d1 := acc.takeWhile Char.isDigit
    if d1.isEmpty then none else
    match acc.drop d1.length with
    | '/' :: rest =>
      let d2 := rest.takeWhile Char.isDigit
      if d2.isEmpty then none else
      let alone := match (rest.drop d2.length).head? with
        | none => true
        -- not after `·`: in `1*1/2*x` the `1/2` is part of the product `(1·1)/2`, not a literal
        | some c => [' ', '(', '−', '+', '=', ',', '|', '['].contains c
      if alone then some (d1.length + 1 + d2.length) else none
    | _ => none
  /-- `acc` (reversed output) ends with a plain number (`2`, not the radicand of `√2`) or a bracketed fraction literal
  (`(1/2)`), standing neither in an exponent (after `^`, `^−`, `^(`) nor in a denominator (after `/`, `/−`, `/(`). -/
  plainBefore (acc : List Char) : Bool :=
    let notInExpOrDen (before : List Char) : Bool := match before with
      | c :: rest => !(c == '^' || c == '/' || c == '√' || c == '.' || c.isDigit) &&
          !((c == '−' || c == '(' || c == '-') && (rest.head? == some '^' || rest.head? == some '/'))
      | [] => true
    match acc with
    | c :: _ =>
      if c.isDigit then notInExpOrDen (acc.dropWhile Char.isDigit)
      -- only a closing bracket (`literalParen` alone also matched `(−x`, which dropped the `·` of `−x·x`)
      else if c == ')' && literalParen acc then
        let inner := (acc.drop 1).takeWhile (· != '(')
        notInExpOrDen (acc.drop (inner.length + 2))
      else false
    | [] => false
  /-- `acc` (reversed output) ends with `(p/q)` or `(-p/q)` written as a literal. -/
  literalParen (acc : List Char) : Bool :=
    let inner := (acc.drop 1).takeWhile (· != '(')
    !inner.isEmpty && inner.all (fun c => c.isDigit || c == '/' || c == '−') && (acc.drop (inner.length + 1)).head? == some '('

def uniMath (s : String) : String := String.ofList (uniAux s.toList [])

/-- **The other common reading of a printed text** (the final review 3, 2026-12-24): a run of juxtaposed factors right
after `^` or `/` (with an optional minus sign) taken as one group, as many readers do: `2^−1x` as `2^(−1x)`, `1/2x` as
`1/(2x)`. A text the tool reads the same way both ways is unambiguous in this respect (`Run.ambiguousText`). -/
partial def otherConvention (s : String) : String :=
  let isSup (c : Char) : Bool := (unSupDigit c).isSome || c == '⁻'
  let isNm (c : Char) : Bool := c.isAlpha || (0x370 ≤ c.val && c.val ≤ 0x3FF) || c == '_'
  -- one factor at the head of `cs`: a number, a name (a function name with its bracketed argument), a bracketed group,
  -- a root sign with its factor; any superscripts after it; `none` when no factor starts there
  let rec close (cs : List Char) (depth : Nat) (acc : List Char) : Option (List Char × List Char) :=
    match cs with
    | [] => none
    | c :: r =>
      if c == '(' then close r (depth + 1) (c :: acc)
      else if c == ')' then (if depth == 1 then some ((c :: acc).reverse, r) else close r (depth - 1) (c :: acc))
      else close r depth (c :: acc)
  let rec factor (cs : List Char) : Option (List Char × List Char) :=
    let body : Option (List Char × List Char) := match cs with
      | c :: _ =>
        if c.isDigit then some (cs.takeWhile (fun d => d.isDigit || d == '.'), cs.dropWhile (fun d => d.isDigit || d == '.'))
        else if c == '(' then close cs 0 []
        else if c == '√' || c == '∛' then (factor cs.tail).map fun (f, r) => (c :: f, r)
        else if isNm c then
          let nm := cs.takeWhile isNm
          let r := cs.dropWhile isNm
          if nm.length > 1 && r.head? == some '(' then (close r 0 []).map fun (g, r') => (nm ++ g, r') else some (nm, r)
        else none
      | [] => none
    body.map fun (f, r) => (f ++ r.takeWhile isSup, r.dropWhile isSup)
  -- the juxtaposed run at the head of `cs` (two factors or more), as text and rest
  let rec run (cs : List Char) (n : Nat) (acc : List Char) : List Char × List Char × Nat :=
    match factor cs with
    | some (f, r) => run r (n + 1) (acc ++ f)
    | none => (acc, cs, n)
  -- the base of a power at the end of the output so far (reversed): a bracketed group with its function name, or a name or
  -- number; `none` when there is none
  let baseOf (outRev : List Char) : Option (List Char × List Char) :=
    match outRev with
    | ')' :: _ =>
      let rec grp (cs : List Char) (depth : Nat) (acc : List Char) : Option (List Char × List Char) :=
        match cs with
        | [] => none
        | c :: r =>
          let depth' := if c == ')' then depth + 1 else if c == '(' then depth - 1 else depth
          if c == '(' && depth' == 0 then
            let nm := r.takeWhile isNm
            some (nm.reverse ++ c :: acc, r.drop nm.length)
          else grp r depth' (c :: acc)
      grp outRev 0 []
    | c :: _ =>
      if isNm c || c.isDigit then
        let b := outRev.takeWhile fun d => isNm d || d.isDigit || d == '.'
        some (b.reverse, outRev.drop b.length)
      else none
    | [] => none
  let rec go (cs : List Char) (out : List Char) : List Char :=
    match cs with
    | [] => out.reverse
    | c :: r =>
      if c == '^' || c == '/' then
        let (sign, r1) := match r with | '−' :: r' => (['−'], r') | _ => ([], r)
        let (grp, rest, n) := run r1 0 []
        if n ≥ 2 then go rest (((c :: '(' :: sign ++ grp) ++ [')']).reverse ++ out)
        else
        -- a superscript after a caret exponent read as applying to the whole power (the lead, 2026-12-24): `x^−2³` as
        -- `(x^−2)³`
        match (if c == '^' then factor r1 else none), baseOf out with
        | some (f, rest'), some (base, outRest) =>
          let core := f.takeWhile fun d => !isSup d
          let sup := f.dropWhile fun d => !isSup d
          if !core.isEmpty && !sup.isEmpty && core.head? != some '(' then
            go rest' ((('(' :: base ++ '^' :: sign ++ core) ++ (')' :: sup)).reverse ++ outRest)
          else go r (c :: out)
        | _, _ => go r (c :: out)
      else go r (c :: out)
  String.ofList (go s.toList [])

/-- One character in ASCII. A Greek letter other than `π` (and `Σ`, the sum) stays as typed: it can only come from the
input, the reader reads it back, and `?` would read as nothing (the reviewer, 2026-12-25: `β*x` was shown `?*x`). -/
def asciiChar (c : Char) : String :=
  if c.val < 128 then c.toString else
  if 0x370 ≤ c.val && c.val ≤ 0x3FF && c != 'π' && c != 'Σ' then c.toString else
  match unSupDigit c with
  | some d => "^" ++ d.toString
  | none =>
    -- subscript digits (the integration constant `C₁`, the lead, 2026-12-21): `C1`
    if '₀' ≤ c && c ≤ '₉' then (Char.ofNat (c.toNat - '₀'.toNat + '0'.toNat)).toString else
    match c with
    | '−' => "-" | '·' => "*" | '⋅' => "*" | '×' => "*" | '÷' => "/" | '≠' => "!=" | '≤' => "<=" | '≥' => ">="
    | '√' => "sqrt" | '∛' => "cbrt" | 'π' => "pi" | '∫' => "int" | '…' => "..." | '→' => "->" | '⁻' => "^-"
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
      if c == '√' || c == '∛' then
        let f := if c == '√' then "sqrt" else "cbrt"
        let nm := r.takeWhile isNameChar
        if nm.isEmpty then asciiAux r (out ++ f) else
        asciiAux (r.drop nm.length) (out ++ f ++ "(" ++ String.ofList nm ++ ")")
      -- `∜a` → `a^(1/4)`, `∜(…)` → `(…)^(1/4)`: the same reading (a radicand ≥ 0)
      else if c == '∜' then
        let nm := r.takeWhile isNameChar
        if !nm.isEmpty then asciiAux (r.drop nm.length) (out ++ String.ofList nm ++ "^(1/4)") else
        match r with
        | '(' :: r' =>
          match group r' with
          | some (inner, rest) => asciiAux rest (out ++ "(" ++ asciiAux inner "" ++ ")^(1/4)")
          | none => asciiAux r (out ++ "?")
        | _ => asciiAux r (out ++ "?")
      else asciiAux r (out ++ asciiChar c)

/-- The names an input uses, for choosing a sum's bound letter: every letter that stands alone (`2a` gives `a`;
`log`, `sin` give none) and every Greek letter. -/
def usedNames (s : String) : List String := Id.run do
  let isL (c : Char) : Bool := (c.val < 128 && c.isAlpha) || (0x370 ≤ c.val && c.val ≤ 0x3FF)
  let mut out : List String := []
  let mut run : List Char := []
  for c in s.toList ++ [' '] do
    if isL c then run := run ++ [c] else
      if run.length == 1 then out := out ++ [String.ofList run]
      out := out ++ (run.filter (fun d => 0x370 ≤ d.val && d.val ≤ 0x3FF)).map Char.toString
      run := []
  return out.eraseDups

/-- **A sum's bound letter** (the reviewer, 2026-12-25): never a name of the input, in any form. In the display the first
of these Greek letters the input does not use (`α` unless the input has `α`), in ASCII the first of these Latin letters
(`a` unless the input has `a`: `1/(x^2 + a)`'s sum was printed `sum[a^2 + 1/(4*a) = 0] a*log((2*a)*a + x)`). -/
def boundGreek : List String :=
  ["α", "β", "γ", "δ", "ζ", "η", "θ", "κ", "λ", "μ", "ν", "ξ", "ρ", "σ", "τ", "φ", "χ", "ψ", "ω"]
def boundLatin : List String :=
  ["a", "b", "c", "d", "f", "g", "h", "j", "k", "m", "n", "p", "q", "r", "s", "u", "v", "w", "y", "z"]
def boundU (used : List String) : String := (boundGreek.find? (!used.contains ·)).getD "α"
def boundA (used : List String) : String := (boundLatin.find? (!used.contains ·)).getD "a"

/-- `Σ_{R = 0} …` as `sum[R = 0] …` (the only braces in outputs are a root sum's), and, in a text with a sum or its
note (it has `Σ`), the bound letter `boundU used` as `boundA used`; `used` is the input's names (`usedNames`), empty
where no input is at hand (then `α` as `a`). A Greek constant stays as typed (`asciiChar`); `Σ` is notation, never a
name (the reader refuses it). -/
def asciiText (s : String) (used : List String := []) : String :=
  let s := if s.contains 'Σ' then s.replace (boundU used) (boundA used) else s
  asciiAux ((s.replace "Σ_{" "sum[").replace "}" "]").toList ""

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

/-- `pre` (kept as written) followed by `text` word-wrapped to `w` columns, continuation lines indented by `ind`
spaces; a line that fits is returned unchanged. A word that does not fit at `ind` moves left as far as it needs (the
lead, 2026-12-19: no line wider than the width), and `pre` stands alone when the first word does not fit after it. -/
def hang (pre text : String) (w ind : Nat) : List String := Id.run do
  if pre.length + text.length ≤ w then return [pre ++ text]
  -- a word wider than the whole line (a long theorem name or path) is cut after a `.` or `/`: the pieces after
  -- the first start their own lines
  let cut (wd : String) : List String := Id.run do
    if wd.length ≤ w then return [wd]
    let mut pieces : List String := []
    let mut cur := ""
    for c in wd.toList do
      cur := cur.push c
      if (c = '.' ∨ c = '/') && cur.length * 2 ≥ w then
        pieces := pieces ++ [cur]; cur := ""
    return pieces ++ (if cur = "" then [] else [cur])
  let words := (((text.splitOn " ").filter (· ≠ "")).map fun wd => (cut wd).zipIdx).flatten
  let mut out : List String := []
  let mut cur := pre
  let mut hasWord := false
  for (wd, k) in words do
    if k = 0 && cur.length + (if hasWord then 1 else 0) + wd.length ≤ w then
      cur := cur ++ (if hasWord then " " else "") ++ wd
      hasWord := true
    else
      let done := if hasWord then cur else String.ofList (cur.toList.reverse.dropWhile (· = ' ')).reverse
      if done ≠ "" then out := out ++ [done]
      let i := if ind + wd.length ≤ w then ind else w - min w wd.length
      cur := String.ofList (List.replicate i ' ') ++ wd
      hasWord := true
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

/-! ## Formula layout (the lead, 2026-12-19): a Wadler/Leijen-style printer

The printed formula is parsed into sums (split at ` + `, ` − `, ` - ` at one bracket level), products (split at `·`,
`*`) and bracketed groups (`(…)`, `[…]`, `{…}`, `|…|`); `parse` returns `none` unless the tree prints back to exactly
the same text, and the callers then fall back to the word or term breaking above. Rules:
- a sum breaks before a term that does not fit; continuation lines align with its first term;
- a product that does not fit keeps its next factor on the line, broken inside its first bracket, when that bracket's
  argument starts in the left half of the line, and otherwise breaks before the `·`, aligned under its first factor;
- a bracket's argument continues just after the opening bracket;
- no line holds a lone short term (at most `shortTerm` columns) when the term before it can join it;
- `formula` puts the right side after `lhs = ` (A) or on the next line indented 4 (B): fewer lines, then fewer breaks
  inside brackets and products, then A.
Untrusted layout only: it changes no answer, and the text it lays out is the core's (§27). -/

namespace LB

mutual
inductive Node where
  | text (s : String)
  | br (op : String) (inner : List Term) (cl : String)
/-- A term: its operator as printed (`""` for the first, else ` + ` …) and its factors, each with the separator printed
before it (`""` for the first, else `·` or `*`). -/
inductive Term where
  | mk (op : String) (factors : List (String × List Node))
end

mutual
partial def Node.flat : Node → String
  | .text s => s
  | .br o inner cl => o ++ sumFlat inner ++ cl
partial def factorFlat (ns : List Node) : String := String.join (ns.map Node.flat)
partial def factorsFlat (fs : List (String × List Node)) : String := String.join (fs.map fun (s, f) => s ++ factorFlat f)
partial def Term.flat : Term → String
  | .mk op fs => op ++ factorsFlat fs
partial def sumFlat (ts : List Term) : String := String.join (ts.map Term.flat)
end

def Term.op : Term → String | .mk op _ => op
def Term.factors : Term → List (String × List Node) | .mk _ fs => fs
/-- The term without its operator. -/
def Term.body (t : Term) : String := factorsFlat t.factors

def opener? (c : Char) : Option Char :=
  match c with | '(' => some ')' | '[' => some ']' | '{' => some '}' | '|' => some '|' | _ => none

/-- Parse `cs` up to the closer `cl?` (none: the end); the sum and the rest after the closer. -/
partial def parseSum (cs : List Char) (cl? : Option Char) : Option (List Term × List Char) :=
  go cs [] [] "" "" [] ""
where
  go (cs : List Char) (terms : List Term) (factors : List (String × List Node)) (op sep : String)
      (nodes : List Node) (txt : String) : Option (List Term × List Char) :=
    let nodes' : List Node := if txt = "" then nodes else .text txt :: nodes
    let factors' := factors ++ [(sep, nodes'.reverse)]
    let nonempty := txt ≠ "" ∨ !nodes.isEmpty ∨ !factors.isEmpty
    match cs with
    | [] => if cl?.isNone then some (terms ++ [.mk op factors'], []) else none
    | c :: rest =>
      if some c = cl? ∧ nonempty then some (terms ++ [.mk op factors'], rest)
      else match c, rest with
      | ' ', o :: ' ' :: rest' =>
        if (o = '+' ∨ o = '−' ∨ o = '-') ∧ nonempty then go rest' (terms ++ [.mk op factors']) [] s!" {o} " "" [] ""
        else go rest terms factors op sep nodes (txt.push c)
      | '·', _ | '*', _ | '/', _ =>
        if txt ≠ "" ∨ !nodes.isEmpty then go rest terms factors' op (String.singleton c) [] ""
        else go rest terms factors op sep nodes (txt.push c)
      | _, _ =>
        match opener? c with
        | some cl =>
          match parseSum rest (some cl) with
          | some (inner, rest') => go rest' terms factors op sep (.br (String.singleton c) inner (String.singleton cl) :: nodes') ""
          | none => go rest terms factors op sep nodes (txt.push c)
        | none => go rest terms factors op sep nodes (txt.push c)

def parse (s : String) : Option (List Term) :=
  match parseSum s.toList none with
  | some (ts, []) => if sumFlat ts = s then some ts else none
  | _ => none

/-! ## Layout -/

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- A layout: `lines` (the first continues the current line, the others are whole lines), and `deep`, the number of
breaks inside brackets or products (a sum's own breaks are counted by its bracket). -/
structure Out where
  lines : List String
  deep : Nat := 0
  deriving Inhabited

def Out.lastCol (o : Out) (col : Nat) : Nat :=
  match o.lines with
  | [l] => col + l.length
  | _ => (o.lines.getLast?.getD "").length

def Out.append (o : Out) (s : String) : Out :=
  match o.lines.reverse with
  | [] => { o with lines := [s] }
  | l :: ls => { o with lines := (ls.reverse ++ [l ++ s]) }

/-- `o` followed by `p` laid out from the end of `o`'s last line. -/
def Out.join (o p : Out) : Out :=
  match p.lines with
  | [] => o
  | p0 :: ps => { lines := (o.append p0).lines ++ ps, deep := o.deep + p.deep }

/-- The fewest columns a bracket's argument keeps when its continuation lines align just after the bracket. -/
def minRoom : Nat := 16

/-- The columns past `w`, summed over the lines (a layout's first line starts at column `col`). -/
def Out.overflow (o : Out) (col w : Nat) : Nat :=
  (o.lines.mapIdx fun i l => (if i = 0 then col else 0) + l.length - w).foldl (· + ·) 0

/-- The lone-term rule's "short": a term (with its operator) of at most this many columns. -/
def shortTerm : Nat := 12

inductive Row where
  | flat (items : List String)        -- each item: the term with its operator as printed on this row
  | block (o : Out)
  deriving Inhabited

/-- The column where a factor's first bracket argument starts, when the factor starts at `col`. -/
def argCol (ns : List Node) (col : Nat) : Option Nat :=
  let rec go : List Node → Nat → Option Nat
    | [], _ => none
    | .text s :: rest, c => go rest (c + s.length)
    | .br op _ _ :: _, c => some (c + op.length)
  go ns col

mutual
/-- A factor (a run of nodes) from column `col`. -/
partial def layFactor (ns : List Node) (col w : Nat) : Out :=
  (ns.zipIdx.foldl (fun (o : Out) (n, i) =>
    let c := o.lastCol col
    -- the text after this node up to the factor's end stays on the bracket's last line
    let after := factorFlat (ns.drop (i + 1))
    -- the plain text right after this node (up to the next bracket) has no break of its own
    let tight := (ns.drop (i + 1)).takeWhile (fun m => match m with | .text _ => true | _ => false) |> factorFlat
    match n with
    | .text s => o.append s
    | .br op inner cl =>
      if c + n.flat.length + tight.length ≤ w then o.append n.flat else
        let c1 := c + op.length
        -- continuation lines just after the opening bracket, unless that leaves fewer than `minRoom` columns: then
        -- 2 past the factor's start
        let ind := if c1 + minRoom ≤ w then c1 else min c1 (col + 2)
        -- the closing bracket and the text up to the next bracket share the inner sum's last line
        let ins := laySum inner c1 ind w (cl.length + min (w / 4) tight.length)
        let ins := { ins with deep := ins.deep + (ins.lines.length - 1) }
        (o.append op).join ins |>.append cl) { lines := [""] })

/-- A term's body (no operator) from column `col`. -/
partial def layTerm (t : Term) (col w : Nat) : Out :=
  if col + t.body.length ≤ w then { lines := [t.body] } else
  match t.factors with
  | [] => { lines := [""] }
  | (s0, f0) :: fs =>
    let first : Out := if col + s0.length + (factorFlat f0).length ≤ w then { lines := [s0 ++ factorFlat f0] }
      else ({ lines := [s0] } : Out).join (layFactor f0 (col + s0.length) w)
    fs.foldl (fun (o : Out) (sep, f) =>
      let c := o.lastCol col
      if c + sep.length + (factorFlat f).length ≤ w then o.append (sep ++ factorFlat f)
      -- the factor stays on the line, broken inside its first bracket, when it would not fit on a line of its own
      -- either and that bracket's argument starts in the left half of the line; otherwise the product breaks
      -- before the separator
      else if col + sep.length + (factorFlat f).length > w && (argCol f (c + sep.length)).any (· ≤ w / 2) then
        o.join ({ lines := [sep] } : Out) |>.join (layFactor f (c + sep.length) w)
      else
        -- break before the separator, aligned under the product's first factor
        let start := col + sep.length
        let fo : Out := if start + (factorFlat f).length ≤ w then { lines := [factorFlat f] } else layFactor f start w
        { lines := o.lines ++ [spaces col ++ sep ++ fo.lines.headD ""] ++ fo.lines.tail, deep := o.deep + fo.deep + 1 }) first

/-- A sum from column `col` (its first line), continuation lines at column `ind`. -/
partial def laySum (ts : List Term) (col ind w : Nat) (tail : Nat := 0) : Out := Id.run do
  let mut rows : Array Row := #[]
  let mut cur : List String := []
  let mut curCol := col
  let mut first := true
  let nTs := ts.length
  for (t, ti) in ts.zipIdx do
    -- the last term also carries `tail` (what follows the sum on its last line)
    let tl := if ti + 1 = nTs then tail else 0
    let midOp := t.op
    let startOp := String.ofList (t.op.toList.dropWhile (· = ' '))   -- "+ " at a line start
    let body := t.body
    if !cur.isEmpty && curCol + midOp.length + body.length + tl ≤ w then
      cur := cur ++ [midOp ++ body]; curCol := curCol + midOp.length + body.length
    else
      let (c0, op0) := if first then (col, midOp) else (ind, startOp)
      if !cur.isEmpty then rows := rows.push (Row.flat cur)
      cur := []
      if c0 + op0.length + body.length + tl ≤ w then
        cur := [op0 ++ body]; curCol := c0 + op0.length + body.length
      else
        let o := layTerm t (c0 + op0.length) (w - tl)
        rows := rows.push (Row.block ({ lines := [op0 ++ o.lines.headD ""] ++ o.lines.tail, deep := o.deep }))
        curCol := c0 -- unused: the next term starts a new row
    first := false
  if !cur.isEmpty then rows := rows.push (Row.flat cur)
  -- the lone-term rule: a row holding one short term takes the term before it, if the joined row fits; from the
  -- last row up, so a row left holding one short term takes its predecessor's last term in turn
  let mut rs := rows
  for j in [0:rs.size - 1] do
    let k := rs.size - 1 - j
    match rs[k - 1]!, rs[k]! with
    | Row.flat prev, Row.flat (lone :: more) =>
      let loneLen := lone.length + (if more.isEmpty then 0 else shortTerm + 1)
      if loneLen ≤ shortTerm && prev.length ≥ 2 then
        let moved := prev.getLast!
        let movedStart := String.ofList (moved.toList.dropWhile (· = ' '))
        let loneMid := " " ++ String.ofList (lone.toList.dropWhile (· = ' '))
        if ind + movedStart.length + loneMid.length + (String.join more).length + (if k + 1 = rs.size then tail else 0) ≤ w then
          rs := (rs.set! (k - 1) (Row.flat prev.dropLast)).set! k (Row.flat ([movedStart, loneMid] ++ more))
    | _, _ => pure ()
  -- render
  let mut out : List String := []
  let mut deep := 0
  for k in [0:rs.size] do
    let pad := if k = 0 then "" else spaces ind
    match rs[k]! with
    | Row.flat items => out := out ++ [pad ++ String.join items]
    | Row.block o =>
      out := out ++ [pad ++ o.lines.headD ""] ++ o.lines.tail
      deep := deep + o.deep
  return { lines := out, deep }
end

/-- Lay `s` out from column `col` (sum continuations at `col`), or `none` if `s` does not parse back to itself. -/
def layoutAt (s : String) (col w : Nat) : Option Out :=
  (parse s).map fun ts => laySum ts col col w

/-- **The formula line** `lhs = rhs`: the right side after `lhs = ` (A) or on the next line indented 4 (B), whichever
has fewer lines, then fewer breaks inside brackets and products, then A. -/
def formula (lhs rhs : String) (w : Nat) : Option (List String) := do
  let head := lhs ++ " = "
  -- the left side: after `∫ `, continuation lines aligned under the integrand
  let layoutLhs (s : String) : Option Out :=
    if s.startsWith "∫ " || s.startsWith "int " then
      let p := if s.startsWith "∫ " then "∫ " else "int "
      (layoutAt (String.ofList (s.toList.drop p.length)) p.length w).map fun o =>
        { o with lines := o.lines.mapIdx fun i l => if i = 0 then p ++ l else l }
    else layoutAt s 0 w
  let lhsEq ← layoutLhs (lhs ++ " =")
  let b : Out ← if lhsEq.lines.all (·.length ≤ w) then do
      let rB ← layoutAt rhs 4 w
      pure { lines := lhsEq.lines ++ (rB.lines.mapIdx fun i l => if i = 0 then spaces 4 ++ l else l),
             deep := lhsEq.deep + rB.deep }
    else do
      -- the left side alone, then `= ` and the right side on the next line
      let lo ← layoutLhs lhs
      let rB ← layoutAt rhs 4 w
      pure { lines := lo.lines ++ (rB.lines.mapIdx fun i l => if i = 0 then "  = " ++ l else l), deep := lo.deep + rB.deep }
  let lhsO := lhsEq
  if lhsO.lines.length = 1 && head.length < w then
    let rA ← layoutAt rhs head.length w
    let a : Out := { lines := (rA.lines.mapIdx fun i l => if i = 0 then head ++ l else l), deep := rA.deep }
    -- the least overflow, then the fewest lines, then the fewest breaks inside brackets and products, then A
    let key (o : Out) : Nat × Nat × Nat := (o.overflow 0 w, o.lines.length, o.deep)
    let (oa, na, da) := key a
    let (ob, nb, db) := key b
    return if oa < ob || (oa = ob && (na < nb || (na = nb && da ≤ db))) then a.lines else b.lines
  else return b.lines

/-- `prefix` then `s` laid out from the prefix's end, then `suffix` (words, wrapped when they do not fit on the last
line); `none` if `s` does not parse back to itself. -/
def withAffixes (pre s suffix : String) (w : Nat) : Option (List String) := do
  let o ← layoutAt s pre.length w
  let ls := (o.lines.mapIdx fun i l => if i = 0 then pre ++ l else l)
  if suffix = "" then return ls
  let last := ls.getLast?.getD ""
  if last.length + suffix.length ≤ w then return ls.dropLast ++ [last ++ suffix]
  return ls ++ wrapWords (String.ofList (suffix.toList.dropWhile (· = ' '))) w ""

end LB

/-- **The formula line** `lhs = rhs` within `w` columns (`LB.formula`), else the term breaking above. -/
def formulaLines (lhs rhs : String) (w : Nat) : List String :=
  if lhs.length + 3 + rhs.length ≤ w then [s!"{lhs} = {rhs}"] else
  (LB.formula lhs rhs w).getD (breakFormula s!"{lhs} = " rhs w)

/-- A line `pre ++ s ++ suffix` with the formula `s` laid out (`LB.withAffixes`), else word-wrapped. -/
def affixLines (pre s suffix : String) (w : Nat) : List String :=
  let whole := pre ++ s ++ suffix
  if whole.length ≤ w then [whole] else
  (LB.withAffixes pre s suffix w).getD (hang pre (s ++ suffix) w pre.length)

end Risch.Tool.Display
