/-!
# ADR 0070 §23: LaTeX input, detected (untrusted)

Input that looks like LaTeX (a backslash command, or braces) is not read yet. The tool refuses it with a specific
message and, where it can be derived, the same integrand in plain notation (the lead, 2026-12-16, step 1).
`toPlain` rewrites the common subset:
- `\frac{a}{b}` (also `\dfrac`, `\tfrac`) → `(a)/(b)`;
- `\sqrt{a}` → `sqrt(a)` and `\sqrt[n]{a}` → `(a)^(1/n)`;
- `x^{…}` → `x^(…)`;
- `\cdot`, `\times` → `*`;
- `\left`, `\right` dropped (their delimiters kept);
- `\exp`, `\ln`, `\log`, `\sin`, `\cos`, `\tan`, `\sinh`, `\cosh`, `\tanh` → the names;
- `\pi` → `pi`;
- `\int` dropped; `\,`, `\;`, `\!` and `\ ` → a space; `\mathrm{d}x`, `\,dx` → ` dx`;
- `{…}` → `(…)`.

Anything else (`_` subscripts, other commands) gives no equivalent, and the message says so. Step 2, a LaTeX reader
at launch, will use the same rewrite as its front end, with "Read as" confirming the reading.
-/

namespace Risch.Tool.Latex

/-- Does the input look like LaTeX? -/
def looksLike (s : String) : Bool := s.contains '\\' || s.contains '{'

/-- The text of a `{…}` group starting after `{`, and the rest after the matching `}`. -/
partial def group (cs : List Char) (depth : Nat := 0) (acc : List Char := []) : Option (List Char × List Char) :=
  match cs with
  | [] => none
  | '}' :: r => if depth == 0 then some (acc.reverse, r) else group r (depth - 1) ('}' :: acc)
  | '{' :: r => group r (depth + 1) ('{' :: acc)
  | c :: r => group r depth (c :: acc)

/-- Text that needs no parentheses as a numerator, denominator or exponent: a number, one letter or `pi`, a function
application `f(…)`, or something already parenthesized as a whole. A product written without `*` (`2x`, `xy`) is not
atomic: `\frac{1}{2x}` must become `1/(2x)`, never `1/2x`, which the tool reads as (1/2)·x (the lead, 2026-12-25). -/
def atomic (s : String) : Bool :=
  let cs := s.toList
  let whole (body : List Char) : Bool :=
    -- `(` … `)` with the first parenthesis closing at the very end
    match body with
    | '(' :: rest =>
      let rec go (l : List Char) (d : Nat) : Bool :=
        match l with
        | [] => false
        | [')'] => d == 0
        | ')' :: r => if d == 0 then false else go r (d - 1)
        | '(' :: r => go r (d + 1)
        | _ :: r => go r d
      go rest 0
    | _ => false
  let number := cs.any Char.isDigit && cs.all (fun c => c.isDigit || c == '.')
  let name := (cs.length == 1 && cs.all Char.isAlpha) || s == "pi"
  !cs.isEmpty && (number || name || whole cs ||
    (let nm := cs.takeWhile Char.isAlpha; !nm.isEmpty && whole (cs.drop nm.length)))

def paren (s : String) : String := if atomic s then s else s!"({s})"

/-- For a numerator or denominator: also a power of atomic parts needs no parentheses (`^` binds tighter than
`/`: `x^2/(1+x^2)`). -/
def parenFrac (s : String) : String :=
  match s.splitOn "^" with
  | [b, e] => if atomic b && atomic e then s else paren s
  | _ => paren s

def names : List String := ["exp", "ln", "log", "sin", "cos", "tan", "sinh", "cosh", "tanh"]

/-- **LaTeX to plain notation**, or `none` where the input uses something outside the subset. -/
partial def conv (cs : List Char) : Option String := do
  match cs with
  | [] => pure ""
  | '\\' :: r =>
    let cmd := r.takeWhile Char.isAlpha
    let rest := r.drop cmd.length
    let name := String.ofList cmd
    if cmd.isEmpty then
      -- `\,` `\;` `\!` `\ ` spacing; `\{` `\}` delimiters
      match rest with
      | c :: r2 =>
        if c == ',' || c == ';' || c == '!' || c == ' ' || c == ':' then pure (" " ++ (← conv r2))
        else if c == '{' then pure ("(" ++ (← conv r2))
        else if c == '}' then pure (")" ++ (← conv r2))
        else none
      | [] => none
    else if name == "frac" || name == "dfrac" || name == "tfrac" then
      let r1 := rest.dropWhile (· == ' ')
      let (a, r2) ← match r1 with | '{' :: x => group x | _ => none
      let r2 := r2.dropWhile (· == ' ')
      let (b, r3) ← match r2 with | '{' :: x => group x | _ => none
      let q := s!"{parenFrac (← conv a)}/{parenFrac (← conv b)}"
      let rest ← conv r3
      -- a factor written after the fraction (`\frac{1}{2}x`): the fraction is bracketed, `(1/2)x`, so that no
      -- reading takes the factor into the denominator; a trailing differential (` dx`) is not a factor
      let t := (rest.dropWhile (· == ' ')).toString
      let diff := t.length == 2 && t.startsWith "d" && (t.toList[1]!).isAlpha
      let factor := !t.isEmpty && !diff && !"+-*/^)=,".toList.contains (t.toList[0]!)
      pure (if factor then s!"({q}){rest}" else s!"{q}{rest}")
    else if name == "sqrt" then
      let r1 := rest.dropWhile (· == ' ')
      match r1 with
      | '[' :: x =>
        let n := x.takeWhile (· != ']')
        let r2 := (x.drop (n.length + 1)).dropWhile (· == ' ')
        let (a, r3) ← match r2 with | '{' :: y => group y | _ => none
        -- `\sqrt[3]{a}` is the real cube root: suggested as `∛(a)` (the lead, 2026-12-21; ADR 0070 §28.17)
        if (String.ofList n).trimAscii.toString == "3" then pure s!"∛({← conv a}){← conv r3}" else
        pure s!"{paren (← conv a)}^(1/{paren (← conv n)}){← conv r3}"
      | '{' :: x =>
        let (a, r3) ← group x
        pure s!"sqrt({← conv a}){← conv r3}"
      | _ => none
    else if name == "cdot" || name == "times" then pure ("*" ++ (← conv rest))
    else if name == "left" || name == "right" then
      match rest with
      | '\\' :: '{' :: r2 => pure ((if name == "left" then "(" else ")") ++ (← conv r2))
      | '\\' :: '}' :: r2 => pure (")" ++ (← conv r2))
      | '.' :: r2 => conv r2
      | c :: r2 => pure (String.ofList [if c == '[' then '(' else if c == ']' then ')' else c] ++ (← conv r2))
      | [] => none
    else if names.contains name then pure (name ++ (← conv rest))
    else if name == "pi" then pure ("pi" ++ (← conv rest))
    else if name == "int" then conv rest
    else if name == "mathrm" || name == "operatorname" || name == "text" then
      -- `\mathrm{d}x` → ` dx`; `\operatorname{name}` → the name
      let (a, r2) ← match rest with | '{' :: x => group x | _ => none
      pure (String.ofList (if String.ofList a == "d" then [' ', 'd'] else a) ++ (← conv r2))
    else none
  | '^' :: '{' :: r =>
    let (a, r2) ← group r
    pure s!"^{paren (← conv a)}{← conv r2}"
  | '{' :: r =>
    let (a, r2) ← group r
    pure s!"({← conv a}){← conv r2}"
  | '_' :: _ => none
  | c :: r => pure (String.ofList [c] ++ (← conv r))

/-- The plain equivalent, tidied (runs of spaces collapsed). -/
def toPlain (s : String) : Option String :=
  (conv s.trimAscii.toString.toList).map fun t =>
    " ".intercalate ((t.splitOn " ").filter (· ≠ "")) |>.trimAscii.toString

def message (s : String) : String :=
  match toPlain s with
  | some p =>
    s!"This looks like LaTeX, which this version does not read yet. In plain notation it would be:  {p}"
  | none =>
    "This looks like LaTeX, which this version does not read yet. Write it in plain notation, for example " ++
    "x^2/(1 + x^2) for \\frac{x^2}{1+x^2} and sqrt(x) for \\sqrt{x}; subscripts (_) have no plain equivalent here."

end Risch.Tool.Latex
