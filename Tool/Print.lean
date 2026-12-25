import Risch.Printed.Semantics
import Lean.Data.Json
import Tool.Display

/-!
# The one formula printer (ADR 0074 §17 step 0; §17.1 JSON, §17.2 LaTeX)

**Display code transforms formula trees, never their printed text** (the lead, 2026-12-22). This module is the only
place a `Risch.Printed.DExpr` becomes text. A tree becomes a `Doc` once (`ofDExpr`: the precedence, the signs,
`a − b` for `a + (−c)·m`, `a/b` for `a·b⁻¹`), and the `Doc` is rendered four ways:
- `ascii`: input syntax, which the tool's parser reads back (`|a|` for `abs`, which `DispCheck` reads);
- `uni`: the default display. It is exactly what `Display.uniMath` made of the ASCII text (`−`, `·`, `2x` for a
  number times a one-letter name, superscript integer powers), so step 0 changes no output; `Test/Adr74Print.lean`
  compares the two on every tree it builds;
- `latex`: the MathJax subset (`\frac`, `\cdot`, `\left( \right)`, `\operatorname{…}` where MathJax has no macro);
- `json`: the tree itself, versioned `dform/1` (§17.1): what a bridge maps, never parses.

**Not covered yet** (step 0's computability check, ADR 0074 §17 decision 1): `DExpr.algRoot` and `RootSum` hold a
Mathlib `ℚ[X]`, which compiled code can neither build nor read (`Polynomial.X`, `C`, `+` and `−` are noncomputable).
No compiled code builds them today; they print as `?` (as `ToDExpr.toText` did) and as `{"op": "algRoot"}` without
coefficients. The computable mirror with an exact map into `DExpr` comes with the first step that prints them.
Untrusted: the printed text is checked where it matters (`DispCheck`, the round trip, the final check).
-/

namespace Risch.Tool.Print

open Risch.Printed Lean

/-- A formula laid out once, rendered four ways. `paren` is explicit, so each renderer decides what it shows. -/
inductive Doc where
  /-- a name or an unsigned integer literal -/
  | lit (s : String)
  /-- a rational literal, as the ASCII printer writes it: `3`, `(-3)`, `(2/3)`, `(-2/3)` -/
  | rat (q : ℚ)
  | add (a b : Doc)
  | sub (a b : Doc)
  /-- a leading minus: `-a` -/
  | neg (a : Doc)
  | mul (a b : Doc)
  | div (a b : Doc)
  | zpow (a : Doc) (k : ℤ)
  | rpow (a : Doc) (q : ℚ)
  | fn (f : String) (a : Doc)
  | abs (a : Doc)
  | logAbs (a : Doc)
  | paren (a : Doc)
  deriving Inhabited, Repr

/-- A rational in ASCII: `3`, `(-3)`, `(2/3)`, `(-2/3)` (the parser reads each back). -/
def ratText (q : ℚ) : String :=
  if q.den == 1 then (if q < 0 then s!"({q.num})" else toString q.num)
  else s!"({q.num}/{q.den})"

/-- The layout and its precedence (1 sum, 2 product, 3 power base, 4 atom), as `ToDExpr.toText` did. -/
partial def ofDExprP (v : String) : DExpr → Doc × Nat
  | .x => (.lit v, 4)
  | .param i => (.lit s!"p{i}", 4)
  | .rat q => (.rat q, 4)
  | .pi => (.lit "pi", 4)
  | .add a (.mul (.rat c) m) =>
    let t := fun (k : ℚ) => if k == 1 then wrap v 2 m else wrap v 2 (.mul (.rat k) m)
    if c < 0 then (.sub (ofDExprP v a).1 (t (-c)), 1) else (.add (ofDExprP v a).1 (t c), 1)
  | .add a (.neg b) => (.sub (ofDExprP v a).1 (wrap v 2 b), 1)
  | .add a b => (.add (ofDExprP v a).1 (wrap v 1 b), 1)
  | .mul (.rat c) m => if c == -1 then (.neg (wrap v 2 m), 1) else (.mul (.rat c) (wrap v 2 m), 2)
  | .mul a (.inv b) => (.div (wrap v 2 a) (wrap v 3 b), 2)
  | .mul a b => (.mul (wrap v 2 a) (wrap v 3 b), 2)
  | .neg a => (.neg (wrap v 2 a), 1)
  | .inv a => (.div (.lit "1") (wrap v 3 a), 2)
  | .zpow a k => (.zpow (wrap v 4 a) k, 3)
  | .rpow a q => (.rpow (wrap v 4 a) q, 3)
  | .abs a => (.abs (ofDExprP v a).1, 4)
  | .exp a => (.fn "exp" (ofDExprP v a).1, 4)
  | .log (.abs a) => (.logAbs (ofDExprP v a).1, 4)
  | .log a => (.fn "log" (ofDExprP v a).1, 4)
  | .sin a => (.fn "sin" (ofDExprP v a).1, 4) | .cos a => (.fn "cos" (ofDExprP v a).1, 4)
  | .tan a => (.fn "tan" (ofDExprP v a).1, 4) | .cot a => (.fn "cot" (ofDExprP v a).1, 4)
  | .sec a => (.fn "sec" (ofDExprP v a).1, 4) | .csc a => (.fn "csc" (ofDExprP v a).1, 4)
  | .sinh a => (.fn "sinh" (ofDExprP v a).1, 4) | .cosh a => (.fn "cosh" (ofDExprP v a).1, 4)
  | .tanh a => (.fn "tanh" (ofDExprP v a).1, 4) | .coth a => (.fn "coth" (ofDExprP v a).1, 4)
  | .sech a => (.fn "sech" (ofDExprP v a).1, 4) | .csch a => (.fn "csch" (ofDExprP v a).1, 4)
  | .arctan a => (.fn "arctan" (ofDExprP v a).1, 4)
  | .arcsin a => (.fn "arcsin" (ofDExprP v a).1, 4)
  | .arccos a => (.fn "arccos" (ofDExprP v a).1, 4)
  | .floor a => (.fn "floor" (ofDExprP v a).1, 4)
  | .algRoot _ _ => (.lit "?", 4)
  -- the curve variable, under its name (typed curves print it as the user wrote it: `y`)
  | .y => (.lit "y", 4)
where
  /-- The layout, in parentheses when its precedence is below `p`. -/
  wrap (v : String) (p : Nat) (d : DExpr) : Doc :=
    let (s, q) := ofDExprP v d
    if q < p then .paren s else s

/-- A formula in the variable `v`, laid out. -/
def ofDExpr (v : String) (d : DExpr) : Doc := (ofDExprP v d).1

/-! ## ASCII -/

/-- Input syntax. -/
partial def ascii : Doc → String
  | .lit s => s
  | .rat q => ratText q
  | .add a b => s!"{ascii a} + {ascii b}"
  | .sub a b => s!"{ascii a} - {ascii b}"
  | .neg a => s!"-{ascii a}"
  | .mul a b => s!"{ascii a}*{ascii b}"
  | .div a b => s!"{ascii a}/{ascii b}"
  | .zpow a k => s!"{ascii a}^{if k < 0 then s!"({k})" else toString k}"
  | .rpow a q => s!"{ascii a}^{ratText q}"
  | .fn f a => s!"{f}({ascii a})"
  | .abs a => s!"|{ascii a}|"
  | .logAbs a => s!"log|{ascii a}|"
  | .paren a => s!"({ascii a})"

/-! ## Unicode (the default display) -/

/-- A superscript digit. -/
def supDigit (c : Char) : Char :=
  match c with
  | '0' => '⁰' | '1' => '¹' | '2' => '²' | '3' => '³' | '4' => '⁴'
  | '5' => '⁵' | '6' => '⁶' | '7' => '⁷' | '8' => '⁸' | '9' => '⁹' | c => c

/-- `−` for every ASCII minus. -/
def uniMinus (s : String) : String := s.map fun c => if c == '-' then '−' else c

/-- `uniMath`'s product rule: a plain number or a bracketed fraction literal times a one-letter name is written together
(`2x`, `3x²`, `(1/2)x`), every other product with `·` (`(1/2)·log`, `2·log`, `x·y`, `2^−1·x`). `l` is the left factor's Unicode text, `r` the right factor's ASCII
text (`uniMath` looked at the ASCII characters after the `*`). -/
def juxtapose (l r : String) : Bool :=
  -- the display's own test (`Display.uniAux.plainBefore`): a plain number or a bracketed fraction literal, not inside an
  -- exponent or a denominator
  let endsDigit := Display.uniAux.plainBefore l.toList.reverse
  let rs := r.toList
  let beforeName := match rs with
    | c :: rest => (c.isAlpha || (0x370 ≤ c.val && c.val ≤ 0x3FF)) && !(rest.head?.any fun d => d.isAlpha)
    | [] => false
  endsDigit && beforeName

/-- The default display: exactly `Display.uniMath (ascii d)` (checked by `Test/Adr74Print.lean`). -/
partial def uni : Doc → String
  | .lit s => s
  | .rat q => uniMinus (ratText q)
  | .add a b => s!"{uni a} + {uni b}"
  | .sub a b => s!"{uni a} − {uni b}"
  | .neg a => s!"−{uni a}"
  | .mul a b => let l := uni a; if juxtapose l (ascii b) then l ++ uni b else s!"{l}·{uni b}"
  | .div a b => s!"{uni a}/{uni b}"
  | .zpow a k =>
    let ds := (toString k.natAbs).map supDigit
    s!"{uni a}{if k < 0 then "⁻" else ""}{ds}"
  -- an integer exponent is superscript, as `uniMath` made of `^3` and `^(-3)`; a fraction stays `^(1/2)`, `^(−1/2)`
  | .rpow a q =>
    if q.den == 1 then
      s!"{uni a}{if q < 0 then "⁻" else ""}{(toString q.num.natAbs).map supDigit}"
    else s!"{uni a}^{uniMinus (ratText q)}"
  | .fn f a => s!"{f}({uni a})"
  | .abs a => s!"|{uni a}|"
  | .logAbs a => s!"log|{uni a}|"
  | .paren a => s!"({uni a})"

/-! ## LaTeX (MathJax subset, §17.2) -/

/-- The function names: MathJax's macros where it has them, `\operatorname` otherwise. -/
def latexFn (f : String) : String :=
  if ["exp", "log", "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "arctan", "arcsin",
      "arccos"].contains f
  then "\\" ++ f else "\\operatorname{" ++ f ++ "}"

/-- A rational in LaTeX: `3`, `-3`, `\frac{2}{3}`, `-\frac{2}{3}`. -/
def latexRat (q : ℚ) : String :=
  if q.den == 1 then toString q.num
  else (if q < 0 then "-" else "") ++ s!"\\frac\{{q.num.natAbs}}\{{q.den}}"

/-- Parentheses dropped where `\frac` or a superscript already groups. -/
def unparen : Doc → Doc
  | .paren a => a
  | d => d

mutual
/-- A power's base in LaTeX: a power of a power in `\left( \right)`. -/
partial def latexBase : Doc → String
  | d@(.zpow _ _) | d@(.rpow _ _) => s!"\\left({latex d}\\right)"
  | d => latex d

/-- The LaTeX text. -/
partial def latex : Doc → String
  | .lit "pi" => "\\pi"
  | .lit s => s
  | .rat q =>
    -- a negative rational inside a product keeps its parentheses, as the ASCII does
    if q < 0 then s!"\\left({latexRat q}\\right)" else latexRat q
  | .add a b => s!"{latex a} + {latex b}"
  | .sub a b => s!"{latex a} - {latex b}"
  | .neg a => s!"-{latex a}"
  | .mul a b =>
    let l := latex a
    if juxtapose (uni a) (ascii b) then l ++ latex b else s!"{l} \\cdot {latex b}"
  | .div a b => s!"\\frac\{{latex (unparen a)}}\{{latex (unparen b)}}"
  -- a power of a power keeps its parentheses, `\left({x}^{\frac{1}{2}}\right)^{7}`: a double superscript reads as one
  -- power (the lead, 2026-12-24, on `√x⁷`: "in every style")
  | .zpow a k => s!"\{{latexBase a}}^\{{k}}"
  | .rpow a q => s!"\{{latexBase a}}^\{{latexRat q}}"
  | .fn "floor" a => s!"\\left\\lfloor {latex a} \\right\\rfloor"
  | .fn f a => s!"{latexFn f}\\left({latex a}\\right)"
  | .abs a => s!"\\left|{latex a}\\right|"
  | .logAbs a => s!"\\log\\left|{latex a}\\right|"
  | .paren a => s!"\\left({latex a}\\right)"
end

/-! ## JSON `dform/1` (§17.1) -/

/-- The tree, one object per node: `{"op": …, …}`. -/
partial def exprJson : DExpr → Json
  | .x => Json.mkObj [("op", "x")]
  | .param i => Json.mkObj [("op", "param"), ("index", i)]
  | .rat q => Json.mkObj [("op", "rat"), ("num", q.num), ("den", q.den)]
  | .pi => Json.mkObj [("op", "pi")]
  | .add a b => Json.mkObj [("op", "add"), ("args", Json.arr #[exprJson a, exprJson b])]
  | .mul a b => Json.mkObj [("op", "mul"), ("args", Json.arr #[exprJson a, exprJson b])]
  | .neg a => Json.mkObj [("op", "neg"), ("arg", exprJson a)]
  | .inv a => Json.mkObj [("op", "inv"), ("arg", exprJson a)]
  | .zpow a k => Json.mkObj [("op", "zpow"), ("arg", exprJson a), ("k", k)]
  | .rpow a q => Json.mkObj [("op", "rpow"), ("arg", exprJson a), ("num", q.num), ("den", q.den)]
  | .exp a => un "exp" a | .log a => un "log" a | .abs a => un "abs" a
  | .sin a => un "sin" a | .cos a => un "cos" a | .tan a => un "tan" a
  | .cot a => un "cot" a | .sec a => un "sec" a | .csc a => un "csc" a
  | .sinh a => un "sinh" a | .cosh a => un "cosh" a | .tanh a => un "tanh" a
  | .coth a => un "coth" a | .sech a => un "sech" a | .csch a => un "csch" a
  | .arctan a => un "arctan" a | .arcsin a => un "arcsin" a | .arccos a => un "arccos" a | .floor a => un "floor" a
  | .y => Json.mkObj [("op", "y")]
  -- the coefficients are a Mathlib `ℚ[X]`, which compiled code cannot read (step 0's computability check)
  | .algRoot _ k => Json.mkObj [("op", "algRoot"), ("k", k)]
where
  un (f : String) (a : DExpr) : Json := Json.mkObj [("op", f), ("arg", exprJson a)]

/-- How the display relates to the proof (§17.1). -/
inductive Label where
  | provedAsPrinted
  | checkedNumerically
  | provedNotPrinted
  deriving BEq, Repr

def Label.text : Label → String
  | .provedAsPrinted => "proved-as-printed"
  | .checkedNumerically => "checked-numerically"
  | .provedNotPrinted => "proved-not-printed"

/-- A displayed formula as JSON `dform/1`: the tree, its texts, the label, and where it holds with its theorem. Root
sums are counted only: their `ℚ[X]` cannot be read in compiled code yet. -/
def formJson (v : String) (d : DForm) (label : Label) (holds thm : String) : Json :=
  let doc := ofDExpr v d.main
  Json.mkObj [("schema", "dform/1"), ("variable", v), ("main", exprJson d.main),
    ("root_sums", d.sums.length),
    ("shown", Json.mkObj [("unicode", uni doc), ("ascii", ascii doc), ("latex", latex doc)]),
    ("label", label.text), ("holds", holds), ("theorem", thm)]

/-! ## The entry points -/

/-- The input-syntax text of a formula in the variable `v`. -/
def toAscii (v : String) (d : DExpr) : String := ascii (ofDExpr v d)

/-- The default (Unicode) display of a formula in the variable `v`. -/
def toUni (v : String) (d : DExpr) : String := uni (ofDExpr v d)

/-- The LaTeX text of a formula in the variable `v`. -/
def toLatex (v : String) (d : DExpr) : String := latex (ofDExpr v d)

end Risch.Tool.Print
