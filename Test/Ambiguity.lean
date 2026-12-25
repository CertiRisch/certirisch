import Tool.Run

/-!
# Printed formulas that two common conventions read the same way (the final review 3, 2026-12-24)

The printer's one rule: a factor follows without `·` only after a plain number or a bracketed fraction literal, never
inside an exponent or a denominator (`Display.uniAux`, `plainBefore`): `2^−1·x`, `x^(1/2)·3`, `x/2·y`, `(1/2)x`, `3x`.
The test for the class: each printed formula is read by the tool's reader as printed and as the other common convention
groups it (`Display.otherConvention`: a run of juxtaposed factors right after `^` or `/` as one group, `2^−1x` as
`2^(−1x)`, `1/2x` as `1/(2x)`); if the two readings differ the text is ambiguous (`Outcome.ambiguousTexts`). Over the
corpus and the reviewer's inputs: `scripts/claims_corpus.py` (the hidden mode's `ambiguous`). Negative controls (rule 9):
the old printer's texts are flagged.
-/

open Risch.Tool Risch.Printed

namespace Risch.Tool.TestAmbiguity

-- the rule
#guard Display.uniMath "2^-1*x" == "2⁻¹·x"
#guard Display.uniMath "x^(1/2)*3" == "x^(1/2)·3"
#guard Display.uniMath "x/2*y" == "x/2·y"
#guard Display.uniMath "1/2*x" == "(1/2)x"
#guard Display.uniMath "3*x" == "3x"
#guard Display.uniMath "(1/3)*x" == "(1/3)x"
#guard Display.uniMath "2*x^2" == "2x²"

-- a fraction after `·` belongs to the product (`1*1/2*x` is `(1·1)/2·x`), so it is not bracketed as a literal
#guard Display.uniMath "1*1/2*x" == "1·1/2·x"
-- a name after a name keeps its `·` (`−x·x`; the closing-bracket test once matched `(−x`)
#guard Display.uniMath "-x*x" == "−x·x" && Display.uniMath "(-x*x)" == "(−x·x)"

-- the other convention
#guard Display.otherConvention "2^−1x" == "2^(−1x)"
#guard Display.otherConvention "1/2x" == "1/(2x)"
#guard Display.otherConvention "x/2·y" == "x/2·y"
#guard Display.otherConvention "(1/2)x" == "(1/2)x"
#guard Display.otherConvention "2^−1·x" == "2^−1·x"

/-- The two readings of a printed text differ. -/
def ambiguous (t : String) : Bool :=
  let t' := Display.otherConvention t
  t' != t && match FinalClaim.readOne "x" [] (DispCheck.prep t), FinalClaim.readOne "x" [] (DispCheck.prep t') with
    | some a, some b => !FinalClaim.strictTree a b
    | some _, none => true
    | _, _ => false

-- a superscript after a caret exponent, read the other way round (the lead, 2026-12-24): `x^−2³` as `(x^−2)³`
#guard Display.otherConvention "x^−2³" == "(x^−2)³"
#guard Display.otherConvention "x^(−2³)" == "x^(−2³)"
#guard Display.otherConvention "x⁻⁸" == "x⁻⁸"
-- the printer brackets every caret exponent that is not a single number or letter without a sign
#guard (match parseD "x^-2^3" with | .ok (src, _) => Display.uniMath (readSrcText src) | .error _ => "") == "x^(−2³)"
#guard (match parseD "x^(4^3)" with | .ok (src, _) => Display.uniMath (readSrcText src) | .error _ => "") == "x^(4³)"
#guard (match parseD "x^n" with | .ok (src, _) => Display.uniMath (readSrcText src) | .error _ => "") == "x^n"
-- a parametric power's answer brackets its exponent (`x^(n²)`), and a typed curve's `x^-2` is the superscript `x⁻²`
#guard (run "1/x^n^2").ambiguousTexts ["n"] == []
#guard ((run "1/x^n^2").display.getD "").contains "^(n^2)"
#guard Display.uniMath "y/x^-2" == "y/x⁻²" && Display.uniMath "x^-2^3" == "x^(−2³)"
-- negative controls: the old printer's texts are ambiguous
#guard ambiguous "x^−2³"
#guard ambiguous "2^−1x"
#guard ambiguous "1/2x"
#guard ambiguous "x/2x"
-- the new printer's are not
#guard !ambiguous "2^−1·x" && !ambiguous "(1/2)x" && !ambiguous "x/2·x" && !ambiguous "3x²" && !ambiguous "x^(−2³)"
#guard (run "x^-2^3").ambiguousTexts [] == []
-- end to end: answers print nothing ambiguous
#guard (run "2^(-1)*x").ambiguousTexts [] == []
#guard (run "1/2*x^2").ambiguousTexts [] == []

-- the four small fixes (recorded 2026-12-24)
-- (a) a refused input's integral line through the input's printer: `x^(2^64)`, never `x²^64`
#guard (headlineLhs { input := "x^2^64", verdict := "notAnswered" }).startsWith "∫ x^(2^64)"
-- (b) a withdrawn formula's existence keeps the powers' condition
#guard (run "x^x*(1+log(x))+1/(x^4-2*x/10^18)").claim.bases.contains "x > 0"
-- (c) a negated numeric power is evaluated (`x^(-2^2)` is x⁻⁴, proved as printed); a large result is not (`2^64`)
#guard expLit? (.pow (.num "2") (.num "64")) == none && expLit? (.pow (.num "2") (.num "9")) == some 512
#guard expLit? (.paren (.neg (.pow (.num "2") (.num "2")))) == some (-4)
#guard (run "x^(-2^2)").claim.kind == .shownProved
-- (d) a zero answer ("= C") is the formula 0, proved as printed
#guard (run "0").claim.kind == .shownProved

/-! ## Signs, products and brackets in every order (the lead, 2026-12-24, after `−xx`)

Generated, not only by hand: from the atoms `x` and `(x+1)`, every text built by up to two of: a sign `-u`, brackets
`(u)`, a product `u*v` (either order), a power `u^2`; each must print (`Display.uniMath`) with one reading
(`ambiguous`) and read back from the display to the same tree as from its ASCII text. -/

def atoms : List String := ["x", "(x+1)"]
def step (u : String) : List String :=
  ["-" ++ u, "(" ++ u ++ ")", u ++ "^2"] ++ atoms.flatMap fun a => [u ++ "*" ++ a, a ++ "*" ++ u, a ++ "*-" ++ u]
def generated : List String := (atoms ++ atoms.flatMap step).flatMap fun u => u :: step u

/-- The display reads back to the ASCII text's tree, and with one reading. -/
def displayOk (s : String) : Bool :=
  let u := Display.uniMath s
  !ambiguous u && match FinalClaim.readOne "x" [] (DispCheck.prep s), FinalClaim.readOne "x" [] (DispCheck.prep u) with
    | some a, some b => FinalClaim.strictTree a b
    | none, none => true
    | _, _ => false

-- the lead's examples
#guard ["-x*x", "x*-x", "-(x)*x", "(-x)*x", "x*(-x)^2", "-x^2*x", "-(x+1)*x"].all displayOk
-- all generated texts (200)
#guard generated.length == 200
#guard generated.all displayOk
-- negative control: the old display of `-x*x` fails
#guard !(match FinalClaim.readOne "x" [] (DispCheck.prep "-x*x"), FinalClaim.readOne "x" [] (DispCheck.prep "−xx") with
  | some a, some b => FinalClaim.strictTree a b
  | none, none => true
  | _, _ => false)

end Risch.Tool.TestAmbiguity
