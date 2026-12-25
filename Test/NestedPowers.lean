import Tool.Run

/-!
# Nested powers are shown as they are read (the reviewer's finding, 2026-12-24)

`x^2^3` (that is `x^(2^3) = x⁸`) was shown as `∫ x²³ dx`, which reads as `x²³`, with its answer `x⁹/9` "exactly as
shown". Now: the input's printer puts an exponent that is itself a power in brackets (`srcText`), the Unicode display
never puts a superscript right after a superscript (`Display.uniAux`), and the proof pass reads the integrand as shown
back in every output form (its ASCII text, the Unicode display, the ASCII fallback) and gives no "exactly as shown"
unless each reads back to a tree the claim covers (`Outcome.integrandShownOk`). Over the corpus:
`scripts/claims_corpus.py` (`integrand_ok`, `answer_ok`). Negative controls (rule 9): the old display text, and an
outcome whose integrand text is wrong.
-/

open Risch.Tool Risch.Printed

namespace Risch.Tool.TestNestedPowers

/-- The integrand as the "Read as" line shows it, in Unicode. -/
def shown (s : String) : String :=
  match parseD s with
  | .ok (src, _) => Display.uniMath (readSrcText src)
  | .error _ => ""

/-- The shown text reads back to the input's own tree. -/
def readsBack (s : String) : Bool :=
  match parseD s with
  | .ok (src, _) =>
    let ps := srcParams "x" src
    match FinalClaim.integrandTrees "x" ps src none with
    | some (t :: _) => (FinalClaim.readOne "x" ps (DispCheck.prep (shown s))).any (FinalClaim.strictTree t ·)
    | _ => false
  | .error _ => false

#guard shown "x^2^3" == "x^(2³)"
#guard shown "x^(2^3)" == "x^(2³)"
#guard shown "x^(-2)^3" == "x^((−2)³)"
#guard shown "x^n^2" == "x^(n²)"
#guard shown "(x^2)^3" == "(x²)³"
#guard shown "x^2" == "x²"
#guard ["x^2^3", "x^(2^3)", "x^(-2)^3", "x^n^2", "(x^2)^3", "x^2", "x^(1/3)", "x^(2/3)^2", "x^-2", "x^(-1/2)"].all
  readsBack
-- the display never puts two superscripts side by side, whatever text it is given
#guard Display.uniMath "x^2^3" == "x²^3"
-- negative control: the old display `x²³` reads back as x to the 23rd, not as the integrand `x^(2^3)`
#guard match parseD "x^2^3" with
  | .ok (src, _) => match FinalClaim.integrandTrees "x" [] src none with
    | some (t :: _) => !(FinalClaim.readOne "x" [] (DispCheck.prep "x²³")).any (FinalClaim.strictTree t ·)
    | _ => false
  | .error _ => false

-- a numeric integer exponent is evaluated when reading (the lead, 2026-12-24): `2^3` is 8, `2^1` is 2, in the input and
-- in the read-back alike, so x^2^3 is x⁸, proved as printed, and sqrt((x+1000)^2^1) is |x + 1000| as typed
#guard expLit? (.pow (.num "2") (.num "3")) == some 8 && expLit? (.paren (.pow (.num "2") (.num "1"))) == some 2
#guard expLit? (.pow (.num "2") (.num "100")) == none && expLit? (.pow (.num "0") (.neg (.num "1"))) == none
#guard expLit? (.pow (.num "2") (.ident "n")) == none
#guard (run "x^2^3").integrandShownOk == some true
#guard (run "x^2^3").claim.kind == .shownProved
-- the "Read as" line may rewrite the integrand (`(sec 2x)^(-1)` shown `1/sec(2x)`): both trees are checked
#guard (run "((sec((2)*x))^(-1))").claim.kind == .shownProved
-- the finished text: the answer on the ∫ line, as printed in Unicode and ASCII and at any line width, reads back
#guard (run "x^2^3").answerShownOk == some true
#guard (run "cos(x)^3").answerShownOk == some true && (run "cos(x)^3").integrandShownOk == some true
-- the reviewer's planted wrong text (REVIEW-FINAL-2): the "Read as" text alone made wrong, the ∫ line right; each
-- finished text is read back on its own and compared with the integrand typed, so the check fails
def plantedReadAs : Outcome := { run "x^2^3" (proofPass := false) with readAs := some "x^23" }
#guard (proofPass plantedReadAs).integrandShownOk == some false
#guard (proofPass plantedReadAs).claim.kind != .shownProved
-- the signed condition (checkArcIv's e is the tree read back from the screen): with the "Read as" text planted wrong,
-- the screen tree is not the integrand, so the arcsin route's interval is not stated as proved
def plantedArc : Outcome := { run "arcsin(x)" (proofPass := false) with readAs := some "arcsin(2*x)" }
#guard (proofPass plantedArc).claim.kind != .shownProved
#guard (proofPass plantedArc).claim.where_ != .definedBoth (some "−1 < x < 1") true
#guard (proofPass (run "arcsin(x)" (proofPass := false))).claim.where_ == .definedBoth (some "−1 < x < 1") true
-- a not-elementary answer prints how its powers are read (analytic's review)
#guard (run "x^x").verdict == "notElementary" && (run "x^x").claim.bases.contains "x > 0"
-- negative control: the same outcome with a wrong integrand text (`x²³`) gets no "exactly as shown"
def wrongText : Outcome := { run "x^2^3" (proofPass := false) with integrand := some "x^23" }
#guard (proofPass wrongText).integrandShownOk == some false
#guard (proofPass wrongText).claim.kind != .shownProved

-- a fraction before a product in brackets (the final review, 2026-12-24): `(1/2)x`, never `1/2x` (read as 1/(2x));
-- `(1/2)·√x`; a denominator never juxtaposed (`x/2·y`, never `x/2y`); plain numbers as before
#guard Display.uniMath "1/2*x" == "(1/2)x"
#guard Display.uniMath "1/2*sqrt(x)" == "(1/2)·√x"
#guard Display.uniMath "-3/4*x^2" == "−(3/4)x²"
#guard Display.uniMath "x/2*y" == "x/2·y"
#guard Display.uniMath "3*x" == "3x"
#guard Display.uniMath "(1/3)*x" == "(1/3)x"
-- (the tool's reader takes `1/2x` as (1/2)·x, like the tree, so no read-back could catch it: the ambiguity is for people,
-- and the printer avoids it)

end Risch.Tool.TestNestedPowers
