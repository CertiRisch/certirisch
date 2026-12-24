import Tool.Run

/-!
# Formulas inside sentences read back to their trees (the lead, 2026-12-24)

Every formula the tool prints inside a sentence (the parameters' conditions, "x^n is taken for x > 0.", the odd roots'
"x^(1/3) is taken for x > 0.", "At n = −1: …") is recorded with the tree it was printed from (`Outcome.sentenceForms`),
and `Outcome.sentencesOk` reads each text back as the final claim reads the shown text (`FinalClaim.readOne`) and asks for
exactly that tree (`Atoms.sameY`). Over the corpus: `scripts/claims_corpus.py` (the hidden `--internal-claims` mode's
`sentences_ok`). Here: the lead's inputs, and **negative controls** (rule 9): the two slips of 2026-12-24 (`x^2x` without
parentheses; `1·1/x`, which reads back as another tree), and a text with the wrong number.
-/

open Risch.Tool Risch.Printed

namespace Risch.Tool.TestSentenceForms

def ok (s : String) : Bool :=
  let o := run s
  let ps := match parseD o.input with | .ok (src, _) => srcParams o.var src | .error _ => []
  o.sentencesOk ps

def forms (s : String) : List String := (run s).sentenceForms.map (·.1)

-- the lead's inputs: each has formulas in its sentences, and every one reads back
#guard ["x^n", "x^(2*x)*(log(x) + 1)*exp(x^x)", "1/x", "-x^n", "(x+1)^(1/3)"].all ok
#guard !(forms "x^n").isEmpty && !(forms "-x^n").isEmpty && !(forms "x^(2*x)*(log(x) + 1)*exp(x^x)").isEmpty
#guard (forms "x^n").contains "x^n" && (forms "x^n").contains "−1"
#guard (forms "x^(2*x)*(log(x) + 1)*exp(x^x)").contains "x^(2x)"
-- more: a two-parameter condition, an exponent with a fraction, x^n·log(x) (template 1 through the checker)
#guard ["x^n*log(x)", "x^(-2 - 1/x)*(1 - log(x))", "(a*x+b)^n", "exp(a*x)*exp(b*x)"].all ok
-- a literal unit factor in the input (`((1))*((x)^(-1))`, corpus): the sentence prints `x⁻¹`, and is compared with the
-- printed tree (`dropUnit`), so it reads back (the corpus comparison of 2026-12-24 found it refused)
#guard ok "(exp((((-2) + ((-1))*(((1))*((x)^(-1)))))*(log(x))))*(((1) + ((-1))*(log(x))))"
#guard (forms "(exp((((-2) + ((-1))*(((1))*((x)^(-1)))))*(log(x))))*(((1) + ((-1))*(log(x))))").contains "x^(−2 − x⁻¹)"

-- negative controls: the slips, as forms, are refused by the same reading
def formOk (f : FinalClaim.SentForm) : Bool := formReadsBack "x" [] f
-- `x^2x` reads as (x²)·x, not exp(2x·log x)
#guard !formOk ("x^2x", .exp (.mul (.mul (.rat 2) .x) (.log .x)))
#guard formOk ("x^(2x)", .exp (.mul (.mul (.rat 2) .x) (.log .x)))
-- `−2 − 1·1/x` reads as another tree than −2 − 1/x
#guard !formOk ("−2 − 1·1/x", .add (.rat (-2)) (.mul (.rat (-1)) (.inv .x)))
#guard formOk ("−2 − 1/x", .add (.rat (-2)) (.mul (.rat (-1)) (.inv .x)))
-- a wrong number
#guard !formOk ("−2", .rat (-1))
-- and an outcome with a wrong form recorded fails `sentencesOk`
#guard !({ run "x^n" with sentenceForms := [("x^2x", .exp (.mul (.mul (.rat 2) .x) (.log .x)))] }.sentencesOk ["n"])

-- the unit factor kept on the compared side is refused (the check is not loosened)
#guard !formOk ("−2 − x⁻¹", .add (.rat (-2)) (.mul (.rat (-1)) (.mul (.rat 1) (.zpow .x (-1)))))
#guard formOk ("−2 − x⁻¹", .add (.rat (-2)) (.mul (.rat (-1)) (.zpow .x (-1))))
#guard !formOk ("−2 − x⁻¹", .add (.rat (-2)) (.mul (.rat (-2)) (.zpow .x (-1))))
#guard !formOk ("−2 + x⁻¹", .add (.rat (-2)) (.mul (.rat (-1)) (.zpow .x (-1))))

end Risch.Tool.TestSentenceForms
