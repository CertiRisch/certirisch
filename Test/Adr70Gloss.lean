import Tool.Explain
import Tool.Repl

/-!
# ADR 0070 §9.1: technical terms in the default output come with plain words

Every explanation line of the default output (`Tool/Explain.lean`) that uses a technical term also glosses it, by
a pinned phrase per term (the lead, 2026-12-15). **Negative control:** a line using a term without its gloss is
caught.
-/

namespace Risch.Tool.TestGloss

open Risch.Tool

/-- The technical terms the default output may use, each with the plain words that must accompany it. -/
def glossary : List (String × String) :=
  [("elementary", "built from x"), ("symbolic", "standing for"),
   ("principal branch", "the usual real value"), ("imaginary unit", "i² = −1"),
   ("elliptic", "where integrals usually aren't elementary"), ("genus", "where integrals usually aren't elementary"),
   ("residue", "roots of"), ("Euler", "2.718")]

def lines : List String :=
  [Explain.absLog, Explain.notElementary, Explain.rootSumComplex, Explain.rootSumReal, Explain.sqrtTerms, Explain.obligations, Explain.inputLog, Explain.proved,
   Explain.undefined none, Explain.logConst none, Explain.expConst none, Explain.radical .nested none, Explain.radical .mixed none,
   Explain.radical .several none, Explain.radical .single none, Explain.expRelation none,
   Explain.logRelation none, Explain.radical .single (some "√x"), Explain.radical .nested (some "√(x + √x)"), Explain.provedChecked, Explain.provedNotRechecked,
   Explain.formulaGaps "x" "1", Explain.absAt "x" ["-1", "1"], Explain.absGeneric, Explain.bareLogs,
   Explain.provedShort, Explain.provedCompact, Explain.gapsAt "x" ["1"], Explain.rootSumLine 3 1 "α^3 - 2",
   Explain.rootSumLine 2 0 "α^2 + 1", Explain.validWhere ["x"], -- U4b: the not-elementary claim and its definition are always printed together (`Tool/Run.lean`), so the
   -- definition glosses the claim; checked as one unit, and the claim alone is caught below
   Explain.notElemShort ++ " " ++ Explain.elemDef, Explain.special "the error function erf", Explain.unknownName "foo", Explain.unknownName "help", Explain.unknownName "dx",
   Explain.internal, Explain.trig "cos", Explain.param "a", Explain.pi, Explain.imag, Explain.reservedVar "e",
   Explain.reservedVar "i", Explain.reservedVar "pi", Explain.reservedClause "e", Explain.reservedClause "i",
   Explain.reservedClause "pi", Explain.fnVar "log", Explain.needVar "a*t^2" ["a", "t"],
   Explain.notAFunction "foo" "x", Explain.notYetInput "arctan", Explain.notYetInput "abs", Explain.pieces, Explain.varHint "x" ["a"], Explain.examples, Explain.examplesRepl]

def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

/-- The lines that use a term without its gloss. -/
def unglossed (ls : List String) : List (String × String) :=
  ls.flatMap fun l => (glossary.filter fun (t, g) => has l t && !has l g).map fun (t, _) => (t, l)

#guard unglossed lines = []

/-- U2r's default texts: `:help`, `:about`, the tutorial line and the tour's explanations. (The banner's summary
line "Decides elementary integrability, with proofs, for:" is the lead's text, 2026-12-15, and `:about` glosses
it.) -/
def replLines : List String :=
  [Content.help, Coverage.about, Coverage.tutorialLine] ++ Tutorial.tour.toList.map (·.explanation)

#guard unglossed replLines = []
-- negative control: a line with a term and no gloss is caught
#guard unglossed ["This integral is not elementary."] = [("elementary", "This integral is not elementary.")]
-- negative control (U4b): the claim line without its definition is caught
#guard unglossed [Explain.notElemShort] = [("elementary", Explain.notElemShort)]

end Risch.Tool.TestGloss
