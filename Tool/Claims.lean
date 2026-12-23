import Tool.Explain

/-!
# ADR 0077 step B: the tool's claims, typed (B1: recorded beside today's text)

What an answer claims, as data: the verdict, how the display relates to the proof (`Label`), what form was proved
(`Form`: in every exp/log structure, on intervals, near each point, along each real branch), and on what the claim is
made (`Basis`: the "Read as" tree, or the route's own input, ADR 0077 C's requirement 1). B1 records a claim at each
route beside the strings it prints today, and `statusLine` generates the status line from it. B1 changes no output:
`--claims` (a check, not an output mode) reports where the generated line differs from today's, which is B2's list of
rule-14 changes. B2 prints the generated text.
-/

namespace Risch.Tool.Claims

/-- What the claim is about (ADR 0077 C, requirement 1). B1 sets `engineInput` everywhere: no route has a proved
lowering from the "Read as" tree yet (runQ's `lowerQ_real` is the first, for C). -/
inductive Basis where
  | readTree
  | engineInput
  deriving BEq, Repr, Inhabited

/-- The form proved (the lead's ruling, 2026-12-22: each claim carries it; the germ form reads as weaker). -/
inductive Form where
  /-- in every exp/log structure (`integrateExpr_sound`'s reading) -/
  | realization
  /-- on each interval where the conditions hold -/
  | interval
  /-- near each point where the integrand is defined -/
  | germ
  /-- along each real branch of a typed curve -/
  | branches
  deriving BEq, Repr, Inhabited

/-- How the printed formula relates to the proof (ADR 0074 §17.1's labels, refined). -/
inductive Label where
  /-- the printed formula is the proved one, or a checker proved it as printed -/
  | provedAsPrinted
  /-- the printed formula rewrites the proved one; the rewrite is checked numerically -/
  | rewrittenChecked
  /-- existence is proved; the printed formula was found separately and checked numerically -/
  | separateChecked
  /-- existence is proved; no formula is printed -/
  | provedNotPrinted
  deriving BEq, Repr, Inhabited

inductive Verdict where
  | integral
  | notElementary
  | refusal
  deriving BEq, Repr, Inhabited

/-- **Where a statement holds** (B2): the set the route proved it on, in the words the layout prints. -/
inductive Where where
  /-- every real `x` (one interval: the whole line) -/
  | everywhere
  /-- the listed intervals, separately (`x < −1`, `−1 < x < 1`, …; the constant may differ on each) -/
  | intervals (texts : List String)
  /-- the integrand's own conditions, as one clause (`x ≠ 0 and log(x) + 3 ≠ 0`) -/
  | conditions (text : String)
  /-- each open interval where the integrand and the formula shown are both defined (the analytic session's sentence,
  ADR 0076 §17), with an optional named bound (`x > 0`) that a proved check accepted -/
  | definedBoth (bound : Option String)
  /-- near each point where the integrand is defined (a germ) -/
  | nearPoints
  /-- along each real branch of a typed curve -/
  | branches (curve : String)
  /-- no set is claimed (refusals) -/
  | unstated
  deriving BEq, Repr, Inhabited

/-- **A claim** (B1). -/
structure Claim where
  verdict : Verdict
  label : Label := .provedAsPrinted
  form : Form := .realization
  /-- B2: where the claim holds -/
  where_ : Where := .unstated
  basis : Basis := .engineInput
  /-- the route that made it (for B1's report; B2 drops route-specific wording) -/
  route : String := ""
  deriving BEq, Repr, Inhabited

/-- **The status line a claim prints** (B1: today's texts, chosen from the claim; `none` for refusals, whose text is
their reason). Where today two routes word the same claim differently, the route decides, and B1's report lists it. -/
def Claim.statusLine (c : Claim) : Option String :=
  match c.verdict, c.label, c.form with
  | .refusal, _, _ => none
  | .notElementary, _, _ => some Explain.provedShort
  | .integral, .provedAsPrinted, _ => some Explain.provedShort
  | .integral, .rewrittenChecked, _ => some Explain.provedCompact
  | .integral, .separateChecked, .germ => some Explain.routedChecked
  | .integral, .separateChecked, _ => some Explain.existsChecked
  | .integral, .provedNotPrinted, _ => some Explain.routedNotShown

end Risch.Tool.Claims
