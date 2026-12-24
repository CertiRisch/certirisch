# ADR 0077: the tool's claims as typed, proved statements

Status: A and B approved (the lead, 2026-12-22); C to be drafted, reviewed by the analytic session, then signed.
Owner: the main session. Reserved 2026-12-22 (`RESERVED.md`, merge `26f44d702`).

## 1. Why

What the tool asserts lives in strings today: `holds`, `notes`, `displayFrom`, `checked`, the `Reading` names. The
order in which inputs are tried lives in nested matches in `Tool/Run.lean`, with several parses of one input. The goal
(the lead, 2026-12-22) is one top-level statement: every claim the tool makes about the "Read as" tree is true in ADR
0072's semantics.

## 2. The plan (the lead's decisions)

- **A. One parse, an explicit ordered list of routes** with one interface. Parse failures come before the routes;
  they are not one. typed-g0's route is in the list. A gates on its own, with identical output on the full comparison
  set.
- **B. `Outcome` holds typed claims; every asserting text is generated from them,** with a test.
- **C. One top-level statement,** merged with the architecture document's §4 (`ARCHITECTURE-current.md`, accepted
  2026-12-22) into one design:
  - the route list, its claims and their proofs live in `Risch/`, with untrusted producers as parameters (as
    `routeExpr6`);
  - `Tool/` only parses, displays and prints;
  - `run_claims_true` follows from `integrate_sound` plus the display checkers' reading theorems and a lemma per
    post-run downgrade.

  The lead's requirements:
  1. each claim has a basis: `readTree`, or `engineInput` (proved about the route's own input; translation tested,
     not proved); a missing lowering lemma means `engineInput`;
  2. existence claims say elementary (`ElementaryOn`, or the germ form), not `∃ G : DForm`;
  3. non-vacuity: a claim names where its conditions are proved to hold, or says that isn't proved;
  4. soundness is a field of the route interface; `run_claims_true` by induction on the list;
  5. all asserting text is generated from claims, with a test;
  6. what stays outside is stated: reading typed text into the tree, the printer, time limits and process handling,
     compiled execution.

  Settled (the lead, 2026-12-22): each claim carries the form proved (interval or germ) with its conditions. The
  theorem is not restricted to `AdmQ`, and the germ form must read as weaker. When ADR 0076's option (b) or an
  interval form for runE arrives, only that route's claims change. Completeness per class is a separate, later
  theorem (`integrate_total_on`).
- **Order:** ADR 0074 §17's step 0 (merged `1d59ca2`), A, B, then C's draft to the analytic session, then to the lead.
- **Also (ADR 0074 §17 group C):** after A, the wording decisions on trig, arctan and parameters read the parsed tree's
  function names, not substrings of the input text.

## 3. Step A build log (2026-12-23; branch `adr77-stepA`)

- **One parse.** `runCoreD` parses once (`parseRawD`); the fold (`parseD`) and `analyze`'s reading
  (`Syntax.analyzeFrom`, `analyze` on a given parse) follow from it, in `Parsed`. The routes read `Parsed`, never the
  input text again. (The display checks after the run, `finalCheck` and the `∛` rewrite, still parse the input
  themselves; they move with steps B and ADR 0074 §17's.)
- **Not routes:** `notRead?` decides parse failures and the inputs this version does not take or must ask about.
- **The routes, in order,** each a `Route` (`name`, `accepts`, `run`: answers or declines):
  - `topRoutes`: typed curves (C7a's class runs and typed-g0's G0-Q), then the core run with its round trip;
  - `coreRoutes`: `trig` (`routeTrig3`, then `runQ`), `param` (`runE`), `integrateExpr`;
  - `fallbackRoutes`, after `integrateExpr`'s routable reports (`rootOverLog`, `expPair`): `routeExpr6`, its
    not-shown answer, `runC7a`, `runC7b`, the milestone-3 refusal, the absent-route refusal, the report's own
    refusal.
- **The interface for later:** claims (step B) and display trees (ADR 0074 §17) join `Route`. In C the list moves to
  `Risch/` with its soundness field.
- **Identical output** (the lead's condition): CLI text and `--json` identical between main's binary (`1d59ca2`) and
  this branch's, on all 1,665 distinct inputs of the full comparison set (the rescan's `inputs.txt`, `corpus2.txt`,
  `ctl-inputs.txt`) and on all 275 distinct MIT Integration Bee integrands (private, run from `~/sources-local`). Every
  route is exercised: of the rescan's answers, `routeTrig3` 1,086, `integrateExpr` 420, `routeExpr6` 72, `runQ` 23,
  `runC7a` 19 (typed curves and form 3), `runE` 18, `runC7b` 1. All 64 Test files importing Tool pass; preflight and
  the full lemma-map check passed.

## 4. Step B, the plan in detail (approved in outline 2026-12-22; this is the inventory it rests on)

**The claim type** (Tool-side in B; it moves to `Risch/` in C):
```lean
inductive Basis | readTree | engineInput            -- C's requirement 1 (B sets engineInput everywhere but runQ)
inductive Form  | interval | germ | realization      -- what was proved: on intervals, near each point, or in every
                                                     -- exp/log structure (integrateExpr_sound's reading)
inductive Label | provedAsPrinted | rewrittenChecked | separateChecked | provedNotPrinted
structure Claim where
  verdict : Verdict          -- integral | notElementary | refusal (with its kind)
  label   : Label            -- how the display relates to the proof (integral only)
  form    : Form
  basis   : Basis
  conds   : List String      -- where it holds, as the run states it (the `holds` sentence's parts)
  theorem : Reading          -- the covering theorem (today's `main`), and `also`
```

**The status lines today, and the claim each one becomes** (Explain, C7a, QIRoute; the `proofLines` list in
`toResult` is the set of them):

| Text (today) | Label | Form |
|---|---|---|
| `Explain.provedShort` "Proved in Lean (--details for the theorem)." | provedAsPrinted | realization / interval |
| `Explain.provedChecked` "…the formula printed here was also read back and checked again." | provedAsPrinted | interval |
| `Explain.provedCompact` "Proved in Lean in the form shown by --details; this display rewrites it algebraically." | rewrittenChecked | interval |
| `Explain.provedNotRechecked` | rewrittenChecked (not rechecked) | interval |
| `Explain.existsChecked` "An antiderivative is proved to exist on each interval; this formula is checked numerically." | separateChecked | interval |
| `Explain.existsProved` + `Explain.separateChecked` | separateChecked | interval |
| `Explain.routedChecked` "…to exist near each point…; this formula is checked numerically." | separateChecked | germ |
| `Explain.routedNotShown`, `routedNotReal` | provedNotPrinted | germ |
| `QIRoute.noteCheckT` "Proved as printed: the library's checker confirms…" | provedAsPrinted | interval (AdmQ) / germ |
| `QIRoute.noteNumeric` | rewrittenChecked | interval / germ |
| `C7a.dispChecked`, `sumsChecked`, `branchChecked` | rewrittenChecked | interval, along each branch |
| `Explain.notElemShort` (+ `elemDef`) | — (notElementary) | interval / germ / realization |

**The `holds` sentences** (26 assignment sites: C7a, C7b, QIRoute, Result, Run) become `conds` plus `form`; the
sentence is printed from them. **The generator** replaces `toResult`'s string tests (`proofLines`, `rewriteLines`,
`claimsOk`, the `displayFrom` rewrite): one function from `Claim` to the status line, the `holds` sentence and JSON's
`label`, with a test that every asserting text in a result comes from it.

**Expected output changes** (each recorded under rule 14 when B is built): texts that say the same claim in two
wordings today become one wording; the germ form reads as weaker everywhere ("near each point"), as the lead ruled.
No verdict changes.

## 5. Step B1 (2026-12-23; branch `adr77-stepB`, work in progress, nothing gated)

- `Tool/Claims.lean`: the claim type (`Verdict`, `Label`, `Form`, `Basis`, `Claim`) and `Claim.statusLine`, which
  picks today's texts from a claim.
- `Outcome.claimOf` (`Tool/Run.lean`): a claim read from the outcome's typed fields only (verdict, kind, route,
  `checked`, `displayFrom`, the main reading's form), never from its prose.
- `Test/Adr77Claims.lean`: on 25 inputs from every route, the generated status line against the printed one.
- **Finding:** 12 of 25 differ, because the typed fields do not carry what the text says.
  - runQ's "proved as printed" (`checkQ`) and its germ form are not in `checked`/`displayFrom`.
  - routeExpr6's existence "near each point" and the trig route's existence "on each interval" are worded per route.
  - The typed curves' "checked along each real branch" and the parametric answers' status are in their own lines.
  So a claim cannot be recovered after the fact: **each route must set its claim where it decides its text**. That is
  B2's design, now measured, not assumed. B2 sets `claim` at each route (QIRoute, C7a/C7b, the trig route, routeExpr6,
  runE, integrateExpr's three forms), prints the status line from it, and records each changed wording under rule 14.

## 6. Step B2 (2026-12-23/24; branch `adr77-stepB`)

The lead's wording (approved 2026-12-23: four templates, the non-answer texts, choices (A)–(C); binding texts in the
session's wording list) is printed from one typed claim per answer.

- **`Tool/Claims.lean`** (rewritten): `Where` (every real x, listed intervals, conditions, "where both are defined"
  with an optional bound, "where the integrand is defined", near each point, a stated clause), `Kind` (shown formula
  proved; another form proved; existence only; not elementary; not printed; a check failed; refusal; time limit; parse
  error), and `Claim` (kind, set, the conditions kept inside the sentence, whether C may differ per interval, whether
  the shown text was checked numerically, the root-sum note, the parametric qualifier). `Claim.lines` renders the
  templates per front end: "(see --details)" on the command line, "(see :details)" in the REPL, "(see Details below)"
  on the page.
- **Each route sets its claim where it decides its answer** (B1's finding): integrateExpr (certified, hyp, main and
  Σ forms), the trig route (whole line, intervals, the stopgap's upgrade), runQ (checkT/checkQ as printed; numeric as
  another form; `defOn` for "for x > 0"), ArcRoute, routeExpr6, runE (ADR 0073's factors "for all values of a with
  a ≠ 0"; else the parameters treated as symbols), C7a (form 3 per gap; typed genus 0; typed curves), C7b, the ∛
  passes, finalCheck's withholding (case 4), the not-printed outcomes (case 3), refusals, time limits and parse
  errors (from the outcome's kind). `claimsOk` checks the typed claim: template 1 needs `theoremForm = display`;
  template 2 a proved form and a numerical check of the exact text; template 3 the numerical check.
- **Bundled checks** (`Tool/Proved.lean`, the lead, 2026-12-23): `byT` (`checkT`), `byQ` (`checkQ` and `segCheck`
  on the same interval, `checkQ_antiderivOn`'s `SegOK`), `byC` (`checkC` and every `condsC` denominator nonzero at
  every real point, by Sturm isolation: `nzAll`, `nzAll_sound` from `isolate_length`), each with its soundness theorem
  whose only hypotheses are those the sentence names. `Test/ProvedBundles.lean` reads every file under `Tool/` and
  fails if any other file names `checkT`, `checkQ`, `checkC` or `checkR` in code; controls: flagged and unflagged
  snippets, `Tool/Proved.lean` itself flagged when not excluded, and (run by hand) a copy of `Tool/` with one injected
  bare call, refused at its line. analytic's `checkArc` is already a bundled check in `Risch/` and stays.
- **Typed curves proved as printed** (example 19): `CurveProved.provedY` (read-back with `y`, producer by extended
  Euclid) through `byC`; then template 1 "along each real branch y of F = 0, on each interval where its ∂/∂y is
  nonzero and the integrand and the formula shown are defined"; otherwise the germ theorem's set ("near each point
  where both sides are defined, for any root y of …"), not "along each real branch".
- **The stretch rule** (DispCheck, the lead, 2026-12-23): a sample point where the integrand is defined at `x` and
  `x ± 10⁻³` while the formula is defined at none of the three refuses the formula (`check`) or counts as a
  disagreement (`counts`, finalCheck); only when the formula is defined at some sample point (a sum over roots, which
  the evaluator cannot read, is not refused by it). `Test/DispCheckStretch.lean`: `arcsin(x) + 1/x` with the old
  formula `x·arcsin(x) + √(1 − x²) + log(x)` refused, with `log|x|` accepted; `tan(x/2)` at odd multiples of π in
  `(2/√3)·arctan(tan(x/2)/√3)` accepted; the integrand's domain edge (`√x` near 0) not a miss.
- **The stopgap overrun guard** (the lead, 2026-12-23): the CLI child prints its plain result before the pass and
  the pass's after it; the parent keeps the last complete result, also after killing the child at the limit
  (`lastResult`). The web entries print the plain answer on stderr (`certirisch-early: `), the worker forwards it to
  a page that asks (`wantEarly`), and both pages show it when their 60 s limit cuts the pass off.
  `Test/StopgapOverrun.lean` (CLI: a 30 s hang under a 5 s limit keeps the answer; control without the early line
  loses it; no hang shows the pass's result) and `web/parity/overrun.mjs` (the same three cases on both pages, run on
  the web build).
- **Truncated decimals** (`Tool/RealRoots.lean`, `Test/ApproxTrunc.lean`): digits before "…" are cut off, not rounded.
- **Rule 14 (changed expectations).** Only wording changes, no verdict changes: each changed pin is commented at its
  guard (Adr65C7aTool, Adr70Answered, Adr70ConstName, Adr70ConstRoots, Adr70ParamNE, Adr70TrigGcd,
  Adr70Tutorial, Adr70U1, Adr70U2, Adr70U4, Adr70U4b, Adr70U4c, Adr70U5, Adr70U5Loc, Adr70UR, Adr70URParity). Old →
  new, in kind: "Holds …" + "Proved in Lean (--details for the theorem)." → one template sentence; "No elementary
  formula has this derivative: proved, not a failed search." + the definition → the headline "… cannot be written as an
  elementary formula." + "Proved in Lean, not a failed search (see --details)." (the definition under --details,
  choice (A)); "For symbolic n, … is not an elementary function." → "For a generic n, … cannot be written as an
  elementary formula."; "Proved for all parameter values with a ≠ 0; … not covered" → "Proved in Lean, exactly as
  shown, for all values of a with a ≠ 0, …"; refusals and time limits → "∫ … dx: not answered by this version." /
  "… within N s." with the reason and "This doesn't tell you whether an elementary formula exists."; proved but not
  printed → "∫ … dx has an elementary antiderivative, but this version can't print it yet."; "-0.7549…" → "-0.7548…"
  (truncated). The JSON's `holds` is the claim's first line under a formula (null for the other layouts).
- **Corpus** (the 1,666 inputs of the trig claims run, `scripts/claims_corpus.py`, compiled `certirisch`): 1,666 of
  1,666 pass `claimsOk`, 0 violations, 23 timeouts at 120 s (29 before); no verdict changes besides 6 timeouts now
  answered; no answer loses its formula (so the stretch rule withholds none of these); no integral ↔ notElementary
  flip.
- **Not following a template (for the lead):** examples 14 and 15 stay on template 3 ("near each point"): the
  interval theorems (`g0_cross_of_hyps`, `hypB_along6`) need `KHypsK` on the whole interval, which no proved check
  computes (`khyps_prin` gives it at one point). The trig route's interval existence (template 3) rests on
  `trig_cross_of_hyps`, whose antiderivative agrees with an elementary real form off finitely many points. The
  parametric notElementary line keeps the theorem's reading ("n treated as a symbol (… such as n = π)"), not "every
  transcendental n" (that needs ℚ(n) ≅ ℚ(t) for each transcendental t, not stated in Lean). Example 5's Σ says "The form
  shown was not checked numerically." when its written-out terms were not evaluated.

## 7. ADR 0078's checker in the tool: the final claim (2026-12-24; branch `checka-callsite`)

The lead's terms (2026-12-24): one place, after every route, just before the claim is set; accepted → template 1;
refused or out of budget → today's claim; never a formula or a verdict changed; then the trig stopgap removed except
for formulas with ⌊·⌋.

- **Where:** `Run.proofPass` (in `run`, in the CLI's `budgetedRun` after the plain answer is printed, and in both web
  entries after theirs: the overrun guard of §6 covers it). It calls `Run.finalClaim`, the seam.
- **`finalClaim o d fs ev ps`:** only for an `integral` answer with a display whose claim is not already template 1 (so a
  stronger or equal claim is never replaced: the trig route's whole line, named bounds, ADR 0073's parametric claims).
  `d` are the trees of the texts shown, `fs` the integrand's trees, `ev` the evidence source. Accepted when
  `Proved.byA` accepts every pair (`FinalClaim.accepts`): the claim becomes template 1, `theoremForm := display`, the
  main reading `rAtoms` (the library's `Risch.Display.Atoms.checkA_sound`, which `Proved.byA_sound` restates). Otherwise the same outcome. The tool passes the producer
  (`Atoms.Prod.certify`); only `Test/Adr78FinalClaim.lean` passes hand-made evidence.
- **The read-back** (the lead's rule 2 at ADR 0078's signature; the Unicode and ASCII texts, not the LaTeX or JSON
  forms): the display read as its Unicode text turned to ASCII
  and as read directly must give one tree (else nothing is claimed: `√x⁷`); the ASCII form, when it is another text
  (`exp((1/2)*log(1 - x^2))` beside `√(1 − x²)`), is checked as its own tree; no folding; `∛`, `∜`, `cbrt` not read;
  typed curves (`… where F = 0`) not read (`checkC` stays theirs). The integrand: as typed and, when it differs, as its
  "Read as" line reads; both must pass. Parameters: every other name in the input, in order of first appearance, read
  as `DExpr.param i` in both (`ToDExpr.ofSrcP`).
- **The sentence:** "Proved in Lean, exactly as shown, on each interval where the integrand and the formula shown are
  both defined; C may differ on each (see --details)." When both trees are proved defined everywhere
  (`Risch.Analytic.ArcG0.definedEverywhere_sound`), "Proved in Lean, exactly as shown, for every real x (see
  --details)." With parameters, after "exactly as shown,": "for all values of a with a ≠ 0" (conditions of `domC` with no
  `x`), else "for all values of a for which both are defined". With an odd root of something that can be negative (in
  the formula or the integrand), the signed sentence follows (ADR 0078 §14 item 3): "x^(1/3) is taken for x > 0."
- **Not covered** (each keeps the former claim): sums over roots (`RootSum` is outside `DExpr`), typed curves, `∛`/`∜`,
  ⌊·⌋ (refused by `checkA`; the stopgap stays for them), notElementary answers, answers whose display does not read
  back to one tree; a formula or integrand over 400 nodes or containing `y` (`Atoms.Prod.certify` returns none; 77 of
  ADR 0078's 3,400 corpus answers are over the node cap); no certificate found by the producer, or one over the
  checker's budget of 200,000 units; a run that already used more than 3/4 of its time limit (45 s of the default 60,
  and of the web pages' 60), where the pass does not start, so on slow inputs the claim can differ between two runs
  (analytic, 2026-12-24: `tan(x/3)*(cos(x/3)+csc(x/2))`); the LaTeX and JSON forms (not read back).
- **Root powers** (the lead, 2026-12-24): `sqrt(x)^7` prints `(√x)⁷`, never `√x⁷`; `cbrt(x)^2` prints `(∛x)²`;
  `RoundTrip.unicodeOk` compares trees without grouping parentheses; LaTeX puts a power of a power in `\left( \right)`.
- **Measured** (the 1,666-input corpus, compiled `certirisch`, `~/scratch/pv4/who2.jsonl`): of 1,252 integral answers,
  902 proved as printed by the one checker, 268 by their route's own theorem (as before), 75 trig interval answers and 6
  with ⌊·⌋ on their former templates. The stopgap proved none that the one checker had not, so it now runs only for a
  formula with ⌊·⌋.
- **Reviewer items** (the lead): the commit and the checksums of `Tool/FinalClaim.lean`, `Tool/Proved.lean`,
  `Tool/AtomsProd.lean`, `Tool/Run.lean` are in the gate record; the command for a typed input is
  `certirisch --details 'INPUT'` (the claim line, and under Details the note "proved as printed: ADR 0078's checker
  accepts …" and the reading `Risch.Display.Atoms.checkA_sound`); the test-only seam is `finalClaim` with an explicit `ev`,
  called with hand-made evidence only in `Test/Adr78FinalClaim.lean` (unreachable from the CLI and the pages: they call
  `proofPass`, which passes `Atoms.Prod.certify`).
