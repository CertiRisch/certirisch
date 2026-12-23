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
