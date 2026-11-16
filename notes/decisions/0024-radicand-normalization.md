# ADR 0024: radicand normalization before the Hyp-family routes

**Status: signed off by the lead as draft v2 (2026-11-14)**, after the independent review of v1 (`notes/reviews/2026-11-14-adr24.md`) and v2's resolutions; no definition or statement changed from v1 (section "Sign-off"). Build: stages N1–N4 below. Branch `adr24-radnorm` (from
`main` at `6267703`). No library code under `Risch/` changes. Files:
- Lean draft `~/scratch/adr24/Draft.lean` (Appendix A; definitions Q1–Q9, statements W1–W10;
  compiles; 31 statements: 19 `sorry`, 12 proved: 11 as shape checks, and W10c from W8a and W8c
  through `Risch/ChangeGen.lean`).
- Tests `~/scratch/adr24/Tests.lean` (Appendix B; 89 `#guard`s, all pass).
- Statement-level controls `~/scratch/adr24/Ctrl.lean` (Appendix E; the review's `d/Ctrl.tail`,
  10 `#guard`s, appended to A ++ B; checklist item 2b).
- Mutation spec `~/scratch/adr24/mutants.json` (Appendix C).
- Reach runner `~/scratch/adr24/run_norm_reach.py` (not committed; Appendix D gives its hash and
  outputs). It imports `~/scratch/adr24/run_trig_route_corpus_s4.py`, a byte-identical copy of
  `origin/adr22-s4:scripts/run_trig_route_corpus.py`, and reads
  `~/scratch/adr24/route_trig_entries.json`, a byte-identical copy of
  `origin/adr22-s4:corpus/route_trig_entries.json` (sha256 in Appendix D).
- The lead's decision (2026-11-13), verbatim: "option (b). Draft an amendment to ADR 0017 (or a
  small new ADR if cleaner): before the Hyp-family routes (Hyp, HypB, HypK, and Sq if relevant),
  normalize a rational radicand N/D to a polynomial one via Y = y·D (Y² = N·D), with its transfer
  lemma and statements for sign-off; measure the reach on the 104 trig entries and on the
  expression corpus through the Lean checks themselves."
- The number: 0024 is free on `main` (`ls notes/decisions`: 0023 is the highest).

## Summary

- **The problem** (ADR 0022 S4, `origin/adr22-s4`, `corpus/ROUTE_TRIG_RESULTS.md`): `toTrig`
  accepts 104 of the 107 trig entries, and every one of them routes `toXY` `g0` with `n = 2` and a
  **rational** radicand `a_t = N/D`. Hyp's `checkCurve` (ADR 0011) needs a polynomial of degree
  `≥ 3`, and HypB and HypK inherit that. So only the 5 genus-0 entries were answered (by G0).
- **The fix: a new run `routeExpr3`, by fallback over ADR 0017's `routeExpr2`,** as `routeExpr2`
  extends ADR 0014's `routeExpr`. Where `routeExpr2` gives a routable report back on route `g0`
  with `n = 2`, `normXY` computes **from the problem** a normalized problem:
  - write `N·D = lc·c²·Q` (Yun's split, untrusted, checked by multiplication);
  - set `P = lc·Q`, a polynomial, and `g = c/D`;
  - rewrite the source with `y := Y·g`.

  Then `Y² = P` and `y² = a`, since `g²·P = c²·Q·lc/D² = N·D/D² = a`. Hyp, then HypB, then HypK
  run on the normalized problem, with ADR 0014/0017's producers asked about it.
- **The transfer** (W2–W6) is algebraic: `y ↦ Y·g` is an isomorphism `ℚ(x)[y]/(y² − a) ≅
  ℚ(x)[Y]/(Y² − P)` (`g ≠ 0`). Realizations correspond, with the same `ev`, the same field and the
  same source value. So the entry points' answers on the normalized problem are answers about `e`.
- **The trig route** gets the same treatment: `routeTrig3`, ADR 0022's T6–T7 on `routeExpr3`.
- **Reach, measured through the Lean entry points** (checklist item 9; Appendix D): on ADR 0022's
  107 trig entries, **91** answered by `routeTrig3` (30 Hyp `integral`, 8 Hyp
  `notElementary`, 11 HypB, 37 HypK, 5 G0), against 5 for ADR 0022's `routeTrig` with the same
  producers, with **no flip**. v1 measured 89; v2's HypK producer also tries `d = −2` (review
  L-3), which answers two more. On the expression corpus, no new answers: its 4 remaining reports
  are on route `sub` or have the radicand `x`, where `normXY` is `none`.
- **A new ADR, not an amendment of ADR 0017** (decision 1).
- **Estimate:** 4 stages, caps 3 + 3 + 4 + 2 = 12 days; 1,200–2,300 Lean lines plus about 500
  Python.

## Context

- **`toXY`** (ADR 0014 F3) computes, from `e`, `(route, n, a, src)`: `a ∈ ℚ(x)` rational on route
  `g0`, the source an `XYExpr` in `x`, `y` and the generators, the radicand's `log a` as a step.
- **The entry points' inputs** (`XYProblem.toHyp p s = ⟨p.a, p.src.f, s.A, s.B⟩`): Hyp's
  `checkCurve` needs `isPoly P`, `3 ≤ pdeg P` and a Bézout pair `s·P + t·P′ = 1` (squarefree, a
  witness: no gcd in a check). `checkSrcH` needs `toH P src = ⟨A, B⟩`. HypB (ADR 0013) and HypK
  (ADR 0015) run Hyp's checks first. **`HypRealization` itself does not need a polynomial `P`**:
  its `rad` field is `y² = ev P` for any `P : Lvl 0`. So the transfer can be stated between
  realizations of `y² = a` and of `Y² = P`.
- **G0 and G0K accept rational radicands** (genus 0). They are unchanged and run first, inside
  `routeExpr2`.
- **Sq** (ADR 0016, `toXYk`): not relevant to the measured corpora.
  - Every trig `e_t` has one radical, so `toXY` routes it and `toXYk` is never reached.
  - On the expression corpus, the 24 entries with `toXY = none` have an `exp`/`log` outside their
    radicals, so `toXYk` is `none` on all 24 (ADR 0017, "Corpus impact").
  - The same transfer, applied once per radicand (`yᵢ = Yᵢ·gᵢ`), would serve Sq's `checkIndep`.
    That is recorded as a follow-up (question 3), not drafted.
- **The squarefree part.** `N·D` need not be squarefree. For √(1 + cos²x), `a_t = 2(1 + t⁴)/(1 +
  t²)²`, `N·D = 2(1 + t⁴)(1 + t²)²`, `c = 1 + t²`, `P = 2 + 2t⁴`, `g = 1/(1 + t²)` (guarded,
  Appendix B).

## Decisions proposed

1. **A small new ADR, by fallback (`routeExpr3` over `routeExpr2`), not an amendment of ADR
   0017.** Reasons:
   - Amending E6 (`routeExpr2`'s body) would change a signed-off definition. ADR 0022's `routeTrig`
     (T6) calls `routeExpr2`, so it would also re-open ADR 0017's N4–N8 and ADR 0022's S1–S6, and
     their verbatim statement checks (`Test/Adr17Statements.lean`, `Test/Adr22Statements.lean`).
   - The fallback leaves every signed-off definition and statement as it is. That is ADR 0017's
     own decision 1 over ADR 0014.
   - The normalization is a separate concern, with its own definitions (Q1–Q3) and transfer lemma
     (W4).
   - **Cost:** a parallel trig layer (Q8–Q9: `routeTrig3`, `trueReads3`, `TrigRouted3.Holds`,
     about 50 lines). Its statements W10 restate ADR 0022's S1, S3–S6 on `routeExpr3`. Five of
     them are proved in the draft: W10a, b, f, g exactly as ADR 0022 proves S1, S3 and S6, and
     W10c (S4) from W8a and W8c through the shared change-of-generator library (v2).
2. **Where it sits:** only where `routeExpr2` gives ADR 0008's report back on a routable report
   (`.base (.direct r)`, `routable r`), with `toXY e = some p` and `normXY p = some nq`. Then Hyp,
   HypB, HypK in that order (ADR 0014's then ADR 0017's order), each on `nq.q`. A refusal falls
   through, and the last gives the report back.
   - Proved in the draft: `routeExpr3_base` (W7b) and `routeExpr3_verdict_of` (W7c). Every
     definite answer of `routeExpr2` is `routeExpr3`'s.
   - **G0 and G0K are not re-run:** they accept rational radicands already.
3. **The normalization is computed, not a witness** (rule 9c):
   - `normXY` (Q3) computes `nq` from `toXY e`'s problem only.
   - The split `(c, Q)` comes from `sqSplit`, an **untrusted helper** in the run (Yun's
     algorithm, `Poly.yun`; it computes gcds in compiled code, never in the kernel, like
     `squarefreeFactor`).
   - The run's check `radNormWith` multiplies and compares only: `a ≠ 0`, `g²·P = a`, `isPoly P`,
     `g ≠ 1`. **Soundness needs only `g ≠ 0` and `g²·P = a`** (W1, W4), so a wrong split can only
     cost an answer, never give a wrong one.
   - **Squarefreeness of `P` is not checked here.** Hyp's `checkCurve` checks it with its Bézout
     witness, as for every Hyp input; a non-squarefree `P` is refused there (guarded: a forged
     split with `Q` not squarefree passes `radNormWith`, Appendix B).
   - **Alternative considered:** `c` as a producer witness checked by multiplication. If `P` is
     squarefree, `c` is unique up to a constant, so the problem would still be determined by `e`
     up to a scalar. But it would add a producer interface and a uniqueness lemma for no gain: the
     run never computes a gcd in the kernel.
   - **`g ≠ 1`:** when `a` is already a squarefree polynomial (or a constant), `normXY` is `none`.
     ADR 0014/0017's own Hyp-family run has already seen that problem.
4. **The source rewrite is syntactic.** `ySubst (lvlXY g)` replaces `.y` by `.mul .y (lvlXY g)` in
   the integrand and every step argument (`srcSubst`); `lvlXY g` is `g = N/D` as `polyXY N ·
   (polyXY D)⁻¹`. Hyp reads it through its own `toH`, in which `lvlXY g` is `⟨g, 0⟩` (guarded).
5. **Meaning (Q6) as ADR 0017's E8** on the normalized input.
   - `integral`-kind answers read through `hypReads`/`hypBReads`/`hypKReads` of `nq.q.toHyp s`:
     realizations of `Y² = P` in `D`-stable subfields whose source value is `e`'s.
   - `notElementary`-kind answers state the `L`-level claim (ADR 0017's decision 7).
   - **Read on the original curve** (W5, the lead's "transfer to the original"): for every
     realization of `y² = a`, Hyp's `integral` certificate gives
     `e = A + ((h + b)/g · y)′`, the certificate's `(h + b)·Y` with `Y = y/g`; HypB's and HypK's
     answers hold through W4's realization.
6. **The trig route on `routeExpr3`** (Q8–Q9). `trueReads3` is ADR 0022's `trueReads` on `base`,
   and `Routed3.Holds` on the normalized routes, whose readings already use subfields. So W10's
   proofs are ADR 0022's S3–S6 with W8–W9 in place of N5/S3's lemma.

## Definitions for sign-off (Lean text: Appendix A)

| | name | what |
|---|---|---|
| Q1 | `sqSplit` (untrusted helper), `RadNorm`, `radNormWith` (the run's check), `radNorm` | `N·D = lc·c²·Q` by Yun; `P = lc·Q`, `g = c/D`, kept only if `a ≠ 0 ∧ g²·P = a ∧ isPoly P ∧ g ≠ 1` |
| Q2 | `polyXY`, `lvlXY`, `ySubst`, `srcSubst` | `g` as an `XYExpr`; the syntactic substitution `y := y·w` in the integrand and the steps |
| Q3 | `NormProblem`, `normXY` | route `g0`, `n = 2`: `⟨⟨.g0, 2, P, srcSubst (lvlXY g) p.src⟩, g⟩`, computed from `p` |
| Q4 | `Routed3` | `base (r : Routed2 e)`, or `hyp`/`hypB`/`hypK` with `p`, `hp : toXY e = some p`, `nq`, `hq : normXY p = some nq`, the stored part and the entry point's result on `nq.q.toHyp s` |
| Q5 | `routeExpr3` | the run (decision 2) |
| Q6 | `Routed3.Holds` | the meaning (decision 5) |
| Q7 | `Routed3.verdict` | the verdict |
| Q8 | `TrigRouted3`, `routeTrig3`, `TrigRouted3.verdict` | ADR 0022's T6 on `routeExpr3` |
| Q9 | `trueReads3`, `TrigRouted3.Holds` | ADR 0022's T7 on `routeExpr3` |

## Statements for sign-off (Appendix A)

| | name | statement | draft |
|---|---|---|---|
| W1 | `radNorm_spec` | `radNorm a = some r → a ≠ 0 ∧ r.g ≠ 0 ∧ r.g²·r.P = a ∧ isPoly r.P ∧ r.g ≠ 1` | proved |
| W1′ | `normXY_spec` | provenance of the problem: `normXY p = some nq →` `p` is on route `g0` with `n = 2` and `nq` is `radNorm p.a`'s `P`, `g` and `srcSubst (lvlXY g) p.src` | proved |
| W2 | `toH_norm` | the algebraic transfer: `toH nq.q.a nq.q.src.f = (toH p.a p.src.f).map (⟨·.a, ·.b * g⟩)` | `sorry` |
| W2′ | `checkSrcH_norm` | `checkSrcH (nq.q.toHyp s) = checkSrcH (p.toHyp ⟨s.A, s.B / g⟩)` | `sorry` |
| W3 | `eval_ySubst` | the value transfer: `(ySubst (lvlXY g) f).eval (ev x) Y θ = f.eval (ev x) (Y·ev g) θ`, any ring hom `ev` | `sorry` |
| W4 | `hypRealization_norm` | **the transfer lemma**: a realization of `y² = a` gives one of `Y² = P` with the same `ev`, `Y = y/ev g`, the same source value (and the same field: `gen`) | `sorry` |
| W4′ | `hypRealization_denorm` | the converse (`y = Y·ev g`): `ℚ(x, y) = ℚ(x, Y)` | `sorry` |
| W4″ | `hypRealizationK_norm` | W4 for `HypRealizationK` (the same `evK`) | `sorry` |
| W5 | `rischHyp_norm_orig` | Hyp's answer on `nq.q` read on any realization of `y² = a`: `integral` ⇒ `e = A + ((h + b)/g · y)′`; `notElementary` ⇒ none in that field | `sorry` |
| W5′, W5″ | `rischHypB_norm_orig`, `rischHypK_norm_orig` | HypB's, HypK's answers hold through W4's/W4″'s realization of `y² = a` | `sorry` |
| W6, W6′ | `hyp_bridge_norm`, `hypK_bridge_norm` | K4 and N2′ on `nq.q`: under E2E's hypotheses, a `D`-stable `K = C(X, y) = C(X, Y)`, a realization of `Y² = P` with `e`'s value, and (W6) the transport of non-elementarity. *Plan: K4 on `p` with `⟨s.A, s.B/g⟩` (W2′), then W4* | `sorry` |
| W7a | `routeExpr3_base_eq` | every `.base` answer is `routeExpr2`'s | proved |
| W7b | `routeExpr3_base` | where `routeExpr2` gives no routable report back, `routeExpr3 = .base (routeExpr2 …)` | proved |
| W7c | `routeExpr3_verdict_of` | no answer lost: a definite verdict of `routeExpr2` is `routeExpr3`'s | proved |
| W7d | `routeExpr3_hyp`, `routeExpr3_hypB`, `routeExpr3_hypK` | provenance: after `routeExpr2`'s routable report, the entry point's run on `nq.q` with the producer's offer **for `nq.q`**; never a refusal | `sorry` |
| W8a, W8b | `routeExpr3_sound`, `routeExpr3_integral` | under E2E's hypotheses every answer holds (Q6); `true` ⇒ an elementary integral over `L` | `sorry` |
| W8c | `verdict3_false_holds` | a `false` verdict's meaning is the `L`-level claim | proved |
| W8d | `routed3_no_flip` | no `true`/`false` pair from two runs (any producers) with a model; with W7c this covers a `routeExpr2` run against a `routeExpr3` run | proved (from W8a–c) |
| W9 | `routeExpr3_trueReads` | ADR 0022's S3 lemma on `routeExpr3`: in a model without `hgen`, a `true` verdict holds in `trueReads3`, with an elementary integral | `sorry` |
| W10a, b | `routeTrig3_eq`, `routeTrig3_verdict_of` | provenance; no trig answer lost against ADR 0022's `routeTrig` | proved |
| W10c | `routeTrig3_notElementary` | ADR 0022's S4 on `routeExpr3` | proved (from W8a, W8c, W10a; the tail is `Risch.ChangeGen.not_changeGen_tower`) |
| W10d, e | `routeTrig3_integral`, `routeTrig3_hasElementaryIntegral` | ADR 0022's S5, S5′ on `routeExpr3` | `sorry` |
| W10f, g | `routeTrig3_sound`, `routeTrig3_no_flip` | ADR 0022's S3, S6 | proved (from W10a, c–e) |

**Proof plan.**
- **W2** by induction on the source. `φ(u) = ⟨u.a, u.b·g⟩` commutes with `HElt.add`, `neg`, `mul`
  (`(u.b·v.b)·a = (u.b·g)(v.b·g)·P` by `g²·P = a`), `pow`, and `inv?`, since the norms agree:
  `u.a² − (u.b·g)²·P = u.a² − u.b²·a`. On `.y`: `toH P (lvlXY g) = ⟨g, 0⟩` (`polyXY` reads back
  as its polynomial; `D ≠ 0`), and `⟨0, 1⟩·⟨g, 0⟩ = ⟨0, g⟩ = φ⟨0, 1⟩`.
- **W3** by induction; `(lvlXY g).eval (ev x) = ev N · (ev D)⁻¹ = ev g` (needs `polyXY`'s value
  `= ev (Frac.ofP p)`: the coefficient sum of a `CPolynomial`, the one lemma of new library work).
- **W4:** `Y = y/ev g`, with `ev g ≠ 0` (a ring hom out of a field). Then `Y² = ev a / ev(g²) =
  ev P` (W1). `gen`: `Y ∈ C(range ev, y)` and `y = Y·ev g ∈ C(range ev, Y)`. The source value is
  W3. W4′ and W4″ are the same.
- **W6:** K4 (`hyp_bridge`) on `p` with the stored part `⟨s.A, s.B/g⟩`, whose `checkSrcH` is
  W2′'s; then W4 in K4's `K`, whose transport clause is unchanged (the same `K`, the same source
  value). W6′ follows from W6 as N2′ follows from K4.
- **W8a:** on `base` W7a and N5; on the normalized routes W6/W6′ for the ∃ part and the
  non-elementarity transport, and the entry points' per-realization soundness on `nq.q.toHyp s`
  for the ∀ part (as N5); HypK's `.base` case is unreachable (`rischHypK_empty_ne_base`).
- **W9** as ADR 0022's S3 (`routeExpr2_trueReads`): the values field is a model, W8a there, and
  the normalized realization carried to `M` (`Risch/Trig/Lift.lean`).
- **W10c** (proved in the draft, v2): S4's model construction (`scaled_setup`,
  `valField_model`), W8a and W8c in the values field, then
  `Risch.ChangeGen.not_changeGen_tower` (`Risch/ChangeGen.lean`, on `main` since `9d667c2`) with
  S4's tower `towerOverValField`. It cites the shared library instead of copying S4's tail.
- **W10d–e** as ADR 0022's S5/S5′ with W8a/W9 in place of N5/S3's lemma; their proofs use those
  lemmas only through their statements.

## Draft v2: the review's findings and what changed (2026-11-14)

The review of v1 (`notes/reviews/2026-11-14-adr24.md`): ready for sign-off once L-1's guard is
added; no high or medium finding. **No definition or statement changed in v2** (`diff` of
`Draft.lean`, v1 → v2: the module header, W10c's docstring, and W10c's proof in place of `sorry`).

| finding | v2 |
|---|---|
| L-1 conservativity untested | six guards on Rubi 4.7.7:1336 with its G0 certificate and an always-offering Hyp producer (checklist item 5); M26 (the review's C1) in the spec, caught by 5 guards |
| L-2 no statement-level controls | checklist item 2b, Appendix E (the reviewer's `d/Ctrl.tail`); ADR 0017's HypB/HypK controls cited |
| L-3 producer-setting losses | `d = −2` named as the next reach step (losses, stop trigger 2, R3); HypK's routed producer tries it (`ROUTE_D_VALUES`, built in N4); re-measured through Lean ("Corpus impact") |
| W10c (lead) | proved through `Risch.ChangeGen.not_changeGen_tower`, not a copy of S4's tail |
| N-1 N3's size | 600–1,000 lines, cap 4 days, with the shared parts named |
| N-2 spec and text | M26 fills the numbering; `helpers` lists the 12 proved statements; the draft says W1–W10 |

## Sign-off (lead, 2026-11-14)

The lead's instruction, verbatim (its last part): "Re-run the checklist and spec. If no statement
changed, record ADR 0024 as signed off by the lead, merge it (docs-only, under the lock), and
build it under its signed-off stages and stop triggers, merging through gate_merge.sh at
milestones."

- **Re-run on v2** (Appendix D):
  - A ++ B ++ E: exit 0, 19 `sorry`, 99 `#guard`s;
  - mutation: 27 caught / 2 equivalent / 1 required / 0 unexplained, exit 0;
  - failure sites: 16 rows, exit 0;
  - reach through Lean: 91 of 107, 0 STOP rows.
- **No statement changed:** the `diff` of `Draft.lean`, v1 → v2, is the module header, W10c's
  docstring, and W10c's proof in place of `sorry`.
- **So ADR 0024 is signed off as draft v2:** definitions Q1–Q9 and statements W1–W10
  (Appendix A), the stages, caps and stop triggers below (N3's cap 4 days; stop trigger 2 at 89).
- **Build debts:**
  - M25's listing (`required`): at N1/N2, remove `routable r` from `routeExpr3` and confirm that
    `routeExpr3_hyp`/`routeExpr3_base` fail, then record the result here (the shared harness's
    rule 7).
  - The producer change `ROUTE_D_VALUES` is committed in N4.

## Rule 9c table (checklist item 1)

| input | of | kind | where from |
|---|---|---|---|
| `e` | `routeExpr3` | the problem | the user |
| `p` (`XYProblem`) | `normXY` | problem data | **computed from `e`** (`toXY`) |
| `(c, Q)` | `radNormWith` | an untrusted helper's output inside the run | **computed from `p.a`** (`sqSplit`); checked by multiplication; any accepted split is sound (W1, W4) |
| `nq` (`P`, `g`, the rewritten source) | Hyp, HypB, HypK | problem data | **computed from `p`** (`normXY`, W1′) |
| `HypStored` (`A`, `B`) | Hyp, HypB, HypK | stored part | producer; checked against the computed source (`checkSrcH` on `nq.q.toHyp s`) |
| `HypCert`, `HypLogCert`, `HypKOffer` | Hyp, HypB, HypK | witnesses | producers (ADR 0014/0017's), asked about `nq.q` (W7d) |
| `p` (`TrigProblem`), `e_t` | `routeTrig3` | problem data | **computed from `e`** (`toTrig`, ADR 0022 T5) |

No producer chooses a sub-problem: the normalized problem is a function of `e`. The producers are
asked about `nq.q` (W7d), and a producer that reads its argument is tested (Appendix B, `onlyP`).

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

1. **Rule 9c table:** above.
2. **Degenerate settings** (each a `#guard` in Appendix B unless noted):

   | setting | result |
   |---|---|
   | `D = 1`, `c = 1` (`x³ + 1`, `x`) | `radNorm` `none`; `normXY` `none`; `eHB` stays `routeExpr2`'s `base hypB` |
   | `c = 1`, `D ≠ 1` (`2t/(1 + t²)`, √(sin x)) | `P = 2t + 2t³`, `g = 1/(1 + t²)` |
   | repeated factors, `c ≠ 1`, `D ≠ 1` (`2(1 + t⁴)/(1 + t²)²`) | `P = 2 + 2t⁴`, `g = 1/(1 + t²)` |
   | repeated factors, `D = 1` (`x³(x + 1)²`) | `P = x`, `g = x(x + 1)`; normalized, then Hyp refuses (`deg P < 3`): the report (`eLo`) |
   | `N` constant (`1/x`) | `P = x`, `g = 1/x` |
   | rational content (`1/(4x² + 4)`), constant `P` (`9/(x² + 1)²`) | `P = (x² + 1)/4`; `P = 9` |
   | `a = 0`; `a` a constant square or non-square | `none` |
   | forged splits (rule 9b): `c = 0`, `Q = 0`, `c` scaled, a factor moved from `Q` to `c`, `a = 0` with `g²·P = a` (`P = 0`, `g = 2`) | `none` |
   | a forged split with `Q` not squarefree that satisfies the identity | accepted by `radNormWith` (sound by W4); `P` not squarefree is Hyp's `checkCurve` (Bézout) |
   | outside the call-site shape: route `sub`, `n = 3` | `normXY` `none` |
   | degenerate witnesses: the original problem's stored part (`B` not times `g`), a zero `HypCert`, a zero HypK certificate, a forged `b ↦ b + 1` | each gives the report back |
   | characteristic `p`, the zero derivation | excluded by E2E's hypotheses (`CharZero C`, `X′ = 1`), as ADR 0014/0017; not re-tested |
   | W4 for any stored parts `A`, `B`, `A′`, `B′` | the generality holds: `HypRealization` reads only `P` and the source |

2b. **Statement-level controls** (review L-2; Appendix E, `Ctrl.lean`, appended to A ++ B; exit 0).
   With `y² = P`, `y ∉ ℚ(x)`, Hyp's E7 identity `srcVal = A + ((h + b)·y)′` holds iff
   `B = w′ + w·P′/(2P)` in `ℚ(x)`, `w = h + b` (`ev` injective; `1, y` independent). `ident` below
   is that equation, evaluated in `Lvl 0`:

   | control | data | expected |
   |---|---|---|
   | `eHi` normalized, honest | `P = x³ + 1`, `w = 1` | holds |
   | forgery `b ↦ b + 1` (the `linRejected` forgery) | the same | fails |
   | forgery: the original problem's `B` (no factor `g`; the `sourceMismatch` forgery) | the same | fails |
   | W5 on the original curve, `a = (x³ + 1)/x²`, `g = 1/x`, `B_orig = B/g` | `w/g` | holds |
   | W5, the wrong placement | `w·g` | fails |
   | sign: `g ↦ −g`, `B_orig ↦ −B_orig` | `w/(−g)` | holds |
   | trig path `cos³x·√(sin x)`: normalized; `b ↦ b + 1`; W5 with `g = 1/(1 + t²)` | `P = 2t³ + 2t` | holds; fails; holds |

   So each check the run makes is one the meaning reads: with a forged certificate that skipped a
   check, the routed `integral` statement would be false in any realization (assuming a model:
   question 2). For HypB (W5′) and HypK (W5″) the meanings are ADR 0017's `hypBReads`/`hypKReads`
   on `nq.q.toHyp s`, and their statement-level controls are ADR 0017's checklist item 2b (its
   HypB row on `eHB`: `w ↦ w + 1`, `c ↦ c + 1`; its HypK row on `eHK`: `w ↦ w + 1`). They apply
   here literally: `eHB3`'s and `eHK3`'s normalized problems are ADR 0017's `eHB`/`eHK` problems
   (`P = x³ ± 1`, the same `B`), with the same certificates. W4/W4″ carry them to `y² = a`.
3. **Honest-input controls:** a rational radicand is normalized (`pN`, `pI`, the trig `eA`); the
   honest split passes `radNormWith`; each refusal exit of `routeExpr3` has an honest producer
   answered: Hyp `notElementary` (`eHn`), Hyp `integral` (`eHi`, `eA`), HypB `integralLog`
   (`eHB3`), HypK `integralLogK` (`eHK3`).
4. **No unstated signatures:** Q1–Q9 and W1–W10 are in Appendix A.
5. **Path coverage** (`routeExpr3`'s branches, each a guard):
   - `routeExpr2` answers: `base` (`eHB`).
   - `toXY` none: `base report` (`eTwo`).
   - `normXY` none: `base` (`eHB`).
   - Hyp answers: `eHn`, `eHi`.
   - Hyp refuses, then HypB answers: `eHB3` with Hyp's offer for another problem.
   - HypB refuses, then HypK answers: `eHK3` with a zero log certificate.
   - All refuse: `base report` (`eLo`, `eTwo`).
   - **`routeExpr2` answers a normalizable problem** (review L-1): Rubi 4.7.7:1336,
     `cos x·√(1 + 1/sin x)` (genus 0, a rational radicand that `normXY` normalizes), with its
     corpus G0 certificate and a Hyp producer that offers for every problem (`alwaysHyp`):
     `base g0 integral` through `routeExpr3` and `routeTrig3`, and
     `routeExpr3.verdict = routeExpr2.verdict` (and the trig pair). Mutant M26 (the review's C1)
     is caught by these guards.
   - **End to end on the trig class:** `cos³x·√(sin x)` (`eA`, Rubi 4.1.0:398's integrand):
     `toTrig`, `toXY`, `normXY`, Hyp `integral`, through `routeTrig3`. ADR 0022's `routeTrig`
     with the same producer has no answer (S4's loss).
   - The corpus run (Appendix D) is the end-to-end test at scale.
6. **Stand-ins:** the tests' certificates are hand-supplied. Those for `eHn`, `eHi`, `eA` were
   written by `scripts/route_producers.py` on the normalized problems (printed by the draft's
   `normXY`); those for `eHB3`, `eHK3` are ADR 0017's `eHB`/`eHK` certificates, unchanged (the
   normalized problems are identical: `P = x³ ± 1`, `B = 1/(x⁴ ± x)`). The corpus run computes
   every certificate.
7. **Failure-site table:** below; `check_failure_sites.py` passes (Appendix D).
8. **Mutation table:** Appendix D. 30 mutants (v2 adds M26, the review's C1; `helpers` lists the
   12 proved statements, so a proof a mutant breaks is not compiled): 27 caught, 2 argued
   equivalent, 1 required by a statement, exit code 0. No mutant has "other errors".
9. **Corpus reach through the Lean entry points:** "Corpus impact" below, measured by
   `routeTrig3`/`routeExpr3` in Lean on the draft's own definitions (compiled from `Draft.lean`
   at the run's start; its sha256 is recorded with the results).

**Flipped-expectation controls:** three guards with the opposite expectation were appended to
the draft and tests and each failed (`did not evaluate to true`): `eHn` as `norm hyp integral`,
`eA`'s `routeTrig3` as `base report`, `radNorm (x³ + 1)` as `some`. In v2, two more on the L-1
guards: `e1336`'s `routeTrig3` as `base report`, and its `routeExpr3` verdict as `none`; each
failed.

### Failure-site table

| failure site | what could go wrong | excluded by |
|---|---|---|
| the split is untrusted (Yun) | a wrong `P` or `g` gives an answer about another curve | `radNorm_spec`, `hypRealization_norm` |
| the substitution `y := Y·g` | the normalized source has another value | `eval_ySubst`, `hypRealization_norm` |
| inverses in the source | a zero norm on one side only: the source checks disagree | `toH_norm`, `checkSrcH_norm` |
| the field changes | the answer is about `ℚ(x, Y)` but not `ℚ(x, y)` | `hypRealization_norm`, `hypRealization_denorm` |
| a non-squarefree `P` | Hyp on a singular curve | `routeExpr3_sound`, `rischHyp_norm_orig` (through the entry points' own `checkCurve`) |
| a chosen sub-problem | a producer picks `P`, or the run asks the producer about another problem | `normXY_spec`, `routeExpr3_hyp`, `routeExpr3_hypB`, `routeExpr3_hypK` |
| the fallback | a normalized route overrides or loses a `routeExpr2` answer | `routeExpr3_base`, `routeExpr3_base_eq`, `routeExpr3_verdict_of` |
| the realization in `L` | no realization of `Y² = P` with `e`'s value (the ∃ part) | `hyp_bridge_norm`, `hypK_bridge_norm` |
| non-elementarity | not transported from `L` to `K` | `hyp_bridge_norm`, `routeExpr3_sound` |
| the original curve | an answer true for `Y² = P` but not read on `y² = a` | `rischHyp_norm_orig`, `rischHypB_norm_orig`, `rischHypK_norm_orig` |
| HypK's `.base` | the `False` case reached | `routeExpr3_hypK`, `routeExpr3_sound` |
| a `notElementary`-kind answer whose certificate no routed statement reads | a skipped check unseen (ADR 0017's decision 7) | `routeExpr3_sound`, `rischHyp_norm_orig` |
| two runs disagree | `integral` and `notElementary` on one `e` | `routed3_no_flip`, `routeTrig3_no_flip` |
| the trig reading | a normalized answer read outside a subfield of `Scaled L w` | `routeExpr3_trueReads`, `routeTrig3_integral` |
| the trig `notElementary` | not transported from `e_t` to `e` | `routeTrig3_notElementary` |
| the trig fallback | a `routeTrig` answer lost | `routeTrig3_verdict_of`, `routeTrig3_eq` |

## Corpus impact (measured through the Lean entry points; Appendix D)

Measured by `~/scratch/adr24/run_norm_reach.py` under the gate lock (it takes the lock itself),
on the draft's own definitions (`Draft.lean`, compiled to an olean at the run's start, sha256
`03003ebb…940d`, the committed Appendix A of v2; v1's run used `e199ada0…2464`). Each generated file prints `routeTrig3`/`routeExpr3`'s
answer (ROUTED), ADR 0022's `routeTrig`/ADR 0017's `routeExpr2`'s answer with **the same
producers** (ROUTED2), and the entry points' own answers on the normalized problem (RAWN).
Producers: `scripts/route_producers.py` (G0, G0K on `toXY`'s problem; Hyp, HypB, HypK on
`normXY`'s), unchanged except that v2's HypK producer tries `ROUTE_D_VALUES = (−1, 2, 3, 5, −2)`
(review L-3; sha256 `77d17756…4877`; the change is built in N4).

**ADR 0022's 107 trig entries: 91 answered by `routeTrig3`** (86 new), against **5** by
`routeTrig` with the same producers. **No flip** (no routed answer of the other kind than Rubi's,
than the entry point's own on the normalized problem, or than `routeTrig`'s; 0 STOP rows).

| Rubi's answer | `routeTrig3` | entries | `routeTrig` (same producers) |
|---|---|---|---|
| elementary | `norm hyp integral` (Hyp, stage 2a) | 30 | report |
| elementary | `norm hypB integralLog` | 11 | report |
| elementary | `norm hypK integralLogK` | 37 | report |
| special (Elliptic) | `norm hyp notElementary` | 8 | report |
| elementary | `base g0 integral` (G0, unchanged) | 5 | the same |
| elementary | report (losses, below) | 13 | report |
| elementary | `toTrig` refuses (two radicals) | 3 | the same |

- **`normXY` normalizes all 104 problems** that `toTrig` and `toXY` compute (every radicand is
  rational in `t`).
- **By the spike's class** (`route_trig_entries.json`'s `spike_class`): all 30 "2a integral" and
  all 8 "2a notElementary" are answered by Hyp; all 6 "2b-1 integral" (4 HypB, 2 HypK); 33 of 38
  "2b-2" in v1, 35 in v2 (the two new answers are in that class, although the spike labelled their fields `ℚ(√−1)` and `ℚ(√2)`; Lean checked them over `ℚ(√−2)`); and, beyond the spike's 86, the 6 "two quadratic fields" (HypK over one of them) and
  the spike's timeout (`Sin[2x]/Sqrt[9 − Cos[x]⁴]`, HypK).
- **v1 → v2, entry by entry:** exactly two tags changed, both from report to
  `norm hypK integralLogK` over `ℚ(√−2)`: 4.3.3.1:594 `(3 + Tan[x])/√(4 + 3·Tan[x])` and
  4.4.7:129 `1/√(1 − Cot[x]²)`. Every other entry has v1's tag.
- **The 13 losses, each with the producers' recorded reason** (none is a refusal by a Lean
  check of an offered certificate):
  - 10 × `Cot[x]^k·(1 + Cot[x])^γ` (4.4.2.1): residues outside every quadratic field ("residue
    field larger"; the spike's "2b-1 none"). Out of reach of the Hyp family.
  - 2 × `(1 − Cot[x]²)^γ` (4.4.7:127–128): HypK's producer finds "two quadratic fields" (the
    residues need a biquadratic field). Out of reach of HypK's single quadratic field.
  - `1/(Sec[x] − Cos[x])^(7/2)` (4.7.7:661): an irrational residue at infinity (the spike's "2b-2
    None").
- **Time and memory (v2):** the slowest routed file's `routeTrig3` run 0.81 s; peak 4,379 MB per
  file; the front-end probe 5.3 s, 4,410 MB.
- **The next reach steps** are producer settings, not definitions: other fields `d` for HypK,
  and HypB's log-producer time-out. The Hyp-family limits (10 × 4.4.2.1, 2 × 4.4.7, 4.7.7:661)
  need a larger residue field or a residue at infinity outside `ℚ`.
- **Reproducibility:** a first run (on the draft before its last edit, a doc-comment heading)
  gave the same tag on every entry.

**The expression corpus (ADR 0014/0017's routed corpus): no new answers, as expected.** After ADR
0017, its reports are the four `base direct report` rows of `corpus/route2_conservativity.json`;
the other 535 routed entries are answered and, by W7c (proved in the draft), keep their answers.
Run through `routeExpr3` in Lean:

| entry | integrand | `toXY` | `normXY` | `routeExpr3` |
|---|---|---|---|---|
| R-exp-1051 | `√(3 − 4e²ˣ)·eˣ` | route `sub` | `none` (not route `g0`) | report |
| R-exp-1142 | `(2e²ˣ − eˣ)/√(3e²ˣ − 6eˣ − 1)` | route `sub` | `none` | report |
| R-exp-1234 | `2^√x/√x` | `g0`, `a = x` | `none` (`g = 1`) | report |
| R-exp-1239 | `10^√x/√x` | `g0`, `a = x` | `none` (`g = 1`) | report |

(The 24 entries with `toXY = none` and Sq's 8 time-outs are not on route `g0` and are untouched.)

## Non-vacuity: deferred

As ADR 0014 for Hyp and ADR 0017 for HypB and HypK (lead's answer 3), and as ADR 0022 for the
trig class: no model of E2E's hypotheses is constructed for a normalized route. W8d and W10g
carry the model as a hypothesis (`hmod`). The run-level non-vacuity is the guards and the corpus
answers. **Question 2.**

**Update (ADR 0030, signed off 2026-11-14; built on branch `adr30-build`):** W8d's model (`routed3_no_flip_of_check`; the trig form W10g waits for ADR 0030's trig layer) is discharged
**per accepted input**. For every `e` with `modelCheck e c = true`, the E2E hypotheses hold over
every algebraically closed `C` (`Risch.NonVac.modelCheck_sound`). Measured through the Lean checker
(ADR 0030 §4.9): route `hyp` 483/483, HypB 76/76, HypK 45/45, G0K 122/122, Sq 774/774. The
route-level form (every input the route answers) stays open: `e4`, a routed `hypB` input with no
model certificate (ADR 0030, Appendix B, F7).

**Update (ADR 0030 amendment S7d, signed off 2026-11-15):** W8d's route-level form on the normalized
routes is proved. Every verdict of `routeExpr3`'s normalized Hyp/HypB/HypK routes comes with an
accepted model certificate (`Risch.NonVac.routed3_check_of_hyp`, `…_hypB`, `…_hypK`), so W8d's
no-flip holds on every input they answer. Measured through the Lean entry points: the 91 trig entries
`routeTrig3` answers, on their `e_t`, 91/91 accepted. The trig form W10g stays with ADR 0030's trig
layer.

## Stages, caps, stop triggers

| stage | content | size | cap |
|---|---|---|---|
| N1 | Q1–Q7 verbatim in `Risch/Route/Norm.lean` and `Risch/Route/Run3.lean`; Appendix B as `Test/RouteNormChecks.lean`; W1–W5 (the `polyXY` value lemma first) | 400–800 | 3 days |
| N2 | W6–W8; the statement check `Test/Adr24Statements.lean` with its negative-control script (trust base: for sign-off with the stage) | 400–700 | 3 days |
| N3 | Q8–Q9 in `Risch/Trig/Run3.lean`; W9, W10 | 600–1,000 | 4 days |
| N4 | the corpus: `ROUTE_D_VALUES` (`d = −2`) in `scripts/route_producers.py` (review L-3); the runner into `scripts/` (from `~/scratch/adr24/run_norm_reach.py`), its selftest, the record in `corpus/`, the answered entries as `Test/` files (one `#guard` each, under the 6,144 MB and 120 s caps), README, lemma map, build log | 100–200 Lean (generated) + 500 Python | 2 days |

Milestone: N1–N3 in one gate (`gate_merge.sh`), N4 in a second.

**N3's size (v2, review N-1).** R2's figure, about 250 lines per route family for ADR 0022's S3
proof, applies to W9 for the three normalized families, so about 750 lines; the base case reuses
S3 itself (`routeExpr2_trueReads`), and the lift (`Risch/Trig/Lift.lean`) is shared. W10c is
already proved in the draft (about 20 lines, through `Risch/ChangeGen.lean`); W10d–e follow S5/S5′
(about 100 lines). So 600–1,000 lines, and the cap is raised from 3 to 4 days (total 12 days).

**Stop and report:**
1. Any flip (rule 14): a routed answer of the other kind than Rubi's, than the entry point's own
   answer on the normalized problem, or than `routeTrig`/`routeExpr2`'s.
2. Reach through the Lean entry points below 89 of 107 trig entries (the lead's answer 5),
   unless a recorded reason explains each loss. (v2 measures 91 with HypK's producer also trying
   `d = −2`; the floor stays the lead's 89 unless the lead raises it.) The recorded reasons separate limits of the Hyp
   family (a residue field larger than quadratic, an irrational residue at infinity) from
   **producer settings** (a field `d` that HypK's producer does not try, a producer time-out),
   which are cheap to revisit (review L-3).
3. W4 or W6 needs a hypothesis beyond `g ≠ 0` and `g²·P = a`, or a property of `sqSplit`.
4. A statement false as stated, or a signed-off definition or statement (ADR 0011, 0013–0015,
   0017, 0022) has to change.
5. W9 needs more than ADR 0022's S3 construction.
6. A routed entry point's run over 60 s (ADR 0014's narrowed trigger), or a test file over the
   caps.
7. A stage over its cap.

## Risks

- **R1 (W3's library lemma).** `polyXY`'s value is `ev (Frac.ofP p)`: a coefficient-sum lemma for
  `CompPoly.CPolynomial`. If none exists on the pinned CompPoly, about 100 lines.
- **R2 (W9).** ADR 0022's S3 proof is about 250 lines per route family; the three normalized
  routes reuse its pattern (cap N3, raised to 4 days in v2).
- **R3 (reach).** The producers are ADR 0014/0017's. HypK's producer tried only ADR 0015's corpus
  fields (`D_VALUES = (−1, 2, 3, 5)`) in v1; v2 adds `d = −2` for routed problems
  (`ROUTE_D_VALUES` in `scripts/route_producers.py`, built in N4; review L-3). Other fields stay
  a producer setting: the Lean side accepts any `QF d` with a kernel-checked non-square proof
  (Appendix D lists each loss with its reason).
- **R4 (non-vacuity).** Deferred, as for every Hyp-family route.

## Questions for the lead

1. **A new ADR, not an amendment** (decision 1). Agreed? After landing, `routeTrig3` and
   `routeExpr3` would be the user-facing runs (README), with `routeTrig`/`routeExpr2` kept.
2. **Non-vacuity:** deferred, as for Hyp, HypB and HypK?
3. **Sq:** out of scope here (no measured entry needs it). Record the per-radicand normalization
   as a follow-up?
4. **G0/G0K on the normalized problem:** not re-run (they accept rational radicands). Agreed?
5. **The reach stop trigger** (2): the measured count, or a fixed floor?

### The lead's answers (2026-11-14), verbatim

"Answers: (1) yes, a new ADR with routeExpr3/routeTrig3; (2) defer non-vacuity, recorded; (3) Sq
per-radicand normalization as a follow-up; (4) agreed; (5) the reach stop trigger at the measured
89. Record them; the review is starting."

Recorded:
1. A new ADR (this one); after landing, `routeTrig3` and `routeExpr3` are the user-facing runs,
   with `routeTrig` and `routeExpr2` kept.
2. Non-vacuity is deferred (section "Non-vacuity: deferred"; risk R4), as for Hyp, HypB and HypK.
3. **Follow-up:** per-radicand normalization for Sq (ADR 0016's several-square-roots entry
   point), not in this ADR's scope.
4. G0/G0K are not re-run on the normalized problem.
5. Stop trigger 2 stays at the measured count: reach through the Lean entry points below 89 of
   107 trig entries stops the build, unless a recorded reason explains each loss.

None of these answers changes a definition or a statement (Appendix A is unchanged), so the
review proceeds on draft v1 (`8b889fa`).

## Build log

### Milestone N1–N3 (2026-11-14), branch `adr24-build`

- **Scaffold** (`c6a67b6`): Appendix A verbatim, split into three modules:
  - `Risch/Route/Norm.lean`: Q1–Q3 and W1–W5;
  - `Risch/Route/Run3.lean`: Q4–Q7 and W6–W8;
  - `Risch/Trig/Run3.lean`: Q8–Q9 and W9–W10.

  The modules are imported from `Risch.lean`. Appendices B and E are `Test/RouteNormChecks.lean`
  (99 `#guard`s).
- **N1, W2–W5** (`dc141fc`, `9d7e9e6`, `4c09fbb`):
  - Helpers (about 250 lines) in `Norm.lean`:
    - `polyVal` with `toR0_polyVal`;
    - `toH_lvlXY` (`⟨g, 0⟩`) and `eval_lvlXY` (`ev g`);
    - the inductions `toH_ySubst` and `eval_ySubst'`;
    - the realizations `realNorm`, `realDenorm`, `realNormK`.
  - **Only `g ≠ 0` and `g²·P = a` are used**, so stop trigger 3 did not fire.
  - Risk R1 did not arise: CompPoly's `coeff_toPoly` and `natDegree_toPoly` sufficed.
  - `set_option linter.unusedSectionVars false` is set above the statements: W4–W4″ carry the
    section's `[IsAlgClosed C] [CharZero C]`, and `omit … in` would change the signed-off
    statements.
- **N2, W6–W8** (`08d7c12`, `6c80c29`, `77d78c0`, `9ef06d5`):
  - **W6:** K4 on `p` with `⟨s.A, s.B/g⟩` (W2′), then W4 in K4's `K`. **W6′:** as N2′.
  - **W7d:** unfolding, as ADR 0017's N6.
  - **W8a:** W7a with N5 on `base`; W6/W6′ with `rischHyp_sound`, `rischHypB_sound`,
    `rischHypK_sound` on `nq.q.toHyp s`.
  - **W8b:** as N5′.
- **N3, W9 and W10d–e** (`9ba245e`, `7610a84`, `0f1cf13`):
  - **W9** is S3's construction: S3 itself on `base` (through W7a), and `Lift.lean`'s
    transports on the normalized routes. Stop trigger 5 did not fire.
  - **W10d–e** are S5/S5′'s proofs.
  - `set_option linter.unusedVariables false in` is set on W10d–e, as on S5/S5′ in `Sound.lean`
    (`hgen` is unused).
- N1, N2 and N3 ran in parallel, one sub-agent per branch (`adr24-n1`, `adr24-n2`, `adr24-n3`).
  Each used the others' statements as black boxes.
- **Verified here:**
  - each merged diff removes only the `sorry` lines (and one section heading per file);
  - `lake build Risch` is green (3533 jobs);
  - all 31 statements depend only on `[propext, Classical.choice, Quot.sound]`
    (`#print axioms`);
  - Lean sizes: `Norm.lean` 521 lines, `Route/Run3.lean` 468, `Trig/Run3.lean` 305;
  - the work took one day, against caps of 3 + 3 + 4 days.
- **The statement check** (`97e5e7b`):
  - `Test/Adr24Statements.lean` restates all 31 statements verbatim, with `type_of%` `rfl` and
    `#same_binders`;
  - `scripts/test_adr24_statements.py`: 2 positive and 20 negative controls, passed;
  - a `fullsuite.sh` entry is proposed for the lead's sign-off, and not added.
- **M25's debt** (the shared harness's rule 7): with `if routable r then` replaced by
  `if true then`, the proofs of exactly the four statements that M25's listing names fail:
  - `routeExpr3_base` ("unsolved goals");
  - `routeExpr3_hyp`, `routeExpr3_hypB`, `routeExpr3_hypK` ("`assumption` failed").
- **Lemma map:** RISCH-167 (all 31 statements); `check_lemma_map.py` passed.
- **Test files** (`run_tests.py`, under the lock): `Test/RouteNormChecks.lean` 9.1 s, 4,224 MB; `Test/Adr24Statements.lean` 2.5 s, 4,225 MB (both within the 300 s default and the 6,144 MB cap); `fail=0`.

### N4, the corpus (2026-11-14), branch `adr24-n4` (from `adr24-build`)

- **Commits:**
  - `ac8c2f5`: HypK's routed producer also tries `d = −2` (`ROUTE_D_VALUES`, review L-3);
  - `e6dc84d`: the runner `scripts/run_norm_route_corpus.py`;
  - `b23ebbb`: the record (`corpus/route_norm_results.json`, `corpus/ROUTE_NORM_RESULTS.md`);
  - `22a2897`: the README;
  - `33796df`: `--no-lock` (the lead's decision, below);
  - `1fb26bd`: `Test/RouteNorm01–03.lean`.
- **The runner** is a new script that imports ADR 0022's `scripts/run_trig_route_corpus.py`
  (entries, Rubi-line check, translation, front-end helpers) and leaves that script unchanged, so
  ADR 0022's record stays reproducible. It ports `~/scratch/adr24/run_norm_reach.py`'s trig mode
  onto the library: generated files `import Risch` and call `Risch.Trig.routeTrig3`, with no
  draft olean. Its STOP rules are the prototype's: a routed answer of the other kind than Rubi's,
  than the entry point's own on the normalized problem, or than `routeTrig`'s; a lost `routeTrig`
  answer. Two rules are added: a `routeTrig3` call over 60 s (stop trigger 6), and fewer than 89
  answered (stop trigger 2). The expression mode (`--expr`) was not ported. Its four entries are
  untouched by `normXY`, and the prototype's run recorded `routeExpr3` calls of about 70 s on
  three of them (`reach_expr.log`, draft v1). `normXY` is `none` on all four, so the time is
  presumably spent in the base run (`routeExpr2`), but this is not verified. It is over stop
  trigger 6's 60 s, so it is reported to the lead and not re-measured here.
  Checked against the records on `main` (main session, 2026-11-14): the same entries already take
  that long without ADR 0024. `corpus/route_results.json` (`routeExpr`) has `routed_secs` 66.8,
  67.7 and 68.7 s for R-exp-1142, 1234 and 1239, and 70.2 s for R-exp-1054.
  `corpus/route2_conservativity.json` (`routeExpr2`) has 73.3, 72.4, 72.9 and 74.9 s. ADR 0014's
  trigger, as narrowed by the lead (2026-11-10), counts only the entry point's own run on a routed
  run. ADR 0014 measured that at 22 s or less on these entries and accepted the rest, ADR 0008's
  `integrateExpr` under `#eval`, under T2b. Here `normXY` is `none` on all four, so no normalized
  routed run happens, and the time is `routeExpr2`'s fallback, which predates this ADR. Trigger 6
  did not fire.
  `--selftest`: 32 controls, all passed. They cover honest rows, flips against Rubi, the own
  answer, HypB's stage 2a and `routeTrig`, a lost answer, a 61 s run, an unparsable RAWN, the
  test writer, the entry check and the lock (below).
- **The run** (`timeout 7200 … --run --jobs 4`, under the gate lock; exit 0), verbatim:
  ```
  entries 107; toTrig some 104; toXY some 104; normXY some 104
  answered by routeTrig3: 91; by routeTrig (same producers): 5; reach floor 89
  routeTrig3 (Rubi's kind | tag): count
    elementary | base base direct report | 13
    elementary | base base g0 integral | 5
    elementary | norm hyp integral | 30
    elementary | norm hypB integralLog | 11
    elementary | norm hypK integralLogK | 37
    elementary | toTrig none | 3
    special | norm hyp notElementary | 8
  routeTrig, same producers (Rubi's kind | tag): count
    elementary | base direct report | 91
    elementary | base g0 integral | 5
    elementary | toTrig none | 3
    special | base direct report | 8
  STOP rows: 0
  probe {'secs': 6.1, 'rss_mb': 4432}; slowest routeTrig3 runs (s) [0.808, 0.597, 0.431, 0.345, 0.332]; peak MB per routed file 4440
  ```
  - Every entry's tag equals the v2 measurement's (`reach_trig_v2.json`; 0 differences of 107).
  - No stop trigger fired (1, 2, 6).
  - Each of the 13 losses has the producers' recorded reason: 10 × "residue field larger", 2 ×
    "two quadratic fields", and 4.7.7:661 "no integralLogK certificate".
- **Test files.** One namespace per answered entry, with the producers' offers inlined, and three
  `#guard`s:
  - `routeTrig3`'s tag and verdict as recorded;
  - every stored part moved by 1 (`B ↦ B + 1`; G0's `f ↦ f + 1`) must give verdict `none`;
  - every certificate moved by 1 (`t ↦ t + 1`; G0's `Y ↦ Y + 1`) must give verdict `none`.

  Each forgery guard is also an honest-input check: unforged, the verdict is `some`. `run_tests.py
  --only` (under the lock), `fail=0`:

  | file | entries | time | peak RSS |
  |---|---|---|---|
  | `Test/RouteNorm01.lean` | 32 | 32.9 s | 4,256 MB |
  | `Test/RouteNorm02.lean` | 37 | 21.1 s | 4,266 MB |
  | `Test/RouteNorm03.lean` | 22 | 12.1 s | 4,209 MB |

  A first packing (40 s of routed-file wall time per file) gave 8 files of 3.5–18.4 s. The writer
  packs 110 s per file now.
- **Controls, in scratch copies (not committed).** For each of the three files, three copies were
  checked with `lake env lean` under the lock: the first verdict flipped; the first stored-part
  forgery replaced by the honest offers; the first certificate forgery replaced by the honest
  offers. Each of the 9 copies fails with exactly one error, at the changed guard ("did not
  evaluate to `true`").
- **The lock (the lead's decision, 2026-11-14).** The runner is not added to the lock list.
  Under rule 12 as signed off (branch `rule12-lock-scope`), correctness runs never take the gate
  lock; only timing measurements on `Test/` candidates take it, and only briefly.
  - `--no-lock` (correctness mode): `run()` skips `proclimit.gate_lock` and says so on stderr.
    The code notes the switch to `gate_lock(…, take=False)` once `runners-nolock` lands.
  - `--no-lock --time-tests` is refused, because a timing measurement takes the lock.
  - Both are selftest controls; the gate-lock one monkeypatches `gate_lock` to raise.
  - The corpus record was produced **under the lock, before the decision**. Its correctness
    results are unaffected, and its times were measured under the lock. The `Test/` timing pass
    stays under the lock.

## Appendix A: the Lean draft v2 (`~/scratch/adr24/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0024 draft v2: radicand normalization before the Hyp-family routes

Not signed off. Definitions Q1–Q9 and statements W1–W10 for the lead's review brief; statements
`sorry` (except where a proof is given as a sanity check of the statement's shape).

ADR 0014's `toXY` computes, from `e`, a problem `y² = a` on route `g0` with `a ∈ ℚ(x)` rational.
Hyp's `checkCurve` (ADR 0011), and so HypB (ADR 0013) and HypK (ADR 0015), need `a` a
squarefree polynomial of degree `≥ 3`. This draft computes, **from the problem** (rule 9c), a
normalized problem `Y² = P` with `P` a polynomial, `y = Y·g`, `g = c/D` (`a = N/D` reduced,
`N·D = lc·c²·Q`, `P = lc·Q`), and the source rewritten with `y := Y·g`. A new run `routeExpr3`
calls ADR 0017's `routeExpr2` first and acts only where it gives ADR 0008's report back on a
routable report, as `routeExpr2` does over `routeExpr`.
-/

universe u

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open CompPoly CPolynomial
open scoped Differential

/-! ## Q1: the radicand's normal form (computed) -/

/-- **Q1 (untrusted helper).** Yun's factorization (`Poly.yun`, untrusted) split into the square
part and the squarefree rest: for `M = lc·A₁·A₂²⋯Aₘᵐ`, `c = ∏ Aᵢ^⌊i/2⌋` and `Q = ∏_{i odd} Aᵢ`,
so that `M = lc·c²·Q`. Runs in compiled code (`#eval`), never in the kernel. Nothing is proved
about it: `radNorm` checks, by multiplication, the identity the transfer needs. -/
def sqSplit (M : Poly ℚ) : Poly ℚ × Poly ℚ :=
  let l := Poly.yun M
  ((l.mapIdx fun i a => a ^ ((i + 1) / 2)).prod,
   (l.mapIdx fun i a => if (i + 1) % 2 = 1 then a else 1).prod)

/-- **Q1.** A normalized radicand: `Y² = P`, with `y = Y·g`. -/
structure RadNorm where
  P : Lvl 0
  g : Lvl 0

/-- **Q1. The run's check** on a split `(c, Q)` of `M = N·D` (`a = N/D` reduced): `P = lc(M)·Q`,
`g = c/D`, returned only if `a ≠ 0`, `g²·P = a` (so `y := Y·g` turns `Y² = P` into `y² = a`),
`P` a polynomial, and `g ≠ 1` (there is something to normalize: otherwise ADR 0014/0017's own
Hyp-family run already saw this problem). Multiplication and comparison only. -/
def radNormWith (a : Lvl 0) (cq : Poly ℚ × Poly ℚ) : Option RadNorm :=
  let f : Frac ℚ := a
  let M := f.1.num * f.1.den
  let P : Lvl 0 := Frac.ofP (CPolynomial.C M.leadingCoeff * cq.2)
  let g : Lvl 0 := Frac.ofP cq.1 / Frac.ofP f.1.den
  if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then some ⟨P, g⟩ else none

/-- **Q1. `radNorm`:** the run's check on `sqSplit`'s split of `N·D`. Computed from `a` only;
the split is untrusted (any split that passes the check is sound, W1/W4); squarefreeness of `P`
is not checked here but by Hyp's `checkCurve` (the Bézout witness), as for every Hyp input. -/
def radNorm (a : Lvl 0) : Option RadNorm :=
  let f : Frac ℚ := a
  radNormWith a (sqSplit (f.1.num * f.1.den))

/-! ## Q2: the source rewritten with `y := Y·g` (computed) -/

/-- **Q2.** A polynomial over `ℚ` as an `XYExpr` in `x`: `Σ cᵢ·xⁱ` over the nonzero `cᵢ`. -/
def polyXY (p : Poly ℚ) : XYExpr :=
  (List.range (p.natDegree + 1)).foldl
    (fun acc i => if p.coeff i = 0 then acc else .add acc (.mul (.rat (p.coeff i)) (.pow .x i)))
    (.rat 0)

/-- **Q2.** An element `N/D` of `ℚ(x)` (reduced form) as an `XYExpr` in `x`. -/
def lvlXY (g : Lvl 0) : XYExpr :=
  .mul (polyXY (show Frac ℚ from g).1.num) (.inv (polyXY (show Frac ℚ from g).1.den))

/-- **Q2.** Substitute `y := y·w` (`w` an `XYExpr` in `x`). Syntactic. -/
def ySubst (w : XYExpr) : XYExpr → XYExpr
  | .x => .x
  | .y => .mul .y w
  | .gen i => .gen i
  | .rat q => .rat q
  | .add a b => .add (ySubst w a) (ySubst w b)
  | .neg a => .neg (ySubst w a)
  | .mul a b => .mul (ySubst w a) (ySubst w b)
  | .inv a => .inv (ySubst w a)
  | .pow a k => .pow (ySubst w a) k

/-- **Q2.** The source with `y := y·w` in every step argument and in the integrand. -/
def srcSubst (w : XYExpr) (s : Source) : Source :=
  ⟨s.steps.map fun st => ⟨st.kind, ySubst w st.arg⟩, ySubst w s.f⟩

/-! ## Q3: the normalized problem (computed from `toXY e`'s problem) -/

/-- **Q3.** The normalized problem and the factor `g` (`y = Y·g`). Problem data only, computed. -/
structure NormProblem where
  q : XYProblem
  g : Lvl 0

/-- **Q3. `normXY`:** on route `g0` with `n = 2`, when `radNorm` normalizes the radicand: route
`g0`, `n = 2`, radicand `P`, and the source with `y := Y·g`. Computed from `p` only (rule 9c). -/
def normXY (p : XYProblem) : Option NormProblem :=
  if p.kind = .g0 ∧ p.n = 2 then
    (radNorm p.a).map fun r => ⟨⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩, r.g⟩
  else none

/-! ## Q4–Q5: the routed answer and the run -/

/-- **Q4.** The answer of the extended run: ADR 0017's (`base`), or a Hyp-family entry point's
answer on the normalized problem `nq.q` of `toXY e`'s problem (`hp`, `hq`). -/
inductive Routed3 (e : Expr) where
  | base (r : Routed2 e)
  | hyp (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (r : HypResult (nq.q.toHyp s))
  | hypB (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (r : HypBResult (nq.q.toHyp s))
  | hypK (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))

/-- **Q5. The run.** `routeExpr2` first. Only where it gives ADR 0008's report back on a routable
report (`.base (.direct r)`, `routable r`), with `toXY e = some p` and `normXY p = some nq`: Hyp
(ADR 0014's producer `pr.hyp`), then HypB (`pr2.hypB`), then HypK (`pr2.hypK`, with empty
stage-2a and `ℚ` producers, as ADR 0017's E6), **each on `nq.q`**. A refusal falls through; the
last gives the report back. The producers are ADR 0014/0017's (untrusted), asked about `nq.q`. -/
def routeExpr3 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed3 e :=
  match routeExpr2 pr pr2 e with
  | .base (.direct r) =>
    if routable r then
      match hp : toXY e with
      | some p =>
        match hq : normXY p with
        | some nq =>
          let viaHypK : Routed3 e :=
            match pr2.hypK nq.q with
            | some (s, o) =>
              match rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) with
              | .refused .. => .base (.base (.direct r))
              | h => .hypK p hp nq hq s o h
            | none => .base (.base (.direct r))
          let viaHypB : Routed3 e :=
            match pr2.hypB nq.q with
            | some (s, ca, cl) =>
              match rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s) with
              | .refused _ _ => viaHypK
              | h => .hypB p hp nq hq s h
            | none => viaHypK
          match pr.hyp nq.q with
          | some (s, c) =>
            match rischHyp (fun _ => some c) (nq.q.toHyp s) with
            | .refused _ => viaHypB
            | h => .hyp p hp nq hq s h
          | none => viaHypB
        | none => .base (.base (.direct r))
      | none => .base (.base (.direct r))
    else .base (.base (.direct r))
  | r => .base r

/-! ## Q6–Q7: meaning and verdict -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **Q6.** What an answer means in `S` at `X`, about `e.eval S X`: `routeExpr2`'s meaning on
`base`; on the normalized routes, ADR 0017's E8 readings with the normalized input `nq.q.toHyp s`
(`hypReads`, `hypBReads`, `hypKReads`: realizations of `Y² = P` in `D`-stable subfields whose
source value is `e`'s), and for `notElementary`-kind answers the `L`-level claim (ADR 0017's
decision 7). HypK's `.base` is `False` (unreachable, as in E8). -/
def Routed3.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed3 e → Prop
  | .base r => r.Holds C S X
  | .hyp _ _ nq _ s r =>
    match r with
    | .integral .. => hypReads C (nq.q.toHyp s) r (e.eval S X)
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True
  | .hypB _ _ nq _ s r =>
    match r with
    | .stage2a (.integral ..) | .integralLog .. => hypBReads C (nq.q.toHyp s) r (e.eval S X)
    | .stage2a (.notElementary ..) | .notElementaryLog .. =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hypK _ _ nq _ s o r =>
    match r with
    | .integralLogK .. => hypKReads C o (nq.q.toHyp s) r (e.eval S X)
    | .base _ => False
    | .refused .. => True

end Meaning

/-- **Q7.** The verdict. -/
def Routed3.verdict {e : Expr} : Routed3 e → Option Bool
  | .base r => r.verdict
  | .hyp _ _ _ _ _ (.integral ..) => some true
  | .hyp _ _ _ _ _ (.notElementary ..) => some false
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) | .hypB _ _ _ _ _ (.integralLog ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) | .hypB _ _ _ _ _ (.notElementaryLog ..) =>
      some false
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => some true
  | _ => none

/-! ## Statements W1–W8 (for sign-off; `sorry` unless proved as a shape check) -/

/-- **W1 (the run's check).** A normalized radicand satisfies the identity the transfer needs:
`a ≠ 0`, `g ≠ 0`, `g²·P = a`, `P` a polynomial, `g ≠ 1`. (No property of Yun's algorithm is
used: the identity is checked by multiplication in `radNormWith`; `g ≠ 0` follows from
`a ≠ 0`.) -/
theorem radNorm_spec {a : Lvl 0} {r : RadNorm} (h : radNorm a = some r) :
    a ≠ 0 ∧ r.g ≠ 0 ∧ r.g ^ 2 * r.P = a ∧ isPoly r.P = true ∧ r.g ≠ 1 := by
  unfold radNorm radNormWith at h
  simp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨ha, he, hp, h1⟩ := hc
  have key : ∀ g P b : Lvl 0, b ≠ 0 → g ^ 2 * P = b → g ≠ 0 := by
    intro g P b hb hgb hg
    apply hb
    rw [← hgb, hg]
    ring
  exact ⟨ha, key _ _ _ ha he, he, hp, h1⟩

/-- **W1′ (provenance of the problem).** The normalized problem is computed from `p`: route `g0`,
`n = 2`, `radNorm p.a`'s `P` and the source with `y := Y·g`. -/
theorem normXY_spec {p : XYProblem} {nq : NormProblem} (h : normXY p = some nq) :
    p.kind = .g0 ∧ p.n = 2 ∧ ∃ r, radNorm p.a = some r ∧ nq.g = r.g ∧
      nq.q = ⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩ := by
  unfold normXY at h
  split_ifs at h with hk
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hk.1, hk.2, r, hr, rfl, rfl⟩

/-- **W2 (the algebraic transfer).** In the basis `{1, Y}` of `ℚ(x)[Y]/(Y² − P)` the normalized
source is the original's in `{1, y}` with the `y`-coordinate multiplied by `g` (`a + b·y =
a + (b·g)·Y`); in particular one is defined (no inverse of norm `0`) iff the other is. -/
theorem toH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq) :
    toH nq.q.a nq.q.src.f = (toH p.a p.src.f).map fun u => ⟨u.a, u.b * nq.g⟩ := by
  sorry

/-- **W2′.** Hyp's source check on the normalized input is the source check on the original
problem (rational radicand) with the stored `B` divided by `g`. -/
theorem checkSrcH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (s : HypStored) : checkSrcH (nq.q.toHyp s) = checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) := by
  sorry

/-- **W3 (the value transfer).** Evaluating `y := Y·g`'s source at `Y` is evaluating the
original at `Y·ev(g)`, for any ring hom `ev : ℚ(x) →+* M` (`x ↦ ev x`) and generators. -/
theorem eval_ySubst {M : Type u} [Field M] (ev : Lvl 0 →+* M) (g : Lvl 0) (Y : M) (θ : ℕ → M)
    (f : XYExpr) :
    (ySubst (lvlXY g) f).eval (ev (Lvl.x 0)) Y θ = f.eval (ev (Lvl.x 0)) (Y * ev g) θ := by
  sorry

section Transfer

variable {C M : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field M] [Differential M]
  [Algebra C M]

/-- **W4 (the transfer lemma).** A realization of the original curve `y² = a` (any stored
`A`, `B`) gives one of the normalized curve `Y² = P` (any stored `A'`, `B'`) with the same `ev`,
`Y = y/ev(g)`, the same field (`gen`) and the same source value. -/
theorem hypRealization_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal := by
  sorry

/-- **W4′ (the converse).** A realization of `Y² = P` gives one of `y² = a` with `y = Y·ev(g)`,
the same field and the same source value: `ℚ(x, y) = ℚ(x, Y)`. -/
theorem hypRealization_denorm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M) :
    ∃ R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M,
      R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g ∧ R.srcVal = R'.srcVal := by
  sorry

/-- **W4″ (over `ℚ(√d)`).** W4 for ADR 0015's realizations (the same `evK`). -/
theorem hypRealizationK_norm {F : Type} [Field F] [DecidableEq F] [CharZero F] {p : XYProblem}
    {nq : NormProblem} (hq : normXY p = some nq) (A B A' B' : Lvl 0)
    (R : HypRealizationK F ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealizationK F ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.evK = R.evK ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal := by
  sorry

/-- **W5 (Hyp's answers read on the original curve).** For any realization of `y² = a`, Hyp's
answer on the normalized input holds there: `integral` with the antiderivative's `y`-part
`(h + b)/g · y` (the certificate's `(h + b)·Y`), `notElementary` as stated. -/
theorem rischHyp_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = R.ev s.A + (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants M R.srcVal
    | .refused _ => True := by
  sorry

/-- **W5′ (HypB's answers on the original curve).** Through W4's realization. -/
theorem rischHypB_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    ∃ R' : HypRealization (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypB prodA prodL (nq.q.toHyp s)).Holds R' := by
  sorry

/-- **W5″ (HypK's answers on the original curve).** Through W4″'s realization. -/
theorem rischHypK_norm_orig {F : Type} [Field F] [DecidableEq F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK F)) (s s₀ : HypStored)
    (R : HypRealizationK F (p.toHyp s₀) C M) :
    ∃ R' : HypRealizationK F (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypK prodA prodL prodK (nq.q.toHyp s)).Holds R' := by
  sorry

end Transfer

section Bridges

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W6 (K4 on the normalized problem).** With Hyp's source check on the normalized input,
E2E's hypotheses give a `D`-stable `K = C(X, y) = C(X, Y) ⊆ L`, a realization of `Y² = P` in `K`
whose source value is `e`'s, and the transport of non-elementarity from `L` to `K`. *Plan: K4
(`hyp_bridge`) on `p` with the stored part `⟨s.A, s.B/g⟩` (W2′), then W4 in `K`.* -/
theorem hyp_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  sorry

/-- **W6′ (N2′ on the normalized problem).** As W6, over `ℚ(√d)` (`evK` as N2′). -/
theorem hypK_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X := by
  sorry

end Bridges

/-! ### W7: provenance and conservativity -/

/-- **W7a.** Every `.base` answer of the extended run is `routeExpr2`'s. -/
theorem routeExpr3_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed2 e)
    (h : routeExpr3 pr pr2 e = .base r) : r = routeExpr2 pr pr2 e := by
  unfold routeExpr3 at h
  split at h
  next r₀ hr₀ =>
    rw [hr₀]
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | (injection h with h'; exact h'.symm)
      | split at h)
  next r₀ hr₀ =>
    injection h with h'
    exact h' ▸ rfl

/-- **W7b (conservativity).** Where `routeExpr2` does not give a routable report back, the
extended run is `routeExpr2`'s answer. -/
theorem routeExpr3_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false) :
    routeExpr3 pr pr2 e = .base (routeExpr2 pr pr2 e) := by
  unfold routeExpr3
  split
  · rename_i r hr
    rw [hr]
    simp [h r hr]
  · rfl

/-- **W7c (no answer lost).** A definite verdict of `routeExpr2` is `routeExpr3`'s. -/
theorem routeExpr3_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr2 pr pr2 e).verdict = some b) : (routeExpr3 pr pr2 e).verdict = some b := by
  by_cases hb : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false
  · rw [routeExpr3_base pr pr2 e hb]; exact h
  · obtain ⟨r, hr, hrt⟩ : ∃ r, routeExpr2 pr pr2 e = .base (.direct r) ∧ routable r = true := by
      by_contra hc
      exact hb fun r hr => by
        by_contra h'
        exact hc ⟨r, hr, by simpa using h'⟩
    rw [hr] at h
    rcases r with ⟨c, o, ho, rr⟩ | _ | _ <;> simp_all [Routed2.verdict, Routed.verdict, routable]

/-- **W7d (provenance, Hyp).** A normalized Hyp answer is `rischHyp` on the normalized problem of
`toXY e`'s problem with ADR 0014's Hyp producer's offer for it, after `routeExpr2` gave the
routable report back; never a refusal. -/
theorem routeExpr3_hyp (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hyp p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ c, pr.hyp nq.q = some (s, c) ∧ r = rischHyp (fun _ => some c) (nq.q.toHyp s)) ∧
      ∀ w, r ≠ .refused w := by
  sorry

/-- **W7d (provenance, HypB).** -/
theorem routeExpr3_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hypB p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB nq.q = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl := by
  sorry

/-- **W7d (provenance, HypK).** -/
theorem routeExpr3_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (h : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      pr2.hypK nq.q = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk := by
  sorry

/-! ### W8: soundness and no flip -/

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W8a (soundness).** Under E2E's hypotheses every answer of the extended run holds (Q6).
*Plan: N5 on `base` (`routeExpr2_sound` via W7a); on the normalized routes W6/W6′ (the
realization exists, and non-elementarity transports) and the entry points' per-realization
soundness (`rischHyp_sound`, `rischHypB_sound`, `rischHypK_sound`) on `nq.q.toHyp s`.* -/
theorem routeExpr3_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr3 pr pr2 e).Holds C S X := by
  sorry

/-- **W8b.** A `true` verdict gives an elementary integral over `L` (as N5′). -/
theorem routeExpr3_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  sorry

/-- **W8c.** A `false` verdict's meaning is the `L`-level claim. -/
theorem verdict3_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed3 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict2_false_holds r h hH
  | hyp p hp nq hq s r =>
    rcases r with _ | _ | _
    all_goals first | exact hH | (simp [Routed3.verdict] at h)
  | hypB p hp nq hq s r =>
    rcases r with (_ | _ | _) | _ | _ | _
    all_goals first | exact hH | (simp [Routed3.verdict] at h)
  | hypK p hp nq hq s o r => rcases r with _ | _ | _ <;> simp [Routed3.verdict] at h

end Sound

/-- **W8d (no flip).** No `true`/`false` pair from two runs (any producers) on one `e` with a
model of E2E's hypotheses. With W7c, this covers pairs of a `routeExpr2` and a `routeExpr3` run. -/
theorem routed3_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr3 pr pr2 e).verdict = some true ∧ (routeExpr3 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict3_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr3_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr3_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

end Risch.Route

/-! ## Q8–Q9: the trig route on `routeExpr3` -/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

/-- **Q8.** ADR 0022's T6 with `routeExpr3`: no problem, or `routeExpr3`'s answer on `e_t`. -/
inductive TrigRouted3 (e : ExprK QI) where
  | noRoute
  | routed (p : TrigProblem) (hp : toTrig e = some p) (r : Routed3 p.et)

/-- **Q8. The run.** -/
def routeTrig3 (pr : Producers) (pr2 : Producers2) (e : ExprK QI) : TrigRouted3 e :=
  match h : toTrig e with
  | none => .noRoute
  | some p => .routed p h (routeExpr3 pr pr2 p.et)

/-- **Q8.** The verdict: `routeExpr3`'s on `e_t`. -/
def TrigRouted3.verdict {e : ExprK QI} : TrigRouted3 e → Option Bool
  | .noRoute => none
  | .routed _ _ r => r.verdict

variable {L : Type u} [Field L] [Differential L]

/-- **Q9.** The `true` reading of `routeExpr3`'s answer on `e_t` in `L'` at `t'`: ADR 0022's
`trueReads` on `base`, `Routed3.Holds` on the normalized routes (whose readings already use
subfields). -/
def trueReads3 {et : Expr} {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L'] (S' : ExpLog L') (t' : L') : Routed3 et → Prop
  | .base r₂ => trueReads C S' t' r₂
  | r₃ => Routed3.Holds C S' t' r₃

/-- **Q9.** ADR 0022's T7 with `routeExpr3`: `true` through `trueReads3` in `Scaled L w` at `t`;
`false` the `L`-level claim. -/
def TrigRouted3.Holds {e : ExprK QI} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (σ : QI →+* L) (S : ExpLog L) (X : L) : TrigRouted3 e → Prop
  | .noRoute => True
  | .routed p _ r₃ =>
      (r₃.verdict = some true →
        trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₃) ∧
      (r₃.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-! ## Statements W9–W10: the trig route on `routeExpr3` -/

/-- **W9 (`routeExpr3` in a model without `hgen`).** As ADR 0022's S3 (`routeExpr2_trueReads`):
in any `M` with an `ExpLog` structure where `e_t` is defined at `t′ = 1`, a `true` verdict of
`routeExpr3` holds in the reading `trueReads3`, and `e_t`'s value has an elementary integral over
`M`. *Plan: the values field is a model (`valField_model`); W8a there; W6/W6′'s realization
carried to `M` (`Risch/Trig/Lift.lean`), as S3.* -/
theorem routeExpr3_trueReads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr : Producers) (pr2 : Producers2) (et : Expr)
    {M : Type u} [Field M] [Differential M] [Algebra C M]
    (hconst : ∀ c : C, (algebraMap C M c)′ = 0)
    (hC : ∀ y : M, y′ = 0 → y ∈ (algebraMap C M).range) (S' : ExpLog M) (t' : M)
    (ht : t'′ = 1) (hdef : et.Defined S' t') (h : (routeExpr3 pr pr2 et).verdict = some true) :
    trueReads3 C S' t' (routeExpr3 pr pr2 et) ∧ HasElementaryIntegral M (et.eval S' t') := by
  sorry

/-- **W10a (provenance).** `routeTrig3`'s verdict is `routeExpr3`'s on the computed `e_t`. -/
theorem routeTrig3_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) :
    (routeTrig3 pr pr2 e).verdict = (routeExpr3 pr pr2 p.et).verdict := by
  unfold routeTrig3
  split
  · simp_all
  · simp_all [TrigRouted3.verdict]
    subst_vars
    rfl

/-- **W10b (no answer lost).** A definite verdict of ADR 0022's `routeTrig` is `routeTrig3`'s. -/
theorem routeTrig3_verdict_of (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (b : Bool)
    (h : (routeTrig pr pr2 e).verdict = some b) : (routeTrig3 pr pr2 e).verdict = some b := by
  cases hp : toTrig e with
  | none =>
    unfold routeTrig at h
    split at h <;> simp_all [TrigRouted.verdict]
  | some p =>
    rw [routeTrig3_eq pr pr2 e p hp]
    rw [routeTrig_eq pr pr2 e p hp] at h
    exact routeExpr3_verdict_of pr pr2 p.et b h

section TrigSound

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W10c (`notElementary` transfers).** As ADR 0022's S4, with `routeExpr3`. Proved from W8a,
W8c and W10a: S4's model construction, then the shared change-of-generator library's
`Risch.ChangeGen.not_changeGen_tower` with S4's tower `towerOverValField` (instead of a copy of S4's
tail). -/
theorem routeTrig3_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  obtain ⟨p, hp⟩ : ∃ p, toTrig e = some p := by
    cases hp : toTrig e with
    | none => unfold routeTrig3 at h; split at h <;> simp_all [TrigRouted3.verdict]
    | some p => exact ⟨p, rfl⟩
  have hv : (routeExpr3 pr pr2 p.et).verdict = some false := by
    rw [← routeTrig3_eq pr pr2 e p hp]; exact h
  obtain ⟨hw, ht1, hdefM, hevM, hq, hA, huF⟩ := scaled_setup hC σ hσ S X hX e hdef p hp
  have hconstM := scaled_const hconst (wOf σ S X p.q)
  have hF := valField_stable hconstM (S.scale (wOf σ S X p.q)) _ ht1 p.et hdefM
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, hevF⟩ :=
    valField_model hconstM (scaled_constants hC hw) (S.scale (wOf σ S X p.q)) _ ht1 p.et hdefM
  let _ := restrictDifferential _ hF
  have hnot := verdict3_false_holds _ hv
    (routeExpr3_sound (C := C) pr pr2 p.et hcF hCF _ _ hXF hgenF hdefF)
  -- the tail: the shared change-of-generator library (`Risch/ChangeGen.lean`), with S4's tower
  obtain ⟨T⟩ := towerOverValField hC σ hσ S X hX e hgen hdef p.q hq hA hw _
    (huF _ (mem_valField_X (S.scale (wOf σ S X p.q)) _ p.et))
  exact Risch.ChangeGen.not_changeGen_tower hw _ hF T _ (by rw [← hevM, ← hevF]) hnot

/-- **W10d (`integral` transfers).** As ADR 0022's S5, with `routeExpr3` and `trueReads3`. -/
theorem routeTrig3_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr3 pr pr2 p.et).verdict = some true) :
    trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr3 pr pr2 p.et) := by
  sorry

/-- **W10e (the corollary).** As ADR 0022's S5′. -/
theorem routeTrig3_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  sorry

/-- **W10f (soundness).** As ADR 0022's S3: every answer holds (Q9). -/
theorem routeTrig3_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig3 pr pr2 e).Holds C σ S X := by
  unfold routeTrig3
  split
  · trivial
  · rename_i p hp
    refine ⟨fun hv => routeTrig3_integral pr pr2 e hconst hC σ hσ S X hX hgen hdef p hp hv,
      fun hv => routeTrig3_notElementary pr pr2 e hconst hC σ hσ S X hX hgen hdef ?_⟩
    rw [routeTrig3_eq pr pr2 e p hp]; exact hv

end TrigSound

/-- **W10g (no flip).** As ADR 0022's S6. -/
theorem routeTrig3_no_flip {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig3 pr pr2 e).verdict = some true ∧ (routeTrig3 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, σ, S, X, hconst, hC, hσ, hX, hgen, hdef⟩ := hmod
  exact routeTrig3_notElementary pr' pr2' e hconst hC σ hσ S X hX hgen hdef h₂
    (routeTrig3_hasElementaryIntegral pr pr2 e hconst hC σ hσ S X hX hgen hdef h₁)

end Risch.Trig
```

## Appendix B: the tests v2 (`~/scratch/adr24/Tests.lean`, verbatim; appended to the draft)

```lean
/-! # ADR 0024 draft v1: tests (Appendix B; appended to the draft) -/

namespace Risch.Route.Adr24Tests
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Route CompPoly

local notation "X" => Lvl.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
def px : Poly ℚ := CPolynomial.X
def pc (q : ℚ) : Poly ℚ := CPolynomial.C q

/-! ## Q1: `radNorm` (degenerate settings, checklist item 2) -/

-- √(1 + cos²x)'s radicand in `t`: `2(1 + t⁴)/(1 + t²)²`: `N·D` is not squarefree, `c = 1 + t²`
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).map (·.P) == some (2 + 2 * X ^ 4)
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).map (·.g) == some (1 / (1 + X ^ 2))
-- √(sin x)'s radicand: `2t/(1 + t²)`: `c = 1`, `D = 1 + t²`
#guard (radNorm (2 * X / (1 + X ^ 2))).map (·.P) == some (2 * X + 2 * X ^ 3)
#guard (radNorm (2 * X / (1 + X ^ 2))).map (·.g) == some (1 / (1 + X ^ 2))
-- W1's identity on the outputs
#guard (radNorm (2 * X / (1 + X ^ 2))).all (fun r => r.g ^ 2 * r.P == 2 * X / (1 + X ^ 2))
#guard (radNorm (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)).all
  (fun r => r.g ^ 2 * r.P == 2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)
-- `D = 1` and `c = 1`: nothing to normalize (ADR 0014/0017's own Hyp run sees this problem)
#guard (radNorm (X ^ 3 + 1)).isNone
#guard (radNorm X).isNone
-- `D = 1`, `c ≠ 1` (repeated factors): `x³(x + 1)² = (x(x + 1))²·x`
#guard (radNorm (X ^ 3 * (X + 1) ^ 2)).map (fun r => (r.P, r.g)) == some (X, X * (X + 1))
-- `N` constant
#guard (radNorm (1 / X)).map (fun r => (r.P, r.g)) == some (X, 1 / X)
-- a rational content: `1/(4x² + 4)`
#guard (radNorm (1 / (4 * X ^ 2 + 4))).map (fun r => (r.P, r.g)) ==
  some ((X ^ 2 + 1) / 4, 1 / (X ^ 2 + 1))
-- a square part with a constant: `9/(x² + 1)²` gives the constant `P = 9`
#guard (radNorm (9 / (X ^ 2 + 1) ^ 2)).map (fun r => (r.P, r.g)) == some (9, 1 / (X ^ 2 + 1))
-- `a = 0`, `a` a constant (a square, a non-square)
#guard (radNorm 0).isNone
#guard (radNorm 4).isNone
#guard (radNorm 2).isNone

/-! ### Forged splits (rule 9b): `radNormWith` with an untrusted `(c, Q)` -/

def a1 : Lvl 0 := 2 * X / (1 + X ^ 2)   -- `N·D = 2x³ + 2x`, `lc = 2`
-- the honest split is accepted (honest-input control)
#guard (radNormWith a1 (1, px + px ^ 3)).isSome
#guard (radNormWith a1 (1, px + px ^ 3)).map (·.P) == (radNorm a1).map (·.P)
-- a zero `c`
#guard (radNormWith a1 (0, px + px ^ 3)).isNone
-- a wrong scale of `c`
#guard (radNormWith a1 (pc 2, px + px ^ 3)).isNone
-- a zero `Q`
#guard (radNormWith a1 (1, 0)).isNone
-- a wrong factor moved from `Q` into `c`
#guard (radNormWith a1 (px, 1 + px ^ 2)).isNone
-- `a = 0` with a split that satisfies `g²·P = a` (`P = 0`, `g = 2`)
#guard (radNormWith 0 (pc 2, 0)).isNone
-- a non-squarefree `Q` that satisfies the identity (`c = 1`, `Q = (x² + 1)²·…`) is accepted here:
-- squarefreeness is Hyp's `checkCurve` (the Bézout witness), as for every Hyp input
#guard (radNormWith (2 * (1 + X ^ 4) / (1 + X ^ 2) ^ 2)
  (1, (1 + px ^ 4) * (1 + px ^ 2) ^ 2)).map (·.P) == some (2 * (1 + X ^ 4) * (1 + X ^ 2) ^ 2)

/-! ## Q2: the source rewritten -/

-- `lvlXY g` read in Hyp's basis is `⟨g, 0⟩`
#guard (toH (X ^ 3 + 1) (lvlXY (1 / (1 + X ^ 2)))).map (fun u => (u.a, u.b)) == some (1 / (1 + X ^ 2), 0)
#guard (toH (X ^ 3 + 1) (lvlXY (X * (X + 1)))).map (fun u => (u.a, u.b)) == some (X * (X + 1), 0)
#guard (toH (X ^ 3 + 1) (lvlXY ((3 * X ^ 2 - 1 / 2) / (X ^ 5 + 2)))).map (fun u => (u.a, u.b)) ==
  some ((3 * X ^ 2 - 1 / 2) / (X ^ 5 + 2), 0)
-- values in `ℚ`
#guard (polyXY (px ^ 2 + pc 3)).eval (2 : ℚ) 0 (fun _ => 0) == 7
#guard (polyXY (pc (1/2) * px ^ 3 - px)).eval (2 : ℚ) 0 (fun _ => 0) == 2
#guard (lvlXY (1 / (1 + X ^ 2))).eval (2 : ℚ) 0 (fun _ => 0) == 1 / 5
#guard (lvlXY (X * (X + 1) - 7)).eval (3 : ℚ) 0 (fun _ => 0) == 5
#guard (lvlXY (X ^ 4 - 3 * X)).eval (2 : ℚ) 0 (fun _ => 0) == 10
-- `y := y·w`
#guard (ySubst (lvlXY (1 / X)) (.add .y .x)).eval (2 : ℚ) (6 : ℚ) (fun _ => 0) == 6 * (1 / 2) + 2
#guard (ySubst (.rat 3) (.pow (.inv .y) 2)).eval (1 : ℚ) (2 : ℚ) (fun _ => 0) == 1 / 36
#guard (ySubst (.rat 3) (.neg (.mul .y .y))).eval (1 : ℚ) (2 : ℚ) (fun _ => 0) == -36
#guard (ySubst (.rat 3) (.gen 0)).eval (2 : ℚ) (5 : ℚ) (fun _ => 7) == 7
#guard (ySubst (.rat 3) (.add .x (.rat 5))).eval (2 : ℚ) (5 : ℚ) (fun _ => 7) == 7
-- the steps are rewritten too
#guard (srcSubst (.rat 3) ⟨[⟨.log, .add .y .x⟩], .gen 0⟩).steps.map
  (fun st => st.arg.eval (2 : ℚ) (5 : ℚ) (fun _ => 0)) == [17]

/-! ## Q3: `normXY` -/

def pN : XYProblem := ⟨.g0, 2, (X ^ 3 + 1) / X ^ 2, ⟨[⟨.log, .x⟩], .mul .x .y⟩⟩
#guard (normXY pN).map (fun nq => (nq.q.kind == .g0, nq.q.n, nq.q.a, nq.g)) ==
  some (true, 2, X ^ 3 + 1, 1 / X)
#guard (normXY { pN with kind := .sub .log }).isNone
#guard (normXY { pN with n := 3 }).isNone
#guard (normXY { pN with a := X ^ 3 + 1 }).isNone
-- W2 on instances: the normalized source in `{1, Y}` is the original's with `b ↦ b·g`
#guard ((normXY pN).bind fun nq => (toH nq.q.a nq.q.src.f).map fun u => (u.a, u.b)) ==
  (toH pN.a pN.src.f).map fun u => (u.a, u.b * (1 / X))
def pI : XYProblem := ⟨.g0, 2, 2 * X / (1 + X ^ 2), ⟨[], .mul (.inv (.add .y .x)) (.pow .y 3)⟩⟩
#guard ((normXY pI).bind fun nq => (toH nq.q.a nq.q.src.f).map fun u => (u.a, u.b)) ==
  (toH pI.a pI.src.f).map fun u => (u.a, u.b * (1 / (1 + X ^ 2)))
#guard ((normXY pI).bind fun nq => (toH nq.q.a nq.q.src.f)).isSome
-- W2′ on an instance
#guard (normXY pN).map (fun nq => checkSrcH (nq.q.toHyp ⟨0, 1⟩)) == some true
#guard (normXY pN).map (fun nq => checkSrcH (pN.toHyp ⟨0, 1 / nq.g⟩)) == some true
-- the stored part of the original problem (`B` not multiplied by `g`) fails on the normalized one
#guard (normXY pN).map (fun nq => checkSrcH (nq.q.toHyp ⟨0, X⟩)) == some false

/-! ## Q4–Q5: `routeExpr3` (path tests, checklist item 5) -/

def tag3 {e : Expr} : Routed3 e → String
  | .base (.base (.direct (.report ..))) => "base report"
  | .base (.base (.direct _)) => "base direct"
  | .base (.base (.g0 _ _ _ _ (.answer _ _ _ (.integral ..)))) => "base g0 integral"
  | .base (.base _) => "base routed"
  | .base (.hypB _ _ _ _ _ _) => "base hypB"
  | .base (.hypK _ _ _ _ _ _ _) => "base hypK"
  | .base _ => "base other"
  | .hyp _ _ _ _ _ (.integral ..) => "norm hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "norm hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "norm hyp refused"
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) => "norm hypB stage2a integral"
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) => "norm hypB stage2a notElementary"
  | .hypB _ _ _ _ _ (.integralLog ..) => "norm hypB integralLog"
  | .hypB _ _ _ _ _ (.notElementaryLog ..) => "norm hypB notElementaryLog"
  | .hypB _ _ _ _ _ _ => "norm hypB other"
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => "norm hypK integralLogK"
  | .hypK _ _ _ _ _ _ _ => "norm hypK other"

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def ra (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
def aK : Expr := .mul (.add (.zpow .x 3) (.rat (-1))) (.zpow .x (-2))

/-! Hyp `notElementary`: `x·√((x³ + 1)/x²)` (`= √(x³ + 1)` for `x > 0`; elliptic). -/
def eHn : Expr := .mul .x (ra (1/2) aN)
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
#guard (toXY eHn).map (·.a) == some ((X ^ 3 + 1) / X ^ 2)
#guard tag3 (routeExpr3 none₃ none₂ eHn) == "base report"
#guard tag3 (routeExpr3 prHn none₂ eHn) == "norm hyp notElementary"
-- ADR 0017's run with the same producer: the report (the offer fails `checkCurve` on `a`)
#guard (routeExpr2 prHn none₂ eHn).verdict == none
#guard (routeExpr3 prHn none₂ eHn).verdict == some false

/-! Hyp `integral`: `(3/2)·x/√((x³ + 1)/x²)` (`= 3x²/(2√(x³ + 1))`; `∫ = √(x³ + 1)`). -/
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (ra (-1/2) aN)
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2) / ((2 : Lvl 0) * X ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
#guard tag3 (routeExpr3 none₃ none₂ eHi) == "base report"
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩ none₂ eHi) ==
  "norm hyp integral"

/-! HypB: `x⁻²/√((x³ + 1)/x²)` (`= 1/(x·√(x³ + 1))`, ADR 0017's `eHB`; its certificate). -/
def eHB3 : Expr := .mul (.zpow .x (-2)) (ra (-1/2) aN)
def sHB : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def lHB : HypLogCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩
def prHB : Producers2 := ⟨fun _ => none, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => none⟩
#guard tag3 (routeExpr3 none₃ none₂ eHB3) == "base report"
#guard tag3 (routeExpr3 none₃ prHB eHB3) == "norm hypB integralLog"
-- the fallback chain: Hyp's offer (for another problem) is refused, HypB answers
#guard tag3 (routeExpr3 prHn prHB eHB3) == "norm hypB integralLog"

/-! HypK: `x⁻²/√((x³ − 1)/x²)` over `ℚ(i)` (ADR 0017's `eHK`; its certificate). -/
def eHK3 : Expr := .mul (.zpow .x (-2)) (ra (-1/2) aK)
def sHK : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0) * X ^ 1))⟩
def cHK : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (1/3 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩
def oHK : HypKOffer := { d := -1, c := cHK }
#guard tag3 (routeExpr3 none₃ none₂ eHK3) == "base report"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, oHK), fun _ => none⟩ eHK3) ==
  "norm hypK integralLogK"
-- the fallback chain: HypB refuses (a zero log certificate), HypK answers
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => some (sHK, none, ⟨0, 0, 0, []⟩),
  fun _ => some (sHK, oHK), fun _ => none⟩ eHK3) == "norm hypK integralLogK"

/-! ### Degenerate witnesses (checklist item 2): each gives the report back -/

-- the stored part of the original problem (`B = x`, not `x·g = 1`): `sourceMismatch`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, X⟩, cHn)⟩ none₂ eHn) == "base report"
-- a zero certificate: `notCurve`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHn, ⟨0, 0, 0, .sol 0⟩)⟩ none₂ eHn) == "base report"
-- a zero HypK certificate
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, { d := -1, c := ⟨0, 0, 0, []⟩ }),
  fun _ => none⟩ eHK3) == "base report"
-- a forged `b` (`b ↦ b + 1`) in the `integral` certificate: `linRejected`
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, { cHi with lin := .sol 2 })⟩ none₂ eHi) == "base report"
-- a normalized radicand of degree < 3 (`x³(x + 1)² ↦ P = x`): normalized, then Hyp refuses
def eLo : Expr := .mul .x (ra (1/2) (.mul (.zpow .x 3) (.zpow (.add .x (.rat 1)) 2)))
#guard ((toXY eLo).bind normXY).map (·.q.a) == some X
#guard tag3 (routeExpr3 prHn prHB eLo) == "base report"

/-! ### Producers that read the problem they are asked about (as the real producers do) -/

-- each answers only for its normalized radicand, so the run must ask about `nq.q`
def onlyP {α : Type} (P : Lvl 0) (v : α) : XYProblem → Option α := fun q => if q.a = P then some v else none
#guard tag3 (routeExpr3 ⟨fun _ => none, fun _ => none, onlyP (X ^ 3 + 1) (sHn, cHn)⟩ none₂ eHn) ==
  "norm hyp notElementary"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, onlyP (X ^ 3 + 1) (sHB, none, lHB), fun _ => none,
  fun _ => none⟩ eHB3) == "norm hypB integralLog"
#guard tag3 (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, onlyP (X ^ 3 - 1) (sHK, oHK),
  fun _ => none⟩ eHK3) == "norm hypK integralLogK"
-- verdicts (Q7)
#guard (routeExpr3 none₃ prHB eHB3).verdict == some true
#guard (routeExpr3 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, oHK), fun _ => none⟩ eHK3).verdict ==
  some true
#guard (routeExpr3 ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩ none₂ eHi).verdict == some true
#guard (routeExpr3 none₃ none₂ eHi).verdict == none

/-! ### Conservativity (W7) -/

-- ADR 0017's `eHB` (`1/(x·√(x³ + 1))`, a polynomial radicand): `normXY` has nothing to do, and
-- `routeExpr3` is `routeExpr2`'s answer
def eHB : Expr := .mul (.rat 1) (.zpow (.mul .x (ra (1/2) (.add (.zpow .x 3) (.rat 1)))) (-1))
#guard ((toXY eHB).bind normXY).isNone
#guard tag3 (routeExpr3 none₃ prHB eHB) == "base hypB"
#guard (routeExpr3 none₃ prHB eHB).verdict == (routeExpr2 none₃ prHB eHB).verdict
-- `toXY` has no problem (two radicands, `√x·√(x + 1)`): the report
def eTwo : Expr := .mul (ra (1/2) .x) (ra (1/2) (.add .x (.rat 1)))
#guard (toXY eTwo).isNone
#guard tag3 (routeExpr3 prHn prHB eTwo) == "base report"

end Risch.Route.Adr24Tests

/-! ## Q8: the trig route (path test on a corpus entry's class: `cos³x·√(sin x)`, 4.1.0:398) -/

namespace Risch.Trig.Adr24Tests
open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Hyp Risch.Route Risch.Trig
open Risch.Route.Adr24Tests (none₃ none₂ tag3)

local notation "X" => Lvl.x 0
abbrev E := ExprK QI
def xE : E := .x
def I : E := .cst ι
def q (r : ℚ) : E := .cst (r : QI)
def dv (a b : E) : E := .mul a (.inv b)
def sub (a b : E) : E := .add a (.neg b)
def ex (r : ℚ) : E := if r = 1 then .exp (.mul I xE) else .exp (.mul I (.mul (q r) xE))
def exn (r : ℚ) : E := .exp (.neg (.mul I (.mul (q r) xE)))
def sinE (r : ℚ) : E := dv (sub (ex r) (exn r)) (.mul (q 2) I)
def cosE (r : ℚ) : E := dv (.add (ex r) (exn r)) (q 2)
def sqrtE (a : E) : E := .exp (.mul (q (1/2)) (.log a))

def tagT3 {e : E} : TrigRouted3 e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag3 r

def eA : E := .mul (.zpow (cosE 1) 3) (sqrtE (sinE 1))
def sA : HypStored := ⟨((0 : Lvl 0)), (((-2 : Lvl 0) * X ^ 6 + (6 : Lvl 0) * X ^ 4 + (-6 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((1 : Lvl 0) * X ^ 10 + (5 : Lvl 0) * X ^ 8 + (10 : Lvl 0) * X ^ 6 + (10 : Lvl 0) * X ^ 4 + (5 : Lvl 0) * X ^ 2 + (1 : Lvl 0)))⟩
def cA : HypCert := ⟨(((-9 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((3/4 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), (((28 : Lvl 0) * X ^ 5 + (8 : Lvl 0) * X ^ 3 + (28 : Lvl 0) * X ^ 1) / ((21 : Lvl 0) * X ^ 8 + (84 : Lvl 0) * X ^ 6 + (126 : Lvl 0) * X ^ 4 + (84 : Lvl 0) * X ^ 2 + (21 : Lvl 0))), .sol ((0 : Lvl 0))⟩
def prA : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sA, cA)⟩
-- the normalized problem: `P = 2t³ + 2t`, `g = 1/(1 + t²)`
#guard ((toTrig eA).bind fun p => (toXY p.et).bind normXY).map (fun nq => (nq.q.a, nq.g)) ==
  some (2 * X ^ 3 + 2 * X, 1 / (1 + X ^ 2))
#guard tagT3 (routeTrig3 none₃ none₂ eA) == "base report"
#guard tagT3 (routeTrig3 prA none₂ eA) == "norm hyp integral"
-- ADR 0022's run with the same producer: no answer (S4's loss)
#guard (routeTrig prA none₂ eA).verdict == none
#guard (routeTrig3 prA none₂ eA).verdict == some true

/-! ### Conservativity on a normalizable genus-0 problem (review L-1)

Rubi 4.7.7:1336, `cos x·√(1 + 1/sin x)`: `toXY` gives route `g0`, `n = 2`, a rational radicand
that `normXY` normalizes, and `routeExpr2` answers it with G0 (the certificate is the corpus
producer's, from `~/scratch/adr24/runs/`). The Hyp producer `alwaysHyp` offers a certificate for
every problem: `routeExpr3` must still keep `routeExpr2`'s answer (W7b/W7c), and never ask it. -/

def e1336 : E := .mul (.exp (.mul (q (1/2)) (.log (.add (q 1) (.inv (.mul (sub (ex 1) (exn 1))
  (.inv (.mul (q 2) I)))))))) (.mul (.add (ex 1) (exn 1)) (.inv (q 2)))
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h
def tl (k : ℕ) : Lvl k := from0 k X
def pr1336G : XYProblem → Option (G0Stored × ParamCert) := fun _ => some (⟨[0, (2 * tl 0) / (tl 0 + 1)],
  1, (Tower.base.snoc (logS ((tl 0 ^ 4 + 4 * tl 0 ^ 2 + 4) / (4 * tl 0 ^ 2)))),
  (-4 * tl 1 ^ 6 - 8 * tl 1 ^ 4 + 16 * tl 1 ^ 2 + 32) / (tl 1 ^ 9 + 8 * tl 1 ^ 5 + 16 * tl 1)⟩,
  ⟨tl 0 ^ 2 / 2, (tl 0 ^ 2 + 2) / (2 * tl 0)⟩)
def alwaysHyp : XYProblem → Option (HypStored × HypCert) := fun _ => some (sA, cA)
def pr1336 : Producers := ⟨pr1336G, fun _ => none, alwaysHyp⟩
def et1336 : Risch.Build.Expr := ((toTrig e1336).map (·.et)).getD (.rat 0)
-- the call-site shape: route `g0`, `n = 2`, and `normXY` normalizes it
#guard ((toXY et1336).bind normXY).isSome
-- G0 answers, as in ADR 0022's run, and the always-offering Hyp producer changes nothing
#guard tagT3 (routeTrig3 pr1336 none₂ e1336) == "base g0 integral"
#guard tag3 (routeExpr3 pr1336 none₂ et1336) == "base g0 integral"
#guard (routeExpr3 pr1336 none₂ et1336).verdict == (routeExpr2 pr1336 none₂ et1336).verdict
#guard (routeExpr3 pr1336 none₂ et1336).verdict == some true
#guard (routeTrig3 pr1336 none₂ e1336).verdict == (routeTrig pr1336 none₂ e1336).verdict

end Risch.Trig.Adr24Tests
```

## Appendix C: the mutation spec v2 (`~/scratch/adr24/mutants.json`, verbatim)

```json
{
 "draft": "Draft.lean",
 "tests": [
  "Tests.lean",
  "Ctrl.lean"
 ],
 "helpers": [
  "radNorm_spec",
  "normXY_spec",
  "routeExpr3_base_eq",
  "routeExpr3_base",
  "routeExpr3_verdict_of",
  "verdict3_false_holds",
  "routed3_no_flip",
  "routeTrig3_eq",
  "routeTrig3_verdict_of",
  "routeTrig3_notElementary",
  "routeTrig3_sound",
  "routeTrig3_no_flip"
 ],
 "equivalent": {
  "M3": "P is Frac.ofP of a polynomial, so isPoly P is always true; the conjunct is kept so that W1 states it without a lemma about ofP",
  "M9": "a zero coefficient adds the term 0·xⁱ, whose value (and toH reading) is 0: the same polynomial; only the expression's size changes"
 },
 "required": {
  "M25": {
   "statements": [
    "routeExpr3_hyp",
    "routeExpr3_hypB",
    "routeExpr3_hypK",
    "routeExpr3_base"
   ],
   "hypothesis": "W7b/W7d's routable r₀ = true: the run acts only on a routable report. No test reaches a non-routable ADR 0008 answer with a normalizable radical: a genuine radical node makes ADR 0008 report rootOverLog (its tower check refuses the algebraic exp), and the other report kinds come from undefined subterms or generators, which Hyp's source check refuses"
  }
 },
 "mutants": [
  {
   "name": "M1 radNormWith: no a ≠ 0",
   "old": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then",
   "new": "if g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then"
  },
  {
   "name": "M2 radNormWith: no g²·P = a",
   "old": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then",
   "new": "if a ≠ 0 ∧ isPoly P = true ∧ g ≠ 1 then"
  },
  {
   "name": "M3 radNormWith: no isPoly P",
   "old": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then",
   "new": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ g ≠ 1 then"
  },
  {
   "name": "M4 radNormWith: no g ≠ 1",
   "old": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then",
   "new": "if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true then"
  },
  {
   "name": "M5 radNormWith: g = c (no 1/D)",
   "old": "let g : Lvl 0 := Frac.ofP cq.1 / Frac.ofP f.1.den",
   "new": "let g : Lvl 0 := Frac.ofP cq.1"
  },
  {
   "name": "M6 radNormWith: P without lc(M)",
   "old": "let P : Lvl 0 := Frac.ofP (CPolynomial.C M.leadingCoeff * cq.2)",
   "new": "let P : Lvl 0 := Frac.ofP cq.2"
  },
  {
   "name": "M7 sqSplit: c = ∏ Aᵢ^⌊(i−1)/2⌋",
   "old": "((l.mapIdx fun i a => a ^ ((i + 1) / 2)).prod,",
   "new": "((l.mapIdx fun i a => a ^ (i / 2)).prod,"
  },
  {
   "name": "M8 sqSplit: Q over the even multiplicities",
   "old": "if (i + 1) % 2 = 1 then a else 1",
   "new": "if (i + 1) % 2 = 0 then a else 1"
  },
  {
   "name": "M9 polyXY: zero coefficients kept",
   "old": "if p.coeff i = 0 then acc else .add acc",
   "new": "if false then acc else .add acc"
  },
  {
   "name": "M10 polyXY: wrong power",
   "old": "(.mul (.rat (p.coeff i)) (.pow .x i))",
   "new": "(.mul (.rat (p.coeff i)) (.pow .x (i + 1)))"
  },
  {
   "name": "M11 lvlXY: no inverse of the denominator",
   "old": ".mul (polyXY (show Frac ℚ from g).1.num) (.inv (polyXY (show Frac ℚ from g).1.den))",
   "new": ".mul (polyXY (show Frac ℚ from g).1.num) (polyXY (show Frac ℚ from g).1.den)"
  },
  {
   "name": "M12 ySubst: y not substituted",
   "old": "  | .y => .mul .y w\n",
   "new": "  | .y => .y\n"
  },
  {
   "name": "M13 ySubst: not under inv",
   "old": "  | .inv a => .inv (ySubst w a)\n",
   "new": "  | .inv a => .inv a\n"
  },
  {
   "name": "M14 ySubst: not under pow",
   "old": "  | .pow a k => .pow (ySubst w a) k\n",
   "new": "  | .pow a k => .pow a k\n"
  },
  {
   "name": "M15 ySubst: not under neg",
   "old": "  | .neg a => .neg (ySubst w a)\n",
   "new": "  | .neg a => .neg a\n"
  },
  {
   "name": "M16 srcSubst: steps not rewritten",
   "old": "⟨s.steps.map fun st => ⟨st.kind, ySubst w st.arg⟩, ySubst w s.f⟩",
   "new": "⟨s.steps, ySubst w s.f⟩"
  },
  {
   "name": "M17 normXY: any n",
   "old": "if p.kind = .g0 ∧ p.n = 2 then",
   "new": "if p.kind = .g0 then"
  },
  {
   "name": "M18 normXY: any route",
   "old": "if p.kind = .g0 ∧ p.n = 2 then",
   "new": "if p.n = 2 then"
  },
  {
   "name": "M19 normXY: y := Y/g",
   "old": "⟨⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩, r.g⟩",
   "new": "⟨⟨.g0, 2, r.P, srcSubst (lvlXY r.g⁻¹) p.src⟩, r.g⟩"
  },
  {
   "name": "M20 routeExpr3: Hyp asked about p",
   "old": "          match pr.hyp nq.q with",
   "new": "          match pr.hyp p with"
  },
  {
   "name": "M21 routeExpr3: HypB asked about p",
   "old": "            match pr2.hypB nq.q with",
   "new": "            match pr2.hypB p with"
  },
  {
   "name": "M22 routeExpr3: HypK asked about p",
   "old": "            match pr2.hypK nq.q with",
   "new": "            match pr2.hypK p with"
  },
  {
   "name": "M23 routeExpr3: Hyp refusal ends the chain",
   "old": "            | .refused _ => viaHypB\n",
   "new": "            | .refused _ => .base (.base (.direct r))\n"
  },
  {
   "name": "M24 routeExpr3: HypB refusal ends the chain",
   "old": "              | .refused _ _ => viaHypK\n",
   "new": "              | .refused _ _ => .base (.base (.direct r))\n"
  },
  {
   "name": "M25 routeExpr3: any report kind",
   "old": "  | .base (.direct r) =>\n    if routable r then",
   "new": "  | .base (.direct r) =>\n    if true then"
  },
  {
   "name": "M26 routeExpr3: drops routeExpr2's answer when normXY has a problem (the review's C1)",
   "old": "  match routeExpr2 pr pr2 e with\n  | .base (.direct r) =>\n    if routable r then",
   "new": "  match (match routeExpr2 pr pr2 e with\n    | .base (.direct r) => (.base (.direct r) : Routed2 e)\n    | r' => if ((toXY e).bind normXY).isSome then (.base (.direct (integrateExpr e)) : Routed2 e) else r') with\n  | .base (.direct r) =>\n    if routable r then"
  },
  {
   "name": "M27 Routed3.verdict: hyp notElementary as true",
   "old": "  | .hyp _ _ _ _ _ (.notElementary ..) => some false\n",
   "new": "  | .hyp _ _ _ _ _ (.notElementary ..) => some true\n"
  },
  {
   "name": "M28 Routed3.verdict: hypK dropped",
   "old": "  | .hypK _ _ _ _ _ _ (.integralLogK ..) => some true\n  | _ => none",
   "new": "  | _ => none"
  },
  {
   "name": "M29 Routed3.verdict: hypB integralLog dropped",
   "old": "| .hypB _ _ _ _ _ (.stage2a (.integral ..)) | .hypB _ _ _ _ _ (.integralLog ..) => some true",
   "new": "| .hypB _ _ _ _ _ (.stage2a (.integral ..)) => some true"
  },
  {
   "name": "M30 routeTrig3: no verdict",
   "old": "  | .routed _ _ r => r.verdict\n",
   "new": "  | .routed _ _ _ => none\n"
  }
 ]
}
```

## Appendix D: commands and outputs (draft v2)

All from the worktree `~/scratch/wt-adr24` (branch `adr24-radnorm`, `origin/main` merged at
`3ef4643`, `lake build Risch` green: 3530 jobs).

**Hashes (sha256):**

```
03003ebb2cabfcbbcef9ffb575577c16118886cff16122adb3530afacfcb940d  Draft.lean
a38f08811e7fa6d7fe6e3e92a99b6ba5c1d2df2c00ad7e126468b078e5da8ea2  Tests.lean
9d06339f8633691104f00ce2676a8bc32d0d55676500b62ba891a2f6dd1b5311  Ctrl.lean
ee6a07068c28795d87da7b51005bc5061607c0046effbbcebf614681bff920bb  mutants.json
5337bdef1861aa79eef70247adc6c6eae07737ff0e25457db36eb8aa511e3cc5  run_norm_reach.py
7fa5aeaaa926a557e39bf507a3ce1e950d91df4932394080ed4e5d5d7d3cf2f2  run_trig_route_corpus_s4.py
2770a333ba5fb8ed84a0ce0deb733c8bb447c3507f12155c045f1ff40129d16b  route_trig_entries.json
77d177561227ab020376b874b7026c97dd57236a434887ab5763476be1324877  scripts/route_producers.py (with ROUTE_D_VALUES; uncommitted, for N4)
```

**Draft, tests and controls** (`cat Draft.lean Tests.lean Ctrl.lean > DTC.lean; lake env lean
DTC.lean`): exit 0; 19 warnings `declaration uses 'sorry'`, no other message: all 99 `#guard`s
(89 + 10) pass; 10.7 s, 3,753,644 KB.

**Flipped-expectation controls (v2)**: `tagT3 (routeTrig3 pr1336 none₂ e1336) == "base report"`
and `(routeExpr3 pr1336 none₂ et1336).verdict == none`, appended: each `error: Expression …
did not evaluate to \`true\``.

**Mutation run** (`python3 scripts/mutate_common.py ~/scratch/adr24/mutants.json --root
~/scratch/wt-adr24`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 radNormWith: no a ≠ 0: 1 #guard failures, 0 other errors -> caught
M2 radNormWith: no g²·P = a: 4 #guard failures, 0 other errors -> caught
M3 radNormWith: no isPoly P: 0 #guard failures, 0 other errors -> survives (equivalent: P is Frac.ofP of a polynomial, so isPoly P is always true; the conjunct is kept so that W1 states it without a lemma about ofP)
M4 radNormWith: no g ≠ 1: 6 #guard failures, 0 other errors -> caught
M5 radNormWith: g = c (no 1/D): 34 #guard failures, 0 other errors -> caught
M6 radNormWith: P without lc(M): 14 #guard failures, 0 other errors -> caught
M7 sqSplit: c = ∏ Aᵢ^⌊(i−1)/2⌋: 25 #guard failures, 0 other errors -> caught
M8 sqSplit: Q over the even multiplicities: 35 #guard failures, 0 other errors -> caught
M9 polyXY: zero coefficients kept: 0 #guard failures, 0 other errors -> survives (equivalent: a zero coefficient adds the term 0·xⁱ, whose value (and toH reading) is 0: the same polynomial; only the expression's size changes)
M10 polyXY: wrong power: 2 #guard failures, 0 other errors -> caught
M11 lvlXY: no inverse of the denominator: 22 #guard failures, 0 other errors -> caught
M12 ySubst: y not substituted: 23 #guard failures, 0 other errors -> caught
M13 ySubst: not under inv: 12 #guard failures, 0 other errors -> caught
M14 ySubst: not under pow: 17 #guard failures, 0 other errors -> caught
M15 ySubst: not under neg: 1 #guard failures, 0 other errors -> caught
M16 srcSubst: steps not rewritten: 1 #guard failures, 0 other errors -> caught
M17 normXY: any n: 1 #guard failures, 0 other errors -> caught
M18 normXY: any route: 1 #guard failures, 0 other errors -> caught
M19 normXY: y := Y/g: 18 #guard failures, 0 other errors -> caught
M20 routeExpr3: Hyp asked about p: 1 #guard failures, 0 other errors -> caught
M21 routeExpr3: HypB asked about p: 1 #guard failures, 0 other errors -> caught
M22 routeExpr3: HypK asked about p: 1 #guard failures, 0 other errors -> caught
M23 routeExpr3: Hyp refusal ends the chain: 1 #guard failures, 0 other errors -> caught
M24 routeExpr3: HypB refusal ends the chain: 1 #guard failures, 0 other errors -> caught
M25 routeExpr3: any report kind: 0 #guard failures, 0 other errors -> survives (required by routeExpr3_hyp, routeExpr3_hypB, routeExpr3_hypK, routeExpr3_base: W7b/W7d's routable r₀ = true: the run acts only on a routable report. No test reaches a non-routable ADR 0008 answer with a normalizable radical: a genuine radical node makes ADR 0008 report rootOverLog (its tower check refuses the algebraic exp), and the other report kinds come from undefined subterms or generators, which Hyp's source check refuses)
M26 routeExpr3: drops routeExpr2's answer when normXY has a problem (the review's C1): 5 #guard failures, 0 other errors -> caught
M27 Routed3.verdict: hyp notElementary as true: 1 #guard failures, 0 other errors -> caught
M28 Routed3.verdict: hypK dropped: 1 #guard failures, 0 other errors -> caught
M29 Routed3.verdict: hypB integralLog dropped: 1 #guard failures, 0 other errors -> caught
M30 routeTrig3: no verdict: 2 #guard failures, 0 other errors -> caught
summary: 27 caught, 2 equivalent, 1 required by a statement, 0 unexplained survivors []
exit code 0
```

**Failure-site check** (`python3 scripts/check_failure_sites.py
notes/decisions/0024-radicand-normalization.md --section "Pre-sign-off checklist" --draft
~/scratch/adr24/Draft.lean`):

```
ok   row the split is untrusted (Yun): radNorm_spec, hypRealization_norm
ok   row the substitution `y := Y·g`: eval_ySubst, hypRealization_norm
ok   row inverses in the source: toH_norm, checkSrcH_norm
ok   row the field changes: hypRealization_norm, hypRealization_denorm
ok   row a non-squarefree `P`: routeExpr3_sound, rischHyp_norm_orig, checkCurve
ok   row a chosen sub-problem: normXY_spec, routeExpr3_hyp, routeExpr3_hypB, routeExpr3_hypK
ok   row the fallback: routeExpr3_base, routeExpr3_base_eq, routeExpr3_verdict_of
ok   row the realization in `L`: hyp_bridge_norm, hypK_bridge_norm
ok   row non-elementarity: hyp_bridge_norm, routeExpr3_sound
ok   row the original curve: rischHyp_norm_orig, rischHypB_norm_orig, rischHypK_norm_orig
ok   row HypK's `.base`: routeExpr3_hypK, routeExpr3_sound
ok   row a `notElementary`-kind answer whose certificate no routed statement reads: routeExpr3_sound, rischHyp_norm_orig
ok   row two runs disagree: routed3_no_flip, routeTrig3_no_flip
ok   row the trig reading: routeExpr3_trueReads, routeTrig3_integral
ok   row the trig `notElementary`: routeTrig3_notElementary
ok   row the trig fallback: routeTrig3_verdict_of, routeTrig3_eq
failure-site check passed (16 rows, draft /home/claude/scratch/adr24/Draft.lean)
exit 0
```

**Reach, the trig entries (v2)** (`timeout 7200 ~/venvs/risch/bin/python -I
~/scratch/adr24/run_norm_reach.py --trig --jobs 4`, under the gate lock; record
`~/scratch/adr24/reach_trig_v2.json`; v1's record kept as `~/scratch/adr24/v1/reach_trig.json`):

```
draft sha256 03003ebb2cabfcbbcef9ffb575577c16118886cff16122adb3530afacfcb940d
entries 107; with toXY problem 104; normXY some 104
answered by routeTrig3/routeExpr3: 91; by routeTrig/routeExpr2 (same producers): 5
routed (Rubi's kind, tag): count
  elementary | base base direct report | 13
  elementary | base base g0 integral | 5
  elementary | no problem | 3
  elementary | norm hyp integral | 30
  elementary | norm hypB integralLog | 11
  elementary | norm hypK integralLogK | 37
  special | norm hyp notElementary | 8
main's run (Rubi's kind, tag): count
  elementary | - | 3
  elementary | base direct report | 91
  elementary | base g0 integral | 5
  special | base direct report | 8
STOP rows: 0
probe {'secs': 5.3, 'rss_mb': 4410}; slowest routed runs (s) [0.807, 0.607, 0.449, 0.368, 0.333]; peak MB 4379
trig exit 0
```

Entry-by-entry against v1: two tags differ (4.3.3.1:594 and 4.4.7:129, report → `norm hypK
integralLogK`, both with `QF (-2)` and its kernel-checked `Fact (¬ IsSquare ((-2) : ℚ))`).

**The expression corpus:** not re-run in v2 (its 4 reports have `normXY` `none`, so the
producer change cannot reach them through `routeExpr3`'s normalized routes); v1's run is below.

**The runner's selftest** (`run_norm_reach.py --selftest`): `selftest: ok`.

### Draft v1's commands and outputs (for the record)

All from the worktree `~/scratch/wt-adr24` (branch `adr24-radnorm`, at `6267703`), `.lake/build` warm.

**Hashes (sha256):**

```
e199ada01c46f60fc9298de931fc4f507c1eb3cc50d0b61ebe7d7026ceec2464  Draft.lean
5849b2669de1df7dd20c93f4ef9b1f2ad441ea70f7e31d9150b8200bc1a01b7e  Tests.lean
84808bb91e75868ba6cdcc06a671f98e5740b35416ead26b0e8e5582b926bd42  mutants.json
5337bdef1861aa79eef70247adc6c6eae07737ff0e25457db36eb8aa511e3cc5  run_norm_reach.py
7fa5aeaaa926a557e39bf507a3ce1e950d91df4932394080ed4e5d5d7d3cf2f2  run_trig_route_corpus_s4.py
2770a333ba5fb8ed84a0ce0deb733c8bb447c3507f12155c045f1ff40129d16b  route_trig_entries.json
```

The last two equal `git show origin/adr22-s4:scripts/run_trig_route_corpus.py | sha256sum` and `git show origin/adr22-s4:corpus/route_trig_entries.json | sha256sum`.

**The draft** (`lake env lean ~/scratch/adr24/Draft.lean`): exit 0; 20 warnings `declaration uses 'sorry'`, no other message.

**Draft and tests** (`cat Draft.lean Tests.lean > DT.lean; lake env lean DT.lean`): exit 0; the same 20 warnings, no other message: all 83 `#guard`s pass.

**Flipped-expectation controls** (three guards appended to draft and tests, each with the opposite expectation): each reported `error: Expression … did not evaluate to \`true\``.

**Mutation run** (`python3 scripts/mutate_common.py ~/scratch/adr24/mutants.json --root ~/scratch/wt-adr24`; on the final draft and tests):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 radNormWith: no a ≠ 0: 1 #guard failures, 1 other errors -> caught
M2 radNormWith: no g²·P = a: 4 #guard failures, 1 other errors -> caught
M3 radNormWith: no isPoly P: 0 #guard failures, 1 other errors -> survives (equivalent: P is Frac.ofP of a polynomial, so isPoly P is always true; the conjunct is kept so that W1 states it without a lemma about ofP)
M4 radNormWith: no g ≠ 1: 6 #guard failures, 2 other errors -> caught
M5 radNormWith: g = c (no 1/D): 32 #guard failures, 0 other errors -> caught
M6 radNormWith: P without lc(M): 13 #guard failures, 0 other errors -> caught
M7 sqSplit: c = ∏ Aᵢ^⌊(i−1)/2⌋: 23 #guard failures, 0 other errors -> caught
M8 sqSplit: Q over the even multiplicities: 33 #guard failures, 0 other errors -> caught
M9 polyXY: zero coefficients kept: 0 #guard failures, 0 other errors -> survives (equivalent: a zero coefficient adds the term 0·xⁱ, whose value (and toH reading) is 0: the same polynomial; only the expression's size changes)
M10 polyXY: wrong power: 2 #guard failures, 0 other errors -> caught
M11 lvlXY: no inverse of the denominator: 22 #guard failures, 0 other errors -> caught
M12 ySubst: y not substituted: 23 #guard failures, 0 other errors -> caught
M13 ySubst: not under inv: 12 #guard failures, 0 other errors -> caught
M14 ySubst: not under pow: 17 #guard failures, 0 other errors -> caught
M15 ySubst: not under neg: 1 #guard failures, 0 other errors -> caught
M16 srcSubst: steps not rewritten: 1 #guard failures, 0 other errors -> caught
M17 normXY: any n: 1 #guard failures, 2 other errors -> caught
M18 normXY: any route: 1 #guard failures, 2 other errors -> caught
M19 normXY: y := Y/g: 18 #guard failures, 1 other errors -> caught
M20 routeExpr3: Hyp asked about p: 1 #guard failures, 0 other errors -> caught
M21 routeExpr3: HypB asked about p: 1 #guard failures, 0 other errors -> caught
M22 routeExpr3: HypK asked about p: 1 #guard failures, 0 other errors -> caught
M23 routeExpr3: Hyp refusal ends the chain: 1 #guard failures, 0 other errors -> caught
M24 routeExpr3: HypB refusal ends the chain: 1 #guard failures, 0 other errors -> caught
M25 routeExpr3: any report kind: 0 #guard failures, 1 other errors -> survives (required by routeExpr3_hyp, routeExpr3_hypB, routeExpr3_hypK, routeExpr3_base: W7b/W7d's routable r₀ = true: the run acts only on a routable report. No test reaches a non-routable ADR 0008 answer with a normalizable radical: a genuine radical node makes ADR 0008 report rootOverLog (its tower check refuses the algebraic exp), and the other report kinds come from undefined subterms or generators, which Hyp's source check refuses)
M27 Routed3.verdict: hyp notElementary as true: 1 #guard failures, 0 other errors -> caught
M28 Routed3.verdict: hypK dropped: 1 #guard failures, 0 other errors -> caught
M29 Routed3.verdict: hypB integralLog dropped: 1 #guard failures, 0 other errors -> caught
M30 routeTrig3: no verdict: 1 #guard failures, 1 other errors -> caught
summary: 26 caught, 2 equivalent, 1 required by a statement, 0 unexplained survivors []
exit code 0
```

M10 survived a first run (the tests read `polyXY` only through `lvlXY`, where an extra factor `x` cancels); two direct `polyXY` value guards were added and it is caught. "Other errors" are proofs in the draft that a mutant breaks; they never count as caught.

**Failure-site check** (`python3 scripts/check_failure_sites.py notes/decisions/0024-radicand-normalization.md --section "Pre-sign-off checklist" --draft ~/scratch/adr24/Draft.lean`):

```
ok   row the split is untrusted (Yun): radNorm_spec, hypRealization_norm
ok   row the substitution `y := Y·g`: eval_ySubst, hypRealization_norm
ok   row inverses in the source: toH_norm, checkSrcH_norm
ok   row the field changes: hypRealization_norm, hypRealization_denorm
ok   row a non-squarefree `P`: routeExpr3_sound, rischHyp_norm_orig, checkCurve
ok   row a chosen sub-problem: normXY_spec, routeExpr3_hyp, routeExpr3_hypB, routeExpr3_hypK
ok   row the fallback: routeExpr3_base, routeExpr3_base_eq, routeExpr3_verdict_of
ok   row the realization in `L`: hyp_bridge_norm, hypK_bridge_norm
ok   row non-elementarity: hyp_bridge_norm, routeExpr3_sound
ok   row the original curve: rischHyp_norm_orig, rischHypB_norm_orig, rischHypK_norm_orig
ok   row HypK's `.base`: routeExpr3_hypK, routeExpr3_sound
ok   row a `notElementary`-kind answer whose certificate no routed statement reads: routeExpr3_sound, rischHyp_norm_orig
ok   row two runs disagree: routed3_no_flip, routeTrig3_no_flip
ok   row the trig reading: routeExpr3_trueReads, routeTrig3_integral
ok   row the trig `notElementary`: routeTrig3_notElementary
ok   row the trig fallback: routeTrig3_verdict_of, routeTrig3_eq
failure-site check passed (16 rows, draft /home/claude/scratch/adr24/Draft.lean)
exit 0
```

**Reach, the trig entries** (`timeout 7200 ~/venvs/risch/bin/python -I ~/scratch/adr24/run_norm_reach.py --trig --jobs 4`; the runner takes the gate lock; record `~/scratch/adr24/reach_trig.json`), its summary:

```
draft sha256 e199ada01c46f60fc9298de931fc4f507c1eb3cc50d0b61ebe7d7026ceec2464
entries 107; with toXY problem 104; normXY some 104
answered by routeTrig3/routeExpr3: 89; by routeTrig/routeExpr2 (same producers): 5
routed (Rubi's kind, tag): count
  elementary | base base direct report | 15
  elementary | base base g0 integral | 5
  elementary | no problem | 3
  elementary | norm hyp integral | 30
  elementary | norm hypB integralLog | 11
  elementary | norm hypK integralLogK | 35
  special | norm hyp notElementary | 8
main's run (Rubi's kind, tag): count
  elementary | - | 3
  elementary | base direct report | 91
  elementary | base g0 integral | 5
  special | base direct report | 8
STOP rows: 0
probe {'secs': 5.2, 'rss_mb': 4369}; slowest routed runs (s) [0.794, 0.628, 0.427, 0.339, 0.328]; peak MB 4359
trig exit 0
```

**Reach, the expression corpus** (`timeout 7200 … run_norm_reach.py --expr --jobs 4`; record `~/scratch/adr24/reach_expr.json`):

```
probe: 4 entries, 2.1 s, peak 4328 MB
R-exp-1051 base base direct report loss: routed base base direct report (normXY none; sub: conic: no rational point found)
R-exp-1142 base base direct report loss: routed base base direct report (normXY none; sub: conic: no rational point found)
R-exp-1234 base base direct report loss: routed base base direct report (normXY none; a generator in the source; hyp: the radicand is not a polynomial of degree ≥ 3; hypB: the radicand is not a polynomial of degree ≥ 3; hypK: the radicand is not a polynomial of degree ≥ 3)
R-exp-1239 base base direct report loss: routed base base direct report (normXY none; a generator in the source; hyp: the radicand is not a polynomial of degree ≥ 3; hypB: the radicand is not a polynomial of degree ≥ 3; hypK: the radicand is not a polynomial of degree ≥ 3)
draft sha256 e199ada01c46f60fc9298de931fc4f507c1eb3cc50d0b61ebe7d7026ceec2464
entries 4; with toXY problem 4; normXY some 0
answered by routeTrig3/routeExpr3: 0; by routeTrig/routeExpr2 (same producers): 0
routed (Rubi's kind, tag): count
  None | base base direct report | 4
main's run (Rubi's kind, tag): count
  None | base direct report | 4
STOP rows: 0
probe {'secs': 2.1, 'rss_mb': 4328}; slowest routed runs (s) [70.565, 70.365, 70.028, 4.588]; peak MB 4266
expr exit 0
```

**The runner's selftest** (`run_norm_reach.py --selftest`; 4 honest and 7 negative classifier controls, 2 Sugar-writer checks): `selftest: ok`.

## Appendix E: the statement-level controls (`~/scratch/adr24/Ctrl.lean`, verbatim; the review's `d/Ctrl.tail`; appended to A ++ B)

```lean

/-! # Review controls (statement level): Hyp's `integral` identity `A + B·y = A + (w·y)′`, read in
`ℚ(x)` (`y² = P`, `y ∉ ℚ(x)`): `B = w′ + w·P′/(2P)`. Honest certificates satisfy it; forgeries
that the checks reject would make it false; W5's original-curve form uses `w/g`. -/
namespace Risch.Route.Adr24Review
open Risch Risch.Hyp Risch.Route Risch.Route.Adr24Tests
local notation "X" => Lvl.x 0
def ident (B P w : Lvl 0) : Bool := B == D0 w + w * D0 P / (2 * P)
-- eHi, normalized: `P = x³ + 1`, `w = h + b = 0 + 1`
#guard ident sHi.B (X ^ 3 + 1) (cHi.h + cHi.lin.solVal)
-- forged `b ↦ b + 1`: the identity fails
#guard !(ident sHi.B (X ^ 3 + 1) (cHi.h + cHi.lin.solVal + 1))
-- forged stored part: the original problem's `B` (not times `g`)
#guard !(ident (3 * X ^ 3 / (2 * (X ^ 3 + 1))) (X ^ 3 + 1) (cHi.h + cHi.lin.solVal))
-- W5 on the original curve `y² = a`, `a = (x³ + 1)/x²`, `g = 1/x`, `B_orig = B_norm / g`:
-- the antiderivative's `y`-part is `(h + b)/g`; `(h + b)·g` (the wrong placement) fails
#guard ((toXY eHi).bind normXY).map (·.g) == some (1 / X)
#guard ident (sHi.B / (1 / X)) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) / (1 / X))
#guard !(ident (sHi.B / (1 / X)) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) * (1 / X)))
-- the sign of `g` does not matter (`g ↦ −g`, `y ↦ −y`): `(h + b)/(−g)` with `B_orig ↦ −B_orig`
#guard ident (-(sHi.B / (1 / X))) ((X ^ 3 + 1) / X ^ 2) ((cHi.h + cHi.lin.solVal) / (-(1 / X)))
end Risch.Route.Adr24Review

namespace Risch.Trig.Adr24Review
open Risch Risch.Hyp Risch.Route Risch.Trig.Adr24Tests
local notation "X" => Lvl.x 0
def ident (B P w : Lvl 0) : Bool := B == D0 w + w * D0 P / (2 * P)
-- the trig path entry `cos³x·√(sin x)` (4.1.0:398): normalized identity, a forgery, and W5
#guard ident sA.B (2 * X ^ 3 + 2 * X) (cA.h + cA.lin.solVal)
#guard !(ident sA.B (2 * X ^ 3 + 2 * X) (cA.h + cA.lin.solVal + 1))
#guard ident (sA.B * (1 + X ^ 2)) (2 * X / (1 + X ^ 2)) ((cA.h + cA.lin.solVal) * (1 + X ^ 2))
end Risch.Trig.Adr24Review
```
