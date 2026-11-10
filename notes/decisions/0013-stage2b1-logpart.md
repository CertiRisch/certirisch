# ADR 0013: stage 2b-1, log-part certificates over `ℚ` on `y² = P`

Status: **draft v1; the lead's answers to its questions recorded (2026-11-10); independent review under way. Not signed off; no library code.**
Follows `notes/research/v2-stage2b-scope.md` (cited **2b-note**) and the lead's decisions on it
(2026-11-10):
1. 2b-1 first, the Pell cases included if they fit;
2. number-field constants through ADR 0012's parametric tower (`LvlK K`), not a separate design:
   this stage's curve code takes `ℚ` as ADR 0011 does, and moves to `LvlK K` with that refactor;
3. 2b-3 (torsion by reduction) after 2b-2;
4. Nagell–Lutz not pursued.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

- **What it adds.** `integral` answers for integrands `A + B·y` on `y² = P` (ADR 0011's class:
  `P ∈ ℚ[x]` squarefree, `deg ≥ 3`) whose odd part has residues, when the log part has
  coefficients in `ℚ`. Stage 2a refuses these today, at a finite place or at infinity. Stage 2a's
  answers are unchanged (G4); this stage only turns some of its refusals into `integral`.
- **The certificate:** a Liouville form of the odd part over `ℚ`,
  `B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, with `uⱼ = aⱼ + bⱼ·y`, `σ : y ↦ −y` and
  `cⱼ ∈ ℚ`. The run checks it as one identity in `ℚ(x)` (`checkLog`):
  `B = w′ + w·P′/(2P) + Σⱼ cⱼ·2·(aⱼ(bⱼ′ + bⱼP′/(2P)) − aⱼ′bⱼ)/(aⱼ² − bⱼ²P)`.
- **No new theorem.** Soundness (G2) is H3's derivation, Liouville's converse
  (`hasElementaryIntegral_of_liouville`, with constants `cⱼ ∈ ℚ`) and H4 for the even part. The
  run never answers `notElementary` from a log certificate, so no torsion theory is needed.
- **The producer** (untrusted Python, `notes/research/adr13-producer-proto.py`) finds `uⱼ` by
  linear algebra. Write `div(u) = m·E` with `E` the effective divisor of the residues on one
  branch. The conditions are `a + b·v ≡ 0 mod Dᵐ` at the finite poles (`v` the branch of `y`
  there, a polynomial over `ℚ` when the residues are rational) and `a − b·√P` small at one place
  over `∞` (the Pell cases). Then `c = 1/(m·M)`, and stage 2a's producer finds `w`.
- **Corpus impact:** 72 of stage 2a's refusals become `integral` (26 with residues at finite places, 46 Pell cases), all equal to Rubi's; 145 `integral` answers on `y² = P` with stage 2a's 73.
- **Plan.** S1–S3, 750–2,000 Lean lines, timebox caps summing to 7 working days; stop triggers T0–T5.

## Context

- **Stage 2a** (ADR 0011, built) answers `integral` or `notElementary` when the odd part `B·y` has
  no residues. It refuses the rest with `hermiteRejected` (a finite residue) or
  `residueAtInfinity`. On Rubi's algebraic files those refusals are 202 entries; Rubi integrates
  134 of them elementarily (2b-note §1).
- **The 2b-note's triage** splits the 202 by residue field (untrusted, exact where it could
  classify).

  | residues | Rubi elementary | Rubi special |
  |---|---|---|
  | ℚ | **72** | 2 |
  | quadratic | 50 | 8 |
  | larger | 6 | 53 |
  | not classified | 6 | 5 |

  This stage targets the 72. The quadratic and larger rows wait for ADR 0012's constants (`LvlK K`);
  the 2 + 61 special entries wait for 2b-3's torsion theorem.
- **Why there is no theorem.** An elementary integral given as a Liouville form is its own proof:
  `hasElementaryIntegral_of_liouville` (`Risch/Monomial/Converse.lean`) turns a Liouville form in
  `L` with constant coefficients into `HasElementaryIntegral L`. The certificate is that form for
  the odd part, and ADR 0011's H4 adds the even part. The divisor theory of Trager Ch. 5–6
  (which `uⱼ`, and why they exist) is only in the producer.
- **Reuse:**
  - ADR 0011: `HypInput`, `checkCurve`, `checkSrcH`, `toH`, realizations, H3 (the derivation, `y′ = (P′/(2P))·y`),
    H4 (`hasElementaryIntegral_odd_iff`), H8 (`rischHyp_sound`), H10 (`exists_hypRealization`),
    the producer and front end (`scripts/hyp_frontend.py`).
  - v1: `hasElementaryIntegral_of_liouville`, `Differential.logDeriv`.

## Scope

- **In:** ADR 0011's class (`y² = P`, `P ∈ ℚ[x]` squarefree, `deg P ≥ 3`, the source in `x`,
  `y`), stage 2a's refusals, and odd parts with a log part with coefficients in `ℚ` and arguments
  in `ℚ(x)(y)`.
- **Out:**
  - irrational residues (ADR 0012's constants first, decision 2);
  - `notElementary` for odd parts with residues (2b-3);
  - genus 0 (ADRs 0009/0010).
- **Out (not attempted):** a Lean-executable producer, as in ADR 0011.

## Decisions proposed

1. **Keep stage 2a; add a second run around it** (`rischHypB`, F4). Stage 2a runs first, and its
   answers are returned unchanged (G4). The log certificate is tried only on its refusals.
   Signed-off definitions (E1–E7) are not touched.
2. **Certify the odd part only, with paired logs.** Each log term is `c·(log u − log σu)`: its
   even part cancels, so the odd part's identity is the whole check (in `ℚ(x)`, one `decide`).
   The even part comes from H4. Writing `log(u/σu)` as two logs keeps `u` in `ℚ(x)(y)` without an
   inverse.
3. **No norm check.** If `a² − b²P = 0` then `a = b = 0` (`P` is not a square, H1). Then
   `logOdd = 0` (division by zero in a field) and `log 0 − log 0 = 0` in `L` (`logDeriv 0 = 0`).
   The term is inert on both sides; a test keeps this.
4. **Witnesses only (rule 9c).** The certificate is `s, t, w` and the log terms; the identity is
   computed by the run from the stored `B` and `P`. No sub-problem is cited: `integralLog` claims
   the elementary integral of the source, nothing else.
5. **Refusals claim nothing** (as ADR 0011's): `refused why whyLog` carries stage 2a's reason and
   the log check's (`noCertificate`, `notCurve`, `sourceMismatch`, `identityFails`).
6. **Moving to `LvlK K`.** The definitions use `Lvl 0` exactly as ADR 0011's. With ADR 0012's
   refactor (`Lvl := LvlK ℚ`) they move with stage 2a's. `LogTerm.c : ℚ` becomes `c : K`.
   *Our reading*: nothing here depends on `ℚ` beyond `Lvl 0`'s constants.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| F1 | `LogTerm`, `HypLogCert`, `HypLogCert.toCert` | a log term `c·(log u − log σu)`; the certificate `s, t, w, logs`; its curve part as a stage-2a certificate | the certificate language (rule 9c) |
| F2 | `logOdd`, `checkLog` | the odd part of a paired log, divided by `y`; the identity `B = w′ + w·P′/(2P) + Σ c·logOdd` | the checker |
| F3 | `HypLogRefuse`, `HypBResult` | the answer: stage 2a's, `integralLog`, or `refused` with both reasons | the answer type of a headline |
| F4 | `rischHypB` | stage 2a, then the log certificate on its refusals | the headlines are about it |
| F5 | `HypBResult.Holds` | stage 2a's meaning; `integralLog` ⇒ `HasElementaryIntegral L srcVal`; refusals claim nothing | the meaning of answers |

**Sanity tests** (Appendix B, 26 `#guard`s, all pass):
- `logOdd` on `(log(y − 1) − log(−y − 1))` over `y² = x³ + 1` is `3/(xP)`.
- On the Pell unit `x² + y` over `y² = x⁴ + 1` it is `4x/P`.
- On `a = b = 0` it is `0`.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| G1 | `checkLog_liouville` | with a checked curve and identity, in every realization `B·y = (w·y)′ + Σ c·((log u)′ − (log σu)′)` |
| G2 | `checkLog_sound` | a checked curve, source and identity give `HasElementaryIntegral L srcVal` |
| G3 | `rischHypB_sound` | every answer of `rischHypB` holds in every realization, for every pair of producers |
| G4 | `rischHypB_stage2a` | when stage 2a answers, `rischHypB` returns that answer |
| G5 | `rischHypB_refused_iff` | each refusal reason occurs exactly when the checks fail in order |
| G6 | `checkLog_consistent` | a checked log certificate and a fully checked stage-2a inconsistency vector never coexist |

Non-vacuity is ADR 0011's H10 (the same realizations).

**Proof sketches** (*our reading*):
- **G1** (S1). H3 gives `(ev g)′ = ev(g′)` and `y′ = ev(P′/(2P))·y`. For `u = ev a + ev b·y`:
  - if `u ≠ 0`, then `σu = ev a − ev b·y ≠ 0` (H1: `N(u) ≠ 0`), and
    `(log u)′ − (log σu)′ = (u′σu − σu′u)/(uσu)`. Its numerator is `2·(a(b′ + bP′/(2P)) − a′b)·y` and its denominator is
    `ev(a² − b²P)`, so the difference is `ev(logOdd)·y`;
  - if `u = 0`, both sides are 0.

  Sum, and use `checkLog`'s identity, mapped by `ev`, times `y`.
- **G2** (S1). G1 is a Liouville form in `L`: constants `(c : L)` (rational, so `′ = 0`;
  `derivation_ratCast`), logs `u` and `σu` (coefficients `c` and `−c`), and `v = ev w·y`.
  `hasElementaryIntegral_of_liouville` gives `HasElementaryIntegral L (ev B·y)`. H4 (with the
  curve check) adds `ev A`, and `srcVal_eq` (ADR 0011 S4, from `checkSrcH`) rewrites the source.
- **G3** (S2). Cases on the answer: `stage2a r` is H8; `integralLog` is G2; refusals are `True`.
- **G4, G5** (S2): by the definition.
- **G6** (S2). Take a realization over `AlgebraicClosure ℚ` (H10, with `checkCurve` from either
  certificate: `checkCurve` reads only `P`, `s`, `t`). G2 gives `HasElementaryIntegral` of the
  source, hence the any-constants version. H8 on the incons certificate gives its negation, a
  contradiction. (ADR 0011's `checkLin_consistent` pattern.)

## Corpus impact

Source: Rubi's 40 algebraic files (`sources/rubi-algebraic/`). The triage is the 2b-note's
(`notes/research/v2-stage2b/`), and the producer is the prototype
`notes/research/adr13-producer-proto.py`. Both are untrusted; self-test: 6 honest cases and 1
negative control, 0 failures.

| class (stage 2a refusals with rational residues: 74) | entries | prototype certifies |
|---|---|---|
| residues at finite places only, Rubi elementary | 26 | **26** (the general path: Hermite, then `a + b·v ≡ 0 mod Dᵐ`) |
| residues at infinity only (Pell), Rubi elementary | 46 | **46** (the Pell path: the unit from the continued fraction of `√P`) |
| residues at finite places, Rubi special (`x/((2 − x)√(x³ + 1))`, `x/((x + 2)√(1 − x³))`) | 2 | **0** (no `u` up to `m = 12`: the expected negative control) |

- **72 new `integral` answers**, every one equal to Rubi's (rule 14: 0 differences expected). They
  are now refusals in `corpus/HYP_RESULTS.md` (148 at finite places and 54 at infinity, of which
  these 72 are the rational-residue Rubi-elementary ones). With stage 2a's 73, that makes
  **145 `integral` answers** on `y² = P`.
- **Not reached:** the 50 + 6 Rubi-elementary entries with irrational residues (ADR 0012's
  constants), the 6 unclassified, and the 8 + 53 + 5 + 2 special entries (2b-3's torsion
  theorem).
- **The 54 Pell cases** (the lead's decision 1) are the 46 rational ones here plus 8 with a
  non-square leading coefficient. Those 8 have residue `±resInfQ/√lc`, which is irrational, so
  they need `ℚ(√lc)`.

## What changes for users

- A new entry point, `rischHypB`, wraps `rischHyp`: same answers where stage 2a answers, and
  `integralLog` on 72 more Rubi entries. Its antiderivative is `w·y + Σ c·log(u/σu)` for the odd
  part.
- `rischHyp` and its signed-off statements are unchanged.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; checklist; review; **sign-off** | ~300 (draft + tests, done) | — | low |
| **S1** | F1–F5 verbatim in `Risch/Hyp/LogCert.lean`; G1, G2; Appendix B as `Test/HypLogChecks.lean`; the statements in `Test/HypSignedOff.lean` | 400–1,000 | **3 days** | low |
| **S2** | G3–G6 | 150–400 | **1 day** | low |
| **S3** | the producer (`scripts/hyp_log_producer.py`, from the prototype); the corpus runner (`run_hypcorpus.py` extended: stage 2a, then the log certificate); `Test/HypCorpusLog*.lean` (72 guards; time and peak memory measured); README; build log | 200–600 (+ Python 400–800) | **3 days** | low–medium |

- **Total Lean: 750–2,000 lines; caps sum to 7 working days.** On the calibration of ADRs 0009–0011,
  reuse-heavy work with no new theorem comes in under its estimate.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, a `Differential`
    instance, or a change to ADR 0011's E1–E7 or H1–H12: stop and report.
  - **T2 (a false statement).** If any of G1–G6 turns out false as stated, stop and report the
    counterexample before changing it.
  - **T3 (rule 14).** Stop on any `integralLog` for an entry whose Rubi answer is a special
    function, or any difference from Rubi.
  - **T4 (scope).** Irrational residues, number-field constants, `notElementary` from residues:
    refuse, never extend this ADR. If ADR 0012's `LvlK K` lands during S1–S3, rebase onto it. If it
    changes `Lvl 0`'s meaning under this code, stop and report.
  - **T5 (memory, time).** Each new test file's time and peak memory before gating, against the
    6,144 MB per-job cap; anything under the gate lock gets `timeout 900`.

## Questions for the lead

1. **The entry point.** A separate `rischHypB` wrapping `rischHyp` (proposed: no signed-off
   definition changes), or extend `HypResult` with an `integralLog` constructor (one entry point,
   but a change to signed-off E4/E5 and H8/H9)?
2. **The Pell path in Lean.** Its certificate is the same as the general path's (one log term).
   Should `checkLog` stay one identity (proposed), or get a separate, cheaper Pell check
   (`a² − b²P` constant)? The identity already covers it.
3. **Producer tests.** The producer joins `scripts/`. Its tests run by hand before front-end merges,
   as ADR 0011's (your rule of 2026-11-10)?

**The lead's answers (2026-11-10):**
1. A separate `rischHypB`, as proposed: no signed-off definition changes.
2. One identity check (`checkLog`) for every certificate, Pell units included: a cheaper second
   check would only add code to trust.
3. Yes: the producer's tests run by hand before front-end merges, as for ADR 0011.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `P`, `src`, `A`, `B` | `HypInput` | problem data (ADR 0011's; the front end's) | `P′`, `P′/(2P)`; `toH P src` compared with `(A, B)` |
| `s`, `t` | `HypLogCert` (as `toCert`) | witness (Bézout) | checked: `s·P + t·P′ = 1`, both polynomials (`checkCurve`) |
| `w` | `HypLogCert` | witness (the algebraic part `w·y`) | `w′ + w·P′/(2P)` |
| `logs` (`c`, `a`, `b`) | `HypLogCert` | witness (the log part) | `logOdd P l` for each, the sum, and the identity with the stored `B` |
| stage 2a's certificate | `prodA` | ADR 0011's | stage 2a's run, unchanged |

No problem data is supplied by a witness, and no answer cites a sub-problem: `integralLog`
claims the source's elementary integral, and refusals claim nothing.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| no log term (`logs = []`) on an input with residues | `identityFails` | guard |
| a zero log term (`a = b = 0`) next to an honest one | still `integralLog` (inert, decision 3) | guard |
| the zero integrand, `logs = []`, `w = 0` | `integralLog` | guard |
| no log certificate | `refused (stage 2a's reason) noCertificate` | guard |
| a wrong Bézout pair; a non-polynomial `P` with a polynomial Bézout pair (ADR 0011's probe p1); `deg P = 2` | `notCurve` | three guards |
| a stored integrand that is not the source | `sourceMismatch` | guard |
| an even part (`A = x`) | handled by H4: `integralLog` | guard |
| a valid log certificate where stage 2a answers | stage 2a's answer (G4) | two guards (`integral`, `notElementary`); **KEEP** the `integral` one (kills M9) |
| characteristic `p`; the zero derivation | out, as ADR 0011 (`CharZero C`; `x′ = 1`) | — |
| **outside the call-site shape** (G1, G2 for any `w`, any `logs`, not only the producer's) | the generality holds (*our reading*; G1 is an identity for any `a, b`, including `a = b = 0`) | the forgeries and the zero term |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `notCurve` | `x³+1`, `x⁴+1`, `x⁴−2`, `x⁶+1` with their Bézout pairs pass |
| `sourceMismatch` | every honest source passes `checkSrcH` |
| `identityFails` | five producer certificates (`1/(x√(x³+1))`, `x/√(x⁴+1)`, `x√(x⁴−2)`, `1/(x√(x⁴+1))`, `1/(x√(x⁶+1))`) pass |
| `noCertificate` | every test with a producer passes it |

### 4. No unstated signatures

Every function has a statement: `logOdd`/`checkLog` (G1, G2), `rischHypB` (G3–G5),
`HypBResult.Holds` (G3), and the pairing of a log certificate with stage 2a (G6). `toCert` is
used only through `checkCurve` (G2, G6).

### 5. Path coverage

`rischHypB` on its target class (stage 2a's refusals with a rational log part) has the exits
`stage2a _`, `integralLog`, and `refused _ {noCertificate, notCurve, sourceMismatch,
identityFails}`. Each is reached by a test (Appendix B).

**End-to-end path test:** `∫ dx/(x√(x³+1))`.
- Stage 2a refuses it (`hermiteRejected`, a residue at `x = 0`; a guard checks this).
- The log certificate `w = 0`, `logs = [⟨1/3, −1, 1⟩]` passes `checkCurve`, `checkSrcH` and
  `checkLog`.
- The answer is `integralLog`, with the antiderivative `(1/3)·log((y − 1)/(−y − 1))`.

The README has no claim about it yet (S3 writes one).

### 6. Stand-ins

The five honest log certificates in Appendix B come from the producer prototype
(`notes/research/adr13-producer-proto.py`), not by hand. The stage-2a certificates in the
pass-through tests are hand-written, as in ADR 0011's Appendix B. S3 re-runs the path test with
`scripts/hyp_log_producer.py`'s output before signing off completeness.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the paired log's odd part computed wrongly (`logOdd`: the factor 2, `P′/(2P)`, the sign of `a′b`, the norm) | an `integral` whose identity is not a Liouville form of `B·y` | `checkLog_liouville`, `checkLog_sound` |
| the algebraic part's derivative wrong (`w′ + w·P′/(2P)`) | the same | `checkLog_liouville` |
| `y′` wrong in a realization | the identity checks another derivation | `HypRealization.deriv`, `checkLog_liouville` |
| a log term with `u = 0` or `σu = 0` | a division by zero hiding a non-identity | `checkLog_liouville` (both sides are `0` when `a = b = 0`; `N(u) ≠ 0` otherwise, H1) |
| the even part ignored | `integral` for `A + B·y` when only `B·y` was certified | `checkLog_sound` (through `hasElementaryIntegral_odd_iff`) |
| the stored `B` is not the source | an answer about another integrand | `checkLog_sound` (through `toH_sound`), `rischHypB_refused_iff` |
| a non-polynomial or square `P` | `σ` or H4 not available | `checkLog_sound` (its curve hypothesis; `checkCurve_irreducible`) |
| stage 2a's answers changed | a regression | `rischHypB_stage2a`, `rischHypB_sound` |
| `integralLog` next to a stage-2a `notElementary` for one input | two answers | `checkLog_consistent` |
| a refusal hides an answer | silent loss | `rischHypB_refused_iff` |

Non-vacuity is not a failure site of this draft. The realizations are ADR 0011's, unchanged,
and their existence is its H10 (`exists_hypRealization`), signed off and proved.

`check_failure_sites.py` output: see below.

```
ok   row the paired log's odd part computed wrongly (`logOdd`: the factor 2, `P′/(2P)`, the sign of `a′b`, the norm): checkLog_liouville, checkLog_sound
ok   row the algebraic part's derivative wrong (`w′ + w·P′/(2P)`): checkLog_liouville
ok   row `y′` wrong in a realization: HypRealization.deriv, checkLog_liouville
ok   row a log term with `u = 0` or `σu = 0`: checkLog_liouville
ok   row the even part ignored: checkLog_sound, hasElementaryIntegral_odd_iff
ok   row the stored `B` is not the source: checkLog_sound, toH_sound, rischHypB_refused_iff
ok   row a non-polynomial or square `P`: checkLog_sound, checkCurve_irreducible
ok   row stage 2a's answers changed: rischHypB_stage2a, rischHypB_sound
ok   row `integralLog` next to a stage-2a `notElementary` for one input: checkLog_consistent
ok   row a refusal hides an answer: rischHypB_refused_iff
failure-site check passed (10 rows, draft /home/claude/scratch/adr13/Draft.lean)
exit=0
```

Negative control (`checkLog_consistent` replaced by `checkLog_bogus` in the ADR copy
`~/scratch/adr13/AdrMut.md`):

```
FAIL row `integralLog` next to a stage-2a `notElementary` for one input: names no theorem/lemma of the draft; undeclared: checkLog_bogus
exit=1
```

### Mutation controls (Appendix B's guards against checker mutants)

`python3 ~/scratch/adr13/mutate.py` (under the gate lock): each mutant of `Draft.lean`, compiled
with Appendix B, must make at least one guard fail.

| mutant | guards failing |
|---|---|
| M1 `checkLog` without the log terms | 8 |
| M2 `logOdd` without the factor 2 | 10 |
| M3 `logOdd` with `P′/P` for `P′/(2P)` | 10 |
| M4 `checkLog` without `w·P′/(2P)` | 3 |
| M5 `logOdd` with the sign of `a′·b` flipped | 3 |
| M6 `logOdd` without the norm | 10 |
| M7 the run skips `checkSrcH` | 1 (**KEEP**: the `sourceMismatch` guard) |
| M8 the run skips `checkCurve` | 3 |
| M9 the log certificate before stage 2a | 1 (**KEEP**: the guard added for it; caught after the test was added, see below) |

All 9 caught. M9 survived the first test set; the guard "a valid log certificate exists too
(`w = 2/3`, no log terms); stage 2a's answer comes first" was added and kills it (rule 9b).

## Commands run (2026-11-10)

- `cat Draft.lean Tests.lean > Check.lean; lake env lean Check.lean` (in a worktree at
  `origin/main` `91f468d`, the Mathlib pin): 0 errors, 6 `sorry` warnings (G1–G6), all 26 guards
  pass; 2.5 s, 3.37 GB peak (`/usr/bin/time`).
- `python3 ~/scratch/adr13/mutate.py` (under `flock ~/scratch/ci-local/lock timeout 900`): 9 of 9
  mutants caught (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr13/Draft.lean`: passed, 10 rows; the negative control fails as it should.
- `~/venvs/risch/bin/python -I notes/research/adr13-producer-proto.py --selftest`: 0 failures (6
  honest, 1 negative). On the 74 rational-residue entries (8 workers, 240 s per entry): 72
  certified (26 general path, 46 Pell path), the 2 special entries not certified.
- The triage behind the 74: `notes/research/v2-stage2b/res2b.py` and `res2b_exact.py` (2b-note).

## Appendix A: the Lean draft (`~/scratch/adr13/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0013 draft: stage 2b-1, log-part certificates over `ℚ` on `y² = P`

Definitions F1–F5 for sign-off, and statements G1–G6 as sketches (`sorry`: proofs are stages
S1–S2). Stage 2a (`rischHyp`, ADR 0011) answers integrands whose odd part has no residues and
refuses the rest. This stage adds `integral` answers for odd parts **with residues**, when the
residues are rational. The certificate is a Liouville form of the odd part over `ℚ`:
`B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, with `uⱼ = aⱼ + bⱼ·y`, `σ : y ↦ −y`, `cⱼ ∈ ℚ`.
It is checked as one identity in `ℚ(x)`:
`B = w′ + w·P′/(2P) + Σⱼ cⱼ·2·(aⱼ·(bⱼ′ + bⱼ·P′/(2P)) − aⱼ′·bⱼ)/(aⱼ² − bⱼ²·P)`.
The even part `A` is ADR 0011's H4. There is no new theorem: soundness is differentiation,
Liouville's converse (`hasElementaryIntegral_of_liouville`) and H4. `notElementary` answers are
unchanged (stage 2a's); stage 2b-3 adds the torsion theorem. The curve code takes `ℚ` as ADR 0011
does; it moves to `LvlK K` with ADR 0012's refactor (the lead's decision 2).
-/

universe u

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## F1–F2: the certificate -/

/-- **F1.** A log term `c·(log u − log σu)`, `u = a + b·y`, `c ∈ ℚ`. -/
structure LogTerm where
  c : ℚ
  a : Lvl 0
  b : Lvl 0

/-- **F1.** The certificate: a Bézout pair for the curve (as stage 2a's), the algebraic part
`w·y`, and the log terms. Witnesses only (rule 9c): the identity is computed by the run from the
stored integrand. -/
structure HypLogCert where
  s : Lvl 0
  t : Lvl 0
  w : Lvl 0
  logs : List LogTerm

/-- The curve part of a log certificate, as a stage-2a certificate (`checkCurve` reads only
`s`, `t`). -/
def HypLogCert.toCert (c : HypLogCert) : HypCert := ⟨c.s, c.t, 0, .sol 0⟩

/-- **F2.** The odd part of `(log u)′ − (log σu)′`, divided by `y`:
`2·(a·(b′ + b·P′/(2P)) − a′·b)/(a² − b²P)` (`0` when `a = b = 0`). -/
def logOdd (P : Lvl 0) (l : LogTerm) : Lvl 0 :=
  2 * (l.a * (D0 l.b + l.b * D0 P / (2 * P)) - D0 l.a * l.b) / (l.a ^ 2 - l.b ^ 2 * P)

/-- **F2.** The checked identity: `B = w′ + w·P′/(2P) + Σ c·logOdd`. -/
def checkLog (inp : HypInput) (c : HypLogCert) : Bool :=
  decide (inp.B = D0 c.w + c.w * D0 inp.P / (2 * inp.P) +
    (c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum)

/-! ## F3–F4: the answer and the run -/

/-- **F3.** Why the log check refused (it claims nothing). -/
inductive HypLogRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | identityFails
  deriving DecidableEq, Repr

/-- **F3.** The answer of stage 2b-1: stage 2a's answer when it gives one, else an `integral`
from a checked log certificate, else a refusal with both reasons. -/
inductive HypBResult (inp : HypInput) where
  | stage2a (r : HypResult inp)
  | integralLog (c : HypLogCert)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse)

/-- **F4.** The run: stage 2a first (unchanged), then the log certificate on stage 2a's refusals.
-/
def rischHypB (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (inp : HypInput) : HypBResult inp :=
  match rischHyp prodA inp with
  | .refused why =>
    match prodL inp with
    | none => .refused why .noCertificate
    | some c =>
      if hcur : checkCurve inp c.toCert = true then
        if hsrc : checkSrcH inp = true then
          if hl : checkLog inp c = true then .integralLog c (by simp [hcur, hsrc, hl])
          else .refused why .identityFails
        else .refused why .sourceMismatch
      else .refused why .notCurve
  | r => .stage2a r

/-! ## F5: meaning -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **F5.** What an answer means: stage 2a's meaning for its answers (`HypResult.Holds`); an
elementary integral of the source for `integralLog`; refusals claim nothing. -/
def HypBResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.Holds R
  | .integralLog .. => HasElementaryIntegral L R.srcVal
  | .refused .. => True

/-! ## Statements (sketches; `sorry` until S1–S2) -/

/-- **G1 (the Liouville form).** With a checked curve and a checked identity, in every
realization the odd part is `(w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
theorem checkLog_liouville {inp : HypInput} {c : HypLogCert}
    (hc : checkCurve inp c.toCert = true) (hl : checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.ev inp.B * R.y = (R.ev c.w * R.y)′ +
      (c.logs.map fun l => ((l.c : ℚ) : L) *
        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
          Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum := by
  sorry

/-- **G2 (soundness of the log certificate).** A checked curve, source and identity give an
elementary integral of the source, in every realization. -/
theorem checkLog_sound {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **G3 (soundness).** Every answer of `rischHypB` holds in every realization, for every pair of
producers. -/
theorem rischHypB_sound (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).Holds R := by
  sorry

/-- **G4 (stage 2a unchanged).** When stage 2a answers, `rischHypB` returns that answer. -/
theorem rischHypB_stage2a (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    (h : ∀ why, rischHyp prodA inp ≠ .refused why) :
    rischHypB prodA prodL inp = .stage2a (rischHyp prodA inp) := by
  sorry

/-- **G5 (refusals).** `rischHypB` refuses exactly when stage 2a refuses and the log certificate
fails, with the first failing check as the reason. -/
theorem rischHypB_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (why : HypRefuse) :
    (rischHypB prodA prodL inp = .refused why .noCertificate ↔
      rischHyp prodA inp = .refused why ∧ prodL inp = none) ∧
    (∀ c, prodL inp = some c →
      (rischHypB prodA prodL inp = .refused why .notCurve ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = false) ∧
      (rischHypB prodA prodL inp = .refused why .sourceMismatch ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = false) ∧
      (rischHypB prodA prodL inp = .refused why .identityFails ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = true ∧ checkLog inp c = false)) := by
  sorry

/-- **G6 (no contradictory certificates).** A checked log certificate and a fully checked
stage-2a inconsistency vector never coexist for one input. -/
theorem checkLog_consistent {inp : HypInput} {c₁ : HypLogCert} {c₂ : HypCert}
    (h₁ : checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true) : ∀ lam, c₂.lin ≠ .incons lam := by
  sorry

end Risch.Hyp
```

## Appendix B: the tests (`~/scratch/adr13/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0013 draft tests (Appendix B): compiled appended to `Draft.lean`

Every exit of `rischHypB` with an honest input, the forgeries (rule 9b), the degenerate rows, and
the path test (`∫ dx/(x√(x³+1))` with a residue at `x = 0`: stage 2a refuses, the log
certificate answers). Stage-2b certificates come from the producer prototype
(`notes/research/adr13-producer-proto.py`); stage-2a certificates are written by hand as in
ADR 0011's Appendix B. -/

namespace Risch.Hyp.TestsB

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def kind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def kindB {inp : HypInput} : HypBResult inp → String
  | .stage2a (.integral ..) => "integral"
  | .stage2a (.notElementary ..) => "notElementary"
  | .stage2a (.refused r) => s!"stage2a refused {repr r}"
  | .integralLog .. => "integralLog"
  | .refused r rl => s!"refused {repr r}/{repr rl}"

def runB (inp : HypInput) (cA : Option HypCert) (cL : Option HypLogCert) : String :=
  kindB (rischHypB (fun _ => cA) (fun _ => cL) inp)

/-! ## Honest inputs: the log certificate answers (stage 2a refuses them) -/

-- ∫ 1/(x*sqrt(x**3+1)): honest (m=3)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ x/sqrt(x**4+1): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul .x (.inv .y)), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/4 : ℚ), ((1 : Lvl 0) * X ^ 2), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ x*sqrt(x**4-2): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (-2 : Lvl 0)), (.mul .x .y), ((0 : Lvl 0)), ((1 : Lvl 0) * X ^ 1)⟩
    none (some ⟨(((-1 : Lvl 0)) / ((2 : Lvl 0))), (((1 : Lvl 0) * X ^ 1) / ((8 : Lvl 0))), (((1 : Lvl 0) * X ^ 2) / ((4 : Lvl 0))), [⟨(-1/4 : ℚ), ((1 : Lvl 0) * X ^ 2), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ 1/(x*sqrt(x**4+1)): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 5 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/4 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ 1/(x*sqrt(x**6+1)): honest (m=6)
#guard runB ⟨((1 : Lvl 0) * X ^ 6 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((6 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/6 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"

/-! ## Forgeries (rule 9b) on `∫ dx/(x√(x³+1))` -/

-- wrong coefficient (1/2)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/2 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- the other branch (u = -1 - y)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((-1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- no log term
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), []⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- a wrong algebraic part (w = 1)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((1 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- an extra zero term (a = b = 0): inert, still integral
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((0 : Lvl 0)), ((0 : Lvl 0))⟩, ⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"

/-! ## Stage 2a unchanged (G4), and the other refusals -/

def P3 : Lvl 0 := X ^ 3 + 1
def bz3 : HypCert := ⟨1, -X / 3, 0, .sol 0⟩
-- 1/(x·y) on y² = x³ + 1: stored B = 1/(x·P)
def inpR : HypInput := ⟨P3, .inv (.mul .x .y), 0, 1 / (X * P3)⟩
def cR : HypLogCert := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
-- the path test: stage 2a refuses (a finite residue), the log certificate answers
#guard kind (rischHyp (fun _ => some bz3) inpR) == "refused Risch.Hyp.HypRefuse.hermiteRejected"
#guard runB inpR (some bz3) (some cR) == "integralLog"
-- stage 2a's answers are kept, whatever the log certificate (G4)
def inpE : HypInput := ⟨P3, .inv .y, 0, 1 / P3⟩
#guard runB inpE (some ⟨1, -X / 3, 0, .incons [1]⟩) (some cR) == "notElementary"
def inpI : HypInput := ⟨P3, .mul (.pow .x 2) (.inv .y), 0, X ^ 2 / P3⟩
#guard runB inpI (some ⟨1, -X / 3, 0, .sol (2/3)⟩) (some cR) == "integral"
-- KEEP (kills M9): a valid log certificate exists too (w = 2/3, no log terms); stage 2a's answer
-- comes first
#guard runB inpI (some ⟨1, -X / 3, 0, .sol (2/3)⟩) (some ⟨1, -X / 3, 2/3, []⟩) == "integral"
#guard runB inpI none (some ⟨1, -X / 3, 2/3, []⟩) == "integralLog"
-- no log certificate
#guard runB inpR (some bz3) none == "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.noCertificate"
-- a wrong Bézout pair in the log certificate: notCurve
#guard runB inpR none (some ⟨1, 0, 0, [⟨1/3, -1, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- a non-polynomial P with a polynomial Bézout pair (ADR 0011 review probe p1): notCurve
def Pq : Lvl 0 := (X ^ 3 + 1) / X ^ 2
#guard runB ⟨Pq, .inv (.mul .x .y), 0, 1 / (X * Pq)⟩ none
  (some ⟨X ^ 2 / 3, -X ^ 3 / 3, 0, [⟨1/3, -1, 1⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- the stored integrand is not the source (2/(xy) stored for 1/(xy)): sourceMismatch
#guard runB ⟨P3, .inv (.mul .x .y), 0, 2 / (X * P3)⟩ none (some ⟨1, -X / 3, 0, [⟨2/3, -1, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.sourceMismatch"
-- genus 0 (deg P = 2): notCurve (ADRs 0009/0010)
#guard runB ⟨X ^ 2 + 1, .inv (.mul .x .y), 0, 1 / (X * (X ^ 2 + 1))⟩ none
  (some ⟨1, -X / 2, 0, [⟨1, -1, 1⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- an even part is allowed: x + 1/(xy) (A = x), the same log certificate (H4)
#guard runB ⟨P3, .add .x (.inv (.mul .x .y)), X, 1 / (X * P3)⟩ none (some cR) == "integralLog"
-- the zero integrand with an empty log certificate: stage 2a has no certificate, the log one answers
#guard runB ⟨P3, .rat 0, 0, 0⟩ none (some ⟨1, -X / 3, 0, []⟩) == "integralLog"

/-! ## `logOdd` directly -/

-- (log(y − 1) − log(−y − 1))′ = 3/(x·P)·y on y² = x³ + 1
#guard logOdd P3 ⟨1, -1, 1⟩ == 3 / (X * P3)
-- the Pell unit x² + y on y² = x⁴ + 1: 4x/P·y
#guard logOdd (X ^ 4 + 1) ⟨1, X ^ 2, 1⟩ == 4 * X / (X ^ 4 + 1)
-- a = b = 0: 0 (division by zero)
#guard logOdd P3 ⟨1, 0, 0⟩ == 0

end Risch.Hyp.TestsB
```
