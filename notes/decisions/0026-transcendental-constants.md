# ADR 0026: transcendental constants for `integral` answers (an interval layer; constants as indeterminates, with side conditions)

**Status:** **accepted** (signed off by the lead, 2026-11-16, on draft v2.1). The lead's condition:
"Re-run the checklist. If no statement changed beyond F1's restatement, record ADR 0026 as signed
off by the lead, merge it (docs-only, under the lock), and build from S2-0, under its stop
triggers."
- **Checked:** `cmp ~/scratch/adr26/lean/Draft.lean ~/scratch/review-adr26v2/Draft.lean` (the draft
  the re-review read) prints nothing: no definition or statement changed. F1, a follow-up, is
  restated. The checklist was re-run on v2.1 ("Commands run").
- **The build starts at S2-0** (the one-level KC1 spike), under stop triggers T2 and T6.
- **Build status** (section "Build log"): S2-0 done (branch `adr26-s2-0`, no stop trigger, S2's cap
  kept at 5 days). **S1 done** (branch `adr26-s1-interval`, 2026-11-16): I1–I9 in `Risch/Interval/`
  verbatim, I-a–I-h″ proved with no `sorry` and no hypothesis added (T1 does not fire),
  `Test/IntervalChecks.lean`; M25's debt discharged. Merged to `main` through the gate
  (`0c13aed`, record `591f4f33`, passed in 0 h 34 m). **S2 done** (branch `adr26-s2-kc1`):
  KC1 (`walkC_sound`) proved, statement verbatim; T2 does not fire. Merged to `main` through the
  gate (`ca7b819`, record `8c2df1ab`, passed in 0 h 35 m). **S3 done** (branch `adr26-s3-const`):
  C1–C9 verbatim, KC2–KC8 proved, T3 does not fire; R7's debt discharged; `Test/Adr26Statements.lean`
  with its negative control in `fullsuite.sh` and `ci.yml` (checklist item 14). **S4 done** (same
  branch): `scripts/const_frontend.py`, `corpus/CONST_RESULTS.md` (8 `integral`, 1 refused, 2
  undetermined: the measurement, so T5 does not fire), README, lemma map. Every stage is done.
  S3 and S4 merged to `main` through the gate (`07711a7`, record `7066c066`, passed in 0 h 35 m).

v2.1 (2026-11-16) resolves the targeted re-review of v2
(`notes/reviews/2026-11-16-adr26-v2.md`; section "Changes in v2.1"), following the lead's decisions
on it; it changes tests, the mutation spec and text, and no definition or statement except F1's
restatement (a follow-up). v2 resolved the review of v1 (`notes/reviews/2026-11-16-adr26.md`;
section "Changes in v2"), following the lead's decisions on it. v1.1 recorded the lead's answers to v1's three questions and the alignment with
ADR 0034. Nothing in `Risch/`
is changed. Number reserved on `main` (`44f2b50`, rule 14b). Branch `adr26-constants`
(`~/scratch/wt-spike-interval-arithmetic`). The draft is `~/scratch/adr26/lean/Draft.lean`
(Appendix A), the tests are `~/scratch/adr26/lean/Tests.lean` (Appendix B), and the producer and
mutation spec are Appendix C. Every statement in the draft is `sorry` except `ratI_mem` (v2: Mathlib's
`ratCast_mem`).

Follows the spike `~/scratch/spike-ia/REPORT.md` (2026-11-13, cited as **spike**) and the lead's
decisions of 2026-11-14:
1. `integral` answers may carry explicit side conditions on the constants;
2. real-only conditions are stated hypotheses until S7 (the real model);
3. build on `dyadic_interval`, behind a small interface of our own;
4. scope: the interval layer (÷, exp, log, √, π) and constants as indeterminates in towers, for
   `integral` answers only; side conditions classified structural or real-only and discharged by
   certificate; `notElementary` with constants deferred; corpus reach measured through the Lean
   entry points.

Cites ADR 0008 (`Expr`, `ExpLog`, the walk D4, the builder D7), ADR 0018 (M2-I, `integral` by
certificate: this ADR follows its shape), ADR 0006 (`spanQ`, `Tower.theta/rad/w`) and the
scoping notes `tower-construction-scope.md` §4 and the spike. *Our reading* marks interpretation.

## Summary

- **What it adds.** A fifth entry point, `Risch.Const.integrateC e G x₀`: `integral` for an exp/log
  expression whose subterms include constants beyond `ℚ` (`log 2`, `e`, `3ˣ = exp(x·log 3)`, `x^e`),
  given a producer's antiderivative `G` and a sample point `x₀ ∈ ℚ`, as in ADR 0018. The answer
  carries **side conditions**: `G`'s conditions (`Expr.conditions`), each in one of four classes
  computed by the run.
- **Constants are tower steps with derivative 0.** ADR 0008's walk already builds them
  (`Step.log 2` has `t′ = 2′/2 = 0`); only the builder turned them into `logConst`/`expConst`
  reports. The new builder `decideC` makes them steps after trying a relation over the constant
  steps so far (`log 4 = 2·log 2`, `e^{x+1} = e·eˣ`, `2^{2x−1} = (2ˣ)²/2`).
- **The meaning is a specialization, not an embedding** (decision 2; this corrects the spike).
  ADR 0018 reads constants through a field hom `σ : K →+* L`. For `K = ℚ(c)` that hom exists only
  when the constants are algebraically independent in `L`, so in a structure where `Lg 2 = 1`
  every statement would hold vacuously. Instead, KC1 gives a ring hom `ψ` from a **subring** of the
  formal tower into `L`, compatible with the derivations, defined wherever `e` is. No regularity,
  no transcendence: `ψ(c) = Lg 2`, whatever `Lg 2` is.
- **Side-condition classes** (C5): `fromE` (also a condition of `e`), `structural` (true in every
  exp/log structure: KC2), `realOnly` (closed, neither: a stated hypothesis; its real reading is
  checked by the interval layer, KC4), `openC` (involves `x`: a hypothesis, as ADR 0018's "`G`
  defined"). `integral` means `e = G′` wherever `e` is defined and the `openC` and `realOnly`
  conditions hold (C9, KC3). The classes serve the meaning only. **The check does not depend on
  them** (v2, below).
- **The interval layer** (part I): a dyadic-interval evaluator `evalIAt` with `x ↦` an interval,
  with `÷`, `exp`, `log` (and `√`, `π` as separate enclosures for the follow-ups), and a checker
  `checkRealAt`. It is built on Mathlib's `Inclusion.Interval Dyadic` (its `rat`, and its
  `add/neg/mul/pow` lemmas), behind our interface (`Mem`, `realValAt`, `evalIAt`, `nearI`,
  `Cond.RealHoldsAt`, `checkRealAt`). `log` is **verified by `exp`**: a candidate bound is kept
  only if `exp`'s enclosure certifies it, so `log`'s soundness is `exp`'s.
- **The run refuses** unless the formal model's precondition `famOK` holds (KC6), and **every
  condition of `e` and of `G`** is certified on the neighbourhood `[x₀ − 2^{−p}, x₀ + 2^{−p}]` of the
  certificate's sample point at one precision `p` of a fixed schedule (`[24, 64, 160]` bits). So
  the answer's hypotheses hold together on a real interval (KC8): no witness can make it vacuous
  in `ℝ`.
- **Corpus reach (measured through `integrateC` in Lean):** of the 11 corpus entries with a constant beyond `ℚ` (the 9 `logConst`/`expConst` reports and
R-exp-1234, R-exp-1239), **8 answer `integral`**, each certified at the sample point `x₀ = 2`
(v2). 6 of them have only structural, `fromE` and open side conditions. R-log-475 and R-log-485
have one real-only condition each (`1 + log 2 ≠ 0`, `7·log 2 + 7 ≠ 0`), certified at 24 bits. 1
is refused (R-exp-1234: `√x` needs rescaling). 2 did not finish within 900 s run interpreted
(R-exp-1063, R-exp-1239). No answer of an existing entry point changes. *(2026-11-17, compiled
runner `construn`: R-exp-1063 answers `integral`; R-exp-1239 is still undetermined after 3 h. So
the record is 9 `integral` of 11: Build log, "Compiled runs".)*
- **No `notElementary`, no `unknown`.** `risch` and every signed-off file are untouched (new files
  only, ADR 0015's pattern).
- **Plan:** S1–S4, preceded by a one-level spike on KC1 (S2-0) before S2's cap is committed. In
  total 2,600–4,700 Lean lines, timebox caps summing to 15 working days, stop triggers T1–T6.

## Changes in v2.1 (the re-review of v2; the lead's decisions, 2026-11-16)

The re-review (`notes/reviews/2026-11-16-adr26-v2.md`) found v2's main fix sound and one medium
finding about tests. The lead's decisions and what v2.1 does. **No definition or statement of the
draft changed** (`Draft.lean` is byte-identical to v2's); only F1, a follow-up, is restated.

| finding | v2.1 |
|---|---|
| **M-1** four "required" interval mutants are visible to guards; under R2 the run answers `integral` with a false condition | The nine catching guards (the reviewer's `Probe2.lean`, seven, and `Probe4.lean`, two) are permanent tests in Appendix B, among them the run-level forgery `x + 0·log(x·K)` with `K = 1024·e^{67/16} − c ≈ −5·10⁻⁶`. R1, R2, R10 and M26 are removed from `required` and are caught. **A systematic grid guard** is added: `expI` at `y = k/4`, `|y| ≤ 32` (257 points) and `logI` at `a = k/8`, `0 < a ≤ 8` (64 points), each at precisions 0–8 and 24, against hard-coded brackets `[N/2⁸⁰, (N+1)/2⁸⁰]` computed with mpmath at 400 bits (re-checked at 600), never against `expI`/`logI` themselves; with a non-vacuity guard (at precision 24 every enclosure is finite and within 2⁻¹⁰ relative). On its own (tests = the helpers + the grid), the grid catches R1, R2, R10 and M26, and M25 survives. M25's reason now reads "not found by a grid search" |
| **L-1** V5, V6, R4 are semantically equivalent | Listed as `equivalent`, each with its invariant. The explicit checks stay (they make the soundness proofs local, v1's L-1) |
| **L-2** F1 is pointwise | F1 restated interval-wise (Follow-ups): all conditions hold at every point of `I` ⇒ `e.Defined` in the real model on `I` |
| **N-1** the witness chooses the interval and the branch | Decision 10 says so. S4's corpus record and the README state answers as "`e = G′` wherever `G`'s conditions hold, including the certified interval around `x₀`", with `x₀` and `p`; the corpus runner (`Prelude.lean`) prints exactly that |
| **N-2** "or only off `ℚ`" is vacuous | Dropped from decision 10 |
| **N-3** S2-0's scope | S2-0 names the partial `ψ` on fractions, a constant step and a rewrite step |

Harness after v2.1: 42 caught, 2 required (M25, R7), 3 equivalent (R4, V5, V6), 0 unexplained (the
lead expected "42 caught, 5 required" before L-1 moved three of the five to `equivalent`). Section 8.

## Changes in v2 (the review of v1; the lead's decisions, 2026-11-16)

(Kept as the record of v2. v2.1 changed the mutation classification: see "Changes in v2.1".)

The review (`notes/reviews/2026-11-16-adr26.md`, copied verbatim with its provenance check) found
no false statement and no way to get a false `integral`. Its findings and their resolutions, as
the lead decided:

| finding | resolution in v2 |
|---|---|
| **M-1** the real-only class is syntactic: `0·x` hides `log(−2)` as an open condition, and v1 answered `integral` | **The sample-point check.** The certificate supplies a rational `x₀`. The run certifies **every condition of `e` and `G`** with the interval checker on `nearI x₀ p = [x₀ − 2^{−p}, x₀ + 2^{−p}]` (`checkRealAt`, with `x ↦` that interval). It never reads the classes. The forgery is a permanent guard (`forgeM1`, refused at `x₀ = 2, ½, −3`), next to its honest neighbour `G = x` |
| **M-2** open conditions never checked against `ℝ`; KC6 is non-vacuity in the formal model only | The same check. **KC8 `integrateC_sample`:** every condition of `e` and `G` holds in the real reading at every `r` within `2^{−p}` of `x₀`, so the hypotheses are jointly satisfiable on a real interval. The `log(−1 − x²)` witness is a permanent guard (refused with `G = log x + 0·log(−1−x²)` and with `G = x + 0·log(−1−x²)`). The four classes are kept for the meaning (C9). The failure-site rows are added (L-2) |
| **M-3** the mutation table misses unsound interval changes | The reviewer's four probe guards are in Appendix B. R1–R13 are in the spec. **R1, R2, R4, R7, R10 are listed as `required`**, each with its statement (checklist item 8; the five are listed in section 8). R3, R5, R11 and R13 are caught by the probe guards. Harness: 38 of 47 caught, 9 required, 0 unexplained, exit 0 |
| **M-4** C3 fixes nothing the answer cites | `visitOrderC`, `decideC` and `buildC` are **untrusted completeness code**: no provenance sign-off. KC5 and KC7 are kept as body equations only, not sign-off items. The failure-site row "the run's tower not the builder's" is dropped |
| **L-1** two invariants are proof obligations | `expPt` squares the lower bound only when it is positive (else `0`). `sqrtI` keeps `u` only when `0 ≤ u` (and `b ≤ u²`). Each is an explicit check, so each soundness proof is local. Mutants V5 and V6 remove them and are `required` by `expI_mem` and `sqrtI_mem` |
| **L-2** a missing row; the precision row mis-cited | The rows "a condition false in `ℝ` classed `openC`" and "no realization exists" are added (checklist item 10). The precision row cites `checkRealAt_sound`, `checkReal_sound` and `integrateC_real` |
| **L-3** `ratI` duplicates Mathlib | `ratI` is Mathlib's `Inclusion.IntervalDyadicReal.rat`. `ratI_mem` is **proved** from `ratCast_mem` (a proved helper in the mutation spec) |
| **N-1** the corpus runner fails open | `Prelude.lean`'s `P` returns `Except`, and `runOne` throws on a parse error. Negative control: `N1-control.lean` (an unknown function) exits 1 |
| **N-2** `nzB (.inv a)` could be `true` | `nonzero (a⁻¹)` and `nonzero (aᵏ)` with `k < 0` are structural: definedness already gives `a ≠ 0`. The S2 obligation's clause (b) changes accordingly (below) |
| §1 (KC1's size) | **S2-0**, a one-level spike on KC1, is planned before S2's cap (Stages) |

**Unchanged:** KC1–KC3, KC6, the classes, `structOK` (except N-2), `famOK`, and the meaning C9.
**Changed signatures:** `integrateC`, `IntResultC` and KC3–KC7 take the sample point `x₀`.
`IntResultC.integral`'s `hreal` (real-only conditions at a precision) is replaced by `hsample`
(every condition of `e` and `G` near `x₀`). KC4 now follows from KC8, because a closed condition's
reading does not depend on `x`.

## Corrections to the spike (rule 5)

| spike claim | correction |
|---|---|
| §3: constants enter "through ADR 0012's `TowerK K`" with `K = ℚ(c₁,…,c_k)` | **Wrong for the meaning.** ADR 0018's statements read `K` through `σ : K →+* L` (K9 `exists_baseK` needs `X` transcendental over `σ(K)` and `σ` injective). For `K = ℚ(c)` such a `σ` sending `c ↦ Lg 2` exists only if `Lg 2` is transcendental in `L`, which no `ExpLog` axiom forces (the structure `E n = 2ⁿ` has `Lg 2 = 1`). Every "structural" answer would then be vacuous in those structures. This draft keeps `K = ℚ`, puts the constants in the tower as derivative-0 steps, and replaces the embedding by a specialization (KC1). |
| §4: "10 of 12 [Rubi] side conditions are structural" | Measured through the Lean run: of the 8 entries that answer, 6 need only structural (and `fromE`/open) conditions, and 2 have one real-only condition each, as the spike predicted (the `2^{log ·}` pair). The spike's other Rubi entries are refused (R-exp-1234), unfinished (R-exp-1063, R-exp-1239), or not in the corpus (`2^Log[x]/x`). | |
| §2: a `RealNZ` predicate proved per instance by the `dyadic_interval` tactic | A tactic cannot be called by the run. The draft builds a **computable** evaluator over `Inclusion.Interval Dyadic` with one soundness statement (`evalI_mem`), so the run itself checks the real-only conditions and the answer carries the result. Still "built on `dyadic_interval`" (its interval type and lemmas), behind our interface. |
| §6: corpus counts by script | Superseded by the Lean measurement below (checklist item 9). |

## Build notes (what drafting found; rule 5)

- **`famOK` v0 was unsound for non-vacuity.** It tested integer multiplicative relations among the
  rational arguments of constant `log` steps, so `log 4`, `log 2` as two steps (`2 = 4^{1/2}`)
  passed, though `ofFamilies` needs `zprod` injective. Found by a guard (the formal zero
  `log 4 − 2·log 2` with `log 4` first reached the real-only check instead of a refusal). v1 tests
  rational dependence of the prime-exponent vectors (`expSpan`). Guards for both orders.
- **ADR 0008's `decide` fails internally (no report) on a non-rational constant remainder**, e.g.
  `2^{2x−1} = exp((2x − 1)·log 2)` over `2ˣ`: its `ratOf` of `−log 2` is `none`. `decideC` v0 caught
  only the `logConst`/`expConst` reports; v1 handles every non-witness answer of `decide` by the
  remainder (R-exp-1215's `G` needs it).
- **ADR 0008's `visitOrder` puts `log 4` before `log 2`** when `log 4` is written first (closed logs
  form one group whose base is the first). R-exp-1214 and R-exp-1215 were then refused. Hence
  `visitOrderC` (decision 1).
- **Interpreted cost.** The builder's `spanQ` (ADR 0008's `decide`) dominates: one step of R-log-475
  took 125 s at level 3; R-exp-1063's `decide` took 41 s at one level-4 step, and the next had not finished 13 minutes later. The library
  runs interpreted in `#eval`/`#guard` (no compiled corpus runner for this entry point yet; S4).

- **v2: the corpus runs no longer take the gate lock.** v1 ran each corpus entry under
  `flock ~/scratch/ci-local/lock timeout 960`. Rule 12 says correctness runs never take the lock
  (only timing measurements do), and the corpus times here are not measurements. v2's runs are
  correctness runs at `nice 19`, four at a time, with no lock. Their times are recorded for
  orientation only.

## Context

- **ADR 0008** builds a regular tower from an expression with checked witnesses. Its builder
  reports `logConst N k κ` (a new constant `log κ`) and `expConst N k q` (`e^q`), and decides
  nothing there. In the exp/log corpus that is 8 `logConst` and 1 `expConst` entry.
- **ADR 0018** answers `integral` by certificate over a number field `K`: build `e + G`, check,
  decide `D(vG) = ve`. Its meaning reads `K` through `σ` and needs `K` algebraic over `ℚ`.
- **The `ExpLog` axioms do not fix the constants.** `logTwo_not_forced` (ADR 0008): `log(2x) ≠
  log x` is consistent. `negTwo` (ADR 0008 v3): `log(−2)` is defined in some structure. And `E n =
  2^{−n}` on `A = ℤ` gives `Lg 2 = −1` (our reading; the same construction as `negTwo`). So
  `1 + log 2 ≠ 0` is **not** a consequence of the axioms; it is true in the real model.
- **The spike** surveyed pinned Mathlib: `Mathlib/Tactic/Inclusion/` (the 2026 `dyadic_interval`
  library: `Interval Dyadic` with `+ − × pow`, no `÷`/`exp`/`log`), the 20-digit `π` bounds, the
  10-digit `e`/`log 2` bounds, `Real.exp_bound`. No transcendence beyond `irrational_pi`.

## Scope

- **In:**
  - the interval layer: dyadic enclosures for `÷`, `exp`, `log`, `√`, `π`, the evaluator of closed
    `Expr`s and the condition checker (part I);
  - `integrateC`: exp/log expressions over `ℚ` whose constants beyond `ℚ` arise as `log` or `exp`
    of closed subexpressions, with a producer's `G`; the answer `integral` with classified side
    conditions, or a refusal (part C).
- **Out:**
  - `notElementary` and `unknown` with constants (deferred: the spike's §4, Hermite–Lindemann or
    Schanuel);
  - **`π` as an expression.** `Expr` (ADR 0008 D1, signed off) has no `π` leaf, and `π` has no
    `ExpLog` meaning (`iπ = Lg(−1)` is excluded by `neg_one_not_mem_P`). The 5 rational integrands
    with `π` (`hyp_results.json`) would also need `√(π² − 8)` (rescaling, deferred). The layer
    provides `piI` and `sqrtI` (with statements) for that follow-up, F2;
  - rescaling (`N ≥ 2`): `√x = exp(½·log x)` stays a refusal (R-exp-1234, R-exp-1239);
  - the real model (S7), which would turn real-only hypotheses into theorems (F1).
- **No signed-off file is edited.** New files: `Risch/Interval/` (part I) and `Risch/Const/` (part
  C). ADR 0008's `walk`, `visitOne`, `visitOrder`, `decide` and `Expr` are used unchanged.

## Decisions proposed

1. **Constants are derivative-0 tower steps over `ℚ`, found by the builder.** `decideC` (new;
   untrusted completeness code since v2, review M-4) answers `gen` for a `log`/`exp` of a closed argument unless a relation over
   the constant steps applies. `visitOrderC` (also new) visits the logs of rational constants
   first, smallest height `|num| + den` first, so that `log 2` is the step and `log 4 = 2·log 2` a
   rewrite. (ADR 0008's `visitOrder` groups all closed logs together with factor 1, so its base is
   simply the first written: in R-exp-1214 that is `log 4`, and `log 2` then has no integer
   rewrite. Found by profiling the corpus run; recorded under "Build notes".) For a non-constant argument where `decide` gives no witness, it
   re-expresses the constant remainder over the constant steps. Everything it proposes is
   re-checked by ADR 0008's `visitOne`.
2. **The meaning is a specialization (KC1).** A ring hom from a subring of the top level, compatible
   with `D`. Its existence needs only that `e` is defined (the nonzero denominators are definedness
   conditions), not regularity, so `integrateC` does not run the tower check. *Our reading:* the
   formal tower is a free differential object, and any identity in it specializes wherever the
   denominators do not vanish. KC1 is the precise form.
3. **The interval layer is ours, built on Mathlib's interval type** (decision 3 of the lead). One
   evaluator, one soundness statement per operation, one for the evaluator (`evalIAt_mem`, with no
   hypothesis), one for the checker. Mathlib's API is imported only in `Risch/Interval/`.
   Endpoints are dyadic, so no kernel gcds (CLAUDE.md, ADR 0003 §6); the run executes the
   evaluator (it is not a kernel check).
4. **`log` and `√` are verified, not trusted.** `logLoPt` keeps a bisection candidate `l` only when
   `expPt l`'s upper bound is `≤ a`; `sqrtI` keeps `u` only when `b ≤ u·u` exactly. Their soundness
   reduces to `expPt`'s and to dyadic multiplication.
5. **Side conditions are `G`'s conditions, classified by the run** (C5): `fromE`, `structural`
   (`structOK`, a small grammar with KC2), `realOnly`, `openC`. The classes are computed from `e`
   and the condition (rule 9c). Since v2 they serve the meaning (C9) only: no check reads them
   (decision 10). `structural` is deliberately small: products and powers of
   nonzero rationals and `E`-values; `E b + 1`; `E q − 1` for rational `q ≠ 0`; homogeneous
   rational linear forms in logs of rationals that are multiplicatively independent (`logLinNZ`);
   `E b ∈ P`; `Lg u ∈ A` and integer combinations.
6. **Real-only conditions are hypotheses of the meaning and certified facts about `ℝ`.** C9 assumes
   them. KC4 proves their real readings (`Cond.RealHolds`), as a corollary of KC8. S7 will connect
   the two (F1).
7. **The precision schedule is a constant of the run** (`precs = [24, 64, 160]`, absolute bits), not
   a witness, so no input chooses it. The neighbourhood's radius `2^{−p}` follows it.
8. **Non-vacuity needs a check (`famOK`), and the run refuses without it.** ADR 0008's non-vacuity
   (`towerModel`) used regularity to get `ofFamilies`'s injectivity. Without regularity, `famOK`
   checks it: `θ` ℚ-independent; the non-constant steps' `w` ℚ-independent; constant `log` steps
   with rational, multiplicatively ℚ-independent arguments. It is conservative: `log(1 + log 2)`
   is refused (a completeness loss).
9. **The answer is `integral` or a refusal**, as ADR 0018 v2 (no report exit). A refusal at the
   precision check is the Richardson case: an `x`-free condition that the run could neither refute
   by an identity (the walk decides formal zeros exactly) nor certify numerically. Within `famOK`'s
   class, a true zero there would be an unexpected identity among `log`s of rationals and `e^q`s,
   which Schanuel's conjecture excludes (*our reading*; Richardson 1992 p.114, Richardson–Fitch
   1994 Thm 3 p.289; read in the spike). No statement uses Schanuel.

10. **The sample-point check (v2; reviews M-1, M-2).** The certificate supplies a rational `x₀`, a
    witness (rule 9c: any `x₀` that passes is fine). The run evaluates every condition of `e` and
    of `G`, whatever its class, with `x ↦ nearI x₀ p`, and refuses unless all are certified at one
    precision of the schedule. A certified condition holds for every real `r` in the
    neighbourhood (`evalIAt_mem`, `nearI_mem`, `checkRealAt_sound`), with no continuity argument.
    So the answer's hypotheses are jointly satisfiable on a real interval (KC8), and after S7 the
    answer is non-vacuous in the real model. KC6 remains the formal model's non-vacuity. A
    condition that holds only at isolated points is refused. That is a completeness loss with no
    corpus case. (v2.1, re-review N-2: "or only off `ℚ`" is dropped; every condition is `≠ 0` or
    `> 0` of a function continuous on its domain, so where it holds is open and meets `ℚ`.)
    **What "non-vacuous" gives (re-review N-1):** the witness chooses the interval and the branch.
    The claim holds on some interval of radius `≥ 2^{−160}` around the producer's `x₀`, on the
    branch the producer chose (`∫ 1/x = log(−x)` at `x₀ = −3` is about `x < 0`; a radius below
    `2^{−50}` is possible). So answers are recorded as "`e = G′` wherever `G`'s conditions hold,
    including the certified interval around `x₀`", with `x₀` and `p` (decision of the lead; S4).

## Definitions for sign-off (Lean text: Appendix A)

| # | names | what |
|---|---|---|
| I1 | `DI`, `Mem`, `dDown`, `dUp`, `ratI`, `lo?`, `hi?` | dyadic intervals (Mathlib's `Inclusion.Interval Dyadic`), real membership, outward rounding; `ratI` is Mathlib's `rat` (v2, L-3) |
| I2 | `invI` | inverse; unbounded when the enclosure meets `0` |
| I3 | `taylor`, `halvings`, `expPt`, `expI` | `exp` at a rational point (Taylor with halving, squarings rounded outward; the lower bound squared only when positive, v2 L-1), and on an interval |
| I4 | `logBracket`, `logLoPt`, `logHiPt`, `logI` | `log` bounds verified by `exp`; unbounded unless the lower end is positive |
| I5 | `sqrtI` | `√`, verified by exact squaring, with an explicit `0 ≤ u` (v2, L-1; not reachable from `Expr`; F2) |
| I6 | `piI` | `π` from `Real.pi_gt_d20`/`pi_lt_d20` (not reachable from `Expr`; F2) |
| I7 | `realValAt`, `realVal`, `evalIAt`, `evalI`, `nearI` | the real reading of an expression with `x ↦ r` (`Real.log`, `⁻¹` total; `realVal` is `x ↦ 0`, for closed expressions), its evaluator with `x ↦` an interval (`evalI`: `x ↦` unbounded), and the sample point's neighbourhood (v2) |
| I8 | `Expr.Cond.RealHoldsAt`, `Expr.Cond.RealHolds`, `posB`, `negB` | the real reading of a condition at `x = r` (`RealHolds`: closed) |
| I9 | `checkRealAt`, `checkReal` | the condition checker at a precision, with `x ↦` an interval (`checkReal`: `x ↦` unbounded) |
| C1 | `constIdx` | the constant steps (`wⱼ = 0`) |
| C2 | `mult`, `factorOver`, `kvec`, `addL`, `ratRel`, `thetaRel`, `constLogRel`, `intSpan` | the builder's relation search (**untrusted helpers**, not for sign-off; re-checked by the walk) |
| C3 | `visitOrderC`, `decideC`, `buildC` | **untrusted completeness code, not for sign-off** (v2, review M-4): KC1 holds for any successful walk, `visitOne` re-checks every annotation, and the conditions and their classes are functions of `e` and `G` alone, so these bodies decide only answer versus refusal. `visitOrderC` puts the logs of rational constants first, smallest height first, then ADR 0008's `visitOrder` unchanged |
| C4 | `closedB`, `logLin?`, `logLinNZ`, `nzB`, `inPB`, `inAB`, `condArg`, `structOK` | structural conditions |
| C5 | `SideClass`, `classify`, `sideConds` | the classes |
| C6 | `expSpan`, `famOK` | the formal model's precondition |
| C7 | `precs` | the precision schedule |
| C8 | `IntResultC`, `integrateC` | the answer and the run (v2: the sample point `x₀`, `hsample`) |
| C9 | `IntResultC.Holds` | the meaning |

**Sanity tests** (CLAUDE.md "When proposing a definition"), in Appendix B: constant steps have
derivative 0 and are not `x` (the run on `log 2` with `G = x·log 2` answers `integral`, with `G = x`
refuses); the meaning is not the zero derivation's (`X′ = 1` in every statement); `structOK` is not
vacuous (it accepts `log 3 ≠ 0`, `1 + e ≠ 0`, rejects `1 + log 2 ≠ 0`, `e⁰ − 1 ≠ 0`, `log 2 − log 2 ≠
0`); `checkReal` is not vacuous (it certifies `1 + log 2 ≠ 0` and refuses the true zeros
`log 4 − 2·log 2`, `log e − 1`, `e − e`); `checkRealAt` is not vacuous (`log x` certified near `2`,
refused near `0`; `x ≠ 0` certified near `−1`, refused near `0`); `nearI 2 24` contains
`[2 − 2⁻²⁴, 2 + 2⁻²⁴]`.

## Statements for sign-off (Appendix A; all `sorry` in the draft)

| # | name | statement (informal) | plan |
|---|---|---|---|
| I-a | `ratI_mem` | `q ∈ ratI q prec` | **proved** (v2): Mathlib's `ratCast_mem` |
| I-b | `invI_mem` | `x ∈ I → x⁻¹ ∈ invI I` | sign cases; `inv_le_inv₀`; rounding as I-a |
| I-c | `expI_mem` | `x ∈ I → exp x ∈ expI I` | `Real.exp_bound` on `|z| ≤ 1/2`; `exp(y) = exp(y/2ᵏ)^{2ᵏ}` by induction with outward rounding (the lower bound squared only under the explicit `0 < l`); monotonicity |
| I-d | `logI_mem` | `x ∈ I → log x ∈ logI I` | from I-c: `exp l ≤ expPt(l).2 ≤ a ≤ x` gives `l ≤ log x`; symmetric upper; `Real.log_le_log` |
| I-e | `sqrtI_mem` | `x ∈ I → √x ∈ sqrtI I` | `Real.le_sqrt` (with the explicit `0 ≤ u`), `Real.sqrt_le_sqrt` with the squaring checks |
| I-f | `piI_mem` | `π ∈ piI prec` | `Real.pi_gt_d20`, `Real.pi_lt_d20`, rounding |
| I-g | `evalIAt_mem` | `r ∈ X → realValAt r e ∈ evalIAt prec X e`, for **every** `e` | induction; Mathlib's `Interval.add_mem`, `neg_mem`, `mul_mem`, `pow_mem` (via `Dyadic.toRealOrderEmbedding`), I-a–I-d |
| I-g′ | `evalI_mem` | `realVal e ∈ evalI prec e` | I-g with `X = univ` |
| I-g″ | `nearI_mem` | `|r − x₀| ≤ 2^{−prec} → r ∈ nearI x₀ prec` | rounding as I-a |
| I-h | `checkRealAt_sound` | `r ∈ X → checkRealAt prec X c → c.RealHoldsAt r` | I-g |
| I-h′ | `checkReal_sound` | `checkReal prec c → c.RealHolds` | I-h with `X = univ` |
| KC1 | `walkC_sound` | a successful walk gives, where `e` is defined (char 0, `X′ = 1`), a `D`-closed subring `A` of the top level and `ψ : A →+* L` with `ψ ∘ D = ′ ∘ ψ`, every value to its subterm | levelwise localization (below) |
| KC2 | `structOK_sound` | a structural condition holds wherever its argument is defined (char 0) | cases; `E_mem`, `P_ne_zero`, `neg_one_not_mem_P`, `Lg_E`, `E_add`, `E_zero`, `Lg_mem` |
| KC3 | `integrateC_sound` | where `e` is defined (char 0, `X′ = 1`), the answer holds | `G` defined (fromE, KC2 by induction on subterms, hypotheses), then KC1 on `e + G` |
| KC4 | `integrateC_real` | `integral` ⇒ every real-only condition's real reading holds | KC8 at `r = x₀`; a closed condition's reading does not depend on `r` |
| KC5 | `integrateC_build` | a body equation only (v2, M-4: **not a sign-off item**): the run's certificate is `buildC`'s | unfold |
| KC6 | `integrateC_nonvacuous` | `integral` ⇒ a structure where `e` and `G` are defined (all side conditions hold there) | `ofFamilies` with `famOK` |
| KC7 | `buildC_rep_order` | a body equation only (v2, M-4: **not a sign-off item**): the visits are `visitOrderC e` | as `build_rep_order` |
| KC8 | `integrateC_sample` | `integral` (at precision `p`, sample point `x₀`) ⇒ every condition of `e` and `G` holds in the real reading at every `r` with `|r − x₀| ≤ 2^{−p}` (v2, M-1/M-2) | I-g″, I-h |

**KC1's construction** (the new mathematics; *our reading*, to be checked by the review):
- `A₀ = ℚ[x]` localized at the polynomials `p` with `p(X) ≠ 0` in `L`; `ψ₀` evaluates at `X`.
- `Aⱼ₊₁ ⊆ Lvl (j+1) ≅ RatFunc (Lvl j)` (`Frac.toRF`): fractions `p/q` with `p, q ∈ Aⱼ[t]` and
  `ψⱼ(q)(gⱼ) ≠ 0`, where `gⱼ = E(b.eval)` for an `exp` step from subterm `exp b`, `Lg(u.eval)` for a
  `log` step from `log u`. `ψⱼ₊₁(p/q) = ψ(p)(gⱼ)/ψ(q)(gⱼ)` is well defined because `Aⱼ[t]` is a
  polynomial ring (free), whatever `gⱼ` is.
- Walk values lie in `A`: an `inv` or negative `zpow` divides by a value whose subterm is nonzero
  (definedness); a `log` step's `D t = Du/u` divides by `u`, nonzero since `u ∈ P`.
- `ψ ∘ D = ′ ∘ ψ`: on `x` (`X′ = 1`); on a generator, `deriv_E` / `deriv_Lg` (a constant step:
  `(Lg κ)′ = κ′/κ = 0`); then Leibniz and the quotient rule, since `ψ` of a denominator is a unit.
- Values map to subterms: by induction over the walk, as ADR 0008's `walk_rep`, with `ψ` for `φ`.
  `rw` steps use `E_add`, `Lg_mul` on `P`-elements (definedness), never injectivity.

## Corpus reach (through `integrateC` in Lean; checklist item 9)

`integrateC e G x₀` was run in Lean (`#eval`, interpreted) on each entry. `e` is the corpus's own
JSON tree (`corpus/explog_excluded.json`). `G` is Rubi's antiderivative put through
`make_expcorpus.py`'s `sugar_tree`. Both go through the library's `desugar`, and a parse error
stops the run (v2, N-1). `x₀` is the producer's untrusted guess: the first of `2, 3, 5/2, …` where
both trees read finitely as floats. It was `2` for every entry.

**v2.1: correctness runs** (re-run for v2.1, whose runner prints the answer's statement, re-review N-1). Per rule 12 they take no gate lock, and they ran at `nice 19`, four at a
time, with a 900 s limit (`~/scratch/adr26/v2runs/run1.sh`, summary in `v2runs/summary.txt`; v2's runs kept in `v2runs-v2/`). The
times cover the whole file (import, draft, run), interpreted on a shared machine, and are not
measurements. v2's runs and v1's runs (one per lock hold) gave the same answers (`~/scratch/adr26/final/`).

| entry | integrand | answer (v2.1) | side conditions (realOnly / structural / openC / fromE) | time, peak memory |
|---|---|---|---|---|
| R-exp-1233 | `3^{x²+1}·x` | **integral** (24 bits, `x₀ = 2`) | 0 / 1 / 0 / 2 | 5.7 s, 3.34 GB |
| R-exp-1235 | `2^{1/x}/x²` | **integral** (24, 2) | 0 / 1 / 0 / 3 | 6.1 s, 3.50 GB |
| R-exp-1236 | `2ˣ + 2⁻ˣ` | **integral** (24, 2) | 0 / 2 / 0 / 2 | 10.7 s, 3.51 GB |
| R-exp-843 | `1/(2 + 3⁻ˣ + 3ˣ)` | **integral** (24, 2) | 0 / 1 / 0 / 2 | 11.8 s, 3.51 GB |
| R-exp-1214 | `(1 + 4ˣ)/(1 + 2ˣ)` | **integral** (24, 2) | 0 / 1 / 1 / 2 | 228.9 s, 3.34 GB |
| R-exp-1215 | `(1 + 4ˣ)/(1 + 2⁻ˣ)` | **integral** (24, 2) | 0 / 1 / 3 / 1 | 254.8 s, 3.34 GB |
| R-log-475 | `2^{log x}` | **integral** (24, 2; real-only `1 + log 2 ≠ 0`, open `x ∈ P`) | 1 / 0 / 1 / 2 | 327.0 s, 3.51 GB |
| R-log-485 | `2^{log(7x − 8)}` | **integral** (24, 2; real-only `7·log 2 + 7 ≠ 0`, open `7x − 8 ∈ P`) | 1 / 0 / 1 / 2 | 334.5 s, 3.52 GB |
| R-exp-1234 | `2^{√x}/√x` | refused: a report on `e + G` (`√x = exp(½ log x)`, rescaling) | 0 / 1 / 1 / 3 | 143.2 s, 3.51 GB |
| R-exp-1063 | `eˣ − x^e` | **over 900 s** (v1: also over 3600 s in a run outside the lock). *Compiled (2026-11-17): **integral** (24, 2), 0 / 1 / 1 / 3, 42.9 min* | — | — |
| R-exp-1239 | `10^{√x}/√x` | **over 900 s** (expected a refusal, like R-exp-1234). *Compiled (2026-11-17): over 3 h* | — | — |

- **Reach: 8 `integral` of 11, the same as v2 and v1.** The sample-point check refuses none of them: every
  condition of `e` and `G` is certified at 24 bits near `x₀ = 2`. The spike predicted 9 (all but
  the two `√x` entries). The difference is R-exp-1063, which is undetermined rather than refused.
  Its time goes to ADR 0008's `decide` (`spanQ`): in a profiled run, one step at level 4 took 41 s,
  and the next had not finished 13 minutes later, when the run stopped. A compiled runner (S4) is
  the remedy; ADR 0008's own compiled builder takes at most 21.6 s on the exp/log corpus.
- **What each `integral` line says** (re-review N-1): the runner prints, e.g., `R-exp-1233: integral: e = G′ wherever G's conditions hold, including the certified interval around x₀ = 2 (radius 2^-24, prec 24)`.
- **The runner fails closed** (N-1): `N1-control.lean`, the same prelude on an unknown function,
  stops with `parse error: unsupported function nosuchfn` and exit 1.
- **No expected answer changes** (rule 14). These entries have no recorded answer (they were
  reports), and `integrateC` is a new entry point; no existing file is edited.
- **Not reached:** the 5 rational integrands with `π` (`hyp_results.json`: no `π` leaf in `Expr`,
  F2), and Rubi's `2^Log[x]/x` (not a corpus entry).
- **Path tests:** R-log-475 is the end-to-end example of the real-only exit (checklist item 5), and
  R-exp-1236 of the structural one.
- These are runs of a draft whose statements are `sorry`: the answers are the run's, and their
  meaning is KC3's (and KC8's) once proved.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines (est.) | timebox cap |
|---|---|---|---|
| S1 | `Risch/Interval/`: I1–I9 and I-a–I-h″ proved; `Test/IntervalChecks.lean` (Appendix B's part I) | 800–1,300 | 4 days |
| **S2-0** | **a one-level spike on KC1** (v2; review §1), before S2's cap is committed: one `log` step and one `exp` step over `ℚ(x)`, `A₁ ⊆ RatFunc (Lvl 0)` the fractions with `ψ`-nonzero denominators, `ψ₁` well defined, `D`-closed, compatible with the derivations, in scratch. **Its scope must include KC1's new parts** (v2.1, re-review N-3): the partial `ψ` on fractions with `ψ`-nonzero denominators; **a constant step** (`t′ = 0`, `ψ(t) = Lg 2` with nothing assumed about `Lg 2`); and **a rewrite step** (the exactness of a `rw` step: `E_add`, `Lg_mul` on `P`-elements). Two non-constant steps without a rewrite do not test these, and T6's projection must cover them. Its report gives the line count and the obstacles, and sets S2's cap (or triggers T2) | 200–400 (scratch) | 1 day |
| S2 | `Risch/Const/Spec.lean`: KC1 (the levelwise specialization) | 900–1,600 | 5 days (confirmed or revised after S2-0) |
| S3 | `Risch/Const/`: C1–C9 as library files; KC2–KC8 proved (KC2 as one lemma per rule, the v1.1 decision 2); `Test/ConstChecks.lean` | 700–1,300 | 3 days |
| S4 | the producer (`scripts/const_frontend.py`), the corpus record (`corpus/CONST_RESULTS.md`) through the run, README, lemma map. The record and the README state each answer as "`e = G′` wherever `G`'s conditions hold, including the certified interval around `x₀`", with `x₀` and `p` printed (re-review N-1; the runner prints them) | 200–500 | 2 days |

Total 2,600–4,700 library lines (S2-0's scratch lines not counted), caps summing to 15 working
days. Estimates are judgements, not
measurements; the risk is concentrated in S2.

**Stop triggers** (stop and report to the lead):
- **T1** (S1): `evalIAt_mem` needs a hypothesis (a total operation that cannot be bounded soundly).
- **T2** (S2-0, S2): KC1 needs a hypothesis beyond `e.Defined`, `X′ = 1` and characteristic 0 (e.g.
  regularity or transcendence), or exceeds 2,000 lines.
- **T6** (S2-0): the one-level spike takes more than its day, or projects S2 beyond 5 days. Stop
  and report with the spike's numbers before starting S2.
- **T3** (S3): a structural rule of `structOK` turns out false in some `ExpLog` (the rule is then
  removed and its conditions become real-only; a change of definition).
- **T4** (any): an answer of an existing entry point changes (none should: no file is edited).
- **T5** (S4): the corpus record differs from this ADR's measurement.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `e` | `integrateC` | problem data | `e + G`, subterms, positions; `e.conditions` (the `fromE` test) |
| `G` | `integrateC` | **witness** (the antiderivative) | its values in the computed tower; the identity; **its conditions and their classes** (`sideConds`, `classify`) |
| the sample point `x₀` (v2) | `integrateC` | **witness** (any `x₀` that passes is fine) | the neighbourhood `nearI x₀ p`; every condition of `e` and `G` evaluated on it |
| the builder's annotations (`gen`/`rw`) | `buildC` → `walk` | witness (internal and untrusted: v2, M-4) | every value, step, rewrite identity (re-decided by `visitOne`), `famOK` |
| the precision | — | **not an input**: the constant schedule `precs` | the enclosures and the neighbourhood's radius |
| a builder report on `e + G` | `buildC` | not an output: the run refuses (as ADR 0018 v2: a report can be caused by `G`) | — |
| `S`, `X`, `L` | the meaning | universally quantified | — |

**Cited sub-problems.** The side conditions are cited by the answer, and they are `G`'s conditions,
so the witness chooses them (accepted by the lead: v1.1, decision 1). They are not sub-problems of
`e`. Each is a hypothesis under which the claim `e = G′` holds, and a forged `G` can only make the
claim weaker (more hypotheses), never false. A `G` whose conditions fail in every exp/log structure
would make the claim vacuous; KC6 excludes that (the formal model). **A `G` whose conditions fail
in `ℝ`** (v1's gap: reviews M-1, M-2) is excluded by KC8. Every condition of `e` and `G` is certified
on a real interval around the witness `x₀`, whatever its class, so the classes, which are
syntactic, cannot hide a condition from the check.

**Rule 9c as amended on `main` (lead, 2026-11-16; checked for v2.1).** *Dependence on checked
answers:* `integrateC` receives no oracle answers; the only choice it receives is the witness `x₀`
(and `G`), and KC8 states it (`x₀` and `p` are in the statement, and decision 10 says what the
choice can do: re-review N-1). *Invariance of completeness statements:* ADR 0026 states no
completeness, totality or `unknown`-iff claim (refusals claim nothing), so neither form (a) nor
(a′) is needed.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| characteristic `p`; the zero derivation | out (`[CharZero L]`; `X′ = 1` in KC1, KC3), as ADR 0008 | — |
| the zero integrand, `G = 0` | `integral` | guard |
| a constant integrand (`log 2`) | `integral` with `G = x·log 2`; refused with `G = x` | two guards |
| a constant that is a relation (`e^{log 2} − 2`) | formally `0`: `integral` with `G = 0` | guard |
| repeated factors among constants (`log 4`, `log 2`) | `visitOrderC` visits `log 2` first in either written order: `log 4 = 2·log 2`, and `G` dividing by `2·log 2 − log 4` is caught as a formal zero | two guards (one per written order) and a `visitOrderC` guard |
| rationally dependent constant steps (`log 4`, `log 8`, no `log 2`) | refused by `famOK` (`8 = 4^{3/2}`: no integer rewrite) | guard (`famOK` v0 tested integer relations only and accepted such a pair; the guard of the previous row, before `visitOrderC`, found it) |
| `log(−1)` (a root of unity) | refused (`famOK`) | guard |
| the log of a non-rational constant (`log(1 + log 2)`) | refused (`famOK`, conservative) | guard |
| two constant `exp` steps (`e^{1/3}`, `e^{1/2}`) | refused (`famOK`: rational `θ` are dependent) | guard; honest control `e^{1/2}`, `e¹` (a rewrite): `integral` |
| **degenerate witness: `G` divides by a formal zero** | refused (builder `undefined` report) | guard |
| **degenerate witness: a real-only condition that is a near-zero** (`|e − q| < 10⁻⁶⁰`) | refused at every precision | guard; honest control (`|e − q| ≈ 2·10⁻¹⁶`): `integral` at 64 bits |
| a wrong `G` | refused (identity) | guards |
| structures where the axioms leave a constant free (`Lg 2 = 1`, `Lg 2 = −1`) | KC3 holds in all of them (the point of KC1); `1 + log 2 ≠ 0` is not structural | `structOK` guards; KC3's statement quantifies over every `ExpLog`. A Lean model with `Lg 2 = −1` (the `negTwo` construction) is planned for S3's tests |
| true zeros in the interval checker (`log 4 − 2 log 2`, `log e − 1`, `e − e`, `2⁻¹ − 1/2`) | never certified | guards |
| an enclosure meeting `0` under `⁻¹` | unbounded, not inverted | guard |
| absolute precision (`e⁻³⁰` at 24 bits) | not certified at 24, certified at 64 | guard |
| `x` in a condition | never certified by the closed checker | guard |
| **v2, degenerate sample points:** `x₀` on `log`'s boundary (`0`), outside its domain (`−1`), at a pole of `e` (`1/(x − 2)` at `2`) | refused | guards |
| **v2, a tight sample point:** `log(x − 2)` at `x₀ = 2 + 2⁻³⁰` (certified only at 64 bits) and at `2 + 2⁻²⁰⁰` (inside every neighbourhood of the schedule) | `integral`; refused | guards |
| **v2, degenerate witness: a false condition hidden as open** (`0·x` around `log(−2)`, review M-1) | refused at `x₀ = 2, ½, −3` | guards (`forgeM1`); honest neighbour `G = x`: `integral` |
| **v2, degenerate witness: a condition false at every real `x`** (`log(−1 − x²)`, review M-2) | refused at `x₀ = 2, −5` | guards (`negSq`); honest `∫ 1/x = log x`: `integral` at `x₀ = 2, ⅓` |
| **v2: `e`'s own conditions** (`e = 1 + 0·log(−x)`, `G = x`) | refused at `x₀ = 2`, `integral` at `x₀ = −3` | guards |
| **outside the call-site shape**: KC3 and KC8 for any `G` and any `x₀`; `evalIAt_mem` for any `e` and any `X` | the generality holds (no hypothesis on `G` or `x₀`; `evalIAt` returns `univ` where it cannot bound) | the forgeries above |

### 3. Honest-input controls

| exit | honest input not rejected |
|---|---|
| the identity fails | `2ˣ` with `G = 2ˣ/log 2`; the corpus entries |
| a report on `e + G` | the corpus entries build with no report; `log(2x) − log 2`, `e^{x+1}` (remainders) |
| `famOK` | `e^{1/2} + e¹`; every corpus entry that answers |
| a condition not certified at the sample point (v2) | `1 + log 2` (24 bits); `e − 2.718281828459045` (64 bits); `∫ 1/x = log x` at `2` and `⅓`; `1/(x − 2)` at `3`; `log(x − 2)` at `2 + 2⁻³⁰` (64 bits); every corpus entry that answers |
| `checkReal` false | `logArg 3`, `1 + log 2`, `2⁻¹ − 1/3` |
| `checkRealAt` false (v2) | `log x` near `2`, `x ≠ 0` near `−1` |
| `structOK` false | `log 3`, `log 2 ± log 3`, `1 + e`, `e − 1`, `1/log 2`, `(log 2)⁻³`, `1/(1 + log 2)` and `(1 + log 2)⁻²` (v2, N-2), `E x ∈ P`, `2 log 2 − log 3 ∈ A` |

### 4. No unstated signatures

Every definition for sign-off has a statement: I1–I9 (I-a–I-h′); C4 (KC2); C5 (through KC3, KC4);
C6 (KC6); C8–C9 (KC3, KC4, KC6, KC8); the walk (KC1). C2's helpers and (v2) C3's bodies are
untrusted (their output is re-checked by `visitOne`, and nothing the answer states depends on
them). KC5 and KC7 are body equations of C3, not sign-off items.

### 5. Path coverage

`integrateC`'s exits: `integral`; refused (a builder report, a builder failure, a walk error, a
missing value, the identity, `famOK`, the sample-point check at no precision). Each is reached by a guard except a builder
failure and a walk error after a successful build, which ADR 0008's totality excludes for its
builder (`integrateExpr_ne_failed`) and which here are refusals claiming nothing.

**End-to-end path tests** (Lean, the producer's `G`, measured above): R-log-475 (`∫ 2^{log x}`)
flows through the builder (`log x`, the constant step `log 2`, `exp(log x·log 2)`, the rewrite of
`x^{1+log 2}` with a constant remainder), the walk, the identity, `famOK`, and the sample-point check
at `x₀ = 2` of all its conditions, among them the real-only `1 + log 2 ≠ 0` and the open
`x ∈ P`. R-exp-1236 (`∫ 2ˣ + 2⁻ˣ`) flows through structural conditions only.

The README has no claim about constants beyond "reported, never answered wrongly" (S4 updates it,
checked against KC3, KC4, KC8 and the record, and states answers as "`e = G′` wherever `G`'s
conditions hold, including the certified interval around `x₀`", with `x₀` and `p`: re-review N-1).

### 6. Stand-ins

The path tests and the corpus measurement use the producer's `G`s (Rubi's antiderivatives through
`sugar_tree`), not hand-written ones. Appendix B's small tests use hand-written expressions, which
is their purpose. The proofs are `sorry` (the draft).

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a constant step read through a field embedding | statements vacuous where `Lg 2` is algebraic (the spike's design) | `walkC_sound` |
| a denominator of a walked value vanishing in `S` | `ψ` undefined; a false identity | `walkC_sound` |
| a constant step whose image is not constant | `ψ ∘ D ≠ ′ ∘ ψ` | `walkC_sound` |
| a structural rule false in some structure (e.g. `1 + log 2 ≠ 0`) | a hypothesis silently dropped | `structOK_sound` |
| a class mis-assigned (a real-only or open condition classed `fromE`) | a hypothesis silently dropped | `integrateC_sound` |
| a real-only condition false in `ℝ` | a claim vacuous in the real model | `integrateC_real`, `integrateC_sample`, `checkRealAt_sound` |
| a condition false in `ℝ` classed `openC` (unchecked in v1: reviews M-1, M-2, L-2) | a claim vacuous in the real model, by a witness's choice | `integrateC_sample`, `checkRealAt_sound`, `nearI_mem` |
| no realization exists (checklist item 10): no structure, or no real `x`, where all of `G`'s conditions hold | a claim true for want of models | `integrateC_nonvacuous`, `integrateC_sample` |
| an interval operation unsound (inverse across `0`, negative powers, rounding, the Taylor remainder, `log` candidates, squaring a non-positive lower bound) | a false certificate | `invI_mem`, `expI_mem`, `logI_mem`, `evalIAt_mem` |
| `√` or `π` enclosures wrong (F2) | false certificates later | `sqrtI_mem`, `piI_mem` |
| the identity skipped or reversed | `integral` for a wrong `G` | `integrateC_sound` |
| `integral`'s meaning vacuous | a claim true for want of models | `integrateC_nonvacuous` |
| a builder report on `e + G` caused by `G` | an answer about a sub-problem `G` chose | `integrateC_sound` (refusals claim nothing) |
| the precision chosen by an input | a cherry-picked certificate | `checkRealAt_sound`, `checkReal_sound`, `integrateC_real` (each holds at every precision; `precs` is a constant) |

`python3 scripts/check_failure_sites.py ~/scratch/adr26/adr-main.md --section "7. Failure-site table" --draft ~/scratch/adr26/lean/Draft.lean` (v2.1; on this text before assembly; the rows are unchanged by assembly):

```
ok   row a constant step read through a field embedding: walkC_sound
ok   row a denominator of a walked value vanishing in `S`: walkC_sound
ok   row a constant step whose image is not constant: walkC_sound
ok   row a structural rule false in some structure (e.g. `1 + log 2 ≠ 0`): structOK_sound
ok   row a class mis-assigned (a real-only or open condition classed `fromE`): integrateC_sound
ok   row a real-only condition false in `ℝ`: integrateC_real, integrateC_sample, checkRealAt_sound
ok   row a condition false in `ℝ` classed `openC` (unchecked in v1: reviews M-1, M-2, L-2): integrateC_sample, checkRealAt_sound, nearI_mem
ok   row no realization exists (checklist item 10): no structure, or no real `x`, where all of `G`'s conditions hold: integrateC_nonvacuous, integrateC_sample
ok   row an interval operation unsound (inverse across `0`, negative powers, rounding, the Taylor remainder, `log` candidates, squaring a non-positive lower bound): invI_mem, expI_mem, logI_mem, evalIAt_mem
ok   row `√` or `π` enclosures wrong (F2): sqrtI_mem, piI_mem
ok   row the identity skipped or reversed: integrateC_sound
ok   row `integral`'s meaning vacuous: integrateC_nonvacuous
ok   row a builder report on `e + G` caused by `G`: integrateC_sound
ok   row the precision chosen by an input: checkRealAt_sound, checkReal_sound, integrateC_real, precs
failure-site check passed (14 rows, draft /home/claude/scratch/adr26/lean/Draft.lean)
exit=0
```

Negative control: in a copy, the "no realization exists" row's cell `integrateC_nonvacuous`, `integrateC_sample` replaced by `integrateC_nonvacuous_zz` (undeclared):

```
FAIL row no realization exists (checklist item 10): no structure, or no real `x`, where all of `G`'s conditions hold: names no theorem/lemma of the draft; undeclared: integrateC_nonvacuous_zz
exit=1
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr26/mutants.json` (spec: Appendix C; draft and tests as Appendices A and B; proved helper `ratI_mem`, `sorry`'d by the harness; v2.1).

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 42 caught, 3 equivalent, 2 required by a statement, 0 unexplained survivors []
exit=0
```

| mutant | what | `#guard` failures | result | controls |
|---|---|---|---|---|
| M1 | nzB: E b − 1 structural for any b | 2 | caught | KC2 (`structOK_sound`: `e⁰ − 1 ≠ 0` is false) |
| M2 | nzB: no E b + 1 rule | 1 | caught | completeness of C4 (R-exp-1063's `1 + e`) |
| M3 | logLinNZ: ≠ 0 for ≠ 1 | 4 | caught | KC2 |
| M4 | logLinNZ: no common denominator | 1 | caught | KC2 |
| M5 | inAB: any rational multiple | 1 | caught | KC2 |
| M6 | inAB: every rational in A | 1 | caught | KC2 |
| M7 | inPB: positive rationals in P | 1 | caught | KC2 |
| M8 | nzB: any rational nonzero | 2 | caught | KC2 |
| M9 | classify: no fromE class | 4 | caught | C5 (classes; KC3's hypotheses) |
| M10 | classify: open conditions read as real-only | 4 | caught | C5 (classes; the meaning) |
| M11 | checkRealAt: nonzero always certified | 9 | caught | I-h, KC8 |
| M12 | posB: 0 ≤ a for 0 < a | 3 | caught | I-h, KC8 |
| M13 | invI: inverts an enclosure containing 0 | 1 | caught | I-b, I-g |
| M14 | evalIAt: negative zpow without the inverse | 1 | caught | I-g |
| M15 | sideConds: e's conditions for G's | 4 | caught | C5, KC3 (`G`'s conditions) |
| M16 | famOK: no θ independence | 1 | caught | KC6 |
| M17 | famOK: rational logs not checked for dependence | 2 | caught | KC6 |
| M18 | famOK: non-rational constant logs allowed | 1 | caught | KC6 |
| M19 | decideC: a constant log is always a new step | 3 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M20 | decideC: a constant exp is always a new step | 3 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M21 | decideC: no exp remainder | 1 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M22 | decideC: no log remainder | 1 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M23 | checkRealAt: logArg needs only nonzero | 10 | caught | I-h (`log` argument positive, not just nonzero) |
| M24 | precs: one coarse precision | 2 | caught | C7 (completeness: 64-bit certificates) |
| M25 | expPt: Taylor remainder dropped (upper) | 0 | survives: **required** by `expI_mem` | I-c (`required`) |
| M26 | logLoPt: lower bound read from exp's lower bound | 2 | caught | I-d (re-review guard; the grid) |
| M27 | checkRealAt: expArg refused | 9 | caught | I-h (completeness) |
| M28 | buildC: ADR 0008's visitOrder (no constant logs first) | 3 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M29 | visitOrderC: tallest constant log first | 4 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| M30 | visitOrderC: no exp reordering | 1 | caught | completeness only (C3 untrusted, M-4: answer vs refusal) |
| R1 | logHiPt: upper bound read from exp's upper bound | 3 | caught | I-d (re-review guards; the grid) |
| R2 | expPt: squaring rounds the lower bound up | 5 | caught | I-c, I-h, KC8 (re-review guards, run level; the grid) |
| R3 | invI: rounds inward | 1 | caught | I-b (review probe guard) |
| R4 | sqrtI: upper bound not verified | 0 | survives: **equivalent** | invariant (re-review L-1; spec) |
| R5 | piI: upper bound below pi | 1 | caught | I-f (review probe guard) |
| R7 | famOK: no independence of the non-constant w | 0 | survives: **required** by `integrateC_nonvacuous` | KC6 (`required`) |
| R10 | halvings: |z| up to 2 | 3 | caught | I-c (re-review guards; the grid) |
| R11 | expI: lower bound 1 when unbounded below | 1 | caught | I-c (review probe guard) |
| R13 | dUp: no step (rounds down) | 6 | caught | I-a, I-c (review probe guard) |
| V1 | integrateC: only the real-only conditions checked at the sample point (v1) | 12 | caught (1 other error: `integrateC`'s `hsample` proof) | KC8 (M-1: the `0·x` forgery) |
| V2 | integrateC: e's own conditions not checked | 1 | caught (1 other error: `integrateC`'s `hsample` proof) | KC8 (M-2: `e`'s conditions) |
| V3 | nearI: the point only (no neighbourhood) | 1 | caught | I-g″, KC8 (tight points) |
| V4 | evalIAt: x read as unbounded (X ignored) | 10 | caught | I-g, KC8 |
| V5 | expPt: no positivity check before squaring (L-1) | 0 | survives: **equivalent** | invariant (re-review L-1; spec) |
| V6 | sqrtI: no 0 ≤ u check (L-1) | 0 | survives: **equivalent** | invariant (re-review L-1; spec) |
| V7 | nzB: inverse needs a structural argument (v1; N-2) | 1 | caught | C4 completeness (N-2: `inv` defined ⟹ nonzero) |
| V8 | nearI: radius 1 (a neighbourhood wider than the schedule's) | 4 | caught | I-g″, KC8 (tight points) |

**42 of 47 caught; 2 required by a statement, 3 equivalent, 0 unexplained; exit 0.** V1 and V2 also
break `integrateC`'s proof of `hsample` (one non-`#guard` error each); the harness counts only
`#guard` failures, and both are caught by guards.

**v2.1 (the re-review's M-1 and L-1).**
- **R1, R2, R10 and M26 are caught** (v2 listed them as `required`, with reasons the re-review
  refuted by machine-checked guards). They are caught by the re-review's nine guards and, on its
  own, by the systematic grid guard (the `gridonly.json` run under "Commands run"). R2 is the
  serious one: under it `integrateC` answered `integral` for `x + 0·log(x·K)`, `K ≈ −5·10⁻⁶`.
- **The two required mutants:**

  | mutant | change | required by | reason |
  |---|---|---|---|
  | M25 | `expPt`'s upper bound without the Taylor remainder | `expI_mem` (I-c) | `expI_mem`'s proof needs `exp z ≤ s + r` before the outward rounding. **Not found by a grid search** (the re-review's, about 18,000 points × 12 precisions, and the grid guard's); not shown invisible |
  | R7 | `famOK` without independence of the non-constant `w` | `integrateC_nonvacuous` (KC6) | `buildC` never produces two dependent non-constant steps (`exp(2x)` and `log(x²)` become rewrites, `exp(x/2)` after `exp x` a rescaling refusal), so only a hand-built state reaches the check |

- **The three equivalent mutants** (re-review L-1): V5 (`expPt` without `0 < lh.1`), V6 (`sqrtI`
  without `0 ≤ u`) and R4 (`sqrtI` without `b ≤ u²`) change no output on any input, by the
  invariants in the spec. The checks stay in the definitions because they make the soundness proofs
  local (v1's review L-1).
- Each required mutant is a debt (harness rule 7): at S1 (M25) and S3 (R7), remove the conjunct,
  confirm that the named statement no longer proves, and record it.

### 9. Corpus reach

Measured through `integrateC` itself (the section "Corpus reach" above), with the producer's `G`s;
no prototype count is claimed.

### 10. Non-vacuity (added in v2; CLAUDE.md item 10)

`integral`'s meaning quantifies over every exp/log structure (KC3). That a realization exists is
stated twice:
- **KC6 `integrateC_nonvacuous`:** the formal model on the tower's own field, where `e` and `G` are
  defined, so every side condition holds there;
- **KC8 `integrateC_sample` (v2):** in the real reading, every condition of `e` and `G` holds on the
  interval `[x₀ − 2^{−p}, x₀ + 2^{−p}]`.

The failure-site row "no realization exists" cites both. The guards that make the sample-point
check refuse (`forgeM1`, `negSq`, the degenerate sample points) are its machine-checked controls.

### 11. Routing conservativity (CLAUDE.md item 11)

There is no routing change. `integrateC` is a new entry point, no router calls it, and no
signed-off file is edited. So no existing answer, direct or through a producer, can change, and
there is no route to guard. When S4 wires it into a router, that stage carries the item's guard.

### 12. Negative controls are non-vacuous (CLAUDE.md item 12)

Each control fails for a reason tied to what it tests:

| control | what makes it non-vacuous |
|---|---|
| `forgeM1` (M-1) | its honest neighbour `G = x`, with the same `e` and without the `0·log(−2 + 0·x)` term, answers `integral`. The forgery walks, passes the identity and `famOK`, and is refused only by the sample-point check: v1 answered `integral` |
| `negSq` (M-2) | `G = log x` with the same `e` answers `integral`. v1 answered `integral` for the forgery too |
| the degenerate sample points (`0`, `−1`, the pole `2`) | the same `e`, `G` answer `integral` at `2`, `⅓` and `3` |
| the tight sample point `2 + 2⁻²⁰⁰` | the same `e`, `G` answer at `2 + 2⁻³⁰` |
| `e`'s condition at `x₀ = 2` (`log(−x)`) | the same pair answers at `−3`. Mutant V2 (checking only `G`'s conditions) is caught by it |
| the true zeros of the interval checker | each differs from a certified near-zero (`e − 2.718281828459045` at 64 bits) only by being exactly `0` |
| `G` dividing by a formal zero | the same `G` without the zero term answers |
| `famOK`'s refusals | `e^{1/2}`, `e¹` (a rewrite, not two steps) answers |
| the mutation harness's mutants | each caught one is caught by a `#guard` failure, not by an error (harness rule 4) |
| `N1-control.lean` (the runner fails closed) | the same runner on the 11 entries prints answers. The control's only difference is an unknown function name |
| the failure-site negative control | a copy with one cited name made undeclared |
| the grid guard (v2.1) | its references are computed outside the draft (mpmath, 400 bits, re-checked at 600); on its own it catches R1, R2, R10 and M26 (a harness run with tests = the helpers and the grid only); and the `tight` guards show every grid enclosure at precision 24 is finite and narrow, so `okRef` is not passed by unbounded intervals |
| the nine re-review guards (v2.1) | each fails under the mutant it was found for (re-review M-1's harness run; v2.1's harness: R1, R2, R10, M26 caught). The run-level one and its `checkReal` guard have an honest neighbour (guards `K26p`): the constant moved by `1/16` is positive, is certified, and the same `G` shape answers `integral` |

### 13. Implementations of a level's questions (CLAUDE.md item 13, on `main` since 2026-11-16)

Not applicable: `integrateC` implements no level's questions of ADR 0034's specification layer. It
answers `integral` or refuses, never `no`/`.no`, and no producer determines a negative answer. It
makes no completeness, `unknown`-iff or never-`unknown` claim. If a later stage wires constants
into ADR 0034's `Problems` (GAP-6, section "Alignment with ADR 0034"), that stage ADR owes
`ImplSound` (and `ImplDecides` for any completeness claim).

### 14. Statement check in ci.yml (CLAUDE.md item 14, on `main` since 2026-11-16)

No statement check exists yet (the draft is outside `Risch/`). S3, which lands KC2–KC8 in
`Risch/Const/`, adds `Test/Adr26Statements.lean` with its negative-control script to
`fullsuite.sh` and to `ci.yml`'s trust-base self-tests step in the same merge.

## Build log

### S1: the interval layer (2026-11-16; branch `adr26-s1-interval`)

**Files.** `Risch/Interval/Basic.lean` (I1–I6 and I-a–I-f, 478 lines), `Risch/Interval/Eval.lean`
(I7–I9 and I-g–I-h′, 165 lines), `Test/IntervalChecks.lean` (40 `#guard`s), and the two imports in
`Risch.lean`. Library lines: 643, below the estimate of 800–1,300. Time: under one day of the 4-day cap.

**No definition or statement changed.** Checked by script: the draft's definition blocks (lines
30–168 and 169–240 of `~/scratch/adr26/lean/Interval.lean`, the same text as Appendix A) occur
verbatim in `Basic.lean` and `Eval.lean`, and each of the eleven statements' text, from `theorem` to
`:=`, occurs verbatim in the library.

**Stop trigger T1 does not fire:** `evalIAt_mem` is proved with no hypothesis. Every operation
either has a proved enclosure or returns `univ`.

**Proofs, in outline (rule 5: no claim beyond what compiled).**
- I-c: `expPt_spec`. `Real.exp_bound` on `z = y/2ᵏ`, `|z| ≤ 1` (`abs_le_two_pow_halvings`, from
  `Nat.lt_log2_self`), with the remainder on both sides. Then an induction over the squarings
  (`fold_sqStep`), each rounded outward. `sqStep` restates the step of `expPt`, and `expPt_eq` (`rfl`)
  ties the two together.
- I-d: the kept candidates satisfy `(expPt l).2 ≤ a` (lower) and `a ≤ (expPt u).1` (upper), a fold
  invariant (`foldl_inv`). Then `Real.le_log_iff_exp_le` and `Real.log_le_iff_le_exp`.
- I-e: `Real.abs_le_sqrt` and `Real.sqrt_mul_self`, using the explicit checks `l·l ≤ a` and
  `0 ≤ u ∧ b ≤ u·u`. The bisection itself is untrusted.
- I-g: induction on `Expr`, using Mathlib's `add_mem`, `mul_mem`, `neg_mem` and `pow_mem`
  (`Inclusion.IntervalDyadicReal`), and I-a–I-d. A negative `zpow` goes through `invI_mem`.

**M25's debt (harness rule 7), discharged.** In `~/scratch/adr26/s1/M25Basic.lean`:
- M25 is applied to `expPt` (upper bound `dUp s` without `+ r`);
- `expPt_eq`'s restatement and `expPt_spec`'s `h2` are changed to match;
- `h2`'s proof is left without `taylor_snd_cast`.

`lake env lean` then gives exactly one error, at `expPt_spec`'s `h2`:
`linarith failed to find a contradiction` (the goal `exp z ≤ s`). So `expI_mem`, which uses
`expPt_spec`, no longer proves (`~/scratch/adr26/s1/M25.out`).

**Mutation harness on the library (a negative control of the tests).**
- The spec is `~/scratch/adr26/s1/mut/s1mutants.json`:
  - the library as one draft (`Basic.lean` + `Eval.lean`), with the 23 tactic-proved lemmas
    `sorry`'d;
  - `Test/IntervalChecks.lean` as tests;
  - the 21 mutants of the signed-off spec that touch part I.
- R2, V5, R4 and V6 are anchored with one more line of context (`let sq …`, `let u := bis b true`),
  because `sqStep` and `sqrt_hi_ok` repeat their text.
- Command: `python3 scripts/mutate_common.py ~/scratch/adr26/s1/mut/s1mutants.json`.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M11 checkRealAt: nonzero always certified: 8 #guard failures, 0 other errors -> caught
M12 posB: 0 ≤ a for 0 < a: 3 #guard failures, 0 other errors -> caught
M13 invI: inverts an enclosure containing 0: 1 #guard failures, 0 other errors -> caught
M14 evalIAt: negative zpow without the inverse: 1 #guard failures, 0 other errors -> caught
M23 checkRealAt: logArg needs only nonzero: 1 #guard failures, 0 other errors -> caught
M25 expPt: Taylor remainder dropped (upper): 0 #guard failures, 2 other errors -> survives (required by expI_mem: expI_mem's proof needs exp z ≤ s + r (Real.exp_bound's remainder |z|ⁿ(n+1)/(n!·n)) before the outward rounding. Not found by a grid search: the review's (about 18,000 dyadic points × 12 precisions, exact port against mpmath) and the grid guard's (257 points × precisions 0–8, 24); not shown invisible)
M26 logLoPt: lower bound read from exp's lower bound: 2 #guard failures, 0 other errors -> caught
M27 checkRealAt: expArg refused: 1 #guard failures, 0 other errors -> caught
R1 logHiPt: upper bound read from exp's upper bound: 3 #guard failures, 0 other errors -> caught
R3 invI: rounds inward: 1 #guard failures, 0 other errors -> caught
R5 piI: upper bound below pi: 1 #guard failures, 0 other errors -> caught
R10 halvings: |z| up to 2: 3 #guard failures, 0 other errors -> caught
R11 expI: lower bound 1 when unbounded below: 1 #guard failures, 0 other errors -> caught
R13 dUp: no step (rounds down): 6 #guard failures, 0 other errors -> caught
V3 nearI: the point only (no neighbourhood): 1 #guard failures, 0 other errors -> caught
V4 evalIAt: x read as unbounded (X ignored): 2 #guard failures, 0 other errors -> caught
V8 nearI: radius 1 (a neighbourhood wider than the schedule's): 1 #guard failures, 0 other errors -> caught
R2 expPt: squaring rounds the lower bound up: 4 #guard failures, 2 other errors -> caught
R4 sqrtI: upper bound not verified: 0 #guard failures, 0 other errors -> survives (equivalent: invariant: u moves only when m² > b, and B² > b (B = 2^(⌊L/2⌋+1), L ≥ log₂ num + 2), so b ≤ u² always (review v2 L-1). The check stays, as V6's)
V5 expPt: no positivity check before squaring (L-1): 0 #guard failures, 2 other errors -> survives (equivalent: invariant: expPt's lower bound starts at dDown(s − r) > 0 (|z| ≤ 1/2, so s − r > 0) and dDown of a square is ≥ 0, so 0 < lh.1 fails only when lh.1 = 0, where both branches give 0 (review v2 L-1). The check stays: it makes expI_mem's proof local (v1 review L-1))
V6 sqrtI: no 0 ≤ u check (L-1): 0 #guard failures, 0 other errors -> survives (equivalent: invariant: sqrtI's u starts at B > 0 and moves only to dDown of a midpoint of nonnegative ends, so 0 ≤ u always (review v2 L-1). The check stays: it makes sqrtI_mem's proof local (v1 review L-1))
summary: 17 caught, 3 equivalent, 1 required by a statement, 0 unexplained survivors []
exit 0
```

The tests alone, without the run-level guards (S3), catch all 17 non-equivalent mutants other
than M25, among them R1, R2, R10 and M26. M25 is now caught by a proof.

**Axioms** (`#print axioms` on the eleven statements, `~/scratch/adr26/s1/axioms.lean`):

```
'Risch.Interval.ratI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.invI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.expI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.logI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.sqrtI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.piI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.evalIAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.evalI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.nearI_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.checkRealAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Interval.checkReal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Commands run.**
- `lake build`: `Build completed successfully (4587 jobs)`, exit 0.
- `lake env lean Test/IntervalChecks.lean`: no output (all 40 guards pass), 7.3 s.
- `python3 scripts/check_imports.py`: `import check passed (653 files under Risch/, all imported)`.
- `grep -n sorry Risch/Interval/*.lean Test/IntervalChecks.lean`: nothing.

The gate (`gate_merge.sh`) runs at the milestone, and its record is in `notes/ci-runs/`.

### S2: KC1 (2026-11-16; branch `adr26-s2-kc1`)

**Files.**
- `Risch/Const/Ext.lean` (340 lines): KC1's generic step, ported from the S2-0 spike.
  - The partial `ψ` on fractions with `ψ`-nonzero denominators (`ext`, `psiE`), well defined
    through `emb_injective` (whatever `τ` is).
  - It is local (`inv_mem`), closed under the derivation (`deriv_mem`) and compatible with it
    (`psiE_deriv`).
  - `LocalSpec.extend` packages the step at the library's levels (`Frac K₀`,
    `Frac.derivation tp`).
- `Risch/Const/Spec.lean` (352 lines): `walkC_sound` (KC1) by walk induction.
  - The invariant `SpecInv` is ADR 0008's `RepInv`, with a `LocalSpec` (a subring with a local,
    `D`-compatible `ψ`) in place of the embedding.

Library lines: 692, below the estimate of 900–1,600 and T2's limit of 2,000. Time: well under
the 5-day cap.

**No definition or statement changed.** By script: `walkC_sound`'s statement (from `theorem` to
`:= by`) and its docstring occur verbatim in `Spec.lean`. No signed-off definition is created:
`LocalSpec`, `SpecInv`, `ext`, `psiE` and the rest are proof devices that no statement mentions,
as ADR 0008's `RepInv` is.

**Stop trigger T2 does not fire.** The hypotheses used are `e.Defined` (through `defined_iff`, as
`LocalOK` at each node), `X′ = 1` and characteristic 0 (`ratCast_mem`: a denominator's image is
nonzero). There is no regularity and no transcendence.
- **Level 0** is `LocalSpec.extend` over `ℚ`, with `A = ⊤`, `t′ = 1` and `τ = X`.
- **Generator steps:**
  - a `log` step with `τ = Lg(ψ u)` and `t′ = u′·u⁻¹`, where `u⁻¹ ∈ A` by locality, since
    `ψ u ∈ P`;
  - an `exp` step with `τ = E(ψ b)` and `t′ = b′·t`.
  - A constant step is the same case with `u′ = 0`, and nothing is assumed about `Lg κ`.
- **Rewrites:** `ρⱼ⁻¹ ∈ A` by locality (`ψ ρⱼ = E(ψ θⱼ) ∈ P`), then `ExpLog.E_zcomb` and
  `Lg_E`. Injectivity is never used.
- **`inv` and negative `zpow`:** the inverse is in `A` by locality, from definedness.
- **The definitional bridge:** `Tower.D (T.snoc st)` is used as `Frac.derivation tp` under
  `⟨T.D⟩`, `Lvl.up` as `Frac.C`, and `Lvl.t` as `Frac.X`, all definitionally. No casts were
  needed.

**S2-0's projection, checked.** The spike projected that the remaining cost was the walk's
bookkeeping across the changing level index. That was right, and it took less than projected:
`SpecInv.push` reuses `Tower.theta_castSucc` and `Tower.rad_castSucc`, and the level change needed
no transport.

**Commands run.**
- `lake build` (the branch): `Build completed successfully (4571 jobs)`, exit 0.
- `#print axioms`: `walkC_sound` and `LocalSpec.extend` depend on `[propext, Classical.choice,
  Quot.sound]`.
- `grep -n sorry Risch/Const/*.lean`: nothing.
- `python3 scripts/check_imports.py`: `import check passed`.

### S3: C1–C9 and KC2–KC8 (2026-11-17; branch `adr26-s3-const`)

**Files.**
- `Risch/Const/Defs.lean` (387 lines): C1–C9, verbatim.
- `Risch/Const/Sound.lean` (485 lines): KC2, KC3, KC4, KC5, KC7 and KC8.
- `Risch/Const/Model.lean` (597 lines): KC6.
- Tests and checks:
  - `Test/ConstChecks.lean`: 67 guards, 41 s;
  - `Test/Adr26Statements.lean`;
  - `scripts/test_adr26_statements.py`.

Library lines: 1,469 (estimate 700–1,300; over the estimate, inside the 3-day cap). Most of the
excess is KC6: injectivity from `famOK` instead of regularity.

**No definition or statement changed** (by script):
- the part-C block of `~/scratch/adr26/lean/Const.lean` (lines 26–380) occurs verbatim in
  `Defs.lean`;
- each of the eight statements (KC1–KC8) and its docstring occur verbatim in the library;
- all 19 restatements in `Test/Adr26Statements.lean` are the draft's text.

**Stop trigger T3 does not fire.** Every structural rule holds in every exp/log structure in
characteristic 0, one lemma per rule (the v1.1 decision 2):
- `nz_rat`, `nz_exp`, `nz_inv`, and `nzB_sound`'s `mul`, `neg` and `zpow` arms;
- `nz_exp_add_one`, via `neg_one_not_mem_P`;
- `nz_exp_sub_one`: `E q = 1 = E 0` gives `q = 0` by `Lg_E`;
- `nz_logLin`: with `N` the common denominator, `E(N·Σ) = ∏ κ^(N·r)`, a rational, and `≠ 1`;
- `inPB_sound`, and `inAB_sound` (the subgroup laws).

**Proofs, in outline.**
- **KC3:** `conditions_hold`, by strong induction on the size of a condition's argument. A
  structural condition's argument has its own conditions among `G`'s, each on a smaller argument,
  so KC2 applies. Then KC1 on `e + G`.
- **KC4 and KC8:** S1's `nearI_mem` and `checkRealAt_sound`. A closed condition reads the same at
  every point (`realValAt_closed`).
- **KC5 and KC7:** body equations.
- **KC6:** `ofFamilies` on the computed tower, with injectivity from `famOK` and not from
  regularity.
  - **θ:** `famOK`'s prefix checks give ℚ-independence (`IndepAt.eq_zero`, from `spanQ_spec`).
  - **ρ (`rho_inj`):** suppose `∏ ρᵈ = 1`.
    - `D(Σ dθ) = 0` (`deriv_zprod`), so `d` vanishes on the non-constant steps, whose `w` are
      independent.
    - The constant `exp` steps' exponents vanish by `zprod_rat_exp_zero`, an induction over the
      tower: a generator's nonzero power is never a lower element (`t_zpow_ne_up`, through
      `intDegree`).
    - The constant `log` steps' exponents vanish by `mult_indep`: `p`-adic valuations, and
      `expSpan`'s `solveArr` inconsistency certificate (`expSpan_sound`).
  - Then the walk's `LocalInv` evaluates as in `towerModel` (`LocalInv.evalF`, the same proof).

**R7's debt (harness rule 7), discharged.** In `~/scratch/adr26/s3R7.lean`:
- R7 is applied to the library (`famOK` without `indep s.T.w ncs`), with all proofs kept;
- the conjunct extractions are adapted to the new shape;
- `famOK_w`, which can no longer be derived, is removed.

The only remaining error is `Unknown identifier famOK_w` in `rho_inj`, at the non-constant-exponents
step. `rho_inj` is what KC6 uses.

**Mutation harness on the part-C library.**
- **Spec:** `~/scratch/adr26/s3/mut/s3mutants.json`.
  - The draft is `Defs`, `Sound` and `Model` as one file, with every tactic-proved helper
    `sorry`'d.
  - Not `sorry`'d: `sum_map_neg'` (the harness's `\b` does not match after a prime) and the
    equation-style list lemmas. None of them reads a mutated definition.
  - The tests are `Test/ConstChecks.lean`; the mutants are the 26 of the signed-off spec that
    touch part C, with M4 anchored by one more token of context.

Command: `python3 scripts/mutate_common.py ~/scratch/adr26/s3/mut/s3mutants.json`.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 nzB: E b − 1 structural for any b: 2 #guard failures, 0 other errors -> caught
M2 nzB: no E b + 1 rule: 1 #guard failures, 0 other errors -> caught
M3 logLinNZ: ≠ 0 for ≠ 1: 4 #guard failures, 0 other errors -> caught
M5 inAB: any rational multiple: 1 #guard failures, 0 other errors -> caught
M6 inAB: every rational in A: 1 #guard failures, 0 other errors -> caught
M7 inPB: positive rationals in P: 1 #guard failures, 0 other errors -> caught
M8 nzB: any rational nonzero: 2 #guard failures, 0 other errors -> caught
M9 classify: no fromE class: 4 #guard failures, 0 other errors -> caught
M10 classify: open conditions read as real-only: 4 #guard failures, 0 other errors -> caught
M15 sideConds: e's conditions for G's: 4 #guard failures, 0 other errors -> caught
M16 famOK: no θ independence: 1 #guard failures, 0 other errors -> caught
M17 famOK: rational logs not checked for dependence: 2 #guard failures, 0 other errors -> caught
M18 famOK: non-rational constant logs allowed: 1 #guard failures, 0 other errors -> caught
M19 decideC: a constant log is always a new step: 3 #guard failures, 0 other errors -> caught
M20 decideC: a constant exp is always a new step: 3 #guard failures, 0 other errors -> caught
M21 decideC: no exp remainder: 1 #guard failures, 0 other errors -> caught
M22 decideC: no log remainder: 1 #guard failures, 0 other errors -> caught
M24 precs: one coarse precision: 2 #guard failures, 0 other errors -> caught
M28 buildC: ADR 0008's visitOrder (no constant logs first): 3 #guard failures, 0 other errors -> caught
M29 visitOrderC: tallest constant log first: 4 #guard failures, 0 other errors -> caught
M30 visitOrderC: no exp reordering: 1 #guard failures, 0 other errors -> caught
R7 famOK: no independence of the non-constant w: 0 #guard failures, 0 other errors -> survives (required by integrateC_nonvacuous: review M-3: KC6's model (ofFamilies) needs the w of the non-constant steps ℚ-independent for injectivity; buildC never produces two dependent non-constant steps on the corpus or the guards (it rewrites exp(2x) as (exp x)², log(x²) as 2·log x), so famOK's w check is reached only by a hand-built St (S3: discharged; with R7 applied and famOK_w removed, rho_inj, which KC6 uses, no longer proves))
V1 integrateC: only the real-only conditions checked at the sample point (v1): 12 #guard failures, 1 other errors -> caught
V2 integrateC: e's own conditions not checked: 1 #guard failures, 1 other errors -> caught
V7 nzB: inverse needs a structural argument (v1; N-2): 1 #guard failures, 0 other errors -> caught
M4 logLinNZ: no common denominator: 1 #guard failures, 0 other errors -> caught
summary: 25 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors []
exit 0
```

**25 caught, 0 equivalent, 1 required (R7: its debt discharged above), 0 unexplained; exit 0.** The tests catch every part-C mutant of the signed-off spec other than R7, now caught by KC6's proof.

**Statement check (checklist item 14).**
- `Test/Adr26Statements.lean` restates all 19 statements: I-a–I-h″, and KC1–KC8, with KC5 and KC7
  pinned too.
- Each is proved by the repository lemma, with `type_of% … := rfl` and `#same_binders`, on
  ADR 0033's pattern.
- Its negative control, `python3 scripts/test_adr26_statements.py`, printed `Adr26Statements
  negative control passed (2 positive, 14 negative controls)`:
  - weaker statements, among them T1's and T2's forbidden hypotheses;
  - stronger, false statements;
  - binder kinds.
- **The change to the trust-base scripts (reported, as signed off):**
  - `scripts/fullsuite.sh` gains the step `adr26 statements negative control`;
  - `.github/workflows/ci.yml`'s statement step gains `scripts/test_adr26_statements.py`, with a
    comment line.
  - No logic changed.
- **The self-tests required after a `ci.yml` change:**
  - `test_ci_local.sh`, `test_docs_only.sh` and `test_preflight.sh`: all cases ok.
  - `test_gate_merge.sh` failed 8 cases on its first run. Its preflight's `check_lemma_map.py`
    failed because the lemma-map rows for the new statement file were not yet written.
  - Re-run after adding them (RISCH-0026-1..3): `test_gate_merge: all cases ok`.

**Axioms:**

```
'Risch.Const.structOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.integrateC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.integrateC_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.integrateC_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.integrateC_build' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.integrateC_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Const.buildC_rep_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### S4: the producer, the corpus record, README, lemma map (2026-11-17; same branch)

**`scripts/const_frontend.py`** has three modes:
- `produce RUBI_DIR` writes `corpus/const_entries.json`: `e`, Rubi's `G` and the sample point
  `x₀`, all untrusted. They are identical to the inputs of the v2.1 runs (compared by script, all
  11 entries).
- `run --no-lock` puts each entry through `Risch.Const.integrateC`: interpreted `#eval`, no lock,
  `nice 19`, 900 s, four at a time. It writes `corpus/CONST_RESULTS.md`, whose `integral` lines
  state the answer as signed off, with `x₀` and `p` (re-review N-1).
- `control` is the fail-closed negative control. It printed `const_frontend control passed (the
  unknown function fails closed; ∫ 1/x answers integral)`.

**The record (stop trigger T5 does not fire):** **8 `integral`, 1 refused, 2 undetermined (over
900 s), 0 errors, of 11.** Each entry's answer and side-condition counts are those of "Corpus
reach" (v2.1): the eight `integral` entries; R-exp-1234 refused (`a report on e + G`); R-exp-1063
and R-exp-1239 over 900 s.

### Compiled runs (2026-11-17; the lead: record both entries, commit the runner)

The two undetermined entries were run compiled. The runner is `lake exe construn [--parse-only]
[--entries FILE] [ID ...]` (`Scripts/ConstRun.lean`, a `lean_exe` in `lakefile.toml`). It is a
tool: not verified code, not run by CI. It reads `corpus/const_entries.json` with a verbatim copy of
`Scripts/ExpCorpus.lean`'s `parseSugar`, and prints `const_frontend.py`'s `RESULT` line word for
word (`kindC`, `scs` copied).

**Record (rule 14: old answer, new answer, why).** No flip between `integral` and
`notElementary`; no other entry's answer changes.

| entry | before (interpreted, 900 s) | now (compiled) | why |
|---|---|---|---|
| R-exp-1063 `eˣ − x^e` | undetermined: over 900 s | **integral**: e = G′ wherever G's conditions hold, including the certified interval around x₀ = 2 (radius 2^-24, prec 24) [realOnly=0 structural=1 openC=1 fromE=3]; 2575 s (42.9 min) | the interpreted `decide` (`spanQ`, level 4) was too slow; compiled, the same run finishes |
| R-exp-1239 `10^{√x}/√x` | undetermined: over 900 s | **undetermined: over 10,800 s** (timeout, exit 124) | still unfinished; expected a refusal, like R-exp-1234 |

**The record is now 9 `integral`, 1 refused, 1 undetermined, 0 errors, of 11**
(`corpus/CONST_RESULTS.md`, "Compiled runs"). R-exp-1063's `integral` is the spike's ninth
predicted entry.

**How the runs were made.** These were correctness runs (rule 12): no gate lock, `nice -n 19`, the
two entries in parallel, each under `systemd-run --user --scope -p MemoryMax=12G` and
`timeout 10800`. The times are not measurements.
- **The build.** The runs used a scratch build of the same runner logic against `001dae62`: a module
  generated from `const_frontend.py`'s prelude, with the expressions as Lean text. Between
  `001dae62` and this branch's base, `Risch/Const`, `Risch/Interval` and `Risch/Build` differ only
  by ADR 0008 amendment A's docstring.
- **Parse equivalence.** The committed runner's parse was checked against that text. `construn
  --parse-only` and an `#eval` of `const_frontend.py`'s Lean text print identical `repr`s of `x₀`,
  `e` and `G` for all 11 entries (217 lines, `diff` empty).

**Controls (rule 9), run on the committed binary:**
- the corpus controls give the recorded answers: R-log-475 `integral` (50 s) and R-exp-1234
  refused (22 s);
- an honest `∫ 1/x = log x` answers `integral`;
- an entry using an unknown function stops with `parse error: unsupported function nosuchfn`
  and exit 1 (fails closed);
- an unknown id exits with 2.

**Kept across regenerations (lead, 2026-11-17).** The compiled rows live in
`corpus/const_compiled.json` (answer, time, date, command). `const_frontend.py run` merges them into
every regeneration of `corpus/CONST_RESULTS.md`, and `const_frontend.py render` rewrites the record
from its own interpreted table and that file without running Lean. The merge fails closed on an
unknown or repeated id, a missing field, or an answer that is not a `RESULT` line or a timeout. It
also fails when a compiled answer contradicts a definite interpreted one (`integral` vs refused).
The combined total takes a compiled answer only where the interpreted run timed out.
`scripts/test_const_frontend.py` (no Lean; not a gate step) checks that:
- the committed record is a fixed point of `render`;
- a regeneration by `run`, with Lean replaced by the recorded answers, reproduces it byte for byte.

Its negative controls are:
- without the compiled file, the same regeneration fails the check;
- the forgeries and contradictions listed above are refused;
- honest copies and agreeing answers are accepted.

`const_frontend.py control` still passes.

**README:** a bullet for `integrateC` under "What is proved", stating the answer as "`e = G′`
wherever `G`'s conditions hold, including the certified interval around `x₀`". The "Not covered"
line names the exception.

**Lemma map:** RISCH-0026-1 (S1), RISCH-0026-2 (KC1), RISCH-0026-3 (KC2–KC8), all `proved`.
`check_lemma_map.py --text-only` printed `passed (246 proved rows, …, 464 signed-off statements)`.

## Follow-ups

- **F1 (S7, the real model; restated interval-wise in v2.1, re-review L-2). Superseded by
  ADR 0037 (the analytic model; lead, 2026-11-17): its stage A2 proves the same theorem,
  `integrateC_hasDerivAt`, in the germ model; F1 is not built separately.** In D2's real model
  on an open interval `I` (the fraction field of the real-analytic functions on `I`; `A` = no pole
  on `I`, `P` = positive on `I`, `nonzero` = nonzero as an element), none of the conditions is a
  pointwise property, and `expArg a` reads `True` pointwise. The link is collective: **if every
  condition of `e` holds in the real reading (`Cond.RealHoldsAt r`) at every `r ∈ I`, then
  `e.Defined` in the real model on `I`, and each of those conditions' `Holds` there** (likewise for
  `G`). KC8 supplies exactly this hypothesis for `I = (x₀ − 2^{−p}, x₀ + 2^{−p})`, so F1 makes every
  hypothesis of an `integral` answer hold on that interval. (v2 stated F1 pointwise, "`Cond.Holds`
  at `x = r` is `Cond.RealHoldsAt r`", which is false for `expArg` taken alone; S7 must not set out
  to prove it.) For closed conditions KC4 still gives `Cond.RealHolds`.
  **Status (2026-11-17): closed** (the lead, on ADR 0037's review L-3). ADR 0037 stage A2 discharges
  F1's purpose in pointwise form (its decision D1: per-point germs, not the interval fraction
  field). `Risch.Analytic.integrateC_hasDerivAt` (A2-H) turns an `integral` answer into
  `HasDerivAt (realValAt · G) (realValAt r e) r` at every `r` with `|r − x₀| ≤ 2^{−p}`: KC8's
  conditions at `r` make `e` and `G` defined in the real germ structure `realS r` (`bridge`), where
  KC3 holds. The interval real model is not built; ADR 0008 D2's docstring now names the germ model
  (`0008-amendment-A-d2-docstring.md`).
- **F2 (`π` and `√`).** A `π` leaf (a change to ADR 0008's D1, or an `ExprC` beside it) with a
  constant-parameter meaning, and rescaling for `√` of constants; brings the 5 `π` rational
  integrands.
  **Status (2026-11-18): deferred** (the lead). It moves to the generic integrator's front end, together
  with rescaling. That front end will be designed over S2's constant levels, with `π` and the
  algebraic constants as levels, and is expected to reach all 5 entries. The findings behind the
  decision (scoping, 2026-11-18; no draft was written):
  - **Reach.** The 5 entries (`corpus/hyp_results.json`) are `4x + πx³` and
    `1/(1 + πx ± 2x²)`, `1/(1 + πx ± 3x²)`.
    - `π` alone reaches at most 1, `4x + πx³`, whose antiderivative is `2x² + πx⁴/4`.
    - The other 4 also need square roots of constants, `√(π² ∓ 8)` and `√(π² ∓ 12)`. That is
      rescaling, which this ADR deferred: `√x = exp(½·log x)` stays a refusal.
  - **A new `Expr` constructor** would change ADR 0008's signed-off definitions:
    - D1, the type itself;
    - D2: `π` needs a constant meaning in every `ExpLog` structure, a new field or a parameter of
      `eval`, and so changes `eval`, `Defined`, `Cond` and `conditions`;
    - the signed-off builder bodies (`visitOrder`, `decide`, `build`).

    Every match on `Expr` would need a `π` case. About 180 files under `Risch/` and `Test/` use
    `Risch.Build`.
  - **An `ExprC` beside `Expr`** would leave D1 unchanged but add signed-off definitions. It would
    also re-state `integrateC`, the walk and the conditions over a layer that the generic
    integrator will replace.
  - **Kept for the follow-up:** `piI` and `piI_mem` (I6, I-f) and `sqrtI` and `sqrtI_mem` (I5, I-e),
    proved, in `Risch/Interval/Basic.lean`.
- **F3 (`notElementary` with constants).** The spike's routes (i) Hermite–Lindemann / Schanuel as a
  hypothesis, (ii) a certified query trace. No corpus demand today.
- **F4 (builder completeness).** Constant logs whose arguments are related only through a
  missing smaller one (`log 4`, `log 8`) are refused (`famOK`); a builder that adds prime-log steps
  would answer them, but a step must be a subterm (rule 9c), so that needs a new annotation.
  `log` of non-rational constants (`famOK`'s conservatism).
- **F5 (conditional `notElementary` under Schanuel's conjecture; lead, 2026-11-17, revised
  2026-11-18 so that a conditional answer cannot be vacuous).** It refines F3's route (i). It is a
  follow-up only, and no ADR number is reserved. **Scheduled after the generic integrator's S2**
  (constant fields, ADR 0034's plan: `QF`, `BQ`, `NF` as level constant fields).
  - **Why the revision (lead, 2026-11-18).** v1's wording ("the answer states exactly that
    hypothesis, `AlgebraicIndependent ℚ γ`") let the run state its own hypothesis. For dependent
    constants such as `√2, ∛2` that hypothesis is false, so the conditional answer holds vacuously
    and says nothing. Four requirements replace it:
    1. **One fixed hypothesis.** The only conditional hypothesis is a fixed statement,
       **Schanuel's conjecture**, stated once in Lean and signed off like a definition, together
       with proved theorems where they apply (Lindemann–Weierstrass in Baker's form; Baker's
       theorem on linear forms in logarithms), used as theorems, never as hypotheses. The
       algorithm never states its own hypothesis: no answer carries a hypothesis computed or
       chosen by the run.
    2. **A checked certificate.** A conditional answer carries a certificate, checked by the run,
       that derives the independence it uses from that statement (or from a proved theorem): for
       example the ℚ-linear independence of the `αᵢ` that Schanuel's conjecture is applied to (a
       rank check), or the multiplicative independence of positive rationals `q₁, …, qₖ` for
       `log q₁, …, log qₖ`, checked by factorization (the exponent vectors have full rank). Its
       transfer theorem reads: Schanuel's conjecture and the passing checks give
       `AlgebraicIndependent ℚ γ`, and so (Transfer, below) the actual problem has no elementary
       integral. The certificate carries witnesses only (rule 9c).
    3. **Algebraic constants go into a number field.** A constant recognizable as algebraic
       (`√2`, `∛2`, a root of a polynomial over ℚ) goes into a number-field level (S2/S3's `NF`),
       never into `ℚ(c)`. Only constants the run cannot place in a number field become
       indeterminates.
    4. **A distinct result kind.** Conditional answers are a result kind of their own, never
       `notElementary`, and every report and corpus tally lists them separately from unconditional
       verdicts.
  - **Run.** Run the decision procedure with the remaining constants (requirement 3) as
    **independent indeterminates**: constant field `ℚ(c₁, …, cₖ)`, one `cᵢ` per element of the
    family the run reduces the constants to. The family is computed from `e` (rule 9c), as
    `famOK`'s family is today; the relations that are proved, such as `log 4 = 2·log 2` and
    `E (Lg 2) = 2`, are applied before the indeterminates are chosen.
  - **Transfer.** A `notElementary` over `ℚ(c₁, …, cₖ)` transfers to every structure in which the
    actual constants `γ₁, …, γₖ` (the values the `cᵢ` stand for) are **algebraically independent
    over ℚ**. Then `cᵢ ↦ γᵢ` is an isomorphism `ℚ(c) ≅ ℚ(γ)`, so the structure realizes the formal
    problem.
  - **Meaning (revised 2026-11-18).** The answer's only hypothesis is Schanuel's conjecture
    (requirement 1); the independence `AlgebraicIndependent ℚ γ` is derived from it by the checked
    certificate (requirement 2), never assumed. *Our reading, to be checked at that ADR:* the
    families include `log p₁, …, log pₖ` for multiplicatively independent positive rationals, or
    `{e, π}` (Schanuel at `(1, iπ)`). (v1, superseded: "The answer states exactly that hypothesis,
    `AlgebraicIndependent ℚ γ`, and nothing stronger", which allowed the vacuous answer above.)
  - **Unconditional instances.** The answer is an unconditional `notElementary` (requirement 4:
    not the conditional kind) wherever the certificate derives the independence from a proved
    result alone:
    - Lindemann–Weierstrass in Baker's form: `e^{a₁}, …, e^{aₙ}` are algebraically independent for
      algebraic, ℚ-linearly independent `aᵢ`;
    - for `k = 1`, Hermite–Lindemann: one `e^a` with `a ≠ 0` algebraic, and so one `log q` with
      `q ≠ 1` positive rational, and `π`.
  - **Mathlib (pinned `56a00585`, checked by grep, 2026-11-17).** Only the analytic part of
    Lindemann–Weierstrass is there: `Mathlib/NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean`
    (`LindemannWeierstrass.exp_polynomial_approx`, following Jacobson, *Basic Algebra I* 4.12). There
    is no statement of the theorem, no transcendence of `e` or `π`, and nothing on Schanuel. What
    there is: `Liouville.transcendental` and the `AlgebraicIndependent` API
    (`Mathlib/RingTheory/AlgebraicIndependent/`). So until Lindemann–Weierstrass's algebraic part
    exists (upstream or here), every instance stays conditional.

## The lead's decisions on v1 (2026-11-16)

The three open questions of v1, answered by the lead (verbatim: "(1) yes, G's computed conditions
as hypotheses (rule 9c option (b); ADR 0018 K17's precedent); (2) yes, provided each structural
rule is proved true in every exp/log structure; (3) yes, famOK's conservative refusals. Align
GAP-6's leaf-class shape with ADR 0034 (signed off soon) where they touch."):

1. **Rule 9c and `G`'s conditions: accepted.** The answer cites `G`'s conditions as hypotheses
   (rule 9c option (b), with ADR 0018 K17 as the precedent). They are computed by the run:
   `G.conditions` (ADR 0008 D2) and their classes (`classify`, from `e` and the condition). None
   is chosen by the producer. (v2: the review's condition for this, its option (i), is now met by
   the sample-point check, decision 10. The rule 9c table gains `x₀`.)
2. **The structural grammar: accepted as it is, on one condition: each structural rule is proved
   true in every exp/log structure.** KC2 (`structOK_sound`) already quantifies over every
   `ExpLog` structure of characteristic 0 and every `X`. **Obligation for S2:** prove KC2 rule by
   rule, one lemma per clause of `nzB`, `inPB` and `inAB`, each over every exp/log structure.
   KC2 is then their case split. The clauses are:
   - (a) a nonzero rational;
   - (b) a product or negation of structural nonzeros, a nonnegative `zpow` of one, and (v2, N-2)
     any inverse or negative `zpow` (definedness gives a nonzero argument);
   - (c) `E b`;
   - (d) `1 + E b` and `E b + 1`;
   - (e) `E q − 1` for a rational `q ≠ 0`;
   - (f) `logLinNZ`;
   - (g) `E b ∈ P`;
   - (h) `Lg u ∈ A`, and integer combinations of such terms (`inAB`).

   S2 gives each lemma a positive and a negative test (Appendix B already has one of each for
   every clause). It also re-runs the failure-site check with KC2's row naming the eight lemmas.
3. **`famOK`'s conservative refusals: accepted.** `log(1 + log 2)`, `log(−1)` and the pair
   `log 4`, `log 8` with no `log 2` remain refusals (F4). The guards that pin them stay.

## Alignment with ADR 0034 (GAP-6)

ADR 0034 (S0 of the integrator architecture; v2.2 on `adr34-s0`, `fdd9277`, signed off by the
lead and not yet on `main`) gives every question class the shape `Problems`:
- a question `Q` with `DecidableEq`;
- Spec-typed answers `A q` with a meaning `Ok`;
- a checker `chk` with `chk_sound`;
- a pessimistic assumption `Pess`.

It requires `Pess`/`Ok` to be realization-independent, `PessFaithful` and `OkComplete` for every
class that can be cited, and producers only at leaf oracles. ARCHITECTURE §3 names GAP-6 for this
ADR: the leaf class `ConstZero(c)` **in the formal model** (realization-independent). The analytic
reading is a separate, weaker meaning that stays out of the leaf classes.

The two designs touch at four points. **None changes v1's definitions or statements.**

| # | where they touch | ADR 0034 | this ADR | alignment |
|---|---|---|---|---|
| A1 | the formal zero test | GAP-6 = `ConstZero(c)` in the formal model, realization-independent | the walk (`visitOne`) decides formal zeros exactly, inside every run; `structOK` is a sufficient test for "nonzero in **every** exp/log structure" (stronger than formally nonzero: `1 + log 2` is formally nonzero but `0` where `Lg 2 = −1`) | Both are stated in the tower's own data, so both are realization-independent, as ADR 0034 §6.3 requires. When a stage makes `ConstZero` a citable class (only F3 needs one), it takes ADR 0034's shape. Its question is `(TowerPres, Expr)` (`Expr` has `DecidableEq`). Its answer is `zero` with the walk's relation, or `nonzero`. `Ok` and `Pess` are about the formal level, and `chk` recomputes the walk (D12, so canonical). `OkComplete` holds inside `famOK`'s class (the walk decides). `PessFaithful` needs a test where `Pess` holds and one where it fails. **This ADR implements no such class, so these obligations do not fall due here** |
| A2 | the analytic reading | outside the leaf classes | `realOnly` conditions are hypotheses of an `integral` answer, certified by KC4 (`Cond.RealHolds`). They are never questions and never cited | Already aligned. A real-only condition never enters a `Problems` class. A refusal at the precision check is a front-end refusal (ADR 0034 D8: `refused` comes from front ends, never from `report`) |
| A3 | a level's constant field (ADR 0034 §6.1, signed at S1/S2) | `Lev.Const` with `D c = 0 ↔ c ∈ Const` decided, and `ConstCoords`. Sanity test: `log 2 ∉ Const` **over `ℚ(x)`'s level** (formal) | a constant step (`Step.log 2`, `t′ = 0`) puts `log 2` **into** the constant field of the level it builds. That is an irregular level in ADR 0034's sense, like Appendix B's `irregular_real` (`ℚ(t)`, `t′ = 0`) | Consistent: ADR 0034's test is about the level without the step. For the level `ℚ(c₁,…,c_r)(x)(θ…)` that `buildC` makes, S1/S2 must give `Const = ℚ(c₁,…,c_r)` and `ConstCoords` over it. The `c_i` are independent by `famOK` (KC6's `ofFamilies`). **Sanity tests to add when ADR 0034 D11 is signed off:** `log 2 ∈ Const` on the level with the step; `x ∉ Const` there; `log 4 = 2·log 2` as a coordinate vector. **The rank:** ADR 0034's measure is transcendence degree over ℚ, so each constant step adds 1 (unlike an algebraic O0c extension, which keeps the base's rank). This ADR makes no O0 calls, so the measure lemma is unaffected |
| A4 | the meaning | `Answer.Holds` over realizations `Real` (D11, a proposal for S1), whose `constants` field maps every constant into `C`; a `Real` is a field hom | `integral` holds under every specialization `ψ` (KC1, a ring hom from a D-closed subring), in every structure where `e` is defined | A `Real` of `buildC`'s level is an injective specialization defined on the whole level, so KC3 implies the `integral` meaning under every `Real`. **Corollary to state once D11 is signed off (S1):** `integrateC_sound_real`, KC3 specialized to `Real`, with the realization-independent hypothesis "`e` defined". It is not drafted here, because D11's `Real` is not yet signed off |

Nothing here is cited by an `unknown`: `integrateC` answers `integral` or refuses (decision 9). So
`PessFaithful` and `OkComplete` (ADR 0034 §6.3) have no class to apply to in this ADR. They fall
due with F3.

## Commands run (v2.1, 2026-11-16)

All from `~/scratch/wt-spike-interval-arithmetic` at `b2a7c24` (v2) plus this ADR; nothing in `Risch/`
changed. Runs take no gate lock (rule 12: correctness and corpus runs); their times are not
measurements. v2.1 changes tests, the spec, the runner's printing and text only.

| command | result |
|---|---|
| `cmp ~/scratch/adr26/lean/Draft.lean ~/scratch/review-adr26v2/Draft.lean` | no output: the draft is the one the re-review read (no definition or statement changed) |
| `lake env lean ~/scratch/adr26/lean/Draft.lean` | compiles; only `declaration uses 'sorry'` warnings (19 theorems; `ratI_mem` proved) |
| `lake env lean ~/scratch/adr26/lean/_tests.lean` (Draft + Tests) | 105 `#guard`s pass, no other output; 46.8 s, 3.53 GB (`/usr/bin/time`, `nice`) |
| `python3 scripts/mutate_common.py ~/scratch/adr26/mutants.json` (at `nice 10`) | BASE clean; 42 caught, 3 equivalent (R4, V5, V6), 2 required (M25, R7), 0 unexplained; exit 0 (`mutate7.out`) |
| `python3 scripts/mutate_common.py ~/scratch/adr26/grid/gridonly.json` (tests = Appendix B's helpers + the grid guard only; R1, R2, R10, M26, M25; nothing declared) | BASE clean; R1, R2, R10, M26 caught (1 failure each); M25 survives; exit 1 (as intended: shows the grid alone catches the four) |
| `~/venvs/risch/bin/python -I ~/scratch/adr26/grid/gen_grid.py` | the grid guard's references (mpmath 400 bits; asserted equal at 600 bits): 257 + 64 points |
| `python3 scripts/check_failure_sites.py … --section "7. Failure-site table" --draft …/Draft.lean` | 14 rows pass, exit 0; negative control exit 1 |
| `~/venvs/risch/bin/python -I ~/scratch/adr26/producer.py <11 ids>`, then `run1.sh` ×11 and the N-1 control (no lock, `nice 19`, 900 s, four at a time) | the corpus table above (`~/scratch/adr26/v2runs/summary.txt`); N-1 control: `parse error: unsupported function nosuchfn`, exit 1 |
| `python3 -I ~/scratch/adr26/prov2/prov26v2.py <reviewer transcript>` | REPORT.md equals the replay of the reviewer's writes; recorded in `notes/reviews/2026-11-16-adr26-v2.md` |
| v2 (`b2a7c24`), for the record | 90 guards; harness 38 caught, 9 required, exit 0; failure-site 14 rows, exit 0 |


## Appendix A: the Lean draft (`~/scratch/adr26/lean/Draft.lean`, verbatim)

`Draft.lean` is `Interval.lean` (part I) followed by `Const.lean` (part C), with the import line `Risch.Build.Expr` replaced by `Risch.Build.Builder`.

```lean
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Risch.Build.Builder
import Risch.Build.Parse

/-!
# ADR 0026 draft, part I: the interval layer (I1–I9)

**Our interface** (decision 3): every other file sees only `Mem`, `realValAt`/`realVal`,
`evalIAt`/`evalI`, `nearI`, `Cond.RealHoldsAt`/`Cond.RealHolds`, `checkRealAt`/`checkReal` and their
soundness statements. Mathlib's `dyadic_interval`
library (`Inclusion.Interval Dyadic`, its `add`/`neg`/`mul`/`pow` and their `_mem` lemmas) is used
here and nowhere else, so a change in that 2026 API touches this file only.

Definitions (computable, for sign-off): `DI`, `Mem`, `dDown`, `dUp`, `ratI`, `invI`, `expPt`,
`expI`, `logLoPt`, `logHiPt`, `logI`, `sqrtI`, `piI`, `realValAt`, `realVal`, `evalIAt`, `evalI`,
`nearI`, `Cond.RealHoldsAt`, `Cond.RealHolds`, `checkRealAt`, `checkReal` (`ratI` is Mathlib's
`rat`). Statements (all `sorry` in the draft): `ratI_mem`, `invI_mem`, `expI_mem`, `logI_mem`,
`sqrtI_mem`, `piI_mem`, `evalIAt_mem`, `evalI_mem`, `nearI_mem`, `checkRealAt_sound`,
`checkReal_sound`.

The exp enclosure is Taylor with argument halving (`Real.exp_bound`), rounded outward at every
squaring. The log enclosure is **verified by exp**: a candidate `l` is kept only if
`exp(l) ≤ a` is certified by `expPt`'s upper bound, so its soundness is `expPt`'s plus
monotonicity. `√` likewise is verified by exact dyadic squaring. `π` comes from Mathlib's
20-digit bounds (`Real.pi_gt_d20`, `Real.pi_lt_d20`).
-/

namespace Risch.Interval

open Inclusion

/-- **I1.** A dyadic interval (possibly unbounded): Mathlib's `Inclusion.Interval Dyadic`. -/
abbrev DI := Inclusion.Interval Dyadic

/-- **I1.** Real membership: `x` lies between the real readings of the finite endpoints. -/
def Mem (x : ℝ) (I : DI) : Prop := x ∈ I.map Dyadic.toReal

/-- **I1.** Outward rounding of a rational at `prec` bits: down. -/
def dDown (q : ℚ) (prec : ℕ) : Dyadic := q.toDyadic prec

/-- **I1.** Outward rounding of a rational at `prec` bits: up. -/
def dUp (q : ℚ) (prec : ℕ) : Dyadic :=
  let l := q.toDyadic prec
  if l.toRat = q then l else l + Dyadic.step prec

/-- **I1.** The enclosure of a rational: Mathlib's `Inclusion.IntervalDyadicReal.rat` (review L-3;
its soundness is Mathlib's `ratCast_mem`). -/
def ratI (q : ℚ) (prec : ℕ) : DI := Inclusion.IntervalDyadicReal.rat q prec

/-- The finite lower endpoint, if any. -/
def lo? (I : DI) : Option Dyadic := I.lb
/-- The finite upper endpoint, if any. -/
def hi? (I : DI) : Option Dyadic := I.ub

/-- **I2.** Inverse: `[1/b, 1/a]` (rounded outward) when `0 < a ≤ b` or `a ≤ b < 0`; otherwise
unbounded. -/
def invI (prec : ℕ) (I : DI) : DI :=
  match lo? I, hi? I with
  | some a, some b =>
    if 0 < a ∨ b < 0 then Interval.Icc (dDown (1 / b.toRat) prec) (dUp (1 / a.toRat) prec)
    else Interval.univ Dyadic
  | _, _ => Interval.univ Dyadic

/-- The Taylor sum `Σ_{m<n} zᵐ/m!` and the remainder bound `|z|ⁿ(n+1)/(n!·n)` (`Real.exp_bound`). -/
def taylor (z : ℚ) (n : ℕ) : ℚ × ℚ :=
  let s := ((List.range n).map fun m => z ^ m / (m.factorial : ℚ)).sum
  (s, |z| ^ n * (n + 1) / ((n.factorial : ℚ) * n))

/-- The number of halvings that bring `|y|` to at most `1/2`. -/
def halvings (y : ℚ) : ℕ := Nat.log2 (Int.natAbs (⌈|y|⌉)) + 2

/-- **I3.** Bounds on `exp y` at a rational point: `exp(y/2ᵏ)` by Taylor, then `k` squarings,
each rounded outward at `prec` bits. Squaring keeps the lower bound only when it is positive
(else `0`, still a lower bound of `exp`): an explicit check, so `expI_mem` needs no invariant
(review L-1). -/
def expPt (y : ℚ) (prec : ℕ) : ℚ × ℚ :=
  let k := halvings y
  let z := y / 2 ^ k
  let n := prec / 2 + 8
  let (s, r) := taylor z n
  let sq (lh : ℚ × ℚ) : ℚ × ℚ :=
    (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
      (dUp (lh.2 * lh.2) (prec + 8)).toRat)
  (List.range k).foldl (fun lh _ => sq lh)
    ((dDown (s - r) (prec + 8)).toRat, (dUp (s + r) (prec + 8)).toRat)

/-- **I3.** `exp` on an interval (monotone): `[exp lb, exp ub]`; `0` below when `lb = ⊥`. -/
def expI (prec : ℕ) (I : DI) : DI :=
  Interval.Icc
    (match lo? I with
      | some a => (dDown (expPt a.toRat prec).1 prec : WithBot Dyadic)
      | none => ((0 : Dyadic) : WithBot Dyadic))
    (match hi? I with
      | some b => (dUp (expPt b.toRat prec).2 prec : WithTop Dyadic)
      | none => ⊤)

/-- A rough bracket for `log a`, `a > 0`: `|log a| ≤ bits` (untrusted; only a search start). -/
def logBracket (a : ℚ) : ℚ := (Nat.log2 (a.num.natAbs + a.den) + 2 : ℕ)

/-- **I4.** A certified lower bound for `log a`: bisect for the largest `l` (to `prec` steps) with
`expPt l`'s upper bound `≤ a`; `none` if even the bracket's low end fails. -/
def logLoPt (a : ℚ) (prec : ℕ) : Option ℚ :=
  let B := logBracket a
  if (expPt (-B) prec).2 ≤ a then
    some ((List.range (prec + 4)).foldl (fun (lu : ℚ × ℚ) _ =>
      let m := (dDown ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if (expPt m prec).2 ≤ a then (m, lu.2) else (lu.1, m)) (-B, B)).1
  else none

/-- **I4.** A certified upper bound for `log a`: the smallest `u` (to `prec` steps) with `expPt u`'s
lower bound `≥ a`; `none` if even the bracket's high end fails. -/
def logHiPt (a : ℚ) (prec : ℕ) : Option ℚ :=
  let B := logBracket a
  if a ≤ (expPt B prec).1 then
    some ((List.range (prec + 4)).foldl (fun (lu : ℚ × ℚ) _ =>
      let m := (dUp ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if a ≤ (expPt m prec).1 then (lu.1, m) else (m, lu.2)) (-B, B)).2
  else none

/-- **I4.** `log` on an interval with a positive finite lower end; otherwise unbounded. -/
def logI (prec : ℕ) (I : DI) : DI :=
  match lo? I with
  | some a =>
    if 0 < a then
      Interval.Icc
        (match logLoPt a.toRat prec with
          | some l => (dDown l prec : WithBot Dyadic)
          | none => ⊥)
        (match hi? I with
          | some b => match logHiPt b.toRat prec with
            | some u => (dUp u prec : WithTop Dyadic)
            | none => ⊤
          | none => ⊤)
    else Interval.univ Dyadic
  | none => Interval.univ Dyadic

/-- **I5.** `√` on an interval with a nonnegative finite lower end: endpoints found by bisection and
**verified** by exact dyadic squaring (`l² ≤ a`; `0 ≤ u` and `b ≤ u²`, the first an explicit check,
review L-1). Not reachable from `Expr` (which has no
`√` leaf: the parser writes `exp(½·log a)`); for the follow-ups. -/
def sqrtI (prec : ℕ) (I : DI) : DI :=
  let bis (a : Dyadic) (up : Bool) : Dyadic :=
    let B : Dyadic := (Nat.log2 (a.toRat.num.natAbs + 1) + 2 : ℕ)
    let B : Dyadic := 2 ^ (B.toRat.num.natAbs / 2 + 1)
    let r := (List.range (prec + 4)).foldl (fun (lu : Dyadic × Dyadic) _ =>
      let m := dDown ((lu.1 + lu.2).toRat / 2) (prec + 4)
      if m * m ≤ a then (m, lu.2) else (lu.1, m)) (0, B)
    if up then r.2 else r.1
  match lo? I with
  | some a =>
    if 0 ≤ a then
      let l := bis a false
      Interval.Icc (if l * l ≤ a then (l : WithBot Dyadic) else ((0 : Dyadic) : WithBot Dyadic))
        (match hi? I with
          | some b =>
            let u := bis b true
            if 0 ≤ u ∧ b ≤ u * u then (u : WithTop Dyadic) else ⊤
          | none => ⊤)
    else Interval.univ Dyadic
  | none => Interval.univ Dyadic

/-- **I6.** `π` from Mathlib's 20-digit bounds (`Real.pi_gt_d20`, `Real.pi_lt_d20`), rounded
outward; precision is capped there (about 66 bits). -/
def piI (prec : ℕ) : DI :=
  Interval.Icc (dDown 3.14159265358979323846 prec) (dUp 3.14159265358979323847 prec)

/-! ## I7: the real reading of an expression, and its evaluator -/

open Risch.Build

/-- **I7.** The real reading of an expression with `x ↦ r`: `exp ↦ Real.exp`, `log ↦ Real.log`
(Mathlib's total versions; a condition's real reading says where they mean what they should). -/
noncomputable def realValAt (r : ℝ) : Expr → ℝ
  | .x => r
  | .rat q => q
  | .add a b => realValAt r a + realValAt r b
  | .mul a b => realValAt r a * realValAt r b
  | .neg a => - realValAt r a
  | .inv a => (realValAt r a)⁻¹
  | .zpow a k => realValAt r a ^ k
  | .exp a => Real.exp (realValAt r a)
  | .log a => Real.log (realValAt r a)

/-- **I7.** The real reading of a closed expression (`x ↦ 0`; only closed expressions are read
this way). -/
noncomputable def realVal (e : Expr) : ℝ := realValAt 0 e

/-- **I7.** The interval evaluator with `x ↦ X` (an enclosure of the point or range read). -/
def evalIAt (prec : ℕ) (X : DI) : Expr → DI
  | .x => X
  | .rat q => ratI q prec
  | .add a b => (evalIAt prec X a).add (evalIAt prec X b)
  | .mul a b => (evalIAt prec X a).mul (evalIAt prec X b)
  | .neg a => (evalIAt prec X a).neg
  | .inv a => invI prec (evalIAt prec X a)
  | .zpow a k =>
      if 0 ≤ k then (evalIAt prec X a).pow k.toNat
      else invI prec ((evalIAt prec X a).pow k.natAbs)
  | .exp a => expI prec (evalIAt prec X a)
  | .log a => logI prec (evalIAt prec X a)

/-- **I7.** The interval evaluator with `x ↦` unbounded (sound for every reading of `x`). -/
def evalI (prec : ℕ) (e : Expr) : DI := evalIAt prec (Interval.univ Dyadic) e

/-- **I7′ (v2, the sample point).** The closed neighbourhood `[x₀ − 2^{-prec}, x₀ + 2^{-prec}]`,
rounded outward. -/
def nearI (x₀ : ℚ) (prec : ℕ) : DI :=
  Interval.Icc (dDown (x₀ - 1 / 2 ^ prec) prec) (dUp (x₀ + 1 / 2 ^ prec) prec)

/-! ## I8: real readings of conditions, and their checker -/

/-- **I8.** What a condition says in the real reading at `x = r`: a nonzero argument, a positive
`log` argument; an `exp` argument is always allowed. (The real model, S7, will show that this is
`Cond.Holds` there; until then the real-only conditions are hypotheses.) -/
def _root_.Risch.Build.Expr.Cond.RealHoldsAt (r : ℝ) : Expr.Cond → Prop
  | .nonzero a => realValAt r a ≠ 0
  | .logArg a => 0 < realValAt r a
  | .expArg _ => True

/-- **I8.** The real reading of a closed condition. -/
def _root_.Risch.Build.Expr.Cond.RealHolds (c : Expr.Cond) : Prop := c.RealHoldsAt 0

/-- Is the interval's finite lower end positive? -/
def posB (I : DI) : Bool := match lo? I with | some a => decide (0 < a) | none => false
/-- Is the interval's finite upper end negative? -/
def negB (I : DI) : Bool := match hi? I with | some b => decide (b < 0) | none => false

/-- **I9.** The checker with `x ↦ X`: does the enclosure at `prec` exclude `0` (or prove
positivity) for every reading of `x` in `X`? -/
def checkRealAt (prec : ℕ) (X : DI) : Expr.Cond → Bool
  | .nonzero a => posB (evalIAt prec X a) || negB (evalIAt prec X a)
  | .logArg a => posB (evalIAt prec X a)
  | .expArg _ => true

/-- **I9.** The checker for closed conditions (`x ↦` unbounded, so it never certifies a
condition whose value depends on `x`). -/
def checkReal (prec : ℕ) (c : Expr.Cond) : Bool := checkRealAt prec (Interval.univ Dyadic) c

/-! ## Statements (I1–I9; `sorry` in the draft) -/

/-- Proved: Mathlib's `ratCast_mem` (review L-3). -/
theorem ratI_mem (q : ℚ) (prec : ℕ) : Mem q (ratI q prec) := by
  unfold Mem ratI; exact Inclusion.IntervalDyadicReal.ratCast_mem q prec

theorem invI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) : Mem x⁻¹ (invI prec I) := by sorry

theorem expI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.exp x) (expI prec I) := by sorry

theorem logI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.log x) (logI prec I) := by sorry

theorem sqrtI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.sqrt x) (sqrtI prec I) := by sorry

theorem piI_mem (prec : ℕ) : Mem Real.pi (piI prec) := by sorry

/-- **The evaluator is sound** for every reading `r ∈ X` of `x` (`Real.log` and `⁻¹` are total, and
every operation that cannot bound its result returns `univ`). -/
theorem evalIAt_mem (prec : ℕ) {r : ℝ} {X : DI} (hr : Mem r X) (e : Expr) :
    Mem (realValAt r e) (evalIAt prec X e) := by sorry

/-- The closed form: `x ↦ univ` encloses every reading, in particular `0`. -/
theorem evalI_mem (prec : ℕ) (e : Expr) : Mem (realVal e) (evalI prec e) := by sorry

/-- **The neighbourhood is sound:** it contains every real within `2^{-prec}` of `x₀`. -/
theorem nearI_mem (x₀ : ℚ) (prec : ℕ) {r : ℝ} (hr : |r - x₀| ≤ 1 / 2 ^ prec) :
    Mem r (nearI x₀ prec) := by sorry

/-- **The checker is sound** at every reading `r ∈ X`. -/
theorem checkRealAt_sound {prec : ℕ} {X : DI} {r : ℝ} (hr : Mem r X) {c : Expr.Cond}
    (h : checkRealAt prec X c = true) : c.RealHoldsAt r := by sorry

/-- **The closed checker is sound.** -/
theorem checkReal_sound {prec : ℕ} {c : Expr.Cond} (h : checkReal prec c = true) : c.RealHolds := by
  sorry

end Risch.Interval

/-!
# ADR 0026 draft, part C: constants as indeterminates, `integral` with side conditions (C1–C9)

* **Constants are tower steps with derivative `0`.** `log κ` (any constant argument) and `exp q`
  (any constant argument) become generators `t` with `t′ = 0`, i.e. indeterminates. The walk
  (ADR 0008's D4, unchanged) already builds such steps: `Step.log κ` has `t′ = κ′/κ = 0`. Only the
  builder's `decide` turned them into `logConst`/`expConst` reports; `decideC` makes them `gen`,
  after trying a relation over the constant steps so far (`log 4 = 2·log 2`, `e^{x+1} = e·eˣ`).
* **No regularity, no embedding.** The meaning is a **specialization**: a ring hom `ψ` from a
  subring of the formal tower's top level into `L`, compatible with the derivations, sending each
  value to its subterm (KC1, `walkC_sound`). It needs no transcendence of the constants, so it
  holds in every exp/log structure where the expression is defined, whatever `Lg 2` is there.
  The tower check (`regularB`) is not run.
* **Side conditions** are `G`'s conditions (`Expr.conditions`), classified (C5, computed from `e`
  and `G`): `fromE` (also a condition of `e`), `structural` (holds in every structure, KC2),
  `realOnly` (closed, neither: a **stated hypothesis** until S7, and its real reading is checked by
  the interval layer, KC4), `openC` (involves `x`, neither: a hypothesis, as ADR 0018's `G` defined).
* **The run** (`integrateC`, C8): build `e + G` with `buildC` (untrusted), walk, decide
  `D(vG) = ve`, check `famOK` (the formal model exists: KC6), and check **every condition of `e`
  and `G`** on a neighbourhood of the certificate's sample point `x₀`, at one precision of a fixed
  schedule (v2: the real reading is non-vacuous, KC8; the classes are kept for the meaning only).
  Any failure is a refusal (as ADR 0018 v2: no report exit).
-/

namespace Risch.Const

open Risch Risch.Build Risch.Interval
open scoped Differential

/-! ## C1: constant steps -/

/-- **C1.** The constant steps of a state: those whose `wⱼ = ρⱼ′/ρⱼ` is `0`. -/
def constIdx (s : St) : List (Fin s.n) := (List.finRange s.n).filter fun j => s.T.w j = 0

/-! ## C2: the builder's relation search over the constant steps (untrusted helpers) -/

/-- The multiplicity of the prime `p` in `n`. -/
def mult (p n : ℕ) : ℕ := (Nat.primeFactorsList n).count p

/-- Integer exponents `k` with `|κ| = ∏ |ρⱼ|^{kⱼ}` and matching sign, if the prime-exponent system
has an integral solution (untrusted: the walk re-checks the identity). -/
def factorOver (κ : ℚ) (ρs : List ℚ) : Option (List ℤ) :=
  if κ = 0 ∨ ρs.any (· = 0) then none else
  let ps := ((κ :: ρs).flatMap fun q =>
    Nat.primeFactorsList q.num.natAbs ++ Nat.primeFactorsList q.den).dedup
  let ev (q : ℚ) (p : ℕ) : ℚ := ((mult p q.num.natAbs : ℤ) - (mult p q.den : ℤ) : ℤ)
  let m := ρs.length
  let A : Array (Array ℚ) := (ps.map fun p => (ρs.map fun ρ => ev ρ p).toArray).toArray
  let b : Array ℚ := (ps.map fun p => ev κ p).toArray
  match Risch.Linear.solveArr ps.length m A b with
  | .inl x =>
    let k := (List.range m).map fun j => x.getD j 0
    if k.all (·.den = 1) then
      let kz := k.map (·.num)
      if ((ρs.zip kz).map fun (ρz : ℚ × ℤ) => ρz.1 ^ ρz.2).prod = κ then some kz else none
    else none
  | .inr _ => none

/-- An exponent list of length `s.n` from `(step, exponent)` pairs. -/
def kvec (s : St) (pairs : List (Fin s.n × ℤ)) : List ℤ :=
  (List.finRange s.n).map fun j => ((pairs.find? (·.1 = j)).map (·.2)).getD 0

/-- Entrywise sum. -/
def addL (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- `κ = ∏ ρⱼ^{kⱼ}` over the constant `log` steps with a rational argument. -/
def ratRel (s : St) (κ : ℚ) : Option (List ℤ) :=
  let js := (constIdx s).filterMap fun j =>
    if Tower.isLog s.T j then (ratOf (s.T.rad j)).map fun q => (j, q) else none
  (factorOver κ (js.map (·.2))).map fun k => kvec s ((js.zip k).map fun (jq, z) => (jq.1, z))

/-- `v = Σ kⱼθⱼ` over the constant steps, with integer `k`. -/
def thetaRel (s : St) (v : Lvl s.n) : Option (List ℤ) :=
  let js := (constIdx s).toArray
  match spanQ (fun i : Fin js.size => s.T.theta js[i]) v with
  | some r =>
    if (List.finRange js.size).all fun i => (r i).den = 1 then
      some (kvec s ((List.finRange js.size).map fun i => (js[i], (r i).num)))
    else none
  | none => none

/-- A constant `log` argument: a rational over the rational constant `log` steps, or equal to one
constant step's `ρ`. -/
def constLogRel (s : St) (v : Lvl s.n) : Option (List ℤ) :=
  match ratOf v with
  | some κ => ratRel s κ
  | none =>
    ((constIdx s).find? fun j => s.T.rad j = v).map fun j => kvec s [(j, 1)]

/-! ## C3: the builder (untrusted completeness code; v2, review M-4) -/

/-- The step coefficients of a non-constant argument, as `decide` reads them (`spanQ` on the step
targets), if they are integers. -/
def intSpan (s : St) (t : Lvl s.n) : Option (List ℤ) :=
  match spanQ s.T.w t with
  | some r => if denL r = 1 then some ((List.finRange s.n).map fun j => (r j).num) else none
  | none => none

/-- **C3 (untrusted).** ADR 0008's `decide`, except at `exp`/`log` nodes:
* a **constant** argument (`v′ = 0`): a relation over the constant steps (`rw`), else a new
  constant step (`gen`), where `decide` would report `logConst`/`expConst`;
* a non-constant argument where `decide` does not give a witness: the integer step coefficients
  `k` (`spanQ` on the step targets, `N = 1`), and the **constant remainder** (`v − Σ kⱼθⱼ` for
  `exp`, `v / ∏ ρⱼ^{kⱼ}` for `log`) re-expressed over the constant steps (`rw` with the summed
  exponents: `e^{x+1} = e·eˣ`, `log(2x) = log 2 + log x`, `2^{2x−1} = (2ˣ)²·2⁻¹`); else
  `decide`'s own answer (a report or a failure; the run refuses). -/
def decideC (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : Expr) : Except (Option Report) (Lvl s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error none
  match node with
  | .exp b => do
      let v ← ch b
      if s.T.D v = 0 then
        match thetaRel s v with
        | some k => pure (.rw 1 k)
        | none => pure .gen
      else
        match decide sub s p with
        | .ok a => pure a
        | .error r =>
          match intSpan s (s.T.D v) with
          | some k =>
            match thetaRel s (v - combZ (vecOf k s.n) s.T.theta) with
            | some k' => pure (.rw 1 (addL k k'))
            | none => throw r
          | none => throw r
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      if s.T.D v = 0 then
        match constLogRel s v with
        | some k => pure (.rw 1 k)
        | none => pure .gen
      else
        match decide sub s p with
        | .ok a => pure a
        | .error r =>
          match intSpan s (s.T.D v / v) with
          | some k =>
            match constLogRel s (v / radProd (vecOf k s.n) s.T.rad) with
            | some k' => pure (.rw 1 (addL k k'))
            | none => throw r
          | none => throw r
  | _ => decide sub s p

/-- The height of a rational: `|num| + den`. -/
def qHeight (κ : ℚ) : ℕ := κ.num.natAbs + κ.den

/-- The weight of an expression: the sum of the heights of its `log (rat κ)` subterms. -/
def logWeight (a : Expr) : ℕ :=
  (a.subterms.filterMap fun s => match s with
    | .log (.rat κ) => some (qHeight κ)
    | _ => none).sum

/-- **C3 (untrusted).** The visiting order: first the `log` subterms with a rational argument,
by height (so `log 2` before `log 4`, and `log 2`, `log 5` before `log 10`: the smaller argument
becomes the step and the larger a rewrite); then the `exp` subterms whose argument contains such a
`log`, by weight (so `2ˣ` before `4ˣ`: `4ˣ = (2ˣ)²` is a rewrite, while `2ˣ = (4ˣ)^{1/2}` would need
rescaling); each after its own subterms; then ADR 0008's `visitOrder` (signed off; unchanged), which
orders everything else. Untrusted (review M-4): the walk accepts any children-first order and
re-checks every annotation, KC1 holds for any successful walk, and the side conditions and their
classes are functions of `e` and `G` alone; the order decides only answer versus refusal. -/
def visitOrderC (e : Expr) : List ℕ :=
  let sub := e.subterms
  let cl : List (ℕ × ℕ) := (List.range sub.length).filterMap fun p =>
    match (sub[p]? : Option Expr) with
    | some (Expr.log (Expr.rat κ)) => some (qHeight κ, p)
    | _ => none
  let ce : List (ℕ × ℕ) := (List.range sub.length).filterMap fun p =>
    match (sub[p]? : Option Expr) with
    | some (Expr.exp a) => if logWeight a = 0 then none else some (logWeight a, p)
    | _ => none
  let subOf (hp : ℕ × ℕ) : List ℕ :=
    match sub[hp.2]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  let pre := (cl.mergeSort fun a b => a.1 ≤ b.1).flatMap subOf
  let pre2 := (ce.mergeSort fun a b => a.1 ≤ b.1).flatMap subOf
  dedupKeep (pre ++ pre2 ++ visitOrder e)

/-- **C3 (untrusted).** ADR 0008's `build` with `decideC` and `visitOrderC`. -/
def buildC (e : Expr) : BuildOut :=
  let sub := e.subterms
  let rec go : List ℕ → St → List (ℕ × Ann) → BuildOut
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decideC sub s p with
      | .error (some r) => .report ⟨acc, p, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrderC e) St.init []

/-! ## C4: structural conditions (hold in every exp/log structure) -/

/-- **C4.** Is the expression closed (no `x`)? -/
def closedB : Expr → Bool
  | .x => false
  | .rat _ => true
  | .add a b | .mul a b => closedB a && closedB b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => closedB a

/-- **C4.** A rational linear form in logs of rationals, `Σ rᵢ·log κᵢ`, as `(rᵢ, κᵢ)`. -/
def logLin? : Expr → Option (List (ℚ × ℚ))
  | .log (.rat κ) => some [(1, κ)]
  | .add a b => do pure ((← logLin? a) ++ (← logLin? b))
  | .neg a => do pure ((← logLin? a).map fun rk => (-rk.1, rk.2))
  | .mul (.rat q) a => do pure ((← logLin? a).map fun rk => (q * rk.1, rk.2))
  | _ => none

/-- **C4.** `Σ rᵢ·log κᵢ ≠ 0` in every structure where each `log κᵢ` is defined: with `N` the
common denominator, `∏ κᵢ^{N·rᵢ} ≠ 1` (then `E` of the form is not `1`). -/
def logLinNZ (l : List (ℚ × ℚ)) : Bool :=
  let N : ℕ := l.foldl (fun acc rk => Nat.lcm acc rk.1.den) 1
  (l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod ≠ 1

/-- **C4.** Nonzero in every structure where it is defined. -/
def nzB : Expr → Bool
  | .rat q => q ≠ 0
  | .mul a b => nzB a && nzB b
  | .neg a => nzB a
  | .inv _ => true                         -- defined ⟹ the argument is nonzero (review N-2)
  | .zpow a k => decide (k < 0) || nzB a   -- likewise for a negative power
  | .exp _ => true
  | .add (.rat r) (.exp b) | .add (.exp b) (.rat r) =>
      r == 1 || (r == -1 && match b with | .rat q => q ≠ 0 | _ => false)
  | a => match logLin? a with
    | some l => logLinNZ l
    | none => false

/-- **C4.** In `P` in every structure where it is defined. -/
def inPB : Expr → Bool
  | .exp _ => true
  | _ => false

/-- **C4.** In `A` in every structure where it is defined. -/
def inAB : Expr → Bool
  | .log _ => true
  | .add a b => inAB a && inAB b
  | .neg a => inAB a
  | .mul (.rat q) a => q.den == 1 && inAB a
  | .rat q => q == 0
  | _ => false

/-- The argument of a condition. -/
def condArg : Expr.Cond → Expr
  | .nonzero a | .expArg a | .logArg a => a

/-- **C4.** A structural condition. -/
def structOK : Expr.Cond → Bool
  | .nonzero a => nzB a
  | .logArg a => inPB a
  | .expArg a => inAB a

/-! ## C5: the side conditions and their classes -/

/-- **C5.** The class of one of `G`'s conditions (computed from `e` and the condition). -/
inductive SideClass where
  | fromE | structural | realOnly | openC
  deriving DecidableEq, Repr

/-- **C5.** The classifier. -/
def classify (e : Expr) (c : Expr.Cond) : SideClass :=
  if c ∈ e.conditions then .fromE
  else if structOK c then .structural
  else if closedB (condArg c) then .realOnly
  else .openC

/-- **C5.** `G`'s conditions of one class, in `G.conditions` order. -/
def sideConds (e G : Expr) (k : SideClass) : List Expr.Cond :=
  G.conditions.filter fun c => classify e c = k

/-! ## C6: the formal model's precondition -/

/-- **C6, helper.** Is `|κ|`'s prime-exponent vector in the ℚ-span of the `|ρ|`'s (a rational
multiplicative dependence, e.g. `2 = 4^{1/2}`)? -/
def expSpan (κ : ℚ) (ρs : List ℚ) : Bool :=
  let ps := ((κ :: ρs).flatMap fun q =>
    Nat.primeFactorsList q.num.natAbs ++ Nat.primeFactorsList q.den).dedup
  let ev (q : ℚ) (p : ℕ) : ℚ := ((mult p q.num.natAbs : ℤ) - (mult p q.den : ℤ) : ℤ)
  let A : Array (Array ℚ) := (ps.map fun p => (ρs.map fun ρ => ev ρ p).toArray).toArray
  let b : Array ℚ := (ps.map fun p => ev κ p).toArray
  match Risch.Linear.solveArr ps.length ρs.length A b with
  | .inl _ => true
  | .inr _ => false

/-- **C6.** The formal model exists (`ofFamilies`; KC6): the `θ` are ℚ-independent; the `w` of
the non-constant steps are ℚ-independent; every constant step is an `exp` step or a `log` step with
a rational argument, and those arguments are multiplicatively independent over ℚ (their
prime-exponent vectors are ℚ-independent, so no `∏ κᵢ^{kᵢ} = ±1` with `k ≠ 0`). -/
def famOK (s : St) : Bool :=
  let all := List.finRange s.n
  let indep (f : Fin s.n → Lvl s.n) (js : List (Fin s.n)) : Bool :=
    (List.range js.length).all fun i =>
      let pre := (js.take i).toArray
      match js[i]? with
      | some j => (spanQ (fun a : Fin pre.size => f pre[a]) (f j)).isNone
      | none => true
  let cs := constIdx s
  let ncs := all.filter fun j => !(cs.contains j)
  let ratLogs : List (Option ℚ) := cs.map fun j =>
    if Tower.isLog s.T j then ratOf (s.T.rad j) else some 0
  indep s.T.theta all && indep s.T.w ncs &&
    ratLogs.all (·.isSome) &&
    (let qs := (cs.filter fun j => Tower.isLog s.T j).filterMap fun j => ratOf (s.T.rad j)
     (List.range qs.length).all fun i =>
       match qs[i]? with
       | some q => q ≠ 0 && !expSpan q (qs.take i)
       | none => true)

/-! ## C7: the precision schedule (a constant of the run) -/

/-- **C7.** The precisions tried, in order, for the sample-point check (C8). -/
def precs : List ℕ := [24, 64, 160]

/-! ## C8: the answer, the run, and its meaning -/

/-- **C8.** The answer: `integral` (the checked walk of `e + G`, the identity, the formal model's
precondition, and a precision at which **every condition of `e` and of `G`** is certified on the
neighbourhood `nearI x₀ prec` of the certificate's sample point `x₀`), or a refusal. The
sample-point check (v2, reviews M-1, M-2) does not look at the classes: closed and open conditions
alike are checked. -/
inductive IntResultC (e G : Expr) (x₀ : ℚ) where
  | integral (c : RepCert) (s : St)
      (hw : walk (Expr.add e G).subterms c.visit = .ok s)
      (hid : ∃ ve vG, s.get ((Expr.add e G).subterms.idxOf e) = some ve ∧
        s.get ((Expr.add e G).subterms.idxOf G) = some vG ∧ s.T.D vG = ve)
      (hfam : famOK s = true)
      (prec : ℕ)
      (hsample : ∀ c ∈ e.conditions ++ G.conditions, checkRealAt prec (nearI x₀ prec) c = true)
  | refused (why : String)

/-- **C8. The run** (rule 9c: the tower, values, identity, side conditions and their classes are
computed from `e` and `G`; the witnesses are `G`, the sample point `x₀` and the builder's checked
annotations; any `x₀` that passes is fine). -/
def integrateC (e G : Expr) (x₀ : ℚ) : IntResultC e G x₀ :=
  let j := Expr.add e G
  match buildC j with
  | .rep c =>
    match hw : walk j.subterms c.visit with
    | .ok s =>
      match hve : s.get (j.subterms.idxOf e), hvG : s.get (j.subterms.idxOf G) with
      | some ve, some vG =>
        if hid : s.T.D vG = ve then
          if hfam : famOK s = true then
            match hp : precs.find? (fun p =>
                (e.conditions ++ G.conditions).all (checkRealAt p (nearI x₀ p))) with
            | some p =>
              .integral c s hw ⟨ve, vG, hve, hvG, hid⟩ hfam p (by
                have := List.find?_some hp
                simpa [List.all_eq_true, or_imp, forall_and] using this)
            | none => .refused "a side condition is not certified at the sample point at any precision"
          else .refused "the formal model's precondition (famOK) fails"
        else .refused "the identity G′ = e fails"
      | _, _ => .refused "a value is missing"
    | .error m => .refused m
  | .report _ => .refused "the certificate does not build: a report on e + G"
  | .failed m => .refused m

section Meaning

variable {L : Type} [Field L] [Differential L]

/-- **C9.** What an answer means in `S` at `X`: `integral` says that `e = G′` wherever `G`'s
open and real-only side conditions hold (its `fromE` conditions hold where `e` is defined, its
structural ones everywhere: KC2). Refusals claim nothing. -/
def IntResultC.Holds {e G : Expr} {x₀ : ℚ} (S : ExpLog L) (X : L) : IntResultC e G x₀ → Prop
  | .integral .. =>
      (∀ c ∈ sideConds e G .openC, c.Holds S X) →
      (∀ c ∈ sideConds e G .realOnly, c.Holds S X) →
      e.eval S X = (G.eval S X)′
  | .refused _ => True

end Meaning

/-! ## Statements (KC1–KC8; `sorry` in the draft) -/

section Statements

variable {L : Type} [Field L] [Differential L]

/-- **KC1 (specialization; replaces Rep's embedding).** A successful walk gives, in every structure
(characteristic 0, `X′ = 1`) where `e` is defined, a subring `A` of the top level, closed under
`D`, and a ring hom `ψ : A → L` with `ψ ∘ D = ′ ∘ ψ`, sending every visited value to its subterm.
No regularity and no transcendence: constant steps go to whatever `Lg κ`, `E q` are in `S`.
*Plan: levelwise; `A₀ = ℚ[x]` localized at the polynomials nonzero at `X`; `Aⱼ₊₁` = the fractions
`p/q` over `Aⱼ[t]` with `ψ(q(tⱼ)) ≠ 0`, `ψ(t) = E(b)` or `Lg(u)` of the step's subterm; values in
`A` by induction over the walk, with definedness giving the nonzero denominators (`inv`, negative
`zpow`, `log` arguments); `ψ ∘ D = ′ ∘ ψ` on generators by `deriv_E`/`deriv_Lg`, then by the
quotient rule.* -/
theorem walkC_sound [CharZero L] (e : Expr) (vs : List (ℕ × Ann)) (s : St)
    (hw : walk e.subterms vs = .ok s) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) :
    ∃ (A : Subring (Lvl s.n)) (ψ : A →+* L),
      (∀ a (ha : a ∈ A), ∃ hD : s.T.D a ∈ A, ψ ⟨s.T.D a, hD⟩ = (ψ ⟨a, ha⟩)′) ∧
      ∀ pv ∈ s.val, ∃ h : pv.2 ∈ A, ψ ⟨pv.2, h⟩ = (e.subterms.getD pv.1 .x).eval S X := by
  sorry

/-- **KC2 (structural conditions).** A structural condition holds in every structure
(characteristic 0) where its argument is defined. *Plan: `nzB` by cases: `E ∈ P`, `P_ne_zero`;
`E b + 1 ≠ 0` by `neg_one_not_mem_P`; `E q ≠ 1` for `q ≠ 0` by `Lg_E`; `logLinNZ` by `E_add`
(`E(Σ kᵢ Lg κᵢ) = ∏ κᵢ^{kᵢ}`) and `E 0 = 1`; `inPB` by `E_mem`; `inAB` by `Lg_mem` and the
subgroup laws.* -/
theorem structOK_sound [CharZero L] (S : ExpLog L) (X : L) (c : Expr.Cond)
    (h : structOK c = true) (hd : (condArg c).Defined S X) : c.Holds S X := by
  sorry

/-- **KC3 (soundness of the run).** In every structure (characteristic 0, `X′ = 1`) where `e` is
defined, the answer holds. *Plan: `G` is defined: its conditions are `fromE` (from `he`),
structural (KC2, by induction on subterm size: a structural condition's argument's own conditions
are earlier conditions of `G`), or hypotheses; then KC1 on `e + G` and
`(G.eval)′ = ψ(D vG) = ψ(ve) = e.eval`.* -/
theorem integrateC_sound [CharZero L] (e G : Expr) (x₀ : ℚ) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (he : e.Defined S X) : (integrateC e G x₀).Holds S X := by
  sorry

/-- **KC4 (the real-only conditions are true in the real reading).** *Plan: KC8 at `r = x₀`; a
closed condition's real reading does not depend on `r` (`realValAt` of a `closedB` expression).* -/
theorem integrateC_real (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ cd ∈ sideConds e G .realOnly, cd.RealHolds := by
  sorry

/-- **KC8 (v2: non-vacuity in the real reading; reviews M-1, M-2).** Every condition of `e` and of
`G`, whatever its class, holds in the real reading at every `r` within `2^{-p}` of the sample point:
so the answer's hypotheses are jointly satisfiable on a real interval, and a witness cannot make
the claim vacuous in `ℝ` (S7 then reads this in the real model, F1). *Plan: `nearI_mem`,
`checkRealAt_sound`.* -/
theorem integrateC_sample (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p → ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r := by
  sorry

/-- **KC5 (a body equation; not a sign-off item, review M-4).** The run's certificate is the
builder's. Nothing the answer states depends on it. *Plan: unfold `integrateC`.* -/
theorem integrateC_build (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    buildC (Expr.add e G) = .rep c := by
  sorry

/-- **KC6 (non-vacuity).** An `integral` answer has a model where `e` and `G` are defined (so every
side condition holds there): the formal model on the tower's own field. *Plan: `ofFamilies` with
`θ = s.T.theta`, `ρ = s.T.rad` (`hD` by the tower's construction; injectivity from `famOK`: the
`θ` by independence, the `ρ` by `Dρ/ρ = Dθ`, the `w` of the non-constant steps, then unique
factorization for the rational arguments and algebraic independence of the constant `exp`
generators); every walked value is then its subterm's value, as in `towerModel`.* -/
theorem integrateC_nonvacuous (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    letI : Differential (Lvl s.n) := ⟨s.T.D⟩
    ∃ S : ExpLog (Lvl s.n), e.Defined S (Lvl.x s.n) ∧ G.Defined S (Lvl.x s.n) := by
  sorry

/-- **KC7 (a body equation of `buildC`, the order; not a sign-off item, review M-4).** *Plan: as
`build_rep_order`.* -/
theorem buildC_rep_order (e : Expr) (c : RepCert) (hb : buildC e = .rep c) :
    c.visit.map Prod.fst = visitOrderC e := by
  sorry

end Statements

end Risch.Const
```

## Appendix B: the tests (`~/scratch/adr26/lean/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean

/-! # ADR 0026 draft: Appendix B's tests (appended to the draft; `#guard` only) -/

namespace Risch.Const.Tests
open Risch Risch.Build Risch.Const Risch.Interval

def kind {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → String
  | .integral .. => "integral"
  | .refused w => "refused: " ++ w

def q (r : ℚ) : Expr := .rat r
def lg (r : ℚ) : Expr := .log (.rat r)
def ex (r : ℚ) : Expr := .exp (.rat r)
def sub (a b : Expr) : Expr := .add a (.neg b)
/-- `2ˣ` as the parser writes it. -/
def two_x : Expr := .exp (.mul .x (lg 2))
/-- Lower and upper endpoints as rationals (`none` when unbounded). -/
def lo (I : DI) : Option ℚ := (lo? I).map (·.toRat)
def hi (I : DI) : Option ℚ := (hi? I).map (·.toRat)
def le? (a : Option ℚ) (b : ℚ) : Bool := match a with | some a => decide (a ≤ b) | none => true
def ge? (a : Option ℚ) (b : ℚ) : Bool := match a with | some a => decide (b ≤ a) | none => true

/-! ## I: the interval layer -/

-- every enclosure meets the interval of Mathlib's proved bounds (`exp_one_gt_d9`/`lt_d9`,
-- `log_two_gt_d9`/`lt_d9`, `pi_gt_d6`/`lt_d6`; √2 by squaring): lo ≤ upper bound, hi ≥ lower bound
#guard le? (lo (evalI 40 (ex 1))) 2.7182818286 && ge? (hi (evalI 40 (ex 1))) 2.7182818283
#guard le? (lo (evalI 40 (lg 2))) 0.6931471808 && ge? (hi (evalI 40 (lg 2))) 0.6931471803
#guard le? (lo (piI 40)) 3.141593 && ge? (hi (piI 40)) 3.141592
#guard le? (lo (sqrtI 40 (ratI 2 40))) 1.41421357 && ge? (hi (sqrtI 40 (ratI 2 40))) 1.41421356
-- and they are narrow (completeness of the layer)
#guard (lo (evalI 40 (ex 1))).isSome && (hi (evalI 40 (ex 1))).isSome &&
  decide (((hi (evalI 40 (ex 1))).getD 0 - (lo (evalI 40 (ex 1))).getD 0) < 1 / 10 ^ 9)
-- the checker: honest nonzeros certified, true zeros never
#guard checkReal 24 (.nonzero (.add (q 1) (lg 2)))
#guard !checkReal 160 (.nonzero (sub (lg 4) (.mul (q 2) (lg 2))))     -- log 4 − 2·log 2 = 0
#guard !checkReal 160 (.nonzero (sub (.log (ex 1)) (q 1)))             -- log e − 1 = 0
#guard !checkReal 160 (.nonzero (sub (ex 1) (ex 1)))                   -- e − e = 0
-- precision: e − 2.718281828459045 ≈ 2.35·10⁻¹⁶
#guard checkReal 64 (.nonzero (sub (ex 1) (q 2.718281828459045)))
#guard !checkReal 24 (.nonzero (sub (ex 1) (q 2.718281828459045)))
-- inverse and negative powers of an enclosure that straddles 0 (a true zero): never certified
#guard !checkReal 24 (.nonzero (.inv (sub (lg 4) (.mul (q 2) (lg 2)))))
#guard !checkReal 24 (.nonzero (sub (.zpow (q 2) (-1)) (q (1 / 2))))   -- 2⁻¹ − 1/2 = 0
#guard checkReal 24 (.nonzero (sub (.zpow (q 2) (-1)) (q (1 / 3))))
-- positivity of log arguments
#guard checkReal 24 (.logArg (q 3)) && !checkReal 24 (.logArg (q 0)) &&
  !checkReal 24 (.logArg (q (-3)))
-- precision is absolute (bits after the point): e⁻³⁰ ≈ 9·10⁻¹⁴ needs more than 24 bits
#guard checkReal 64 (.logArg (ex (-30))) && !checkReal 24 (.logArg (ex (-30)))
#guard checkReal 24 (.nonzero (lg (1 / 1000)))
#guard checkReal 24 (.expArg (q (1 / 2)))
-- `x` is never certified (the checker reads closed conditions only)
#guard !checkReal 160 (.nonzero (.add .x (q 1)))

/-! ## S: structural conditions -/

#guard structOK (.nonzero (lg 3)) && !structOK (.nonzero (lg 1))
#guard !structOK (.nonzero (sub (lg 2) (lg 2)))
#guard !structOK (.nonzero (sub (.mul (q (1 / 2)) (lg 4)) (lg 2)))          -- ½·log 4 − log 2
#guard !structOK (.nonzero (sub (.mul (q 2) (lg 2)) (lg 4)))
#guard structOK (.nonzero (.add (lg 2) (lg 3))) && structOK (.nonzero (sub (lg 2) (lg 3)))
#guard structOK (.nonzero (.add (q 1) (ex 1))) && structOK (.nonzero (.add (ex 1) (q 1)))
#guard !structOK (.nonzero (.add (q (-1)) (ex 0)))                         -- e⁰ − 1 = 0
#guard structOK (.nonzero (.add (q (-1)) (ex 1)))
#guard !structOK (.nonzero (.add (q (-1)) (.exp .x)))
#guard !structOK (.nonzero (.add (q 1) (lg 2)))                            -- real-only
#guard !structOK (.nonzero (q 0)) && structOK (.nonzero (q 5))
#guard structOK (.nonzero (.inv (lg 2))) && structOK (.nonzero (.zpow (lg 2) (-3)))
#guard structOK (.logArg (.exp .x)) && !structOK (.logArg (q 3))
#guard structOK (.expArg (lg 2)) && !structOK (.expArg (.mul (q (1 / 2)) (lg 2)))
#guard !structOK (.expArg (q 1)) && structOK (.expArg (q 0))
#guard structOK (.expArg (sub (.mul (q 2) (lg 2)) (lg 3)))

/-! ## C: classes -/

#guard closedB (.add (q 1) (lg 2)) && !closedB (.add .x (lg 2))
-- `∫ 2^{log x}`'s shape: the one real-only condition is `1 + log 2 ≠ 0`
def e475 : Expr := .exp (.mul (.log .x) (lg 2))
def G475 : Expr := .mul (.exp (.mul (.add (lg 2) (q 1)) (.log .x))) (.zpow (.add (lg 2) (q 1)) (-1))
#guard sideConds e475 G475 .realOnly = [.nonzero (.add (lg 2) (q 1))]
#guard (sideConds e475 G475 .fromE).length = 2 && (sideConds e475 G475 .openC).length = 1
#guard sideConds e475 G475 .structural = []
#guard sideConds e475 G475 .openC = [.expArg (.mul (.add (lg 2) (q 1)) (.log .x))]
-- conditions shared with `e` are `fromE`, whatever their shape
#guard classify (.inv (.add (q 1) (lg 2))) (.nonzero (.add (q 1) (lg 2))) = .fromE

/-! ## R: the run -/

/-- The run at the sample point `x₀ = 2` (every `x`-dependent condition below holds near `2`). -/
def run (e G : Expr) : IntResultC e G 2 := integrateC e G 2

#guard kind (run (q 0) (q 0)) == "integral"
#guard kind (run (lg 2) (.mul .x (lg 2))) == "integral"
#guard kind (run (lg 2) .x) == "refused: the identity G′ = e fails"
-- a relation among constants is used: `e^{log 2} − 2 = 0`
#guard kind (run (sub (.exp (lg 2)) (q 2)) (q 0)) == "integral"
-- 2ˣ
#guard kind (run two_x (.mul two_x (.inv (lg 2)))) == "integral"
#guard kind (run two_x two_x) == "refused: the identity G′ = e fails"
-- `log(2x) = log 2 + log x`, `e^{x+1} = e·eˣ` (the constant remainder)
#guard kind (run (.inv .x) (sub (.log (.mul (q 2) .x)) (lg 2))) == "integral"
-- the log remainder proper: `log x` and `log 2` visited first (in `e`, times 0), then `log(2x)`
-- has a `κ = 2` relation over `log x`, re-expressed over the constant step `log 2`
def eLogs : Expr := .add (.inv .x) (.mul (q 0) (.add (.log .x) (lg 2)))
#guard kind (run eLogs (sub (.log (.mul (q 2) .x)) (lg 2))) == "integral"
#guard kind (run (.mul (ex 1) (.exp .x)) (.exp (.add .x (q 1)))) == "integral"
-- a degenerate witness: `G` divides by a formal zero (`log 2` visited first: `log 4 = 2·log 2`;
-- the builder reports `undefined`, the run refuses)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (.mul (q 2) (lg 2)) (lg 4))))))
  == "refused: the certificate does not build: a report on e + G"
-- the same zero with `log 4` written first: `visitOrderC` still visits `log 2` first (height 3 < 5)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (lg 4) (.mul (q 2) (lg 2)))))))
  == "refused: the certificate does not build: a report on e + G"
-- `log 4` and `log 8` with no `log 2`: `log 8 = (log 4)·3/2` has no integer rewrite, so two
-- rationally dependent constant steps: refused by `famOK` (famOK v0 tested integer relations only
-- and accepted such a pair; the guard above, before `visitOrderC`, found it)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.add (lg 4) (lg 8)))))
  == "refused: the formal model's precondition (famOK) fails"
#guard (visitOrderC (Expr.add (lg 4) (lg 2))).take 2 = [2, 3]   -- `2`, `log 2` first
-- `4ˣ` written before `2ˣ`: `visitOrderC` visits `2ˣ` first, so `4ˣ = (2ˣ)²` is a rewrite
def four_x : Expr := .exp (.mul .x (lg 4))
#guard kind (run (.add four_x (.mul (q 0) two_x)) (.mul four_x (.inv (.mul (q 2) (lg 2)))))
  == "integral"
-- a real-only condition, certified
#guard kind (run (q 1) (.mul (.mul .x (.add (q 1) (lg 2))) (.inv (.add (q 1) (lg 2)))))
  == "integral"
-- a real-only condition that no precision of the schedule certifies (|e − q| < 10⁻⁶⁰)
def q60 : ℚ := 2.718281828459045235360287471352662497757247093699959574966967
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (ex 1) (q q60))))))
  == "refused: a side condition is not certified at the sample point at any precision"
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (ex 1) (q 2.718281828459045))))))
  == "integral"
-- `e¹` and `e^{1/2}` in either order: `visitOrder` visits the base `e^{1/2}` first, so
-- `e¹ = (e^{1/2})²` is a rewrite (no θ dependence)
#guard kind (run (.add (ex 1) (ex (1 / 2))) (.mul .x (.add (ex 1) (ex (1 / 2)))))
  == "integral"
#guard kind (run (.add (ex (1 / 2)) (ex 1)) (.mul .x (.add (ex (1 / 2)) (ex 1))))
  == "integral"
-- two constant `exp` steps (`e^{1/3}`, then `e^{1/2} = (e^{1/3})^{3/2}`: no integer rewrite): the θ are
-- rationals, so ℚ-dependent (famOK)
#guard kind (run (.add (ex (1 / 2)) (ex (1 / 3))) (.mul .x (.add (ex (1 / 2)) (ex (1 / 3)))))
  == "refused: the formal model's precondition (famOK) fails"
-- the log of a non-rational constant is a constant step famOK does not cover (refused; a
-- completeness loss: `1 + log 2` is multiplicatively independent of everything here)
#guard kind (run (.log (.add (q 1) (lg 2))) (.mul .x (.log (.add (q 1) (lg 2)))))
  == "refused: the formal model's precondition (famOK) fails"
-- `log(−1)`: a constant step with a dependent argument (famOK)
#guard kind (run (lg (-1)) (.mul .x (lg (-1))))
  == "refused: the formal model's precondition (famOK) fails"

/-! ## v2: the sample-point check (reviews M-1, M-2), its controls, and the review's probes -/

-- M-1's forgery (rule 9b, permanent): `0·x` hides `log(−2)`'s false real-only condition as an open
-- one. v1 answered `integral`; the sample-point check refuses it at every sample point.
def forgeM1 : Expr := .add .x (.mul (q 0) (.log (.add (q (-2)) (.mul (q 0) .x))))
#guard kind (integrateC (q 1) forgeM1 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) forgeM1 (1 / 2)) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) forgeM1 (-3)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- the forgery is near an honest certificate (rule 12): `G = x` is answered
#guard kind (integrateC (q 1) .x 2) == "integral"
-- and its condition is classed `openC` (the meaning's class is syntactic; the check is not)
#guard sideConds (q 1) forgeM1 .openC = [.logArg (.add (q (-2)) (.mul (q 0) .x))]
-- M-2's witness (rule 9b, permanent): `log(−1 − x²)`, false at every real `x`
def negSq : Expr := .log (.neg (.add (q 1) (.zpow .x 2)))
#guard kind (integrateC (.inv .x) (.add (.log .x) (.mul (q 0) negSq)) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) negSq)) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) negSq)) (-5)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- honest controls (rule 3): `∫ 1/x = log x` at `x₀ = 2` and `x₀ = 1/3`
#guard kind (integrateC (.inv .x) (.log .x) 2) == "integral"
#guard kind (integrateC (.inv .x) (.log .x) (1 / 3)) == "integral"
-- degenerate sample points (item 2): on `log`'s boundary, at a pole, outside the domain
#guard kind (integrateC (.inv .x) (.log .x) 0) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (.inv .x) (.log .x) (-1)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- `e`'s own conditions are checked too (`1/(x − 2)` at its pole `x₀ = 2`; honest at `3`)
def eP : Expr := .inv (.add .x (q (-2)))
#guard kind (integrateC eP (.log (.add .x (q (-2)))) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC eP (.log (.add .x (q (-2)))) 3) == "integral"
-- `e`'s conditions alone (none in `G`): `log(−x)` is checked at `x₀ = 2` (refused) and `−3` (honest)
def eNeg : Expr := .add (q 1) (.mul (q 0) (.log (.neg .x)))
#guard kind (integrateC eNeg .x 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC eNeg .x (-3)) == "integral"
-- a condition that holds at `x₀` but is tight: `log(x − 2)` near `x₀ = 2 + 2⁻³⁰` needs a
-- neighbourhood narrower than 2⁻²⁴ (so a later precision of the schedule)
#guard kind (integrateC eP (.log (.add .x (q (-2)))) (2 + 1 / 2 ^ 30)) == "integral"
#guard kind (integrateC eP (.log (.add .x (q (-2)))) (2 + 1 / 2 ^ 200)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- the evaluator at a point: `x ↦ nearI x₀`; the closed checker still never certifies `x`
#guard checkRealAt 24 (nearI 2 24) (.logArg .x) && !checkRealAt 24 (nearI 0 24) (.logArg .x)
#guard checkRealAt 24 (nearI (-1) 24) (.nonzero .x) && !checkRealAt 24 (nearI 0 24) (.nonzero .x)
#guard le? (lo (nearI 2 24)) (2 - 1 / 2 ^ 24) && ge? (hi (nearI 2 24)) (2 + 1 / 2 ^ 24)

-- review M-3's probe guards (R13, R3, R5, R11)
#guard ge? (hi (ratI (1 / 3) 24)) (1 / 3)
#guard ge? (hi (invI 24 (ratI 3 24))) (1 / 3) && le? (lo (invI 24 (ratI 3 24))) (1 / 3)
#guard ge? (hi (piI 80)) 3.14159265358979323846
#guard le? (lo (expI 24 (Inclusion.Interval.Icc ⊥ (some (0 : Dyadic))))) (1 / 10 ^ 9)

-- review N-2: `nonzero (a⁻¹)` and `nonzero (a^k)`, `k < 0`, are structural (definedness gives
-- `a ≠ 0`); a nonnegative power of a non-structural argument is not
#guard structOK (.nonzero (.inv (.add (q 1) (lg 2)))) && structOK (.nonzero (.zpow (.add (q 1) (lg 2)) (-2)))
#guard !structOK (.nonzero (.zpow (.add (q 1) (lg 2)) 2)) && !structOK (.nonzero (.zpow (q 0) 3))


-- re-review (v2) M-1: the nine guards that catch R1, R2, R10 and M26 (the reviewer's `Probe2.lean`,
-- seven, and `Probe4.lean`, two; permanent tests, rule 9b). Reference values from the review.
-- R2 (the squared lower bound rounded up), at the run's precision 24: exp(67/16) ≈ 65.8579401324037
#guard le? (lo (expI 24 (ratI (67 / 16) 4))) 65.8579401325
-- R2 at precision 0: exp(103/64) ≈ 4.99968544772
#guard le? (lo (expI 0 (ratI (103 / 64) 6))) 4.9997
-- R10 (no +2 in halvings): exp(115/8) ≈ 1749778.9086, exp(121/4) ≈ 1.37217049774649e13
#guard ge? (hi (expI 3 (ratI (115 / 8) 3))) 1749778
#guard ge? (hi (expI 1 (ratI (121 / 4) 2))) 13721704977464
-- M26 (logLoPt reads exp's lower bound): log 20 ≈ 2.99573227355
#guard le? (lo (logI 0 (ratI 20 0))) 2.9958
-- R1 (logHiPt reads exp's upper bound): log(81/4) ≈ 3.00815479355, log(87/32) ≈ 1.00017221585
#guard ge? (hi (logI 0 (ratI (81 / 4) 2))) 3.0081
#guard ge? (hi (logI 0 (ratI (87 / 32) 5))) 1.0001
-- R2 reaches the checker and the run: `K = 1024·exp(67/16) − c < 0` (≈ −5.04·10⁻⁶; `c` a 24-bit
-- dyadic) must not be certified positive, and `x + 0·log(x·K)` is refused at `x₀ = 2`
def K26 : Expr := sub (.mul (q 1024) (ex (67 / 16))) (q (1131430796287 / 16777216))
#guard !checkReal 24 (.logArg K26)
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) (.log (.mul .x K26)))) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- its honest neighbour (rule 12): the constant moved by 1/16 is positive, and the same shape answers
def K26p : Expr := sub (.mul (q 1024) (ex (67 / 16))) (q (1131430796287 / 16777216 - 1 / 16))
#guard checkReal 24 (.logArg K26p)
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) (.log (.mul .x K26p)))) 2) == "integral"

-- review v2 M-1: the systematic grid guard (generated by ~/scratch/adr26/grid/gen_grid.py).
-- Reference brackets `exp y, log a ∈ [N/2⁸⁰, (N+1)/2⁸⁰]`, computed with mpmath at 400 bits and
-- re-checked at 600 (never with the draft's own `expI`/`logI`: a mutant would change both sides).
-- Points: `y = k/4`, `|y| ≤ 32`; `a = k/8`, `0 < a ≤ 8`. Precisions 0–8 and 24.
def gridPrecs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 24]
/-- `(k, N)`: `exp (k/4) ∈ [N/2⁸⁰, (N+1)/2⁸⁰]`. -/
def expGrid : List (Int × Int) := [(-128, 15310036716), (-127, 19658476273), (-126, 25241983189), (-125, 32411347982), (-124, 41616994598), (-123, 53437278830), (-122, 68614824217), (-121, 88103178256), (-120, 113126720172), (-119, 145257584008), (-118, 186514429832), (-117, 239489268484), (-116, 307510307758), (-115, 394851051054), (-114, 506998785360), (-113, 650999326632), (-112, 835899681642), (-111, 1073316437030), (-110, 1378165585295), (-109, 1769599639923), (-108, 2272210915023), (-107, 2917576566965), (-106, 3746242467116), (-105, 4810270544852), (-104, 6176509640735), (-103, 7930795365121), (-102, 10183342823365), (-101, 13075671012045), (-100, 16789493919713), (-99, 21558136926236), (-98, 27681195749722), (-97, 35543358906952), (-96, 45638576230981), (-95, 58601091862020), (-94, 75245291396487), (-93, 96616866639165), (-92, 124058512445418), (-91, 159294283136390), (-90, 204537908280178), (-89, 262631872907895), (-88, 337226000046042), (-87, 433006755227059), (-86, 555991679309032), (-85, 713907447699697), (-84, 916675308009085), (-83, 1177034394333729), (-82, 1511342078640170), (-81, 1940601642283662), (-80, 2491781832358195), (-79, 3199511205588675), (-78, 4108253708953097), (-77, 5275102180497460), (-76, 6773365275383665), (-75, 8697173170102790), (-74, 11167391403746680), (-73, 14339214400510933), (-72, 18411915745590915), (-71, 23641367787251963), (-70, 30356117124094350), (-69, 38978025939287133), (-68, 50048775998358757), (-67, 64263900456004038), (-66, 82516481561000126), (-65, 105953259619969523), (-64, 136046678332955821), (-63, 174687392835456729), (-62, 224303052375642513), (-61, 288010820290966681), (-60, 369813213534686722), (-59, 474849565605508838), (-58, 609718911340606522), (-57, 782894579196518397), (-56, 1005256538275383560), (-55, 1290774945437125922), (-54, 1657387837165002390), (-53, 2128128108228986826), (-52, 2732570580933619816), (-51, 3508690078811954999), (-50, 4505247240474665026), (-49, 5784851965231779220), (-48, 7427896955133635526), (-47, 9537608482929072567), (-46, 12246531706497540314), (-45, 15724857977415141996), (-44, 20191117316806033468), (-43, 25925907826102939904), (-42, 33289524599419805393), (-41, 42744595695106836031), (-40, 54885147298558595979), (-39, 70473924129999770059), (-38, 90490309796643234000), (-37, 116191857742837643894), (-36, 149193298553969887403), (-35, 191567987342779803685), (-34, 245978164771844823940), (-33, 315842215517253983237), (-32, 405549432387121495036), (-31, 520735778908350719202), (-30, 668637975497010655494), (-29, 858548155100796987253), (-28, 1102397652599792555827), (-27, 1415506605235036715647), (-26, 1817546458611168409984), (-25, 2333775848867534398694), (-24, 2996627506797923450973), (-23, 3847745883074151535812), (-22, 4940603510822829248581), (-21, 6343860481673201818957), (-20, 8145678098389329364060), (-19, 10459257714488568310818), (-18, 13429952745090658575412), (-17, 17244400669611710466952), (-16, 22142248755328544799275), (-15, 28431210184464359972277), (-14, 36506396504043609236843), (-13, 46875140982872504342343), (-12, 60188872432829495288851), (-11, 77284042005529209196996), (-10, 99234674239462558883400), (-9, 127419843940198197919672), (-8, 163610318209599982778093), (-7, 210079807013495596135429), (-6, 269747811738183998691282), (-5, 346363046367728152374493), (-4, 444738954937557665364702), (-3, 571056121930968164187919), (-2, 733250574914497105090165), (-1, 941512374991113148383580), (0, 1208925819614629174706176), (1, 1552291479275243623054275), (2, 1993181713497225317264894), (3, 2559295980207661302515373), (4, 3286201087413404085960561), (5, 4219565720585705358272992), (6, 5418029632616370477130853), (7, 6956887756646766010597414), (8, 8932820700578210802100462), (9, 11469968822256819931280171), (10, 14727731496393716651193882), (11, 18910781571522116439200025), (12, 24281924187264548297031164), (13, 31178607822532510105855139), (14, 40034124901070982477406517), (15, 51404833907826755594123853), (16, 66005113278261392267991671), (17, 84752243080641162526072917), (18, 108824034236841023694095831), (19, 139732825906600840783579032), (20, 179420500009678782795863404), (21, 230380482287250724055683806), (22, 295814394765609957241684800), (23, 379833201501144378707377823), (24, 487715484829345785046557983), (25, 626239078633064581994375299), (26, 804106893887968054574069209), (27, 1032493689485983707225359583), (28, 1325748139869703798142796450), (29, 1702294307719194598428651077), (30, 2185789157794309268952836610), (31, 2806608834128385480752872217), (32, 3603757077721196489129095234), (33, 4627315683362356894843794889), (34, 5941590948475071545994113574), (35, 7629153793403816884136303040), (36, 9796027378550199582740847553), (37, 12578348136627443903459817124), (38, 16150918707376530309832958012), (39, 20738190123128988400680179131), (40, 26628363214200304205120024597), (41, 34191495171826072749685985555), (42, 43902748835180874174222668732), (43, 56372245366830379035609849268), (44, 72383395846767981731771547052), (45, 92942120013419994080548439522), (46, 119340044378073685032953177458), (47, 153235650210089623933054944451), (48, 196758469612427330256367029422), (49, 252642875930939323397466857165), (50, 324399874040413738429512189873), (51, 416537683438193102104854419751), (52, 534844972542872452798803751598), (53, 686754538732705454205767327468), (54, 881810282758459819304217579016), (55, 1132266815758466509536888589016), (56, 1453859369905967175666985353502), (57, 1866792383248886784311323932666), (58, 2397008867770653848874797081775), (59, 3077820310243425236951201457240), (60, 3951999506350307859019294012109), (61, 5074467812891202695960104545482), (62, 6515745647916158728941095140518), (63, 8366383020596883826793411185941), (64, 10742648444191158998914049786901), (65, 13793833644882470700989806546731), (66, 17711632993591602334939598470378), (67, 22742186934816807282603838496272), (68, 29201546055368661248463289880789), (69, 37495527341671018914278738503706), (70, 48145210118815733816626970052301), (71, 61819673484331240299380710712231), (72, 79378032005218544294256535110358), (73, 101923410621353621042443651504550), (74, 130872249793319359424684439410873), (75, 168043295073729079803018822443370), (76, 215771861978626077507962602484758), (77, 277056554986595192859075491472720), (78, 355747658462733053233224865010368), (79, 456789035393299151761546086214166), (80, 586528731509272436062920138906012), (81, 753117798875525987832912291124129), (82, 967022395516101941426728253866319), (83, 1241681334348940747463340608389644), (84, 1594350392730789496052372501846136), (85, 2047186427372416263906792051501479), (86, 2628639405444355611924153821587066), (87, 3375239807897505745247021177558798), (88, 4333893700756647334490313935453242), (89, 5564829664994432094009041997059727), (90, 7145382729390780519612777793281682), (91, 9174853036499388505844297034426251), (92, 11780744493239917553439960468787787), (93, 15126775356824201025632045291091337), (94, 19423164030688054093952335597957797), (95, 24939836287898581080084534400689424), (96, 32023383681693031358352791940164890), (97, 41118838575637315592510112785775015), (98, 52797633835798682684180306211621844), (99, 67793503786138202275603844925425245), (100, 87048581947718085114840117052605808), (101, 111772591707495725425516391678110333), (102, 143518848641485997257366073144080844), (103, 184281849429428958443768530247040445), (104, 236622578501610153622596702879561446), (105, 303829404958257797479055465987016598), (106, 390124678303515516914424449199977239), (107, 500930002618842611098624429300544403), (108, 643206855344050816572422718931590158), (109, 825893950449556710135060227665929527), (110, 1060468823865876972916200326985580234), (111, 1361668923448741811092657927772547668), (112, 1748417506822019064894138107220128625), (113, 2245012517741285118682352001212546618), (114, 2882653133561949245605514250164935426), (115, 3701399890988105586004297817660456957), (116, 4752691537353963180298449127799232896), (117, 6102576731639225243074400528875124571), (118, 7835863630711971732745793429603309548), (119, 10061448063533258362701951205767758408), (120, 12919155042260361722145858403073010860), (121, 16588523436391897402327567835937752818), (122, 21300085717647471327783856597877633000), (123, 27349851439086905475351680139159959281), (124, 35117904390421389881046324442650900389), (125, 45092281818111091240325595809386242939), (126, 57899635950901163081917670047393144580), (127, 74344604177924403057326719557762225862), (128, 95460361358044588062412364997651189789)]
/-- `(k, N)`: `log (k/8) ∈ [N/2⁸⁰, (N+1)/2⁸⁰]`. -/
def logGrid : List (Int × Int) := [(1, -2513890570116003723959724), (2, -1675927046744002482639816), (3, -1185749808599205631801746), (4, -837963523372001241319908), (5, -568199522707751149207092), (6, -347786285227204390481838), (7, -161429548272883861317399), (8, 0), (9, 142390952917592460356231), (10, 269764000664250092112816), (11, 384986937901811200437740), (12, 490177238144796850838069), (13, 586942934123201042412046), (14, 676533975099117380002509), (15, 759941238809046942950886), (16, 837963523372001241319907), (17, 911254193990261662320712), (18, 980354476289593701676139), (19, 1045717736078047346209191), (20, 1107727524036251333432723), (21, 1166711213243914230840579), (22, 1222950461273812441757648), (23, 1276689344773072634204949), (24, 1328140761516798092157977), (25, 1377491524700501425545540), (26, 1424906457495202283731954), (27, 1470531714434390552514209), (28, 1514497498471118621322416), (29, 1556920301035317405251176), (30, 1597904762181048184270793), (31, 1637545225612350896179241), (32, 1675927046744002482639815), (33, 1713127699418609292595718), (34, 1749217717362262903640620), (35, 1784261499135368713435233), (36, 1818317999661594942996047), (37, 1851441326988561264648064), (38, 1883681259450048587529099), (39, 1915083695639999134570024), (40, 1945691047408252574752631), (41, 1975542584322493953228372), (42, 2004674736615915472160486), (43, 2033121362483474304878315), (44, 2060913984645813683077556), (45, 2088082000325845035108863), (46, 2114652868145073875524856), (47, 2140652274918627696586793), (48, 2166104284888799333477885), (49, 2191031473570236001324926), (50, 2215455048072502666865447), (51, 2239394955507059754478689), (52, 2262869980867203525051862), (53, 2285897835584329605740306), (54, 2308495237806391793834117), (55, 2330677985310063775190372), (56, 2352461021843119862642324), (57, 2373858497594845438367169), (58, 2394883824407318646571084), (59, 2415549726267058195641818), (60, 2435868285553049425590701), (61, 2455850985462074345836993), (62, 2475508748984352137499148), (63, 2494851974760712322998556), (64, 2513890570116003723959723)]
/-- `I` is consistent with the reference bracket `[N/2⁸⁰, (N+1)/2⁸⁰]`: its lower end is at most the
bracket's upper end, and its upper end at least the bracket's lower end. -/
def okRef (I : DI) (N : ℤ) : Bool := le? (lo I) ((N + 1) / 2 ^ 80) && ge? (hi I) (N / 2 ^ 80)
#guard expGrid.all fun (k, N) => gridPrecs.all fun p => okRef (expI p (ratI ((k : ℚ) / 4) 64)) N
#guard logGrid.all fun (k, N) => gridPrecs.all fun p => okRef (logI p (ratI ((k : ℚ) / 8) 64)) N
-- non-vacuity of the two grid guards: at precision 24 every enclosure has both ends, within 2⁻¹⁰
-- relative of the reference (so `okRef` is not passed by an unbounded interval)
def tight (I : DI) (N : ℤ) : Bool := match lo I, hi I with
  | some l, some u => decide (u - l ≤ (|(N : ℚ)| / 2 ^ 80 + 1) / 2 ^ 10) | _, _ => false
#guard expGrid.all fun (k, N) => tight (expI 24 (ratI ((k : ℚ) / 4) 64)) N
#guard logGrid.all fun (k, N) => tight (logI 24 (ratI ((k : ℚ) / 8) 64)) N

end Risch.Const.Tests
```

## Appendix C: the producer and the mutation spec

### `~/scratch/adr26/producer.py` (untrusted)

```python
"""ADR 0026 draft: the untrusted producer for the constant entries (scratch; not for the repo yet).

For each corpus entry id: `e` is the corpus's own JSON tree (corpus/explog_excluded.json, field
`expr`), and `G` is Rubi's antiderivative (the corpus record's `rubi_antiderivative`, else the Rubi
line) put through the same sympy -> JSON-tree step as scripts/make_expcorpus.py (`sugar_tree`).
Both trees are written as Lean `Sugar` terms (the rules of Scripts/ExpCorpus.lean's `parseSugar`)
and go through the library's `desugar` (a parse error stops the run: N-1). The sample point `x₀`
(v2) is the first of `CANDIDATES` where both trees read finitely (`num`, a float heuristic; the
Lean run certifies every condition). Writes one Lean file per entry to ~/scratch/adr26/v2runs/.

Usage: ~/venvs/risch/bin/python -I producer.py ID...
"""
import json
import sys
from pathlib import Path

ROOT = Path.home() / "scratch/wt-spike-interval-arithmetic"
sys.path.insert(0, str(ROOT / "scripts"))
import make_expcorpus as M  # noqa: E402
from sympy import sympify  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

LEAN = Path.home() / "scratch/adr26/lean"
RUNS = Path.home() / "scratch/adr26/v2runs"
RUBI = Path.home() / "scratch/exit/rubi"


def lean_q(s):
    if "/" in s:
        p, q = s.split("/")
        return f"(({p} : ℚ) / {q})"
    return f"(({s} : ℚ))"


def sugar(j):
    """JSON tree -> Lean `Sugar` text (Scripts/ExpCorpus.lean, parseSugar)."""
    if isinstance(j, str):
        return ".x" if j == "x" else f'(.num "{j}")'
    if isinstance(j, (int, float)):
        return f'(.num "{j}")'
    op, args = j[0], j[1:]
    if op in ("+", "*"):
        c = ".add" if op == "+" else ".mul"
        acc = sugar(args[0])
        for a in args[1:]:
            acc = f"({c} {acc} {sugar(a)})"
        return acc
    if op == "-":
        return f"(.sub {sugar(args[0])} {sugar(args[1])})"
    if op == "/":
        return f"(.div {sugar(args[0])} {sugar(args[1])})"
    if op in ("neg", "inv", "sqrt", "exp", "log"):
        return f"(.{op} {sugar(args[0])})"
    if op == "^":
        base, c = args
        if isinstance(c, str) and c != "x":
            try:
                from fractions import Fraction
                Fraction(c)
                return f"(.pow {sugar(base)} {lean_q(c)})"
            except ValueError:
                pass
        return f"(.powE {sugar(base)} {sugar(c)})"
    return f'(.fn "{op}" {sugar(args[0])})'


def num(j, x0):
    """Untrusted float reading of a JSON tree at x = x0, or None where a condition fails (a log,
    sqrt or non-integer-power base not clearly positive; a divisor not clearly nonzero). Only a
    search heuristic for the sample point: the Lean run certifies every condition itself."""
    import math
    from fractions import Fraction
    def go(j):
        if isinstance(j, str):
            return x0 if j == "x" else float(Fraction(j))
        if isinstance(j, (int, float)):
            return float(j)
        op, args = j[0], [go(a) for a in j[1:]]
        if any(a is None for a in args):
            return None
        if op == "+": return sum(args)
        if op == "*": return math.prod(args)
        if op == "-": return args[0] - args[1]
        if op == "neg": return -args[0]
        if op in ("/", "inv"):
            d = args[-1]
            return None if abs(d) < 1e-3 else (args[0] / d if op == "/" else 1 / d)
        if op in ("log", "sqrt"):
            return None if args[0] < 1e-3 else (math.log(args[0]) if op == "log" else math.sqrt(args[0]))
        if op == "exp": return math.exp(args[0]) if args[0] < 700 else None
        if op == "^":
            b_, c = args
            if c == int(c) and isinstance(j[2], str) and j[2] != "x":
                if c < 0 and abs(b_) < 1e-3: return None
                return b_ ** int(c)
            return None if b_ < 1e-3 else b_ ** c
        return None
    try:
        return go(j)
    except (OverflowError, ValueError, ZeroDivisionError):
        return None


CANDIDATES = ["2", "3", "5/2", "1/2", "7", "-2", "-1/2"]


def sample_point(etree, Gtree):
    """The first candidate where both trees read finitely (untrusted; v2's witness `x₀`)."""
    from fractions import Fraction
    for c in CANDIDATES:
        if num(etree, float(Fraction(c))) is not None and num(Gtree, float(Fraction(c))) is not None:
            return c
    return CANDIDATES[0]


def rubi_line(source):
    fname = source.split(", ")[1]
    lineno = int(source.rsplit("line ", 1)[1])
    return open(RUBI / fname, encoding="utf-8").read().splitlines()[lineno - 1].strip()


def main(ids):
    ex = {e["id"]: e for e in json.load(open(ROOT / "corpus/explog_excluded.json"))}
    inc = {e["id"]: e for e in json.load(open(ROOT / "corpus/explog.json"))}
    for i in ids:
        ent = ex.get(i) or inc[i]
        p = M.split_top(rubi_line(ent["source"]))
        F = parse_mathematica(p[3])
        Gtree = M.sugar_tree(sympify(str(F), locals={"x": M.x}, evaluate=False))
        etree = ent["expr"]
        x0 = sample_point(etree, Gtree)
        body = (f'#eval runOne "{i}" (P {sugar(etree)})\n  (P {sugar(Gtree)}) {lean_q(x0)}\n')
        src = (LEAN / "Draft.lean").read_text() + (LEAN / "Prelude.lean").read_text() + \
            "open Risch.Const.T in\n" + body
        (RUNS / f"{i}.lean").write_text(src)
        print(i, "| x0:", x0, "| e:", json.dumps(etree), "| G:", json.dumps(Gtree))


if __name__ == "__main__":
    main(sys.argv[1:])
```

### `~/scratch/adr26/lean/Prelude.lean` (the corpus runner's printing, appended after the draft; v2: fails closed on a parse error, N-1)

```lean

namespace Risch.Const.T
open Risch Risch.Build Risch.Const Risch.Interval
def kindC {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → String
  | .integral _ _ _ _ _ p _ =>
    -- re-review N-1: the answer's statement, with the witness's interval (x₀, p)
    s!"integral: e = G′ wherever G's conditions hold, including the certified interval around x₀ = {x₀} (radius 2^-{p}, prec {p})"
  | .refused w => "refused: " ++ w
/-- Fails closed (review N-1): a parse error stops the run instead of reading `0`. -/
def P (s : Sugar) : Except String Expr := match desugar s with
  | .ok p => .ok p.expr
  | .error m => .error s!"parse error: {m}"
def n (s : String) : Sugar := .num s
def pw (a b : Sugar) : Sugar := .powE a b
def eE : Sugar := .exp (n "1")
def scs (e G : Expr) : String :=
  s!"realOnly={(sideConds e G .realOnly).length} structural={(sideConds e G .structural).length} openC={(sideConds e G .openC).length} fromE={(sideConds e G .fromE).length}"
def runOne (name : String) (e? G? : Except String Expr) (x₀ : ℚ) : IO Unit := do
  match e?, G? with
  | .ok e, .ok G =>
    let t0 ← IO.monoMsNow
    let k := kindC (integrateC e G x₀)
    IO.println s!"{name}: {k} [{scs e G}] {(← IO.monoMsNow) - t0} ms"
  | .error m, _ | _, .error m => throw (IO.userError s!"{name}: {m}")
end Risch.Const.T
```

### `~/scratch/adr26/mutants.json`

```json
{
 "draft": "/home/claude/scratch/adr26/lean/Draft.lean",
 "tests": [
  "/home/claude/scratch/adr26/lean/Tests.lean"
 ],
 "helpers": [
  "ratI_mem"
 ],
 "equivalent": {
  "V5": "invariant: expPt's lower bound starts at dDown(s − r) > 0 (|z| ≤ 1/2, so s − r > 0) and dDown of a square is ≥ 0, so 0 < lh.1 fails only when lh.1 = 0, where both branches give 0 (review v2 L-1). The check stays: it makes expI_mem's proof local (v1 review L-1)",
  "V6": "invariant: sqrtI's u starts at B > 0 and moves only to dDown of a midpoint of nonnegative ends, so 0 ≤ u always (review v2 L-1). The check stays: it makes sqrtI_mem's proof local (v1 review L-1)",
  "R4": "invariant: u moves only when m² > b, and B² > b (B = 2^(⌊L/2⌋+1), L ≥ log₂ num + 2), so b ≤ u² always (review v2 L-1). The check stays, as V6's"
 },
 "required": {
  "M25": {
   "statements": [
    "expI_mem"
   ],
   "hypothesis": "expI_mem's proof needs exp z ≤ s + r (Real.exp_bound's remainder |z|ⁿ(n+1)/(n!·n)) before the outward rounding. Not found by a grid search: the review's (about 18,000 dyadic points × 12 precisions, exact port against mpmath) and the grid guard's (257 points × precisions 0–8, 24); not shown invisible"
  },
  "R7": {
   "statements": [
    "integrateC_nonvacuous"
   ],
   "hypothesis": "review M-3: KC6's model (ofFamilies) needs the w of the non-constant steps ℚ-independent for injectivity; buildC never produces two dependent non-constant steps on the corpus or the guards (it rewrites exp(2x) as (exp x)², log(x²) as 2·log x), so famOK's w check is reached only by a hand-built St"
  }
 },
 "mutants": [
  {
   "name": "M1 nzB: E b − 1 structural for any b",
   "old": "r == 1 || (r == -1 && match b with | .rat q => q ≠ 0 | _ => false)",
   "new": "r == 1 || r == -1"
  },
  {
   "name": "M2 nzB: no E b + 1 rule",
   "old": "r == 1 || (r == -1 && match b with | .rat q => q ≠ 0 | _ => false)",
   "new": "(r == -1 && match b with | .rat q => q ≠ 0 | _ => false)"
  },
  {
   "name": "M3 logLinNZ: ≠ 0 for ≠ 1",
   "old": "(l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod ≠ 1",
   "new": "(l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod ≠ 0"
  },
  {
   "name": "M4 logLinNZ: no common denominator",
   "old": "rk.2 ^ ((N : ℚ) * rk.1).num",
   "new": "rk.2 ^ rk.1.num"
  },
  {
   "name": "M5 inAB: any rational multiple",
   "old": "| .mul (.rat q) a => q.den == 1 && inAB a",
   "new": "| .mul (.rat q) a => inAB a"
  },
  {
   "name": "M6 inAB: every rational in A",
   "old": "  | .rat q => q == 0\n",
   "new": "  | .rat _ => true\n"
  },
  {
   "name": "M7 inPB: positive rationals in P",
   "old": "def inPB : Expr → Bool\n  | .exp _ => true",
   "new": "def inPB : Expr → Bool\n  | .exp _ => true\n  | .rat q => decide (0 < q)"
  },
  {
   "name": "M8 nzB: any rational nonzero",
   "old": "  | .rat q => q ≠ 0\n  | .mul a b => nzB a && nzB b",
   "new": "  | .rat _ => true\n  | .mul a b => nzB a && nzB b"
  },
  {
   "name": "M9 classify: no fromE class",
   "old": "if c ∈ e.conditions then .fromE\n  else if structOK c",
   "new": "if structOK c"
  },
  {
   "name": "M10 classify: open conditions read as real-only",
   "old": "else if closedB (condArg c) then .realOnly",
   "new": "else if true then .realOnly"
  },
  {
   "name": "M11 checkRealAt: nonzero always certified",
   "old": "| .nonzero a => posB (evalIAt prec X a) || negB (evalIAt prec X a)",
   "new": "| .nonzero _ => true"
  },
  {
   "name": "M12 posB: 0 ≤ a for 0 < a",
   "old": "| some a => decide (0 < a) | none => false",
   "new": "| some a => decide (0 ≤ a) | none => false"
  },
  {
   "name": "M13 invI: inverts an enclosure containing 0",
   "old": "if 0 < a ∨ b < 0 then Interval.Icc",
   "new": "if True then Interval.Icc"
  },
  {
   "name": "M14 evalIAt: negative zpow without the inverse",
   "old": "else invI prec ((evalIAt prec X a).pow k.natAbs)",
   "new": "else (evalIAt prec X a).pow k.natAbs"
  },
  {
   "name": "M15 sideConds: e's conditions for G's",
   "old": "  G.conditions.filter fun c => classify e c = k",
   "new": "  e.conditions.filter fun c => classify e c = k"
  },
  {
   "name": "M16 famOK: no θ independence",
   "old": "  indep s.T.theta all && indep s.T.w ncs &&",
   "new": "  indep s.T.w ncs &&"
  },
  {
   "name": "M17 famOK: rational logs not checked for dependence",
   "old": "       | some q => q ≠ 0 && !expSpan q (qs.take i)",
   "new": "       | some q => q ≠ 0"
  },
  {
   "name": "M18 famOK: non-rational constant logs allowed",
   "old": "    ratLogs.all (·.isSome) &&",
   "new": ""
  },
  {
   "name": "M19 decideC: a constant log is always a new step",
   "old": "        match constLogRel s v with\n        | some k => pure (.rw 1 k)\n        | none => pure .gen",
   "new": "        pure .gen"
  },
  {
   "name": "M20 decideC: a constant exp is always a new step",
   "old": "        match thetaRel s v with\n        | some k => pure (.rw 1 k)\n        | none => pure .gen",
   "new": "        pure .gen"
  },
  {
   "name": "M21 decideC: no exp remainder",
   "old": "            match thetaRel s (v - combZ (vecOf k s.n) s.T.theta) with\n            | some k' => pure (.rw 1 (addL k k'))\n            | none => throw r",
   "new": "            throw r"
  },
  {
   "name": "M22 decideC: no log remainder",
   "old": "            match constLogRel s (v / radProd (vecOf k s.n) s.T.rad) with\n            | some k' => pure (.rw 1 (addL k k'))\n            | none => throw r",
   "new": "            throw r"
  },
  {
   "name": "M23 checkRealAt: logArg needs only nonzero",
   "old": "  | .logArg a => posB (evalIAt prec X a)\n",
   "new": "  | .logArg a => posB (evalIAt prec X a) || negB (evalIAt prec X a)\n"
  },
  {
   "name": "M24 precs: one coarse precision",
   "old": "def precs : List ℕ := [24, 64, 160]",
   "new": "def precs : List ℕ := [24]"
  },
  {
   "name": "M25 expPt: Taylor remainder dropped (upper)",
   "old": "(dUp (s + r) (prec + 8)).toRat)",
   "new": "(dUp s (prec + 8)).toRat)"
  },
  {
   "name": "M26 logLoPt: lower bound read from exp's lower bound",
   "old": "      if (expPt m prec).2 ≤ a then (m, lu.2) else (lu.1, m)) (-B, B)).1",
   "new": "      if (expPt m prec).1 ≤ a then (m, lu.2) else (lu.1, m)) (-B, B)).1"
  },
  {
   "name": "M27 checkRealAt: expArg refused",
   "old": "  | .expArg _ => true\n\n/-- **I9.** The checker for closed",
   "new": "  | .expArg _ => false\n\n/-- **I9.** The checker for closed"
  },
  {
   "name": "M28 buildC: ADR 0008's visitOrder (no constant logs first)",
   "old": "  dedupKeep (pre ++ pre2 ++ visitOrder e)",
   "new": "  visitOrder e"
  },
  {
   "name": "M29 visitOrderC: tallest constant log first",
   "old": "(cl.mergeSort fun a b => a.1 ≤ b.1)",
   "new": "(cl.mergeSort fun a b => b.1 ≤ a.1)"
  },
  {
   "name": "M30 visitOrderC: no exp reordering",
   "old": "  dedupKeep (pre ++ pre2 ++ visitOrder e)",
   "new": "  dedupKeep (pre ++ visitOrder e)"
  },
  {
   "name": "R1 logHiPt: upper bound read from exp's upper bound",
   "old": "      if a ≤ (expPt m prec).1 then (lu.1, m) else (m, lu.2)) (-B, B)).2",
   "new": "      if a ≤ (expPt m prec).2 then (lu.1, m) else (m, lu.2)) (-B, B)).2"
  },
  {
   "name": "R2 expPt: squaring rounds the lower bound up",
   "old": "(if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,",
   "new": "(if 0 < lh.1 then (dUp (lh.1 * lh.1) (prec + 8)).toRat else 0,"
  },
  {
   "name": "R3 invI: rounds inward",
   "old": "Interval.Icc (dDown (1 / b.toRat) prec) (dUp (1 / a.toRat) prec)",
   "new": "Interval.Icc (dUp (1 / b.toRat) prec) (dDown (1 / a.toRat) prec)"
  },
  {
   "name": "R4 sqrtI: upper bound not verified",
   "old": "if 0 ≤ u ∧ b ≤ u * u then (u : WithTop Dyadic) else ⊤",
   "new": "(u : WithTop Dyadic)"
  },
  {
   "name": "R5 piI: upper bound below pi",
   "old": "(dUp 3.14159265358979323847 prec)",
   "new": "(dUp 3.14159265358979323845 prec)"
  },
  {
   "name": "R7 famOK: no independence of the non-constant w",
   "old": "  indep s.T.theta all && indep s.T.w ncs &&",
   "new": "  indep s.T.theta all &&"
  },
  {
   "name": "R10 halvings: |z| up to 2",
   "old": "def halvings (y : ℚ) : ℕ := Nat.log2 (Int.natAbs (⌈|y|⌉)) + 2",
   "new": "def halvings (y : ℚ) : ℕ := Nat.log2 (Int.natAbs (⌈|y|⌉))"
  },
  {
   "name": "R11 expI: lower bound 1 when unbounded below",
   "old": "      | none => ((0 : Dyadic) : WithBot Dyadic))\n    (match hi? I with\n      | some b => (dUp (expPt",
   "new": "      | none => ((1 : Dyadic) : WithBot Dyadic))\n    (match hi? I with\n      | some b => (dUp (expPt"
  },
  {
   "name": "R13 dUp: no step (rounds down)",
   "old": "  if l.toRat = q then l else l + Dyadic.step prec",
   "new": "  l"
  },
  {
   "name": "V1 integrateC: only the real-only conditions checked at the sample point (v1)",
   "old": "                (e.conditions ++ G.conditions).all (checkRealAt p (nearI x₀ p))) with",
   "new": "                (sideConds e G .realOnly).all (checkRealAt p (nearI x₀ p))) with"
  },
  {
   "name": "V2 integrateC: e's own conditions not checked",
   "old": "                (e.conditions ++ G.conditions).all (checkRealAt p (nearI x₀ p))) with",
   "new": "                G.conditions.all (checkRealAt p (nearI x₀ p))) with"
  },
  {
   "name": "V3 nearI: the point only (no neighbourhood)",
   "old": "Interval.Icc (dDown (x₀ - 1 / 2 ^ prec) prec) (dUp (x₀ + 1 / 2 ^ prec) prec)",
   "new": "Interval.Icc (dDown x₀ prec) (dUp x₀ prec)"
  },
  {
   "name": "V4 evalIAt: x read as unbounded (X ignored)",
   "old": "  | .x => X\n  | .rat q => ratI q prec",
   "new": "  | .x => Interval.univ Dyadic\n  | .rat q => ratI q prec"
  },
  {
   "name": "V5 expPt: no positivity check before squaring (L-1)",
   "old": "(if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,",
   "new": "((dDown (lh.1 * lh.1) (prec + 8)).toRat,"
  },
  {
   "name": "V6 sqrtI: no 0 ≤ u check (L-1)",
   "old": "if 0 ≤ u ∧ b ≤ u * u then (u : WithTop Dyadic) else ⊤",
   "new": "if b ≤ u * u then (u : WithTop Dyadic) else ⊤"
  },
  {
   "name": "V7 nzB: inverse needs a structural argument (v1; N-2)",
   "old": "  | .inv _ => true ",
   "new": "  | .inv a => nzB a "
  },
  {
   "name": "V8 nearI: radius 1 (a neighbourhood wider than the schedule's)",
   "old": "Interval.Icc (dDown (x₀ - 1 / 2 ^ prec) prec) (dUp (x₀ + 1 / 2 ^ prec) prec)",
   "new": "Interval.Icc (dDown (x₀ - 1) prec) (dUp (x₀ + 1) prec)"
  }
 ]
}
```
