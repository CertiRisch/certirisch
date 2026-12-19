# ADR 0008: tower construction, from an exp/log expression to a regular tower

**Date:** 2026-11-08 (v1, v2); 2026-11-09 (v3, sign-off)
**Status:** **signed off by the lead, 2026-11-09**, in full: the `κ = −1` rule was confirmed
the same day ("Sign-off record" below). v3 answers the re-review
(`notes/reviews/2026-11-09-adr8-v2.md`; "Changes in v3"). S3 is done and approved (merge
`6e2ec91`); the build continues with S1, S2, S4, S5 in this order, each merged through
`scripts/ci_local/gate_merge.sh` (lead, 2026-11-09).
- **v2 answers the review of v1** (`notes/reviews/2026-11-08-adr8.md`: H-1, M-1 to M-4, L-1 to
  L-6, the S3 proofs). What changed, finding by finding: "Changes in v2" below. v1 was `5bc7bd4`.
- **The Lean draft:** `~/scratch/adr8/Draft.lean` (Appendix A, verbatim). It compiles against
  `main` at `ba1996f`; the staged statements end in `sorry`.
- **Its tests:** `DraftTests.lean` (Appendix B) and the path test `DraftPathTest.lean` (Appendix C).
- **The S3 core, machine-checked** (the reviewer's, adopted with attribution): `S3Log.lean`,
  `S3Exp.lean` (Appendix E).
- **The prototype** (`notes/research/tower-construction-proto.py`, untrusted, SymPy): extended on
  this branch with ADR 0008's mode (`--adr8`: no rescaling, base-first order) and its negative
  control (`--no-base-first`). Commands and outputs: Appendix D.
- **Branch:** `adr8-towers` (worktree `~/scratch/wt-adr8`), from `origin/main` `ba1996f`.

**Inputs:**
- the scoping note `notes/research/tower-construction-scope.md` (on `main` since `258e33b`);
- **the lead's decisions of 2026-11-08** (that note, §6, "Decisions"). They override §3.3–3.6 of
  the note where they differ: the exp/log structure is the meaning (1); untrusted builder,
  verified checker (2); positivity conditions in the output (3); **rescaling deferred**, the two
  genuine entries recorded under rule 14 (4); the real model is a separate ADR (5); transcendental
  constants deferred, number-field constants a separate question (6);
- the lead's brief for this ADR (2026-11-08): definitions and headline statements for sign-off,
  the constant blindness of realizations, the base-generator-first order, the two rescaling
  entries under rule 14, the S3 embedding-lemma timebox first, stages with stop triggers,
  estimates, and the pre-sign-off checklist.

## Summary

- **What it adds.** An expression type `Expr` and its meaning in **exp/log structures** (D1, D2);
  a certificate of **witnesses only** and a verified checker that **computes the tower and every
  value from the expression** (D3, D4); five checked **reports** (D5, D6); an untrusted builder
  (D7); and `integrateExpr`, which runs `risch` on the computed tower (D8).
- **The constant blindness of realizations is handled by the meaning, not by the tower.** A
  generator's value is pinned by the functional equations of `E` and `Lg` (`E(a+b) = E a·E b`,
  `E∘Lg = id`, `Lg∘E = id`), not only by its derivative. The checker decides each rewrite as an
  exact identity in `Lvl` (`u = ∏ρᵏ`, `a = Σkθ`), so `log(2x) ↦ log x` fails (`2x ≠ x`) where a
  realization would accept it. The embedding lemma (S3) needs **nothing about `L`'s constants**:
  transcendence comes from the regularity of the computed tower.
- **Two changes from the scoping note, both found while drafting** (details below):
  1. **Log rewrites need `N = 1` too** (the note allowed rational `r`). With `N ≥ 2` the sign of
     the root is lost: `log(−(x+1)) + log(x+1)` over `log((x+1)²)` checks, yet is defined in no
     structure. The prototype reproduces this. **No corpus entry needs an `N ≥ 2` log rewrite**
     (measured). Such steps become a checked **log pair** report.
  2. **The base-first order is a "free reading", not syntax.** Grouping `exp` subterms by a
     syntactic rational factor misses `x/2` and R-exp-1161; reading each argument with its inner
     `exp`/`log` subterms as free variables, and grouping by a rational ratio, removes all 24
     order artifacts. Measured on both corpus files: **166 of 173 accepted entries build; the 7
     others are the 5 known preprocessing entries and R-exp-1183/1184** (the lead's count), with
     towers and values identical to the rescaling prototype's on all 166.
- **Rule 14.** R-exp-1183 and R-exp-1184 go from `integral` (SymPy's tower `eˣ`) to a checked
  **exp pair** report. Not a flip between `integral` and `notElementary`; recorded below. One
  excluded entry, R-exp-1223, changes report class (the prototype's `algebraic` label to exp pair).
- **Stages.** After sign-off, **the S3 embedding-lemma timebox runs first** (3 days, T1; its core
  is already machine-checked), then S1, S2, S4, S5, S6. Estimate: **central guess about 3,500
  lines and 4–6 calendar weeks**; range 1,500–8,600 lines (both directions: "Estimates").
- **Checklist:** items 1–7, run on v3 (below). The draft compiles with 19 `sorry`s, all on staged
  statements; **112 + 7 `#guard`s pass** (239 s and 45 s interpreted), with four negative
  controls; the failure-site check passes (17 rows) and its negative control fails. No
  stand-ins.

## Sign-off record (lead, 2026-11-09)

The lead's brief of 2026-11-09, after the re-review: fix M-1, M-2, L-1 to L-4, N-1 to N-3, then
record sign-off of the following. **Signed off:**
- **Definitions D1–D8** (Appendix A, v3), **with M-1's `checkReport` rule** (the `κ`
  rule below, confirmed).
- **The provenance bodies** `visitOrder`, `decide`, `build` (re-review M-2; as P11b's `coreG` and
  the others were, 2026-11-05). Their correctness is **not** needed for soundness: every
  certificate the checker accepts gives a true answer (`repOf_sound`, `report_sound`,
  `report_undefined`, `ran_sound`). They fix only *which* true answer `integrateExpr` gives, and so
  where every cited sub-problem comes from (rule 9c). A change to them needs sign-off. The rest
  of D7 (`ratOf`, `freeVal`, `elPos`, `logSig`, `genAt`, `liftK`, `dedupKeep`, `powRatio`,
  `groupBases`) stays untrusted helpers. (When the builder lands in `Risch/` in S5, CLAUDE.md's
  sign-off list gains these three names, as it lists P11b's.)
- **All statements** (the table "Statements for sign-off"), including the body equations
  (`integrateExpr_ran`, `integrateExpr_ran_build`, `integrateExpr_report_build`,
  `build_rep_order`, `build_report_order`), totality (`integrateExpr_ne_failed`), `ran_sound`,
  `e2eModel`, `ran_no_flip`, and `report_undefined` as extended in v3.
- **The stages, with their timeboxes and stop triggers** ("Stages, stop triggers": T0–T7, with
  T2b new in v3).

**The `κ` in M-1's rule: confirmed and signed off (lead, 2026-11-09, after the sign-off
above).** The rule is **`κ = −1`, any `N`**: `checkReport` gives a `logConst` claim with `κ = −1`
the kind `undefined` (`if κ = -1 then .undefined else .logConst`), and `report_undefined` covers
it. It replaces the brief's "`κ < 0` and `N = 1`" (the re-review's recommendation), **which was
false for `κ ≠ −1`**: `logNegTwo_defined` (proved, standard axioms) gives an exp/log structure
on `ℚ(x)` with `X′ = 1` in which `log(−2)` is defined (`negTwo`: `A = ℤ`, as constants, and
`E n = (−2)ⁿ`), so `report_undefined` extended to `κ = −2` would be a false statement. The
re-review's proof supports exactly `κ = −1` (`uᴺ` and `∏ρᵏ` are in `P`, so `−1` would be too,
against `neg_one_not_mem_P`). Other `κ < 0` stay `logConst`. With this, all of D5 is signed off.

## Changes in v3 (the re-review)

| finding | change |
|---|---|
| **M-1** `κ = −1` `logConst` reports are vacuous | `checkReport` gives kind `undefined` to a `logConst` claim with `κ = −1` (any `N`); `report_undefined` (kind `undefined` ⇒ `¬Defined`) covers it, docstring extended. **The reviewer's `Neg1.lean` is adopted** with attribution: `ExpLog.E_neg_mul`, `div_mem_P`, `neg_one_not_mem_P`, `log_add_log_neg_undefined`, `log_neg_one_undefined` (proved, standard axioms). **New:** `negTwo` and `logNegTwo_defined` (proved), which show the rule cannot cover every `κ < 0` (sign-off record). `#guard`s: `log(−1)` and `log x + log(−x)` are `undefined`; `log(−2)` and `log x + log(−2x)` stay `logConst`. A failure-site row. The scoping note's line 743 (and its `κ < 0` row) now agree, and the constants record says no `ExpLog` has `−1 ∈ P` |
| **M-2** the builder is named by signed-off statements | `visitOrder`, `decide`, `build` are **provenance bodies** in the sign-off list; docstrings say so |
| **L-1** the reason for "a missed group costs a pair" | fixed: four causes, and a missed group can cost a `logConst`; follow-ups for S5 (sort the signature; signed `a` in `powRatio`) |
| **L-2** `nonzero a` | "not identically zero on `I` (`a ≠ 0` in `L`)" |
| **L-3** `IsRegularTower.of_snoc` exists | struck from "What remains for `extend_step`" |
| **L-4** the builder's cost at `Lvl 3` | an S5 risk, with the stop trigger T2b |
| **N-1** `Draft_neg.lean` | a one-line rename now |
| **N-2** one `all` guard | the guard compares the list of failing probes, with their outputs, with `[]` |
| **N-3** test time | S2's plan: three test files, BUDGET entries, `Lvl 3` inputs out of the parallel phase |

## Changes in v2 (the review of v1)

| finding | change |
|---|---|
| **H-1** a trivial `integrateExpr` satisfied every statement | **Body equations** `integrateExpr_ran_build` (`ran` → `build e = .rep c`), `integrateExpr_report_build` (`report` → `build e = .report w`), and the order, `build_rep_order` / `build_report_order` (`visitOrder` is `build`'s order); **totality** `integrateExpr_ne_failed`. All for sign-off, proofs staged (S5, S6). **Writing the totality test found a v1 bug:** `log 2 + e¹ + e²` answered `failed` (below, "The cited position") |
| **M-1** the output's conditions were incomplete for the real model | `Expr.conditions` (D2) lists a `Cond` for every `inv`, negative `zpow`, **`exp`** and `log` subterm, and `defined_iff_conditions` says they are exactly `Defined`. Real-model reading: `exp` arguments analytic on `I`, `log` arguments analytic and positive. "`A` is everything" is gone. Control: `exp(1/x)` (`#guard`s) |
| **M-2** complex functions are a model | the scoping note corrected (§2.5, §3.2, and a dated correction under decision 6 for the constants question); D2's docstring names both models |
| **M-3** non-vacuity and certificate independence argued, not stated | `ran_sound` (E2E for **any** checked certificate), `e2eModel` (the existence half), and `ran_no_flip` (no `integral`/`notElementary` disagreement between certificates). "Never vacuous" and "checked controls" now say "once S1 proves `towerModel`" |
| **M-4** the "computed" citation was chosen by the visits | the cited position is now an explicit, checked **witness** (`ReportCert.pos`, `citable`); `integrateExpr`'s citation is computed by the body equations. A4, D5 and the 9c table reworded |
| **L-1** `algebraic` could mislabel | renamed **`rootOverLog`**; its docstring says what it is and is not (`exp(½·log(x²)) = ±x` is `rootOverLog`, now a `#guard`) |
| **L-2** S3 | the reviewer's cores adopted (Appendix E); the timebox shortened to **3 days**; risk lowered |
| **L-3** estimates widened only upward | both directions, with a central guess |
| **L-4** corpus records | `H-exp-x-plus-logx(-ne)` and the 5 sugar entries recorded under rule 14 / T3 |
| **L-5** logs in post-order | **log groups** in `visitOrder` (`powRatio`, `groupBases`); `log(x³) + log(x²) + log x` and `log((log x)²) + log(log x)` now build (`#guard`s, with `baseFirst := false` controls) |
| **L-6** nits | `no_hom_charP` (any `p > 0`) replaces `no_hom_charTwo`; `ExprResult.Holds` of `unknown` now carries `risch_unknown_sound`'s claim; the test time is load-dependent (both runs reported) |

**The cited position (found in v2).** v1's checker computed the cited position as the first
position, in index order, that is unvisited and whose children are visited (`citedPos`). The
builder visits in `visitOrder`, which is not index order, and stops where `decide` reports. On
`log 2 + e¹ + e²` it visits `1, e¹` first (the base of the group `e¹, e²`), reports `expConst` at
`e¹` (position 3), and v1's checker cites position 0 (the literal `2`, also citable), where an
`expConst` report does not fit: **`integrateExpr` answered `failed`**. The review's 15 totality
probes did not hit this shape (a citable position of lower index than the base). v2 makes the
position a checked witness: `checkReport` requires it to be unvisited with visited children
(`citable`), so a certificate can cite any frontier subterm (as v1's could, through its visits;
M-4), and `build_report_order` fixes `integrateExpr`'s citation to the next position of
`visitOrder e`. The input is now a permanent test in both test files.

## Context

- `risch` (ADR 0005–0007) takes a **tower** `T` and an element `f : Lvl n`. Today towers come
  from SymPy's `DifferentialExtension` through `scripts/make_expcorpus.py`, unverified, with
  branch-free rewrites, and with `log 2` introduced silently (scoping note §1.1).
- ADR 0006 gave an exact regularity check with witnesses (`checkTower`, `spanQ`, `stepFrom`).
  Lean has no expression type and no meaning for expressions (§1.2).
- A realization fixes each generator only up to an additive (log) or multiplicative (exp)
  constant, so "some realization sends the tower element to the expression" accepts
  `log(2x) ↦ log x`, which is wrong by `log 2` (§1.3; the note's example
  `eˣ/x − eˣ/(x + log(2x) − log x)` is `0` or not elementary depending on it).

## Decisions proposed

- **A1. `Expr`** (D1): `x`, rationals, `+ · −`, inverse, integer powers, `exp`, `log`. Sugar
  stays in the parser (S6, untrusted).
- **A2. The meaning is an exp/log structure** (D2; lead's decision 1). `Expr.eval` is total,
  `Expr.Defined` collects the side conditions. **The conditions** (`Expr.conditions`, v2) are one
  per `inv`, negative `zpow`, `exp` and `log` subterm, and are part of the output (decision 3): in
  the real model on an interval `I`, divisors are not identically zero on `I` (`a ≠ 0` in `L`;
  `1/x` on `I ∋ 0` is defined, and a caller who wants a pointwise meaning restricts `I`), `exp`
  arguments are analytic on `I`, `log` arguments are analytic and positive on `I` (review M-1;
  re-review L-2).
- **A3. The certificate carries witnesses only** (D3; rule 9c). It is a visiting order of
  `e.subterms` with, at each `exp`/`log` position, `gen` or `rw 1 k`. **The checker computes the
  tower**: a `gen` at `exp a` adds the step `exp (value of a)`, at `log u` the step
  `log (value of u)`. So the scoping note's separate witnesses "the tower", "the values `R`" and
  "the step citations" are gone: all three are computed. Every identity is decided exactly in
  `Lvl`; regularity by `checkTower` (S6).
- **A4. Five checked reports** (D5, D6): `undefined`, `logConst` (`log κ`), `expConst` (`e^q`),
  `expRoot` (a root over a log step, or an exp pair), `logRoot` (a log pair). **The cited
  position is a witness** (v2), checked to be unvisited with all children visited; the relation
  is checked there and is true wherever it is cited. **`integrateExpr`'s citation is computed**
  from `e`: the builder's, by the body equations (`integrateExpr_report_build`,
  `build_report_order`). The report's **kind is computed** from the checked data (`rootOverLog`
  iff some log step has `N ∤ kⱼ`, otherwise `expPair`).
- **A5. Rescaling deferred** (decision 4) and **log rewrites with `N = 1` only** (new, below). A
  rewrite is `rw 1 k`; `N ≥ 2` is a report.
- **A6. The builder is untrusted search** (D7; decision 2): the structure-theorem witnesses
  (`spanQ` on the step targets, `denL`, `ratOf` for `q`, `κ`), and the **base-generator-first
  order** for `exp` and (v2) `log` subterms (below). It advances with the checker's own step
  function, so its output is the checker's input by construction; the checker still re-checks
  everything. Untrusted does not mean unstated: `integrateExpr`'s body equations fix the builder
  as the source of every witness it uses, and totality says the builder's witnesses always pass
  (H-1).
- **A7. `integrateExpr`** (D8): build, check, then `risch` on the computed tower and value. Its
  answer means the expression's value in the structure (E2E).
- **A8. Not in this ADR:** the real-analytic model (S7, a separate ADR; decision 5),
  transcendental and number-field constants (decision 6), rescaling (decision 4), completeness of
  the reports (S8). (Builder totality, optional in v1, is now stated: H-1.)

## The constant blindness of realizations, and how the design handles it

**The problem** (scoping note §1.3). A realization `ρ` of a tower fixes `ρ(t)` only by its
derivative: `ρ(t)′ = ρ(u)′/ρ(u)` (log) or `ρ(t)′ = ρ(b)′·ρ(t)` (exp). `log x` and `log(2x)` have
the same derivative, so the map `t₂ ↦ t₁` commutes with `D`, and a realization-based meaning
accepts `log(2x) = log x`.

**What pins the constants here.**
1. **The meaning (D2).** `E` and `Lg` are functions, tied by `E(a+b) = E a·E b`, `E(Lg p) = p`,
   `Lg(E a) = a`. From these, `Lg(uv) = Lg u + Lg v` on `P` (`Lg_mul`, proved), so `Lg(2X) = Lg X`
   would force `E 0 = 2`, while `E 0 = 1` (`E_zero`, proved). The derivative law is one axiom
   among them, not the definition of the value.
2. **The checker decides rewrites as identities, not as derivative equations.** At a `log` rewrite
   it checks `u = ∏ρⱼ^{kⱼ}` in `Lvl` (the derivative relation `u′/u = Σkⱼwⱼ` alone would accept
   `u = 2x` over `ρ = x`); at an `exp` rewrite, `a = Σkⱼθⱼ` (the derivative relation alone accepts
   `a = x + 1` over `θ = x`). The forgeries `log(2x) = t₁` and `e^{x+1} = t₁` are rejected
   (Appendix B, "Forged representation certificates").
3. **The embedding (S3, Rep) sends each generator to the value of its cited subterm** in the
   structure, `tᵢ ↦ E(value of a)` or `Lg(value of u)`, not to "some antiderivative". The
   representation theorem then says `φ(value) = eval` for **every** subterm.
4. **Regularity is checked in `Lvl`, where the constants are computable**, not in `L`, whose
   constants are unknown. The embedding lemma uses only that: if the new generator's value `y`
   were algebraic over `φ(Lvl k)`, the coefficients of its minimal polynomial would give a new
   constant of `Lvl (k+1)` (`D(t − v) = 0` for log, `D(tᴺ/z) = 0` for exp, the shapes of
   ADR 0006's `stepFrom`). So **no hypothesis on `L`'s constants** appears in Rep. Constants enter
   only in the end-to-end theorem, which needs a realization for `notElementary`.

**What it does not do.** It does not decide whether a constant that arises is rational: `log 2 ∉
ℚ` and `e ∉ ℚ` are facts about the model (scoping note §2.2). A report states the relation
(`E c = κ`, `κ ≠ 1`), which is all the abstract structure can say; in the trivial structure
`log 2` is simply undefined. **Controls:** the checker forgeries are evaluated (`#guard`s); the
semantic control `logTwo_not_forced` (a structure with `Lg 2 ≠ 0`) is **stated, and checked only
once S1 proves it** (the review checked it on paper: `ℚ(x, t₁, t₂)`, `t₁ = log x`, `t₂′ = 0`,
`E(a t₁ + b t₂) = xᵃ2ᵇ`).

## The visiting order: base generator first

**Why.** Without rescaling, the order in which `exp` subterms become generators decides whether
an expression builds. With `e^{2x}` met before `eˣ`, the generator `e^{2x}` cannot express `eˣ`
(`eˣ = (e^{2x})^{1/2}`), and the step is an exp pair. 24 of the 26 accepted corpus entries that
hit a rescale are such order artifacts (§6, decision 4).

**The rule (D7, `visitOrder`; untrusted).**
1. Read every `exp` argument **freely**: each `exp`/`log` subterm inside one becomes an
   independent generator of `Lvl m` (`freeVal`, `elPos`).
2. **Exp groups:** the `exp` subterms whose free arguments differ by a nonzero rational factor
   (`spanQ` on the one-element family; exact).
3. **Log groups** (v2, review L-5): the `log` subterms with the same **signature** (`logSig`: the
   `exp`/`log` subterms inside the argument), whose arguments, read freely over that signature,
   are related by `vᵇ = κ·uᵃ`, `κ ∈ ℚ`, `1 ≤ a, b ≤ 4` (`powRatio`: a bounded search, exact at
   each candidate); the factor is `a/b`.
4. In each group of two or more, the member with the smallest absolute factor is the **base**
   (`groupBases`).
5. Visit each base's subterms first (children first; bases in position order), then all
   positions in post-order, each once.

**Cost (measured on the draft, interpreted).** The first version read **every** `exp`/`log`
subterm as a generator, so `e^x·e^{x²} + e^{x+x²}` was read in `Lvl 3`, and `spanQ` there took
625 s (and 480 s for `e^{2x·log x} + e^{x·log x}`), against about 20 s for the rest of that
input's build and check. **v1 reads only the subterms inside `exp` arguments** (`elPos`): none
for the first input, one (`log x`) for the second. **v2's log groups had the same problem:**
reading every `log` argument over all `exp`/`log` subterms inside `log` arguments took 363 s for
`visitOrder` alone on `log(eˣ) + exp(log x) + log(log x)` (`Lvl 2`, about 4 s per `ratOf`), and
66 s on `exp(log(x+1) − log x)`. Grouping only within a signature, each read in `Lvl` of the
signature's size, takes 65 ms and 1.2 s on them. **A missed group costs a report, never a wrong
answer**, because the order is a witness and every checked certificate gives a true answer
(`ran_sound`, `ran_no_flip`). Groups are missed (re-review L-1) when: a cancellation hides a
generator; the signature lists the same subterms in another order (`log((log x·eˣ)²) +
log(eˣ·log x)`); an `exp` rewrite inside changes it (`log(x²e^{2x}) + log(x eˣ)`); or `powRatio`'s
bounded search (`b ≤ 4`, positive exponents) misses the relation (`log(x⁵) + log x`,
`log(x⁻²) + log x`). The cost can be a `logConst` as well as a pair (`log(2x²) + log(x + 0·eˣ)`).
**Follow-ups for S5, both cheap:** sort the signature; let `powRatio` take a signed `a` with
`|b| ≤ 4`. This is untrusted code, so the change needs no proof; it is a T2-type finding for S5,
where the builder's cost is measured on the corpus.

**Why the checker needs no change.** It accepts any order in which children come before
parents. The order is a witness; correctness never depends on it.

**Alternatives tried, measured on both corpus files (Appendix D):**

| rule | accepted entries that build (of 173) | pair reports among accepted | defect |
|---|---|---|---|
| post-order (no base-first) | 142 | 26 | the 24 artifacts |
| syntactic factor (`as_coeff_Mul`) | 165 | 3 | misses `x/2`, `2x + 2` and R-exp-1161 (`e^{2x·log x}`) |
| restart: move the pairing subterm first | 162 | 6 | cycles on `e^{6x}, e^{5x}, …, eˣ` (S-hexp-ratexp) |
| **free reading, smallest factor first (proposed)** | **166** | **2** (R-exp-1183/1184) | — |
| with rescaling (the scoping prototype) | 168 | 0 | rescaling deferred |

- The proposed rule's 166 towers and values are **identical** to the rescaling prototype's
  (`diff` empty outside R-exp-1183/1184).
- **Not covered:** proportionality visible only through exp/log identities (e.g. `exp(log x)` and
  `x` inside arguments). Such a case builds a pair report, never a wrong answer.
- **Logs (v2).** v1 visited `log` subterms in post-order, so `log(x²) + log x` was a log-pair
  report. v2 groups them (rule 3; the lead's direction on the review's L-5). No corpus entry
  needed it (0 entries with an `N ≥ 2` log rewrite), so the corpus numbers above are unchanged
  (prototype re-run, Appendix D). A log group cannot always avoid a pair: in `log(x²) + log(x³)`
  the base is `log(x²)` and `log(x³) = (3/2)·t₁` is a log pair, because `log x` is not a subterm.

## Rule 14: the changed expectations

**R-exp-1183, R-exp-1184** (`e^{3x}/(e^{2x} + 1)` and `e^{3x}/(e^{2x} − 1)`; lead's decision 4):

| | old | new | why |
|---|---|---|---|
| tower | SymPy's `eˣ` (`integer_powers` picks the common base) | none: report | the base `eˣ` is not a subterm; `e^{3x}` and `e^{2x}` need a rescaled generator, which ADR 0008 defers |
| answer | `integral` | **checked `expPair` report** at `e^{3x}`: the base-first order visits `e^{2x}` (factor 2/3) first, so `t₁ = e^{2x}` and `(e^{3x})² = t₁³` | |

- **Not a flip between `integral` and `notElementary`**, in either direction: the entries lose
  their answer (a coverage loss of 2/173). So rule 14's stop does not apply; this is the record.
- **When it takes effect:** only when the corpus is built from expressions (S6). The corpus runner
  keeps SymPy's towers until then, and those entries keep `integral`.
- Shape tests: `e^{3x}/(e^{2x} ± 1)` report `expPair` at `e^{3x}` (Appendix B and C).

**Also recorded** (no answer changes):
- **R-exp-1223** (excluded, `e^{3x}/√(16e^{2x} + 25)`): the rescaling prototype reported
  `algebraic`; ADR 0008's builder stops earlier, at the exp pair `e^{3x}, e^{2x}`. Still excluded.
- **The scoping note's example** `log(x+1)` over `log(x²+2x+1)` (§2.3, "rewrite (rational r)"):
  a rewrite in the scoping prototype; v1 made it a checked `logPair` report (`N = 1` for log
  rewrites, below); **v2's log groups make it a rewrite again** (`log(x+1)` is the base,
  `log(x²+2x+1) = 2t₁`). No corpus entry.
- **`H-exp-x-plus-logx` and `H-exp-x-plus-logx-ne`** (review L-4): their hand towers are
  `log x, exp(x + t₁)`, made to exercise exp over log. From the expressions `x·eˣ` and `eˣ/x` the
  builder gives the tower `eˣ` (prototype): the answers are unchanged, but the entries' purpose is
  lost. **S6 encodes them as `exp(x + log x)`** in the expression corpus; the builder then gives
  the hand tower (`1 + 1/x ∉ ℚ·(1/x)`, so `gen`). If it does not, that is a T3 stop.
- **The 5 preprocessing entries** (R-exp-302, a float; R-exp-1128, R-log-403, R-log-408,
  R-log-423, hyperbolic functions) build only if S6's sugar handles them. **If it does not, each
  is a T3 stop** ("any other entry that loses its answer").

**Changed test expectations, v1 → v2** (the draft's own tests; none is an `integral` ↔
`notElementary` flip):

| test | v1 | v2 | why |
|---|---|---|---|
| `shape (log(x²) + log x)` | `report logPair at 3` | `ok n=1` | log groups (L-5); the v1 order is kept as the `baseFirst := false` control |
| `shape (log((x+1)²) + log(x+1) + log(−(x+1)))` | `report logPair at 5` | v2: `report logConst at 8` (`κ = −1`); **v3: `report undefined at 8`** | log groups visit `log(x+1)` first; v3: `κ = −1` is `undefined` (re-review M-1; defined nowhere); the v1 order is the control |
| `shape (log x + log(−x))` (v3) | `report logConst at 3` (v1, v2) | `report undefined at 3` | re-review M-1: `−1 ∉ P` |
| every `chkR` | `⟨visits, claim⟩` | `⟨visits, pos, claim⟩`, same answers | the cited position is a witness (M-4) |
| `chkR e₁` with `2x` unvisited | `rejected: … does not fit the cited node` (cited `2x`) | `rejected: the cited position is visited, out of range, or has a child not visited` (cites `log 2x`) | the same certificate, cited explicitly |
| `chkR e₅` with `x − x` unvisited | `rejected: … does not fit` | the same, at `pos = 2` | |
| kinds | `algebraic` | `rootOverLog` | L-1 |

**Refresh after known debt 53 (2026-12-19).** Known debt 53 (closed by merge `3910303`) made P9's
divide/SPDE loop store each level's coefficients in arrays in compiled code (proved `@[csimp]` lemmas; no
definition, statement or proof changed). Re-run on `main` after that merge (no lock; the lead asked for the
refresh, 2026-12-19), one entry changes in each of three records, and it is not a flip between `integral` and
`notElementary`:

| record (runner) | entry | old | new | check |
|---|---|---|---|---|
| `corpus/explog_expr_results.json`, `EXPLOG_EXPR.md` (`run_expr_corpus.py`, full run) | `S-issue23948` | timeout (300 s) | `integral` | SymPy check passes |
| `corpus/explog_results.json`, `.csv`, `EXPLOG_TRIAGE.md` (`run_expcorpus.py --only S-issue23948 --secs 600`, which updates that row) | `S-issue23948` | timeout (600.09 s) | `integral` (10.56 s) | independent check passes; criterion met |
| `corpus/speccorpus_results.json`, `SPECCORPUS.md` (`run_speccorpus.py --jobs 8`, full run) | `S-issue23948` | risch, spec, pert: timeout | all three `integral` (P11b) | 246 certificates re-checked; problems 0 |

The other 296 entries of the expression corpus and 172 of the specification corpus are unchanged (answers,
towers, obligations; times aside). `S-issue23948`'s expected answer was `integral` (verified), so the new answer
is the expected one: a gain, not a changed expectation.

## Log rewrites need `N = 1`: the sign of a root (new)

- **Found while stating the formal model (S1).** Over the tower `log((x+1)²)`, both `log(x+1)`
  and `log(−(x+1))` satisfy `u² = ρ` with `κ = 1`, so the note's rule rewrites both to `t₁/2`.
  But in any exp/log structure, `Lg(−(x+1)) = Lg(x+1)` forces `−(x+1) = x+1`: the expression
  `log((x+1)²) + log(x+1) + log(−(x+1))` is **defined in no structure**, and Rep would hold only
  vacuously while the builder answers `ok`.
- **Why `N = 1` fixes it.** With `N = 1`, every log argument is exactly `∏ρⱼ^{kⱼ}`, so the
  subgroup they generate is `⟨ρ⟩`, which contains no constant but `1` (a product `∏ρᵐ` that is
  constant has `Σmⱼwⱼ = 0`, so `m = 0` on a regular tower). Then the formal model
  (`A = ℤ-span θ`, `P = ⟨ρ⟩`) exists for **every** checked certificate (`towerModel`, stated):
  **once S1 proves it**, Rep is never vacuous on a checked certificate. (The review checked the
  statement on paper; the ℚ-independence of the `wⱼ` it needs is not in the library yet.)
- **With `N ≥ 2`** the step is a checked `logRoot` report (`uᴺ = ∏ρᵏ`, and
  `N·Lg u = Σkθ`): honest, and deferred like the exp pair.
- **Cost: none on the corpus** (instrumented prototype: 0 of 297 entries meet an `N ≥ 2` log
  rewrite; Appendix D). The prototype's own example with the sign conflict builds `ok` with
  rescaling, which is the defect; the draft reports it (`undefined`, `κ = −1`, with v3; `logPair`
  in v1's order), and a forged `rw 2` certificate is rejected (Appendix B).

## Definitions for sign-off (Lean text: Appendix A)

| | names | what |
|---|---|---|
| D1 | `Expr`, `Expr.subterms` (with `post`, `ins`), `Expr.children` | expressions; subterms children first, syntactically deduplicated, `e` last: the index set of every citation |
| D2 | `ExpLog`, `Expr.eval`, `Expr.Defined`, `Expr.LocalOK`, `Cond`, `Expr.conditions`, `Cond.Holds` | the meaning (v2: `conditions` replaces `obligations`, M-1): `A : AddSubgroup L`, `P : Set L`, `E`, `Lg`; 7 laws (`P_ne_zero`, `E_mem`, `Lg_mem`, `E_add`, `E_Lg`, `Lg_E`, `deriv_E`); `deriv_Lg`, `Lg_mul`, `E_zero` derived |
| D3 | `Ann`, `RepCert` | witnesses: `(position, plain | gen | rw N k)` in visiting order |
| D4 | `St`, `visitOne`, `walk`, `regularB`, `RepOut`, `repOf` (helpers `vecOf`, `combZ`, `posOf`) | the checker: computes tower and values; exact identities; `checkTower` |
| D5 | `Report`, `ReportCert` (v2: with `pos`), `ReportKind` (v2: `rootOverLog`), `ReportOut`, `citable` (v2; replaces `citedPos`), `checkReport` (helpers `gcdL`, `Tower.isLog`) | the five reports; the cited position a checked witness; the kind computed |
| D6 | `IsRep`, `ReportOut.Holds` | what a representation and a report claim |
| D7 | `ratOf`, `freeVal`, `elPos`, `genAt`, `liftK`, `dedupKeep`, `powRatio`, `groupBases`, `visitOrder`, `decide`, `build`, `BuildOut` | the builder (**untrusted**: its code is not for sign-off, decision 2; but `integrateExpr`'s body equations and totality, which name it, are) |
| D8 | `ExprResult`, `integrateExpr`, `ExprResult.Holds` | the answer for an expression, and what it means |

**Notes on the definitions:**
- **`ExpLog` is smaller than the scoping note's sketch.** `deriv_Lg` is derived from `deriv_E` and
  `E_Lg`, and `P` needs no group structure (`Lg_mul` holds without it). `P = E(A)` follows from
  `E_mem` and `E_Lg`; `P` is kept as a field for readability.
- **No divisibility clause in `Defined`** (decision 4 removes it with rescaling).
- **`Ann.rw` keeps `N`**, though only `N = 1` passes: a forged `N` is then visible and rejected
  (Appendix B), and lifting the restriction later changes the checker, not the format.
- **Exponent lists must have exactly the current level's length** (rule 9b: no trailing entries).
- **Reports require `gcd(N, k) = 1`**, so a root report cannot be manufactured from a rewrite by
  doubling (`e^{2x}` over `eˣ` as `(e^{2x})² = t₁⁴`: rejected).
- **v2's definition changes** (all pre-sign-off): `ReportCert.pos` and `citable` (M-4, and the
  totality bug); `Cond`, `conditions` (M-1); `ReportKind.rootOverLog` (L-1); `ExprResult.Holds`
  of `unknown` (L-6). `ExpLog`, `Expr`, `eval`, `Defined`, `RepCert`, `repOf` are unchanged.

## Statements for sign-off (Appendix A)

| | name | statement (informal) | proof status |
|---|---|---|---|
| S3a | `exists_base` | `X′ = 1`, char 0: `x ↦ X` is a differential embedding of `ℚ(x)` | `sorry` (S3) |
| **S3** | `extend_step` | **the embedding lemma**: over `T.snoc s` regular, a value `y` with the step's law (`y′ = φ(u′)/φ(u)`, or `y ≠ 0`, `y′ = φ(b′)·y`) extends `φ` by one level; no hypothesis on `L`'s constants | `sorry` (**S3, the timebox**) |
| **Rep** | `repOf_sound` | **the headline**: a checked certificate gives a regular tower, a value for every subterm, and in every `ExpLog` structure (char 0) where `e` is defined at `X` with `X′ = 1`, a differential embedding sending every value to its subterm's value and the top value to `e`'s | `sorry` (S4) |
| R-u | `report_undefined` | a checked report of kind `undefined` (a zero argument, or, **v3**, a `logConst` claim with `κ = −1`): `e` is defined in no structure | `sorry` (S5) |
| R | `report_sound` | every other checked report's relation holds wherever `e` is defined (`logConst`: a constant `c ∈ A`, `E c = κ ≠ 1`; `expConst`: `E q`, `q ≠ 0`; `expRoot`, `logRoot`: `N`-th power relations, `N ≥ 2`); the tower is regular | `sorry` (S5) |
| — | `logConst_ne_zero` | `E c = κ ≠ 1` gives `c ≠ 0` | **proved** |
| M-1 (v3) | `ExpLog.E_neg_mul`, `ExpLog.div_mem_P`, `ExpLog.neg_one_not_mem_P`, `log_add_log_neg_undefined`, `log_neg_one_undefined` | `P` is closed under quotients; `−1 ∉ P` (char 0); `log u + log(−u)` and `log(−1)` are defined nowhere (the re-review's `Neg1.lean`, adopted) | **proved** |
| M-1 (v3) | `negTwo`, `logNegTwo_defined` | an exp/log structure on `ℚ(x)`, `X′ = 1`, with `log(−2)` defined: why only `κ = −1` is `undefined` | **proved** |
| 9c | `integrateExpr_ran` | body equation: `ran`'s answer is `risch` on the computed tower and value | `sorry` (S6; expected `rfl`-level) |
| **H-1** | `integrateExpr_ran_build`, `integrateExpr_report_build` | body equations (v2): `ran`'s certificate is `build e`'s (`build e = .rep c`); a report's is `build e`'s (`build e = .report w`) | `sorry` (S6; `rfl`-level) |
| **H-1** | `build_rep_order`, `build_report_order` | body equations of the order (v2): a built representation visits exactly `visitOrder e`; a built report visits a prefix of `visitOrder e` and cites its next position | `sorry` (S5; induction on `build.go`) |
| **H-1** | `integrateExpr_ne_failed` | **totality** (v2): `integrateExpr e ≠ .failed m` for every `e`, `m` | `sorry` (S5: `ratOf` on a regular prefix, `gen` iff `spanQ = none` vs `checkTower`, `visitOrder` children-first and complete, the report at the builder's position) |
| **M-3** | `ran_sound` | E2E for **any** checked certificate (v2): `risch` on its tower and value gives an answer that holds | `sorry` (S6) |
| **M-3** | `e2eModel` | E2E's existence half (v2): for every checked certificate, E2E's hypotheses are satisfiable with `e` defined (the tower model base-changed to `ℚ̄`) | `sorry` (S1, S6) |
| **M-3** | `ran_no_flip` | certificate independence (v2): two checked certificates never give `integral` and `notElementary` | `sorry` (S6; from `ran_sound`, `e2eModel`, `HasElementaryIntegral.anyConstants`) |
| **E2E** | `integrateExpr_sound` | if `L`'s constants are an algebraically closed `C`, and `L` is generated over `C` by `X` and the subterms' values, then in every structure where `e` is defined, `integrateExpr e`'s answer holds (`integral`: `HasElementaryIntegral L (e.eval S X)`; `notElementary`: `¬ HasElementaryIntegralAnyConstants`; reports: R, R-u) | `sorry` (S6) |
| S1 | `towerModel` | **non-vacuity**: for every checked certificate, the formal model on the tower's own field makes `e` defined with the computed value | `sorry` (S1) |
| S1 | `logTwo_not_forced` | the axioms do not force `log(2x) = log x` | `sorry` (S1) |
| — | `ExpLog.trivial`, `expLog_nonempty`, `E_zero`, `Lg_mul`, `deriv_Lg` | consistency of the axioms; derived laws | **proved** |
| — | `no_hom_charP` | no ring hom `ℚ(x) → F` when `F` has characteristic `p > 0` (why Rep needs `CharZero`; v2 generalizes v1's `ZMod 2`) | **proved** |
| — | `Expr.defined_iff` | `Defined` is the local condition at every subterm | `sorry` (S1) |
| **M-1** | `Expr.defined_iff_conditions` | `Defined` iff every listed condition holds (v2): the output's conditions are complete | `sorry` (S1) |

**Notes on the statements:**
- **`[CharZero L]` in Rep and the reports is needed, not decoration**: a field of characteristic
  `p` with `X′ = 1` carries the trivial structure, in which `e = x` is defined, and no ring hom
  `ℚ(x) → L` exists (checklist item 2).
- **The end-to-end theorem's `hgen`** is the realization's generation condition, stated on `e`
  alone (computed from `e`, rule 9c). The real model is not generated by finitely many functions;
  S7 must restrict to the generated differential subfield and complexify. An alternative, for the
  lead: state E2E with an explicit sub-structure. Not proposed: it needs a `Differential` on an
  `IntermediateField`, which the library does not have.
- **The tower is witness-dependent; the answer that matters is not.** Two valid certificates can
  give different towers for the same `e` (the review's `eˣ/x + 0·e^{−x}`, over `eˣ` or over
  `e^{−x}`: both checked, `notElementary` on both). Every statement holds for **any** certificate
  that passes (`ran_sound`, rule 9c), and `unknown`'s cited questions are `risch`'s own on the
  computed tower (`integrateExpr_ran`; ADR 0007 H-B9). **`ran_no_flip`** (v2) says two checked
  certificates never give `integral` and `notElementary`; `unknown` or a report against an answer
  is incompleteness, not a contradiction. The builder's tower is pinned by the body equations.
- **The conditions** (v2, M-1). `Expr.conditions e` lists one `Cond` per `inv`, negative `zpow`,
  `exp` and `log` subterm; `defined_iff_conditions` says `Defined` is exactly that list. **`A` is
  not everything in the real model**: there `L` is the fraction field of the real-analytic
  functions on `I`, `A` the functions analytic on `I` and `P` the positive ones, so `exp(1/x)` is
  undefined on an `I ∋ 0`. v1's text said "`A` is everything" and listed only the `log`
  arguments; that was wrong (no soundness impact: the statements assume `Defined`). A model with
  `A = L` exists (a Hardy field of germs at `+∞`), but it changes "on an interval" to
  "eventually"; not proposed.
- **`ExprResult.Holds` of `unknown`** (v2, L-6) carries `risch_unknown_sound`'s claim: if no cited
  question holds, `e`'s value has no elementary integral even with new constants.

## The embedding lemma (S3): the argument, and the timebox

**The argument** (our reading; Bronstein's Thms 5.1.1/5.1.2, which the scoping note cites for it,
are **unverified**: not read for this ADR). Let `K₀ = φ(Lvl k)`, a differential subfield of `L`
(φ commutes with `D`). Suppose the new value `y` is algebraic over `K₀`, with monic minimal
polynomial `p = Yᵈ + a_{d−1}Y^{d−1} + … + a₀` (coefficients pulled back to `Lvl k`).
- **log** (`y′ = η := φ(u′/u)`): differentiating `p(y) = 0` gives `p^D(y) + η·p′(y) = 0`, a
  polynomial of degree `< d` in `y`, so it is identically `0`. Its `Y^{d−1}` coefficient:
  `a_{d−1}′ + d·η = 0`, so `u′/u = D(−a_{d−1}/d)` in `Lvl k`, and `t − (−a_{d−1}/d)` is a new
  constant of `Lvl (k+1)`: not regular. (This is the "trace argument" of the scoping note; no trace
  is needed.)
- **exp** (`y′ = β·y`, `β := φ(b′)`, `y ≠ 0`): `p^D(Y) + βY·p′(Y) − dβ·p(Y)` has degree `< d`
  and vanishes at `y`, so it is `0`: `aᵢ′ = (d − i)·β·aᵢ` for all `i`. `y ≠ 0` and minimality give
  `a₀ ≠ 0`, so `a₀′/a₀ = d·b′`, and `tᵈ/a₀` is a new constant of `Lvl (k+1)`: not regular
  (ADR 0006's S0c/S0e shapes: `D_expWitness_eq_zero`, `expWitness_not_rat`).
- **The extension** once `y` is transcendental: the library's `ratFuncLift` and
  `ratFuncLift_deriv` (`Risch/Monomial/Lift.lean`, T5) already lift a transcendental element with
  the right derivative to a differential map out of `K(t)`, through `Frac.toRF`
  (`Risch/Tower/ModelOver.lean`'s `emb_D` does the same move for the model).
- **The base** (S3a): an algebraic `X` over `ℚ` has `X′ = 0` (minimal polynomial, char 0), so
  `X′ = 1` makes `X` transcendental.

**Why this lowers the risk the note rated "high".** The note expected a trace-commutes-with-`D`
lemma that might be missing from Mathlib. The argument above needs only polynomial
differentiation (`Polynomial.derivative`, the coefficient derivation that `Lift.lean` already
uses through `Differential.deriv_aeval_eq_implicitDeriv`) and minimal polynomials over a field.

**The core is machine-checked (v2; the reviewer's proofs, adopted with attribution, Appendix
E).** `s3_log_core` (`y` integral over `K` with `y′ = η ∈ K` gives `∃ v, v′ = η`, char 0; 56
lines) and `s3_exp_core` (`y ≠ 0` integral with `y′ = β·y` gives `d ≥ 1`, `a ≠ 0` with
`a′ = d·β·a`; 52 lines): Mathlib only, `Differential.deriv_aeval_eq_implicitDeriv`,
`minpoly.degree_le_of_ne_zero`, `minpoly.coeff_zero_ne_zero`; standard axioms. **What remains for
`extend_step`** (the review's list): make `L` a `Lvl k`-algebra through `φ` (not the subfield
`φ(Lvl k)`, which would need a `Differential` on a subfield); pull the new constant `t − v` or
`tᵈ/a` into `Lvl (k+1)` (ADR 0006's `D_expWitness_eq_zero`, `expWitness_not_rat`; a log analogue
may need writing); and the transcendental extension through `ratFuncLift` / `Frac.toRF`.
("Regular `T.snoc s` ⇒ regular `T`" is `IsRegularTower.of_snoc`, `Risch/Tower/Regular.lean`: the
first review's item, struck in v3 per the re-review's L-3.)

**The timebox (T1), first after sign-off.**
- **3 calendar days** (v1: one week; the review: "one calendar week is generous", ADR 0006's
  T0–T3 took an afternoon against 10 days), from the adopted cores: exp step first, then log, then
  the base and the extension.
- **Stop and report** if: the prototype passes 600 lines; it needs a Mathlib piece we do not
  have; or the minimal-polynomial argument needs a hypothesis on `L` (e.g. on its constants) that
  Rep does not have. Report what is proved, the line count and a re-estimate for S4.
- **Why first:** Rep, R and E2E all go through it, and it is the only stage whose difficulty is
  unknown. Everything else is bookkeeping on checked identities.

## Stages, stop triggers

The scoping note's stages, reordered so that **S3 comes first**:

| order | stage | content |
|---|---|---|
| 0 | **S0** | this ADR: definitions, statements, checklist; **sign-off** |
| 1 | **S3** | **the embedding lemma**, timeboxed (T1, 3 days): `extend_step`, `exists_base`, from the adopted cores (Appendix E) |
| 2 | S1 | `Expr`, `ExpLog` into `Risch/Build/`; `defined_iff`, `defined_iff_conditions`; `towerModel` (the formal model, non-vacuity; with the ℚ-independence of the `wⱼ`); `logTwo_not_forced`; `e2eModel`'s model half |
| 3 | S2 | the checker into the library (`repOf`, `checkReport`); the tests of Appendix B as `Test/Build*.lean`, **split in three** (forgeries; shapes and changed expectations; totality probes), each with a `scripts/run_tests.py` BUDGET entry of about 2× its measured time, `Lvl 3` inputs out of the parallel phase (re-review N-3); the corpus cost run (T2) |
| 4 | S4 | `repOf_sound` (Rep): the induction over the visits, with the level bookkeeping (values move up with `Lvl.up`, as in `St.push`) |
| 5 | S5 | the builder into the library; `report_undefined`, `report_sound`; `build_rep_order`, `build_report_order`, `integrateExpr_ne_failed` (totality; the re-review's proof route, item 1); the L-1 follow-ups; CLAUDE.md lists the provenance bodies. **Risk:** the builder's cost at `Lvl 3` (re-review L-4: 7,389 s for three `#eval`s that build level-3 towers; a sweep chunk of sums of two small terms did not finish in an hour). Stop trigger T2b |
| 6 | S6 | `integrateExpr`, `integrateExpr_ran`, `integrateExpr_ran_build`, `integrateExpr_report_build`, `ran_sound`, `integrateExpr_sound`, `e2eModel`, `ran_no_flip`; the parser (JSON with `exp`/`log` nodes, sugar with obligations); `make_expcorpus.py` emits expressions; compare with the SymPy towers on all 297 entries (T3) |
| — | S7 | the real-analytic model: **a separate ADR** (decision 5) |
| — | S8 | report completeness (Kummer theory; `e^q`, `log κ ∉ ℚ` in the model): optional research |

**S3 status (2026-11-09): done, inside the timebox (day 1 of 3), no stop trigger hit.**
`Risch/Build/EmbedCore.lean` (119 lines: the review's cores, moved unchanged) and
`Risch/Build/Embed.lean` (165 lines): `StepLaw`, `extend_step` and `exists_base`, whose statements
are the signed-off text (checked whitespace-normalized against Appendix A), plus
`not_log_antiderivative`, `not_exp_power`, `stepLaw_transcendental` and the generic lift
`exists_fracLift`. Standard axioms only. Sanity tests in `Test/BuildEmbed.lean` (73 lines):
non-vacuity on `ℚ(x)` and `ℚ(x)(log x)`, `StepLaw` rejects `y = 0` for exp, and a negative
control: on the irregular `ℚ(x)(e⁰)` the law holds for `y = 1`, but no extension exists. Against the
estimate: 284 library lines against the central guess of 400 (low 200). One surprise: the base
case needed the lift stated over a generic `K`, because `RatFunc ℚ` has two `ℚ`-algebra
structures that are not definitionally equal. No hypothesis on `L`'s constants was needed.

**S1 status (2026-11-09): done, no stop trigger hit.** `Risch/Build/Expr.lean` (519 lines): D1–D2
moved unchanged (the signed-off text appears verbatim, checked by substring against Appendix A),
with `Expr.defined_iff` and `Expr.defined_iff_conditions` proved (through `allSub`, the subterm
list without deduplication), and the draft's proved lemmas (`ExpLog`'s derived laws, `trivial`,
`expLog_nonempty`, the re-review's `Neg1.lean` lemmas, `negTwo`, `logNegTwo_defined`,
`logConst_ne_zero`, `no_hom_charP`). `Risch/Build/Model.lean` (423 lines): `ofFamilies`, the
exp/log structure of two families `θ, ρ` (`A = ℤ-span θ`, `P = {∏ ρᵏ}`, `E(Σ kθ) = ∏ ρᵏ`), with
the seven laws proved; `w_indep` (the `wⱼ` are ℚ-independent on a regular tower, from ADR 0006's
`stepCheck_spec`); **the tower model `towerExpLog`** (T4 does not fire: `ExpLog` has the model);
and **`logTwo_not_forced`, proved** (`ofFamilies` on `ℚ(x)(log x)(e⁰)` with `θ = (t₁, t₂)`,
`ρ = (x, 2)`). Standard axioms only. Tests: `Test/BuildModel.lean` (122 lines): `subterms` and
`conditions` evaluated; `log x` and `exp(log x)` defined in the tower model with values `t` and
`x`; negative controls: `log 2` undefined over `ℚ(x)(log x)`, `log x` and `exp x` undefined over
`ℚ(x)`, `exp 1` undefined in the trivial structure. **One item moves to S2:** `towerModel`'s
statement names `repOf` (D4), so its last step, that every value a checked certificate computes
is the model's value of its subterm, lands with the checker. 942 library lines against S1's
central guess of 600 (high 1,500). `e2eModel` is S6's, outside this build's scope (S1, S2, S4,
S5).

**S2 status (2026-11-09): done; T2 fired as first written, and does not fire as revised.**
`Risch/Build/Check.lean` (827 lines: D3–D6 moved unchanged, checked by substring against
Appendix A; the walk induction; **`towerModel`, proved**, the item moved from S1),
`Risch/Build/Builder.lean` (204 lines, D7 unchanged) and `Risch/Build/Integrate.lean` (63 lines,
D8): 1,094 library lines against S2's central guess of 400 (high 1,000), most of it the draft's
executable text and `towerModel`'s proof. Standard axioms only. Tests: Appendix B split in three
(`Test/BuildShapes.lean`, `Test/BuildForgeries.lean`, `Test/BuildTotality.lean`) and Appendix C as
`Test/BuildPath.lean`, guards unchanged; measured alone under the lock (`lake env lean`, 3.3 GB
peak each): 81 s, 5 s, 154 s, 44 s; BUDGET entries 180, 60, 330, 90 s. No single totality probe
passes 120 s (the slowest visible one 16 s; the file's whole run is 154 s).
**The cost run (T2)**: `lake exe expcorpus adr8` (native) on the 169 + 87 expressions
`notes/research/adr8-exprs.py` emits from `corpus/explog.json` and the excluded entries (4 + 37
skipped: functions other than exp/log), 300 s per entry: 166 `ok`, 89 checked reports, 1 timeout
(`S-issue23948`, a large rational function; the phase that ran out is not known). **T2 fires**:
`repOf` takes more than 10× `checkTower` on 123 of the 255 checked entries (`checkTower` floored
at 1 ms); 53 of them take at least 100 ms, and one more than 1 s: `S-hexp-logx2`, `repOf` 10,319 ms
against `checkTower` 4 ms (level 2, a large polynomial times logs). On the level-3 entries the
ratio is about 4× (`H-unknown-T4b`: 9,272 against 2,486 ms). The draft builder also passes T2b's
60 s on five excluded entries (`R-log-457` 200 s, `R-exp-1142` 83 s, `R-exp-1054` 81 s,
`R-exp-1239` 56 s, `R-exp-1234` 55 s; all `rootOverLog` reports); T2b is S5's trigger, for S5's
builder. Raw output: `~/scratch/adr8/cost/*_t2.jsonl`.
**T2 revised (lead, 2026-11-09, signed off)**: T2 fires only if `repOf` takes over 1 s **and**
over 25% of `risch`'s time on the same input. Why: the ratio against `checkTower` overstated the
user-visible cost; `S-hexp-logx2`'s check is 10 s against `risch`'s 213 s. Under the revised rule
T2 does not fire: six entries pass 1 s, against `risch`'s recorded times (`ours.secs` in
`corpus/explog_results.json`, run of 2026-11-07): `S-hexp-logx2` 10.3 s of 213 s (4.8%),
`H-unknown-T4b` 9.3 of 44 s (21%), `H-unknown-T4` 8.9 of 44 s (20%), `R-exp-1161` 7.8 of 95 s
(8.1%), `H-nested-exp` 5.3 of 82 s (6.5%), `R-exp-1198` 4.2 of 79 s (5.3%). The excluded entries
have no `risch` time, and none passes 1 s (largest 504 ms). **`S-issue23948`** is an existing
`risch` timeout (`timeout at 120.11 s` in the same results), not investigated. **Follow-up for
P14** (`notes/p14-slow-inputs.md`): faster power checks in `repOf`.

**S4 status (2026-11-09): done, no stop trigger hit.** `Risch/Build/Rep.lean` (338 lines):
**`repOf_sound`, proved**, statement whitespace-normalized equal to Appendix A's. The induction over
the visits (`walk_rep`) carries `RepInv` (every visited value is the image of its subterm's value,
moved up with `Lvl.up` as in `St.push`) and `PosInv` (the positions cover the subterms); `ExpLog`'s
laws extend to ℤ-combinations and products (`E_zcomb`, `zprod_mem_P`). Standard axioms only.
Test: `Test/BuildRep.lean` (44 lines): **Rep is never vacuous** (`rep_nonvacuous`: for every
checked certificate the tower model satisfies Rep's hypotheses, with `x′ = 1` proved on every
tower, so `repOf_sound` gives an embedding there), and the negative control of
`report_undefined`'s `κ = −1` rule (`log x + log(−x)` is defined nowhere). 338 lines against S4's
central guess of 900 (low 400): the level bookkeeping reused S2's walk induction.

**S5 status (2026-11-09): done; T2b fired and is accepted for this milestone (lead).**
`Risch/Build/Reports.lean` (306 lines): **`report_undefined` and `report_sound`, proved**, through
`checkReport_ok` (the checker's characterization: a checked walk, a regular tower, a citable
position, and the computed kind). `Risch/Build/Order.lean` (261 lines): the visiting order lists
every position once, children first (`visitOrder_mem`, `visitOrder_nodup`,
`visitOrder_childrenFirst`). `Risch/Build/Totality.lean` (556 lines): **`build_rep_order`,
`build_report_order`, `integrateExpr_ne_failed`, proved** by the re-review's route (item 1):
`decide_good` (each decision's witness passes the checker's step, via `gcdL_denL` and
`stepFrom_relation_iff`), then `go_spec`/`build_spec` over the order. All statements
whitespace-normalized equal to Appendix A's; standard axioms only; no `sorry`. 1,123 lines against
S5's central guess of 600 (high 1,600). CLAUDE.md's sign-off list gains the provenance bodies
`visitOrder`, `decide`, `build`.
**The L-1 follow-ups** (untrusted helpers, no proof changed): `logSig` is sorted, and `powRatio`
takes a signed `a` (`1 ≤ |a| ≤ 4`, `1 ≤ b ≤ 4`). New guards in `Test/BuildShapes.lean`:
`log(x⁻²) + log x` is `ok n=1` (v3's builder missed this group), and the negative control
`log(x⁻⁵) + log x` is still `report logPair at 3` (the search stays bounded). **The level-3 case**
`log((log x·eˣ)²) + log(eˣ·log x)` is `ok n=3`, but it takes 213 s natively (and over an hour in
the interpreter, stopped), so it is a compiled check outside `Test/`:
`notes/research/adr8-compiled-checks.json`, run with
`lake build expcorpus && timeout 600 .lake/build/bin/expcorpus adr8
notes/research/adr8-compiled-checks.json L1-logsig-level3` (expected `"outcome":"ok","n":3`).
**No recorded expectation changed** (rule 14): the guards are new, and on the corpus the revised
builder gives the same outcome, kind and level as v3's on every one of the 256 entries.
Tests on the revised builder, each alone under the lock (`timeout 900 lake env lean`; time, peak
RSS of `lake env lean`): `BuildModel` 2 s, `BuildShapes` 82 s, `BuildForgeries` 5 s,
`BuildTotality` 154 s, `BuildPath` 44 s, `BuildRep` 2 s, each 3.3 GB (the import's baseline:
`BuildModel` and `BuildRep` peak at the same), under the parallel phase's 6,144 MB cap and within
the S2 budgets.
**T2b** (the revised builder, natively, 300 s per entry, `~/scratch/adr8/cost/*_t2b.jsonl`):
**fires.** Over 60 s: the level-3 L-1 case (213 s, checker 21 s), `R-log-457` (198 s, checker
6 ms), `R-exp-1054` and `R-exp-1142` (81 s each, checker 0.4–0.5 s), `R-exp-1239` and
`R-exp-1234` (55 s, checker 6 ms); and over 10× the checker with at least 1 s of building, 31
excluded entries, all `rootOverLog` reports (most at level 2, 4–5 s against about 0.4 s).
`S-issue23948` still times out (an existing `risch` timeout, S2). **Accepted for this milestone,
recorded as a known performance issue** (lead, 2026-11-09): the builder's correctness and answers
are unaffected (every certificate it gives is checked), and the slow cases are `rootOverLog`
reports. **Next item:** profile where the builder's time goes on `R-log-457` and the level-2
`rootOverLog` entries (half a day); a fix inside the untrusted helpers is proposed with
measurements; one that touches `decide` or `build` (provenance bodies) comes for sign-off first.

**S6 status (2026-11-10): done; no T3 stop; T2b re-measured (below).**
`Risch/Build/EndToEnd.lean` (358 lines): **`integrateExpr_ran`, `integrateExpr_ran_build`,
`integrateExpr_report_build`, `ran_sound`, `integrateExpr_sound`, `e2eModel`, `ran_no_flip`,
proved**; statements and docstrings whitespace-normalized equal to Appendix A's; standard axioms
only; no `sorry` left in ADR 0008's statements. `ran_sound`: Rep's embedding is a `Realization` of
the computed tower (its generation condition from `hgen`, since `X` and every subterm's value are
in the embedding's range), then `risch_sound` and `risch_unknown_sound`. `e2eModel`: the tower
model `towerExpLog` pushed along the model realization over `AlgebraicClosure ℚ`
(`exists_realization`; `ofFamilies_map`, and `Expr.defined_eval_map`: evaluation commutes with a
map of structures), generated by the images of the generators (`adjoin_range_comp_gens`), each of
which is a visited subterm's value (`GenInv`, a new walk invariant). `ran_no_flip`: `ran_sound`
for both certificates in `e2eModel`'s model, and `HasElementaryIntegral.anyConstants`.
`Tower.D_x` (`x′ = 1`) moves from `Test/BuildRep.lean` into the library.
**The parser** (`Risch/Build/Parse.lean`, 137 lines, untrusted, outside the signed-off
definitions): `Sugar` and `desugar`, the prototype's rules (`a − b`, `a / b`, integer and rational
powers, `aᵇ = exp(b·log a)` for a non-numeric exponent, `√`, `log(aᶜ) = c·log a`, hyperbolic
functions with `exp`, exact short decimals), each rational or general power and each `log(aᶜ)`
adding a **positivity obligation** `a` (scoping note §2.5; in the exp/log meaning it is
`logArg a`, already among `Expr.conditions`; the list says which conditions the sugar added).
`Test/BuildParse.lean` (115 lines; 9.5 s, 3.4 GB peak alone under the lock, the import's
baseline; no budget entry): numbers with negative controls, every rule, unsupported functions
rejected, the five preprocessing entries build.
**The corpus from expressions.** `make_expcorpus.py --exprs-only` adds each entry's source
expression `expr` (a JSON tree with sugar; the parsing and every rewrite are Lean's) to the
committed `corpus/explog.json` and `corpus/explog_excluded.json` without regenerating anything
else (every other field unchanged, checked): 173 of 173 accepted entries, 87 of 124 excluded
(37 skipped: `sin`, `cos`, `sec`, an unknown function `F0`, and the like, as in S2). The hand
entries `H-exp-x-plus-logx(-ne)` are written over `exp(x + log x)`. `lake exe expcorpus expr`
runs `integrateExpr` on the parsed expression; `scripts/run_expr_corpus.py` (20 selftest
controls) runs all 260 under the gate lock, 300 s each, checks every `integral` answer without a
RootSum independently (`v + Σ c log u` over the **computed** tower, differentiated and compared
with the source integrand, floats read as exact decimals), and classifies each accepted entry
against its expected answer and the answer recorded on SymPy's tower. Results:
`corpus/explog_expr_results.json`, `corpus/EXPLOG_EXPR.md`.
**T3: no stop.** Accepted: 120 `integral` (98 checked independently, 22 with RootSums, as
`run_expcorpus.py`), 50 `notElementary`, 2 `expPair` reports, 1 timeout (`S-issue23948`, the
existing `risch` timeout, S2). **171 of 173 answers equal the recorded ones**; the two others are
R-exp-1183 and R-exp-1184, which become checked `expPair` reports exactly as recorded ("Rule 14";
they take effect now). No flip, no loss, no `unknown`. Towers: on 169 entries the computed tower
has SymPy's step kinds in SymPy's order; `S-hexp-logx2` has the same two steps in the other order
(`exp` first; same answer). The five preprocessing entries build through the sugar and keep their
answers (R-exp-302 `integral`; R-exp-1128 `integral`; R-log-403, R-log-408 `notElementary`;
R-log-423 `integral`, under the obligation `cosh x > 0`). `H-exp-x-plus-logx(-ne)` give the hand
tower `log x, exp(x + t₁)` and keep `integral` and `notElementary`. Excluded: 77 `rootOverLog`,
8 `logConst`, 1 `expConst`, 1 `expPair` (R-exp-1223, as recorded): outcome, kind and level equal
to S5's run on all 87. One false alarm, fixed before the record: the first run's independent
check compared R-exp-302's exact answer with SymPy's binary float `−0.1` at a relative tolerance of
10⁻²⁰; read as the exact decimal (as the parser reads it) the check passes, and against `−0.11` it
fails (both now selftest controls).
**T2b re-measured** (the faster levels, ADR 0005 D3 amendment of 2026-11-09): no entry passes 60 s
(the largest, `R-log-457`, 21.6 s, was 198 s); the ratio clause (over 10× the checker, at least
1 s) still fires on 5 excluded entries, all `rootOverLog` reports: `R-log-457` 21.6 s, `R-exp-1054`
and `R-exp-1142` 10.4 s (checker 83–86 ms), `R-exp-1234` and `R-exp-1239` 7.0 s (checker 1 ms);
S5 had 31 such entries. The accepted entries' total time is 7.0 min (21.0 min recorded on SymPy's
towers before the D3 amendment). Peak memory at most 81 MB per entry.

**The general-power sugar: a deliberate extension beyond the scoping note (lead, 2026-11-10).**
The scoping note (§3.1) lists rational powers `aᶜ ↦ exp(c·log a)` only. S6's parser, like the
prototype whose expressions the cost runs used, also rewrites a power with a **non-numeric
exponent**, `aᵇ ↦ exp(b·log a)` (`Sugar.powE`; e.g. `2ˣ ↦ exp(x·log 2)`, `x^{log x}`), with the
same **positivity obligation `a > 0`** (listed in the parser's output; in the exp/log meaning,
`logArg a`, which `Expr.conditions` lists as well). The sugar is untrusted: every statement is
about the desugared expression. For a constant base the builder then reports the constant (e.g.
`log 2`, a `logConst` report), never a wrong answer.

**Stop triggers** (the note's, with T1 sharpened and T7 new):
- **T0.** No Lean code in the library before the S0 sign-off.
- **T1, the embedding timebox** (above).
- **T2, cost** (revised at S2, lead, 2026-11-09; see "S2 status"). Stop and rethink the power
  checks if `repOf` takes over 1 s and over 25% of `risch`'s time on the same corpus entry, or any
  accepted entry passes 300 s. (As first written: more than 10× `checkTower`.)
- **T2b, builder cost (v3; re-review L-4).** Stop S5 and report if the builder (`build`, natively
  compiled) takes more than 60 s on any corpus entry, or more than 10× the checker on the same
  certificate; and keep any interpreted test input over 120 s out of `Test/` (a `#guard` there
  that builds a `Lvl 3` tower needs its own budgeted file). The fix is the builder's (untrusted),
  never the checker's.
- **T3, answer flips (rule 14).** Stop and report before committing if an entry's answer changes
  between `integral` and `notElementary` when built from the expression, or if the builder's tower
  is regular but `risch` disagrees with the recorded answer. **R-exp-1183/1184 are recorded above
  and are not a T3 stop.** Any other entry that loses its answer stops too, including the 5
  preprocessing entries if S6's sugar does not build them, and `H-exp-x-plus-logx(-ne)` if their
  `exp(x + log x)` encoding does not give the hand tower (rule 14, "Also recorded").
- **T4, axioms.** If S1 or S7 shows `ExpLog` inconsistent or too weak for a model, stop. Do not
  patch the definition.
- **T5, fuel.** Not applicable in v1: without rescaling the builder is one pass, no restart. (It
  returns if rescaling comes back.)
- **T6, scope creep.** Constants beyond ℚ, algebraic steps, rescaling: out. Any stage that seems
  to need them stops and comes back.
- **T7 (new), vacuity.** If `towerModel` fails for some checked certificate (as it did for `N ≥ 2`
  log rewrites), stop: the checker accepts a certificate whose Rep is vacuous.

## Estimates

**Both directions** (v2; review L-3). The project's record runs both ways: the 10× overruns of
P10 (the yardstick v1 used, upward only), ADR 0007's R2 (187 lines against 50–150); and recent
underruns, ADR 0006's T0–T3 (an afternoon against a 10-day box), ADR 0007's stage proofs (210
lines against 600–1,000), Phase 3 (about a week against 9–18 months), and S3's core here (108
lines, in under an hour of the review). The draft already contains the checker and the builder
(about half of its lines are executable), and rescaling is gone.

| stage | low | **central guess** | high (×2–3 over the guess) | calendar (central) | uncertainty |
|---|---|---|---|---|---|
| S0 (this ADR; draft 901 lines, tests 290 + 60) | done | — | — | — | — |
| **S3** embedding lemma | 200 | **400** (core 108 lines, done) | 1,200 | 3 days (timebox) | **low–medium** (core checked; the extension and the constant pull-back remain) |
| S1 `Expr`, `ExpLog`, conditions, formal model, controls | 300 | **600** | 1,500 | 1 week | medium (the ℚ-independence of the `wⱼ`; the model's well-definedness) |
| S2 checker into the library, tests, cost run | 200 | **400** | 1,000 | 3–5 days | medium (T2: powers at levels 2–3) |
| S4 Rep | 400 | **900** | 2,500 | 1–2 weeks | medium (the level bookkeeping; the visit-order induction) |
| S5 builder, reports, order, totality | 300 | **600** | 1,600 | 1 week | medium (totality needs `spanQ = none` ⇔ `checkTower`'s criterion, step by step) |
| S6 `integrateExpr`, E2E, existence, parser, corpus | 300 | **700** | 1,800 | 1–2 weeks | medium (E2E's realization from `hgen`; `e2eModel`'s base change; the parser's sugar) |
| **total S0–S6** | **1,700** | **about 3,600** | **9,600** | **4–6 weeks** | |

- The calendar column is AI-assisted calendar time, as observed since Phase 3. In focused
  person-weeks (ADRs 0003–0007's unit) the central guess is about 12, the range 6–31.
- The P10-style ceiling (×10 over v1's guess, 30,000–86,000 lines) is kept only as the historical
  worst case; no recent stage came near it.
- S7 (real model, separate ADR): the note's 1,500–4,000+ lines, 6–16 weeks, high; M-2's complex
  model may shorten it (no complexification step).

## Questions for the lead

v2's questions are settled by the sign-off of 2026-11-09: log rewrites with `N = 1` only; the
cited position as a witness (the re-review agrees, item 2); E2E's hypotheses with `e2eModel`;
totality as stated (the re-review gives a proof route from existing lemmas, item 1, so the
fallback is not needed).

**The `κ = −1` question** is settled too (lead, 2026-11-09; "Sign-off record"). No open
questions.

## Pre-sign-off checklist (CLAUDE.md), run on draft v3

**1. Rule 9c table.** Every input of every stage and checker:

| stage | input | kind |
|---|---|---|
| `repOf e c`, `checkReport e w` | `e` | problem data (the user's expression) |
| | `e.subterms`, every position's node, its children's positions (`posOf`) | **computed** from `e` |
| | the visiting order (`visit`'s positions) | witness; checked: in range, each once, children first, all of them (`repOf`) |
| | `gen` / `plain` at a position | witness; checked against the node |
| | `rw N k` | witness; `N = 1`, `length k = n`, the identity, checked exactly |
| | **the tower** | **computed**: each `gen` adds the step built from its child's computed value |
| | every value, `θ`, `ρ`, `w` | **computed** (D1 of ADR 0006 on the computed tower) |
| | regularity | **computed** (`checkTower`, S6) |
| `checkReport` | the cited position (`pos`, v2) | **witness**; checked: unvisited, in range, every child visited (`citable`). The relation is checked at it and is true wherever it is cited (M-4) |
| | `N`, `k`, `κ`, `q` | witnesses; shape and identity checked; `gcd(N, k) = 1` |
| | the report's kind (`rootOverLog` vs exp pair) | **computed** from the checked `N`, `k` and the tower |
| `Expr.conditions e` | the condition list | **computed** from `e` (one per `inv`, negative `zpow`, `exp`, `log` subterm) |
| `integrateExpr e` | the certificate | **computed**: `build e`'s (`integrateExpr_ran_build`, `integrateExpr_report_build`) |
| | the visiting order and the cited position | **computed**: `visitOrder e`, and its next position at a report (`build_rep_order`, `build_report_order`) |
| | the tower and integrand passed to `risch` | **computed** (`o.T`, `o.top`); body equation `integrateExpr_ran` |
| | `unknown`'s cited questions | `risch`'s own, on the computed tower (ADR 0007 H-B9) |
| `build e` (untrusted) | everything | computed from `e`; its output is re-checked |
| E2E, `ran_sound` | `S`, `X`, `C`, `L`; `c` (`ran_sound`: **any** checked certificate) | quantified; `hgen`'s generating set is computed from `e` |

No problem data is supplied anywhere. **The witness-dependent objects** are the tower's shape and,
for a hand-made report certificate, the cited subterm; for `integrateExpr` both are fixed by the
body equations, and `ran_no_flip` bounds what the tower's shape can change.

**2. Degenerate settings.**

| setting | behaviour | backed by |
|---|---|---|
| characteristic `p` | Rep and the reports need `[CharZero L]`: the trivial structure exists on any differential field, `x` is defined in it, and no ring hom `ℚ(x) → L` exists | `no_hom_charP` (proved, any `p > 0`; v1: `ZMod 2` only); `ExpLog.trivial` (proved, any `L`) |
| zero derivation | excluded by `X′ = 1` (`1 ≠ 0`); `X′ = 1` is what makes `X` transcendental (S3a) | the hypothesis `hX` (reason only: the theorems are vacuous there) |
| `e = rat q`, `e = x` | empty tower, `ok n=0` | `#guard`s |
| `log 1`, `exp 0`, `exp(log 1)`, `log(exp 0)` | `rw 1 []` at level 0, values `0`, `1` | `#guard`s |
| `0⁰` (`zpow (x − x) 0`) | defined, value `1` (not `undefined`), no condition | `#guard`s |
| `log 0`, `1/0`, `0⁻¹`, `exp(log 0)` | `undefined` report | `#guard`s; a `gen` at `log 0` is rejected (`#guard`) |
| **an `exp` argument with a pole** (`exp(1/x)`, v2) | `conditions` lists `nonzero x` and `expArg (1/x)` (v1's `obligations` was empty) | `#guard`s; `defined_iff_conditions` (stated) |
| repeated factors: `log(x²)` over `log x`; `e^{2x}` over `eˣ` | rewrites (`rw 1 [2]`) | `#guard`s |
| repeated factors the other way: `log x` with `log(x²)`, `log x³ + log x² + log x`, `log((log x)²) + log(log x)` | v2: log groups visit the base first, `ok`; v1's order (`baseFirst := false`): `logPair` | `#guard`s, both orders |
| a log group whose base does not divide: `log(x²) + log(x³)` | `logPair` (`log x` is not a subterm) | `#guard` |
| **the sign of a log root**: `log((x+1)²) + log(x+1) + log(−(x+1))` | v3: `undefined` (`κ = −1`; v2: `logConst`); v1's order: `logPair`; with `N ≥ 2` log rewrites it was `ok`, defined nowhere; a forged `rw 2` is rejected | `#guard`s; prototype control; `towerModel` (S1) |
| **`κ = −1`** (`log(−x)` over `log x`; `log(−1)`) | v3: `undefined` (no structure has `−1 ∈ P`) | `#guard`s; `neg_one_not_mem_P`, `log_add_log_neg_undefined`, `log_neg_one_undefined` (proved) |
| **other `κ < 0`** (`log(−2x)` over `log x`; `log(−2)`) | `logConst` (`κ = −2`): can be defined | `#guard`s; `logNegTwo_defined` (proved) |
| degenerate witnesses: empty visit list; `N = 0`; `N = 2` rewrite; `k` too long, too short, wrong; `κ = 0`, `κ = 1`; `q = 0`; root report with `N = 1` or `gcd ≠ 1` | rejected | `#guard`s (Appendix B, forgeries) |
| **degenerate citations** (v2): a visited position, one out of range, one with an unvisited child, a node that does not fit | rejected | `#guard`s |
| inputs outside the builder's shape: any order, any witness (forged certificates) | the checker re-checks everything, on any tower (`checkTower` is exact on every tower, ADR 0006 S6) | the forgery `#guard`s |
| a report on an irregular prefix tower | rejected before the report is read | `#guard` |
| **a citable position before the builder's** (`log 2 + e¹ + e²`, v2) | v1: `failed`; v2: `report expConst at 3` | `#guard`s (tests and path test); `integrateExpr_ne_failed` |
| the review's 15 totality probes, and the input above | never `failed` or `rejected` | one `#guard` over all 16 |

**3. Honest-input controls**, one per reject exit of the checkers:

| exit | rejecting input (`#guard`) | honest control, not rejected (`#guard`) |
|---|---|---|
| visited twice / out of range / used before visited / not every subterm | forged orders on `e₂` | the honest `e₂` certificate: `ok n=1` |
| inverse of 0, negative power of 0 | `1/(eˣ − eˣ)`, `(x − x)⁻¹` (reports) | `0⁰`: `ok n=0` |
| `log 0` at a `gen` | `e₅` | `log x`: generator |
| witness does not fit the node | `gen` at `x²`; `plain` at `log x` | the honest certificates |
| exp rewrite `N ≠ 1`, exponent length, exp identity | forgeries on `e₄`, `e₃` | `e₄`'s honest `rw 1 [2]`: `ok n=1` |
| log rewrite `N ≠ 1`, exponent length, log identity | forgeries on `e₂`, `e₁` | `e₂`'s honest `rw 1 [2]`: `ok n=1` |
| the tower is not regular | `gen` at `log(2x)` over `log x`; `gen` at `e^{x+1}` over `eˣ` | the regular controls (4 inputs) |
| **the cited position is not citable** (v2) | `e₁` citing `log 2x` with `2x` unvisited, citing the visited `log x`, position 9, the sum | `e₁`'s honest citations at 4 (`log 2x` over `log x`) and at 1 (`log x` over `log 2x`) |
| report shape / identity / does not fit the cited node | forgeries on `e₁`, `e₃`, `e₄`, `e₅`, `e₆` | each kind's honest report: `logConst` (`e₁`), `expConst` (`e₃`), `rootOverLog` (`e₆`), `undefined` (`e₅`), `expPair`/`logPair` (`shape`) |
| builder (untrusted): pair instead of rewrite without base-first | `baseFirst := false` on `e^{2x} + eˣ`, `log(x²) + log x`, etc. | the same with base-first: `ok` |

**4. No unstated signatures.** Every definition has a stated lemma:
- D1, D2: `defined_iff`, `defined_iff_conditions` (v2), `towerModel`, `logTwo_not_forced`,
  `E_zero`, `Lg_mul`, `deriv_Lg`, `expLog_nonempty`;
- D3, D4: `repOf_sound` (Rep), with S3 (`extend_step`, `exists_base`) and `towerModel`;
- D5, D6: `report_sound`, `report_undefined`, `logConst_ne_zero`; the kinds are labels whose
  content is `ReportOut.Holds` (`rootOverLog`'s docstring says what it does not claim);
- D7 (untrusted code, but named by statements, v2): `build_rep_order`, `build_report_order`,
  `integrateExpr_ne_failed`;
- D8: `integrateExpr_ran`, `integrateExpr_ran_build`, `integrateExpr_report_build`, `ran_sound`,
  `integrateExpr_sound`, `e2eModel`, `ran_no_flip`.

**5. Path coverage.**
- **`visitOne`'s branches**, each with a test: `x`, `rat`, `add`, `mul`, `neg`, `inv` (and its
  zero exit), `zpow` (and its exit), `exp`/`log` `gen`, `exp`/`log` `rw` (and their exits), the
  catch-all (witness does not fit).
- **`repOf`'s exits**: walk errors, not every subterm visited, not regular, ok.
- **`checkReport`'s branches**: each of the five report kinds × its node, `rootOverLog` and
  `expPair` both, the catch-all, the irregular prefix, the non-citable position (v2; replaces
  v1's "no position left").
- **`decide`'s branches** (builder): `inv`/`zpow` zero, `exp` (`gen`, `expConst`, `rw`,
  `expRoot`), `log` (zero, `gen`, `logConst`, `rw`, `logRoot`), `plain`; the internal exit
  (`ratOf = none`) is excluded by regularity (the constant is rational), never hit in the tests,
  and is now covered by the totality statement.
- **`visitOrder`'s branches**: exp groups, log groups (v2), both, neither; `baseFirst := false`.
- **`integrateExpr`'s branches**: `ran` with `integral` and with `notElementary`, `report` (path
  test). `failed`: **stated never** (`integrateExpr_ne_failed`); v1 reached it on `log 2 + e¹ +
  e²`, now a `#guard` in both files.
- **End-to-end path test** (Appendix C) on a real example of the target class:
  `2e^{2x} + eˣ + (log x + log(x²))/x` flows through every stage: the free reading reorders
  (`eˣ` before `e^{2x}`), an exp generator, an exp rewrite, a log generator, a log rewrite, the
  checker with `checkTower` on the 2-level tower, and `risch`, which answers `integral`. The same
  expression without base-first is an `expPair` (the rule 14 shape). Plus `notElementary` through
  the same path (`e^{x²}`, `1/log x`) and reports through `integrateExpr`, including the v1
  totality bug's input.
- **The lead's README check** (ADR 0007's lesson): the README claims nothing about expressions
  today; S6 adds that claim, and the fate of each claimed class is the corpus comparison (T3).

**6. Stand-ins:** none. Every test computes every stage.

**7. Failure-site table.**

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a forged rewrite (`log(2x) = t₁`, `e^{x+1} = t₁`) | a wrong answer for `e`, off by a constant | `repOf_sound` |
| an irregular computed tower | answers that hide a new constant | `repOf_sound`, `regularB`, `checkTower_regular_iff` |
| a generator's value algebraic over the level below | no embedding, so Rep has no `φ` | `extend_step`, `exists_base` |
| constant blindness (a realization-only meaning) | `log(2x) = log x` accepted | `repOf_sound`, `logTwo_not_forced`, `E_zero`, `Lg_mul` |
| a checked certificate that is vacuous (the sign of a log root) | `ok` on an expression defined nowhere | `towerModel`, `e2eModel` |
| inconsistent `ExpLog` axioms | every statement vacuous | `expLog_nonempty` |
| an output condition missing (`exp(1/x)`) | a user told the answer holds where `e` is undefined | `defined_iff_conditions` |
| a forged report | a false new-constant, root or pair claim | `report_sound`, `logConst_ne_zero` |
| a forged `undefined` report | a defined expression called undefined | `report_undefined` |
| a vacuous report kind (`logConst` with `κ = −1`) | a "new constant" claim about a subterm defined in no structure | `report_undefined`, `neg_one_not_mem_P`, `div_mem_P` |
| `undefined` for a `κ < 0` that can be defined | a defined expression called undefined | `logNegTwo_defined`, `report_undefined` |
| a chosen tower or integrand passed to `risch` | `unknown` citing chosen questions | `integrateExpr_ran` |
| a driver that answers `failed`, or uses a certificate other than the builder's | every statement satisfied by a trivial `integrateExpr` (review H-1) | `integrateExpr_ne_failed`, `integrateExpr_ran_build`, `integrateExpr_report_build` |
| a cited subterm or visiting order chosen by the driver | a report citing a chosen subterm | `build_report_order`, `build_rep_order`, `integrateExpr_report_build` |
| two certificates for the same `e` | `integral` on one tower, `notElementary` on another | `ran_no_flip`, `ran_sound` |
| `notElementary` in a field with extra functions | a false "not elementary" (e.g. `erf ∈ L`) | `integrateExpr_sound`, `ran_sound` |
| characteristic `p` | an impossible embedding claimed | `repOf_sound`, `no_hom_charP` |

**Commands run and outputs** (v3: 2026-11-09, against `main` at `ba1996f`, the merge base; v2's
are in git history at `259d5dc`; `LEAN_PATH` is `lake env printenv LEAN_PATH` plus
`~/scratch/adr8`):
- **The draft compiles:** `lean -o ~/scratch/adr8/Draft.olean ~/scratch/adr8/Draft.lean`, exit
  0. Its warnings are 19 `sorry`s (unchanged from v2): `defined_iff`, `defined_iff_conditions`,
  `exists_base`, `extend_step`, `repOf_sound`, `report_undefined`, `report_sound`,
  `integrateExpr_ran`, `integrateExpr_ran_build`, `integrateExpr_report_build`,
  `build_rep_order`, `build_report_order`, `integrateExpr_ne_failed`, `ran_sound`,
  `integrateExpr_sound`, `e2eModel`, `ran_no_flip`, `towerModel`, `logTwo_not_forced`; plus
  deprecation warnings (`dif_pos`) in `negTwo`. No `native_decide`, `implemented_by` or `axiom`.
- **Axioms** (`~/scratch/adr8/Ax.lean`): `E_zero`, `deriv_Lg`, `expLog_nonempty`,
  `logConst_ne_zero`, `no_hom_charP`, and (v3) `ExpLog.div_mem_P`, `ExpLog.neg_one_not_mem_P`,
  `log_add_log_neg_undefined`, `log_neg_one_undefined`, `logNegTwo_defined`: `propext`,
  `Classical.choice`, `Quot.sound`; `Lg_mul`: `propext`, `Quot.sound`. Controls:
  `repOf_sound` and `integrateExpr_ne_failed` show `sorryAx`.
- **The S3 core** (Appendix E): unchanged since v2 (exit 0, standard axioms).
- **The tests:** `lean ~/scratch/adr8/DraftTests.lean`: **112 `#guard`s, exit 0, 239 s**, 3.3 GB.
- **The path test:** `lean ~/scratch/adr8/DraftPathTest.lean`: **7 `#guard`s, exit 0, 45 s**.
- **Negative controls, each one line different (`diff`), all fail at that line, exit 1:**
  `DraftTests_neg.lean` (`log x + log(2x)` expected `ok n=1`; line 86, 239 s);
  `DraftTests_neg2.lean` (`log 2 + e¹ + e²` expected v1's `failed`; line 261, 236 s);
  `DraftTests_neg3.lean` (v3: `log(−1)` expected v2's `report logConst at 2`; line 89, 236 s);
  `DraftPathTest_neg.lean` (the path example expected `notElementary`; line 44, 44 s).
- **Failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0008-tower-construction.md --section "Pre-sign-off checklist (CLAUDE.md), run on
  draft v3" --draft ~/scratch/adr8/Draft.lean`:

  ```
  ok   row a forged rewrite (`log(2x) = t₁`, `e^{x+1} = t₁`): repOf_sound
  ok   row an irregular computed tower: repOf_sound, regularB, checkTower_regular_iff
  ok   row a generator's value algebraic over the level below: extend_step, exists_base
  ok   row constant blindness (a realization-only meaning): repOf_sound, logTwo_not_forced, E_zero, Lg_mul
  ok   row a checked certificate that is vacuous (the sign of a log root): towerModel, e2eModel
  ok   row inconsistent `ExpLog` axioms: expLog_nonempty
  ok   row an output condition missing (`exp(1/x)`): defined_iff_conditions
  ok   row a forged report: report_sound, logConst_ne_zero
  ok   row a forged `undefined` report: report_undefined
  ok   row a vacuous report kind (`logConst` with `κ = −1`): report_undefined, neg_one_not_mem_P, div_mem_P
  ok   row `undefined` for a `κ < 0` that can be defined: logNegTwo_defined, report_undefined
  ok   row a chosen tower or integrand passed to `risch`: integrateExpr_ran
  ok   row a driver that answers `failed`, or uses a certificate other than the builder's: integrateExpr_ne_failed, integrateExpr_ran_build, integrateExpr_report_build
  ok   row a cited subterm or visiting order chosen by the driver: build_report_order, build_rep_order, integrateExpr_report_build
  ok   row two certificates for the same `e`: ran_no_flip, ran_sound
  ok   row `notElementary` in a field with extra functions: integrateExpr_sound, ran_sound
  ok   row characteristic `p`: repOf_sound, no_hom_charP
  failure-site check passed (17 rows, draft /home/claude/scratch/adr8/Draft.lean)
  ```

  Negative control: the same against `Draft_neg.lean` (v3: a one-line rename of
  `integrateExpr_ne_failed` to a `def`, re-review N-1) fails, exit 1: `FAIL row a driver that answers `failed`, or uses a certificate other than the builder's: undeclared: integrateExpr_ne_failed`.

**What the v3 checklist run changed:** the `κ = −2` counterexample (`logNegTwo_defined`), found
while stating the extended `report_undefined` for the brief's "`κ < 0`" rule (item 2, degenerate
witnesses); the rule became `κ = −1`.

**What the v2 checklist run changed** (so the re-review can see what it caught):
- **The totality bug** (item 2, writing the totality `#guard` for H-1): `log 2 + e¹ + e²` answered
  `failed`; the cited position became a witness ("Changes in v2").
- **Two wrong expectations in the first v2 test file** (positions 9 and 3 where the computed
  positions are 8 and 4), fixed to the computed positions.
- **The totality `#guard` evaluated `shape` twice per probe**; now once.
- **The log groups' cost** (item 5, the first v2 test run passed 10 min): grouping by signature
  ("The visiting order", Cost).

**Not run:** the statement check of ADR 0007 style (not part of the checklist; the statements
are all new); a native build of the builder on the corpus (S2/S5, T2); the Lean builder on the
corpus at all (no parser until S6; the corpus numbers are the prototype's).

## Appendix A: the Lean draft (`~/scratch/adr8/Draft.lean`, verbatim; v3)

````lean
import Risch

/-!
# ADR 0008 draft v3: tower construction (from an exp/log expression to a regular tower)

**Draft, not library code.** v2 answers the review of v1 (`notes/reviews/2026-11-08-adr8.md`):
the body equations and totality of `integrateExpr` (H-1), the definedness conditions of every
`exp` and `log` argument (M-1), `ran_sound` for any checked certificate, `e2eModel` and
`ran_no_flip` (M-3), the cited position as a checked witness (M-4; v1's computed citation made
`log 2 + e¹ + e²` answer `failed`), `rootOverLog` for v1's `algebraic` (L-1), and logs grouped
in the base-first order (L-5). v3 answers the re-review (`notes/reviews/2026-11-09-adr8-v2.md`):
a `logConst` report with `κ = −1` is reported as `undefined` (M-1; the reviewer's `Neg1.lean`
lemmas, adopted: `−1 ∉ P`), and `logNegTwo_defined` shows the rule cannot extend to every
`κ < 0`. Definitions D1–D8 and statements for sign-off
(`notes/decisions/0008-tower-construction.md`). The executable parts (D3–D7) are evaluated by
`DraftTests.lean` and `DraftPathTest.lean`. Statements whose proofs are the staged work end in
`sorry`: the embedding lemma (S3, the timeboxed first stage), the representation theorem (Rep),
the report statements, the end-to-end theorems, the builder's body equations and totality, and
the formal model (S1). Proved here: the trivial `ExpLog` structure and `expLog_nonempty`
(consistency of the axioms), the derived laws (`E_zero`, `Lg_mul`, `deriv_Lg`),
`logConst_ne_zero`, and `no_hom_charP` (characteristic `p`). The S3 core (the minimal-polynomial
argument, both cases) is machine-checked separately, by the reviewer (`S3Log.lean`, `S3Exp.lean`).

The library would put D1–D2 in `Risch/Build/Expr.lean`, D3–D6 in `Risch/Build/Check.lean`, D7 in
`Risch/Build/Builder.lean` (untrusted search: its output is checked), D8 in
`Risch/Build/Integrate.lean`.

**Design in one paragraph.** An `Expr` (D1) means its value in an exp/log structure (D2): a
differential field with `E` and `Lg` on domains, tied by the functional equations, which pin the
constants a realization leaves free (`log(2x) ≠ log x + 0`). A certificate (D3) carries only
witnesses: a visiting order of `e`'s subterms and, at each `exp`/`log` subterm, either "new
generator" or exponent vectors. The checker (D4) **computes** the tower and every value from `e`
and the witnesses, checks every identity exactly in `Lvl`, and checks regularity with ADR 0006's
`checkTower`. A report (D5, D6) is a checked relation at a position of `e.subterms` whose children
are visited and which is not. The builder (D7) finds the witnesses (structure-theorem witnesses,
base-generator-first order) and is not trusted; `integrateExpr` (D8) runs `risch` on the computed
tower, and its body equations fix every witness it uses as the builder's, computed from `e`.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## D1: expressions -/

/-- **D1.** Exp/log expressions over `ℚ(x)`. Sugar (`a − b`, `a / b`, rational powers,
hyperbolic functions, short decimals) lives in the parser (untrusted, stage S6), not here. -/
inductive Expr where
  | x
  | rat (q : ℚ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | inv (a : Expr)
  | zpow (a : Expr) (k : ℤ)
  | exp (a : Expr)
  | log (a : Expr)
  deriving DecidableEq, Repr, Inhabited

namespace Expr

/-- Append `e` unless it is already listed (syntactic deduplication). -/
def ins (e : Expr) (acc : List Expr) : List Expr := if e ∈ acc then acc else acc ++ [e]

/-- Post-order traversal into an accumulator. -/
def post : Expr → List Expr → List Expr
  | .x, acc => ins .x acc
  | .rat q, acc => ins (.rat q) acc
  | .add a b, acc => ins (.add a b) (b.post (a.post acc))
  | .mul a b, acc => ins (.mul a b) (b.post (a.post acc))
  | .neg a, acc => ins (.neg a) (a.post acc)
  | .inv a, acc => ins (.inv a) (a.post acc)
  | .zpow a k, acc => ins (.zpow a k) (a.post acc)
  | .exp a, acc => ins (.exp a) (a.post acc)
  | .log a, acc => ins (.log a) (a.post acc)

/-- **D1.** The subterms of `e`, children first, each once (syntactic equality); `e` is last.
Every position a certificate or a report cites is an index into this list, **computed from `e`**
(rule 9c). -/
def subterms (e : Expr) : List Expr := e.post []

/-- The immediate children. -/
def children : Expr → List Expr
  | .x | .rat _ => []
  | .add a b | .mul a b => [a, b]
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => [a]

/-! ## D2: the meaning — exp/log structures -/

end Expr

/-- **D2.** An exp/log structure on a differential field `L`: `E` is defined on the additive
subgroup `A`, `Lg` on the set `P` (the "positive" elements); `E` is a homomorphism from `A` onto
`P` with inverse `Lg`, and `E` satisfies the derivative law. The derived laws are below
(`E_zero`, `Lg_mul`, `deriv_Lg`). **The intended real model** (stage S7, a separate ADR): on an open
interval `I`, `L` is the fraction field of the real-analytic functions on `I`, `A` the functions
analytic on `I` (no pole there), `P` the positive ones among them, `E = Real.exp ∘ ·`,
`Lg = Real.log ∘ ·`. So `A ≠ L`: `exp(1/x)` is undefined on an `I ∋ 0` (`conditions`). **A complex
model** also exists (review M-2): meromorphic functions on a simply connected domain `D ∋ z₀`,
`A` the holomorphic `f` with `f z₀ ∈ ℝ`, `P` the zero-free holomorphic `g` with `g z₀ > 0`, `Lg`
the branch normalized at `z₀`. The functional equations are what pin the constants:
`Lg (2 * X) = Lg X` forces `E 0 = 2` (`E_zero`, `Lg_mul`). -/
structure ExpLog (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  P : Set L
  E : L → L
  Lg : L → L
  P_ne_zero : ∀ p ∈ P, p ≠ 0
  E_mem : ∀ a ∈ A, E a ∈ P
  Lg_mem : ∀ p ∈ P, Lg p ∈ A
  E_add : ∀ a ∈ A, ∀ b ∈ A, E (a + b) = E a * E b
  E_Lg : ∀ p ∈ P, E (Lg p) = p
  Lg_E : ∀ a ∈ A, Lg (E a) = a
  deriv_E : ∀ a ∈ A, (E a)′ = a′ * E a

namespace ExpLog

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

/-- Derived: `E 0 = 1`. -/
theorem E_zero : S.E 0 = 1 := by
  have h := S.E_add 0 S.A.zero_mem 0 S.A.zero_mem
  rw [add_zero] at h
  have hne := S.P_ne_zero _ (S.E_mem 0 S.A.zero_mem)
  have : S.E 0 * (S.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h1

/-- Derived: `Lg (u * v) = Lg u + Lg v` on `P` (no closure of `P` is assumed). -/
theorem Lg_mul {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : S.Lg (p * q) = S.Lg p + S.Lg q := by
  have hA := S.A.add_mem (S.Lg_mem p hp) (S.Lg_mem q hq)
  conv_lhs => rw [← S.E_Lg p hp, ← S.E_Lg q hq, ← S.E_add _ (S.Lg_mem p hp) _ (S.Lg_mem q hq)]
  exact S.Lg_E _ hA

/-- Derived: the derivative law of `Lg`. -/
theorem deriv_Lg {p : L} (hp : p ∈ S.P) : (S.Lg p)′ = p′ / p := by
  have hne := S.P_ne_zero p hp
  have h := S.deriv_E _ (S.Lg_mem p hp)
  rw [S.E_Lg p hp] at h
  rw [h, mul_div_cancel_right₀ _ hne]

/-- **Consistency of D2's axioms** (the trivial structure: `A = 0`, `P = {1}`). Not a useful
model — only `exp 0` and `log 1` are defined in it. The meaningful witnesses are the formal tower
model (`towerModel`, `e2eModel`; stated, proved in S1) and the real model (S7). -/
def trivial (L : Type u) [Field L] [Differential L] : ExpLog L where
  A := ⊥
  P := {1}
  E := fun _ => 1
  Lg := fun _ => 0
  P_ne_zero := by rintro p rfl; exact one_ne_zero
  E_mem := by intro a _; rfl
  Lg_mem := by intro p _; exact AddSubgroup.zero_mem _
  E_add := by intro a _ b _; rw [mul_one]
  E_Lg := by rintro p rfl; rfl
  Lg_E := by intro a ha; exact ((AddSubgroup.mem_bot).mp ha).symm
  deriv_E := by
    intro a ha
    rw [(AddSubgroup.mem_bot).mp ha, Derivation.map_one_eq_zero, Derivation.map_zero, zero_mul]

/-- **Consistency of D2's axioms**, as a theorem: every differential field carries an exp/log
structure (`trivial`). -/
theorem expLog_nonempty (L : Type u) [Field L] [Differential L] : Nonempty (ExpLog L) :=
  ⟨trivial L⟩

/-! The next three lemmas are the ADR 0008 re-review's (`~/scratch/review-adr8v2/d/Neg1.lean`,
`notes/reviews/2026-11-09-adr8-v2.md`, M-1), adopted unchanged apart from the namespace (theirs
was `Rev`) and these docstrings. -/

/-- `E(−a)·E a = 1` (re-review, `Neg1.lean`). -/
theorem E_neg_mul {a : L} (ha : a ∈ S.A) : S.E (-a) * S.E a = 1 := by
  rw [← S.E_add _ (S.A.neg_mem ha) _ ha, neg_add_cancel, S.E_zero]

/-- `P` is closed under quotients (re-review, `Neg1.lean`). -/
theorem div_mem_P {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : p / q ∈ S.P := by
  have hpA := S.Lg_mem p hp
  have hqA := S.Lg_mem q hq
  have hm := S.E_mem _ (S.A.add_mem hpA (S.A.neg_mem hqA))
  rw [S.E_add _ hpA _ (S.A.neg_mem hqA), S.E_Lg p hp] at hm
  have hq0 := S.P_ne_zero q hq
  have h1 := E_neg_mul S hqA
  rw [S.E_Lg q hq] at h1
  have : S.E (-S.Lg q) = q⁻¹ := eq_inv_of_mul_eq_one_left h1
  rwa [this, ← div_eq_mul_inv] at hm

/-- `−1 ∉ P` in characteristic 0 (re-review, `Neg1.lean`): `c = Lg(−1)` has `E(2c) = 1`, so
`2c = 0`, `c = 0` and `−1 = E 0 = 1`. **No `A` changes this**: `log(−1) = iπ` is outside every
exp/log structure. -/
theorem neg_one_not_mem_P [CharZero L] : (-1 : L) ∉ S.P := by
  intro h
  set c := S.Lg (-1) with hc
  have hcA : c ∈ S.A := S.Lg_mem _ h
  have hE : S.E c = -1 := S.E_Lg _ h
  have h2 : S.E (c + c) = 1 := by rw [S.E_add _ hcA _ hcA, hE]; ring
  have h3 : S.Lg (S.E (c + c)) = c + c := S.Lg_E _ (S.A.add_mem hcA hcA)
  have h4 : S.Lg (S.E 0) = 0 := S.Lg_E _ S.A.zero_mem
  rw [h2] at h3
  rw [S.E_zero, h3] at h4
  have hc0 : c = 0 := by
    have : (2 : L) * c = 0 := by rw [two_mul]; exact h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [hc0, S.E_zero] at hE
  have : (2 : L) = 0 := by linear_combination hE
  exact two_ne_zero this

end ExpLog

namespace Expr

variable {L : Type u} [Field L] [Differential L]

/-- **D2.** The value of `e` (total: `0⁻¹ = 0`, `E` and `Lg` junk outside `A` and `P`). -/
def eval (S : ExpLog L) (X : L) : Expr → L
  | .x => X
  | .rat q => (q : L)
  | .add a b => a.eval S X + b.eval S X
  | .mul a b => a.eval S X * b.eval S X
  | .neg a => - a.eval S X
  | .inv a => (a.eval S X)⁻¹
  | .zpow a k => a.eval S X ^ k
  | .exp a => S.E (a.eval S X)
  | .log a => S.Lg (a.eval S X)

/-- **D2.** `e` is defined in `S` at `X`: every inverted argument (and every argument of a
negative power) is nonzero, every `exp` argument is in `A`, and every `log` argument is in `P`
(the **conditions**, listed by `conditions`). -/
def Defined (S : ExpLog L) (X : L) : Expr → Prop
  | .x | .rat _ => True
  | .add a b | .mul a b => a.Defined S X ∧ b.Defined S X
  | .neg a => a.Defined S X
  | .inv a => a.Defined S X ∧ a.eval S X ≠ 0
  | .zpow a k => a.Defined S X ∧ (k < 0 → a.eval S X ≠ 0)
  | .exp a => a.Defined S X ∧ a.eval S X ∈ S.A
  | .log a => a.Defined S X ∧ a.eval S X ∈ S.P

/-- **D2.** One condition for `e` to be defined (review M-1). In the real model on an interval
`I`: `nonzero a`, `a` is not identically zero on `I` (`a ≠ 0` in `L`); `expArg a`, `a` is analytic
on `I` (`a ∈ A`); `logArg a`, `a` is analytic and positive on `I` (`a ∈ P`). v1 listed only the `log` arguments and said that
"`A` is everything"; it is not, and `exp(1/x)` has a condition (`expArg (1/x)`) and no `log`. -/
-- (v3, re-review L-2: in the model these are statements about elements of `L`: `nonzero a` is
-- "not identically zero on `I`", so `1/x` on `I ∋ 0` is defined; a caller who wants a pointwise
-- meaning restricts `I`. `expArg`, `logArg` likewise as elements of `A` and `P`.)
inductive Cond where
  | nonzero (a : Expr)
  | expArg (a : Expr)
  | logArg (a : Expr)
  deriving DecidableEq, Repr

/-- **D2.** The conditions of `e`, one per `inv`, negative `zpow`, `exp` and `log` subterm,
computed from `e` in `e.subterms` order. The output of `integrateExpr` lists them (S6); the
statements assume `Defined`, which is exactly all of them (`defined_iff_conditions`). -/
def conditions (e : Expr) : List Cond :=
  e.subterms.filterMap fun
    | .inv a => some (.nonzero a)
    | .zpow a k => if k < 0 then some (.nonzero a) else none
    | .exp a => some (.expArg a)
    | .log a => some (.logArg a)
    | _ => none

/-- **D2.** What a condition says in `S` at `X`. -/
def Cond.Holds (S : ExpLog L) (X : L) : Cond → Prop
  | .nonzero a => a.eval S X ≠ 0
  | .expArg a => a.eval S X ∈ S.A
  | .logArg a => a.eval S X ∈ S.P

/-- The local condition of one node (`Defined` is these, over all subterms: `defined_iff`). -/
def LocalOK (S : ExpLog L) (X : L) : Expr → Prop
  | .inv a => a.eval S X ≠ 0
  | .zpow a k => k < 0 → a.eval S X ≠ 0
  | .exp a => a.eval S X ∈ S.A
  | .log a => a.eval S X ∈ S.P
  | _ => True

/-- `Defined` is the local condition at every subterm; in particular every obligation is in `P`.
(Statement for sign-off; proof: induction on `e` with `post`'s membership, stage S1.) -/
theorem defined_iff (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ s ∈ e.subterms, s.LocalOK S X := by
  sorry

/-- **The output's conditions are complete** (review M-1): `e` is defined exactly when every
listed condition holds. (Statement for sign-off; from `defined_iff`, stage S1.) -/
theorem defined_iff_conditions (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ c ∈ e.conditions, c.Holds S X := by
  sorry

end Expr

/-! ## D3: certificates (witnesses only) -/

/-- **D3.** The witness at one visited position. `plain`: a node other than `exp`/`log` (no
witness). `gen`: this `exp`/`log` subterm becomes a new tower step. `rw N k`: this subterm is
rewritten over the steps so far: for `exp a`, `N = 1` and `a = Σ kⱼθⱼ`, value `∏ ρⱼ^{kⱼ}`; for
`log u`, `N = 1` and `u = ∏ ρⱼ^{kⱼ}`, value `Σ kⱼθⱼ`. (`N` is kept so that a forged `N ≠ 1`
is visible and rejected; ADR 0008 defers `N ≥ 2`: rescaling for `exp`, and the sign for `log`.)
`k` is a list whose length must be the current level (no trailing entries, rule 9b). -/
inductive Ann where
  | plain
  | gen
  | rw (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D3.** A representation certificate: positions of `e.subterms` in visiting order (children
before parents, each once, all of them), each with its witness. The tower, the values and every
identity are **computed** by the checker (D4); nothing here is problem data. -/
structure RepCert where
  visit : List (ℕ × Ann)
  deriving Repr

/-! ## D4: the checker -/

/-- The checker's state: the tower built so far and the value of each visited position, at the
current top level. -/
structure St where
  n : ℕ
  T : Tower n
  val : List (ℕ × Lvl n)

namespace St

def init : St := ⟨0, .base, []⟩

def get (s : St) (p : ℕ) : Option (Lvl s.n) := (s.val.find? (·.1 = p)).map (·.2)

def getE (s : St) (p : ℕ) : Except String (Lvl s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def set (s : St) (p : ℕ) (v : Lvl s.n) : St := ⟨s.n, s.T, s.val ++ [(p, v)]⟩

/-- Add a step: every value moves up a level; the position's value is the new generator. -/
def push (s : St) (st : Step s.n) (p : ℕ) : St :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)]⟩

end St

/-- An exponent list as a vector; the length is checked separately. -/
def vecOf (k : List ℤ) (n : ℕ) : Fin n → ℤ := fun j => k.getD j 0

/-- `Σ kⱼ θⱼ` with integer coefficients. -/
def combZ {n : ℕ} (k : Fin n → ℤ) (g : Fin n → Lvl n) : Lvl n := combQ (fun j => (k j : ℚ)) g

/-- The position of a child (subterms are deduplicated, so the index is unique). -/
def posOf (sub : List Expr) (c : Expr) : ℕ := sub.idxOf c

/-- **D4, one visit.** Check the witness `a` at position `p` and extend the state. Every value is
computed from the children's values; every identity is decided exactly in `Lvl` (`DecidableEq`). -/
def visitOne (sub : List Expr) (s : St) (p : ℕ) (a : Ann) : Except String St := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  match node, a with
  | .x, .plain => pure (s.set p (Lvl.x s.n))
  | .rat q, .plain => pure (s.set p (q : Lvl s.n))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b k, .plain => do
      let v ← ch b
      if k < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ k))
  | .exp b, .gen => do
      let v ← ch b
      pure (s.push (.exp v) p)
  | .log b, .gen => do
      let v ← ch b
      if h : v = 0 then throw s!"position {p}: log 0" else pure (s.push (.log v h) p)
  | .exp b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: exp rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ combZ (vecOf k s.n) s.T.theta then throw s!"position {p}: exp identity fails"
      pure (s.set p (radProd (vecOf k s.n) s.T.rad))
  | .log b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: log rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ radProd (vecOf k s.n) s.T.rad then throw s!"position {p}: log identity fails"
      pure (s.set p (combZ (vecOf k s.n) s.T.theta))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **D4.** Run the visits in order. -/
def walk (sub : List Expr) (vs : List (ℕ × Ann)) : Except String St :=
  vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) St.init

/-- **D4.** Is the tower regular? (ADR 0006's `checkTower`, S6.) -/
def regularB {n : ℕ} (T : Tower n) : Bool :=
  match checkTower T with
  | .regular => true
  | _ => false

/-- **D4.** The checked output: a regular tower, the value of every subterm, and of `e`. -/
structure RepOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  top : Lvl n

/-- **D4.** The representation checker: walk all positions, check regularity, return the tower
and the value of `e` (the last position). -/
def repOf (e : Expr) (c : RepCert) : Except String RepOut := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularB s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-! ## D5: reports -/

/-- **D5.** A report's claim at the cited position (unvisited, its children visited):
* `undefined`: the argument of an `inv`, of a negative `zpow` or of a `log` is `0`;
* `logConst N k κ`: `uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constant `log κ`); kind
  **`undefined`** when `κ = −1` (v3): then `−1 ∈ P` would follow, and no structure has that;
* `expConst N k q`: `N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0` (a new constant `e^q`);
* `expRoot N k`: `N·a = Σ kⱼθⱼ`, `N ≥ 2`, `gcd(N, k) = 1`: `exp(a)ᴺ = ∏ρⱼ^{kⱼ}`; kind
  **`rootOverLog`** if some log step has `N ∤ kⱼ` (an `N`-th root of a product with a log step's
  argument, e.g. `√x`; not a claim that the value is outside `ℚ(x)`: `exp(½·log(x²))` is
  `rootOverLog` and is `±x`), otherwise an **exp pair** (a rescaled exp generator expresses it;
  deferred);
* `logRoot N k`: `uᴺ = ∏ρⱼ^{kⱼ}`, `N ≥ 2`, `gcd(N, k) = 1` (a **log pair**: `log u = Σ (kⱼ/N)θⱼ`
  up to the sign of the root; deferred). -/
inductive Report where
  | undefined
  | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)
  | expConst (N : ℕ) (k : List ℤ) (q : ℚ)
  | expRoot (N : ℕ) (k : List ℤ)
  | logRoot (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D5.** A report certificate: the visits before the cited position, the cited position, and
the claim. **The position is a witness** (v2; review M-4): the checker accepts any position that
is unvisited and whose children are all visited, so by itself it does not fix which subterm is
cited; the relation is checked there and is true wherever it is cited. `integrateExpr`'s citation
**is** computed from `e`: it is the builder's (`integrateExpr_report_build`), the next position in
`visitOrder e` (`build_report_order`). v1 computed the position as the first such position in
index order; the builder could then report at a different one (`log 2 + e¹ + e²`: `failed`). -/
structure ReportCert where
  visit : List (ℕ × Ann)
  pos : ℕ
  rep : Report
  deriving Repr

/-- `gcd(N, k₁, …, kₙ)`. -/
def gcdL (N : ℕ) (k : List ℤ) : ℕ := k.foldl (fun g z => Nat.gcd g z.natAbs) N

/-- Whether step `j` is a log step. -/
def Tower.isLog : {n : ℕ} → Tower n → Fin n → Bool
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases true fun i => Tower.isLog T i
  | _, .snoc T (.exp _) => Fin.lastCases false fun i => Tower.isLog T i

/-- The kind of a checked report (computed from the checked data, never supplied). -/
inductive ReportKind where
  | undefined | logConst | expConst | rootOverLog | expPair | logPair
  deriving DecidableEq, Repr

/-- **D5.** The checked output of a report. -/
structure ReportOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  pos : ℕ
  kind : ReportKind

/-- **D5.** May position `p` be cited: in range, unvisited, and every child visited? -/
def citable (sub : List Expr) (s : St) (p : ℕ) : Bool :=
  (s.get p).isNone && (sub[p]?.map fun e => e.children.all fun c => (s.get (posOf sub c)).isSome)
      == some true

/-- **D5.** The report checker. -/
def checkReport (e : Expr) (w : ReportCert) : Except String ReportOut := do
  let sub := e.subterms
  let s ← walk sub w.visit
  if !regularB s.T then throw "the tower is not regular"
  let p := w.pos
  if !citable sub s p then throw "the cited position is visited, out of range, or has a child not visited"
  let some node := sub[p]? | throw "the cited position is out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  let out (k : ReportKind) : ReportOut := ⟨s.n, s.T, s.val, p, k⟩
  match w.rep, node with
  | .undefined, .inv b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .undefined, .zpow b k => do
      if ¬ (k < 0 ∧ (← ch b) = 0) then throw "undefined: not a negative power of 0"
      pure (out .undefined)
  | .undefined, .log b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .logConst N k κ, .log b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ κ = 1 ∨ κ = 0 ∨ gcdL N k ≠ 1 then throw "logConst: shape"
      if v ^ N ≠ (κ : Lvl s.n) * radProd (vecOf k s.n) s.T.rad then throw "logConst: identity fails"
      -- v3 (re-review M-1): `κ = −1` would put `−1 = uᴺ/∏ρᵏ` in `P`, which no structure allows
      -- (`ExpLog.neg_one_not_mem_P`): the cited subterm is defined nowhere
      pure (out (if κ = -1 then .undefined else .logConst))
  | .expConst N k q, .exp b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ q = 0 ∨ gcdL N k ≠ 1 then throw "expConst: shape"
      if (N : Lvl s.n) * v ≠ (q : Lvl s.n) + combZ (vecOf k s.n) s.T.theta then
        throw "expConst: identity fails"
      pure (out .expConst)
  | .expRoot N k, .exp b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "expRoot: shape"
      if (N : Lvl s.n) * v ≠ combZ (vecOf k s.n) s.T.theta then throw "expRoot: identity fails"
      let kv := vecOf k s.n
      let alg := (List.finRange s.n).any fun j => Tower.isLog s.T j && (kv j % (N : ℤ) != 0)
      pure (out (if alg then .rootOverLog else .expPair))
  | .logRoot N k, .log b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "logRoot: shape"
      if v = 0 ∨ v ^ N ≠ radProd (vecOf k s.n) s.T.rad then throw "logRoot: identity fails"
      pure (out .logPair)
  | _, _ => throw "the report does not fit the cited node"

/-! ## D6: what the reports mean (statements) -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D6.** `φ` represents the visited subterms: a differential ring hom from the top level,
`x ↦ X`, each visited position's value to the subterm's value. -/
def IsRep (sub : List Expr) {n : ℕ} (T : Tower n) (vals : List (ℕ × Lvl n)) (S : ExpLog L)
    (X : L) (φ : Lvl n →+* L) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (Lvl.x n) = X ∧
    ∀ pv ∈ vals, φ pv.2 = (sub.getD pv.1 .x).eval S X

/-- **D6.** The claim of a checked report, in `S` at `X`, for `e` defined there. `undefined`
claims that `e` is defined nowhere (stated separately, `report_undefined`). The others give a
representation of the visited subterms and the relation at the cited subterm. -/
def ReportOut.Holds (e : Expr) (o : ReportOut) (r : Report) (S : ExpLog L) (X : L) : Prop :=
  ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧
    match r, e.subterms.getD o.pos .x with
    | .logConst N k κ, .log b =>
        ∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧
          (N : L) * S.Lg (b.eval S X) = c + φ (combZ (vecOf k o.n) o.T.theta)
    | .expConst N k q, .exp b =>
        (q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ (radProd (vecOf k o.n) o.T.rad)
    | .expRoot N k, .exp b =>
        2 ≤ N ∧ (S.E (b.eval S X)) ^ N = φ (radProd (vecOf k o.n) o.T.rad)
    | .logRoot N k, .log b =>
        2 ≤ N ∧ (b.eval S X) ^ N = φ (radProd (vecOf k o.n) o.T.rad) ∧
          (N : L) * S.Lg (b.eval S X) = φ (combZ (vecOf k o.n) o.T.theta)
    | _, _ => True

end Meaning

/-! ## D7: the builder (untrusted search; its output is checked by D4/D5) -/

/-- A rational constant of `Lvl n`, if it is one (exact: `spanQ` on the family `(1)`). -/
def ratOf {n : ℕ} (v : Lvl n) : Option ℚ :=
  (spanQ (fun _ : Fin 1 => (1 : Lvl n)) v).map (· 0)

/-- Lift an element `k` levels up. -/
def liftK : (k : ℕ) → {i : ℕ} → Lvl i → Lvl (i + k)
  | 0, _, a => a
  | k + 1, _, a => Lvl.up (liftK k a)

/-- The `i`-th generator (`0` is `x`) of `Lvl m`. -/
def genAt (m i : ℕ) : Lvl m := if h : i < m + 1 then Lvl.gens m ⟨i, h⟩ else 0

/-- The `exp` and `log` subterms that occur **inside some `exp` argument**, children first
(positions in `e.subterms`): the only ones the exp groups' free reading needs as generators. (v1
first used all `exp`/`log` subterms; `spanQ` at `Lvl 3` then took 480–625 s on two test inputs.)
-/
def elPos (sub : List Expr) : List ℕ :=
  let inner : List Expr := sub.flatMap fun e => match e with
    | .exp a => a.subterms.filter fun s => match s with
      | .exp _ | .log _ => true
      | _ => false
    | _ => []
  (List.range sub.length).filter fun p => match sub[p]? with
    | some s => s ∈ inner
    | none => false

/-- **The free reading** of an expression: its `exp`/`log` subterms as independent generators of
`Lvl m` (`m` = their number). `none` on a division by `0`. Used only to order the visits. -/
def freeVal (sub : List Expr) (m : ℕ) (els : List ℕ) : Expr → Option (Lvl m)
  | .x => some (Lvl.x m)
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← freeVal sub m els a) + (← freeVal sub m els b))
  | .mul a b => do pure ((← freeVal sub m els a) * (← freeVal sub m els b))
  | .neg a => do pure (- (← freeVal sub m els a))
  | .inv a => do
      let v ← freeVal sub m els a
      if v = 0 then none else pure v⁻¹
  | .zpow a k => do
      let v ← freeVal sub m els a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | e@(.exp _) | e@(.log _) => some (genAt m (els.idxOf (posOf sub e) + 1))

/-- Keep the first occurrence of each entry. -/
def dedupKeep (l : List ℕ) : List ℕ :=
  l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) []

/-- The relative exponent `a/b` of `v` against `h` (`vᵇ = κ·hᵃ`, `κ ∈ ℚ`, `1 ≤ a, b ≤ 4`), if any:
the log groups' test (untrusted; a bounded search, enough for the forms in the review, L-5). -/
def powRatio {m : ℕ} (h v : Lvl m) : Option ℚ :=
  if h = 0 ∨ v = 0 then none else
  let cands := (List.range 4).flatMap fun b => (List.range 4).map fun a => ((a + 1 : ℕ), (b + 1 : ℕ))
  (cands.find? fun ab => (ratOf (v ^ ab.2 / h ^ ab.1)).isSome).map fun ab => (ab.1 : ℚ) / ab.2

/-- Group `(position, free value)` pairs: a member joins the first group whose head it relates
to by `rel` (`some c`, `c ≠ 0`), with factor `|c|`; else it starts a group (factor `1`). Returns
each group of two or more members' smallest-factor member (the **base**). -/
def groupBases {m : ℕ} (rel : Lvl m → Lvl m → Option ℚ) (items : List (ℕ × Lvl m)) : List ℕ :=
  let groups : List (Lvl m × List (ℚ × ℕ)) := items.foldl (fun gs pv =>
    match gs.findIdx? (fun g => ((rel g.1 pv.2).filter (· ≠ 0)).isSome) with
    | some i =>
      let hd : Lvl m := (gs[i]?.map (·.1)).getD 1
      let c := (rel hd pv.2).getD 1
      gs.modify i fun g => (g.1, g.2 ++ [(|c|, pv.1)])
    | none => gs ++ [(pv.2, [(1, pv.1)])]) []
  groups.filterMap fun g =>
    if g.2.length < 2 then none else
    (g.2.foldl (fun best cp => match best with
      | none => some cp
      | some b => if cp.1 < b.1 then some cp else some b) none).map (·.2)

/-- The **signature** of a `log` argument: the positions of the `exp`/`log` subterms inside it.
Log groups form only within one signature, read in `Lvl` of that signature's size. A group can
be missed (the list is ordered, an `exp` rewrite inside changes it, `powRatio`'s search is
bounded); that costs a report, never a wrong answer (v3, re-review L-1) (v2: reading
all `log` arguments over every inner `exp`/`log` subterm took 363 s on `log(eˣ) + exp(log x) +
log(log x)`, `ratOf` at `Lvl 2` about 4 s per call). -/
def logSig (sub : List Expr) (a : Expr) : List ℕ :=
  dedupKeep ((a.subterms.filter fun s => match s with
    | .exp _ | .log _ => true
    | _ => false).map (posOf sub))

/-- **D7, the base-generator-first order. A provenance body (v3, re-review M-2; signed off with
`decide` and `build`):** its correctness is not needed for soundness (every certificate the
checker accepts gives a true answer), only for *which* true answer `integrateExpr` gives. **Exp groups:** read every `exp` argument freely
(`freeVal`, over `elPos`); the `exp` subterms whose free arguments differ by a nonzero rational
factor. **Log groups** (v2, review L-5): the `log` subterms with the same signature (`logSig`)
whose free arguments, read over that signature, are related by `vᵇ = κ·uᵃ` (`κ ∈ ℚ`,
`1 ≤ a, b ≤ 4`). In each group of two or more, the member with the smallest absolute factor
(exponent) is the base. The visiting order is each base's subterms (children first; bases
in position order), then all positions in post-order. Untrusted: any children-first order is
accepted by the checker; the order is part of `integrateExpr`'s body (`build_rep_order`,
`build_report_order`). -/
def visitOrder (e : Expr) (baseFirst : Bool := true) : List ℕ :=
  let sub := e.subterms
  let all := List.range sub.length
  if !baseFirst then all else
  let els := elPos sub
  let m := els.length
  let exps : List (ℕ × Lvl m) := all.filterMap fun p => match (sub[p]? : Option Expr) with
    | some (Expr.exp a) => (freeVal sub m els a).map fun v => (p, v)
    | _ => none
  let expRel (h v : Lvl m) : Option ℚ :=
    if h = 0 then none else (spanQ (fun _ : Fin 1 => h) v).map (· 0)
  let logs : List (ℕ × Expr) := all.filterMap fun p => match (sub[p]? : Option Expr) with
    | some (Expr.log a) => some (p, a)
    | _ => none
  let sigs : List (List ℕ) := (logs.map fun pa => logSig sub pa.2).foldl
    (fun acc g => if g ∈ acc then acc else acc ++ [g]) []
  let logBases : List ℕ := sigs.flatMap fun g =>
    groupBases powRatio ((logs.filter fun pa => logSig sub pa.2 = g).filterMap fun pa =>
      (freeVal sub g.length g pa.2).map fun v => (pa.1, v))
  let bases := (groupBases expRel exps ++ logBases).mergeSort (· ≤ ·)
  let pre := bases.flatMap fun p => match sub[p]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  dedupKeep (pre ++ all)

/-- **D7.** The builder's outcome (unchecked). -/
inductive BuildOut where
  | rep (c : RepCert)
  | report (w : ReportCert)
  | failed (msg : String)
  deriving Repr

/-- **D7, a provenance body (v3, re-review M-2).** The witness at one position, or a report (structure-theorem witnesses, ADR 0006:
`spanQ` on the step targets; `N = denL r`, `kⱼ = N·rⱼ`; `q`, `κ` read off with `ratOf`). -/
def decide (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : Expr) : Except (Option Report) (Lvl s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error none
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .inv b => do if (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .zpow b k => do if k < 0 ∧ (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .exp b => do
      let v ← ch b
      match spanQ s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf ((N : Lvl s.n) * v - combZ (vecOf k s.n) s.T.theta) with
        | none => throw none
        | some q =>
          if q ≠ 0 then throw (some (.expConst N k q))
          else if N = 1 then pure (.rw 1 k) else throw (some (.expRoot N k))
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      match spanQ s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf (v ^ N / radProd (vecOf k s.n) s.T.rad) with
        | none => throw none
        | some κ =>
          if κ ≠ 1 then throw (some (.logConst N k κ))
          else if N = 1 then pure (.rw 1 k) else throw (some (.logRoot N k))
  | _ => pure .plain

/-- **D7, a provenance body (v3, re-review M-2).** The builder: visit in `visitOrder`, decide each witness, advance with the checker's
own step (`visitOne`), and stop at the first report. -/
def build (e : Expr) (baseFirst : Bool := true) : BuildOut :=
  let sub := e.subterms
  let rec go : List ℕ → St → List (ℕ × Ann) → BuildOut
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decide sub s p with
      | .error (some r) => .report ⟨acc, p, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrder e baseFirst) St.init []

/-! ## D8: integration of expressions -/

/-- **D8.** The answer for an expression: `risch` on a checked representation, or a checked
report, or a builder failure. `ran` records that the answer is **`risch` on the computed tower and
value** (`integrateExpr_ran`). -/
inductive ExprResult (e : Expr) where
  | ran (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) (r : RischResult o.T o.top)
  | report (w : ReportCert) (o : ReportOut) (h : checkReport e w = .ok o)
  | failed (msg : String)

/-- **D8.** Build, check, integrate. -/
def integrateExpr (e : Expr) : ExprResult e :=
  match build e with
  | .rep c =>
    match h : repOf e c with
    | .ok o => .ran c o h (risch o.T o.top)
    | .error m => .failed m
  | .report w =>
    match h : checkReport e w with
    | .ok o => .report w o h
    | .error m => .failed m
  | .failed m => .failed m

/-! ## Statements for sign-off -/

section Statements

variable {L : Type u} [Field L] [Differential L]

/-- **S3a (embedding lemma, base).** `X′ = 1` in characteristic 0 makes `x ↦ X` a differential
embedding of `ℚ(x)`. (`X` is transcendental over `ℚ`: an algebraic `X` has `X′ = 0`.) -/
theorem exists_base [CharZero L] (X : L) (hX : X′ = 1) :
    ∃ φ : Lvl 0 →+* L, (∀ a, φ ((Tower.base : Tower 0).D a) = (φ a)′) ∧ φ (Lvl.x 0) = X := by
  sorry

/-- **Characteristic `p` (checklist item 2).** No ring hom from `ℚ(x)` into a field of
characteristic `p > 0`, so Rep needs `[CharZero L]`: the trivial structure exists there, and `x`
is defined in it. (v1 had only `ZMod 2`; review L-6.) -/
theorem no_hom_charP {F : Type u} [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) (φ : Lvl 0 →+* F) :
    False := by
  have h : (p : Lvl 0) * (p : Lvl 0)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp)
  have h2 := congrArg φ h
  rw [map_mul, map_one, map_natCast, CharP.cast_eq_zero, zero_mul] at h2
  exact zero_ne_one h2

/-- The law a generator's value must satisfy over `φ`. -/
def StepLaw {k : ℕ} (T : Tower k) (φ : Lvl k →+* L) : Step k → L → Prop
  | .log u _, y => y′ = φ (T.D u) / φ u
  | .exp b, y => y ≠ 0 ∧ y′ = φ (T.D b) * y

/-- **S3 (the embedding lemma).** Over a tower that stays regular, a lawful value of the new
generator extends a differential embedding by one level. **Nothing is assumed about `L`'s
constants**: transcendence comes from the regularity of `Lvl`'s tower (an algebraic `y` would
give, from the coefficients of its minimal polynomial, `D(t − v) = 0` for log and
`D(tᴺ/z) = 0` for exp, a new constant). -/
theorem extend_step {k : ℕ} (T : Tower k) (s : Step k) (hT : IsRegularTower (T.snoc s))
    (φ : Lvl k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLaw T φ s y) :
    ∃ ψ : Lvl (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (Lvl.up a) = φ a) ∧ ψ (Lvl.t k) = y := by
  sorry

/-- **Rep (the headline representation theorem).** A checked certificate gives a regular tower
in which every subterm of `e` has a value, and **in every exp/log structure in which `e` is
defined**, a differential embedding of the tower sends each value to the subterm's value, and
the top value to `e`'s. -/
theorem repOf_sound [CharZero L] (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    IsRegularTower o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X →
      ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval S X := by
  sorry

/-- **R-undefined.** A checked report of kind `undefined`: `e` is defined in **no** exp/log
structure (of characteristic 0, with `X′ = 1`). **Extended in v3**: the kind is `undefined` for an
`undefined` claim (a zero argument) **and** for a `logConst` claim with `κ = −1` (re-review M-1;
proof route: `IsRep` on the visited prefix puts `uᴺ` and `∏ρᵏ` in `P`, so `div_mem_P` would put
`−1` in `P`, against `neg_one_not_mem_P`). -/
theorem report_undefined [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hk : o.kind = .undefined) (S : ExpLog L) (X : L)
    (hX : X′ = 1) : ¬ e.Defined S X := by
  sorry

/-- **R (the other reports).** A checked report's relation holds in every exp/log structure in
which `e` is defined: `logConst` gives a constant `c` with `E c = κ ≠ 1`; `expConst` the factor
`E q`, `q ≠ 0`; `expRoot` and `logRoot` an `N`-th power relation, `N ≥ 2`. The checked tower is
regular. -/
theorem report_sound [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) : IsRegularTower o.T ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X → o.Holds e w.rep S X := by
  sorry

/-- `log u + log(−u)` is defined in no structure (characteristic 0; re-review, `Neg1.lean`). -/
theorem log_add_log_neg_undefined [CharZero L] (S : ExpLog L) (u : Expr) (X : L) :
    ¬ (Expr.add (.log u) (.log (.neg u))).Defined S X := by
  rintro ⟨⟨_, hu⟩, ⟨_, hnu⟩⟩
  simp only [Expr.eval] at hu hnu
  have := S.div_mem_P hnu hu
  rw [neg_div, div_self (S.P_ne_zero _ hu)] at this
  exact S.neg_one_not_mem_P this

/-- `log(−1)` is defined in no structure (characteristic 0; re-review, `Neg1.lean`). -/
theorem log_neg_one_undefined [CharZero L] (S : ExpLog L) (X : L) :
    ¬ (Expr.log (.rat (-1))).Defined S X := by
  rintro ⟨_, h⟩
  simp only [Expr.eval, Rat.cast_neg, Rat.cast_one] at h
  exact S.neg_one_not_mem_P h

/-- The new constant is not `0`, and differs from every constant whose `E` is `1`: `κ ≠ 1`, so
`c ≠ 0` (`E 0 = 1`). (Corollary of R; for the record.) -/
theorem logConst_ne_zero [CharZero L] (S : ExpLog L) {c : L} (hc : c ∈ S.A) {κ : ℚ} (hκ : κ ≠ 1)
    (hE : S.E c = κ) : c ≠ 0 := by
  rintro rfl
  rw [S.E_zero] at hE
  have h1 : ((κ : ℚ) : L) = ((1 : ℚ) : L) := by rw [← hE, Rat.cast_one]
  exact hκ (Rat.cast_injective h1)

/-- **Body equation of D8 (rule 9c).** The answer of `ran` is `risch` on the computed tower and
value: nothing is chosen. -/
theorem integrateExpr_ran (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : r = risch o.T o.top := by
  sorry

/-- **Body equation of D8, `ran` (H-1).** The certificate is the builder's. -/
theorem integrateExpr_ran_build (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : build e = .rep c := by
  sorry

/-- **Body equation of D8, `report` (H-1).** The report certificate, and so the cited position,
is the builder's. -/
theorem integrateExpr_report_build (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hr : integrateExpr e = .report w o h) : build e = .report w := by
  sorry

/-- **Body equation of D7, the order (H-1).** A representation built by `build` visits exactly
`visitOrder e`, in that order. -/
theorem build_rep_order (e : Expr) (c : RepCert) (hb : build e = .rep c) :
    c.visit.map Prod.fst = visitOrder e := by
  sorry

/-- **Body equation of D7, the order (H-1).** A report built by `build` visits a prefix of
`visitOrder e` and cites the next position of `visitOrder e`: the citation is computed from `e`
(review M-4). -/
theorem build_report_order (e : Expr) (w : ReportCert) (hb : build e = .report w) :
    ∃ rest, visitOrder e = w.visit.map Prod.fst ++ w.pos :: rest := by
  sorry

/-- **Totality (H-1).** `integrateExpr` never answers `failed`: the builder's witnesses always
pass the checker (`ratOf` succeeds on a regular prefix; a `gen` is added exactly when `spanQ`
finds no relation, which is `checkTower`'s regularity criterion; `visitOrder` is children-first
and covers every position; a report cites the position the builder stopped at). -/
theorem integrateExpr_ne_failed (e : Expr) (m : String) : integrateExpr e ≠ .failed m := by
  sorry

/-- **D8, the meaning of an answer** in `S` at `X`, through the realization the embedding gives:
`integral` and `notElementary` are claims about `e.eval S X` in `L`. -/
def ExprResult.Holds {e : Expr} (S : ExpLog L) (X : L) : ExprResult e → Prop
  | .ran _ o _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .invalidTower _ => ¬ IsRegularTower o.T
    | .unknown (.parametricLogDeriv qs _) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .unknown _ => True
  | .report w o _ => if o.kind = .undefined then ¬ e.Defined S X else o.Holds e w.rep S X
  | .failed _ => True

/-- **E2E for any checked certificate** (review M-3 (a); rule 9c): `risch` on the tower and value
that **any** checked certificate computes gives an answer that holds, under E2E's hypotheses.
`integrateExpr_sound` is this at the builder's certificate. -/
theorem ran_sound (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) {C : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (ExprResult.ran c o h (risch o.T o.top)).Holds S X := by
  sorry

/-- **E2E (end to end).** If `L`'s constants are an algebraically closed `C` and `L` is
generated over `C` by `X` and the values of `e`'s subterms (as a realization is generated), then
in every exp/log structure on `L` in which `e` is defined, `integrateExpr e`'s answer holds. The
real model needs constants `ℂ`, so it enters through S7 (complexification), not here. -/
theorem integrateExpr_sound (e : Expr) {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (integrateExpr e).Holds S X := by
  sorry

/-- **E2E's existence half** (review M-3 (b)), as `exists_realization` pairs with
`risch_correct`: for every checked certificate, E2E's hypotheses are satisfiable, with `e`
defined. (The tower model `towerModel`, base-changed to `ℚ̄`: `ℚ` is algebraically closed in
`Lvl n`, whose constants are `ℚ`.) -/
theorem e2eModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  sorry

/-- **Certificate independence** (review M-3; question 5): two checked certificates for the same
`e` never give `integral` on one and `notElementary` on the other. (From `ran_sound` on both in
`e2eModel`'s model for `c₁`, and `HasElementaryIntegral.anyConstants`; `unknown` or a report
against an answer is incompleteness, not a contradiction.) -/
theorem ran_no_flip (e : Expr) (c₁ c₂ : RepCert) (o₁ o₂ : RepOut) (h₁ : repOf e c₁ = .ok o₁)
    (h₂ : repOf e c₂ = .ok o₂) (hi : ∃ a b, risch o₁.T o₁.top = .integral a b)
    (hn : risch o₂.T o₂.top = .notElementary) : False := by
  sorry

/-- **S1 (non-vacuity: the formal tower model; stated, not yet proved).** For every checked certificate there is an
exp/log structure on the computed tower's own field, with its own derivation, in which `e` is
defined and has the computed value (`A = ℤ-span θ`, `P = ⟨ρ⟩`, `E (Σ kθ) = ∏ ρᵏ`; well defined
because the `wⱼ` are ℚ-independent on a regular tower). This is why log rewrites need `N = 1`:
with `N ≥ 2` the sign of the root is lost, and `log(−(x+1)) + log(x+1)` over `log((x+1)²)` would
check while being defined nowhere (`DraftTests.lean`, "the sign conflict"). -/
theorem towerModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    letI : Differential (Lvl o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (Lvl o.n), e.Defined S (Lvl.x o.n) ∧ e.eval S (Lvl.x o.n) = o.top := by
  sorry

/-- **S1 (the constant-step control).** The axioms do not force `log(2x) = log x`: some
exp/log structure (on the tower `log x, exp 0`, with `Lg 2 = t₂`) has `log(2x)` and `log x`
defined with different values. -/
theorem logTwo_not_forced :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : CharZero L) (S : ExpLog L) (X : L),
      X′ = 1 ∧ (Expr.log (.mul (.rat 2) .x)).Defined S X ∧ (Expr.log .x).Defined S X ∧
      (Expr.log (.mul (.rat 2) .x)).eval S X ≠ (Expr.log .x).eval S X := by
  sorry

end Statements

section NegTwo

variable {L : Type} [Field L] [Differential L] [CharZero L]

omit [Differential L] in
theorem intCast_inj_L {n m : ℤ} (h : (n : L) = (m : L)) : n = m := Int.cast_injective h

omit [Differential L] in
theorem negTwo_zpow_inj {n m : ℤ} (h : ((-2 : L)) ^ n = (-2 : L) ^ m) : n = m := by
  have h' : (((-2 : ℚ) ^ n : ℚ) : L) = (((-2 : ℚ) ^ m : ℚ) : L) := by push_cast; exact h
  have hq := Rat.cast_injective h'
  have hsq : ((4 : ℚ)) ^ n = (4 : ℚ) ^ m := by
    have h4 : (4 : ℚ) = (-2) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, hq, ← zpow_mul, mul_comm]
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num) hsq

open Classical in
/-- An exp/log structure with `−2 ∈ P`: `A = ℤ` (as constants), `E n = (−2)ⁿ` (v3). -/
noncomputable def negTwo : ExpLog L where
  A := AddSubgroup.zmultiples 1
  P := Set.range fun n : ℤ => (-2 : L) ^ n
  E := fun a => if h : ∃ n : ℤ, a = n then (-2 : L) ^ h.choose else 1
  Lg := fun p => if h : ∃ n : ℤ, p = (-2 : L) ^ n then (h.choose : L) else 0
  P_ne_zero := by
    rintro p ⟨n, rfl⟩; exact zpow_ne_zero _ (by norm_num)
  E_mem := by
    rintro a ⟨n, rfl⟩
    have h : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    simp only [dif_pos h]; exact ⟨_, rfl⟩
  Lg_mem := by
    rintro p ⟨n, rfl⟩
    have h : ∃ k : ℤ, (-2 : L) ^ n = (-2 : L) ^ k := ⟨n, rfl⟩
    simp only [dif_pos h]; exact ⟨h.choose, by simp⟩
  E_add := by
    rintro a ⟨n, rfl⟩ b ⟨m, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    have hb : ∃ k : ℤ, m • (1 : L) = k := ⟨m, by simp⟩
    have hab : ∃ k : ℤ, n • (1 : L) + m • (1 : L) = k := ⟨n + m, by simp⟩
    simp only [dif_pos ha, dif_pos hb, dif_pos hab]
    have e1 : ha.choose = n := intCast_inj_L (by rw [← ha.choose_spec]; simp)
    have e2 : hb.choose = m := intCast_inj_L (by rw [← hb.choose_spec]; simp)
    have e3 : hab.choose = n + m := intCast_inj_L (by rw [← hab.choose_spec]; simp)
    rw [e1, e2, e3, zpow_add₀ (by norm_num)]
  E_Lg := by
    rintro p ⟨n, rfl⟩
    have h : ∃ k : ℤ, (-2 : L) ^ n = (-2 : L) ^ k := ⟨n, rfl⟩
    have e : h.choose = n := (negTwo_zpow_inj h.choose_spec).symm
    have h2 : ∃ k : ℤ, ((h.choose : ℤ) : L) = k := ⟨h.choose, rfl⟩
    simp only [dif_pos h, dif_pos h2]
    rw [← intCast_inj_L h2.choose_spec, e]
  Lg_E := by
    rintro a ⟨n, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    have e1 : ha.choose = n := intCast_inj_L (by rw [← ha.choose_spec]; simp)
    simp only [dif_pos ha]
    have h : ∃ k : ℤ, (-2 : L) ^ ha.choose = (-2 : L) ^ k := ⟨_, rfl⟩
    simp only [dif_pos h]
    rw [← negTwo_zpow_inj h.choose_spec, e1]; simp
  deriv_E := by
    rintro a ⟨n, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    simp only [dif_pos ha]
    have hc : ((-2 : L) ^ ha.choose) = (((-2 : ℚ) ^ ha.choose : ℚ) : L) := by push_cast; rfl
    have h1 : ((((-2 : ℚ) ^ ha.choose : ℚ) : L))′ = 0 := Risch.derivation_ratCast _ _
    have h2 : (n • (1 : L))′ = 0 := by
      have hn : n • (1 : L) = ((n : ℚ) : L) := by simp
      rw [hn]; exact Risch.derivation_ratCast _ _
    rw [h2, zero_mul, hc, h1]

end NegTwo

/-- **The `undefined` rule cannot cover every `κ < 0`** (v3; the brief's wording was "`κ < 0` and
`N = 1`"): `log(−2)` is defined in an exp/log structure on `ℚ(x)` with `X′ = 1` (`negTwo`:
`A = ℤ`, `E n = (−2)ⁿ`; `E` need not be continuous). So a `logConst` report with `κ = −2` claims a
relation that can hold, and only `κ = −1` is `undefined` (`neg_one_not_mem_P`). -/
theorem logNegTwo_defined :
    letI : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    ∃ S : ExpLog (Lvl 0), (Lvl.x 0)′ = 1 ∧ (Expr.log (.rat (-2))).Defined S (Lvl.x 0) := by
  let _ : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
  exact ⟨negTwo, Tower.D_base_x, trivial, ⟨1, by simp [Expr.eval]⟩⟩

end Risch.Build
````

## Appendix B: the draft's tests (`~/scratch/adr8/DraftTests.lean`, verbatim)

````lean
import Draft

/-!
# ADR 0008 draft v3: sanity tests and checklist controls (evaluated, `#guard`)

`shape e` runs the builder and then the checker on its output (no `risch`): `ok n=…` (a checked
representation over a regular tower of `n` steps), `report …` (a checked report and its computed
kind), or `failed …` / `rejected …`. `chk e c` and `chkR e w` run the checkers on hand-written
(forged) certificates.
-/

open Risch Risch.Build Expr

namespace T

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def q (r : ℚ) : Expr := .rat r
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def sub (a b : Expr) : Expr := a + -b
def dv (a b : Expr) : Expr := a * .inv b
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def chk (e : Expr) (c : RepCert) : String :=
  match repOf e c with
  | .ok o => s!"ok n={o.n}"
  | .error m => s!"rejected: {m}"

def chkR (e : Expr) (w : ReportCert) : String :=
  match checkReport e w with
  | .ok o => s!"report {kindS o.kind} at {o.pos}"
  | .error m => s!"rejected: {m}"

def shape (e : Expr) (baseFirst : Bool := true) : String :=
  match build e baseFirst with
  | .rep c => chk e c
  | .report w => chkR e w
  | .failed m => s!"failed: {m}"

/-! ## Honest controls: regular inputs build one generator per step, no rewrite, no report -/

#guard shape (Lg X * Lg (X + 1)) == "ok n=2"
#guard shape (E X + E (X * X)) == "ok n=2"
#guard shape (E (X * Lg X)) == "ok n=2"              -- xˣ: log x, exp(x·t₁)
#guard shape (E (X + 1)) == "ok n=1"                 -- e^{x+1} alone: a generator, not a report

/-! ## Rewrites within ℚ -/

#guard shape (Lg X + Lg (X * X)) == "ok n=1"           -- log(x²) = 2t₁
#guard shape (Lg (X * X) + Lg X) == "ok n=1"
  -- v2 groups logs (L-5): log x first, log(x²) = 2t₁. v1: "report logPair at 3" (r = 1/2,
  -- N = 2; log rewrites need N = 1); the control keeps v1's order:
#guard shape (Lg (X * X) + Lg X) (baseFirst := false) == "report logPair at 3"
#guard shape (E X + E (2 * X)) == "ok n=1"             -- e^{2x} = t₁²
#guard shape (E X * E (X * X) + E (X + X * X)) == "ok n=2"
#guard shape (Lg X + E (Lg X)) == "ok n=1"              -- exp(log x) = x
#guard shape (E X + Lg (E X)) == "ok n=1"               -- log(eˣ) = x
#guard shape (E (2 * Lg X)) == "ok n=1"                 -- exp(2 log x) = x²
#guard shape (Lg X + E X + Lg (X * E X)) == "ok n=2"   -- log(x eˣ) = t₁ + x

/-! ## The base-generator-first order (and its negative control) -/

#guard shape (E (2 * X) + E X) == "ok n=1"
#guard shape (E (2 * X) + E X) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * X + 2) + E (X + 1)) == "ok n=1"    -- the free reading sees 2x+2 = 2(x+1)
#guard shape (E (2 * X + 2) + E (X + 1)) (baseFirst := false) == "report expPair at 7"
#guard shape (E (q (1/2) * X) + E X) == "ok n=1"       -- base e^{x/2}: eˣ = t₁²
#guard shape (E X + E (q (1/2) * X)) == "ok n=1"
#guard shape (E X + E (q (1/2) * X)) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * (X * Lg X)) + E (X * Lg X)) == "ok n=2"  -- free reading: log x is a variable
-- R-exp-1183/1184's shape: the base eˣ is not a subterm, so a pair report (rule 14, the ADR):
-- base-first visits e^{2x} (factor 2/3) first, and cites e^{3x} (position 3): (e^{3x})² = t₁³
#guard shape (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"
#guard shape (dv (E (3 * X)) (sub (E (2 * X)) 1)) == "report expPair at 3"

/-! ## Reports: new constants, roots over logs, pairs, undefined -/

#guard shape (Lg X + Lg (2 * X)) == "report logConst at 4"   -- log 2
#guard shape (Lg 2) == "report logConst at 1"
#guard shape (Lg X + Lg (-X)) == "report undefined at 3"     -- κ = −1: −1 ∉ P (v3; v2: logConst)
#guard shape (Lg (-1)) == "report undefined at 2"             -- log(−1) (v3)
#guard shape (Lg X + Lg (-(2 * X))) == "report logConst at 5"  -- κ = −2: can be defined (`logNegTwo_defined`)
#guard shape (Lg (-2)) == "report logConst at 2"
#guard shape (E X + E (X + 1)) == "report expConst at 4"     -- e
#guard shape (E 1) == "report expConst at 1"
#guard shape (E X + E (q (1/2) * X + 1)) == "report expConst at 6"
#guard shape (E (q (1/2) * Lg X)) == "report rootOverLog at 4"  -- √x
#guard shape (E (q (1/3) * Lg X) * E X) == "report rootOverLog at 4"
-- the kind is a label, not "not in ℚ(x)" (L-1): exp(½·log(x²)) = ±x is `rootOverLog`
#guard shape (E (q (1/2) * Lg (X * X))) == "report rootOverLog at 5"
#guard shape (Lg X + E (q (1/2) * Lg (X * X))) == "ok n=1"
#guard shape (Lg (sub X X)) == "report undefined at 3"
#guard shape (dv 1 (sub (E X) (E X))) == "report undefined at 5"
#guard shape (pw (sub X X) (-1)) == "report undefined at 3"
#guard shape (E (Lg (sub X X))) == "report undefined at 3"
-- the sign conflict: log(−(x+1)) and log(x+1) over log((x+1)²); with N = 2 log rewrites this
-- would check while being defined nowhere. v2's log groups visit log(x+1) first, so log(−(x+1))
-- gives κ = −1, which v3 reports as `undefined` (v2: `logConst`); v1's order (the control) gives
-- the log pair.
#guard shape (Lg ((X + 1) * (X + 1)) + Lg (X + 1) + Lg (-(X + 1))) == "report undefined at 8"
#guard shape (Lg ((X + 1) * (X + 1)) + Lg (X + 1) + Lg (-(X + 1))) (baseFirst := false)
  == "report logPair at 5"

/-! ## Degenerate inputs -/

#guard shape (q 3) == "ok n=0"
#guard shape X == "ok n=0"
#guard shape (Lg 1) == "ok n=0"           -- rw N = 1, k = []: value 0
#guard shape (E 0) == "ok n=0"            -- rw: value 1
#guard shape (pw X 0) == "ok n=0"
#guard shape (pw (sub X X) 0) == "ok n=0" -- 0⁰ = 1: not undefined
#guard shape (E (Lg 1)) == "ok n=0"
#guard shape (Lg (E 0)) == "ok n=0"
#guard shape (Lg X + Lg 1) == "ok n=1"    -- a zero exponent vector at level 1: rw 1 [0]

/-! ## Forged representation certificates (rule 9b), on `e₁ = log x + log(2x)` and others.
Positions of `e₁`: 0 `x`, 1 `log x`, 2 `2`, 3 `2x`, 4 `log(2x)`, 5 the sum. -/

def e₁ : Expr := Lg X + Lg (2 * X)
#guard e₁.subterms.length == 6

-- κ = 2 hidden as κ = 1: `log(2x) = t₁` (the realization-blind rewrite) is rejected
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: log identity fails"
-- the honest certificate with log(2x) as a second generator: the tower is irregular
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₂ : Expr := Lg X + Lg (X * X)   -- 0 x, 1 log x, 2 x², 3 log x², 4 sum
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩ == "ok n=1"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 0 [2]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 2 [4]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 2
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2, 0]), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- trailing 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 []), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- too short
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [3]), (4, .plain)]⟩
  == "rejected: position 3: log identity fails"                               -- wrong k
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .gen), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 2: the witness does not fit the node"               -- gen at `x²`
#guard chk e₂ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 1: the witness does not fit the node"               -- log without witness
#guard chk e₂ ⟨[(0, .plain), (2, .plain), (3, .gen), (1, .rw 1 [1]), (4, .plain)]⟩
  == "rejected: position 1: log identity fails"   -- log x over log x² needs N = 2: not a rewrite
#guard chk e₂ ⟨[(1, .gen), (0, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 used before it is visited"                         -- parent first
#guard chk e₂ ⟨[]⟩ == "rejected: not every subterm is visited"                -- empty witness
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2])]⟩
  == "rejected: not every subterm is visited"                                 -- missing root
#guard chk e₂ ⟨[(0, .plain), (0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 visited twice"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain), (9, .plain)]⟩
  == "rejected: position 9 out of range"

def e₃ : Expr := E X + E (X + 1)     -- 0 x, 1 eˣ, 2 1, 3 x+1, 4 e^{x+1}, 5 sum
-- e^{x+1} = t₁ (dropping the constant `e`, as SymPy's TODO does) is rejected
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: exp identity fails"
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₄ : Expr := E X + E (2 * X)     -- 0 x, 1 eˣ, 2 2, 3 2x, 4 e^{2x}, 5 sum
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [2]), (5, .plain)]⟩
  == "ok n=1"
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 2 [2]), (5, .plain)]⟩
  == "rejected: position 4: exp rewrite needs N = 1"                          -- N = 2 (rescale)
#guard chk e₄ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen), (1, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 1: exp identity fails"         -- eˣ = t₁ over e^{2x}: needs a rescale

def e₅ : Expr := Lg (sub X X)        -- 0 x, 1 −x, 2 x − x, 3 log(x − x)
#guard chk e₅ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .gen)]⟩
  == "rejected: position 3: log 0"

/-! ## Forged reports (rule 9b) -/

-- the honest report on e₁: log(2x) = t₁ + log 2
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 2⟩
  == "report logConst at 4"
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 1⟩
  == "rejected: logConst: shape"                                              -- κ = 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 3⟩
  == "rejected: logConst: identity fails"                                     -- wrong κ
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 2 [2] 4⟩
  == "rejected: logConst: shape"                                              -- gcd(N, k) ≠ 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 0⟩
  == "rejected: logConst: shape"                                              -- κ = 0
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 0 [0] 2⟩
  == "rejected: logConst: shape"                                              -- N = 0
-- the cited position is a witness, checked to be citable (v2, M-4):
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain)], 4, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- child `2x` (3) not visited
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain)], 3, .logConst 1 [1] 2⟩
  == "rejected: the report does not fit the cited node"             -- 3 is `2x`, not a log
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 1, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- 1 is visited (the generator)
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 9, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- out of range
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 5, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- the sum: child `log 2x` not visited
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .undefined⟩
  == "rejected: undefined: the argument is not 0"
-- the reverse order is also honest: log x over log(2x) needs log(1/2). Which of the two is cited
-- depends on the visits (review M-4); the relation is true either way
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], 1, .logConst 1 [1] (1/2)⟩
  == "report logConst at 1"
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], 1, .logConst 1 [1] 2⟩
  == "rejected: logConst: identity fails"

-- e^{x+1} over eˣ: the constant e
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expConst 1 [1] 1⟩
  == "report expConst at 4"
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expConst 1 [1] 0⟩
  == "rejected: expConst: shape"                                              -- q = 0
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expRoot 1 [1]⟩
  == "rejected: expRoot: shape"                                               -- N = 1

-- e^{2x} over eˣ is a rewrite, not a root: a non-canonical root report is rejected
#guard chkR e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expRoot 2 [4]⟩
  == "rejected: expRoot: shape"                                               -- gcd(2, 4) = 2

-- √x = exp(log(x)/2): 0 1/2, 1 x, 2 log x, 3 (1/2)·log x, 4 exp
def e₆ : Expr := E (q (1/2) * Lg X)
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expRoot 2 [1]⟩
  == "report rootOverLog at 4"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expRoot 2 [2]⟩
  == "rejected: expRoot: shape"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expConst 2 [1] 0⟩
  == "rejected: expConst: shape"

-- an undefined report needs the cited argument to be 0
#guard chkR e₅ ⟨[(0, .plain), (1, .plain), (2, .plain)], 3, .undefined⟩ == "report undefined at 3"
#guard chkR e₅ ⟨[(0, .plain), (1, .plain)], 2, .undefined⟩
  == "rejected: the report does not fit the cited node"      -- cites `x − x` (an add node)
#guard chkR e₅ ⟨[(0, .plain), (1, .plain)], 3, .undefined⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"

-- an irregular prefix tower is rejected before any report is read
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen)], 5, .undefined⟩
  == "rejected: the tower is not regular"

/-! ## Totality (H-1): the builder's witnesses always pass the checker

v1's computed citation (the first citable position in index order) made this input `failed`: the
base-first order visits `e¹` (position 3) first and reports there, while position 0 (`2`) was
also citable. v2's citation is the builder's position. -/

#guard shape (Lg 2 + E 1 + E 2) == "report expConst at 3"
-- the review's 15 totality probes (P4) and the new one: none is `failed`
def probes : List Expr :=
  [E (E X) + E (2 * E X), E (X + Lg X) + E (2 * X + 2 * Lg X), Lg (E X) + E (Lg X) + Lg (Lg X),
   E (dv 1 (sub X X)), E (-X) + E X + E (2 * X), E (q (2/3) * X) + E X,
   Lg (pw X 3) + Lg (pw X 2) + Lg X, Lg (pw X 2) + Lg (pw X 3), E (X * X) * E (-(X * X)),
   Lg (E X * X) + Lg X, E 1 + 0, Lg (-1), Lg (pw (Lg X) 2) + Lg (Lg X),
   E (sub (Lg (X + 1)) (Lg X)), E (Lg X) * E (-(Lg X)), Lg 2 + E 1 + E 2]
-- one guard; on failure it shows which probes failed (v3, re-review N-2)
#guard (probes.filterMap fun e => let r := shape e
  if r.startsWith "failed" || r.startsWith "rejected" then some (reprStr e, r) else none) == []

/-! ## Conditions (M-1): every `exp` argument is listed, not only `log` arguments -/

-- exp(1/x): undefined on an interval containing 0 (a pole of the exp argument); v1's
-- `obligations` (log arguments only) was empty here
#guard (E (dv 1 X)).conditions == [.nonzero X, .expArg (dv 1 X)]
#guard ((E (dv 1 X)).subterms.filterMap fun | .log a => some a | _ => none) == []
#guard (Lg X + E (pw X (-2))).conditions == [.logArg X, .nonzero X, .expArg (pw X (-2))]
#guard (pw X 2).conditions == []                -- a non-negative power has no condition

/-! ## Log groups (L-5) and their negative control -/

#guard shape (Lg (pw X 3) + Lg (pw X 2) + Lg X) == "ok n=1"        -- base log x
#guard shape (Lg (pw X 3) + Lg (pw X 2) + Lg X) (baseFirst := false) == "report logPair at 4"
#guard shape (Lg (pw (Lg X) 2) + Lg (Lg X)) == "ok n=2"            -- base log(log x)
#guard shape (Lg (pw (Lg X) 2) + Lg (Lg X)) (baseFirst := false) == "report logPair at 4"
#guard shape (Lg (pw X 2) + Lg (pw X 3)) == "report logPair at 4"  -- base log x² : log x³ = (3/2)t₁

/-! ## The free reading and the order -/

-- positions: 0 `2`, 1 `x`, 2 `2x`, 3 `e^{2x}`, 4 `eˣ`, 5 the sum: the base `eˣ` first
#guard visitOrder (E (2 * X) + E X) == [1, 4, 0, 2, 3, 5]
#guard visitOrder (E (2 * X) + E X) false == [0, 1, 2, 3, 4, 5]

end T
````

## Appendix C: the path test (`~/scratch/adr8/DraftPathTest.lean`, verbatim)

````lean
import Draft

/-!
# ADR 0008 draft v3: the end-to-end path test (evaluated, `#guard`)

Every stage is computed, none supplied: the free reading and the base-first order, the builder's
structure-theorem witnesses (`spanQ`, `denL`, `ratOf`), the checker (`repOf`: values, identities,
`checkTower`), and `risch` on the computed tower and value (`integrateExpr`).
-/

open Risch Risch.Build Expr

namespace P

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def dv (a b : Expr) : Expr := a * .inv b

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def res (e : Expr) : String :=
  match integrateExpr e with
  | .ran _ o _ r => s!"n={o.n} " ++ match r with
    | .integral _ _ => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report _ o _ => s!"report {kindS o.kind} at {o.pos}"
  | .failed m => s!"failed: {m}"

/-- The path example: `2e^{2x} + eˣ + (log x + log(x²))/x`. Post-order meets `e^{2x}` before
`eˣ`; the base-first order visits `eˣ` first (generator), then `e^{2x} = t₁²` (exp rewrite),
`log x` (generator), `log(x²) = 2t₂` (log rewrite). The tower `eˣ, log x` is checked regular, and
`risch` integrates `2t₁² + t₁ + 3t₂/x` (`t₁² + t₁ + 3t₂²/2`). -/
def ePath : Expr := 2 * E (2 * X) + E X + dv (Lg X + Lg (X * X)) X

#guard res ePath == "n=2 integral"
-- without the base-first order the same expression is an exp pair (rule 14's coverage loss shape)
#guard (match build ePath false with
  | .report w => (match checkReport ePath w with | .ok o => kindS o.kind | .error m => m)
  | _ => "no report") == "expPair"

-- `notElementary` through the same path: `e^{x²}` and `1/log x`.
#guard res (E (X * X)) == "n=1 notElementary"
#guard res (dv 1 (Lg X)) == "n=1 notElementary"

-- Reports through `integrateExpr`.
#guard res (Lg X + Lg (2 * X)) == "report logConst at 4"
#guard res (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"
-- totality (H-1): v1 answered `failed` here (its computed citation was position 0)
#guard res (Lg 2 + E 1 + E 2) == "report expConst at 3"

end P
````

## Appendix D: the prototype runs (2026-11-08)

The prototype is untrusted research code (SymPy). On this branch it gains `--adr8` (no rescaling:
an exp pair is reported; log rewrites with `N ≥ 2` are reported as `logPair`; the base-first order
by the free reading) and `--no-base-first` (the order's negative control). The default mode is
unchanged. `PY=~/venvs/risch/bin/python`, `P=notes/research/tower-construction-proto.py`.

**Examples** (`$PY -I $P [mode]`; 33 examples, 4 new: two order examples, the R-exp-1183 shape,
the sign conflict):
- default: `mismatches: 0` (the sign conflict builds `ok`: the defect);
- `--adr8`: `mismatches: 0` against the ADR 0008 expectations (`ADR8_WANT`: the second rescale
  example, the pair, the rational-`r` log example and the sign conflict are reports; `e^{x/2}`
  over `eˣ` builds, base `e^{x/2}`);
- `--adr8 --no-base-first`: `mismatches: 3`, as intended (the negative control: `e^{x/2}` over
  `eˣ`, and both order examples, become pairs).

**v2 (log groups, review L-5).** `base_first` also groups `log` subterms with the same free
variables (`pow_ratio`; the Lean draft's `powRatio` within a `logSig`); `--no-log-groups` is v1's
order for logs (control). The rational-`r` log
example (`log(x²+2x+1) + log(x+1)`) is `ok` again under `--adr8`.
- default: `mismatches: 0`; `--adr8`: `mismatches: 0`; `--adr8 --no-log-groups`: `mismatches: 0`
  against v1's expectation for that example (`ADR8_V1_LOGS`: report);
- `--adr8 --no-base-first`: `mismatches: 4` (v1's 3, and the rational-`r` log example, now
  expected `ok`, is a report without base-first);
- corpus, `--adr8` and `--adr8 --no-log-groups`, both files: `explog.json` 166 ok, 7 report, 0
  `logPair`; `explog_excluded.json` 124 report, 0 `logPair`. **The `--adr8` outputs are
  byte-identical to v1's** (`diff`, `~/scratch/adr8/proto2/` against `~/scratch/adr8/proto/`).

**Corpus** (`$PY -I $P [mode] --corpus corpus/<file>.json`; about 1 s each):

| mode | `explog.json` (173) | `explog_excluded.json` (124) |
|---|---|---|
| default (rescaling) | 168 ok, 5 report | 78 algebraic, 8 newConstant, 38 not exp/log |
| **`--adr8`** | **166 ok, 7 report**: R-exp-302, R-exp-1128, R-log-403, R-log-408, R-log-423 (preprocessing), **R-exp-1183, R-exp-1184** (pair) | 77 algebraic, 8 newConstant, 38 not exp/log, **1 pair (R-exp-1223)** |
| `--adr8 --no-base-first` | 142 ok, 31 report (26 pairs: the lead's list) | 73 algebraic, 8, 38, 5 pair |

- `diff` of the default and `--adr8` outputs on `explog.json`, R-exp-1183/1184 removed: empty.
  The 166 towers and values are identical.
- **`logPair` count: 0** in every corpus output; and the instrumented count of `N ≥ 2` log
  rewrites (`~/scratch/adr8/proto/count_logN.py`, which wraps `Builder.log_step`): `entries with
  an N>=2 log rewrite: 0` on both files. Its positive control (`ctl.json`: `log(x²+2x+1) +
  log(x+1)`, and the sign conflict) counts 2.
- **The rejected alternatives** were measured with intermediate versions of the prototype in
  `~/scratch/adr8/proto/`: `proto_coeffmul.py` (the syntactic factor, kept: 165 ok, R-exp-1161
  differs) and the restart rule (not kept: 162 ok, 6 pairs: S-hexp-ratexp, S-hexp-logx2,
  R-exp-1116, R-exp-1162, R-exp-1183, R-exp-1184).

## Appendix E: the S3 core (`~/scratch/adr8/S3Log.lean`, `S3Exp.lean`, verbatim)

The reviewer's proofs (`notes/reviews/2026-11-08-adr8.md`, L-2), adopted unchanged apart from an
attribution paragraph in each docstring. Mathlib only. `lean -o` on each: exit 0 (linter warnings
only: unused simp arguments, an unused section variable); `#print axioms`: `s3_log_core` and
`s3_exp_core` depend on `propext, Classical.choice, Quot.sound`.

````lean
import Mathlib

/-! Reviewer's probe of ADR 0008 S3, log case core: if `y` is algebraic over a differential
field `K` (as a differential algebra) with `y′ = η ∈ K`, then `η` is a derivative in `K`.
(Characteristic 0.) Not repo code.

**Adopted into ADR 0008 draft v2 (2026-11-08), unchanged apart from this paragraph.** Author: the
independent ADR 0008 review session (`notes/reviews/2026-11-08-adr8.md`, finding L-2), written in
`~/scratch/review-adr8/d/`. Draft code, not library code (T0); S3 starts from it. -/

open Polynomial Differential

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L] [CharZero K]

theorem coeff_implicitDeriv_C (η : K) (p : K[X]) (n : ℕ) :
    (implicitDeriv (C η) p).coeff n = (p.coeff n)′ + η * (p.coeff (n + 1) * (n + 1)) := by
  simp [implicitDeriv, Derivation.mapCoeffs_apply, coeff_derivative, coeff_C_mul]

theorem s3_log_core (y : L) (hy : IsIntegral K y) (η : K) (h : y′ = algebraMap K L η) :
    ∃ v : K, v′ = η := by
  set p := minpoly K y with hp
  have hmon : p.Monic := minpoly.monic hy
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hy
  have h1 : y′ = aeval y (C η) := by simp [h]
  have h0 := Differential.deriv_aeval_eq_implicitDeriv y (C η) h1 p
  rw [minpoly.aeval, Derivation.map_zero] at h0
  set q := implicitDeriv (C η) p
  have hq : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K y hne h0.symm
    have hlt : q.degree < p.degree := by
      rw [degree_eq_natDegree hmon.ne_zero]
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_implicitDeriv_C]
      have hm' : p.natDegree ≤ m := by exact_mod_cast hm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 1)]
      rcases hm'.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt]; simp
      · rw [← heq, hmon.coeff_natDegree]; simp
    exact absurd hle (not_le.mpr hlt)
  have hc := congrArg (fun r => r.coeff (p.natDegree - 1)) hq
  simp only [q, coeff_implicitDeriv_C, coeff_zero] at hc
  rw [Nat.sub_add_cancel hd, hmon.coeff_natDegree, one_mul] at hc
  set c := p.coeff (p.natDegree - 1)
  have hdK : (p.natDegree : K) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hc
  refine ⟨-c / (p.natDegree : K), ?_⟩
  have hv : (p.natDegree : K) * (-c / (p.natDegree : K)) = -c := by field_simp
  have h2 := congrArg (fun z : K => z′) hv
  simp only [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul,
    Derivation.map_neg] at h2
  -- h2 : d * v′ = -c′ ; hc : c′ + η * d = 0
  have : (p.natDegree : K) * (-c / (p.natDegree : K))′ = (p.natDegree : K) * η := by
    have h3 : (p.natDegree : K) * (-c / (p.natDegree : K))′ = -c′ := by simpa using h2
    rw [h3]; linear_combination -hc
  exact mul_left_cancel₀ hdK this
````

````lean
import Mathlib

/-! Reviewer's probe of ADR 0008 S3, exp case core: `y ≠ 0` algebraic over `K` with
`y′ = β·y` gives `a ≠ 0` in `K` and `d ≥ 1` with `a′ = d·β·a` (so `tᵈ/a` is a new constant).
Not repo code.

**Adopted into ADR 0008 draft v2 (2026-11-08), unchanged apart from this paragraph.** Author: the
independent ADR 0008 review session (`notes/reviews/2026-11-08-adr8.md`, finding L-2), written in
`~/scratch/review-adr8/d/`. Draft code, not library code (T0); S3 starts from it. -/

open Polynomial Differential

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L]

omit [Differential L] [DifferentialAlgebra K L] in
theorem coeff_implicitDeriv_CX (β : K) (p : K[X]) (n : ℕ) :
    (implicitDeriv (C β * X) p).coeff n = (p.coeff n)′ + β * (p.coeff n * n) := by
  simp only [implicitDeriv, Derivation.add_apply, Derivation.coe_smul, Pi.smul_apply,
    smul_eq_mul, Derivation.mapCoeffs_apply, coeff_add]
  congr 1
  rw [mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul]; simp only [Derivation.coe_restrictScalars, derivative'_apply, coeff_derivative]; push_cast; ring

theorem s3_exp_core (y : L) (hy : IsIntegral K y) (hy0 : y ≠ 0) (β : K)
    (h : y′ = algebraMap K L β * y) :
    ∃ (d : ℕ) (a : K), 0 < d ∧ a ≠ 0 ∧ a′ = (d : K) * β * a := by
  set p := minpoly K y with hp
  have hmon : p.Monic := minpoly.monic hy
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hy
  have h1 : y′ = aeval y (C β * X) := by simp [h]
  have h0 := Differential.deriv_aeval_eq_implicitDeriv y (C β * X) h1 p
  rw [minpoly.aeval, Derivation.map_zero] at h0
  set q := implicitDeriv (C β * X) p - C ((p.natDegree : K) * β) * p
  have hq0 : aeval y q = 0 := by
    rw [show aeval y q = aeval y (implicitDeriv (C β * X) p) - aeval y (C ((p.natDegree : K) * β)) * aeval y p by simp [q]]
    rw [minpoly.aeval, mul_zero, sub_zero]; exact h0.symm
  have hq : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K y hne hq0
    have hlt : q.degree < p.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      have hm' : p.natDegree ≤ m := by exact_mod_cast hm
      simp only [q, coeff_sub, coeff_C_mul, coeff_implicitDeriv_CX]
      rcases hm'.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt]; simp
      · rw [← heq, hmon.coeff_natDegree]; simp [Derivation.map_one_eq_zero]; ring
    exact absurd hle (not_le.mpr hlt)
  have hc := congrArg (fun r => r.coeff 0) hq
  simp only [q, coeff_sub, coeff_C_mul, coeff_implicitDeriv_CX, coeff_zero] at hc
  refine ⟨p.natDegree, p.coeff 0, hd, minpoly.coeff_zero_ne_zero hy hy0, ?_⟩
  simp only [Nat.cast_zero, mul_zero, add_zero] at hc
  linear_combination hc
````

