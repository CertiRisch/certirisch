> **This was the repository's README until v3.0** (moved here on 2026-12-13; the current one is `README.md` at the root). Paths in it are relative to the repository root.

# A verified Risch procedure in Lean 4

This repository is a research project toward a **machine-checked decision
procedure for elementary integration**:

> Given an elementary function `f`, either return an elementary `F` with
> `F' = f`, together with a proof, or return a proof that no such `F` exists.

The first target is the **transcendental elementary case** — towers of
exponentials and logarithms over a field with decidable constants. The
algebraic case is a separate research track. We do **not** claim to decide
integrability for every elementary expression in the unrestricted sense; that
is ruled out by Richardson's theorem (see `notes/feasibility.md` §2.1).

## What is proved, and its scope

To our knowledge, no part of the Risch algorithm had been formally verified before, in any proof
assistant. This is not only a claim about a complete verification. The basis is a literature check
(`notes/research/literature-check-2026-11.md`): a search, unreviewed, not a proof of absence.
Earlier "verified integration" checks a supplied antiderivative by differentiation, or proves
entries of an integral table; none decides elementarity or proves an integral non-elementary.
Prior formal work this project builds on: Mathlib's differential algebra and its Liouville core
for algebraic extensions, CompPoly, and the verified polynomial components (subresultants,
factorization) in Coq and Isabelle.

**A verified decision procedure for elementary integration on exp/log towers** (ADR 0007, K1-H,
2026-11-10). The scope is exact:
- **constants `ℚ`, base field `ℚ(x)`**;
- `T` is a tower of log steps (`t′ = u′/u`) and exp steps (`t′ = b′·t`) over `ℚ(x)`, and `f` is an
  element of it;
- the answers hold in every realization of `T` over an algebraically closed `C` of
  characteristic 0;
- **no algebraic steps.**

`Risch.risch T f` answers one of three things, and each is proved:
- **`invalidTower`**, with a witness (a new constant), exactly when `T` is irregular. Regularity
  is checked, not assumed: `rischW_invalidTower_iff` (ADR 0006's H2; `risch` = `rischW` since the
  switch).
- **`integral`**, with a certificate checked inside `risch`, of an elementary integral of `f`
  (`risch_sound`).
- **`notElementary`**: `f` has no elementary integral in any elementary extension, even with new
  constants (`risch_sound`).

It never answers anything else:
- **never `unknown`**, on any tower (`risch_ne_unknown`);
- **never `notYetImplemented` or `internalError`** (`risch_ne_internal`).

On a regular tower realizations exist (`risch_correct`; on log towers also
`risch_correct_logTower`).

`unknown` remains in the answer type. `risch_unknown_sound` and `risch_unknown_iff`, which say
what a cited `unknown` would mean, now hold vacuously for `risch`.

- **From expressions** (ADR 0008): `Risch.Build.integrateExpr` takes an exp/log expression in `x`,
  builds and checks the tower itself, and runs `risch` on it. Its answer holds in every exp/log
  structure where the expression is defined (`integrateExpr_sound`), when the constants are an
  algebraically closed `C` and the field is generated over `C` by `x` and the values of the
  expression's subterms; such a model exists for every checked certificate (`e2eModel`). "Defined" means its listed
  conditions hold: `exp` arguments analytic, and `log` arguments analytic and **positive**,
  including the positivity obligations the parser's sugar adds for powers.

  Instead of an answer it may give a **checked report** that no tower is built: the expression is
  undefined, or a `log`/`exp` of a constant beyond `ℚ` (`logConst`, `expConst`), or a relation the
  builder does not handle (`expPair`, `logPair`, `rootOverLog`). A report is sound
  (`report_sound`, `report_undefined`) but decides nothing. `integrateExpr` never fails
  (`integrateExpr_ne_failed`).
- **Radicals from expressions** (ADR 0014): `Risch.Route.routeExpr` runs `integrateExpr` and,
  on a `rootOverLog` or `expPair` report, computes the radical problem from the expression itself
  (`toXY`) and hands it to the radicals entry points (G0, G0.Sub, Hyp). Untrusted producers add
  only a parametrization, a stored tower and a certificate, which the entry points check. A
  routed `integral` states its certificate's identity in every model of ADR 0008's hypotheses
  (`routeExpr_sound`, through `Routed.Holds`), and so has an elementary integral there
  (`routeExpr_integral`). For Hyp (and HypB, HypK) the identity is
  the complete certificate's (ADR 0011 amendment A): the even part `A ∈ ℚ(x)` is integrated by v1's
  `risch` on the base tower (`baseInt`), and an answer's `fullCert` has the source as its value
  (`rischHyp_fullCert` etc., S-E7d). Any refusal,
  and a routed `invalidTower`, gives ADR 0008's report back.
- **More radicals from expressions** (ADR 0017): `Risch.Route.routeExpr2` runs ADR
  0014's router and, only where it gives the report back, the newer entry points (HypB's log
  parts on `y² = P`; G0K's conics over `ℚ(√d)`; then several square roots and HypK). Every answer
  ADR 0014 gives is kept (`routeExpr2_base`). Each route has its bridge proved (`hyp_bridge`,
  `g0k_bridge`, `hypK_bridge`, `sq_bridge`), as do the run's soundness (`routeExpr2_sound`) and
  no-flip (`routed2_no_flip`) statements. Through the router, HypB's answers (76), G0K's (122) and
  HypK's (45) come back unchanged, and Sq's come back for 1,139 of its 1,147. The other 8,
  four-root products, time out in ADR 0008's front end before routing.
- **Transcendental constants in `integral` answers** (ADR 0026): `Risch.Const.integrateC e G x₀`
  checks a candidate antiderivative `G` of `e` over a tower whose constant steps (`log 2`, `e^{1/2}`,
  …) are indeterminates (`t′ = 0`), and refuses anything it cannot certify. An `integral` answer
  means: **`e = G′` wherever `G`'s conditions hold, including the certified interval around `x₀`**.
  - It holds in every exp/log structure where `e` is defined (characteristic 0, `X′ = 1`), through a
    specialization of the formal tower; no regularity or transcendence of the constants is assumed
    (`walkC_sound`, `integrateC_sound`). `G`'s conditions are hypotheses unless they are structural
    (`structOK_sound`) or `e`'s own.
  - Every condition of `e` and `G` is certified in the real reading on the interval of radius
    `2^-p` around the certificate's sample point `x₀` (`integrateC_sample`, `integrateC_real`), by
    a verified dyadic interval layer (`Risch/Interval/`: `exp`, `log`, `√`, `π`, inverses). The
    witness `x₀` chooses the interval and the branch.
  - A model exists for every answer (`integrateC_nonvacuous`).
  - Corpus: of the 11 Rubi exp/log entries with constants that ADR 0008 reported, 8 answer
    `integral` through `integrateC` (`corpus/CONST_RESULTS.md`, with `x₀` and `p` on each line), one is
    refused (`2^{√x}/√x`: a report on `e + G`), and two are undetermined at 900 s (interpreted runs).
- **Trigonometric integrands with one radical** (ADR 0022): `Risch.Trig.routeTrig` takes an
  integrand over `ℚ(i)` in `sin`, `cos`, `tan` (and their reciprocals) of `q·x` with one radical
  and no `x` outside the trig functions. It substitutes `t = tan(qx/2)` (`toTrig`), which gives
  `e = t′·e_t(t)` with `e_t` over `ℚ`, and routes `e_t` to the algebraic entry points
  (`routeExpr2`). The answers transfer back to `e` (`routeTrig_sound`, `routeTrig_integral`,
  `routeTrig_notElementary`, `routeTrig_hasElementaryIntegral`, `routeTrig_no_flip`; all seven
  of ADR 0022's statements are proved). On its own, `routeTrig` answers 5 of 107 in-class Rubi
  trig entries, the 5 genus-0 ones, all `integral` via G0 (`corpus/ROUTE_TRIG_RESULTS.md`): the
  other entries' `e_t` has a radicand rational in `t`, which Hyp and its successors do not accept.
- **Radicand normalization** (ADR 0024): `Risch.Trig.routeTrig3` is the user-facing trig run, and
  `Risch.Route.routeExpr3` was the user-facing exp/log run until ADR 0028's amendment R (below;
  `routeTrig`, `routeExpr2` and `routeExpr3` are kept). Where ADR 0017's router gives
  the report back on route `g0` with a square root, `routeExpr3` writes the radicand as `g²·P`
  with `P` a squarefree polynomial (`normXY`) and asks Hyp, HypB and HypK about `√P`; their
  answers transfer back (`routeExpr3_sound`, `routeTrig3_sound`, `routeTrig3_no_flip`), and
  elsewhere the run is `routeExpr2`'s (`routeExpr3_base`). **Reach today: 91 of 107** of the same
  trig entries (30 Hyp `integral`, 8 Hyp `notElementary`, 11 HypB, 37 HypK, the 5 G0 ones), none
  of the other kind than Rubi's (`corpus/ROUTE_NORM_RESULTS.md`). Of the other 16, 3 have two
  radicals; 13 need residues outside every quadratic field, or have an irrational residue at
  infinity.
- **Nonlinear monomials, first instance G0X** (ADR 0028): `Risch.NLM.runG0X` takes an exp/log integrand over `ℚ(x)` whose exponentials
  are `e^{rx}` (multiples of one `q`), with one radicand `A = a·e^{qx} + b` (`a, b ∈ ℚ(x)`, `b` not a
  power) and `x` anywhere else: the genuinely mixed case. With `t = A^{−1/n}`, `ℚ(x)(t)` is a
  nonlinear (Bernoulli) monomial extension, `Dt = αt + βtⁿ⁺¹`; the integrand must be a Laurent
  polynomial in `t` (the first input type). The answer is `integral` (a certificate whose identity
  the run checks exactly; since ADR 0028 amendment F its identity also integrates the rational
  remainder `w ∈ ℚ(x)`, by ADR 0011 amendment A's `baseInt`, e.g. `3·log x` for `w = 3/x` in corpus
  entry `R_exp_1295`; the complete certificate is `G0XResult.fullCert`), `notElementary`, or a refusal. Proved: every answer holds in every
  exp/log structure with algebraically closed constants generated by the integrand's values
  (`runG0X_sound`); the run never refuses on the class (`runG0X_total`); `notElementary` is exact
  (`chain_notElementary`); all of ADR 0028's statements are proved. **Reach: all 16** corpus
  entries in the class (10 `integral`, 6 `notElementary`), each of Rubi's kind
  (`corpus/G0X_RESULTS.md`).
- **G0X in the user-facing run** (ADR 0028, amendment R): `Risch.Route.routeExpr4` is the
  user-facing exp/log run. It calls `routeExpr3` and, only where that has no verdict, runs `runG0X`
  on the same input; a refusal gives `routeExpr3`'s answer back (`routeExpr3` is unchanged, and so
  is the trig run `routeTrig3`). Proved: every `routeExpr3` verdict is kept (`routeExpr4_verdict_of`),
  a `g0x` answer is `runG0X e` computed from the input alone (`routeExpr4_g0x`), soundness and no
  flip (`routeExpr4_sound`, `routeExpr4_integral`, `verdict4_false_holds`, `routed4_no_flip`), and
  on G0X inputs the answer does not depend on the producers (`routeExpr4_producers`). **Reach:** the
  16 G0X entries, reports under `routeExpr3`, are answered as ADR 0028's table; the other 244
  exp/log entries keep `routeExpr3`'s answer (`corpus/ROUTE4_RESULTS.md`, re-checked by local CI's
  `routecheck`). That the 16 answers are not vacuous (a model of `routed4_no_flip`'s hypotheses for
  each) waits on ADR 0030's follow-up F5.
- **G0-F in the user-facing run** (ADR 0031, amendment R): `Risch.G0F.Route.routeExpr5` calls
  `routeExpr4` and, only where that answers a `rootOverLog` report, translates the input to G0-F's
  (`toG0F`, syntactic: each radical `a^(p/q)` a node) and runs `runG0F`; no translation or a
  refusal gives `routeExpr4`'s answer back. Proved (RF6–RF14 and RF8a): every other `routeExpr4`
  answer is kept, a `g0f` answer is `runG0F (toG0F e)` and replaces only a `rootOverLog` report,
  each node reads as `exp((1/q)·log a)`, and soundness and no flip. **Reach: 51 of the 71
  genus-0 entries** answer `g0f integral` within 20 minutes each (the other 20: 18 slower in
  `routeExpr4`, 2 without a certificate; `corpus/ROUTE5_RESULTS.md`, the 46 that finish within
  10 minutes re-checked by local CI's `routecheck`). **Condition:** the user-facing statements
  assume a structure in which `e` is defined; that one exists is not yet proved for these inputs
  (ADR 0031 amendment R §7, NV-G0F).
  The 7 slow `g0f` answers (over 10 minutes each) are outside CI's `routecheck`; instead
  `scripts/run_route5_corpus.py` runs in full (no gate lock, `nice 19`) before every merge that
  touches `Risch/Route/` or `Risch/G0F/`, and that merge's message records its result (the lead,
  2026-11-16).
- **Non-vacuity: models for routed inputs** (ADR 0030). The routed statements' hypotheses are ADR
  0008's end-to-end ones: constants exactly `C`, `X′ = 1`, the field generated by the input's
  values, the input defined.
  - **The checker.** `Risch.NonVac.modelCheck e c` checks a certificate for `e`: ADR 0008's walk,
    plus a `root N k` witness for radicals and (amendment F7) a `rootOf i m k` witness that reuses
    an existing root. **S1** (`modelCheck_sound`): if it accepts, those
    hypotheses hold in a model over every algebraically closed `C` of characteristic 0.
  - **The model.** The tower's model (ADR 0005's `MO`), with the radicals on top as one splitting
    field (`Risch/NonVac/Model.lean`).
  - **What it gives.** For every input with an accepted certificate, the no-flip statements hold
    unconditionally (`routed2_no_flip_of_check`, `routed3_no_flip_of_check`,
    `routed_no_flip_of_check`).
  - **Route-level, on routes `hyp`, `hypB`, `hypK`** (amendment F7): every verdict these routes
    give comes with an accepted certificate (`routed_check_of_hyp`, `routed2_check_of_hypB`,
    `routed2_check_of_hypK`), so no-flip holds on every input they answer. The proof builds the
    certificate itself (`canonCert`, `canon_accepts`).
  - **Route-level, on ADR 0024's normalized routes** (amendment S7d): the same for every verdict of
    `routeExpr3`'s normalized Hyp/HypB/HypK routes (`routed3_check_of_hyp`, `…_hypB`, `…_hypK`); on
    the 91 trig entries `routeTrig3` answers, 91/91 accepted (on `e_t`).
  - **Conservative over ADR 0008.** Everything ADR 0008's checker accepts, this one accepts
    (`repOf_modelCheck`).
  - **Reach, through the Lean checker:**
    - route `hyp` 483/483, HypB 76/76, HypK 45/45, G0K 122/122, Sq 774/774;
    - ADR 0014's route corpus: 32 of 56. The other 22 with a verdict are route `g0`'s algebraic
      case, covered by K7 (`g0_verdict_hmod`).
  - **Formal, not analytic.** The model sees no signs: `√(−x²)` has one.
  - **Open:**
    - the trig layer over `ℚ(i)`.
- **Trigonometric integrands by certificate, over `ℚ(i)`** (ADR 0018, M2-I): `Risch.M2I.integrateK e G`
  takes an exp/log expression `e` over a field of constants `K` with decidable ℚ-coordinates
  (e.g. `ℚ(i)`, so `sin x = (e^{ix} − e^{−ix})/(2i)`) and a candidate antiderivative `G`, a witness.
  It builds and checks the regular tower of `e + G` over `K` itself and decides `G′ = e` there. Its
  only answers are **`integral`** and **`refused`**: any report or failure on `e + G` is a
  refusal, which claims nothing. `integral` means: in every exp/log structure of characteristic 0
  with `X′ = 1`, constants read by any `σ : K →+* L`, where `e` and `G` are defined, `G′ = e`
  (`integrateK_sound`; `integrateK_elementary`). The analytic model (assumption A1) is stated, not
  formalized. On Rubi's 21 trigonometric entries with elementary antiderivatives, given the
  untrusted front end's `G` (`scripts/trig_frontend.py`), **21 of 21** answer `integral`; 3 take
  over 300 s (345–614 s) (`corpus/TRIG_RESULTS.md`). Over 363 more trig entries within its reach
  (an untrusted triage of Rubi's trig files), **350** answer `integral`, 3 are refused (the builder
  over `K` lacks a common exp generator for arguments like `2ix`, `3ix`) and 10 give no answer within
  900 s (`corpus/TRIG2_RESULTS.md`). Over the biquadratic fields `ℚ(i, √d)` (ADR 0021,
  `Risch/Const/Biquadratic.lean`, with `K = BQ (−1) d`), 72 more entries whose antiderivatives need
  `√d`: **55** answer `integral` and 17 give no answer within 900 s (`corpus/TRIG_BQ_RESULTS.md`).
  There is no `notElementary` over `K`: the 11
  Rubi-special trig entries are not run (ADR 0018, F1).
- **Practical limit, not a gap in the theorem:** the proof covers inputs whose run is too large to
  evaluate. For example, ADR 0007's `α_P = D(t − 1)/(t − 1) + (1 + P)·D(t − 2)/(t − 2)` (`P` the
  product of the primes below 2000, 843 digits) has the proved answer `yes 0` for B1. Evaluating it
  builds a power with the 843-digit exponent `1 + P` and overflows the stack
  (`notes/p14-slow-inputs.md`).
- **Trust.** Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
  - The per-example kernel theorems (`Test/Kernel/ExitExamples.lean`) are computed by Lean's
    kernel.
  - The corpus runs use compiled native code, so they trust Lean's compiler as well.
- **Not covered:** algebraic steps (except the separate entry points below), constants beyond
  quadratic fields, and quadratic fields only at level 0 (ADR 0012, below), except ADR 0018's
  `integral` by certificate over `K` and ADR 0026's `integral` with transcendental constants as
  indeterminates, running time, and negative certificates (details under
  "Status").

## Why this is interesting

- Risch's algorithm is one of the great results of computer algebra, and before this project no
  part of it had been formally verified, to our knowledge (above).
- Mathlib has differential fields, logarithmic derivatives, and the core of Liouville's theorem
  for **algebraic** extensions: the descent property `IsLiouville` and
  `isLiouville_of_finiteDimensional` (finite-dimensional extensions). It does not state the
  classical theorem about elementary towers (this project proves it, `Risch.liouville`). It also
  has no transcendental towers, no Hermite/Rothstein–Trager reduction, no Risch differential
  equation solver, and no algebraic function field machinery.
- A verified implementation would be a reference artifact: a transparent,
  auditable baseline that SymPy, FriCAS, Maple, and Mathematica can be tested
  against.

## Honest scope

| Track | Scope | Status |
|---|---|---|
| v0 | Differential algebra foundations + Liouville's theorem + first non-elementarity proof | done (Phase 2, 2026-10-30) |
| v1 | Rational integration + transcendental Risch (exp/log towers) + certificates | done (Phase 3, 2026-11-05, tag `v1.0`); negative certificates after the exit |
| v2 | Restricted algebraic extensions (simple radicals, genus 0/1) | genus 0 (ADRs 0009–0010), residue-free `y² = P` (ADR 0011), its log parts over `ℚ` (ADR 0013) and over `ℚ(√d)` (ADR 0015), residue-free `yⁿ = T` (ADR 0019) done; the rest research |
| v3 | General algebraic case (divisors, Jacobians, torsion bounds) | infinite-order refutations on `y² = P` by certificate: genus 1, cubic (ADR 0020) and genus `≥ 2`, odd degree (ADR 0023) done; general curves started (ADR 0025, orders and places: G1, irreducibility and integral bases, built; G2, places, next); the rest research |

Out of scope for v1: definite integrals, special functions (`erf`, `li`,
elliptic), numerical integration, general differential Galois theory.

Two obstructions shape the design:

1. **The constant problem.** Zero-testing in the constant field is undecidable
   in general (Richardson 1968). The design therefore assumes a field with a
   decidable zero test on constants. The theorems as proved take the base field
   `ℚ(x)` (constants `ℚ`), realized over any algebraically closed `C` of
   characteristic 0. The algorithm has three answers:
   - *integral*;
   - *not elementary*;
   - *unknown*: still in the answer type (it would cite the questions that
     neither Bronstein's §7.3 heuristic nor B1, integration one level down,
     decided), but proved never to occur (`risch_ne_unknown`, ADR 0007).

   A fourth answer, *invalid tower*, refuses an irregular tower descriptor (one whose steps
   introduce a new constant). Regularity is **checked, not assumed** (ADR 0006, the structure
   theorems): see "Status".
2. **The algebraic case.** Risch's 1970 procedure depends on bounds for
   Jacobian torsion and divisor class groups. No CAS implements the full mixed
   transcendental–algebraic case, and Bronstein's second volume was never
   completed.

## Repository map

```
.
├── README.md                  this file
├── PLAN.md                    architecture, phases, milestones, risks
├── notes/
│   ├── feasibility.md         what is and is not decidable, and why
│   ├── formal-spec.md         draft definitions and theorem statements
│   └── lemma-map.md           paper lemma → Lean name → status
├── bibliography/
│   ├── references.bib         machine-readable bibliography
│   └── README.md              annotated reading order and access status
└── sources/
    ├── SOURCES.md             manifest: URL, size, SHA-256, paywalled list
    └── *.pdf                  open-access papers and theses
```

## Where to start reading

1. `notes/feasibility.md` — the case for the scope.
2. `PLAN.md` — what we are building and in what order.
3. `bibliography/README.md` — the papers, in reading order.

The shortest path into the mathematics:

- Risch (1969), *The problem of integration in finite terms* — the original
  transcendental algorithm.
- Rosenlicht (1972), *Integration in finite terms* — the cleanest proof of
  Liouville's theorem.
- Bronstein (1998), *Symbolic Integration Tutorial* — the algorithm in 40
  pages.
- Raab (2013), *Generalization of Risch's algorithm to special functions* —
  where the modern frontier is.

## Design in one paragraph

The trusted core is a **small certificate checker**. An untrusted producer —
which may use heuristics, an external CAS, or AI-generated search — emits
either a candidate antiderivative or a transcript of failed Risch conditions.
The checker verifies the candidate by differentiation, or verifies each
condition locally, and a soundness theorem connects `check = true` to the
mathematical statement. The long-term goal is a verified algorithm that does
not need the producer/checker split; the certificate architecture is how we
get a useful artifact early without compromising soundness.

## Quick start

```bash
lake build              # compile the library
lake env lean Test/Smoke.lean   # API smoke tests
./scripts/check_axioms.sh       # fail on sorryAx
```

The toolchain is pinned in `lean-toolchain` (Lean 4.35.0) and the Mathlib
revision in `lake-manifest.json`. CI additionally greps for `sorry`/`admit`.

### Known limits: running time

`Risch.integrateRational` is proved correct, not fast. Its rational roots come
from `fastRationalRoots`, Hensel lifting from a good prime with every root
checked exactly. It is proved complete (`mem_fastRationalRoots_of_eval_eq_zero`;
ADR 0007, option 2, in `v1.1`). For a leftover factor, a certificate by
reduction modulo one of the first 20 primes shows there is no root. Only when no
such prime exists (a factor with a root modulo every prime, such as
`(z²−2)(z²−3)(z²−6)`) does it still run the complete divisor search, whose time
is exponential in the bit size of the coefficients. `fastRationalRoots` also
falls back to that search if its Bézout check fails. The Hermite reduction can also be slow on inputs with high
multiplicities and large coefficients (35 s on the hardest member of a
75-input test family). **Any runner or executable that calls
`integrateRational` (corpus script, CLI) must apply a time limit outside the
verified code** (`scripts/proclimit.py`).

The tower procedure `Risch.risch` is the **verified reference algorithm**. It is meant for small
and medium inputs (v0.5 review M-1; ADR 0005 "P10c status 13–16"). At level 1 and above its
arithmetic is nested-field arithmetic over `ℚ(x)`: every operation in `ℚ(x)(t)` normalizes with
a Euclidean gcd over `ℚ(x)`, and those gcds swell.
- The resultant (`FastResultant`) and the algebraic part of the log part (a subresultant fast
  path with a checked fallback) no longer dominate.
- **Inputs that are still slow:** level-1 integrands whose numerator and denominator in `t` have
  degree about 8 or more, with coefficients of moderate degree in `x`. In the v0.5 fuzz set these
  are cases 10, 11 and 26 (for example `t/(t − x)² + 1/(t² + 1)² + …`, or sums of terms such as
  `1/(t² − 2)`). They give no answer within 15 minutes; case 17 takes about 13 minutes.
- Smaller level-1 log inputs take seconds.
- **Exponential and mixed towers are slower.** Small inputs there can take minutes. These times
  were measured before the tower-levels fix (below) and have not been re-measured since:
  - `∫ xˣ` over `ℚ(x)(eˣ)(log x)(e^{x·log x})`: 49 s natively, 303 s interpreted;
  - several two- and three-step mixed towers: 3 to 15 minutes natively.

  One corpus integrand (SymPy's issue 23948) gives no answer in 600 s, before and after the fix.
  The list, with what is known of the cause, is `notes/p14-slow-inputs.md`.
- **The tower-levels fix** (in `v2.0`; ADR 0005 D3 amendment, signed off 2026-11-09): every
  operation on a tower level used to rebuild the level's field instances from level 0, with gcds.
  `Frac`'s `0`, `1`, constants and `X` are now built without normalizing, with every value
  unchanged (`Frac.ofP_eq_mk`). Measured natively: `H-unknown-T4` 43.9 s → 5.2 s, `R-exp-1198`
  73.9 s → 9.2 s, ADR 0008's builder on `R-log-457` 198 s → 20.6 s; the 12 log-over-log-over-exp
  inputs of ADR 0007's K0b run, which gave no answer in 600 s, now answer in 59–476 s (re-run on
  `main`, 2026-11-10). Level-2
  arithmetic barely moves (`S-hexp-logx2` 207 s → 196 s): the nested arithmetic itself still costs
  about 35× per level (a P14 item).
- Totality and correctness are proved (`risch_correct_logTower`, `risch_correct`); only the
  running time is affected.
- **The tower check costs little** (measured at the switch, ADR 0006, 2026-11-06): the corpus's
  172 entries at the time took 612.5 s before and 618.6 s after (+1.0%, no entry more than 10% slower, no
  answer changed). These are mostly 1-level towers; on 3-level exp towers the check adds about
  2 s compiled. The kernel examples took 84 s before and 85 s after (12.6 GB both). Proving a
  tower regular by `decide +kernel` (for `risch_correct_of_check`) works up to two levels
  (2–21 s); deeper towers need a proof of `IsRegularTower`.
- **Large inputs are the job of the fast producer** (ADR 0005 task **P14**, after the Phase 3
  exit). It is unverified, works on integer flat data with fraction-free gcds instead of nested
  fields, and its answers are checked by the verified certificate checkers.

Until then, callers should apply a time limit, as above.

## Status

**Phase 3 headline (2026-11-05, tag `v1.0`): the Risch algorithm for exp/log towers, verified.**
`Risch.risch T f` takes a tower `T` over `ℚ(x)`, any sequence of steps `t′ = u′/u` (log) or
`t′ = b′·t` (exp), and an element `f` of it. The answers are proved as follows:

- **The tower is checked first** (ADR 0006, 2026-11-06: Bronstein's Ch. 9 structure theorem,
  Thm 9.3.1, proved by tower descent for constants `ℚ`; `checkTower`, decided by exact linear
  algebra over `ℚ`). On an irregular tower `risch` answers `invalidTower` with a witness: a new
  constant `a` (`a′ = 0`, `a ∉ ℚ`). This answer is exact (`rischW_invalidTower_iff`).
  - **What it means for users:** the whole input is refused, even when the integrand does not
    use the faulty step (for example `∫ 1/x` over `ℚ(x)(log 1)`).
  - **How to fix it:** the highest generator occurring in the witness is the first irregular
    step (the witness is `tₖ − v` or `tₖᴺ/z`, with `v`, `z` below level `k`); remove that step or
    rewrite it. The corpus runner does not print the witness yet (a later improvement).
    Examples: `log 1` or `exp 3` (constant steps) are removed; `log x²` after `log x` is
    `2·log x`; `exp(x/2)` after `exp x` becomes the generator, with `eˣ` its square.
- **Sound on every tower** (`risch_sound`; `risch_correct` adds that realizations exist when the
  tower is regular). In every realization (a differential field `L` generated by the tower over an
  algebraically closed `C` of characteristic 0, with constants `C`):
  - `integral` carries a certificate, checked inside `risch`, of an elementary integral of `f`;
  - `notElementary` means that `f` has no elementary integral in any elementary extension of
    `L`, even with new constants.
- **Total:**
  - `risch` never answers `notYetImplemented` or `internalError`, on any tower
    (`risch_ne_internal`);
  - it never answers `unknown`, on any tower (`risch_ne_unknown`, ADR 0007 K1-H, 2026-11-10; on
    log towers this was proved first: `risch_ne_unknown_of_logTower`, `risch_correct_logTower`).
    So `risch` is a decision procedure on every regular tower.
- **What `unknown` would have meant** (before the proof above, it was possible on towers with
  exponentials): it comes only from questions of the form
  `α = m·Db + Dz/z` that **both** of `risch`'s oracles leave undecided: Bronstein's §7.3
  parametric-logarithmic-derivative heuristic, and B1, which decides a question by integrating one
  level down (ADR 0007). B1 answers `no` when root extraction finds no root, since root
  extraction is proved complete (`nthRootC_complete`, `noRoot_no`). It leaves a question undecided
  only in the cases `b1At_undecided` lists: `∫η` one level down yields no certificate, `∫α` there
  is undecided, either certificate has a root sum, or a root it finds fails the final check (on
  root-sum-free certificates this last case is now excluded: `b1Core_ne_undecided`). It cites those questions, each left undecided by both
  (`risch_cited_undecided`). Two guarantees go with it:
  - if every cited question has no solution, `f` is not elementary (`risch_unknown_sound`);
  - `f` is elementary **iff** the same run, with every such question answered truthfully,
    answers `integral` (`risch_unknown_iff`).

  ADR 0006's Part B became ADR 0007 (B1, above, in `v1.1`). ADR 0007 then closed the gap:
  - every question the run leaves undecided has `α` of **ℚ-log form** `Dc + Σ qᵢ·Dhᵢ/hᵢ` with
    `qᵢ ∈ ℚ` (`runUW_qlog`), so `∫α` is elementary. That is Bronstein's unproved claim on p.255
    (§7.3), proved here in this stronger form;
  - B1 decides every such question (`b1At_qlog`);
  - so no cited question is left undecided (`risch_ne_unknown`; the proof is in
    `Risch/QLog/`).

  `risch_unknown_sound` and `risch_unknown_iff` now hold vacuously for `risch`.
- **Hypotheses:** `C` algebraically closed of characteristic 0. **Regularity is checked, not
  assumed** (above); only `risch_correct` and `risch_correct_logTower`, which also assert that
  realizations exist, keep `IsRegularTower T` (over `ℚ̄` an irregular tower has none).
- **Per-example theorems through the algorithm:** `risch` answers `notElementary` on
  `e^{−x²}` and `eˣ/x`, and `integral` with `v = x·eˣ` on `eˣ(1 + x)`. These answers are
  computed by Lean's kernel (`Test/Kernel/ExitExamples.lean`, about 85 s and 13 GB). Local CI,
  the merge gate, runs them. GitHub CI does not: its runner has too little memory.
- **The exp/log corpus.** 173 integrands from SymPy's Risch tests, Rubi's test suite,
  Bronstein's examples and hand-written edge cases, run natively and cross-checked with SymPy
  (`corpus/explog.json`, `corpus/EXPLOG_TRIAGE.md`):
  - no wrong definite answer and no `internalError`;
  - no `unknown` since ADR 0007's D3-branch change (before it, one: `H-unknown-T4`, now
    `notElementary`; ADR 0007's switch had already decided `H-unknown-T4b`);
  - one timeout.

  SymPy 1.14.0's `risch_integrate` wrongly calls three of them non-elementary:
  - `∫ e^{x+eˣ} = e^{eˣ}` (R-exp-1197) and `∫ e^{x+eˣ+e^{eˣ}} = e^{e^{eˣ}}` (R-exp-1198);
  - `∫ log(cosh²x)·sinh x = cosh x·log(cosh²x) − 2 cosh x` (R-log-423).

  On SymPy master at `be1150c` (checked 2026-11-10; it contains the fix `5418d73`), the first two
  are answered correctly, but R-log-423 is still called non-elementary (`notes/paper-notes.md`).
- **Not claimed:**
  - speed (see the known limits above);
  - negative certificates: a `notElementary` from the reference algorithm is proved by theorem,
    but there is no checkable certificate for it yet (a milestone after the exit);
  - the fast producer (P14), also after the exit;
  - algebraic steps in `risch` itself. The separate algebraic entry points below cover restricted
    cases (one radical of genus 0, residue-free and rational-log-part integrands on `y² = P`,
    quadratic constant fields at level 0).

**After v1: one genus-0 radical (G0-Q; ADRs 0009 and 0010).** Two entry points next to
`risch`, which is unchanged. Each takes the user's integrand as a source in `x`, `y` and the
tower's generators, with one radical `yⁿ = a`, plus a checked rational parametrization
`(X(t), Y(t))` of the curve. It rewrites the problem over `ℚ(t)` and calls `risch` on it:
- **`rischG0With` (ADR 0009):** `a ∈ ℚ(x)`. 24 corpus entries are answered as expected
  (`corpus/G0Q_RESULTS.md`). On Rubi's algebraic-function test files (ADR 0010 follow-up F2),
  1,114 of the 1,272 parameter-free genus-0 entries are answered `integral`, each Rubi's answer
  (0 differences; `Test/G0RubiAlg1–10.lean`). The other 158 are refused: 152 conics with no
  rational point (ADR 0012 below answers 122 of them over a quadratic field) and 6 with two
  radicands (`corpus/G0Q_RUBIALG_RESULTS.md`).
- **`rischSubWith` (ADR 0010):** `a` is a rational function of one first step, `θ₀ = e^{qx}` or
  `θ₀ = log x` (e.g. `√(e^{2x} + 1)·eˣ`, `√(log x + 1)/x`). There, `x` itself becomes the first
  stored step (`q·x = log X(t)`, or `x = exp X(t)`), and `x` may also occur in the integrand.
  25 more corpus entries are answered as expected, all `integral` (`corpus/G0QSUB_RESULTS.md`).

What is proved for each, in every realization stated in the user's variables (`x`, `y`, and `θ₀`):
- every answer is about the source integrand (`rischG0_sound`, `rischSub_sound`). **An `integral`
  answer means the printed antiderivative:** the source integrand, in `x` and `y`, equals
  `(ρv)′ + Σ cᵢ·(ρuᵢ)′/(ρuᵢ)` plus the certificate's root sums, `′` being `d/dx`; hence it has an
  elementary integral (`rischG0_hasElementaryIntegral`, `rischSub_hasElementaryIntegral`; F3);
- realizations exist on regular towers, when the input passes both checks (parametrization and
  source) (`exists_origRealization`, `exists_subRealization`);
- under the same conditions, the answer is never `unknown` on log towers
  (`rischG0_correct_logTower`, `rischSub_correct_logTower`);
- on **every** tower, the answer is never `unknown` (`rischG0_ne_unknown`, `rischSub_ne_unknown`):
  both entry points return `risch`'s own answer on the stored problem, and `risch` never answers
  `unknown` (`risch_ne_unknown`).

The limits:
- **Refusals claim nothing.** They are `noCertificate`, `certificateRejected` and
  `sourceMismatch`, each characterized exactly (`rischG0_refused_iff`, `rischSub_refused_iff`).
- **The log case of ADR 0010 runs on an exp tower** (`x = exp X(t)`), so the log-tower theorem
  `rischSub_correct_logTower` does not apply to it. This includes an input with no exponential at
  all, such as `∫ √(log x) dx`, which runs through `rischSubWith` on an exp tower. It still never
  answers `unknown` (`rischSub_ne_unknown`, above).
- **The front ends are untrusted.** They are `scripts/g0q_frontend.py` and
  `scripts/g0q_sub_frontend.py`, and Lean checks their certificate and the stored problem.
  The translation from SymPy to the source is not checked in Lean. It follows syntactic rules,
  and a numerical cross-check at 12 points in three regions guards it (ADR 0009's rule 3). The
  one rewrite they make, `e^{kqx} ↦ θ₀^k` (ADR 0010's rule 2′), is guarded the same way.

**Stage 2a: residue-free integrands on `y² = P` (ADR 0011).** A third entry point, `rischHyp`,
for integrands `A(x) + B(x)·y` on a hyperelliptic curve `y² = P(x)` (`P ∈ ℚ[x]` squarefree of
degree `≥ 3`, so genus `≥ 1`). An untrusted producer supplies witnesses: a Bézout pair (`P`
squarefree), a Hermite part `h`, and a solution `b` or an inconsistency vector. Lean multiplies and
compares. The answers:
- **`integral`**: the source is `A + ((h + b)·y)′` in every realization (`rischHyp_sound`; F3), so
  the printed antiderivative of the odd part is `(h + b)·y`. The even part `A` always has an
  elementary integral, so the whole integrand does (`rischHyp_hasElementaryIntegral`).
- **`notElementary`**: proved, with new constants allowed. This covers elliptic and
  hyperelliptic integrals such as `∫ dx/√(x³ + 1)`. On Rubi's algebraic-function test files, 410
  entries get a proved `notElementary` where Rubi's answer uses `EllipticF` (400 entries),
  `EllipticE` (198) or `Hypergeometric2F1` (4). 73 more get `integral`, with 0 differences from Rubi
  (`corpus/HYP_RESULTS.md`).

What is proved, in every realization (constants algebraically closed of characteristic 0):
- every answer is about the source integrand (`rischHyp_sound`);
- realizations exist (`exists_hypRealization`);
- the verdict does not depend on the witnesses (`checkInf_indep`, `checkLin_consistent`).

The core is residue-free Liouville on `y² = P` (`residueFree_algebraic`; Trager 1984,
pp.54–55). It is proved with local expansions into Laurent series at explicit places of the
curve, with no general place theory.

The limits:
- **Integrands whose odd part has residues are refused**, at a finite place (the producer finds
  no Hermite part) or at infinity (`residueAtInfinity`). Their log parts are stage 2b. Refusals
  claim nothing (`rischHyp_refused_iff`).
- **The front end and producer are untrusted** (`scripts/hyp_frontend.py`). They use ADR 0009's
  rules for one quadratic radical, with the radicand `s²·P`, `s` a positive rational, and the
  numerical cross-check at 12 points. Radicands with a denominator or a non-constant square
  factor are refused, because their branch is ambiguous.

**M1: quadratic constant fields at level 0 (ADR 0012).** A fourth entry point, `rischG0K`, for
one square root `y = √a` (`a ∈ ℚ(x)`, the user's problem) whose conic `y² = a` has **no rational
point**, so G0-Q refuses it. It works over a constant field `K = ℚ(√d)` (Mathlib's computable
`QuadraticAlgebra ℚ d 0`), at level 0 only (no exp/log steps). An untrusted producer chooses `K`
from the residues (the point at infinity, a few small rational `x₀`, the integrand's rational
poles), a point on the conic over `K`, the parametrization `(X(t), Y(t))` and an integral
certificate over `K`. Lean checks the parametrization, the source and the certificate
(`checkIntegral`, Phase 1's checker over `K`); no root finder over `K` runs in Lean.
- **An `integral` answer means the printed antiderivative:** in every realization, the source
  integrand in `x`, `y` equals `(ρv)′ + Σ ρ(cᵢ)·(ρGᵢ)′/ρGᵢ` for the certificate's `v`, `cᵢ`, `Gᵢ`
  (`rischG0K_sound`), so it has an elementary integral (`rischG0K_hasElementaryIntegral`).
  A log coefficient prints as `a + b√d`; the identity holds for **both** signs of `√d`, because
  every embedding of `K` into `C` comes from a realization (`exists_origRealizationK`) and an
  algebraic constant is a constant (`deriv_eq_zero_of_isAlgebraic`).
- **On Rubi's algebraic files:** of the 152 conics G0-Q refused for lack of a rational point,
  **122 are answered `integral`** (each Rubi's answer, checked in Lean), over `ℚ(√3)`, `ℚ(√35)`,
  `ℚ(i)`, `ℚ(√5)`, `ℚ(√11)`, `ℚ(√−3)`, `ℚ(√−2)`, `ℚ(√7)` and `ℚ(√2)`; **30 are refused**:
  their residues lie in no candidate field (`corpus/G0K_RUBIALG_RESULTS.md`). For example,
  `∫ (5 − x)/((2x + 3)²·√(3x² + 2)) dx` (Rubi line 2064) needs `ℚ(√35)`.
- **Refusals claim nothing** (`rischG0K_refused_iff`): `noCertificate`, `certificateRejected`,
  `sourceMismatch`, `noIntegral` and `integralRejected`.
- **The tower types are now generic in the constants** (`TowerK K`, with `Tower := TowerK ℚ`).
  Every `ℚ` statement keeps its text and meaning (`Test/LvlKBridge.lean`); timings and the exp
  corpus answers are unchanged.
- **The front end and producer are untrusted** (`scripts/g0k_frontend.py`). They use ADR 0009's
  rules 1–3 for the source, and check every answer exactly and numerically (`F′ = f`) before
  writing it.
- **Not covered:** fields of degree > 2, root sums over `K`, constants beyond `ℚ` in the source,
  and steps over `K` (M2).

**Stage 2b-1: log parts over `ℚ` on `y² = P` (ADR 0013).** A fifth entry point, `rischHypB`,
runs stage 2a first and keeps its answers (`rischHypB_stage2a`). On stage 2a's refusals it tries a
log-part certificate from an untrusted producer: `w` and terms `c·(log u − log σu)`, `u = a + b·y`,
`σ : y ↦ −y`, `c ∈ ℚ`. Lean checks one identity in `ℚ(x)`. The answers:
- **`integralLog`**: the source is `A + (w·y)′ + Σ c·((log u)′ − (log σu)′)`
  (`checkLog_srcVal`); hence an elementary integral (`rischHypB_integralLog_elementary`).
- **`notElementaryLog`**: the log part leaves a residue-free remainder, computed by the run, that
  stage 2a's inconsistency vector refutes; then the source has no elementary integral, with new
  constants allowed (`checkRem_sound`). This decides integrands whose residue divisor is torsion,
  with no torsion theorem.

On Rubi's algebraic-function files, stage 2a's refusals give 74 more `integral` answers
(46 of them Pell units at infinity) and 2 `notElementary` ones, with 0 differences from Rubi
(`corpus/HYP_RESULTS.md`). Opposite answers never coexist (`checkLog_consistent`,
`checkRem_consistent`). The limits: residues must be rational (irrational residues wait for ADR
0012's number-field constants), and `notElementary` for a residue divisor of infinite order needs
an infinite-order certificate: stages 2b-3 (genus 1: cubic `P`, and even quartic `P` through
`u = x²`; ADR 0020) and 2b-4 (genus `≥ 2`, odd degree; ADR 0023), below. The producer (`scripts/hyp_log_producer.py`) is untrusted.

**Stage 2b-2: log parts over `ℚ(√d)` on `y² = P` (ADR 0015).** A sixth entry point, `rischHypK`,
runs `rischHypB` first and keeps its answers (`rischHypK_base`). On its refusals it tries a log-part
certificate whose coefficients and arguments lie over a constant field `K` (in practice `ℚ(√d)`,
ADR 0012's `QF d`): `w ∈ K(x)` and terms `c·(log u − log σu)`, `c ∈ K`, `u = a + b·y`,
`a, b ∈ K(x)`. The curve and the integrand stay rational; Lean checks one identity in `K(x)`,
reading them through `ofQ`. A realization over `K` adds to ADR 0011's an embedding `evK` of `K(x)`
that agrees with the problem's on `ℚ(x)`.
- **`integralLogK`**: the source names no generator and is `A + (w·y)′ + Σ c·((log u)′ − (log σu)′)`
  in every realization over `K` (`checkLogK_srcVal`, `rischHypK_sound`); hence an elementary
  integral (`checkLogK_sound`). Conversely, with a checked curve, that identity in one realization
  implies the check (`checkLogK_of_liouville`). Realizations exist for every embedding of `K`
  (`exists_hypRealizationK`), and `integralLogK` never coexists with a stage-2a or ADR 0013
  `notElementary` certificate (`checkLogK_consistent`).
- On Rubi's algebraic files, ADR 0013's 126 refusals for irrational residues give **45** more
  `integral` answers (over `ℚ(i)`: 21, `ℚ(√2)`: 8, `ℚ(√3)`: 7, `ℚ(√5)`: 9), with 0 differences
  from Rubi (`corpus/HYP_RESULTS.md`): 192 `integral` answers on `y² = P` in all. 14 elementary
  entries are left to the untrusted producer's limits (`scripts/hyp_k_producer.py`: timeouts and
  search bounds), and one has a residue field of degree 4.
- **Not yet:** `notElementary` over `K` (13 special entries where the producer finds a log part
  and a refuted remainder; ADR 0015's follow-up F3). Divisors of infinite order: stages 2b-3 and
  2b-4, below.

**Stage 2b-3: infinite order on genus 1, by reduction (ADR 0020, milestone 1).** A seventh entry
point, `rischTor`, runs `rischHypK` first and keeps its answers (`rischTor_base`). On its refusals,
for `y² = P` with `P` squarefree of degree 3, a remainder with simple poles, and residues in
`ℚ(√d)` that are rational multiples of one `e`, it can answer **`notElementaryTor`**:
- The run computes the residue divisor's point `S` on the Weierstrass model in `ℚ(√d)`. The
  certificate is one odd prime `p` split in `ℚ(√d)` and a multiple `m`. The run computes `m·S`
  exactly and checks that it is not `O` and lies in `E₁(𝔭)`.
- `E₁(ℚ_p)` has no torsion for odd `p` (`kernel_torsion_free`, AEC VII.3.4), so `S` has infinite
  order. Abel–Jacobi (`abel_jacobi`) and Trager's step with nonzero residues (`trager_step`) then
  refute an elementary integral, with new constants allowed (`checkTor_not_elementary`).
- Every answer holds in every realization (`rischTor_sound`). The refusals are characterized
  (`rischTor_refused_iff`), `notElementaryTor` never coexists with an `integralLogK` certificate
  (`checkTor_consistent`), and realizations exist (`exists_realization_tor`).
- **On the corpus:** the 8 cubic entries of Rubi's algebraic files that need it (4 distinct
  problems), each re-checked in Lean (`Test/TorCorpus.lean`; certificates from the untrusted
  `scripts/tor_producer.py`).
- **The even quartics (ADR 0020's milestone 2, route S; signed off 2026-11-21).** `rischTorH` runs
  `rischTor` first and keeps its answers (`rischTorH_base`). On its refusals, for `y² = P(x) = Q(x²)`
  of degree 4 and an integrand `B·y` with `B(x) = B̃(x²)` and no rational part, it can answer
  **`notElementaryTorH`**. The run computes the cubic `w² = u·Q(u)` with integrand `B̃(u)/(2u)·w`
  (`halve`; evenness is decided through `subst`), and milestone 1's unchanged `checkTor` decides it.
  - **Why the cubic's answer is the quartic's:** a change of generator `x̃ = x²`. The subfield
    `C⟮x², x·y⟯` of `L` with the derivation `(2x)⁻¹·D` is a realization of the cubic
    (`halve_realization`), and `L` is algebraic over it, so an elementary integral would descend
    (`Risch.ChangeGen.changeGen_adjoin_algebraic`; `checkHalf_not_elementary`).
  - **Statements:** soundness, the base pass-through, the refusals, consistency and non-vacuity are
    proved as for milestone 1 (`rischTorH_sound` … `exists_realization_torH`).
  - **On the corpus:** all **43** quartic entries (5 problems, residue fields `ℚ(√d)` with
    `d = 210, 1190, −385, −15, 51`; Rubi 1.2.2.3, 1.2.2.4, 1.2.2.7), each re-checked in Lean
    (`Test/TorHalfCorpus.lean`; certificates from `scripts/tor_producer.py --half`, untrusted). All are
    Rubi-special, so there is no `integral` ↔ `notElementary` difference.
- **Not yet:** the 41 superelliptic special entries (out of scope), and quartics that are not even or
  have a rational part (none in the corpus).

**Stage 2b-4: infinite order in genus `g ≥ 2` (ADR 0023).** An eighth entry point, `rischJac`, runs
`rischTor` first and keeps its answers (`rischJac_base`). On its refusals, for `y² = P` with `P`
squarefree of odd degree `2g + 1 ≥ 5`, under the same residue conditions, it can answer
**`notElementaryJac`**:
- The run computes the residue divisor class `D` as a Mumford pair over `ℚ(√d)`, by Cantor's
  algorithm. It then searches, within bounds the caller supplies (`defaultJacBounds`), for a
  certificate: an odd prime `p` with a degree-1 prime `𝔭`, and multiples `k` and `k + m` of `D`
  (plus a computed shift) whose reductions agree mod `𝔭` while the classes differ.
- A `p`-adic "tiny Abel" theorem in residue discs (`kernel_padic`) shows `D` has infinite order
  (`checkJac_infinite_order`). Trager's step in genus `g` then refutes an elementary integral
  (`checkJac_not_elementary`). It uses no group law on a model and no Abel–Jacobi.
- Every answer holds in every realization (`rischJac_sound`). `notElementaryJac` never coexists
  with an `integralLogK` certificate (`checkJac_consistent`).
  - **The torsion side is decided by enumeration:** `torsion n` cites the least `n ≤ maxN` with
    `n·D` principal (`torsionOrder_spec`).
  - **An exhausted search refuses** with `noCertificate`, characterized exactly
    (`searchJac_none_iff`).
- **There is no totality claim:** whether every non-torsion `D` has a certificate is open.
- **On the corpus:** none. No corpus entry is a genus-`≥ 2` integrand that needs a refutation, so
  `Test/JacCorpus.lean` runs 4 synthetic inputs (genus 2 and 3, an irrational residue, a torsion
  control).
- **Not yet:** even degree (two places at infinity).

**Several square roots (ADR 0016, S1–S3).** Another entry point, `rischSq`, for
integrands in `x` and square roots `√P₁, …, √P_k` of independent polynomials (squarefree,
non-constant, pairwise coprime, checked by Bézout pairs). The run writes the integrand as
`Σ_S c_S·y_S` (`y_S = ∏_{i∈S} √Pᵢ`; products of roots stay products, so no branch is chosen) and
checks it against the source; each component is a single-radical problem on `y_S² = ∏_{i∈S} Pᵢ`.
- **`integral`** when every component carries a checked certificate (v1's rational one, ADR 0013's
  log form, or ADR 0009's parametrization for genus 0): the source is the sum of the components'
  certified derivatives (`rischSq_integral_holds`), so it has an elementary integral
  (`rischSq_hasElementaryIntegral`).
- **`notElementary`** when stage 2a's checks refute one component: the source has no elementary
  integral, even with new constants (`rischSq_sound`). The proof splits the source into its
  components (`split_iff`: the sign changes `√Pᵢ ↦ ±√Pᵢ` are differential automorphisms) and moves
  the refuted one down to its own curve (`descend`: norms and traces), where stage 2a's theorem
  applies. Realizations exist over every algebraically closed `C` (`exists_sqRealization`), and the
  two answers never both pass (`sq_consistent`).
- On Rubi's algebraic files (1,318 entries with several square roots): **552** `integral` and
  **595** `notElementary` (587 where Rubi answers with special functions, 8 where it gives no
  result), 0 differences from Rubi (`corpus/SQ_RESULTS.md`).
- **Not yet:** radicands sharing a factor (refused). The front end is untrusted.

**Superelliptic curves `yⁿ = T` (ADR 0019, S1–S4).** Another entry point, `rischSup`, for residue-free
integrands `Σ_{k<n} a_k(x)·y^k` on `yⁿ = T(x)` with `n ≥ 3` and `T ∈ ℚ[x]` squarefree of degree `≥ 2`
(genus `≥ 1`). Each component `a_k·y^k` is decided separately, with a Hermite part and a linear
system `n·T·b′ + k·T′·b = n·c_k` checked by the run.
- **`integral`** when every component has a solution: the source is the derivative of the complete
  certificate (`SupResult.fullCert`: the `y⁰` component `a₀ ∈ ℚ(x)` integrated by ADR 0011
  amendment A's `baseInt`, since ADR 0019 amendment F, plus the components' antiderivative), in
  every realization (`rischSup_sound`), so it has an elementary integral
  (`rischSup_hasElementaryIntegral`).
- **`notElementary`** when an inconsistency vector refutes a component with `n ∤ k·deg T`: no
  elementary integral, even with new constants. The proof splits the integrand into its components
  (`hasElementaryIntegral_comp_iff`: `y ↦ ζ·y` is a differential automorphism) and applies
  residue-free Liouville on `yⁿ = T` (`residueFree_algebraic`, on the expansions `x = α + tⁿ` and
  `x = t^{−n}`) and the degree bound (`antideriv_poly_bound`). `Yⁿ − T` is irreducible for every `n`,
  composite included (`irreducible_X_pow_sub_of_squarefree`: Eisenstein, then Gauss). Realizations
  exist (`exists_supRealization`), and the two answers never both pass (`rischSup_consistent`).
- On Rubi's algebraic files (215 superelliptic entries): **15** `integral` and **65**
  `notElementary`, 0 differences from Rubi (`corpus/SUP_RESULTS.md`).
- **Not yet:** components with `n | k·deg T` (refused: their residue at infinity is not computed),
  nonzero residues (133 entries), non-squarefree `T`, radicands with a denominator (refused). The
  front end and producer are untrusted (`scripts/sup_frontend.py`).

**Tower construction from expressions (ADR 0008; S1–S5 in `v1.1`, S6 done 2026-11-10).**
`Risch.Build.integrateExpr` takes an exp/log expression in `x` and builds the tower that `risch`
needs. An untrusted builder proposes a certificate. A verified checker then recomputes from the
expression either a regular tower with a value for every subterm, or a checked report saying why
no tower is built. On a tower, it runs `risch`.
- **The model:** meaning comes from exp/log structures, not from the derivative alone, so a
  rewrite such as `log(2x) ↦ log x` is rejected (`logTwo_not_forced`: the axioms do not force
  `log(2x) = log x`).
- **What is proved:**
  - a checked certificate gives a regular tower and, in every exp/log structure where the
    expression is defined, an embedding sending each value to its subterm (`repOf_sound`);
  - checked reports are sound (`report_undefined`, `report_sound`);
  - `integrateExpr` never answers `failed` (`integrateExpr_ne_failed`);
  - **end to end (S6):** if the constants are an algebraically closed `C` and the field is
    generated by `x` and the subterms' values, then in every exp/log structure where the
    expression is defined, `integrateExpr`'s answer holds (`integrateExpr_sound`). Such a model
    exists for every checked certificate (`e2eModel`), and two checked certificates never give
    `integral` and `notElementary` (`ran_no_flip`).
- **Positivity conditions:** "defined" means `Expr.conditions` hold: `exp` arguments analytic,
  `log` arguments analytic and positive. The parser (`Risch/Build/Parse.lean`, untrusted) adds a
  positivity obligation for each rational or general power and each `log(aᶜ)`, and lists which
  ones it added.
- **Reports** (`undefined`, `logConst`, `expConst`, `expPair`, `logPair`, `rootOverLog`) are sound
  but decide nothing. A constant beyond `ℚ`, such as `log 2`, is reported, never answered wrongly.
- **The corpus from expressions** (`corpus/EXPLOG_EXPR.md`): 171 of the 173 accepted entries match
  their record: 170 give their recorded answers (120 `integral`, 50 `notElementary`), and
  `S-issue23948` times out, as on SymPy's tower. The other two, R-exp-1183 and R-exp-1184, become
  checked `expPair` reports. No flip, and no `unknown`.
- **Speed:** the builder's slowest corpus entry is `R-log-457`, at 21.6 s (it was 198 s).
- **Not covered:** the real-analytic model (S7, a separate ADR).

**Radicals from expressions (ADR 0014; R1–R3, 2026-11-10).** `Risch.Route.routeExpr pr e` gives
ADR 0008's answer, except on a `rootOverLog` or `expPair` report. There `toXY` (trusted)
computes from `e` the route (`g0`: `yⁿ = a(x)`; `sub`: `yⁿ = a(θ₀)` with `θ₀ = e^{q₀x}` or
`log x`), `n`, the radicand and the source, and the run hands them to G0, G0.Sub or Hyp, with the
producers' stored part and certificate (`scripts/route_producers.py`, untrusted).
- **What is proved:**
  - `toXY_sound` (K1): in every exp/log structure where `e` is defined, the problem's radical,
    steps and integrand are realized by `e`'s values;
  - the bridges (`g0_bridge`, `sub_bridge`, `hyp_bridge`) and the routed meaning:
    `routeExpr_sound` holds under `integrateExpr_sound`'s hypotheses, and a routed `integral`
    states its antiderivative (`routeExpr_integral`);
  - which answer comes from where (`routeExpr_g0`, `routeExpr_sub`, `routeExpr_hyp`,
    `routeExpr_direct`); models exist (`routed_model_g0`, `routed_model_sub`); two checked
    runs never give `integral` and `notElementary` (`routed_no_flip`).
- **The corpus** (`corpus/ROUTE_RESULTS.md`): of S6's 297 entries, 56 are routed. 52 get an
  answer: 47 `integral` on `rootOverLog`, 2 `notElementary`, and 3 `integral` on `expPair`
  (R-exp-1183/1184, the v1 expectation, and R-exp-1223). The 49 that ADRs 0009/0010 answered keep their
  answers. R-exp-1096, `e^{4x}/√(e^{8x} + 16)`, is newly answered `integral`. The other 4 give
  the report. `Test/RouteCorpus01`–`10.lean` guard all 56.
- **Hyp's corpus** (`corpus/ROUTE_HYP_RESULTS.md`): its 483 answers on Rubi's algebraic test
  files, written as expressions (`√P` is `exp(½·log P)`), are all reproduced through the router,
  with no difference.

**Phase 2 headline: `∫ exp(−x²) dx` is not elementary**
(`gaussian_not_elementary_algebraicClosure`, H6c,
`Risch/Examples/Gaussian.lean`). Let `C = AlgebraicClosure ℚ` with the zero
derivation, and `E = C(x)(t)` with `x′ = 1` and `t′ = −2x·t` (so `t = e^{−x²}`).
Then no elementary extension of `E`, with or without new constants, contains
`g` with `g′ = t`. The statement is closed: no hypotheses, and its
`Differential` instance on `C` is a statement-level `letI`.

As of 2026-10-30, Phase 2 (ADR 0004, tasks T0–T15) is done in Lean. The
paper draft in the `PLAN.md` exit is not written. Proved, with the same axiom
policy as Phase 1:

- Liouville's theorem (`liouville`, Rosenlicht 1972 §5; Bronstein Thm 5.5.1)
  for elementary towers (algebraic, logarithmic and exponential steps) over
  any differential field of characteristic 0, with the same constants;
- its converse (`hasElementaryIntegral_of_liouville`), so an element has an
  elementary integral iff it has a Liouville form
  (`elementary_iff_liouville_form`);
- new constants do not help when the constants are algebraically closed
  (`liouville_anyConstants`, Bronstein Thm 5.5.2);
- Rosenlicht's §6 criterion for `∫ f·e^g` (`hasElementaryIntegral_mul_exp_iff`);
- `∫ exp(−x²)` is not elementary: over any `C(x)` of characteristic 0 with
  the same constants (`gaussian_not_elementary`), and with new constants at
  `C = AlgebraicClosure ℚ` (H6c).

Not claimed in Phase 2:

- Extensions are taken in the universe of the base field (ADR 0004 D6). An
  elementary extension is finitely generated, so it has a copy there, but
  this is not formalized.
- No algorithm for towers yet: deciding integrability in exp/log towers is
  Phase 3.

**Phase 1 headline: `integrateRational` decides whether the resultant of
the logarithmic part splits over `ℚ`.** For every `f ∈ ℚ(x)` it returns
`integral` (a kernel-checkable antiderivative) exactly when
`logResultant f` splits over `ℚ` (`integrateRational_integral_iff`), and
never returns `internalError`. Here `logResultant f = res_x(D, A − z·D′)` for
the logarithmic part `A/D` of `f`, which is unique (`logPart_unique`).

As of 2026-10-29, all Phase 1 tasks of ADR 0003 (rational integration) are
done: 1–11, 4a, 4b and the cheap version of 8b, plus the review fixes
(uniqueness of the logarithmic part, completeness); the Phase 1 exit awaits
sign-off. Everything below is proved in
Lean with no `sorry`, and every declaration depends only on `propext`,
`Classical.choice` and `Quot.sound` (`scripts/check_axioms.sh`).
Lemma-by-lemma status: `notes/lemma-map.md`.

Proved:

- The derivation `d/dx` on `K(x)` (`Risch.ratDerivation`), with `x′ = 1` and
  `c′ = 0`.
- Executable polynomials and rational functions (CompPoly-backed `Risch.Poly`,
  `Risch.RatFn`) with their meaning in Mathlib's `RatFunc`.
- Squarefree factorization (Yun), sound and complete in characteristic 0
  (`squarefreeFactor_spec`, `squarefreeFactor_eq_some`).
- Hermite reduction: existence (`exists_hermite`) and the executable
  `hermiteReduce` with `hermiteReduce_spec`, reproducing Bronstein's
  Example 2.2.1.
- Residues at points of `K`; the residue of a derivative is zero
  (`residue_deriv_eq_zero`); `1/x` is not a derivative
  (`not_exists_deriv_eq_inv_X`).
- The certificate checker for `∫ f = v + Σ cᵢ log Gᵢ`, sound and complete
  (`checkIntegral_sound`, `checkIntegral_complete`).
- Executable resultants and the Rothstein–Trager resultant, equal to
  Mathlib's `Polynomial.resultant` (`toPoly_resultant`,
  `toPoly_rtResultant`); rational roots by the complete divisor search, a
  fast `p`-adic finder (each root checked exactly), and a "no rational root"
  certificate by reduction modulo a prime (`noRootPrime_spec`).
- The Rothstein–Trager identity `A/D = Σ a·Gₐ′/Gₐ` when every root of the
  resultant is in a given set (`RT.rt_identity`, Bronstein Thm 2.4.1).
- The rational integrator `integrateRational`:
  - soundness (`integrateRational_sound`): an `integral` answer is a
    Liouville-form identity `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ`; `needsAlgebraicExtension p`
    exhibits a nonconstant factor `p` of `logResultant f` with no rational
    root;
  - completeness (`integrateRational_complete`): if `logResultant f` splits
    over `ℚ`, the answer is `integral`; hence
    `integrateRational_integral_iff`;
  - it never returns `internalError`, on any input
    (`integrateRational_ne_internalError`);
  - an `integral` answer is also an identity in `C(x)` for every field `C`
    of characteristic 0 with the zero derivation, including
    `AlgebraicClosure ℚ` (`integrateRational_integral_map`). Only the
    `integral` branch is transported; `needsAlgebraicExtension` is a fact
    about `ℚ`.
- Uniqueness of the logarithmic part: in `f = g′ + P + A/D` with `D`
  squarefree and `deg A < deg D`, `A/D` is determined by `f`
  (`logPart_unique`), so `rationalLogPart f` and `logResultant f` are
  functions of `f`.
- Headline examples: three answers as plain identities in `ℚ(x)`, e.g.
  `2x/(x² − 2) = logDeriv (x² − 2)`, i.e. `∫ 2x/(x² − 2) = log(x² − 2)`,
  and Bronstein's (2.2), p.37, and Example 2.5.2, p.53
  (`Risch/Examples/Positive.lean`).
- Tested on a 50-integrand corpus (Bronstein, Geddes–Czapor–Labahn, SymPy's
  test file, hand-made): 29 `integral` answers, each kernel-checked in CI,
  21 `needsAlgebraicExtension`, cross-checked against SymPy 1.14.0
  (`corpus/`, `corpus/TRIAGE.md`).

Not claimed:

- An `integral` answer is an identity in `K(x)`, not yet
  `HasElementaryIntegral`; `needsAlgebraicExtension` is not a
  non-integrability claim. Both wait for task 12 (the rational Liouville
  lemma, Bronstein Thm 2.4.1(iii)), now the optional Phase 2 task T16.
- That the roots of `logResultant f` are the residues of `f` (Bronstein
  Thm 2.4.1(i)): needs residues at algebraic points; with task 12 (T16).
  So "splits over `ℚ`" is proved equivalent to the integrator's answer, not
  yet to "all residues are rational".
- No running-time bounds: see "Known limits: running time" above.

### What the statements depend on (trust)

Besides Lean's kernel, Mathlib and CompPoly, the statements above depend on
these definitions, and on these scoped instances, active only under
`open scoped Risch`:

- `Risch.instDifferentialRatFunc`: `d/dx` on `K(x)` (`ratDerivation`), for
  `K` whose own derivation is zero. `X′ = 1`, and `X` is not a constant
  (`Test/RatInstances.lean`).
- `Risch.instDifferentialRat` (`Differential ℚ := ⟨0⟩`) and
  `Risch.instFactRatDerivZero`: these let the `ℚ(x)` statements drop
  `[Differential ℚ] [Fact …]` arguments. Harmless: every derivation of `ℚ`
  is zero (`rat_deriv_eq_zero`).
- `Risch.ratFuncIntAlgebra` (`Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _`,
  high priority): a workaround for an instance diamond, so that Mathlib's
  generic `Derivation` lemmas apply (`notes/mathlib-diamond.md`). It is
  propositionally equal to the instance it overrides (`Algebra ℤ` is a
  subsingleton), so it changes no statement's meaning, only which lemmas
  unify. Regression test: `Test/Diamond.lean`.
- `rationalLogPart` is defined by choice (`Classical.choose`); uniqueness
  (`isLogPart_unique`) makes it canonical. `logResultant` uses the lowest
  terms of `rationalLogPart f` with monic denominator; the resultant depends
  on that normalization.

The transcendental Risch algorithm (Phase 3; design in
`notes/decisions/0005-phase3-design.md`) comes in two parts, with different guarantees:

- **The reference algorithm** `risch`, on nested reduced fractions (done; the Phase 3 headline
  above). The headline theorems are about it. It is meant for small and medium inputs.
- **The practical tool** (after the exit, ADR 0005 P14): a fast, unverified producer whose answers are
  checked by a verified certificate checker. Every `integral` answer it
  returns is sound (it passed the checker). Its "not elementary" answers are
  **not checked** until the negative-certificate milestone after Phase 3
  (ADR 0005 P7.5 §9); the reference algorithm's negative answers are proved
  correct by theorem. Completeness is measured on a test corpus, not proved.

Irregular towers are refused (ADR 0006): before the tower check, an irregular tower could
produce a **wrong `notElementary`**. On `ℚ(x)(log x)(log x²)`, where `κ = log x² − 2 log x` is a
new constant, `risch` answered `notElementary` for `κ/(x + 1)`, whose integral `κ·log(x + 1)` is
elementary. It now answers `invalidTower` with `κ` as the witness (`Test/IrregularTower.lean`).

The certificate checkers (`Risch/Certificate/Kronecker.lean`, ADR 0005
S18–S22) read an integer tower descriptor. Their validity check is about
nonzero data, not regularity: degenerate towers such as `exp 0` or
`log x, log x²` pass it. The checkers' statements are true in the reference
field for every valid descriptor. Statements about actual functions (every
realization) need the tower to be regular. `risch` checks this itself: it answers
`invalidTower` exactly on irregular towers (H2, ADR 0006; for `risch` = `rischW` since ADR 0007,
`rischW_invalidTower_iff`). Only
`risch_correct` and `risch_correct_logTower`, which also assert that realizations exist, keep
`IsRegularTower T` as a hypothesis. The certificate checkers themselves still do not check
regularity.

### Untrusted producers: notes

Producers and front ends under `scripts/` are **untrusted**: every certificate they emit is checked
in Lean, so a wrong producer can only cause a refusal or a failing test, never a false answer.

**The general-curve producers** (`scripts/gc/`, moved from the G1–G3 spikes' scratch, lead,
2026-11-15). They emit the Lean literals of ADR 0025's and ADR 0029's tests:

| file | what it produces |
|---|---|
| `maxcert.py` | G1: integral bases by Round 2 and their maximality certificates (`MaxCert`), with a mirror checker |
| `emit.py` | G1/G2: the Lean emitters (curves, bases, `MaxCert`, irreducibility certificates `IrrCert`) |
| `places.py` | G2: place witnesses (`PlaceW`) |
| `rr.py` | ADR 0029: `L(D)` certificates by Hess's Thm 5.1, with a mirror checker |
| `curves.py` | test curves for `rr.py` |
| `prod.py` | ADR 0029: Appendix B's data, and the left inverses (two passes) |
| `prod32.py` | ADR 0032: Appendix B's data (the curves `pic2`, `six2`; reuses `prod.py`), moved 2026-11-16 (lead) |

**Self-tests, run by hand** before any merge that depends on these producers (the ADR 0011 rule). Their
`fullsuite.sh` wiring is held (lead, 2026-11-15), as it first was for `tor_producer.py` and
`jac_producer.py`:

```bash
~/venvs/risch/bin/python -I scripts/gc/maxcert.py --selftest     # negative controls; ~3 s
~/venvs/risch/bin/python -I scripts/gc/test_rr.py                # 28 honest, 445 negative controls; ~2 min
~/venvs/risch/bin/python -I scripts/gc/test_bezout_pair.py       # the (c3) Bézout-pair fix, reproduced
~/venvs/risch/bin/python -I scripts/gc/test_prod32.py            # ADR 0032's data reproduced; 4 negative controls
```

`test_bezout_pair.py` reproduces a producer defect found by ADR 0032's draft. `prod.py`'s `local_cert`
dropped the (c3) Bézout pair when the Smith entry `gᵢ` was a non-monic associate of the gcd
(`y³ = x⁴ + 2` at infinity). `checkMaxAt` then refused the certificate, correctly. The test fails on
the pre-fix code and passes after.

**`prod5b.py` (ADR 0043's GI5b root-term producer) and PARI/GP: `gp` runs single-threaded
(2026-11-21).**
- **The setting.** Each producer worker caps its address space (`RLIMIT_AS`, `--mem-gb`, default 6 GB),
  and `gp` inherits the cap. A multi-threaded `gp` (`nbthreads` 32 on the main machine) gives every
  thread its own PARI stack, and together they overflowed the cap. So `rt_roots.gp_args` starts `gp`
  with `nbthreads=1` and `parisizemax` 2 GB below the inherited cap (8 GB when uncapped). The
  producer already runs in parallel by process (`--jobs`, default 8).
- **The cost.** The hardest entries are slower: Rubi 1.1.2.3:497 takes **752 s alone**
  (single-threaded, under the 6 GB cap). `gp`'s own subprocess timeout now follows the producer's
  `--secs` (default 600 s), so an entry like 497 needs a larger `--secs`. ADR 0032 amendment B's
  re-measurement used `--jobs 6 --secs 2400 --mem-gb 8`; its slowest producer run took 892 s.
  **If the GI5b producer's timeouts fail on hard entries, raise `--secs` first.**
- **Warnings.** `gp`'s stack-size warnings are not errors: `rt_roots.gp_errors` keeps only `***`
  lines without `Warning:`. `prod5b.py --selftest` runs `gp_errors_selftest` first: warning-only
  output, a real error, a warning followed by an error, the stack maximum under 2, 6 and 12 GB caps,
  a 4·10⁷-entry vector under the 6 GB cap, and `nbthreads = 1`.

## Contributing

The project is structured for human + AI collaboration. Working rules are in
`PLAN.md` §7. The short version: no invented lemma names, no `sorry` on
`main`, one theorem per change, and every paper lemma gets a row in
`notes/lemma-map.md`.
