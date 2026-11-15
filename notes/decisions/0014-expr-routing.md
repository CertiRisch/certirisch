# ADR 0014: One expression language: ADR 0008's `Expr`, with reports routed to the radicals entry points

**Date:** 2026-11-10
**Status:** **Signed off (lead, 2026-11-10)**, after the review of draft v1
(`notes/reviews/2026-11-10-adr14.md`) and the targeted re-review of draft v2
(`notes/reviews/2026-11-10-adr14-v2.md`, "ready for sign-off"; its findings fixed as the lead
directed, "Sign-off record" below). **Build order:** R1 (`toXY`, K1) through `gate_merge.sh` (done on branch
`r1-toxy`, "Build log"); **R2 done after F3's sign-off ("Build log")**; R3 follows R2. The Lean draft's statements are
`sorry` and stay in scratch (`~/scratch/adr14/v2/`); R1–R2 prove them in `Risch/Route/`.
- **What v2 changes** (the review's findings; the lead's instructions, 2026-11-10):
  - **H-1:** a routed `integral` means the **certificate's identity read through the
    realization** (F6: `certRHS`, `hypReads`); `HasElementaryIntegral` is the corollary K5′.
    K4a names Hyp's antiderivative. The statement-level controls S1–S4 are recorded (checklist,
    "Statement-level controls").
  - **M-1:** K7-sub (route `sub`) has Lean text; K8 covers the routes K7 and K7-sub cover.
  - **L-1:** a routed `invalidTower` gives ADR 0008's report back (F5, K6; on route `g0` without
    trying Hyp).
  - **L-2:** "48 of 49" earlier towers are the lower levels; R-exp-1192 is named in R3's checks.
  - **N-1, N-2:** the `hypAnyN` row says the type checker rejects it; F3 and the ADR 0012 review
    are cited by branch and commit.
  - The reviewer's stop triggers for R2 and R3 are added.
- **Dependency on F3** (`integral`'s meaning at height 0, covering ADRs 0009 and 0010).
  - The follow-up is recorded as ADR 0010's F3 on `main` (merge `88eb056`, from
    `adr12-nf-level0`'s `8fa8e7e`).
  - The amendment draft is on branch `f3-amend`. Its draft v1 is `8f25a82`, the one the
    re-review read: `certVal`, with G3′ and J3s′ proved. Its draft v2 is `8958595`: D6 and E6
    are changed in place, and ADR 0011's E7 is folded in. The amendment is being done by the
    radicals session.
  - **R2 waits for F3's sign-off** (lead, 2026-11-10). It then quantifies over F3's predicate
    (decision 7, "R2's form"). R1 does not depend on F3.
- **Numbering.** The lead asked for ADR 0013. That number is taken too: branch
  `origin/adr13-stage2b1` holds `notes/decisions/0013-stage2b1-logpart.md` (ADR 0013 draft v1,
  stage 2b-1 log-part certificates, commit `a0d012f`). So this draft is 0014. Renumbering it is
  a rename of this file and its title.
- This is the follow-up recorded in ADR 0008 ("S6 status", 2026-11-10): align ADR 0008's `Expr`
  with ADR 0009/0010's `XYExpr`, so that both front ends share one expression language and
  `rootOverLog`/algebraic reports route to the radicals entry points.
- **The lead's decisions on the scoping (2026-11-10)**, in the lead's words: "Option A.
  Decisions: (2) accept the narrower domain (routed answers hold where the radicand is positive,
  as ADR 0008's meaning already requires); (3) route rootOverLog reports with radicand in ℚ(x)
  (to G0, or Hyp for y² = P with deg P ≥ 3) or ℚ(θ₀) (to G0.Sub); route expPair to G0.Sub only if
  the bridge covers it without extra statements."
- **Files** (v2; v1's are kept in `~/scratch/adr14/` as reviewed):
  - Lean draft: `~/scratch/adr14/v2/Draft.lean` (Appendix A).
  - Tests: `~/scratch/adr14/v2/Tests.lean` (Appendix B; 90 `#guard`s).
  - Mutation run: `~/scratch/adr14/v2/mutants.py`.
  - Corpus prototype of `toXY`: `~/scratch/adr14/toxy_proto.py`.
  - Commands and outputs: Appendix C.
  - Compiled against `~/scratch/wt-s6`'s build. Since S6, main's Lean changes are only
    `Risch/QLog/*`, which the draft does not import.

## Summary

- **Definitions F1–F6** (sign-off):
  - `toXY`: the routed problem `(route, n, a, source)`, computed syntactically **from `e`**
    (rule 9c);
  - the producers' stored parts and the inputs built from them;
  - the routed answer type `Routed`;
  - the run `routeExpr`;
  - the meaning `Routed.Holds`, with every answer stated about `e.eval S X` in ADR 0008's
    meaning; a routed `integral` is the certificate's identity read through the realization
    (v2, H-1).
- **No signed-off definition or statement changes** (the table under "Signed-off statements
  touched").
- **Statements K1–K8** (sign-off):
  - K1, the meaning lemma of `toXY`;
  - three bridges: G0 (K2), G0.Sub (K3), Hyp (K4, with K4a, a new statement about ADR 0011's
    unchanged run that names its antiderivative);
  - K5, the routed end-to-end statement, under `integrateExpr_sound`'s hypotheses
    **unchanged**, and its corollary K5′ (`HasElementaryIntegral`);
  - K6, the body equations (a routed answer is never `invalidTower`);
  - K7, non-vacuity on route `g0`, and K7-sub on route `sub` (lead's answer 3);
  - K8, no-flip on the routes K7 and K7-sub cover (lead's answer 3).
- **`expPair` routes to G0.Sub with no extra statement.** It is one clause of `toXY` (linear
  exponentials read as powers of `θ₀ = exp(q₀x)`). K1 and K3 cover it as stated. Decision 5
  recommends including it, which meets the lead's condition.
- **Corpus impact** (prototype of `toXY`; producers and timings come in R3):
  - there are 80 routable reports;
  - `toXY` recognizes 56 of them;
  - all **49** entries answered before by G0 (24) or G0.Sub (25, including R-exp-1223) are
    among the 56; for 48 of them the earlier tower is the lower levels of the routed one
    (R-exp-1192 has a new `q₀`; L-2);
  - R-exp-1183/1184 (`expPair`, expected `integral`) reach G0.Sub with `n = 1`, and the path
    test answers `integral`;
  - Hyp: no exp/log corpus entry qualifies; its corpus is Rubi's algebraic one (R3 if cheap,
    otherwise a follow-up; lead's answer 4).
- **Stages:**
  - R1: `toXY` and K1;
  - R2: the bridges, K5–K7, K7-sub and K8;
  - R3: runner, producers and the corpus.
  - Estimate: 2,100–3,850 Lean lines plus about 400 Python, with caps of 3 + 7 + 2 days
    (draft v1: 1,700–3,400 and 3 + 6 + 2, before K7-sub, K8 and H-1's identity). That is more
    than the scoping's 1,000–2,500, because of K1's generation clauses, K4's transport and
    K7/K7-sub.
- **Checklist** (v2, as signed off):
  - 90 guards, all passing;
  - 19 of 20 draft mutants killed (v1's 18 and two for L-1); the survivor is v1's equivalent mutant, documented;
  - the statement-level controls S1–S4 (H-1), with guards on the `K(t)` side;
  - the failure-site check passes (15 rows).

## Context

- **ADR 0008** (signed off 2026-11-09; S1–S6 merged, `38ff486`):
  - `Expr` (D1: `x`, rationals, `+`, `·`, `−`, inverse, `zpow`, `exp`, `log`) means an
    element `e.eval S X` of a differential field `L` with an exp/log structure `S` (D2).
  - `integrateExpr` (D8) builds a regular tower or a checked report.
  - `integrateExpr_sound` (E2E) holds under four hypotheses: `L`'s constants are an
    algebraically closed `C`; `X′ = 1`; `L` is generated over `C` by `X` and the subterms'
    values; `e` is defined (`Expr.Defined`, every `log` argument in `P`, the "positive"
    elements).
  - A **`rootOverLog`** report (`exp b` with `N·b = Σkⱼθⱼ`, some log step with `N ∤ kⱼ`) is
    where an algebraic radical enters. An **`expPair`** report is where two exponentials are
    rescaled powers of one.
- **ADR 0009 (G0), 0010 (G0.Sub), 0011 (Hyp)** (signed off) take a problem written in
  `XYExpr`:
  - their inputs: `x`, `y`, the generators `gen i` of source steps; `yⁿ = a(x)`,
    `yⁿ = a(θ₀)`, `y² = P(x)`;
  - a stored v1 tower and integrand, checked against the source (`checkSrc`, `checkSrcS`,
    `checkSrcH`);
  - their meaning is a realization: `OrigRealization`, `SubRealization`, `HypRealization`.
    Each says `x′ = 1`, the radical's equation, the source steps' equations, `L`'s constants
    `C`, and that the problem's field generates `L`.
  - Their front ends (`scripts/g0q_frontend.py`, `g0q_sub_frontend.py`, `hyp_frontend.py`)
    read SymPy and write the whole input. Rules 1–3 and the 12-point cross-check (untrusted)
    tie it to the source.
- **The gap** (scoping, 2026-11-10): of ADR 0008's 77 `rootOverLog` excluded entries, G0
  answers 24 and G0.Sub 24, disjoint and with no disagreement. R-exp-1223 (`expPair`) is
  answered by G0.Sub. These answers come from a separate SymPy front end, about a separately
  written source, not about ADR 0008's `e`.

## Decisions proposed

1. **`Expr` is the one source language** (option A, chosen). `XYExpr`, `Source` and the three
   inputs stay as signed off and become internal: `toXY : Expr → Option XYProblem` computes
   `(route, n, a, src)` from `e`. A producer (untrusted) adds only the parts the signed-off
   checks already tie to the source:
   - G0 and G0.Sub: the coordinate `t = Σ coord[i]·yⁱ`, the stored tower and integrand, and the
     certificate `X(t), Y(t)`;
   - Hyp: the stored `A + B·y` and Hyp's certificate.

   The front ends stop parsing SymPy for the source. They read `toXY`'s problem as JSON (R3).

2. **Recognition is syntactic and narrow** (`toXY`, F1–F3). The reasons: it is trusted code,
   and its soundness lemma (K1) should be an induction, not a normal-form argument.
   - **Radical nodes** are `exp(c · log a)`, which is what the parser's sugar writes for `aᶜ`
     and `√a` (ADR 0008, `Parse.lean`).
   - The nodes with `c ∉ ℤ` fix one radicand `a` (syntactically; two radicands give `none`).
     `n` is the lcm of their denominators. Every `exp(c·log a)` with that `a` reads `y^{n·c}`.
   - **Route `g0`:** `a` has no `exp`/`log`, so `a ∈ ℚ(x)`.
   - **Route `sub (exp q₀)`:**
     - every `exp`/`log` in `a` is a linear exponential `exp(q·x)` and `a` has no other `x`;
     - `q₀ > 0` is the rational gcd of **all** of `e`'s linear exponentials;
     - each `exp(q·x)` reads `θ₀^{q/q₀}`, with `θ₀ = gen 0` and source step `exp(q₀·x)`.
   - **Route `sub log`:** the only `exp`/`log` in `a` is `log x = θ₀`.
   - **Steps:** the other `exp`/`log` subterms visible outside these atoms, in `e.subterms`
     order, then the radicand's `log a` if it is not visible (decision 3).

3. **The radicand's `log a` is a source step** on routes `g0` and `sub`.
   - **Why:** in ADR 0008's meaning, `log a`'s value is an element of `L`. It is a subterm of
     `e`, `Defined` puts `a` in `P`, and E2E's `L` is generated by the subterms' values. A G0
     realization must be generated by its problem's field (`OrigRealization.gen`). So the
     problem must contain `log a`, or `L` is too big.
   - It goes last (top of the stored tower) when nothing else refers to it. The lower levels
     are then the towers G0 and G0.Sub used before (48 of the 49 earlier answers; R-exp-1192's
     `q₀` is new, L-2), and the extra level is a regular log step the integrand does not use. Example: R-exp-345, `exp(√(3x+5))`: the stored tower is
     `e^t, log(t²)`.
   - **Hyp has no steps** (ADR 0011). For it, `log a` is handled by a transport instead (K4):
     `L = K(log a)`, `K = C(x, y)`, one log step.
   - *Alternative not taken:* transport for G0 and G0.Sub too. That means a lemma transporting
     `HasElementaryIntegral` from `K` up to `L`, which needs a compositum of an elementary
     extension of `K` with `L`. Including the step avoids it.

4. **Routing** (`routeExpr`, F5): only on `rootOverLog` and `expPair` reports
   (`routable`), with `toXY e = some p`.
   - Route `g0` runs G0. On a G0 refusal with `n = 2`, it runs Hyp (no ℚ-point or genus > 0:
     the G0 producer returns `none`). Hyp's own `checkCurve` requires `deg P ≥ 3` and
     squarefree.
   - Route `sub k` runs G0.Sub.
   - **A refusal of the routed entry point gives ADR 0008's report back.** A refusal claims
     nothing; the report does.
   - **So does a routed `invalidTower`** (v2, review L-1). It is true (about the stored tower,
     which `checkSrc` makes the source's) but says less than the checked report, and whether it
     appears depends on the producer. K6 states that a routed answer is never `invalidTower`.
   - The order G0 → Hyp affects completeness only: every route is sound for every producer
     (K5).

5. **`expPair` routes to G0.Sub.** This meets the lead's condition ("only if the bridge covers
   it without extra statements"):
   - An `expPair` `e` has no radical, at least two different linear exponentials, and takes
     route `sub (exp q₀)` with `n = 1`, `a = u` (`y = θ₀`; `checkParam` with `n = 1` is
     ADR 0010's tested case).
   - The statements are K1 and K3 as stated for every route.
   - What it adds is one clause of `toXY` (a definition, here for sign-off) and its part of K1's
     proof: `E(q·X) = E(q₀X)^{q/q₀}`, from `q₀X ∈ A` (a ℤ-combination of the `qᵢX`) and
     `E_add`.
   - **Recommendation: include it.** It restores R-exp-1183/1184 (rule 14, below) and covers
     R-exp-1223. Dropping it is a deletion of that clause and its guards.

6. **Domain** (lead's decision 2): K5 has exactly `integrateExpr_sound`'s hypotheses.
   - `Defined e` already contains `logArg a` (`a ∈ P`), which is the radicand's positivity in
     the real model. There, routed answers are about `y = exp(log(a)/n)`, the positive root.
   - No hypothesis is added.
   - G0's meaning (any root `y`) is used inside the bridges, where `y` is that root.

7. **A routed `integral` means the certificate's identity** (v2, review H-1; lead,
   2026-11-10).
   - **Why:** v1 said only `HasElementaryIntegral L (e.eval S X)`. On route `sub` that holds
     for every element of the realization field (`C(s)` with `s′ ∈ C(s)`, ADR 0012's H-1), so
     it was true on all 27 routed `sub` answers the corpus expects, whatever certificate the run
     checked. On no route did a statement depend on the printed antiderivative.
   - **v2 (F6):** on routes `g0` and `sub`, there is a realization `R` of the routed input in `L`
     whose source integrand is `e.eval S X`, and through **every** such `R`,
     `e.eval S X = certRHS C R.ρ ic = (ρ v)′ + Σ cᵢ·logDeriv(ρ Gᵢ) + Σ_{R(α)=0} α·logDeriv(S(α)^ρ)`.
     That is the right-hand side of S14′ (`checkTowerIntegral_sound_gen`). The checked equation
     is `f·w = D v + …` in the stored level, and `ρ(D a) = ρ(w)·(ρ a)′` turns it into this one.
     On Hyp's route: `e.eval S X = A + ((h + b)·y)′` through every realization in a `D`-stable
     `K ⊆ L` (and one exists): the certificate's antiderivative of the odd part (K4a); the even
     part `A ∈ ℚ(x)` is rational.
   - **Both quantifiers.** "One exists" is K2/K3/K4's realization, and it makes the stored
     integrand's reading part of the claim (S2). "Every" makes the claim independent of the
     realization chosen.
   - **The corollary** K5′ gives v1's `HasElementaryIntegral` for every routed `integral`.
   - **R2's form: quantify over F3's predicate** (the re-review's answer 2; lead, 2026-11-10).
     F3 (ADR 0010's F3 on `main`, `88eb056`; amendment draft on `f3-amend`, `8f25a82` and its
     v2 `8958595`) keeps the per-realization form: `G0Result.Holds R (.integral ic)` is
     `R.srcVal f = certVal C R.ρ ic`, and G3′ quantifies over every `R`. ADR 0014 keeps both
     quantifiers, because here the bridge ties the realization to `e`. With F3 signed off, F6's
     `g0`/`sub` integral clauses become

     (∃ `R`, `R.srcVal f = e.eval S X`) ∧ ∀ `R`, `R.srcVal f = e.eval S X → G0Result.Holds R r`

     (resp. `SubResult`), and Hyp's `hypReads` quantifies over `HypResult.Holds` in the same
     way, if F3's folded-in E7 states `(h + b)·y`'s derivative as its draft v2 says.
     `certRHS` is dropped for `certVal`; they are identical (`certRHS_eq_certVal`).
   - **The link, already checked** (the re-review, `~/scratch/review-adr14v2/d/Link.lean`;
     Appendix D, adopted with attribution). `certRHS_eq_certVal`, `g0_forall_of_F3` and
     `sub_forall_of_F3` compile against F3's draft v1 with the standard axioms only. With K6
     they give K5's "every realization" conjunct on routes `g0` and `sub`. R2 adopts them,
     renamed to F3's final names. The "a realization exists" conjunct stays K2/K3.
   - **This is the same meaning as v2's,** and it is no new statement: v2's `certRHS`
     identity, read through F3's predicate. R2's stop trigger "F3 signed off in a form whose
     identity differs from `certRHS`" still applies.

## Signed-off statements touched

**None changed.** Each of the following is used as signed off:

| ADR | used as signed off | how |
|---|---|---|
| 0008 | `Expr`, `ExpLog`, `Expr.eval`, `Expr.Defined`, `Expr.subterms`, `integrateExpr`, `ExprResult`, `ExprResult.Holds`, `checkReport`, `ReportKind`, `integrateExpr_sound`, `exists_base`, `extend_step`, `StepLaw`, the parser's sugar | `routeExpr` calls `integrateExpr`; K5's `.direct` case is `integrateExpr_sound`; K2/K3 build embeddings with `exists_base`/`extend_step`; K1 reads the sugar's shapes |
| 0009 | D1a–D6 (`XYExpr`, `Source`, `G0Input`, `ParamCert`, `checkParam`, `toT`, `checkSrc`, `gOf`, `G0Result`, `rischG0With`, `OrigRealization`, `G0Result.Holds`), G1, G1b, G3, G3b, G5, G11, G12, `IsParam.realize` | route `g0`: `rischG0With (fun _ => some c)` on `p.toG0 s`; K5 uses G3, G3b; K2 builds the `OrigRealization` |
| 0010 | E1–E6, J1–J5, J3s, J3b | route `sub`: `rischSubWith` on `p.toSub k s`; K3 builds the `SubRealization` |
| 0011 | E1–E7, H8 (`rischHyp_sound`) | route `g0` with `n = 2`: `rischHyp` on `p.toHyp s`; K4a is a **new** statement about the unchanged run |
| 0005/0006 | `risch_sound`, `risch_unknown_sound`, the switch (`invalidTower` exactly on irregular towers), S14′ (`TowerIntegralCert`, `checkTowerIntegral`, `checkTowerIntegral_sound_gen`) | through G3/J3s; `certRHS` is S14′'s right-hand side, read through a realization (decision 7); a routed `invalidTower` is not returned (decision 4) |

- **Rule 14:** `integrateExpr`'s answers do not change. A routed answer is a new answer type
  (`Routed`) from a new entry point. The corpus runner records the routed answer as well as the
  report, and records every change (below).
- **The front ends' statements:** none. They are untrusted. R3 rewires them to consume
  `toXY`'s problem.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| F1 | `radNode?`, `linExp?`, `isExpLog`, `radicand`, `ratGcd`, `zpowXY`, `tr`, `visible` | the atoms: radical nodes, linear exponentials, the radicand and `n`, `q₀`; translation `Expr → XYExpr` through the atom table | `toXY`'s problem is the problem every routed statement is about |
| F2 | `toLvl0` | the radicand as an element of `ℚ(x)` or `ℚ(u)` (`none` on an inverse of zero, or on `x` in a `sub` radicand) | `a` is problem data (`yⁿ = a`) |
| F3 | `RouteKind`, `XYProblem`, `radAtoms`, `expAtoms`, `stepNodes`, `srcStep`, `assemble`, `toXY`, `RouteKind.uVal` | the problem and its computation from `e` | rule 9c: the routed sub-problem is computed from `e` |
| F4 | `G0Stored`, `HypStored`, `XYProblem.toG0`, `.toSub`, `.toHyp`, `Producers` | the producers' parts and the inputs built from them | the inputs of the signed-off runs |
| F5 | `Routed`, `routable`, `routeExpr`, `g0Invalid`, `subInvalid` | the answer type and the run (v2: a routed `invalidTower` gives the report); the `invalidTower` test K6 uses | the answer type of a headline |
| F6 | `certRHS`, `hypReads`, `Routed.Holds`, `Routed.verdict` | the meaning, about `e.eval S X` (v2: `integral` is the certificate's identity through the realization, decision 7); the verdict for K8 | the meaning of answers |

- **The narrowness is deliberate.** Two spellings of one radicand (`x + 1`, `1 + x`) give
  `none`. So does a radicand mixing `x` and `θ₀`. So do non-linear exponentials and logs other
  than `log x` in a radicand.
- **Sanity tests** (Appendix B; each output compared as a string):
  - √x: `g0 n=2 steps=[log x] f=y^1`, `a = u`;
  - `x^{3/2}`, `x^{−1/2}`, `√x·log x` (shared step), R-exp-345 (the radicand's log last);
  - `n = 6` from `x^{1/2}·x^{1/3}`; an integer `c` with the same radicand reads `y⁴`;
  - √(eˣ + 1), R-exp-1223, `q₀ = 1/6`, a negative `q`, a later step `gen 1`;
  - √(log x); R-exp-1183 (`n = 1`);
  - and the `none` controls.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| K1 | `toXY_sound` | **the meaning lemma.** If `e` is defined in `S` at `X`, there are `y`, `θ` with: `yⁿ = a` (`u` read as `x` or `θ₀`); `y ≠ 0`; every source step's law in `x`, `y`, `θ`, with log arguments nonzero and exp values nonzero; `θ i = 0` beyond the steps; **the source integrand's value is `e.eval S X`**; every subterm value lies in the field generated by `X`, `y`, the `θᵢ`; and `y` and the `θᵢ` lie in the field generated by `X` and the subterm values |
| K2 | `g0_bridge` | route `g0`, both of ADR 0009's checks, a regular stored tower, and E2E's hypotheses: an `OrigRealization` in **`L` itself** whose source integrand is `e.eval S X` |
| K3 | `sub_bridge` | the same for route `sub`, ADR 0010's checks, `SubRealization` |
| K4a | `rischHyp_integral_deriv` | (new, about ADR 0011's unchanged run) for an `integral` answer with `c.lin = .sol b`, in **every** Hyp realization the source integrand is `A + ((h + b)·y)′` (v2: names the antiderivative) |
| K4 | `hyp_bridge` | route `g0`, `n = 2`, Hyp's curve and source checks, and E2E's hypotheses: a `D`-stable `K = C(x, y) ⊆ L`, a `HypRealization` in `K` whose source integrand is `e.eval S X`, and the transport `AnyConstants` from `L` down to `K` |
| **K5** | `routeExpr_sound` | **the routed end-to-end statement.** Under `integrateExpr_sound`'s hypotheses, for **every** producer, `(routeExpr pr e).Holds C S X` (v2: with `integral` as the certificate's identity) |
| K5′ | `routeExpr_integral` | (v2) the corollary: under K5's hypotheses, a routed or direct `integral` verdict gives `HasElementaryIntegral L (e.eval S X)` |
| K6 | `routeExpr_g0`, `routeExpr_sub`, `routeExpr_hyp`, `routeExpr_direct` | body equations (rule 9c): a routed answer comes from a routable report of `integrateExpr e`, on `toXY e`'s problem, with the producer's part passed unchanged to the signed-off run, and (v2) is never `invalidTower`; otherwise the answer is `integrateExpr e` |
| K7 | `routed_model_g0` | non-vacuity (route `g0`): a checked G0 certificate on the routed input and a regular stored tower make E2E's hypotheses satisfiable, with `e` defined |
| K7-sub | `routed_model_sub` | (v2) non-vacuity (route `sub`): the same for a checked G0.Sub certificate |
| K8 | `routed_no_flip` | (v2: included) under K7's or K7-sub's condition, no two producers' routed answers for `e` are `integral` and `notElementary` |

**Proof sketches** (*our reading*):
- **K1** (R1). Induction over `e.subterms` with the atom table.
  - **The root:** `y := E(Lg(a)/n)`, where `Lg(a)/n ∈ A` because `1/n` is a ℤ-combination of
    the `cᵢ` and `1` (`n` is the lcm of their reduced denominators), and `cᵢ·Lg a ∈ A`
    (`Defined`). Then `yⁿ = E(Lg a) = a` (`E_add`, `E_Lg`), and `E(c·Lg a) = y^{n·c}`.
  - **The exponentials:** `θ₀ := E(q₀X)`, with `q₀X ∈ A` as a ℤ-combination of the `qᵢX`, and
    `E(qX) = θ₀^{q/q₀}`.
  - **Steps:** `θᵢ := E(b)` or `Lg(b)`. Their laws are `deriv_E` and `deriv_Lg`; their
    arguments are nonzero by `P_ne_zero`.
  - The radicand's value is `toLvl0`'s under any `ev` with `ev u = x` or `θ₀` (ring hom, with
    the inverses nonzero).
  - Generation: each subterm is an atom (a power of `y` or `θ₀`, or a `θᵢ`) or a field
    operation on subterms. Conversely `y = E(Lg(a)/n)` is `∏` of subterm values to integer
    powers (the same Bézout), and `θᵢ` is a subterm value.
- **K2** (R2).
  - `ev := exists_base X`. `g : ℚ(t) → L` is `IsParam.equiv` composed with `AdjoinRoot.lift`,
    as in `IsParam.realize`.
  - `τ := coord(X, y)`, with `X(τ) = X` and `Y(τ) = y` (`IsParam.realize`).
  - The chain rule gives `g(X′(t))·τ′ = 1`, so `w := g(X′(t)) ≠ 0`. In `Scaled L w`, `g` is a
    differential embedding of `Lvl 0`.
  - `extend_step` runs through the stored steps with values `θᵢ`: the `StepLaw` is K1's law
    scaled by `w`, and the stored arguments' images come from `checkSrc` and `toT_eval`. `hreg`
    is used here.
  - The `OrigRealization` takes `ρ` from that embedding, as a ring hom into `L`:
    - `x_deriv` is `hX`;
    - `rad` and `steps` come from K1;
    - `coord` holds by construction;
    - `const` and `constants` are E2E's hypotheses;
    - `gen` is `hgen` with K1's generation clauses (`X = ρ(X(t))`, `y = ρ(Y(t))`,
      `θᵢ = ρ(tᵢ)`).
- **K3** (R2). As K2, with these changes:
  - `ev : ℚ(u) → L`, `u ↦ θ₀`. `θ₀` is transcendental over ℚ because `θ₀′ ≠ 0` (`q₀θ₀`, or
    `1/X`).
  - `w = wS`. Stored step 0 is inverted: `z ↦ q₀X` (exp) or `X` (log), whose `StepLaw` is
    `θ₀`'s law. `x_img` holds.
  - **The main risk** (as in the scoping): the inverted step's embedding.
- **K4a** (R2). This is H8's proof (`hBy`: `B·y = ((h + b)·y)′`) with `srcVal_eq`
  (`srcVal = A + B·y`), stated.
- **K4** (R2).
  - `K := C⟮X, y⟯`. It is `D`-stable (`adjoin_deriv_mem`: `X′ = 1`, `y′ = y·a′/(2a)`), with
    `restrictDifferential`.
  - `HypRealization` in `K`: `gen` by definition, and `constants` from `L`'s.
  - **Transport:** `L = K⟮Lg a⟯`, by `hgen` and K1 (the only step is `log a`, since `checkSrcH`
    refuses generators). Given an elementary tower over `L`, prepend `Lg a`, which is a log of
    `a ∈ K`.
- **K5** (R2). Cases on `routeExpr` (K6):
  - `.direct` is `integrateExpr_sound`;
  - `invalidTower` does not occur (K6);
  - the other G0 answers: the tower is regular (a helper from the switch, as
    `isRegularTower_of_risch_unknown`), K2 gives `R`, then G3 or G3b;
  - **G0 `integral` (v2):** existence is K2. For every `R` with `R.srcVal f = e.eval S X`:
    `checkSrc` gives `R.ρ(stored f) = R.srcVal f`; `R.ρ(D a) = R.ρ(w)·(R.ρ a)′`, with
    `R.ρ(w) ≠ 0` (G3's proof derives both); then S14′ with the scaled derivation gives
    `R.ρ(f·w) = R.ρ(w)·certRHS`;
  - G0.Sub: likewise with K3, `wS` and J3s/J3b;
  - Hyp: K4, H8; `integral` (v2): K4 for existence, K4a for the identity, in `K`, cast to `L`.
- **K5′** (R2). From K5: `certRHS` is the derivative of an elementary function (logs and the
  root sums over `C`), and on Hyp's route `A` has an elementary integral over `C(x)`
  (`hasElementaryIntegral_odd_iff`); the direct case is ADR 0008's meaning.
- **K6** follows from the definition.
- **K7** (R2).
  - Start from G5's model (`exists_origRealization`).
  - Build an exp/log structure with `ofFamilies` (ADR 0008 S1), from these pairs:
    - each log step other than `log a`: (generator, argument);
    - each exp step: (argument, generator);
    - the root: `(gen_{log a}/n, y)`.
  - The independence hypotheses come from the stored tower's regularity (`w_indep`'s
    argument).
  - `Defined` holds: every `exp` argument lies in `A`, every `log` argument in `P`.
- **K7-sub** (R2, v2). As K7, from J5's model (ADR 0010's `exists_subRealization`) with the
  inverted step 0's pair: `(q₀X, θ₀)` (an exp pair) for `exp`, `(θ₀, X)` (a log pair) for `log`.
- **K8** is K5 in K7's or K7-sub's model, as `ran_no_flip`, with K5′ for the `integral` side.
- **K7-hyp** (non-vacuity on Hyp's route, about 500 lines, needs a log extension of Hyp's model)
  is a recorded follow-up (lead's answer 3).

**Update (ADR 0030, signed off 2026-11-14; built on branch `adr30-build`):** K7-hyp (non-vacuity on route `hyp`; K8's no-flip on every route: `routed_no_flip_of_check`) is discharged
**per accepted input**. For every `e` with `modelCheck e c = true`, the E2E hypotheses hold over
every algebraically closed `C` (`Risch.NonVac.modelCheck_sound`). Measured through the Lean checker
(ADR 0030 §4.9): route `hyp` 483/483, HypB 76/76, HypK 45/45, G0K 122/122, Sq 774/774. The
route-level form (every input the route answers) stays open: `e4`, a routed `hypB` input with no
model certificate (ADR 0030, Appendix B, F7).

**Update (ADR 0030 amendment F7, signed off 2026-11-15):** the route-level form of K7-hyp is
proved. Every verdict of route `hyp` comes with an accepted model certificate
(`Risch.NonVac.routed_check_of_hyp`, S7a), so K8's no-flip holds on every input route `hyp`
answers. `e4` is accepted (by the `rootOf` witness).

## Rule 9c table

| stage / checker | input | witness or problem data | source |
|---|---|---|---|
| `toXY` | `e` | problem data | the user |
| | route, `n`, `a`, `q₀`, `src` | **computed from `e`** | `toXY` (F1–F3) |
| `routable` | `integrateExpr e`'s report kind | computed from `e` | ADR 0008 (D5's kind is computed) |
| `checkParam`, `checkParamS` | `n`, `a` | problem data, computed | `toXY` |
| | `coord` | problem data **from the producer**, tied by `checkParam` (`coord(X(t), Y(t)) = t`) | producer (untrusted), as in ADR 0009 (review R2: a front-end choice the cited questions depend on, accepted) |
| | `c.X`, `c.Y` | **witness**, unique among passing ones (G8, J8) | producer |
| `checkSrc`, `checkSrcS` | `src` | computed | `toXY` |
| | `m`, `T`, `f` (stored) | problem data **from the producer**, **checked against the computed source** (every step and the integrand, by value) | producer |
| `checkSrcH`, `checkCurve`, … | `P = a`, `src = p.src.f` | computed | `toXY` |
| | `A`, `B` | from the producer, checked against `toH src` | producer |
| | Hyp's certificate | witness | producer |
| `risch` (through G0/G0.Sub) | `T`, `gOf`/`gOfS` | as ADRs 0009/0010: `T` checked against the source; the integrand computed | — |
| `unknown`'s cited questions | `PLDQ T` | computed by `risch` from the stored problem | as G3b, J3b |
| route choice | `g0`, `sub k`; G0 → Hyp | computed from `e`; the fallback to Hyp depends on G0's refusal (the producer's `none`) | completeness only: K5 holds for every producer |

- **No problem data is supplied without a check against data computed from `e`.** The stored
  tower is the producer's, as in ADRs 0009/0010, and the signed-off source checks tie it to
  `toXY`'s source. Before this ADR, the source itself was the front end's too.
- **`q₀` is computed** (the gcd). In ADR 0010 it was a front-end choice (`θ₀ = eˣ` or
  `e^{x/2}` both honest). Here it is fixed.

## Corpus impact

Measured with the prototype `toxy_proto.py` (Appendix C) on `corpus/explog_expr_results.json`
(S6's run), compared with `corpus/g0q_results.json` and `corpus/g0qsub_results.json`. Routed
answers need R3's producers. The numbers are what the routes reach, compared with what the
entry points answered before.

| report | `toXY` route | entries | G0 before | G0.Sub before |
|---|---|---|---|---|
| `rootOverLog` | `g0` | 26 | 22 integral, 2 notElementary, 2 refused | — |
| `rootOverLog` | `sub (exp q₀)` | 17 | — | 14 integral, 3 refused |
| `rootOverLog` | `sub log` | 10 | — | 10 integral |
| `rootOverLog` | `none`: `x` outside `θ₀` in the radicand | 16 | refused | refused |
| `rootOverLog` | `none`: two radicands | 6 | refused | refused |
| `rootOverLog` | `none`: radicand not in `ℚ(x)`/`ℚ(θ₀)` | 2 | refused | refused |
| `expPair` (excluded) | `sub (exp 1)` | 1 (R-exp-1223) | — | integral |
| `expPair` (accepted) | `sub (exp 1)`, `n = 1` | 2 (R-exp-1183/1184) | not run | not run |

- **Every entry answered before (49) is recognized.** None of the 24 unrecognized entries was
  answered by either entry point. The review reproduced the routes with the Lean `toXY`
  (`d/Corp.lean`): no disagreement with the prototype on the 80.
- **48 of the 49** have the earlier tower as the routed tower's lower levels. **R-exp-1192**,
  `√(9 − e^{2x})·e^{6x}`, does not: `toXY` takes `q₀ = gcd(2, 6) = 2` (`θ₀ = e^{2x}`,
  `a = 9 − u`, `f = y·g0³`), where ADR 0010's front end used `q = 1`, `a = 9 − θ²`. R3's
  producer computes a new certificate; the answer is expected to stay `integral` (review L-2).
- **Expected answers after R3:** at most 49 + 2.
- **Rule 14, recorded in advance:**
  - **R-exp-1183/1184:** ADR 0008's `report expPair` stays. The routed answer is `integral`
    (path test for 1183: `sub integral`), which is the v1 expectation again (ADR 0008,
    "Rule 14": `integral → report expPair`).
  - **The 49 excluded entries:** `report → integral/notElementary`, routed.
  - No `integral ↔ notElementary` flip is possible against ADR 0008's own answers: routing
    happens only on reports.
- **Risks R3 measures:**
  - the extra top log step (decision 3) on the 24 G0 entries: same answers, timings;
  - a second log in the radicand's argument family (`√x·log(x²)`: `log x²` and `log x` make an
    irregular tower); none of the 49 has this shape (prototype, and the review's Lean run).
    With v2 such a run gives ADR 0008's report back (decision 4).
- **Hyp:** no exp/log corpus entry is on Hyp's route: none has `n = 2`, a polynomial radicand
  of degree at least 3, and no other step. Hyp's corpus (Rubi algebraic, 483 answers through
  `hyp_frontend.py`) would reach Hyp through the parser's sugar (`√P` → `exp(½·log P)`). R3
  can measure it (optional: question 4).

## What changes for users

- A new entry point, `routeExpr` (a `route` mode of `expcorpus`). `integrateExpr` is
  unchanged.
- The routed answer is about the expression the user wrote (after the sugar), in ADR 0008's
  meaning, with the sugar's obligations (`a > 0`) as the domain.
- **A routed `integral` states the printed antiderivative** (v2, decision 7): `e`'s value is the
  certificate's `v′ + Σ cᵢ·logDeriv Gᵢ + root sums`, read in `x` and `y` (on Hyp's route,
  `A + ((h + b)·y)′`), not only that some elementary integral exists.
- The radicals front ends become producers. They read `toXY`'s problem (JSON) and write
  `coord`, the stored tower and integrand, and the certificate. Rules 1–3 and their SymPy
  cross-check are no longer what ties the source to the user's input: `toXY` (trusted) does.
- The old entry points (`rischG0With` etc. with SymPy front ends) remain for `XYExpr` inputs.
  Retiring them is a later decision.

## Stages, timeboxes, stop triggers

**R1 — `toXY` and K1.**
- **Contents:** `Risch/Route/XY.lean` with F1–F3 (Appendix A text, verbatim), K1, and the
  tests (Appendix B's `toXY` part).
- **Size:** 500–900 lines.
- **Cap:** 3 days.
- **Dependency:** none on F3. R1 can start after sign-off (lead, 2026-11-10).
- **Stop and report:**
  - K1 is false as stated (a counterexample);
  - K1 needs a hypothesis beyond `Defined`;
  - F1–F3 need any change.

**R2 — the bridges and the routed statements.**
- **Contents:** `Risch/Route/Bridge.lean`, `Run.lean`, `Model.lean` with F4–F6, K2–K7, K7-sub
  and K8 (lead's answer 3), and the routing tests.
- **Dependency:** F3's sign-off (decision 7; lead, 2026-11-10: R2 waits for it). F6's `integral`
  clauses then quantify over F3's predicate, with Appendix D's lemmas.
- **Size:** 1,300–2,250 lines (draft v1's 900–1,800, plus about 300 for K7-sub, 60 for K8, and
  about 40–90 for H-1's identity: `certRHS`, the scaled S14′ step, K5′).
- **Cap:** 7 days (draft v1's 6, plus 1 for K7-sub); K3 alone 2 days.
- **Stop and report:**
  - the strengthened `integral` meaning (H-1) needs more than K2/K3's realization (review);
  - F3 is signed off in a form whose identity differs from `certRHS`;
  - a bridge needs a hypothesis that is not E2E's;
  - G0.Sub's inverted step does not embed as sketched (K3);
  - K4's transport needs more than the one log step;
  - K7's independence does not follow from the stored tower's regularity.

**R3 — runner, producers, corpus.**
- **Contents:**
  - an `expcorpus route` mode;
  - the three producers reading `toXY`'s JSON (from `g0q_frontend.py`, `g0q_sub_frontend.py`,
    `hyp_frontend.py`; untrusted, Python);
  - a corpus runner over S6's corpus (all 297 entries, under the gate lock);
  - Hyp's Rubi algebraic corpus through the sugar and the router, if cheap (lead's answer 4:
    within half a day of R3's cap); otherwise a recorded follow-up;
  - README and lemma map.
- **Size:** 300–700 lines plus about 400 Python.
- **Cap:** 2 days.
- **Stop and report:**
  - any routed `integral ↔ notElementary` against ADR 0009/0010's earlier answer or a v1
    expectation;
  - any of the 49 losing its answer (a loss, not a flip);
  - any of the 49 answered as `invalidTower` by the routed entry point (review; with v2 the run
    gives the report, so this shows up as a loss as well);
  - R-exp-1192 not answered `integral` with its new certificate (`q₀ = 2`; review L-2);
  - a radicals entry point's own run over 60 s, on a routed run (one where a producer gave a
    stored part). Lead, 2026-11-10, narrowed twice: first from every run of `routeExpr` to
    routed runs (R-exp-1142, whose producers all refuse, takes 67 s in ADR 0008's own
    `integrateExpr` under `#eval`), then to the entry point's own run, timed apart from
    `routeExpr`. On the three routed runs over 60 s (R-exp-1054, 1234, 1239) the entry point
    took at most 22 s; the rest is ADR 0008's `integrateExpr` under `#eval`, accepted under T2b
    (R3 build log);
  - any non-routed answer changing.

**Merges.** One milestone per stage. Code goes through `gate_merge.sh` after `preflight.sh`,
and each new test's peak memory is measured. Rule 14 records go in this ADR. CLAUDE.md rule
12's list gains R3's runner (docs-only).

**Estimate:** 2,100–3,850 Lean lines plus about 400 Python; 12 days of caps (draft v1:
1,700–3,400 and 11, before K7-sub, K8 and H-1's identity were included).

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

Above. No problem data is supplied unchecked. The computed problem is `toXY`'s. The producers'
stored parts are checked against it by the signed-off source checks.

### 2. Degenerate settings (machine-checked; Appendix B)

| setting | result | backed by |
|---|---|---|
| two radicands; two spellings of one radicand | `none` (conservative) | `#guard`s |
| `x` and `θ₀` mixed in a radicand; a non-linear `exp` or a log other than `log x` in it; a linear exponential and `log x` together | `none` | `#guard`s |
| no radical and fewer than two linear exponentials; `exp(2·log x)` alone; `x` | `none` | `#guard`s |
| `exp(0·x)` | not a linear exponential | `#guard` |
| **an inverse of zero in the radicand** | `none` (`toLvl0`'s zero check; mutant `invZero` killed) | `#guard` |
| a zero radicand (`log 0`) | computed, but ADR 0008 reports `undefined`: not routed | `#guard`s |
| a constant radicand (√2) | computed, but ADR 0008 reports `logConst`: not routed | `#guard`s |
| **a repeated factor** (`√(x·x)`, reducible) | `rootOverLog`, routed; `X = t, Y = t` fails `degX X = n`; no certificate exists (G1b); the report | `#guard`s |
| **zero witnesses**: G0's `⟨0, 0⟩`, G0.Sub's `⟨0, 0⟩`, Hyp's all-zero certificate | rejected; the report | `#guard`s |
| an empty stored part, zero stored integrand, nonzero source | source mismatch; the report | `#guard` |
| the stored tower without the radicand's log (a v1 tower) | source mismatch; the report | `#guard` |
| stored steps in the other order (route `sub`) | source mismatch; the report | `#guard` |
| a forged parametrization (`Y = −t`) | rejected; the report | `#guard` |
| a stored integrand that is not the source (`x^{3/2}` with √x's; Hyp's `B = 1`) | rejected; the report | `#guard`s |
| `n = 3` with a Hyp producer | Hyp not tried | `#guard`; mutant `hypAnyN` is rejected by the **type checker** (`Routed.hyp` carries `hn : p.n = 2`), not by a guard |
| **an irregular stored tower with both checks passing** (v2, L-1): √x·log(x²)·log x (route `g0`), √(eˣ + 1)·log(eˣ + 1)·log((eˣ + 1)²) (route `sub`) | the signed-off run answers `invalidTower`; the routed run gives the report (mutants `noInvalidG0`, `noInvalidSub`) | `#guard`s |
| a forged G0 certificate with an honest Hyp one | G0 refuses, Hyp answers | `#guard` |
| `n = 1` (`expPair`, `y = θ₀`) | honest, `integral` | `#guard` |
| **outside the call-site shape:** `e` recognized by `toXY` but answered by ADR 0008 (`eˣ + e^{2x}`, `ran`) with a passing producer | not routed (mutant `routeAll` killed). K1 is stated for **every** `e`, not only reports | `#guard`s |
| characteristic `p`; zero derivation | not applicable: `Lvl 0` is over ℚ; K1 assumes `CharZero L`, K2–K5 get it from `C`; `X′ = 1` | — |
| **degenerate certificates for the identity** (v2): `v` constant (`D v = 0`), a log with `D G = 0` | then S1/S3 would not change `certRHS`; the controls below check `D v ≠ 0`, `D G ≠ 0` on their inputs | `#guard`s |

### 2b. Statement-level controls (v2, review H-1)

Each control is a run that skips a check. It must make **v2's K5 false** on a corpus-shaped
input, while v1's K5 stayed true (the review). Through a realization `ρ` (injective, with
`ρ(D a) = ρ(w)·(ρ a)′`), v2's identity `e = certRHS ρ ic` is the checked equation read in `L`.
So a forgery whose equation fails in the stored level, and changes `certRHS`, makes v2's K5 false
in every model. The `K(t)` side is machine-checked (Appendix B, "statement-level controls").

| control | input | machine-checked (`K(t)` side) | v2's K5 |
|---|---|---|---|
| **S1** `risch`'s `integral` without `checkTowerIntegral` (here `v ↦ 2v`) | √(eˣ + 1); R-exp-1183; √x | the forgery fails the equation; `D v ≠ 0` | false: `certRHS` changes by `(ρ v)′ ≠ 0` |
| **S2** `checkSrcS` skipped | √(eˣ + 1) with the stored part honest for (eˣ + 1)^{3/2} (stored `t³`) | `checkParamS` passes, `checkSrcS` fails; `risch` answers `integral` on it; the same stored part answers `sub integral` on (eˣ + 1)^{3/2} | false: `certRHS = ρ(t³) = y³ ≠ y` |
| **S3** a wrong log coefficient (`+ 1`) | √(eˣ + 1) (two logs) | the forgery fails the equation; `D G ≠ 0` | false: `certRHS` changes by `logDeriv(ρ G) ≠ 0` |
| **S4** `checkParam` without `degX X = n` | **√(x·x)** with `X = t, Y = t` (not 1183 or √(eˣ + 1): see below) | every other clause passes, `degX` fails; the source check passes and `risch` answers `integral` on it, so the run without `degX` answers `g0 integral` (`v = t²/2` up to a constant; the re-review's probe, now a guard) | false in the model below (`y = −x`); true when `y = x` |

- **Each control's falsity uses a model of K5's hypotheses:** K7 (route `g0`), K7-sub (route
  `sub`), or the explicit model for S4 below. Without one, K5 would be vacuously true under every
  mutant (the re-review, L-2). So K7-sub carries the controls on route `sub`.
- **S4 cannot fire on R-exp-1183 or √(eˣ + 1)** (the review of v1 asked for those; the
  re-review confirms the argument, L-1).
  - Suppose `yⁿ − a` is irreducible over `ℚ(x)`, `Yⁿ = a(X)` and `coord(X, Y) = t`.
  - Then `X` is not constant: otherwise `Y` is constant (`Yⁿ ∈ ℚ`), and `evalCoord` gives a
    constant, not `t`.
  - So `x ↦ X`, `y ↦ Y` is a field embedding `ℚ(x, y) → ℚ(t)`: the denominators of `a` and of
    `coord` are nonzero at a transcendental `X`. And `t` is in its image.
  - Hence `ℚ(t) = ℚ(X, Y)` and `[ℚ(t) : ℚ(X)] = n`.
  - `degX` is the larger of the numerator and denominator degrees of the **reduced** fraction
    (`Frac` is `{f : RatFn // f.IsReduced}`, `Risch/Tower/Frac.lean`), which is
    `[ℚ(t) : ℚ(X)]`.
  - So the clause can fail only on a reducible radicand (G1b). The degenerate `X = const` case
    fails the coordinate clause first.
  - The control uses the existing degenerate input √(x·x). No lemma is needed for sign-off; R2
    may state one if it is cheap.
- **S4's model** (the re-review, L-1(b)). It is not a K7 model, because K7 assumes
  `checkParam = true`, which S4's input fails.
  - The field: `L = C(x, ℓ)`, with `ℓ` transcendental, `x′ = 1` and `ℓ′ = 2/x`. Its constants
    are `C`.
  - The exp/log structure: `A = ℤ·(ℓ/2)`, `E(kℓ/2) = (−x)^k`, `P = {(−x)^k}`,
    `Lg((−x)^k) = kℓ/2`.
  - The ExpLog laws hold (`Risch/Build/Expr.lean`). For `deriv_E`: `((−x)^k)′ = (k/x)·(−x)^k`.
  - `hdef` holds: `x·x ∈ P` and `½·Lg(x·x) = ℓ/2 ∈ A`, so `e = −x`.
  - `hgen` holds: the subterm values give `x` and `ℓ`.
  - A realization with source value `e` has `y = −x`. `coord = [0, 1]` gives `ρ(t) = y = −x`,
    and such a realization exists.
  - For every such `R`, `certRHS = (ρ v)′ = ((−x)²/2)′ = x ≠ −x = e`. So the S4 mutant makes K5
    false.
  - In a model with `Lg x` and `Lg(x²) = 2·Lg x`, `y = x`, and the claim is true.
- **v1's K5 on the same inputs** is true for every one of the four (the review's H-1). So none
  of the four is excluded by v1's statements, and S1–S3 are by v2's.

### 3. Honest-input controls (every `none`, refusal or fallback)

- **`toXY = none`:** each clause has an honest input that passes:
  - one radicand: √x;
  - a `sub` radicand without `x`: √(eˣ + 1);
  - `log x` as `θ₀`: √(log x);
  - the `expPair` route: R-exp-1183, `eˣ + e^{2x}`.
- **Fallback to the report:** the honest producers answer:
  - √x: `g0 integral`;
  - √(eˣ + 1): `sub integral`;
  - `1/√(x³ + 1)`: `hyp notElementary`; `x²/√(x³ + 1)`: `hyp integral`;
  - R-exp-1183: `sub integral`.
- **`routable = false`:** `x` and `eˣ + e^{2x}` (`ran`), `log 2` (`logConst`), `log 0`
  (`undefined`). Each is a non-report or a non-routing report, and the routing reports
  (`rootOverLog`, `expPair`) route.

### 4. No unstated signatures

- Every new stage has a stated lemma:
  - `toXY`: K1;
  - the bridges: K2, K3, K4 (K4a);
  - the run: K5, K5′, K6;
  - non-vacuity: K7, K7-sub;
  - no-flip: K8.
- The producers are untrusted, and K5 holds for every producer.
- The helper "a `risch` answer other than `invalidTower` or `unknown` is on a regular tower" is
  a proof step, not a statement for sign-off, with an existing analogue
  (`isRegularTower_of_risch_unknown`).

### 5. Path coverage

| exit | statement | end-to-end test (Appendix B) |
|---|---|---|
| `direct` (not routable) | K5 (`integrateExpr_sound`), K6b | `x`, `eˣ + e^{2x}` |
| `direct` (no `toXY`, or every route refused) | K5, K6b | the `none` inputs; producer `none`; the forgeries |
| `g0 … integral` | K5 via K2 | √x with a hand certificate (`x = t²`) |
| `g0 … notElementary` | K5 via K2 | **none in the tests.** The corpus has 2 entries (R3). Stand-in |
| `g0 … invalidTower` (v2: the report) | K6 (`routeExpr_g0`), K5 (`.direct`) | √x·log(x²)·log x: the run answers `invalidTower`, the routed answer is `direct report` |
| `g0 … unknown` | K5 | **no end-to-end input** (as in ADR 0009). R3 records any |
| `sub … integral` | K5 via K3 | √(eˣ + 1); R-exp-1183 (`n = 1`) |
| `sub … invalidTower` (v2: the report) | K6 (`routeExpr_sub`), K5 (`.direct`) | √(eˣ + 1)·log(eˣ + 1)·log((eˣ + 1)²) |
| `sub … notElementary`, `unknown` | K5 | none in the tests; ADR 0010's path tests cover the run |
| `hyp … notElementary` | K5 via K4 | `1/√(x³ + 1)` |
| `hyp … integral` | K5 via K4, K4a | `x²/√(x³ + 1)` (HypPath's certificate) |

### 6. Stand-ins

- The routing tests hand-supply the producers' parts and certificates. R3 replaces them with
  the producers, and re-runs Appendix B's routes with the producers' output.
- `g0 notElementary` has no path test in the draft. R2 adds one from a corpus entry's
  certificate (2 entries reach it in the corpus).

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| `toXY` reads a subterm as the wrong power of `y` or `θ₀` (`c` vs `n·c`; `q` vs `q/q₀`) | an answer about another integrand | `toXY_sound` |
| `n` or `q₀` wrong (not the lcm, not the gcd) | `y` or `θ₀` not in the exp/log structure's `A`/`P`; a radical that is not `e`'s | `toXY_sound` |
| the radicand's value misread (inverse of zero; `x` in a `sub` radicand) | `yⁿ = a` false in the model | `toXY_sound`, `g0_bridge`, `sub_bridge` |
| **the radicand's `log a` left out of the problem** | the realization is not generated by the problem (`L` too big); the bridge's `gen` fails | `toXY_sound`, `g0_bridge`, `sub_bridge` |
| a step's argument or the integrand translated wrongly; generator indices shifted (`θ₀ = gen 0`) | the source is not `e` | `toXY_sound`, `g0_bridge`, `sub_bridge` |
| the stored tower or integrand is not the computed source (S2) | an answer about another problem | `routeExpr_sound` (v2: the identity reads the stored integrand's certificate through a realization whose source is e), `g0_bridge`, `sub_bridge`, `routeExpr_g0`, `routeExpr_sub` |
| the producer supplies problem data that is not checked (rule 9c) | a chosen sub-problem | `routeExpr_g0`, `routeExpr_sub`, `routeExpr_hyp`, `routeExpr_sound` |
| **a routed `integral` whose meaning holds whatever was checked** (v1's reading; review H-1) | a certificate, a log coefficient or a source check that no statement depends on (S1–S3) | `routeExpr_sound` (v2's identity), `rischHyp_integral_deriv`, `routeExpr_integral` |
| the routed answer is about the radicals meaning (any root), not `e`'s | an overclaim off the positive branch | `routeExpr_sound`, `g0_bridge` |
| Hyp's answer about `K = C(x, y)` read in `L = K(log a)` | `notElementary` in `K` but not in `L`; or `integral` without an antiderivative in `L` | `hyp_bridge`, `rischHyp_integral_deriv` |
| a refusal read as a claim, or the report lost on refusal | an overclaim; a lost claim | `routeExpr_sound`, `routeExpr_direct` |
| a non-routable answer routed; ADR 0008's answer altered | a changed signed-off answer | `routeExpr_direct`, `routeExpr_sound` |
| an irregular stored tower | no realization; vacuous claims; a routed `invalidTower` replacing the report (review L-1) | `routeExpr_g0`, `routeExpr_sub` (v2: never invalidTower; the report instead), `g0_bridge`, `sub_bridge` (their regularity hypothesis) |
| E2E's hypotheses unsatisfiable for routed `e` | every routed statement vacuous | `routed_model_g0`, `routed_model_sub` |
| two producers give `integral` and `notElementary` | contradictory answers | `routed_no_flip` |

**Not excluded by a lemma** (residual risk):
- non-vacuity on Hyp's route (K7-hyp: a recorded follow-up, lead's answer 3);
- the producers' completeness (untrusted: refusals);
- the corpus runner's classification (untrusted; selftest controls in R3).

`check_failure_sites.py` output: Appendix C.

## Questions for the lead

1. **Numbering:** 0014, as here (0013 is the stage 2b-1 draft), or a renumbering?
2. **Decision 3** (the radicand's log as a source step on routes `g0`/`sub`; a transport for
   Hyp only): accept?
3. **Non-vacuity:** K7 on route `g0` only (proposed)? Or also K7-sub (about 300 lines) and
   K7-hyp (about 500, which needs a log extension of Hyp's model)? And K8 (no-flip, about 60
   lines given K7): include?
4. **R3's scope:** also run Hyp's Rubi algebraic corpus through the parser's sugar and the
   router (measures Hyp's route; about half a day)?
5. **Decision 5** (`expPair` through `toXY`'s linear-exponential clause): include, as
   recommended?

## Questions for the re-review (v2), with the re-review's answers

1. **S4's control** is on √(x·x), not on R-exp-1183 or √(eˣ + 1) (checklist 2b: it cannot fire
   on an irreducible radicand), and v2's K5 is false there only in models whose `y` is `−x`. Is
   that enough, or should `degX` be backed differently (for example a stated lemma that
   `coord` and `rad` imply `degX` on irreducible radicands, leaving the clause for G1b)?
   **Answer:** the argument and the control are right; no lemma is needed for sign-off. The
   mutated run's `integral` answer and the model are now recorded (checklist 2b).
2. **The two quantifiers** in F6 (`∃ R` with `e`'s value, and the identity for every such `R`):
   is this the reading F3 should take too, so that R2's reuse is literal?
   **Answer:** no. F3 keeps the per-realization form; ADR 0014 keeps both quantifiers and
   quantifies over F3's predicate (decision 7, "R2's form").

## Lead's answers (2026-11-10)

In the lead's words: "Answers: (1) keep 0014; (2) decision 3 accepted, subject to review;
(3) non-vacuity for G0 and G0.Sub, Hyp's later; include no-flip; (4) Hyp's Rubi corpus through
the router in R3 if cheap, otherwise a recorded follow-up; (5) include expPair. Record these;
the review is starting."

What this changes:

1. **Numbering:** this ADR stays 0014.
2. **Decision 3** is accepted, subject to the review.
3. **Non-vacuity:**
   - K7 (route `g0`) and **K7-sub** (route `sub`) are in scope for R2.
   - K7-hyp is deferred: a recorded follow-up, after a log extension of Hyp's model.
   - **K8 (no-flip) is included**; it is no longer optional.
   - K7-sub has no Lean text in draft v1 (Appendix A). The draft is not changed while the
     review runs, so the reviewer sees a fixed text. K7-sub's statement comes as an amendment
     with the review's resolutions, for sign-off before R2 starts. Its intended shape is K7's
     for route `sub`: a checked G0.Sub certificate on the routed input and a regular stored
     tower make E2E's hypotheses satisfiable, with `e` defined.
   - Stage R2's size and cap were updated to 1,260–2,160 lines and 7 days at the time of these
     answers. Draft v2 made them 1,300–2,250 lines (H-1's identity), with the cap unchanged
     (the stages section).
4. **R3:** Hyp's Rubi algebraic corpus goes through the sugar and the router if it fits in
   about half a day of R3's 2-day cap. Otherwise it becomes a recorded follow-up in this ADR,
   with the reason.
5. **Decision 5** (`expPair`) is included.

## Sign-off record (lead, 2026-11-10)

In the lead's words: "ADR 0014 re-review: copy ~/scratch/review-adr14v2/REPORT.md verbatim into
notes/reviews/ with resolutions and the provenance check. Then: L-1 (add the guard showing the S4
mutant's run answers integral; record the reviewer's explicit model and the degX argument in
checklist 2b), L-2 (one sentence: each control's falsity uses a model of K5's hypotheses: K7,
K7-sub, or the S4 model), N-1 (cite F3 on main, 88eb056, and the amendment draft by branch and
commit), N-2 (fix the R2 figure), N-3 (fix the comment). For R2: quantify over F3's predicate as
the reviewer proposes, and adopt d/Link.lean's three lemmas with attribution. If no statement
changed beyond that, record ADR 0014 as signed off, merge it (docs-only, under the lock), and
start R1 (toXY and K1) through gate_merge.sh. R2 waits for F3's sign-off."

- **What changed after the re-review**, all as directed:
  - one guard (S4's run answers `integral`);
  - checklist 2b's text (the `degX` argument, S4's model, the sentence on models);
  - citations (N-1);
  - the R2 figure in "Lead's answers" (N-2);
  - a code comment and a docstring line in the draft (N-3);
  - decision 7's R2 form;
  - Appendix D.
- **No definition or statement changed.** Appendix A differs from the re-reviewed text only in
  the comment at `routeExpr`'s `g0` branch and the matching line in the file's docstring (`diff`
  in Appendix C).
- **Signed off:** definitions F1–F6 and statements K1–K8 (with K4a, K5′, K7-sub), as in
  Appendix A. F6's `integral` clauses are to be read in R2 through F3's predicate (decision 7),
  once F3 is signed off.
- **Build order:**
  - R1 (`toXY`, K1) now, through `gate_merge.sh` after `preflight.sh`;
  - R2 after F3's sign-off;
  - R3 after R2.

## Build log

### R1 (`toXY`, K1), 2026-11-10, branch `r1-toxy`

- **Done:** F1–F3 (`toXY`) and K1 (`toXY_sound`), proved, no `sorry`.
  - `#print axioms Risch.Route.toXY_sound`: `[propext, Classical.choice, Quot.sound]`.
- **Verbatim:** F1–F3 and K1's statement are the signed-off text (Appendix A), compared by
  script.
- **Files** (one deviation from the stage's plan of a single `Risch/Route/XY.lean`, so that K1's
  lemmas can import F1–F3):
  - `Risch/Route/XY.lean` (203 lines): F1–F3 and `RouteKind.uVal`, verbatim.
  - `Risch/Route/XYLemmas.lean` (748 lines):
    - `tr_eval` (the translation preserves values);
    - `E_zsmul`, `ratSub`, `expSub`;
    - the Bézout facts `inv_den_mem`, `inv_lcm_mem`;
    - the `radicand` fold `radicand_spec`;
    - the `ratGcd` fold (`eq_num_mul_ratGcd`, `ratGcd_mem`, `ratGcd_pos`);
    - `toLvl0_eval`;
    - subterm transitivity and visibility (`visible_or_inside`).
  - `Risch/Route/XYSound.lean` (739 lines):
    - `assemble_spec` (the step laws and the integrand from a successful `assemble`);
    - the atoms per route (`radAtoms_eval`, `expAtoms_eval`);
    - the two generation clauses (`subterm_mem_closure`, `k1_of_assemble`);
    - K1.
  - `Test/RouteXY.lean`: Appendix B's `toXY` part and the `toXY` guards of its routing tests,
    41 guards. 2.1 s, peak 3.3 GB.
- **Size: 1,690 lines, over the 500–900 estimate.** About half is per-constructor case analysis
  (eight `Expr` constructors in each of `tr_eval`, `toLvl0_eval`, subterm transitivity,
  `visible_sub` and `visible_or_inside`). The two folds' Bézout invariants are about 300. None
  of the stop triggers fired: K1 holds as stated, under `Defined` alone, with F1–F3 unchanged.
  Done well inside the 3-day cap.
- **How the proof goes**, as sketched:
  - `y := E(Lg(a)/n)`, where `Lg(a)/n ∈ A` comes from `radicand_spec` with the subgroup
    `{r | r·Lg a ∈ A}`;
  - `θ₀ := E(q₀X)` or `Lg X`;
  - the step nodes' values, then `0`.
  - Generation, one way: every `exp`/`log` subterm is an atom or a step node (visibility, and
    the per-route atom insides).
  - Generation, the other way: `y` and `θ₀` lie in the subgroup `{r | E(r·b) ∈ F}`, so no
    explicit Bézout combination is needed.
- **Checks:**
  - `lake build` green (3,119 jobs, after merging `main` at `e41fe36`);
  - `scripts/ci_local/preflight.sh` passed;
  - the gate: `scripts/ci_local/gate_merge.sh r1-toxy` (record in `notes/ci-runs/`).

### R2 (the bridges and the routed statements), 2026-11-10, branch `r2-route`

- **Done:** F4–F6 and every R2 statement, all proved with no `sorry`:
  - K2, K3, K4 (the bridges);
  - K4a;
  - K5 and K5′;
  - K6 (four body equations);
  - K7 and K7-sub;
  - K8.

  `#print axioms` on each of the 13 gives `[propext, Classical.choice, Quot.sound]`.
- **Verbatim:** F4–F5 and every statement are the signed-off text (Appendix A), compared by
  script.
- **F6 follows decision 7's R2 form.** The `integral` clauses quantify over F3's merged predicates
  (`G0Result.Holds`, `SubResult.Holds`, `HypResult.Holds`, merge `431f687`); `certRHS` is dropped.
- **Appendix D's link lemmas** are adopted with attribution, in their F3 form (`g0_forall_of_F3`,
  `sub_forall_of_F3`, now `rischG0_sound`/`rischSub_sound`). `certRHS_eq_certVal` has no
  counterpart, since `certRHS` is not defined.
- **K4's proof does not use its curve-check hypothesis** (`hc`). The hypothesis stays, as signed
  off; the linter is silenced there.
- **Files** (`Risch/Route/`, 4,299 lines):

  | file | lines | contents |
  |---|---|---|
  | `Run.lean` | 190 | F4–F6 |
  | `Equations.lean` | 117 | K6, K4a, link lemmas |
  | `Order.lean` | 699 | (W): step `i`'s argument mentions only generators `< i` (`toXY_mentions`) |
  | `Bridge.lean` | 372 | K2 |
  | `BridgeSub.lean` | 498 | K3 |
  | `BridgeHyp.lean` | 306 | K4; elementary towers compose (`anyConstants_of_tower`) |
  | `Sound.lean` | 182 | K5, K5′ |
  | `Model.lean` | 624 | K7 |
  | `ModelSub.lean` | 1,241 | K7-sub: radical routes (`model_sub_core`), exp-pair route (`model_sub_pair`) |
  | `NoFlip.lean` | 67 | K8 |

  - **Tests** (Appendix B's routing part, unchanged): `Test/RouteRun.lean` (87 guards; 39.9 s,
    peak 3.4 GB) and `Test/RouteRunSlow.lean` (the route-`sub` irregular-tower case, 3 guards;
    104.6 s, peak 3.4 GB).
- **Size: 4,299 lines.**
  - The ADR's estimate was 1,300–2,250; the re-estimate after day 1 was 2,800–4,100.
  - The excess is (W) (about 700 lines, not in the sketch) and K7-sub (1,241 lines). K7-sub
    covers three sub-routes (exp, log, exp-pair), with the inverted step 0 as the families' first
    pair.
  - Done on 2026-11-10, well within the 7-day cap; K3 took a few hours of its 2-day sub-cap.
- **Stop triggers:** none fired.
  - The strengthened `integral` meaning needed nothing beyond K2/K3's realization.
  - F3's signed-off identity is F6's.
  - No bridge needed a hypothesis that is not E2E's.
  - G0.Sub's inverted step embedded as sketched.
  - K4 needed only the one-step transport, generalized to "`L` is an elementary tower over `K`".
  - K7's independence followed from the stored tower's regularity (`w_indep`, with rational
    coefficients for the root pair).
- **The slow test in the timing-sensitive tier** (the re-review's answer 6; the lead's sign-off,
  2026-11-10: "add the slow route-sub test file to run_tests.py's TIMED list (one entry, no other
  change)"):
  - `scripts/run_tests.py`'s `TIMED` gains `"Test/RouteRunSlow.lean": 300` (measured 105 s), and
    nothing else changes.
  - `scripts/test_run_tests.py` passed. Its `missing_entries` check covers every `TIMED` name, so
    no new case was added.
- **Checks:**
  - `lake build` green (3,129 jobs);
  - `scripts/ci_local/preflight.sh` passed;
  - `scripts/test_run_tests.py` passed;
  - the gate: `scripts/ci_local/gate_merge.sh r2-route` (record in `notes/ci-runs/`).

### R3 (runner, producers, corpus), 2026-11-10, branch `r3-corpus`

**Contents.**
- `expcorpus xy` (`Scripts/ExpCorpus.lean`): `integrateExpr`'s outcome and, on a routable
  report, `toXY`'s problem as JSON (route, `n`, radicand, source steps, integrand) and `e` as Lean
  text.
- `scripts/route_producers.py` (untrusted): the stored part and certificate for routes `g0`,
  `sub` and Hyp, from that problem, reusing `g0q_frontend.py`, `g0q_sub_frontend.py` and
  `hyp_frontend.py`. For `n = 1` (`expPair`) it uses the trivial parametrization of the ADR's path
  test (`t = y`, `X = Y = t`).
- `scripts/run_route_corpus.py` (under the gate lock; CLAUDE.md rule 12 lists it): per routable
  entry, a generated Lean file evaluates `routeExpr pr e` and, timed apart, the radicals entry
  point's own answer; every R3 stop trigger; `--selftest` (forged rows and inputs, honest
  controls); `--hyp`; `--write-tests`, `--time-tests`.
- **`logS`.** The first run lost 33 routed runs at the runner's 6 GB limit: elaborating the
  stored towers' `by decide +kernel` proofs for the extra top log step (decision 3) ran over
  200000 heartbeats and 8.9 GB (R-exp-1047). The generated files write a log step as
  `logS u`, which decides `u = 0` when the file runs, as ADR 0008's checker does. Its zero
  branch (`log 1`) changes the stored part; `Test/RouteLogS.lean` shows it is refused
  (`sourceMismatch`) and the run gives the report, with an honest control and three negative
  controls (lead, 2026-11-10). R-exp-1047 then peaks at 3.4 GB.
- **Statement checks** (lead, 2026-11-10): `Test/Adr14Statements.lean` (K1–K8, K4 without
  `hc`) and `Test/Adr8Statements.lean` (31 ADR 0008 statements; ADR 0008 had none), each copy
  closed by the library theorem with `type_of%` and `#same_binders`; negative controls
  `scripts/test_adr14_statements.py`, `scripts/test_adr8_statements.py` (6 perturbations each,
  all rejected; 2 honest controls each, accepted), run by `scripts/fullsuite.sh` (signed off);
  lemma-map rows RISCH-128, RISCH-129 (renumbered at the merges with main, where RISCH-125–127 had been taken). **Drift found: one.** `rischHyp_integral_deriv` (K4a) had
  its binders in the order `C, L` in the library, where the signed-off text has `L, C`; fixed in
  the library (`Risch/Route/Equations.lean`, 5e88c4e). Every other copy matched; the remaining
  fixes were in the extraction only (universe pins, proof style, a `:=` inside `letI`).
- **K4 without `hc`** (signed off 2026-11-10): `hyp_bridge` drops the unused curve-check
  hypothesis; its caller and the statement check updated.

**The corpus through the router** (`corpus/ROUTE_RESULTS.md`; final run exit 0, selftest all
`ok`). 297 entries; 56 routable with a `toXY` problem, 24 routable with `toXY = none`.

| ADR 0008's answer | routed answer | entries |
|---|---|---|
| `report rootOverLog` | `g0 integral` | 22 |
| `report rootOverLog` | `g0 notElementary` | 2 |
| `report rootOverLog` | `sub integral` | 25 |
| `report expPair` | `sub integral` | 3 |
| `report rootOverLog` | `direct report` | 4 |

- **Stop triggers: none fired.** All 49 keep their earlier answers; none is answered
  `invalidTower` by its entry point; R-exp-1192 is `sub integral` with its new certificate
  (`q₀ = 2`); no flip; no non-routed answer changed (below).
- **Rule 14 (recorded):** the 49 excluded entries, `report → integral/notElementary` as recorded
  in advance; R-exp-1183/1184, `report expPair → sub integral` (the v1 expectation again).
  **R-exp-1096** (`e^{4x}/√(e^{8x} + 16)`) is a **new `integral`** (lead, 2026-11-10: a refusal
  becoming an answer, not a flip). `toXY` takes `q₀ = gcd(4, 8) = 4`, so the radicand is
  `u² + 16` (genus 0), where ADR 0010's front end took `q = 1` and a degree-8 radicand (genus
  > 0, refused). The antiderivative is `¼·asinh(e^{4x}/4)`. It also resolves ADR 0010's F1 on
  the routed path. The ADR's "at most 49 + 2" becomes 49 + 3.
- **R-exp-1234 and R-exp-1239** (`2^√x/√x`, `10^√x/√x`): G0 answers `invalidTower` (`log 2`,
  `log 10` in the tower), and the run gives the report (L-1). Neither is among the 49.
- **Timing, the 60 s trigger** (narrowed by the lead to the entry point's own run): the slowest
  entry point takes 23.5 s. `routeExpr` takes over 60 s on four entries; the rest is ADR 0008's
  `integrateExpr` under `#eval`, accepted under T2b:

| entry | `routeExpr` | entry point | `integrateExpr` compiled |
|---|---|---|---|
| R-exp-1054 (one of the 49) | 70.2 s | 3.1 s | 10.5 s |
| R-exp-1234 | 67.7 s | 22.2 s (`invalidTower`) | 7.1 s |
| R-exp-1239 | 68.7 s | 22.5 s (`invalidTower`) | 7.1 s |
| R-exp-1142 (no producer: the conic has no rational point) | 66.8 s | — | 10.4 s |

- **Recorded, not triggers:** S-issue23948 is borderline: it answers `integral` (its expected
  answer) at 294.0 s against the 300 s limit, where S6 timed out (timeout → `integral`, not a
  flip). R-exp-1142 is not routed (no producer); its time is ADR 0008's interpreted cost.
- **Memory:** every routed run peaks at at most 4,115 MB (the import is about 3.4 GB).

**Tests.** `Test/RouteCorpus01`–`10.lean`: the 56 routed entries, one `#guard` on
`tagR (routeExpr pr e)` each, packed by measured time (lead: about 12 files, each well under
120 s, no BUDGET entries; there is no default limit, see the follow-up). Each alone under the
lock (`--time-tests`, `lake env lean`): 01 71.4 s, 02 68.5 s, 03 68.0 s, 04 68.3 s (one entry
each: R-exp-1054, 1239, 1234, 1142), 05 54.9 s, 06 56.2 s, 07 56.3 s, 08 56.0 s, 09 55.9 s,
10 33.1 s; peaks 4,106–4,123 MB, under the 6,144 MB cap. Negative controls on `RouteCorpus10`
(R-exp-345's expectation flipped to `notElementary`; its certificate's `X` off by 1/3): both make
the file fail at that guard. `Test/RouteLogS.lean`: 7 s, 3.4 GB.

**Proposals decided (lead, 2026-11-10):** all 56 entries in `Test/`, no compiled routed check,
no new gate step (the 49 are checked on every merge through `run_tests.py`).

**Hyp's corpus through the router** (lead's answer 4; `corpus/ROUTE_HYP_RESULTS.md`, run with
`--hyp --jobs 4`, exit 0). Hyp's 483 definite stage-2a answers (`corpus/hyp_results.json`), each
integrand written with ADR 0008's sugar (`√P` is `exp(½·log P)`): `integrateExpr` reports
`rootOverLog`, `toXY` takes route `g0` with `n = 2`, G0's producer refuses (genus > 0), and Hyp's
answers. **All 483 are reproduced: 73 `hyp integral`, 410 `hyp notElementary`; no flip, no
loss.** Each run takes at most 2.7 s wall (entry point at most 0.09 s), peak 4,116 MB. Not made
into `Test/` files: Hyp's own corpus tests (`Test/HypCorpus1`–`5.lean`) already guard these
answers on the same inputs, and the routed path adds `toXY` and the sugar, which
`Test/RouteCorpus*` and `Test/RouteXY.lean` cover. The ADR's "no exp/log corpus entry is on Hyp's
route" still holds for S6's corpus.

**Lemma map:** R3 adds no declarations to `Risch/`; the new rows are the statement checks'
(RISCH-128, RISCH-129).

**Follow-ups (not in R3):**
- **`run_tests.py` has no default per-file time limit** (lead, 2026-11-10). A file without a
  BUDGET or TIMED entry runs under `NO_LIMIT` (`run_one`: `secs or NO_LIMIT`), so only an outer
  timeout stops a hung file. To propose for the lead's sign-off later (trust base): a default,
  e.g. 300 s, for files without a BUDGET entry, after checking which outer timeout the gate relies
  on today (`scripts/ci_local.sh` and its steps).

## Appendix A: the Lean draft v2 (`~/scratch/adr14/v2/Draft.lean`, verbatim, as signed off)

```lean
import Risch.Build.EndToEnd
import Risch.Build.Parse
import Risch.G0.Answer
import Risch.G0.Exists
import Risch.G0.Sub.Answer
import Risch.G0.Sub.Exists
import Risch.Hyp.Sound

/-!
# ADR 0014 draft: one expression language, reports routed to the radicals entry points

**Draft for sign-off; the statements are `sorry`.** This file stays on branch
`adr14-expr-route` (scratch, `~/scratch/adr14/Draft.lean`) until R1–R2 prove them.

ADR 0008's `Expr` (D1) is the one source language. ADR 0009–0011's `XYExpr`, `Source` and the
inputs `G0Input`, `SubInput`, `HypInput` stay as signed off and become internal: `toXY` (F1–F3)
computes the problem `(route, n, a, src)` **from `e`** (rule 9c); an untrusted producer supplies
only the stored tower and integrand and the certificate, which the signed-off checks tie to the
computed source (`checkSrc`, `checkSrcS`, `checkSrcH`). `routeExpr` (F4–F5) runs
`integrateExpr` and, on a `rootOverLog` or `expPair` report, the radicals entry point; refusals
fall back to the report. `Routed.Holds` (F6) states every routed answer about `e.eval S X` in
ADR 0008's meaning, under `integrateExpr_sound`'s hypotheses (K5).

Recognition is syntactic and deliberately narrow:
* a **radical node** is `exp(c · log a)` (what the parser's sugar writes for `aᶜ`, `√a`); the
  nodes with `c ∉ ℤ` fix the radicand `a` (one radicand; several are `none`) and `n`, the lcm of
  their denominators; every `exp(c · log a)` with that `a` reads `y^{n·c}`;
* **route `g0`:** `a` has no `exp`/`log` (`a ∈ ℚ(x)`); also Hyp's route when `n = 2`;
* **route `sub (exp q₀)`:** every `exp`/`log` in `a` is a **linear exponential** `exp(q·x)`
  (`exp x` is `q = 1`) and `a` has no other `x`; `q₀` is the positive rational gcd of **all** the
  linear exponentials' `q` in `e`, and each reads `θ₀^{q/q₀}`, `θ₀ = gen 0` with source step
  `exp(q₀·x)`. With no radical, `e` with at least two different linear exponentials takes this
  route with `n = 1`, `a = u` (`y = θ₀`; the `expPair` reports);
* **route `sub log`:** the only `exp`/`log` in `a` is `log x` (`= θ₀ = gen 0`);
* the **steps** are the other `exp`/`log` subterms visible outside the atoms, in `e.subterms`
  order, then the radicand's `log a` if it is not visible (it is a step: ADR 0008's meaning puts
  `log a`'s value in `L`; K1).

**Draft v2** (answering the review of v1, `notes/reviews/2026-11-10-adr14.md`):
* H-1: a routed `integral` means the **certificate's identity read through the realization**
  (`certRHS`; Hyp: the antiderivative `(h + b)·y` of K4a), for every realization whose source
  integrand is `e`'s value, and that one exists. `HasElementaryIntegral` is the corollary K5′.
* L-1: a routed `invalidTower` gives ADR 0008's report back (on route `g0` without trying Hyp;
  K6 says so).
* M-1: K7-sub (route `sub`); K8 covers both routes K7 and K7-sub cover.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

/-! ## F1: atoms -/

/-- **F1.** A radical node `exp(c · log a)`. -/
def radNode? : Expr → Option (ℚ × Expr)
  | .exp (.mul (.rat c) (.log a)) => some (c, a)
  | _ => none

/-- **F1.** A linear exponential `exp x` or `exp(q · x)`, `q ≠ 0`. -/
def linExp? : Expr → Option ℚ
  | .exp .x => some 1
  | .exp (.mul (.rat q) .x) => if q = 0 then none else some q
  | _ => none

/-- `exp` or `log`. -/
def isExpLog : Expr → Bool
  | .exp _ | .log _ => true
  | _ => false

/-- **F1.** The radicand and `n`: the radical nodes with `c ∉ ℤ` must share one radicand;
`n` is the lcm of their denominators. `some none`: no such node; `none`: two radicands. -/
def radicand (e : Expr) : Option (Option (Expr × ℕ)) :=
  e.subterms.foldl (fun acc s => do
    let cur ← acc
    match radNode? s with
    | some (c, a) =>
      if c.den = 1 then pure cur else
      match cur with
      | none => pure (some (a, c.den))
      | some (a', N) => if a = a' then pure (some (a', Nat.lcm N c.den)) else none
    | none => pure cur) (some none)

/-- The positive rational gcd of a list (`0` for the empty list): gcd of numerators over lcm of
denominators. -/
def ratGcd (qs : List ℚ) : ℚ :=
  ((qs.foldl (fun g q => Nat.gcd g q.num.natAbs) 0 : ℕ) : ℚ) /
    ((qs.foldl (fun l q => Nat.lcm l q.den) 1 : ℕ) : ℚ)

/-- `v^k` for an integer `k`. -/
def zpowXY (v : XYExpr) (k : ℤ) : XYExpr :=
  if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)

/-- **F1.** The atoms' table lookup, then the structure. An `exp`/`log` node that is not an atom
has no translation. -/
def tr (env : List (Expr × XYExpr)) (e : Expr) : Option XYExpr :=
  match env.lookup e with
  | some v => some v
  | none =>
    match e with
    | .x => some .x
    | .rat q => some (.rat q)
    | .add a b => do pure (.add (← tr env a) (← tr env b))
    | .mul a b => do pure (.mul (← tr env a) (← tr env b))
    | .neg a => do pure (.neg (← tr env a))
    | .inv a => do pure (.inv (← tr env a))
    | .zpow a k => do pure (zpowXY (← tr env a) k)
    | .exp _ | .log _ => none

/-- The subterms visible outside the atoms (an atom is listed, its inside is not). -/
def visible (isAtom : Expr → Bool) : Expr → List Expr
  | e@(.x) | e@(.rat _) => [e]
  | e@(.add a b) | e@(.mul a b) =>
      if isAtom e then [e] else e :: (visible isAtom a ++ visible isAtom b)
  | e@(.neg a) | e@(.inv a) | e@(.zpow a _) | e@(.exp a) | e@(.log a) =>
      if isAtom e then [e] else e :: visible isAtom a

/-! ## F2: the radicand as a rational function -/

/-- **F2.** An `exp`/`log`-free expression as an element of `ℚ(·)`, reading `x` as `xv` (or
rejecting `x`, `xv = none`) and the atoms by `atom`. `none` on an inverse of zero. -/
def toLvl0 (xv : Option (Lvl 0)) (atom : Expr → Option (Lvl 0)) : Expr → Option (Lvl 0)
  | e@(.x) => (atom e).orElse fun _ => xv
  | e@(.rat q) => (atom e).orElse fun _ => some (q : Lvl 0)
  | e@(.add a b) => (atom e).orElse fun _ => do pure ((← toLvl0 xv atom a) + (← toLvl0 xv atom b))
  | e@(.mul a b) => (atom e).orElse fun _ => do pure ((← toLvl0 xv atom a) * (← toLvl0 xv atom b))
  | e@(.neg a) => (atom e).orElse fun _ => do pure (-(← toLvl0 xv atom a))
  | e@(.inv a) => (atom e).orElse fun _ => do
      let v ← toLvl0 xv atom a
      if v = 0 then none else pure v⁻¹
  | e@(.zpow a k) => (atom e).orElse fun _ => do
      let v ← toLvl0 xv atom a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | e@(.exp _) | e@(.log _) => atom e

/-! ## F3: the problem -/

/-- **F3.** The route. -/
inductive RouteKind where
  | g0
  | sub (k : SubKind)
  deriving DecidableEq, Repr

/-- **F3.** The problem `toXY` computes from `e`: the route, `yⁿ = a` (`a ∈ ℚ(x)` for `g0`,
`a ∈ ℚ(u)`, `u` read as `θ₀`, for `sub`), and the source. Problem data only (rule 9c). -/
structure XYProblem where
  kind : RouteKind
  n : ℕ
  a : Lvl 0
  src : Source

/-- The atoms for the radical (`exp(c·log a) ↦ y^{n·c}`). -/
def radAtoms (e a : Expr) (n : ℕ) : List (Expr × XYExpr) :=
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, a') => if a' = a then some (s, zpowXY .y (c * n).num) else none
    | none => none

/-- The atoms for `θ₀ = exp(q₀·x)` (`exp(q·x) ↦ θ₀^{q/q₀}`). -/
def expAtoms (e : Expr) (q₀ : ℚ) : List (Expr × XYExpr) :=
  e.subterms.filterMap fun s => (linExp? s).map fun q => (s, zpowXY (.gen 0) (q / q₀).num)

/-- The steps: the visible non-atom `exp`/`log` subterms in `e.subterms` order, then `extra`
(the radicand's `log a`) if it is not among them. -/
def stepNodes (e : Expr) (atoms : List (Expr × XYExpr)) (extra : Option Expr) : List Expr :=
  let isAtom := fun s => (atoms.lookup s).isSome
  let vis := visible isAtom e
  let ss := e.subterms.filter fun s => isExpLog s && !isAtom s && vis.contains s
  match extra with
  | some l => if ss.contains l then ss else ss ++ [l]
  | none => ss

/-- A step node's source step, its argument translated. -/
def srcStep (env : List (Expr × XYExpr)) : Expr → Option SrcStep
  | .exp b => do pure ⟨.exp, ← tr env b⟩
  | .log b => do pure ⟨.log, ← tr env b⟩
  | _ => none

/-- Assemble the problem from the atoms (`θ₀`'s step first for `sub`). -/
def assemble (e : Expr) (kind : RouteKind) (n : ℕ) (a : Lvl 0) (atoms : List (Expr × XYExpr))
    (θ₀ : Option SrcStep) (extra : Option Expr) : Option XYProblem := do
  let nodes := stepNodes e atoms extra
  let off := if θ₀.isSome then 1 else 0
  let env := atoms ++ nodes.zipIdx.map fun p => (p.1, XYExpr.gen (p.2 + off))
  let steps ← nodes.mapM (srcStep env)
  let f ← tr env e
  pure ⟨kind, n, a, ⟨θ₀.toList ++ steps, f⟩⟩

/-- **F3. `toXY`**: the routed problem of `e`, or `none`. -/
def toXY (e : Expr) : Option XYProblem := do
  let lins := e.subterms.filterMap linExp?
  let q₀ := ratGcd lins
  match ← radicand e with
  | none =>
    -- no radical: the exp-pair route, `n = 1`, `y = θ₀`
    if (lins.eraseDups.length < 2) then none else
    assemble e (.sub (.exp q₀)) 1 (Lvl.x 0) (expAtoms e q₀)
      (some ⟨.exp, .mul (.rat q₀) .x⟩) none
  | some (a, n) =>
    let rad := radAtoms e a n
    let inner := a.subterms.filter isExpLog
    if inner.isEmpty then
      -- `a ∈ ℚ(x)`
      let av ← toLvl0 (some (Lvl.x 0)) (fun _ => none) a
      assemble e .g0 n av rad none (some (.log a))
    else if inner.all (fun s => (linExp? s).isSome) then
      -- `a ∈ ℚ(θ₀)`, `θ₀ = exp(q₀·x)`; no other `x` in `a`
      let ex := expAtoms e q₀
      let av ← toLvl0 none (fun s => (linExp? s).map fun q => (Lvl.x 0) ^ (q / q₀).num) a
      assemble e (.sub (.exp q₀)) n av (rad ++ ex) (some ⟨.exp, .mul (.rat q₀) .x⟩)
        (some (.log a))
    else if inner = [.log .x] then
      -- `a ∈ ℚ(θ₀)`, `θ₀ = log x`
      let av ← toLvl0 none (fun s => if s = .log .x then some (Lvl.x 0) else none) a
      assemble e (.sub .log) n av (rad ++ [(.log .x, .gen 0)]) (some ⟨.log, .x⟩) (some (.log a))
    else none

/-! ## F4: the stored parts (from untrusted producers) and the inputs -/

/-- **F4.** What a G0 or G0.Sub producer adds: the coordinate and the stored tower and integrand
(problem data **checked against the computed source** by `checkSrc`/`checkSrcS`). -/
structure G0Stored where
  coord : List (Lvl 0)
  m : ℕ
  T : Tower m
  f : Lvl m

/-- **F4.** What a Hyp producer adds: the stored integrand `A + B·y` (checked by `checkSrcH`). -/
structure HypStored where
  A : Lvl 0
  B : Lvl 0

/-- **F4.** The inputs: the computed problem with the stored part. -/
def XYProblem.toG0 (p : XYProblem) (s : G0Stored) : G0Input :=
  ⟨p.n, p.a, s.coord, p.src, s.m, s.T, s.f⟩

def XYProblem.toSub (p : XYProblem) (k : SubKind) (s : G0Stored) : SubInput :=
  ⟨p.n, p.a, s.coord, k, p.src, s.m, s.T, s.f⟩

def XYProblem.toHyp (p : XYProblem) (s : HypStored) : HypInput :=
  ⟨p.a, p.src.f, s.A, s.B⟩

/-- **F4.** The producers (untrusted): for a computed problem, a stored part and a
certificate, or nothing. -/
structure Producers where
  g0 : XYProblem → Option (G0Stored × ParamCert)
  sub : XYProblem → Option (G0Stored × ParamCert)
  hyp : XYProblem → Option (HypStored × HypCert)

/-! ## F5: the routed answer and the run -/

/-- **F5.** The routed answer: ADR 0008's, or a radicals entry point's on the problem `toXY`
computed from `e` (`hp`), with the route `toXY` chose (`hk`). -/
inductive Routed (e : Expr) where
  | direct (r : ExprResult e)
  | g0 (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored)
      (r : G0Result (p.toG0 s))
  | sub (p : XYProblem) (k : SubKind) (hp : toXY e = some p) (hk : p.kind = .sub k)
      (s : G0Stored) (r : SubResult (p.toSub k s))
  | hyp (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (r : HypResult (p.toHyp s))

/-- **F5.** Is the answer a report that routes (`rootOverLog`, `expPair`)? -/
def routable {e : Expr} : ExprResult e → Bool
  | .report _ o _ => o.kind == .rootOverLog || o.kind == .expPair
  | _ => false

/-- **F5 (v2).** Is a routed answer `invalidTower`? (For K6: never returned; L-1.) -/
def g0Invalid {inp : G0Input} : G0Result inp → Bool
  | .answer _ _ _ (.invalidTower _) => true
  | _ => false

def subInvalid {inp : SubInput} : SubResult inp → Bool
  | .answer _ _ _ (.invalidTower _) => true
  | _ => false

/-- **F5. The run.** `integrateExpr`; on a routable report with `toXY e = some p`: route `g0`
runs G0 (then, on a G0 refusal with `n = 2`, Hyp), route `sub k` runs G0.Sub. A refusal of the
routed entry point gives the report back; **so does a routed `invalidTower` (v2, L-1).** -/
def routeExpr (pr : Producers) (e : Expr) : Routed e :=
  let r := integrateExpr e
  if routable r then
    match hp : toXY e with
    | none => .direct r
    | some p =>
      match hk : p.kind with
      | .g0 =>
        let viaHyp : Routed e :=
          if hn : p.n = 2 then
            match pr.hyp p with
            | some (s, c) =>
              match rischHyp (fun _ => some c) (p.toHyp s) with
              | .refused _ => .direct r
              | h => .hyp p hp hk hn s h
            | none => .direct r
          else .direct r
        match pr.g0 p with
        | some (s, c) =>
          match rischG0With (fun _ => some c) (p.toG0 s) with
          | .refused _ => viaHyp
          | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1: the report, without trying Hyp
          | a => .g0 p hp hk s a
        | none => viaHyp
      | .sub k =>
        match pr.sub p with
        | some (s, c) =>
          match rischSubWith (fun _ => some c) (p.toSub k s) with
          | .refused _ => .direct r
          | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1
          | a => .sub p k hp hk s a
        | none => .direct r
  else .direct r

/-! ## F6: meaning -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **F6 (v2, H-1).** The right-hand side of a tower integral certificate read through `ψ`:
`(ψ v)′ + Σ cᵢ·logDeriv(ψ Gᵢ) + Σ_{R(α) = 0} α·logDeriv(S(α)^ψ)`, with `L`'s derivation. It is
the right-hand side of S14′ (`checkTowerIntegral_sound_gen`); through a realization `ρ` (where
`ρ(D a) = ρ(w)·(ρ a)′`) the checked equation `f·w = D v + …` becomes `f = certRHS`. -/
noncomputable def certRHS (C : Type u) [Field C] [CharZero C] [Algebra C L] {m : ℕ}
    {T : Tower m} {g : Lvl m} (ψ : Lvl m →+* L) (ic : TowerIntegralCert T g) : L :=
  open Classical in
  (ψ ic.v)′ + (ic.logs.map fun cu => ((cu.1 : ℚ) : L) * Differential.logDeriv (ψ cu.2)).sum +
    (ic.roots.map fun rs =>
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))).sum

/-- **F6 (v2, H-1).** Hyp's `integral`, read through every realization in a `D`-stable
`K ⊆ L` whose source integrand is `e`'s value (and one exists): `e = A + ((h + b)·y)′`, the
certificate's antiderivative of the odd part (K4a); the even part `A ∈ ℚ(x)` is rational. -/
def hypReads (C : Type u) [Field C] [Algebra C L] (inp : HypInput) (c : HypCert) (b : Lvl 0)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v →
      v = ((R.ev inp.A + ((R.ev c.h + R.ev b) * R.y)′ : K) : L)

/-- **F6 (v2).** What a routed answer means in `S` at `X`: as ADR 0008's D8, **about
`e.eval S X`**. `integral` (H-1): there is a realization of the routed input in `L` whose source
integrand is `e`'s value, and through **every** such realization `e`'s value is the
certificate's right-hand side; `HasElementaryIntegral` is the corollary K5′. A routed
`invalidTower` is never returned (L-1, K6); its case is kept with v1's meaning. -/
def Routed.Holds {e : Expr} (C : Type u) [Field C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed e → Prop
  | .direct r => r.Holds S X
  | .g0 p _ _ s r =>
    match r with
    | .answer _ _ _ (.integral ic _) =>
        (∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X) ∧
        ∀ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X →
          e.eval S X = certRHS C R.ρ ic
    | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower (p.toG0 s).T
    | .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .sub p k _ _ s r =>
    match r with
    | .answer _ _ _ (.integral ic _) =>
        (∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X) ∧
        ∀ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X →
          e.eval S X = certRHS C R.ρ ic
    | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower (p.toSub k s).T
    | .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hyp p _ _ _ s r =>
    match r with
    | .integral c _ _ =>
        match c.lin with
        | .sol b => hypReads C (p.toHyp s) c b (e.eval S X)
        | .incons _ => False   -- unreachable: `integral` carries `c.lin = .sol b`
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True

/-- **F6.** The verdict, for the no-flip statement: `some true` integral, `some false` not
elementary, `none` otherwise. -/
def Routed.verdict {e : Expr} : Routed e → Option Bool
  | .direct (.ran _ _ _ (.integral _ _)) => some true
  | .direct (.ran _ _ _ .notElementary) => some false
  | .g0 _ _ _ _ (.answer _ _ _ (.integral _ _)) => some true
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => some false
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral _ _)) => some true
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => some false
  | .hyp _ _ _ _ _ (.integral ..) => some true
  | .hyp _ _ _ _ _ (.notElementary ..) => some false
  | _ => none

end Meaning

/-! ## Statements for sign-off (`sorry`: R1–R2 prove them) -/

section Statements

variable {L : Type u} [Field L] [Differential L]

/-- The value of `θ₀` (route `sub`) or `x` (route `g0`): what `u` (`Lvl.x 0`) is read as in the
radicand. -/
def RouteKind.uVal (X : L) (θ : ℕ → L) : RouteKind → L
  | .g0 => X
  | .sub _ => θ 0

/-- **K1 (the meaning lemma of `toXY`).** In every exp/log structure in which `e` is defined
there are `y` and generator values `θ` with: `yⁿ = a` (read at `x` or `θ₀`), `y ≠ 0`; each
source step's law, in `x`, `y` and the earlier generators, with its argument nonzero (log) or its
value nonzero (exp); the source integrand's value is `e`'s; and every subterm's value, `y` and
the generators lie in the field generated by `X`, `y` and the generators, resp. by `X` and the
subterms' values. -/
theorem toXY_sound [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  sorry

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **K2 (the G0 bridge).** With both of ADR 0009's checks on the routed input and a regular
stored tower, E2E's hypotheses give a realization of the routed problem in `L` itself whose
source integrand is `e`'s value. -/
theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X := by
  sorry

/-- **K3 (the G0.Sub bridge).** As K2, for ADR 0010's checks and realizations. -/
theorem sub_bridge {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X := by
  sorry

/-- **K4a (v2, H-1: Hyp's integral answer names its antiderivative).** A new statement about
ADR 0011's run, which is unchanged: for an `integral` answer with `c.lin = .sol b`, in **every**
realization the source integrand is `A + ((h + b)·y)′` (H8's proof derives it: `hBy`). -/
theorem rischHyp_integral_deriv (prod : HypInput → Option HypCert) (inp : HypInput)
    {c : HypCert} {h} {hb} (hr : rischHyp prod inp = .integral c h hb) {b : Lvl 0}
    (hcb : c.lin = .sol b) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev b) * R.y)′ := by
  sorry

/-- **K4 (the Hyp bridge).** With Hyp's curve check on the routed input (`n = 2`), E2E's
hypotheses give a `D`-stable `K = C(x, y) ⊆ L`, a realization of the routed problem in `K`
whose source integrand is `e`'s value, and the transport of non-elementarity from `K` to `L`
(`L = K(log a)`, one log step over `K`). -/
theorem hyp_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) {c : HypCert} (hc : checkCurve (p.toHyp s) c = true)
    (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  sorry

/-- **K5 (the routed end-to-end statement).** Under `integrateExpr_sound`'s hypotheses, for
**every** producer, the routed answer holds. -/
theorem routeExpr_sound (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr pr e).Holds C S X := by
  sorry

/-- **K5′ (v2, the corollary).** Under K5's hypotheses, a routed `integral` (any route, or ADR
0008's own) gives an elementary integral of `e`'s value: v1's meaning. -/
theorem routeExpr_integral (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr pr e).verdict = some true) :
    HasElementaryIntegral L (e.eval S X) := by
  sorry

end Statements

/-- **K6 (body equations; rule 9c).** A routed answer comes from a routable report of
`integrateExpr e`, on the problem `toXY` computed from `e`, with the producer's stored part and
certificate passed unchanged to the signed-off run, and (v2, L-1) never `invalidTower`. (One
statement per route.) -/
theorem routeExpr_g0 (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (r : G0Result (p.toG0 s))
    (h : routeExpr pr e = .g0 p hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.g0 p = some (s, c) ∧ r = rischG0With (fun _ => some c) (p.toG0 s)) ∧
      g0Invalid r = false := by
  sorry

theorem routeExpr_sub (pr : Producers) (e : Expr) (p : XYProblem) (k : SubKind)
    (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (r : SubResult (p.toSub k s))
    (h : routeExpr pr e = .sub p k hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.sub p = some (s, c) ∧ r = rischSubWith (fun _ => some c) (p.toSub k s)) ∧
      subInvalid r = false := by
  sorry

theorem routeExpr_hyp (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (r : HypResult (p.toHyp s))
    (h : routeExpr pr e = .hyp p hp hk hn s r) :
    routable (integrateExpr e) = true ∧
      ∃ c, pr.hyp p = some (s, c) ∧ r = rischHyp (fun _ => some c) (p.toHyp s) := by
  sorry

/-- **K6b.** Otherwise the answer is ADR 0008's, unchanged. -/
theorem routeExpr_direct (pr : Producers) (e : Expr) (r : ExprResult e)
    (h : routeExpr pr e = .direct r) : r = integrateExpr e := by
  sorry

/-- **K7 (non-vacuity, route `g0`).** For a checked G0 certificate on the routed input and a
regular stored tower, E2E's hypotheses are satisfiable with `e` defined. -/
theorem routed_model_g0 {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  sorry

/-- **K7-sub (v2, M-1: non-vacuity, route `sub`).** As K7, for ADR 0010's checks. -/
theorem routed_model_sub {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  sorry

/-- **K8 (v2: no flip; included, on the routes K7 and K7-sub cover).** If a checked G0
certificate (K7's condition) or a checked G0.Sub certificate (K7-sub's) exists for `e`'s routed
input, no two producers' routed answers for `e` are `integral` and `notElementary`. -/
theorem routed_no_flip {e : Expr}
    (hmod : (∃ (p : XYProblem) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .g0 ∧ checkParam (p.toG0 s) c = true ∧ checkSrc (p.toG0 s) c = true ∧
        IsRegularTower s.T) ∨
      (∃ (p : XYProblem) (k : SubKind) (s : G0Stored) (c : ParamCert), toXY e = some p ∧
        p.kind = .sub k ∧ checkParamS (p.toSub k s) c = true ∧
        checkSrcS (p.toSub k s) c = true ∧ IsRegularTower s.T))
    (pr₁ pr₂ : Producers)
    (h₁ : (routeExpr pr₁ e).verdict = some true) (h₂ : (routeExpr pr₂ e).verdict = some false) :
    False := by
  sorry

end Risch.Route
```

## Appendix B: the tests v2 (`~/scratch/adr14/v2/Tests.lean`, verbatim, as signed off)

```lean

/-! ## Tests (ADR 0014 draft; appended to the draft as `DraftTests.lean`) -/

namespace Risch.Route.Tests

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.Route

def sx : XYExpr → String
  | .x => "x" | .y => "y" | .gen i => s!"g{i}" | .rat q => s!"{q}"
  | .add a b => s!"({sx a} + {sx b})" | .neg a => s!"-{sx a}"
  | .mul a b => s!"{sx a}*{sx b}" | .inv a => s!"1/({sx a})" | .pow a k => s!"{sx a}^{k}"

def sk : RouteKind → String
  | .g0 => "g0" | .sub (.exp q) => s!"sub exp {q}" | .sub .log => "sub log"

def sst (s : SrcStep) : String := (match s.kind with | .log => "log " | .exp => "exp ") ++ sx s.arg

/-- The problem, printed: route, `n`, steps, integrand (the radicand is compared separately). -/
def sp : Option XYProblem → String
  | none => "none"
  | some p => s!"{sk p.kind} n={p.n} steps={p.src.steps.map sst} f={sx p.src.f}"

def ra (e : Expr) : Option (Lvl 0) := (toXY e).map (·.a)

abbrev u : Lvl 0 := Lvl.x 0
abbrev xE : Expr := .x
def q (r : ℚ) : Expr := .rat r
def rt (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))   -- aᶜ, as the sugar writes it
def lx (q₀ : ℚ) : Expr := .exp (.mul (.rat q₀) .x)                   -- exp(q₀·x)
instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩

/-! ### Route g0 (`a ∈ ℚ(x)`) -/

-- √x: one step, `log x` (the radicand's log), last
#guard sp (toXY (rt (1/2) xE)) == "g0 n=2 steps=[log x] f=y^1"
#guard ra (rt (1/2) xE) == some u
-- x^{3/2}, x^{-1/2}
#guard sp (toXY (rt (3/2) xE)) == "g0 n=2 steps=[log x] f=y^3"
#guard sp (toXY (rt (-1/2) xE)) == "g0 n=2 steps=[log x] f=1/(y^1)"
-- √x·log x: `log x` visible, shared (one step)
#guard sp (toXY (rt (1/2) xE * .log xE)) == "g0 n=2 steps=[log x] f=y^1*g0"
-- R-exp-345 shape, exp(√(3x+5)): the radicand's log goes last
#guard sp (toXY (.exp (rt (1/2) (q 3 * xE + q 5)))) ==
  "g0 n=2 steps=[exp y^1, log (3*x + 5)] f=g0"
#guard ra (.exp (rt (1/2) (q 3 * xE + q 5))) == some (3 * u + 5)
-- several roots of one radicand: `n` is the lcm; an integer `c` with the same radicand is `y^{n·c}`
#guard sp (toXY (rt (1/2) xE * rt (1/3) xE)) == "g0 n=6 steps=[log x] f=y^3*y^2"
#guard sp (toXY (rt (1/2) xE * rt 2 xE)) == "g0 n=2 steps=[log x] f=y^1*y^4"
-- a cube root
#guard sp (toXY (rt (1/3) (xE * xE + q 1))) == "g0 n=3 steps=[log (x*x + 1)] f=y^1"

/-! ### Route sub (`a ∈ ℚ(θ₀)`) -/

-- √(eˣ + 1): θ₀ = exp(1·x) first
#guard sp (toXY (rt (1/2) (lx 1 + q 1))) == "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=y^1"
#guard ra (rt (1/2) (lx 1 + q 1)) == some (u + 1)
-- `exp x` is `q = 1`
#guard sp (toXY (rt (1/2) (.exp xE + q 1))) == "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=y^1"
-- R-exp-1223: e^{3x}/√(16e^{2x} + 25), q₀ = 1
#guard sp (toXY (lx 3 * rt (-1/2) (q 16 * lx 2 + q 25))) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (16*g0^2 + 25)] f=g0^3*1/(y^1)"
#guard ra (lx 3 * rt (-1/2) (q 16 * lx 2 + q 25)) == some (16 * u ^ 2 + 25)
-- q₀ the rational gcd: e^{x/3}·√(e^{x/2} + 1), θ₀ = e^{x/6}
#guard sp (toXY (lx (1/3) * rt (1/2) (lx (1/2) + q 1))) ==
  "sub exp 1/6 n=2 steps=[exp 1/6*x, log (g0^3 + 1)] f=g0^2*y^1"
-- a negative q: e^{−x}·√(eˣ + 1)
#guard sp (toXY (lx (-1) * rt (1/2) (lx 1 + q 1))) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1)] f=1/(g0^1)*y^1"
-- a later step is `gen (i + 1)` (θ₀ is `gen 0`): √(eˣ + 1)·log x (killing test: mutant `offZero`)
#guard sp (toXY (rt (1/2) (lx 1 + q 1) * .log xE)) ==
  "sub exp 1 n=2 steps=[exp 1*x, log x, log (g0^1 + 1)] f=y^1*g1"
-- θ₀ = log x: √(log x)
#guard sp (toXY (rt (1/2) (.log xE))) == "sub log n=2 steps=[log x, log g0] f=y^1"
#guard ra (rt (1/2) (.log xE)) == some u
-- the exp-pair route (no radical, n = 1, y = θ₀): R-exp-1183, e^{3x}/(e^{2x} + 1)
#guard sp (toXY (lx 3 * .inv (lx 2 + q 1))) == "sub exp 1 n=1 steps=[exp 1*x] f=g0^3*1/((g0^2 + 1))"
#guard ra (lx 3 * .inv (lx 2 + q 1)) == some u

/-! ### Degenerate inputs and negative controls: `none` -/

-- two radicands
#guard sp (toXY (rt (1/2) xE * rt (1/2) (xE + q 1))) == "none"
-- two syntactically different spellings of one radicand: two radicands (syntactic, conservative)
#guard sp (toXY (rt (1/2) (xE + q 1) * rt (1/2) (q 1 + xE))) == "none"
-- a radicand mixing x and θ₀
#guard sp (toXY (rt (1/2) (xE + lx 1))) == "none"
-- a radicand with a non-linear exponential, or a log other than log x
#guard sp (toXY (rt (1/2) (.exp (xE * xE) + q 1))) == "none"
#guard sp (toXY (rt (1/2) (.log (xE + q 1)))) == "none"
-- a radicand with both a linear exponential and log x
#guard sp (toXY (rt (1/2) (lx 1 + .log xE))) == "none"
-- no radical and fewer than two linear exponentials: nothing to route
#guard sp (toXY (lx 1 * .inv xE)) == "none"
#guard sp (toXY (lx 1 * lx 1)) == "none"
#guard sp (toXY (rt 2 xE)) == "none"
#guard sp (toXY xE) == "none"
-- an inverse of zero in the radicand: no radicand value
#guard sp (toXY (rt (1/2) (.inv (xE + .neg xE)))) == "none"
-- a zero radicand is computed (`log 0`: `e` is defined nowhere; G0's check then fails)
#guard ra (rt (1/2) (xE + .neg xE)) == some 0
-- `exp(0·x)` is not a linear exponential
#guard linExp? (lx 0) == none

/-! ### The report kinds that route -/

def kindOf (e : Expr) : String :=
  match integrateExpr e with
  | .ran .. => "ran"
  | .report _ o _ => match o.kind with
    | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .undefined => "undefined"
    | .logConst => "logConst" | .expConst => "expConst" | .logPair => "logPair"
  | .failed m => s!"failed {m}"

#guard kindOf (rt (1/2) xE) == "rootOverLog"
#guard routable (integrateExpr (rt (1/2) xE))
#guard kindOf (lx 3 * .inv (lx 2 + q 1)) == "expPair"
#guard routable (integrateExpr (lx 3 * .inv (lx 2 + q 1)))
#guard kindOf xE == "ran"
#guard !routable (integrateExpr xE)
-- `log 2` is a constant (`logConst`): not routed
#guard kindOf (.log (q 2)) == "logConst"
#guard !routable (integrateExpr (.log (q 2)))

/-! ### The run, end to end (hand producers: stand-ins for R3's front end) -/

def tagR {e : Expr} : Routed e → String
  | .direct (.ran ..) => "direct ran"
  | .direct (.report ..) => "direct report"
  | .direct (.failed _) => "direct failed"
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => "g0 integral"
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => "g0 notElementary"
  | .g0 _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "g0 invalidTower"
  | .g0 _ _ _ _ (.answer _ _ _ (.unknown _)) => "g0 unknown"
  | .g0 _ _ _ _ (.refused _) => "g0 refused"
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ..)) => "sub integral"
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => "sub notElementary"
  | .sub _ _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "sub invalidTower"
  | .sub _ _ _ _ _ (.answer _ _ _ (.unknown _)) => "sub unknown"
  | .sub _ _ _ _ _ (.refused _) => "sub refused"
  | .hyp _ _ _ _ _ (.integral ..) => "hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "hyp refused"

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩

-- no producer: the report comes back
#guard tagR (routeExpr none₃ (rt (1/2) xE)) == "direct report"
#guard tagR (routeExpr none₃ xE) == "direct ran"

/-! √x: `x = t²`, `y = t`, `t = y`; stored tower `log(t²)`, integrand `t`. -/
def sq : G0Stored := ⟨[0, 1], 1, Tower.base.snoc (.log (u ^ 2) (by decide +kernel)), from0 1 u⟩
def sqC : ParamCert := ⟨u ^ 2, u⟩
def prSq : Producers := ⟨fun _ => some (sq, sqC), fun _ => none, fun _ => none⟩
#guard tagR (routeExpr prSq (rt (1/2) xE)) == "g0 integral"
-- x^{3/2} with the same producer: the stored integrand is not `y³`, a source mismatch: the report
#guard tagR (routeExpr prSq (rt (3/2) xE)) == "direct report"
-- the stored step forgotten (a v1 tower without the radicand's log): a source mismatch
def sqNoLog : G0Stored := ⟨[0, 1], 0, Tower.base, u⟩
#guard tagR (routeExpr ⟨fun _ => some (sqNoLog, sqC), fun _ => none, fun _ => none⟩ (rt (1/2) xE))
  == "direct report"
-- a forged parametrization (`Y = −t`, `coord` unchanged): rejected, the report
#guard tagR (routeExpr ⟨fun _ => some (sq, ⟨u ^ 2, -u⟩), fun _ => none, fun _ => none⟩
  (rt (1/2) xE)) == "direct report"
-- the producer is never asked on a non-routable answer
#guard tagR (routeExpr prSq xE) == "direct ran"
-- … even when `toXY` recognizes `e` and the producer's certificate passes: eˣ + e^{2x} is ADR 0008's
-- (`ran`), never routed (killing test: mutant `routeAll`)
def epS2 : G0Stored := ⟨[0, 1], 1, Tower.base.snoc (.log u (by decide +kernel)), from0 1 (u + u ^ 2)⟩
#guard kindOf (lx 1 + lx 2) == "ran"
#guard sp (toXY (lx 1 + lx 2)) == "sub exp 1 n=1 steps=[exp 1*x] f=(g0^1 + g0^2)"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (epS2, ⟨u, u⟩), fun _ => none⟩ (lx 1 + lx 2))
  == "direct ran"

/-! `1/√(x³ + 1)` (genus 1): G0 has no certificate, Hyp answers. -/
def P3 : Lvl 0 := u ^ 3 + 1
def hypS : HypStored := ⟨0, P3⁻¹⟩
def hypC : HypCert := ⟨1, -(u / 3), 0, .incons [1]⟩
def prHyp : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (hypS, hypC)⟩
#guard kindOf (rt (-1/2) (xE * xE * xE + q 1)) == "rootOverLog"
#guard sp (toXY (rt (-1/2) (xE * xE * xE + q 1))) == "g0 n=2 steps=[log (x*x*x + 1)] f=1/(y^1)"
#guard tagR (routeExpr prHyp (rt (-1/2) (xE * xE * xE + q 1))) == "hyp notElementary"
-- Hyp is tried only after G0 refuses: a G0 producer that answers wins
-- (here a forged G0 certificate is refused, and Hyp answers)
#guard tagR (routeExpr ⟨fun _ => some (sq, sqC), fun _ => none, fun _ => some (hypS, hypC)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "hyp notElementary"
-- a stored integrand that is not the source (`B = 1`): Hyp's source check, the report
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, 1⟩, hypC)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "direct report"
-- `x²/√(x³ + 1)`: Hyp's `integral` (HypPath's certificate, `b = 2/3`)
#guard sp (toXY (.zpow xE 2 * rt (-1/2) (xE * xE * xE + q 1))) ==
  "g0 n=2 steps=[log (x*x*x + 1)] f=x^2*1/(y^1)"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, u ^ 2 * P3⁻¹⟩,
  ⟨1, -(u / 3), 0, .sol (2 / 3)⟩)⟩ (.zpow xE 2 * rt (-1/2) (xE * xE * xE + q 1))) == "hyp integral"
-- `n = 3`: Hyp is not tried
#guard tagR (routeExpr prHyp (rt (-1/3) (xE * xE * xE + q 1))) == "direct report"

/-! √(eˣ + 1): `θ₀ = t² − 1`, `y = t`; stored `log(t² − 1)` (x's inverted step), `log(t²)`. -/
def Xs : Lvl 0 := u ^ 2 - 1
def subS : G0Stored :=
  ⟨[0, 1], 2, (Tower.base.snoc (.log Xs (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 2)) (by decide +kernel)), from0 2 u⟩
def subC : ParamCert := ⟨Xs, u⟩
def prSub : Producers := ⟨fun _ => none, fun _ => some (subS, subC), fun _ => none⟩
#guard kindOf (rt (1/2) (lx 1 + q 1)) == "rootOverLog"
#guard tagR (routeExpr prSub (rt (1/2) (lx 1 + q 1))) == "sub integral"
-- the stored steps in the other order: a source mismatch
def subSwap : G0Stored :=
  ⟨[0, 1], 2, (Tower.base.snoc (.log (u ^ 2) (by decide +kernel))).snoc
    (.log (from0 1 Xs) (by decide +kernel)), from0 2 u⟩
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subSwap, subC), fun _ => none⟩
  (rt (1/2) (lx 1 + q 1))) == "direct report"

/-! R-exp-1183 (an `expPair` report), `e^{3x}/(e^{2x} + 1)`: `n = 1`, `θ₀ = y = t`. -/
def epS : G0Stored :=
  ⟨[0, 1], 1, Tower.base.snoc (.log u (by decide +kernel)), from0 1 (u ^ 3 * (u ^ 2 + 1)⁻¹)⟩
def epC : ParamCert := ⟨u, u⟩
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (epS, epC), fun _ => none⟩
  (lx 3 * .inv (lx 2 + q 1))) == "sub integral"

/-! ### Degenerate settings (checklist item 2) -/

-- a constant radicand (√2): computed, but ADR 0008 reports `log 2` first (`logConst`): not routed
#guard sp (toXY (rt (1/2) (q 2))) == "g0 n=2 steps=[log 2] f=y^1"
#guard !routable (integrateExpr (rt (1/2) (q 2)))
-- a zero radicand: `log 0` is reported `undefined` (not routed)
#guard kindOf (rt (1/2) (xE + .neg xE)) == "undefined"
#guard !routable (integrateExpr (rt (1/2) (xE + .neg xE)))
-- a repeated factor (√(x·x), reducible `y² = x²`): the honest-looking `X = t, Y = t` fails
-- `degX X = n`; no certificate exists (ADR 0009, G1b): the report
#guard kindOf (rt (1/2) (xE * xE)) == "rootOverLog"
#guard tagR (routeExpr ⟨fun _ => some (⟨[0, 1], 1, Tower.base.snoc (.log (u ^ 2) (by decide +kernel)),
  from0 1 u⟩, ⟨u, u⟩), fun _ => none, fun _ => none⟩ (rt (1/2) (xE * xE))) == "direct report"
-- zero witnesses: G0's `⟨0, 0⟩`, G0.Sub's `⟨0, 0⟩`, Hyp's all-zero certificate: rejected, the report
#guard tagR (routeExpr ⟨fun _ => some (sq, ⟨0, 0⟩), fun _ => none, fun _ => none⟩ (rt (1/2) xE))
  == "direct report"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subS, ⟨0, 0⟩), fun _ => none⟩
  (rt (1/2) (lx 1 + q 1))) == "direct report"
#guard tagR (routeExpr ⟨fun _ => none, fun _ => none, fun _ => some (⟨0, 0⟩, ⟨0, 0, 0, .sol 0⟩)⟩
  (rt (-1/2) (xE * xE * xE + q 1))) == "direct report"
-- an empty stored part with a zero integrand for a nonzero source: the source check
#guard tagR (routeExpr ⟨fun _ => some (⟨[0, 1], 0, Tower.base, 0⟩, sqC), fun _ => none,
  fun _ => none⟩ (rt (1/2) xE)) == "direct report"


/-! ### v2: a routed `invalidTower` falls back to the report (L-1) -/

-- √x·log(x²)·log x: the source steps `log x`, `log(x·x)`, stored `log(t²)`, `log(t⁴)` (dependent:
-- an irregular tower). Both checks pass; v1 answered `g0 invalidTower`, v2 gives the report.
def eL1 : Expr := rt (1/2) xE * .log (xE * xE) * .log xE
def g0L1 : G0Stored := ⟨[0, 1], 2, (Tower.base.snoc (.log (u ^ 2) (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 4)) (by decide +kernel)), from0 2 u * Lvl.t 1 * Lvl.up (Lvl.t 0)⟩
#guard sp (toXY eL1) == "g0 n=2 steps=[log x, log x*x] f=y^1*g1*g0"
#guard (match toXY eL1 with
  | some p => g0Invalid (rischG0With (fun _ => some sqC) (p.toG0 g0L1))
  | none => false)
#guard tagR (routeExpr ⟨fun _ => some (g0L1, sqC), fun _ => none, fun _ => none⟩ eL1)
  == "direct report"

-- the same on route `sub`: √(eˣ + 1)·log(eˣ + 1)·log((eˣ + 1)²), stored `log(t² − 1)`, `log(t²)`,
-- `log(t⁴)` (the last two dependent)
def eL1s : Expr := rt (1/2) (lx 1 + q 1) * .log (lx 1 + q 1) * .log ((lx 1 + q 1) * (lx 1 + q 1))
def subL1 : G0Stored :=
  ⟨[0, 1], 3, ((Tower.base.snoc (.log Xs (by decide +kernel))).snoc
    (.log (from0 1 (u ^ 2)) (by decide +kernel))).snoc (.log (from0 2 (u ^ 4)) (by decide +kernel)),
    from0 3 u * Lvl.up (Lvl.t 1) * Lvl.t 2⟩
#guard sp (toXY eL1s) ==
  "sub exp 1 n=2 steps=[exp 1*x, log (g0^1 + 1), log (g0^1 + 1)*(g0^1 + 1)] f=y^1*g1*g2"
#guard (match toXY eL1s with
  | some p => match p.kind with
    | .sub k => subInvalid (rischSubWith (fun _ => some subC) (p.toSub k subL1))
    | _ => false
  | none => false)
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subL1, subC), fun _ => none⟩ eL1s)
  == "direct report"

/-! ### v2: statement-level controls S1–S4 (H-1), on the `K(t)` side

Through a realization `ρ` (injective, `ρ(D a) = ρ(w)·(ρ a)′`), v2's identity
`e = certRHS ρ ic` is the checked equation `f·w = D v + …` read in `L`. So a forged certificate
whose equation fails in `Lvl m` makes v2's K5 false in every model. v1's meaning
(`HasElementaryIntegral`) stays true on these inputs (the review's H-1). -/

/-- For an integral answer: is `D v ≠ 0` (so S1 changes `certRHS` by `(ρ v)′ ≠ 0`), is the first
log's `D G ≠ 0` (S3 changes it by `logDeriv(ρ G) ≠ 0`), and do the S1 (`v ↦ 2v`) and S3 (first
log coefficient `+ 1`) forgeries pass `checkTowerIntegral`? -/
def mutChk {m : ℕ} {T : Tower m} {g : Lvl m} (ic : TowerIntegralCert T g) :
    Bool × Bool × Bool × Bool :=
  (decide (T.D ic.v ≠ 0), (ic.logs.head?.map fun cu => decide (T.D cu.2 ≠ 0)).getD false,
   checkTowerIntegral T g {ic with v := 2 * ic.v},
   checkTowerIntegral T g {ic with logs := ic.logs.modifyHead fun cu => (cu.1 + 1, cu.2)})

def ctrl {e : Expr} : Routed e → Option (Bool × Bool × Bool × Bool)
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ic _)) => some (mutChk ic)
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ic _)) => some (mutChk ic)
  | _ => none

-- S1 and S3 on √(eˣ + 1) (two logs): both forgeries fail the equation, and both change `certRHS`
#guard ctrl (routeExpr prSub (rt (1/2) (lx 1 + q 1))) == some (true, true, false, false)
-- S1 on R-exp-1183 (no plain logs: one root sum) and on √x
#guard (ctrl (routeExpr ⟨fun _ => none, fun _ => some (epS, epC), fun _ => none⟩
  (lx 3 * .inv (lx 2 + q 1)))).map (fun t => (t.1, t.2.2.1)) == some (true, false)
#guard (ctrl (routeExpr prSq (rt (1/2) xE))).map (fun t => (t.1, t.2.2.1)) == some (true, false)

-- S2 (`checkSrcS` skipped): `subS` with the stored integrand `t³` is honest for (eˣ + 1)^{3/2}
-- (it answers there), passes `checkParamS` on √(eˣ + 1) but not `checkSrcS`, and the run without
-- `checkSrcS` would answer `integral` there; its `certRHS` is `y³ ≠ y`.
def subS3 : G0Stored := { subS with f := from0 2 (u ^ 3) }
def chkS (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool × Bool) :=
  (toXY e).bind fun p => match p.kind with
    | .sub k => some (checkParamS (p.toSub k s) c, checkSrcS (p.toSub k s) c,
        match risch (p.toSub k s).T (gOfS (p.toSub k s) c) with
        | .integral .. => true | _ => false)
    | _ => none
#guard tagR (routeExpr ⟨fun _ => none, fun _ => some (subS3, subC), fun _ => none⟩
  (rt (3/2) (lx 1 + q 1))) == "sub integral"
#guard chkS (rt (1/2) (lx 1 + q 1)) subS3 subC == some (true, false, true)
#guard chkS (rt (1/2) (lx 1 + q 1)) subS subC == some (true, true, true)

-- S4 (`checkParam` without `degX X = n`): on an irreducible `yⁿ − a` the coordinate clause
-- forces `degX X = n`, so S4 cannot fire on R-exp-1183 or √(eˣ + 1). Its input is the reducible
-- √(x·x) with `X = t, Y = t`: every other clause passes, `degX` fails.
def chkP (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool × Bool × Bool) :=
  (toXY e).map fun p => let inp := p.toG0 s
    (decide (1 ≤ inp.n), decide (c.Y ^ inp.n = subst c.X inp.a),
     decide (evalCoord inp.coord c.X c.Y = Lvl.x 0), decide (degX c.X = inp.n))
#guard chkP (rt (1/2) (xE * xE)) sq ⟨u, u⟩ == some (true, true, true, false)
-- … and the run without `degX` answers `integral` there: the source check passes and `risch`
-- answers `integral` on `gOf` (`v = t²/2` up to a constant; the re-review's probe, L-1(a))
def s4run (e : Expr) (s : G0Stored) (c : ParamCert) : Option (Bool × Bool) :=
  (toXY e).map fun p => let inp := p.toG0 s
    (checkSrc inp c, match risch inp.T (gOf inp c) with | .integral .. => true | _ => false)
#guard s4run (rt (1/2) (xE * xE)) sq ⟨u, u⟩ == some (true, true)
#guard chkP (rt (1/2) xE) sq sqC == some (true, true, true, true)

end Risch.Route.Tests
```

## Appendix C: commands and outputs (draft v2)

All run on 2026-11-10 from `~/scratch/wt-s6` (S6's build; since S6, main's Lean changes are
only `Risch/QLog/*`, not imported here). v1's outputs are in the review's copy of v1
(`249f8cf`) and are reproduced there by the reviewer.

**The draft and its tests** (`DraftTests.lean = Draft.lean ++ Tests.lean`):

```
$ /usr/bin/time -f "TIME %e RSS %M" lake env lean ~/scratch/adr14/v2/Draft.lean | grep -v "declaration uses .sorry."
TIME 2.48 RSS 3431008
$ lake env lean ~/scratch/adr14/v2/Draft.lean 2>&1 | grep -c "declaration uses .sorry."
14
$ cat Draft.lean Tests.lean > DraftTests.lean
$ /usr/bin/time -f "TIME %e RSS %M" lake env lean ~/scratch/adr14/v2/DraftTests.lean | grep -v "declaration uses .sorry."
TIME 150.90 RSS 3525196
```

- No errors. 90 `#guard`s (v1's 75, 15 new; the 90th is S4's run, added after the re-review). The 14 `sorry` warnings are v1's 12 statements,
  K5′ and K7-sub.
- **Time:** 150.9 s with the S4 guard (v2 as re-reviewed: 139.6 s; v1: 22 s). Before the route-`sub` irregular-tower test it was 38.5 s, so
  that test (one `integrateExpr` and one `rischSubWith` on a 3-step tower) costs about 100 s;
  the S2 controls cost about 16 s. Peak memory is unchanged (3.5 GB). R2's test file splits
  them out, and its timing is measured there.
- Negative controls of the new guards: the L-1 guards were checked against v1's `routeExpr`
  (`~/scratch/adr14/DT1.lean`): it answers `g0 invalidTower` on √x·log(x²)·log x, where v2
  answers `direct report`. The S1/S3 probes print `orig=true` for the unchanged certificate and
  `false` for the forgeries.

**Mutation run** (rerun after the re-review's fixes; `python3 ~/scratch/adr14/v2/mutants.py`: one exact replacement in `Draft.lean`
per mutant; `Tests.lean` must fail):

```
oneRadicand: killed (666:0)
lcmN: killed (631:0)
radPowC: killed (631:0)
gcdDen: killed (648:0)
expPowQ: killed (648:0)
noExtraLog: killed (619:0)
extraFirst: killed (627:0)
invZero: killed (682:0)
xInSubRadicand: killed (670:0)
pairOne: killed (677:0)
noExpPairRoute: killed (701:0)
keepG0Refusal: killed (768:0)
hypAnyN: killed (295:34)
lin0: killed (686:0)
anyLogTheta: SURVIVED ()
routeAll: killed (755:0)
offZero: killed (654:0)
noInvalidG0: killed (839:0)
noInvalidSub: killed (856:0)
visibleAll: killed (627:0)
19 of 20 mutants killed
```

- `hypAnyN` is rejected by the **type checker** (`Routed.hyp` carries `hn : p.n = 2`; review
  N-1), not by a guard.
- `anyLogTheta` is v1's **equivalent mutant**: `toLvl0`'s atom rule already rejects every `log`
  other than `log x` (the review confirms it: `subterms` dedupes).
- `noInvalidG0` and `noInvalidSub` (new) remove v2's L-1 fallback on each route.
- The meaning (F6) and the statements are not mutated by guards: their controls are the
  statement-level controls S1–S4 (checklist 2b).

**Failure-site check:**

```
$ python3 scripts/check_failure_sites.py notes/decisions/0014-expr-routing.md --section "Pre-sign-off checklist" --draft ~/scratch/adr14/v2/Draft.lean
ok   row `toXY` reads a subterm as the wrong power of `y` or `θ₀` (`c` vs `n·c`; `q` vs `q/q₀`): toXY_sound
ok   row `n` or `q₀` wrong (not the lcm, not the gcd): toXY_sound
ok   row the radicand's value misread (inverse of zero; `x` in a `sub` radicand): toXY_sound, g0_bridge, sub_bridge
ok   row **the radicand's `log a` left out of the problem**: toXY_sound, g0_bridge, sub_bridge
ok   row a step's argument or the integrand translated wrongly; generator indices shifted (`θ₀ = gen 0`): toXY_sound, g0_bridge, sub_bridge
ok   row the stored tower or integrand is not the computed source (S2): routeExpr_sound, g0_bridge, sub_bridge, routeExpr_g0, routeExpr_sub
ok   row the producer supplies problem data that is not checked (rule 9c): routeExpr_g0, routeExpr_sub, routeExpr_hyp, routeExpr_sound
ok   row **a routed `integral` whose meaning holds whatever was checked** (v1's reading; review H-1): routeExpr_sound, rischHyp_integral_deriv, routeExpr_integral
ok   row the routed answer is about the radicals meaning (any root), not `e`'s: routeExpr_sound, g0_bridge
ok   row Hyp's answer about `K = C(x, y)` read in `L = K(log a)`: hyp_bridge, rischHyp_integral_deriv
ok   row a refusal read as a claim, or the report lost on refusal: routeExpr_sound, routeExpr_direct
ok   row a non-routable answer routed; ADR 0008's answer altered: routeExpr_direct, routeExpr_sound
ok   row an irregular stored tower: routeExpr_g0, routeExpr_sub, g0_bridge, sub_bridge
ok   row E2E's hypotheses unsatisfiable for routed `e`: routed_model_g0, routed_model_sub
ok   row two producers give `integral` and `notElementary`: routed_no_flip
failure-site check passed (15 rows, draft /home/claude/scratch/adr14/v2/Draft.lean)
```

- The first v2 run failed on two rows that put non-declarations (`e`, `invalidTower`) in
  backticks inside a cited cell; the rows were reworded.
- Negative control: with `routed_model_sub` renamed in a copy of the draft, the check prints
  `FAIL row E2E's hypotheses unsatisfiable for routed `e`: undeclared: routed_model_sub` and
  exits 1.

**Review provenance** (`notes/reviews/2026-11-10-adr14.md`): `python3 ~/scratch/adr14/prov14.py
<reviewer transcript>` gives `replayed == file: True`.

**After the re-review** (the sign-off text): the draft differs from the re-reviewed one only in
comments:

```
$ diff ~/scratch/adr14/v2/Draft.v2.lean ~/scratch/adr14/v2/Draft.lean
43c43,44
< * L-1: a routed `invalidTower` falls back to ADR 0008's report, like a refusal (K6 says so).
---
> * L-1: a routed `invalidTower` gives ADR 0008's report back (on route `g0` without trying Hyp;
>   K6 says so).
301c302
<           | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1: as a refusal, the report
---
>           | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1: the report, without trying Hyp
```

and the tests by one guard (`s4run`).

## Appendix D: the link to F3 (the re-review's `d/Link.lean`, adopted for R2)

These three lemmas are **the re-reviewer's**, from the re-review of draft v2
(`~/scratch/review-adr14v2/d/Link.lean`, 2026-11-10; `notes/reviews/2026-11-10-adr14-v2.md`,
answer 1). They are copied verbatim. They compile against draft v2 and F3's amendment draft v1
(`f3-amend`, `8f25a82`; `rischG0_soundF3`/`rischSub_soundF3` are G3′/J3s′ there), with
`#print axioms` giving `[propext, Classical.choice, Quot.sound]` for each. R2 adopts them with
this attribution, renamed to F3's final names when F3 is signed off.

```lean
theorem certRHS_eq_certVal {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* L)
    (ic : TowerIntegralCert T g) : certRHS C ψ ic = certVal C ψ ic := by
  unfold certRHS certVal; congr

/-- Route `g0`: the "for every realization" conjunct of v2's `integral` follows from F3's G3′. -/
theorem g0_forall_of_F3 (prod : G0Input → Option ParamCert) (inp : G0Input) {c : ParamCert}
    {hc} {hs} {ic : TowerIntegralCert inp.T (gOf inp c)} {hic}
    (h : rischG0With prod inp = .answer c hc hs (.integral ic hic)) (v : L) :
    ∀ R : OrigRealization inp C L, R.srcVal inp.src.f = v → v = certRHS C R.ρ ic := by
  intro R hR
  have := rischG0_soundF3 prod inp R
  rw [h] at this
  rw [certRHS_eq_certVal, ← hR]; exact this

/-- Route `sub`: likewise from F3's J3s′. -/
theorem sub_forall_of_F3 (prod : SubInput → Option ParamCert) (inp : SubInput) {c : ParamCert}
    {hc} {hs} {ic : TowerIntegralCert inp.T (gOfS inp c)} {hic}
    (h : rischSubWith prod inp = .answer c hc hs (.integral ic hic)) (v : L) :
    ∀ R : SubRealization inp C L, R.srcVal inp.src.f = v → v = certRHS C R.ρ ic := by
  intro R hR
  have := rischSub_soundF3 prod inp R
  rw [h] at this
  rw [certRHS_eq_certVal, ← hR]; exact this
```

