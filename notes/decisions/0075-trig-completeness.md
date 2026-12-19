# ADR 0075: completeness of the trig route

**Status:** reserved (2026-12-19). Scoping plan approved by the lead (below). Nothing built.
Owner: the analytic-model session; branch `adr75-trig-complete` (`~/scratch/wt-adr75`).

## The lead's decisions (2026-12-19), verbatim

```
Trig plan: (1) yes, T0 first, standalone, after T2-gcd merges, stop 950;
(2) T1 as a new run routeTrigC, leaving routeTrig3 and its signed
statements unchanged, after C7a merges, stop 2,100; (3) a new ADR;
reserve the number. Send T0's InScopeT0, its generated sentence and
the theorem as a frozen draft, with items 7/8, when T2-gcd is on main.
Send main the scope-row facts.
```

## The approved plan, in short

**What `routeTrig3` is.** It runs the front end `toTrig` (ADR 0022: `q`, the one radicand, the normal form in
`u = e^{iqx}`, the Möbius change to `t = tan(qx/2)`, realness) and then `routeExpr3` on `e_t`.

**Where it can refuse or say nothing today.**
- `toTrig = none`, for front-end shape: `x` outside `exp(irx)`, an irrational multiple, two radicands, a radicand that is
  not one term in `u`, or non-real coefficients. The `q`-choice bug is fixed by ADR 0022's T2-gcd.
- With a radical, `routeExpr3`'s producers are untrusted, and one that finds nothing falls back to `direct`, which
  refuses algebraic input.
- With no radical, `e_t ∈ ℚ(t)`, and `direct` reaches rational integration. This is expected to always answer
  `integral`, but nothing proves it yet.

**T0 (the first theorem; after T2-gcd merges; stop 950):**
- the class is real, radical-free rational functions of `sin`, `cos` and `tan` of rational multiples of `x`, with `x`
  nowhere else;
- `InScopeT0` is a decidable syntactic predicate on `ExprK QI`;
- the theorem is `InScopeT0 e → (routeTrig3 pr pr2 e).verdict = some true`, for every producer;
- it rests on rational integration being total, through `t` (equivalently `∫ R(u) du/(iqu)` over `ℚ(i)` through `u`);
- it comes with a generated sentence for main's scope-test trig row (part 2: conditions outside `InScope`, a theorem
  without exceptions).

**T1 (after C7a merges; stop 2,100):**
- a new run `routeTrigC`: `routeTrig3`'s answer when it decides, otherwise `e_t` through C7a's form 3 (`inpOf3`,
  `checkSrc3`) to `runC7a`;
- it is complete on `InScopeT1`: T0's shape with one radical, whose curve is in `S3`, class P or class C of genus 0;
- it needs the conservativity guard (item 11) and a rule-14 scan of the trig corpus;
- `routeTrig3` and its signed statements are unchanged.

**T2 (later; not sized):**
- the class is `x` mixed with trig;
- it would rest on exp/log completeness over `ℚ(i)` through `u`, i.e. the tower `ℚ(i)(x)(u)`;
- it waits for the main session's survey of `ℚ(α)` constants for the transcendental integrator.
