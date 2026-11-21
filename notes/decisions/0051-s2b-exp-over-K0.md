# ADR 0051: S2b, exp towers over a constant field `K₀` (over `FQ k` first)

**Status:** **v0 (2026-11-21): scope and decisions, for the lead.** No Lean draft yet. Reserved in
`RESERVED.md` (`f6a7c1a7`).

**Requested by the lead (2026-11-21):** "draft S2b (exp towers over K₀, now over FQ k), since its
parametric reach is the largest remaining: the ~14,000 entries the reach report counted."

**Inputs:** ADR 0039 §13 (S2b named) and its status note `notes/2026-11-19-adr39-status.md`
("Deferred"); the stage comparison `~/scratch/stage-compare/REPORT.md` (S2b's content, estimate,
risks); the reach report `~/scratch/rubi-explog/REPORT.md` (untrusted classification of 51,837 Rubi
entries); ADR 0044 (the parametric front end, which refuses exp steps: "an exp step (S2b)");
ADR 0047 (`FQ k`, on `main` since `e32213b`); ADR 0044 amendment A (draft: P-S9 over `FQ k`).

## Summary

1. **What S2b is.** ADR 0039's run over a `ConstSpan` constant field `K₀`, `rischK₀`, handles log
   towers only; exp steps answer `notYetImplemented` there. S2b extends it to exp (and mixed)
   towers: P11a/P11b's exp path over `K₀` (`runUW`'s exp dispatch, the exp oracles and their
   integrality lemma, B1, K1 `IsQLogForm` over `K₀`, `intLimFrom`'s path), the model and
   realizations at exp steps, and ADR 0044's front end without its exp refusal.
2. **Its reach is parametric** (the reach report, untrusted upper bounds):
   - **exp/log with parameters: 4,460** (1,711 with an elementary Rubi answer);
   - **trig/hyperbolic with symbolic arguments: 9,775** (7,183 elementary), e.g. `Sin[a + b x]`;
   - parameter-free: at most 58 new verdicts.
3. **The trig part needs `i`.** `sin(a + bx)` as exponentials needs `e^{i(a+bx)}`: constants
   `ℚ(i)(c)`, which `FQ k` (over `ℤ`) is not. Two routes: `FQ k` over `ℤ[i]` (or ADR 0039's O0c,
   explicit algebraic constants), or a tan pullback over `ℚ(c)(t)` that reduces it to rational
   functions over `FQ k` (S2's level, no exp run). **Decision 3.**
4. **Estimate** (the stage comparison's structural estimate, before this ADR's own measurement):
   6,100–13,300 raw in place, 16,200–30,200 as copies beside; a 2× composition factor on the
   dispatch soundness raises the upper bounds to about 15,000 and 32,000. **Decision 1.**

## A reach spike first (checklist item 9; the stage comparison's risk 3)

ADR 0022's lesson: measure through the Lean entry points before signing an estimate. S2b's run does
not exist, but **its front half does**: ADR 0044's `integrateP buildS` builds and checks the tower
(`repOfS`: ADR 0018's walk, then `checkTowerS`) and refuses exp towers only after that check
("an exp step (S2b)"). So, through Lean, over `FQ k`, compiled, no lock:
- **R1:** select the parametric exp/log entries (the 4,460; `run_paramcorpus.py`'s selection with
  exp steps admitted) and write them as `ExprK` trees;
- **R2:** run `integrateP buildS` over `FQ k` and count the entries that reach the exp refusal
  (a regular, checked exp/log tower over `FQ k`): **the upper bound on S2b's reach that its front
  half admits**, with the tower sizes (`n`, the number of exp steps) and the time to the refusal;
- **R3:** for the trig part, the same with the tan pullback's precondition (every exp argument
  `i·q·x`) counted, to size decision 3.

Untrusted parts (the selection, the trees) as in ADR 0044's runner. Estimate: a scratch day, plus
`speccorpus`'s mode reused (the refusal is already an answer string).

## Decisions for the lead

1. **In place or copies.** P11b's ten provenance bodies are signed off (CLAUDE.md), so in place
   means signing off their types generalized to `K₀` (the `ℚ` instance pinned `rfl`-equal to
   today's bodies by the statement check), as ADR 0044's P-C0 did for ADR 0018. Copies beside avoid
   that and cost about 2.5×. **Recommended: in place** (the lead inclined to it, ADR 0039 status
   note).
2. **The field.** `ConstSpan`-generic (`FQ k`, and `QF d`/`NF P` through `ConstCoords`), as
   `rischK₀` is today. **Recommended: generic**, with `FQ k` the measured instance.
3. **The trig part (9,775).** (a) `FQ k` over `ℤ[i]` (Gaussian integers; the same proofs with
   `MvPolynomial … ℤ[i]` meanings) so trig rewrites to exp over `ℚ(i)(c)`; (b) O0c (explicit
   algebraic constants, deferred from ADR 0039 M3, 1,000–1,400 raw); (c) a separate, smaller stage:
   the tan pullback over `ℚ(c)(t)` to S2's level, no exp run. **Recommended: decide after R3**; (c)
   looks cheapest if the pullback's precondition holds for most of the 9,775.
4. **The exp integrality lemma over `K₀`** (the stage comparison's risk 2): over `FQ k` a
   non-integer coefficient of the monic resultant is read by `ConstSpan`'s frame; new mathematics,
   small. In scope (no alternative).
5. **The run order:** R1–R3 first, then the Lean draft with the estimate re-based on R2.

## Stop triggers (proposed)

1. The running total passes the in-place upper bound (15,000 raw with the composition factor).
2. R2 admits fewer than 1,000 of the 4,460 exp/log entries (S2b's front half refuses most): stop and
   report before drafting.
3. Any disagreement with Rubi's kind of answer (rule 14).
4. Any signed-off body or statement edited beyond decision 1's sign-off.
