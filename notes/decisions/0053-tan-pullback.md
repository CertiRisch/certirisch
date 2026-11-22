# ADR 0053: the tan-pullback stage over `K(t)` (parametric trig integrands)

**Status:** **signed off (the lead, 2026-11-22) as v3**: draft v2 with the re-review's L-1
fixed and L-3 noted, as the lead directed (§ "The lead's sign-off"; § "Changes in v3"). Review of
v1: `notes/reviews/2026-11-22-adr53.md`; targeted re-review of v2 (`0a25769a`):
`notes/reviews/2026-11-22-adr53-rereview.md` (no High or Medium findings; L-1–L-3). Draft v1:
2026-11-21 (`cfc8a5cd`); v2: 2026-11-22 (`0a25769a`). No library code yet: the definitions are on
branch `adr53-tanpull` in `Risch/TanP/Defs.lean`, for the build (stages T1–T6).
- **Number:** reserved on `main` (`ca11199e`, rule 14b).
- **Branch:** `adr53-tanpull` (`~/scratch/wt-adr53`).
- **Lean draft:** Appendix A (`~/scratch/adr53/Draft.lean`, verbatim): the definitions TD1–TD9
  and the statements TP-S0–TP-S10. It compiles: 0 errors, 18 `sorry` (one per statement).
- **Tests:** Appendix B (`~/scratch/adr53/TestsBody.lean`, verbatim): 58 `#guard`s, all passing,
  and v3's `TanCompleteOn.mono` (proved); draft and tests compile with exit 0 under the memory
  cap (v2: 53 s, peak 4.2 GB).
- **Mutation spec:** `notes/decisions/0053-mutants.json` (a copy of `~/scratch/adr53/mutants.json`).

## The lead's decision (2026-11-21), verbatim

> Decision 3: option (c), first: a separate tan-pullback stage over ℚ(c)(t) (6,585 entries;
> reusing S2's log-tower run and the trig route's pullback), with its completeness under the
> precondition stated. The 1,929 producer failures: a separate stage before S2b: a complete Lean
> tower builder (the Risch structure theorems deciding algebraic independence of exp/log terms,
> symbolic powers as exp of log), serving every front end. Order: tan-pullback stage, tower
> builder, then S2b. […] Then draft the tan-pullback stage's ADR; full checklist; stop for my
> review brief.

## The lead's decisions on the review (2026-11-22), verbatim

> v2: H-1 (a): toTan refuses a zero multiple (ratioTo returns none for r = 0, or check all ratios
> nonzero); guards on sin x + sin(0·x), sin(0·x) + sin x, sin x · cos(x − x); a degenerate row, a
> failure-site row, a mutant removing the check; fix M6's reason for the zero case; re-run t1.py to
> confirm the reach is unchanged. M-1: TanRefuse (outOfClass, undefined) with Meaning; toTan
> returns Except TanRefuse TanProblem; TP-S8 split into two iffs; a computable inTanClass? with
> inTanClass?_iff; the CompleteOn-shaped corollary (S = InTanClass, valid = defined in some germ
> model) stated now. L-1 the plan corrections (TP-S8's directions; TP-S6's lemma on pull, counted
> in T5; Summary item 3's "where"). L-2 drop deriv_C from TrigFns, proved as a lemma. L-3 the
> docstring notes ("defined" means as a meromorphic germ) and ADR 0048's ratio-form lesson
> recorded for decision 4. L-4 stop trigger 1 at ~9,000; add the corpus trigger (any translated
> entry refused or not integral at the build). L-5 note the trees are SymPy normal forms; M11's
> reason corrected, with a sin 0 guard. Re-run the checklist; push; stop for a targeted re-review
> of the changed definitions and TP-S5/TP-S8.

## The lead's sign-off (2026-11-22), verbatim

> ADR 0053 re-review: copy ~/scratch/review-adr53v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check. Signed off, with L-1
> fixed: .undefined ↦ ¬ TanValid e (no scope), so TanCompleteOn is
> monotone in S; add not_mono's fixed counterpart as a test. L-3: note
> that [CharZero L] is derivable in TanCompleteOn.sound. L-2 is with
> the main session (check_failure_sites.py and ?-names, including
> ratOf?_spec). Record the sign-off, merge the ADR docs-only under the
> lock, and build the tan-pullback stage under its stop triggers
> (trigger 1 at 9,000; the corpus trigger), stopping for trust-base
> sign-off before the gate. Carry on with the tower-builder
> measurements in parallel if they aren't done.

## Changes in v3 (the re-review, `notes/reviews/2026-11-22-adr53-rereview.md`)

| finding | change | where |
|---|---|---|
| L-1 (`undefined`'s meaning mentions `S`, so `TanCompleteOn` is not monotone in `S`) | `TanRefuse.Meaning S e .undefined := ¬ TanValid e` (no scope; `outOfClass ↦ ¬ S e` unchanged), as ADR 0052's A-D3 does for its reasons other than the scope reason. TP-S8b and TP-S10 unchanged. Test: `TanCompleteOn.mono` (`S' ⊆ S` → `TanCompleteOn S run → TanCompleteOn S' run`, proved), the meaning of the re-review's `eU`'s refusal for its scope `InTanClass e ∧ e ≠ eU` is `¬ TanValid eU` (`Iff.rfl`), and a guard that `tanRun eU` refuses `undefined` | TD7; Appendix B |
| L-2 (`check_failure_sites.py` skips `?`-names) | with the main session (the lead); the checker is not changed here (trust base). §7's note names both skipped names and the re-review's forgery result | §7 |
| L-3 (`[CharZero L]` in `sound`) | TD9's docstring: derivable (`algebraMap C L` injective, `C` of characteristic 0) | TD9 |

## Changes in v2

| finding | change | where |
|---|---|---|
| H-1 (zero multiple: TP-S5, TP-S8 false) | (a): `ratioTo` refuses `r = 0` (TD3), so `toTan` agrees with TD8's `r ≠ 0` in every order. Guards `sin x + sin(0·x)`, `sin(0·x) + sin x`, `sin x · cos(x − x)`, `sin(a x) + cos(0·x)` over `FQ 1`, `ratioTo 1 0 (0, 0) = none`; honest neighbour `sin x + sin 2x`. Degenerate row, failure-site row, mutant M19 (caught). M6's reason now cites the nonzero ratios. Translator re-run: identical trees, none with an `x`-free trig argument | TD3; Appendix B G29–G33; §2, §7, §8; § "Reach" |
| M-1 (refusal reasons, decidability) | TD5: `TanRefuse` (`outOfClass`, `undefined`); `toTan : ExprT K → Except TanRefuse (TanProblem K)`, with the class check first (`front`, `bareX`) and `undefined` only for an inverse of `0` in `K(t)`; `inTanClass?` (computable, no `K(t)` arithmetic). TD7: `TanValid` (defined in some germ model), `TanRefuse.Meaning` (takes the scope, as ADR 0052's A-D3). TD9: `TanCompleteOn`. TP-S8 split: TP-S8a `toTan_outOfClass_iff`, TP-S8b `toTan_undefined_iff`; TP-S9 `inTanClass?_iff`; TP-S10 `tanRun_completeOn`. Guards G34–G40 (`inTanClass?`, including an in-class undefined input, and an out-of-class input whose pullback would first meet an undefined inverse); every refusal guard names its reason. Mutants M9 (retargeted), M20–M22 (caught), M9b, M23 (equivalent) | TD5, TD7, TD9; TP-S8a/b, S9, S10; Appendix B; §8 |
| L-1 (plans, text) | TP-S8b's plan has the review's directions; TP-S6's plan names the lemma on `pull` itself, counted in T5; Summary item 3 says "in every model `(κ, T, X)` in which `e` is defined" | Appendix A; § "Stages"; Summary |
| L-2 (`deriv_C` derivable) | dropped from `TrigFns`; TP-S0c `TrigFns.deriv_C` (the review's argument as the plan) | TD2; TP-S0c |
| L-3 (meaning at the poles) | TD2's docstring: "defined" means as an element of `L`, in TP-S7's model as a meromorphic germ, not finite at `z₀`. Decision 4 records ADR 0048's ratio-form lesson for the stronger reading | TD2; decision 4 |
| L-4 (triggers, estimate) | trigger 1 at 9,000; new trigger 5 (the corpus at the build); the estimate re-counted with v2's statements, its upper end called the likelier | § "Stages" |
| L-5 (reach details) | the trees are SymPy's normal forms (stated); M11's reason corrected (refusal at `ratioTo`'s `r ≠ 0`), guards on `sin 0` | Context; §8; Appendix B |

## Summary

1. **The class.** Integrands over a `ConstSpan` constant field `K` (ADR 0047's `FQ k = ℚ(c₀…c_k)`
   the measured instance; `ℚ`, `QF d`, `NF P` too) that are **rational functions of `sin` and `cos`
   of rational multiples of one affine form `a·x + b`** (`a ≠ 0`), with `x` nowhere else
   (`InTanClass`, TD8, stated syntactically and without the run's functions).
2. **The run** (`tanRun`, TD6), all of it computed from `e` (rule 9c: there is no witness):
   - the class check (TD5, `front` and `bareX`; refusal `outOfClass`): the first trig argument's
     form `(a₀, b₀)` with `a₀ ≠ 0`, every argument's **nonzero** ratio to it (rational, in both
     coordinates: `ratOf?` reads rationality through `ConstSpan`'s frame and checks it), `q` the
     gcd of the ratios, so `θ₀ = q·(a₀x + b₀)`, and no `x` outside a trig node. The same check,
     as `inTanClass?`, decides the class on the input alone (TP-S9);
   - the pullback `pull` (TD4) along `t = tan(θ₀/2)`: `sin θ₀ = 2t/(1+t²)`,
     `cos θ₀ = (1−t²)/(1+t²)`, `sin nθ₀`, `cos nθ₀` by the addition laws; an inverse of `0` in
     `K(t)` refuses with `undefined`;
   - `g = f(t)/t′` with `t′ = q·a₀·(1+t²)/2`, and **S2's run on the base level**:
     `rischK₀ PD checkTowerS .base g` (ADR 0039; ADR 0044's parameters `PD`), unchanged.
3. **What is proved (statements, Appendix A):**
   - **TP-S3 soundness:** in every differential field with `TrigFns` (TD2: derivative laws,
     addition laws, `S² + C² = 1`), constants `C` algebraically closed, parameters read by any
     field hom `κ`, the answer holds in every model `(κ, T, X)` in which `e` is defined (TD2's
     `Defined`; in the germ model, defined as a meromorphic germ, not finite at a point); **TP-S3A** at algebraically independent
     values over `FQ k` (as ADR 0044's P-S9A).
   - **TP-S4 totality:** whenever the problem is computed, the answer is `integral` (never
     `unknown`, `invalidTower` or `notElementary`).
   - **TP-S5/TP-S6 completeness under the precondition:** a computed problem means `e` is in the
     class; an `e` in the class that is defined in some model has its problem computed.
   - **TP-S9:** `inTanClass?` decides the class (computably, on the input alone: ADR 0052's R1).
   - **TP-S7 non-vacuity:** every computed problem is defined in the germ field `M z₀` (ADR 0037)
     with `TrigFns` built from `expAn`, at every `z₀` and every `κ : K →+* ℂ`; **TP-S7b:**
     independent values exist in `ℂ`.
   - **TP-S8a/b:** each refusal reason is exact: `outOfClass` iff `¬ InTanClass e`; `undefined`
     iff `e` is in the class and defined in no germ model (`¬ TanValid e`).
   - **TP-S10:** the stage is `TanCompleteOn InTanClass tanRun` (TD9, ADR 0052's `CompleteOn` in
     this stage's realizations), for constant fields that embed in `ℂ`.
4. **Reach (through the compiled entry point, `speccorpus tanp`):** **4,542 of 5,972 translated entries answer `integral`; 1,430 time out at 60 s; 0
   refused, 0 `notElementary`, 0 `unknown`, 0 errors.** Every answer is on a Rubi-elementary entry
   (no rule-14 disagreement). Funnel: 6,585 (R3) → 6,527 rational in `sin`, `cos` (R3b) → 5,972
   translated (555 contain the imaginary unit, outside `FQ k`) → 4,542 answered (76% of translated,
   69% of R3's 6,585).
5. **Estimate:** 4,200–7,500 calibrated Lean lines for the build (§ "Stages"; the upper end the
   likelier).

## Context

- **R3 (ADR 0051, 2026-11-21)** sized the one-form pullback precondition at 6,585 of 9,775
  parametric trig/hyperbolic entries (untrusted classifier, `~/scratch/s2b-reach/r3.py`).
- **R3 was too loose** (found while drafting this ADR): it accepted integrands with other heads
  around the trig functions (`Log[a·Sin[x]]`, `E^(n·Cos[x])·Tan[x]`, an unknown `F[…]`), which are
  not rational in `sin`, `cos`. The refined classifier (`r3b.py`: after replacing every trig node
  by a symbol, the integrand must be rational in those symbols with coefficients rational in the
  parameters) gives:

  | R3's one-form PULLBACK (6,585) | entries | Rubi-elementary |
  |---|---:|---:|
  | rational in the trig functions (trig) | **6,527** | 6,522 |
  | `exp` of a trig function | 20 | 14 |
  | `log` around trig (trig 13, hyperbolic 13) | 26 | 2 |
  | algebraic constants (`Sqrt[2]`, …) | 8 | 8 |
  | an unknown function `F[…]` | 4 | 0 |

  **No hyperbolic entry is rational in the hyperbolic functions**, so this stage is trig only
  (hyperbolic would be the same stage with `t = tanh(θ₀/2)`; nothing to measure).
- **The translator** (`~/scratch/adr53/reach/t1.py`, untrusted) then writes 5,972 of the 6,527 as
  `ExprT (FQ k)` trees; **555 contain the imaginary unit `I`** (Rubi's complex-coefficient tests),
  outside `FQ k`, and are out of the class. **The trees are SymPy's normal forms**, not Rubi's
  integrands verbatim (review L-5): `parse_mathematica` evaluates on construction (`sin(x + π/2)`
  becomes `cos x`, `sin(0)` becomes `0`). They are the same functions, so the reach is unaffected;
  no tree has `π` as a parameter, and none has an `x`-free trig argument (re-checked for v2).
- **The 5 rational entries Rubi does not call elementary** (`4.1.7 …`, lines 739–743, e.g.
  `Cos[c+d x]^4/(a+b Sin[c+d x]^3)^2`) have Rubi's answer `Unintegrable[…]`: Rubi found no
  antiderivative; it claims nothing. Not a rule-14 kind disagreement (no `notElementary` on
  either side).
- **The trig route (ADRs 0022, 0024)** works over `ℚ(i)`: `sin` is `exp(i·r·x)`, the generator is
  `u = e^{iqx}`, and the Möbius change `u = (1+it)/(1−it)` with a realness check gives `e_t` over
  `ℚ`. Over `FQ k` there is no `i` (ADR 0051's option (a) would add it), so this stage keeps the
  route's **shape** (one generator, `t = tan(θ₀/2)`, the scaled-derivation transfer of
  `Risch/ChangeGen.lean`) and replaces its **code** by the real Weierstrass formulas, which need no
  `i` (decision 3 below).

## Decisions for the lead

1. **The input language.** A separate `ExprT K` (ADR 0018's `ExprK` without `exp`/`log`, with
   `sin`, `cos`; `tan`, `cot`, `sec`, `csc` as sugar) rather than new constructors in `ExprK`, which
   would touch every signed-off front end over `ExprK`. **Recommended: `ExprT`**, merged into one
   expression language at the router (a later routing ADR, with checklist item 11's conservativity
   guard).
2. **The meaning of `sin`/`cos`: `TrigFns`** (TD2), an algebraic structure as ADR 0008's `ExpLog`:
   derivative laws, **addition laws** (the derivative laws alone allow `S(2a) = α·2S(a)C(a) +
   β·(C(a)² − S(a)²)` for any constants with `α² + β² = 1`), `S² + C² = 1`, on an additive subgroup
   `A`. Alternative: read `sin` through an `ExpLog` with `i` (as the trig route). **Recommended:
   `TrigFns`**; TP-S7's model builds it from `expAn`, so the two readings agree on the germ field.
3. **The generator: the rational gcd of the ratios**, not the trig route's `chooseQ` (which needs
   one node's multiple to divide all, and refuses `sin 2x + sin 3x`). With the addition laws `θ₀`
   is an integer combination of the trig arguments, so `θ₀ ∈ A` and `t ∈ L`. **Recommended: the
   gcd**: it makes TP-S6's class the natural one ("rational multiples of one form").
4. **What `integral` means:** `HasElementaryIntegral L f`, as ADR 0044's P-D7; the answer carries
   `rischK₀`'s checked certificate (`TowerIntegralCertK .base g`), whose value at `t` is the
   antiderivative. A stronger reading (the certificate pulled back, as a function on intervals) is
   the analytic model's (ADR 0048 did it for the trig route). **Recommended: as P-D7 now.** For the
   stronger reading, carry over ADR 0048's review M-1 (review L-3): at `cos(θ₀(z₀)/2) = 0`
   (`t = ∞`) the certificate's log arguments generally have poles of equal order while the
   antiderivative is analytic, so a ratio form is needed there. P-D7's meaning is
   differential-algebraic and claims nothing about values at those points.
5. **Cost is not in scope** (the producer principle: efficiency after completeness). Many entries
   time out (§ "Reach": 1,430 of 5,972 at 60 s). A sample of 24 of them, profiled, puts the time in
   two places, about evenly: the pullback itself (`toTan`'s arithmetic in `FQ k(t)`, 11 of 24 still
   running at 300 s) and S2's base run `rischK₀` on the computed `g` (13 of 24). Peak RSS stays
   at or under 134 MB: these are slow, not runaway. They are counted, not addressed.

## The definitions for sign-off (Appendix A)

| | definition | role |
|---|---|---|
| TD1 | `ExprT`, `tan`/`cot`/`sec`/`csc`, `trigArgs` | the input language (sugar untrusted) |
| TD2 | `TrigFns` (v2: without `deriv_C`, now TP-S0c), `ExprT.eval`, `ExprT.Defined` | the meaning of an integrand |
| TD3 | `linT`, `ratOf?`, `qgcd`, `ratioTo` (v2: refuses `r = 0`) | readers (affine forms, rationality, the generator) |
| TD4 | `s1`, `c1`, `scNat`, `scn`, `mult`, `pull` | the pullback to `K(t)` |
| TD5 | `front`, `bareX`, `inTanClass?`, `TanRefuse`, `TanProblem`, `toTan` (v2: `Except TanRefuse`) | the class check and the problem, computed from `e` |
| TD6 | `TanResult` (v2: `refused (why : TanRefuse)`), `tanRun` | the run |
| TD7 | `TanResult.Holds`, `TanValid`, `TanRefuse.Meaning` (v2; v3: `undefined ↦ ¬ TanValid e`, no scope) | what an answer and a refusal mean |
| TD8 | `Affine`, `RatTrig`, `InTanClass` | the precondition, without the run's functions |
| TD9 | `TanCompleteOn` (v2; v3: docstring on `[CharZero L]`) | ADR 0052's `CompleteOn` in this stage's realizations |

**Nothing signed off is changed:** `rischK₀`, `PD`, `checkTowerS`, `RischResultK`, `FQ k`,
`HasElementaryIntegral` are used as they are on `main`.

## The statements (Appendix A)

| | statement | content |
|---|---|---|
| TP-S0a | `TrigFns.zero_neg` | `S 0 = 0`, `C 0 = 1`, parity (helpers) |
| TP-S0b | `TrigFns.half_angle` | `1 + C a ≠ 0` when `a′ ≠ 0`; the half-angle forms; `t′ = a′(1+t²)/2` |
| TP-S0c | `TrigFns.deriv_C` (v2) | `(C a)′ = −a′·S a`, derived (review L-2) |
| TP-S1a | `ratOf?_spec` | `ratOf?` decides rationality |
| TP-S1b | `linT_iff` | `linT` reads exactly `Affine` |
| TP-S1c | `qgcd_spec` | `qgcd`: positive, divides every ratio, an integer combination |
| TP-S2 | `pull_eval` | the pullback identity `f = φ(g)·t′`, `φ : K(t) → L` with `x ↦ t` |
| TP-S3 | `tanRun_sound` | soundness for every `κ`, `T`, `X` where `e` is defined |
| TP-S3A | `tanRun_sound_indepFQ` | soundness at independent values over `FQ k` |
| TP-S4 | `tanRun_total` | a computed problem gets `integral` |
| TP-S5 | `inTanClass_of_toTan` | computed ⇒ in the class |
| TP-S6 | `toTan_complete` | in the class and defined somewhere ⇒ computed |
| TP-S7 | `tanRun_nonvacuous` | every computed problem is defined in `M z₀` with `TrigFns` |
| TP-S7b | `exists_indep_complex` | independent values exist in `ℂ` |
| TP-S8a | `toTan_outOfClass_iff` (v2) | `outOfClass` ⇔ `¬ InTanClass e` |
| TP-S8b | `toTan_undefined_iff` (v2) | `undefined` ⇔ in the class and `¬ TanValid e` (`K ↪ ℂ`) |
| TP-S9 | `inTanClass?_iff` (v2) | `inTanClass?` decides `InTanClass` |
| TP-S10 | `tanRun_completeOn` (v2) | `TanCompleteOn InTanClass tanRun` (`K ↪ ℂ`) |

## Reach through Lean (the draft's `tanRun`, compiled)

Measured with the branch's compiled `speccorpus FILE ID tanp`, which parses an entry into
`ExprT (FQ k)` and prints the kind of `tanRun e` (Appendix A's definitions, unchanged). The
translator (`~/scratch/adr53/reach/t1.py`, SymPy, untrusted) only writes trees: every symbol but `x`
becomes a parameter (`π` included), and `tan`/`cot`/`sec`/`csc` become TD1's sugar. No lock
(correctness mode), nice 19, 60 s and 6 GB RSS per entry, 6 at a time, under a 40 GB scope.

**Funnel.**

| step | entries |
|---|---|
| R3's one-form precondition (ADR 0051, untrusted) | 6,585 |
| R3b: rational in `sin`, `cos` of the forms (other heads removed) | 6,527 |
| translated to `ExprT (FQ k)` (555 rejected: the imaginary unit `I`) | 5,972 |
| **`integral`** | **4,542** |
| timeout (60 s) | 1,430 |
| refused, `notElementary`, `unknown`, `invalidTower`, error | 0 |

**Kinds against Rubi.** All 4,542 answers are on entries Rubi labels elementary. Of the 1,430
timeouts, 1,425 are Rubi-elementary; the other 5 are 4.1.7 lines 739–743, whose Rubi answer is
`Unintegrable[…]` (a `notElementary` there would be a wrong answer by TP-S4, not a flip). No
`notElementary` answer anywhere, as TP-S4 says; stop trigger 2 not hit.

**Zero refusals** is TP-S6 on this corpus: every translated entry is in the class and defined, so
`toTan` computes its problem (the refusal exits are exercised by the guards G17–G28 instead).

**Generator.** `q = 1` in 4,502 answers, `q = 1/2` in 40 (all 4.7.1, e.g.
`sin(2a + 2bx)⁷ · sin(a + bx)`: the first argument is twice the other, so taking it as the generator
would need the multiple `1/2`; the gcd takes `θ₀ = a + bx`).

**By number of parameters** (`k + 1`, `FQ k`):

| parameters | integral | timeout |
|---|---|---|
| 1 | 115 | 0 |
| 2 | 613 | 58 |
| 3 | 1,275 | 34 |
| 4 | 1,718 | 474 |
| 5 | 538 | 64 |
| 6 | 275 | 591 |
| 7 | 8 | 174 |
| 8 | 0 | 1 |
| 9 | 0 | 34 |

**Time and memory (not measurements: no lock).** Answered entries: median 0.1 s, 90th percentile
2.5 s, max 59.9 s. Peak RSS at most 124 MB over the whole run (16 entries finished before the first
sample, recorded as 0).

**The timeouts (decision 5).** 24 timeouts sampled (seed 53) and re-run at 300 s: 1 answers
`integral` (179 s), 23 still time out, peak RSS 83–134 MB. The same 24 through a profile mode
(`speccorpus … tanpg`, branch-only: `toTan` alone, forcing `g`): 13 compute `g` (0.0–73 s), so
their time is in `rischK₀`; 11 are still in `toTan` at 300 s (the pullback's arithmetic in
`FQ k(t)`: high powers of `(1−t²)/(1+t²)` over 4–9 parameters). Both sites are cost (decision 5),
not refusals; the build does not change either.

Results: `~/scratch/adr53/reach/t2_results.json` (the run), `t3_results.json` (300 s),
`t4_results.json` (the profile).

**v2 (2026-11-22): the reach is unchanged.** The lead asked for `t1.py` to be re-run (review H-1):
- `t1.py` re-run: `t_entries.json` is byte-identical to v1's (`cmp`); 6,527 → 5,972 translated, 555
  `ImaginaryUnit`. No tree has a trig argument without `x` (so no zero multiple; SymPy evaluates
  `sin 0`, `cos 0` away).
- The class check alone (`speccorpus … tanpc`, `inTanClass?`) on all 5,972: **5,972 `true`**.
- v2's `tanRun` (`tanp`) on v1's 4,542 answered entries, 60 s: 4,517 `integral` (4,477 `q = 1`, 40
  `q = 1/2`), 25 timeouts. The 25 had taken 39.5–59.9 s in v1, and this run shared the machine with
  another session's CI gate (load average about 19). Re-run at 300 s: **all 25 `integral`**
  (at most 60.4 s). So all 4,542 answers reproduce, and nothing is refused.
- v1's 1,430 timeouts were not re-run whole: the class check accepts them, so v2 can refuse one
  only with `undefined`, after the pullback (which already timed out or passed in v1).
  `t5_results.json`, `t6_results.json`, `t7_results.json`.

## The build (2026-11-22, branch `adr53-tanpull`)

Built under the stop triggers, as the lead directed at the sign-off. **Every statement TP-S0a–TP-S10
is proved**, with axioms `propext`, `Classical.choice`, `Quot.sound` only (`#print axioms` on each),
and no `sorry` in `Risch/TanP/`. Stopped for the trust-base sign-off before the gate.

| stage | files | lines (estimate) |
|---|---|---|
| T0 | `Risch/TanP/Defs.lean` (TD1–TD9, v3) | 384 |
| T1 | `Laws.lean` (TP-S0a–c), `Readers.lean` (TP-S1a–c) | 387 (450–750) |
| T2 | `Pull.lean` (TP-S2: transcendence of `t`, `φ` by `RatFunc.liftRingHom`, the chain rule, `θ₀ ∈ A`, induction on `pull`) | 500 (600–1,000) |
| T3, T4 | `Sound.lean` (TP-S3 through `ChangeGen` and `rischK₀_sound`, TP-S3A, TP-S4) | 158 (550–1,100) |
| T5 | `Class.lean` (TP-S5, TP-S6, TP-S8a, TP-S9), `Complete.lean` (TP-S8b, TP-S10) | 420 (700–1,200) |
| T6 | `Model.lean` (TP-S7: `TrigFns` on `M z₀` from `expAn(±i·a)`; TP-S7b: a transcendence basis of `ℂ/ℚ` is infinite) | 274 (600–1,200) |
| T7 | `Test/Adr53Tan.lean` (Appendix B on the library, 58 `#guard`s and `TanCompleteOn.mono`), `Test/Adr53Statements.lean`, `scripts/test_adr53_statements.py`, `ci.yml`/`fullsuite.sh` registration, lemma map RISCH-0053-1 | 1,153 (300–500) |
| **total** | 13 files | **3,276** (3,200–5,750 raw) |

**Stop triggers:** 1 (9,000 lines) did not fire; 2 (a `notElementary` answer) did not fire (TP-S4
proves it cannot); 3 (the germ model) did not fire (TP-S7 on `M z₀`); 4 (a change to a signed-off
definition or statement) did not fire: the statement check pins every one, and it found one binder
drift in the repository's `linT_iff` (instance binders omitted), fixed in the library (`0481a5d2`);
5 (the corpus at the build): did not fire. The library run (`speccorpus`, `~/scratch/adr53/reach/t8.py`, 60 s per entry, 10 jobs, `--no-lock`) over the 5,972 entries answered `integral` on 4,514 (4,474 at `q = 1`, 40 at `q = 1/2`; all Rubi-elementary) and timed out on 1,458; no entry was refused and none got another answer. Against reach T2 (the draft, 4,542 integral, 1,430 timeout): 4,513 integral in both, 1,429 timeout in both, 29 integral at T2 and timeout now (T2 times 27.7–59.9 s; the run shared the machine with the tower-builder prototype), 1 the other way. Timeouts are cost, not a trigger.

**Checks run** (all Lean compiles under the 16 GB memory cap):
- `lake build Risch.TanP.Complete speccorpus`: exit 0; `check_imports.py`: passed.
- `Test/Adr53Tan.lean`: exit 0, 61 s, 4.2 GB.
- `Test/Adr53Statements.lean`: exit 0. `scripts/test_adr53_statements.py --jobs 3`: "passed (2
  positive, 51 negative controls; 53 compiles, 3 at a time)", exit 0, on the final file. The
  negatives include `TanRefuse.Meaning`'s `undefined` as v2's `S e ∧ ¬ TanValid e` (re-review L-1)
  and as `True`, and `TanCompleteOn` with a field dropped (the re-review's suggestions).
- `check_lemma_map.py` before main's `?`-name fix: two errors, both the `?`-name gap (its cited-lemma
  pattern `_root_\.(Risch\.[\w.']+)` cut `ratOf?_spec` and `inTanClass?_iff` at the `?`; re-review
  L-2). After merging main's fix (`09502bae`) into the branch (`7c4640f4`): `lake build` exit 0;
  `check_lemma_map.py`: "passed (320 proved rows, 24 superseded rows, 22 headlines checked, 860
  signed-off statements checked (2 exempt), 0 warnings ...)"; `check_failure_sites.py` on this ADR
  with the v3 draft: "passed (18 rows ...)", now reading `inTanClass?_iff`; `preflight.sh`: passed;
  `Test/Adr53Statements.lean` and `Test/Adr53Tan.lean`: exit 0.

**For the lead's sign-off (trust base) before the gate:** `Test/Adr53Statements.lean`,
`scripts/test_adr53_statements.py`, and its registration in `ci.yml` and `fullsuite.sh`. (The
`?`-name fix is on main, signed off separately.)

**The lead's trust-base sign-off (2026-11-22), verbatim:** "Signed off: Test/Adr53Statements.lean,
scripts/test_adr53_statements.py (2 positive, 51 negative controls), and their ci.yml and fullsuite.sh
registration. Run gate_merge.sh adr53-tanpull. Report the tower-builder measurements when that run
finishes (no rush), then draft the tower builder's ADR from them."

## Stages, estimate, stop triggers

| stage | content | raw lines |
|---|---|---|
| T0 | the definitions (exist: `Risch/TanP/Defs.lean`, 381 lines in v2) | — |
| T1 | TP-S0 (with S0c), TP-S1 (laws, readers, `qgcd`) | 450–750 |
| T2 | TP-S2 (the pullback identity: `θ₀ ∈ A`, transcendence of `t`, `Frac`'s lift, induction) | 600–1,000 |
| T3 | TP-S3/S3A (the base realization in `C⟮t⟯ ⊆ Scaled L s`, S2's soundness, `ChangeGen`) | 400–800 |
| T4 | TP-S4 (base-level unfolding, `PD_total`) | 150–300 |
| T5 | TP-S5, TP-S6 (with the lemma on `pull` itself, review L-1), TP-S8a/b, TP-S9, TP-S10 | 700–1,200 |
| T6 | TP-S7, TP-S7b (`TrigFns` on germs from `expAn`; independent complex values) | 600–1,200 |
| T7 | statement check (`Test/Adr53Statements.lean`) and its negative controls, tests, lemma map, router-free corpus record | 300–500 |
| **total** | | **3,200–5,750 raw → ×1.3: 4,200–7,500** |

The factor is smaller than S1's 2× because the stage composes three proved results (`rischK₀`'s
soundness, `PD_total`, `ChangeGen`) rather than building a run. The review (L-4) notes that recent
outcomes ran above estimates (A7-b's statement check: 775 lines against 400–550), so **the upper
end is the likelier**; T6 can reuse ADR 0037/0048's germ machinery (`expAn`, `expAn_add`,
`constants_range`), and T2 needs the transcendence of `t` and `Frac`'s lift.

**Stop triggers (proposed):**
1. The build passes 9,000 lines (the lead, 2026-11-22; v1 had 14,000).
2. Any rule-14 kind disagreement with Rubi (Rubi never claims non-elementarity here, so this is a
   `notElementary` answer, which TP-S4 excludes: it would mean a wrong statement).
3. TP-S7's germ model fails (no `TrigFns` on `M z₀` with `A` containing the affine germs): stop
   and report before choosing another model.
4. Any change to a signed-off definition or statement (none is planned).
5. **The corpus at the build** (the lead, 2026-11-22; review L-4): when T7 re-runs the reach
   through the library, any translated entry refused, or answered other than `integral`
   (TP-S4 and TP-S6 predict neither on this corpus). Timeouts are cost (decision 5), not a trigger.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage | input | kind |
|---|---|---|
| `toTan` | `e` | problem data |
| `toTan` | `(a₀, b₀)`, ratios, `q`, multiples, `g`, the refusal reason | computed from `e` |
| `inTanClass?` | `e` | problem data (the same readers as `front`) |
| `rischK₀` | `.base`, `g` | computed from `e` |
| `rischK₀` (inside, ADR 0039) | `PD`'s factor producer `dyn` | untrusted producer whose output is checked (`checkOkK`, `checkTowerIntegralK`); signed off in ADR 0039/0044 |

No witness is supplied by a caller; there is no producer argument.

### 2. Degenerate settings (machine-checked in Appendix B unless marked)

| setting | result | where |
|---|---|---|
| characteristic `p` | excluded: `K`, `L` have `CharZero` (TP-S0's derived laws divide by 2) | statements' hypotheses |
| the zero derivation on `L` | `X′ = 1` fails: TP-S3's hypotheses are unsatisfiable, so nothing is claimed; TP-S7 shows they are satisfiable | TP-S7 |
| zero integrand `0·sin x` | `integral`, `g = 0` | guards |
| `(sin² + cos² − 1)²` (zero, defined) | `integral` | guard |
| `1/(sin² + cos² − 1)`, `(…)^(−1)` (undefined) | refused, `undefined`; `inTanClass?` says yes | guards; TP-S6, TP-S8b (*`undefined` only if undefined in every germ model*) |
| the same undefined inverse beside a bare `x` | refused, `outOfClass` (the class check comes first) | guard; TP-S8a |
| constant integrand, no trig node | refused, `outOfClass` (`InTanClass` asks for a trig node) | guard |
| constant argument `sin 2` (`a₀ = 0`) | refused, `outOfClass` (`r ≠ 0`, `α ≠ 0`; at `ratioTo`'s `r ≠ 0`) | guard |
| `sin 0` (`a₀ = b₀ = 0`) | refused, `outOfClass` (`front = none`) | guards (review L-5) |
| **a zero multiple `sin(0·x)`, `cos(x − x)` beside a real form, in either order** (review H-1) | refused, `outOfClass` (TD8's `r ≠ 0`; `ratioTo` refuses `r = 0`); also over `FQ 1` | guards G29–G33, G40; TP-S8a |
| repeated factors `(2 + cos x)^(−2)` | `integral` | guard |
| `x` outside, nonlinear argument, nested trig | refused, `outOfClass` | guards |
| same slope, other shift (`sin x + sin(x + 1)`) | refused, `outOfClass` (not a rational multiple of one form) | guard |
| irrational ratio (`sin x + sin(a·x)`, `a` a parameter) | refused, `outOfClass` | guard |
| a parameter-dependent slope `a` | accepted; specialization `a = 0` is not claimed (TP-S3 needs `κ` a field hom, so `κ a ≠ 0`) | TP-S3, TP-S3A |
| `1 + cos θ₀ = 0` (the chart's excluded point) | impossible as an element of `L` (TP-S0b: it forces `θ₀′ = 0`); in the germ model it is a pole of `t`, not a zero divisor | TP-S0b |
| degenerate witnesses | none: the stage takes no witness | — |
| inputs outside the call-site shape | TP-S2/TP-S3 hold for any `e`; their hypothesis is only `toTan e = .ok p` (resp. definedness); `pull`'s `x` case and `mult`'s integrality check are unreachable from `toTan` but keep `pull`'s meaning caller-independent (M6, M9b) | statements; §8 |

### 3. Honest-input controls

Every refusal exit has an honest neighbour answered `integral` (Appendix B, G13–G16, G25–G26):
`sin x`, `sin x·cos x`, `1/(2 + cos x)`, `(2 + cos x)^(−2)`, `tan(x/2)`, `sec x`, `sin(a x + b)`,
`1/(a + cos x)`; for the zero-multiple exit (v2), `sin x + sin 2x`. `inTanClass?`'s "no" has the
honest `sin x`, `sin 2x + sin 3x` and the in-class undefined `1/(sin² + cos² − 1)` beside it.

### 4. No unstated signatures

Every stage has a stated lemma (the table above); S2's run is ADR 0039's, with its statements.

### 5. Path coverage

`tanRun`: `toTan = .error why` → `refused why` (TP-S8a/b: `front = none` or `bareX` →
`outOfClass`; `pull = none` → `undefined`); `toTan = .ok p` → `rischK₀ PD checkTowerS .base g`:
`checkTowerS .base` = `regular` (TP-S4's plan) → `runXK` at level 0 = `baseRunK PD.stage0 g` →
`.int` (checked by `checkOkK`) or `.internalError` (excluded by `PD_total`) → certificate check →
`integral` (TP-S4). End-to-end: the corpus run (§ "Reach") flows every answered entry through
every step; the guards G1–G6 check `g` exactly.

### 6. Stand-ins

None. The reach run computes everything from the integrand.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| `x` outside a trig node is read as `t` | `inTanClass_of_toTan`, `inTanClass?_iff`, `pull_eval` |
| a trig argument is the zero multiple of `θ₀` (review H-1) | `inTanClass_of_toTan`, `toTan_outOfClass_iff` |
| a trig argument is not affine | `linT_iff`, `inTanClass_of_toTan` |
| a ratio is irrational or the shifts disagree | `ratOf?_spec`, `inTanClass_of_toTan` |
| `θ₀` is not in `T.A` (the generator is not a node) | `qgcd_spec`, `pull_eval` |
| `1 + cos θ₀ = 0`, so `t` is undefined | `TrigFns.half_angle`, `pull_eval` |
| `t` is algebraic over the constants, so `φ` does not exist | `pull_eval` |
| a denominator of `g` vanishes at `t` | `pull_eval` |
| the scale `t′` is wrong or zero | `TrigFns.half_angle`, `pull_eval` |
| `sin nθ₀`, `cos nθ₀` (multiples, negatives) wrong | `TrigFns.zero_neg`, `pull_eval` |
| S2's answer read in the wrong field | `tanRun_sound` |
| the answer is `unknown`, `invalidTower` or `notElementary` | `tanRun_total` |
| an `e` in the class is refused | `toTan_complete`, `toTan_outOfClass_iff`, `toTan_undefined_iff` |
| a refusal's reason is false of `e` | `toTan_outOfClass_iff`, `toTan_undefined_iff`, `tanRun_completeOn` |
| the class is not decidable on the input alone | `inTanClass?_iff`, `toTan_outOfClass_iff` |
| `cos`'s derivative law fails in a model | `TrigFns.deriv_C` |
| no realization exists | `tanRun_nonvacuous`, `exists_indep_complex` |
| parameters specialized to dependent values | `tanRun_sound_indepFQ` |

Command and output (run from `~/scratch/wt-adr53`, v2):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0053-tan-pullback.md \
    --section "7. Failure-site table" --draft ~/scratch/adr53/Draft.lean --root .
ok   row `x` outside a trig node is read as `t`: inTanClass_of_toTan, pull_eval
ok   row a trig argument is the zero multiple of `θ₀` (review H-1): inTanClass_of_toTan, toTan_outOfClass_iff
ok   row a trig argument is not affine: linT_iff, inTanClass_of_toTan
ok   row a ratio is irrational or the shifts disagree: inTanClass_of_toTan
ok   row `θ₀` is not in `T.A` (the generator is not a node): qgcd_spec, pull_eval
ok   row `1 + cos θ₀ = 0`, so `t` is undefined: TrigFns.half_angle, pull_eval
ok   row `t` is algebraic over the constants, so `φ` does not exist: pull_eval
ok   row a denominator of `g` vanishes at `t`: pull_eval
ok   row the scale `t′` is wrong or zero: TrigFns.half_angle, pull_eval
ok   row `sin nθ₀`, `cos nθ₀` (multiples, negatives) wrong: TrigFns.zero_neg, pull_eval
ok   row S2's answer read in the wrong field: tanRun_sound
ok   row the answer is `unknown`, `invalidTower` or `notElementary`: tanRun_total
ok   row an `e` in the class is refused: toTan_complete, toTan_outOfClass_iff, toTan_undefined_iff
ok   row a refusal's reason is false of `e`: toTan_outOfClass_iff, toTan_undefined_iff, tanRun_completeOn
ok   row the class is not decidable on the input alone: toTan_outOfClass_iff
ok   row `cos`'s derivative law fails in a model: TrigFns.deriv_C
ok   row no realization exists: tanRun_nonvacuous, exists_indep_complex
ok   row parameters specialized to dependent values: tanRun_sound_indepFQ
failure-site check passed (18 rows, draft /home/claude/scratch/adr53/Draft.lean)
exit 0
```

**A gap in the checker (found in v2; reported, not changed: the checker is trust base).** Its
identifier pattern (`IDENT`, `scripts/check_failure_sites.py:25`) excludes `?`, which Lean allows in
names, so a backticked `inTanClass?_iff` is skipped silently, neither counted nor checked for
existence (row 1's output lists only two of its three names). The row "the class is not decidable
on the input alone" therefore also cites `toTan_outOfClass_iff`, and `inTanClass?_iff`'s declaration
is checked by hand: `grep -n "^theorem inTanClass?_iff" Draft.lean` → line 595.

**v3 (the re-review's L-2; with the main session, the lead).** The same gap skips `ratOf?_spec`
(row "a ratio is irrational or the shifts disagree", whose output lists only
`inTanClass_of_toTan`), and it hides forged names: with `inTanClass?_iffZZ` and `ratOf?_specZZ` in
place of the real names the check still passes, exit 0 (the re-review). A row whose only citation
contains `?` fails as "names no theorem", so the gap hides only extra citations. Every row of this
table also cites a name without `?`; both `?`-names are declared (`grep -n "^theorem <name>"` on
v3's `Draft.lean`: `inTanClass?_iff` line 598, `ratOf?_spec` line 441).

### 8. Mutation table (the shared harness)

Spec `notes/decisions/0053-mutants.json` (v2: 24 mutants, no helpers: the draft proves nothing, so
nothing is `sorry`'d beyond the statements). Command, under the memory cap (run 2026-11-22 while
another session's local-CI gate shared the machine):

```
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr53/mutants.json \
  --root ~/scratch/wt-adr53 --timeout 900 --memory-max 12288 --strict-listings
```

Its printed table (exit 0):

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (65.0 s, peak 4871 MB)
M1 s1 without the factor 2: 7 #guard failures, 0 other errors -> caught
M2 c1 with the wrong sign: 4 #guard failures, 0 other errors -> caught
M3 cos addition law with +: 1 #guard failures, 0 other errors -> caught
M4 no parity for negative multiples: 1 #guard failures, 0 other errors -> caught
M5 ratioTo drops the shift check: 3 #guard failures, 0 other errors -> caught
M6 mult accepts non-integer multiples: 0 #guard failures, 0 other errors -> survives (equivalent: mult is reached only from pull inside toTan, after front: the ratios are a nonempty list of nonzero rationals (head? succeeded; ratioTo refuses r = 0, review H-1), so TP-S1c (qgcd_spec) applies and every ratio is an integer multiple of q = qgcd rs. mult's ratio for a node is one of them (the same linT and ratioTo on the same argument), so m.den = 1 always holds there. The check keeps pull's own meaning independent of the caller.)
M7 pull inverts zero: 1 #guard failures, 0 other errors -> caught
M8 pull takes negative powers of zero: 1 #guard failures, 0 other errors -> caught
M9 bareX misses a bare x: 3 #guard failures, 0 other errors -> caught
M9b pull reads x outside a trig node as t: 0 #guard failures, 0 other errors -> survives (equivalent: pull does not descend into trig arguments, so its x case is reached only for an x outside every trig node, which toTan's bareX check refuses (outOfClass) before pull runs (M9 and M22 are caught). The case keeps pull's own meaning independent of the caller.)
M10 toTan without the scale q·a₀: 1 #guard failures, 0 other errors -> caught
M11 toTan accepts a₀ = 0: 0 #guard failures, 0 other errors -> survives (equivalent: with a₀ = 0 every form's ratio is r = ratOf?(a/0) = ratOf? 0 = 0 (a/0 = 0 in a field), which ratioTo refuses (r ≠ 0, review H-1), so front fails at mapM ratioTo for every input: the a₀ = 0 check is implied. Machine-checked by the guards on sin 0 (the form (0, 0)) and sin 2 (the form (0, 2)), refused with and without the check (review L-5: v1's reason placed sin 2's refusal at q = 0).)
M12 qgcd with lcm of numerators: 28 #guard failures, 0 other errors -> caught
M13 qgcd with gcd of denominators: 3 #guard failures, 0 other errors -> caught
M14 linT drops the constant factor: 11 #guard failures, 0 other errors -> caught
M15 linT inverts zero: 1 #guard failures, 0 other errors -> caught
M16 ratOf? without the final check: 1 #guard failures, 0 other errors -> caught
M17 trigArgs skips cos nodes: 9 #guard failures, 0 other errors -> caught
M18 toTan uses the first ratio, not the gcd: 2 #guard failures, 0 other errors -> caught
M19 ratioTo accepts a zero ratio: 5 #guard failures, 0 other errors -> caught
M20 toTan reports undefined as outOfClass: 2 #guard failures, 0 other errors -> caught
M21 inTanClass? ignores bareX: 1 #guard failures, 0 other errors -> caught
M22 toTan skips the bareX check: 2 #guard failures, 0 other errors -> caught
M23 front without the q = 0 check: 0 #guard failures, 0 other errors -> survives (equivalent: front's ratios are a nonempty list (head? succeeded) of nonzero rationals (ratioTo's r ≠ 0), so qgcd rs > 0 (TP-S1c) and the q = 0 check never fires; it keeps front's meaning independent of qgcd_spec.)
summary: 20 caught, 4 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Changes from v1's spec (18 mutants; 16 caught, M6 and M11 equivalent, exit 0):**
- **M5**, **M9**: retargeted to v2's code. M5's `old` now includes `r ≠ 0`. v1's M9 (`pull` reads
  `x` as `t`) became **M9b**, now equivalent: the class check `bareX` runs first. The new **M9**
  mutates `bareX` itself (caught).
- **New, caught:** **M19** removes H-1's check (`ratioTo` accepts `r = 0`; 5 guards fail, the
  zero-multiple guards among them); **M20** reports `undefined` as `outOfClass`; **M21**
  `inTanClass?` ignores `bareX`; **M22** `toTan` skips the `bareX` check.
- **New, equivalent:** **M23** (`front`'s `q = 0` check, implied once ratios are nonzero).
- **Reasons corrected:** M6 now cites the nonzero ratios (H-1); M11's places the refusal at
  `ratioTo`'s `r ≠ 0`, with the `sin 0` guards (review L-5).

**Meanings are not mutated.** `TrigFns`, `ExprT.eval`/`Defined`, `TanResult.Holds`, `TanValid`,
`TanRefuse.Meaning`, `TanCompleteOn` and TD8's class are Prop-valued or non-executable, and every
statement is `sorry` in the draft, so the proofs-on mode (checklist item 8, rule 8) would catch
nothing. They are for the review and for the build's statement check (`Test/Adr53Statements.lean`,
with negative controls perturbing each of them).
As the re-review asks, those controls include `.undefined ↦ True` in `Meaning` and
`TanCompleteOn` with a field dropped (ADR 0052's P5/P6/P10/P11).

**v3 re-run** (the same spec and command, `--strict-listings`, `~/scratch/adr53/mutants_v3.out`):
20 caught, 4 equivalent (M6, M9b, M11, M23, the same reasons), exit 0; BASE 0 `#guard` failures
(56.6 s, peak 4,872 MB). The only differences from v2 are one more failing guard for M1 (8), M7
(2), M12 (29) and M20 (3): v3's new guard `tanRun eU` refusing `undefined`.

### 9. Corpus reach

§ "Reach through Lean": `tanRun` itself, compiled, on every translated entry.

### 10. Non-vacuity

TP-S7 (a realization exists for every computed problem, in the germ field, at every `z₀` and every
`κ : K →+* ℂ`) and TP-S7b (independent complex values exist, so `κ : FQ k →+* ℂ` exists); failure-site
row "no realization exists".

### 11. Routing conservativity

Not a routing change: `tanRun` is a new entry point, called by no router. Routing it (beside the
trig route, which answers non-parametric trig over `ℚ(i)`) is a later ADR, with the guard.

### 12. Negative controls are non-vacuous

Each refused control differs from an honest, answered input in one place: `x·sin x` from `sin x`;
`sin(x²)` from `sin x`; `sin x + sin(x + 1)` from `sin x + sin(2x)`; `sin x + sin(0·x)` from `sin x + sin(2·x)` (v2); `1/(sin²+cos²−1)` from
`(sin²+cos²−1)²` (answered); `sin x + sin(a x)` from `sin(a x + b)`; `sin 2` from `sin(2x)`.

### 13. Implementations of a level's questions

None: the stage implements no level's questions; it calls S2's run at level 0, whose questions ADR
0039/0044 implement.

### 14. Statement check in ci.yml

At the build: `Test/Adr53Statements.lean` with its negative-control script, in `fullsuite.sh` and
`ci.yml` in the same merge.

## Commands run (2026-11-21; v2 re-runs 2026-11-22)

All Lean compiles ran under the memory cap (the lead, 2026-11-21). Outputs are in `~/scratch/adr53/`.

```
# the build of the branch (the definitions, and speccorpus with its new mode `tanp`)
cd ~/scratch/wt-adr53
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 lake build Risch speccorpus                      # main_build.out: exit 0
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 lake build speccorpus                            # exe_build.out: exit 0

# the draft (Appendix A): 0 errors, 14 `declaration uses 'sorry'`
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -- \
  nice -n 19 lake env lean ~/scratch/adr53/Draft.lean          # draft_compile.out

# the draft and the tests (Appendix B): 41 #guards, 0 errors; 56 s, peak 4.9 GB
cat Draft.lean TestsBody.lean > DraftTests.lean
timeout 1200 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -- \
  nice -n 19 lake env lean ~/scratch/adr53/DraftTests.lean     # tests.out

# the failure-site check (§7): exit 0, 14 rows
python3 scripts/check_failure_sites.py notes/decisions/0053-tan-pullback.md \
  --section "7. Failure-site table" --draft ~/scratch/adr53/Draft.lean --root .

# the mutation table (§8): first without listings (mutants.out: exit 1, survivors M6, M11),
# then with M6 and M11 listed as equivalent (mutants2.out: exit 0)
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr53/mutants.json \
  --root ~/scratch/wt-adr53 --timeout 900 --memory-max 12288 [--strict-listings]

# reach (§ "Reach through Lean"); no lock (correctness mode), nice 19, per entry 6 GB RSS
cd ~/scratch/adr53/reach
nice -n 19 ~/venvs/risch/bin/python -I t1.py                  # translator -> t_entries.json
systemd-run --user --scope -q -p MemoryMax=40G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 ~/venvs/risch/bin/python -I t2.py 60 6 > t2.out   # 60 s, 6 at a time; exit 0
systemd-run --user --scope -p MemoryMax=40G -p MemorySwapMax=0 -p OOMPolicy=continue \
  nice -n 19 python3 t3.py 300 6 > t3.out                     # 24 sampled timeouts at 300 s
systemd-run --user --scope -q -p MemoryMax=40G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 ~/venvs/risch/bin/python -I t4.py 300 6 > t4.out  # the same 24, `tanpg` (toTan only)
```

v2 (2026-11-22), the same commands on the v2 draft and branch, plus:

```
nice -n 19 ~/venvs/risch/bin/python -I t1.py; cmp t_entries.json t_entries_v1.json   # identical
systemd-run … -I t6.py 60 6    # `tanpc` (inTanClass?) on all 5,972: 5,972 true; exit 0
systemd-run … -I t5.py 60 6    # `tanp` on v1's 4,542 answered: 4,517 integral, 25 timeouts; exit 0
systemd-run … -I t7.py 300 6   # those 25 at 300 s: 25 integral; exit 0
# draft: 0 errors, 18 sorry; draft + tests: 57 #guards, exit 0, 53 s, 4.2 GB;
# mutation (strict): 20 caught, 4 equivalent, exit 0
```

v3 (2026-11-22), after the sign-off (L-1, L-3): the same commands on the v3 draft and branch.

```
lake build Risch.TanP.Defs speccorpus                          # main_build.out: exit 0
lake env lean DraftTests.lean   # tests.out: 0 errors, 18 sorry (the statements), 58 #guards,
                                # TanCompleteOn.mono proved; exit 0
check_failure_sites.py …        # failure_sites_v3.out: 18 rows ok, exit 0 (the same rows as v2)
mutate_common.py … --strict-listings   # mutants_v3.out: 20 caught, 4 equivalent, exit 0
```

## Appendix A: the Lean draft v3 (`~/scratch/adr53/Draft.lean`, verbatim)

```lean
import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ

/-!
# ADR 0053 (draft v2): the tan-pullback stage, definitions

**Draft, not signed off.** Parametric trigonometric integrands that are rational functions of
`sin` and `cos` of rational multiples of one affine form `a·x + b` (`a ≠ 0`; `a, b` in a
`ConstSpan` field `K`, in particular ADR 0047's `FQ k = ℚ(c₀, …, c_k)`), with `x` nowhere else.
The run pulls the integrand back along `t = tan(θ₀/2)`, `θ₀ = q·(a·x + b)` (`q` the gcd of the
multiples), to `g ∈ K(t)` with `f = g(t)·t′`, and answers with S2's run on the base level
(`rischK₀` over `K`, ADR 0039; ADR 0044's parameters `PD`). No `i` is needed: `sin θ₀` and
`cos θ₀` are `2t/(1+t²)` and `(1−t²)/(1+t²)`, and `sin nθ₀`, `cos nθ₀` follow by the addition
laws.

- TD1 `ExprT`: the input language (ADR 0018's `ExprK` without `exp`/`log`, with `sin`, `cos`).
- TD2 `TrigFns`: `sin` and `cos` in a differential field (derivatives, addition laws, `S² + C² = 1`
  on an additive subgroup `A`); `ExprT.eval`, `ExprT.Defined`.
- TD3 `linT`, `ratOf?`, `qgcd`: affine forms, rational ratios over `ConstSpan`, the generator.
- TD4 `scn`, `pull`: the pullback to `K(t)` (`LvlK K 0`, `t` read as `x`).
- TD5 `front`, `bareX`, `inTanClass?`, `TanRefuse`, `TanProblem`, `toTan`: the class check and
  the problem, computed from `e` (rule 9c: no witness is supplied); a refusal has a typed reason.
- TD6 `TanResult`, `tanRun`: the run.
- TD7 `TanResult.Holds`, `TanValid`, `TanRefuse.Meaning`: what an answer and a refusal mean
  (ADR 0044's P-D7 with `TrigFns` in place of `ExpLog`; ADR 0052's A-D3 for the reasons).
- TD8 `Affine`, `RatTrig`, `InTanClass`: the precondition, stated without the run's functions.
- TD9 `TanCompleteOn`: ADR 0052's `CompleteOn` (A-D6) in this stage's realizations.
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run
open scoped Differential

universe u

/-! ## TD1: the input language -/

/-- **TD1.** Expressions in `x` over constants `K` with `sin` and `cos`. -/
inductive ExprT (K : Type) where
  | x
  | cst (c : K)
  | add (a b : ExprT K)
  | mul (a b : ExprT K)
  | neg (a : ExprT K)
  | inv (a : ExprT K)
  | zpow (a : ExprT K) (k : ℤ)
  | sin (a : ExprT K)
  | cos (a : ExprT K)
  deriving DecidableEq

namespace ExprT

variable {K : Type}

/-- **TD1 (sugar, untrusted front end).** `tan a = sin a · (cos a)⁻¹`. -/
def tan (a : ExprT K) : ExprT K := .mul (.sin a) (.inv (.cos a))
/-- `cot a = cos a · (sin a)⁻¹`. -/
def cot (a : ExprT K) : ExprT K := .mul (.cos a) (.inv (.sin a))
/-- `sec a = (cos a)⁻¹`. -/
def sec (a : ExprT K) : ExprT K := .inv (.cos a)
/-- `csc a = (sin a)⁻¹`. -/
def csc (a : ExprT K) : ExprT K := .inv (.sin a)

/-- **TD1.** The arguments of the `sin`/`cos` nodes (pre-order, with repetitions; nested trig
nodes inside an argument are listed too). -/
def trigArgs : ExprT K → List (ExprT K)
  | .x | .cst _ => []
  | .add a b | .mul a b => trigArgs a ++ trigArgs b
  | .neg a | .inv a | .zpow a _ => trigArgs a
  | .sin a | .cos a => a :: trigArgs a

end ExprT

/-! ## TD2: the meaning of `sin` and `cos` -/

/-- **TD2. `sin` and `cos` in a differential field `L`**, on an additive subgroup `A` of
arguments: `sin`'s derivative law, the addition laws and `S² + C² = 1`. (`cos`'s derivative law
`(C a)′ = −a′·S a` follows in characteristic `0` (TP-S0c, review L-2), as do `S 0 = 0`, `C 0 = 1`,
the parity laws and the half-angle forms; the derivative laws alone do not fix `S (2a)`.) -/
structure TrigFns (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  S : L → L
  C : L → L
  deriv_S : ∀ a ∈ A, (S a)′ = a′ * C a
  S_add : ∀ a ∈ A, ∀ b ∈ A, S (a + b) = S a * C b + C a * S b
  C_add : ∀ a ∈ A, ∀ b ∈ A, C (a + b) = C a * C b - S a * S b
  pyth : ∀ a ∈ A, S a ^ 2 + C a ^ 2 = 1

namespace ExprT

variable {K : Type} [Field K] {L : Type u} [Field L] [Differential L]

/-- **TD2.** The value of `e` at `X`, constants through `σ`, `sin`/`cos` through `T`. -/
def eval (σ : K →+* L) (T : TrigFns L) (X : L) : ExprT K → L
  | .x => X
  | .cst c => σ c
  | .add a b => eval σ T X a + eval σ T X b
  | .mul a b => eval σ T X a * eval σ T X b
  | .neg a => -eval σ T X a
  | .inv a => (eval σ T X a)⁻¹
  | .zpow a k => eval σ T X a ^ k
  | .sin a => T.S (eval σ T X a)
  | .cos a => T.C (eval σ T X a)

/-- **TD2.** `e` is defined at `X`: no inverse (or negative power) of `0`, every trig argument
in `T.A`. This is definedness **as an element of `L`**: in TP-S7's model, the field of meromorphic
germs at `z₀`, it means "defined as a meromorphic germ", not "finite at `z₀`" (`1/(1 + cos x)` is
defined in every model, though it has a pole at `x = π`; review L-3). -/
def Defined (σ : K →+* L) (T : TrigFns L) (X : L) : ExprT K → Prop
  | .x | .cst _ => True
  | .add a b | .mul a b => Defined σ T X a ∧ Defined σ T X b
  | .neg a => Defined σ T X a
  | .inv a => Defined σ T X a ∧ eval σ T X a ≠ 0
  | .zpow a k => Defined σ T X a ∧ (k < 0 → eval σ T X a ≠ 0)
  | .sin a | .cos a => Defined σ T X a ∧ eval σ T X a ∈ T.A

end ExprT

/-! ## TD3: affine forms, rational ratios, the generator -/

section Front

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD3.** `a·x + b` for an expression built from `x`, constants, `+`, `−`, `·` by a constant
and the inverse of a nonzero constant (ADR 0022's `linK`, over `K`); `none` otherwise. -/
def linT : ExprT K → Option (K × K)
  | .x => some (1, 0)
  | .cst c => some (0, c)
  | .add a b => do let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b; pure (a₁ + a₂, b₁ + b₂)
  | .neg a => do let (a₁, b₁) ← linT a; pure (-a₁, -b₁)
  | .mul a b => do
      let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none
  | .inv a => do let (a₁, b₁) ← linT a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none
  | _ => none

/-- **TD3.** `c` as a rational, if it is one: the candidate read from `ConstSpan`'s frame of the
family `[1]` (`frame [1] c = r • frame [1] 1` when `c = r`), then checked by `(r : K) = c`. -/
def ratOf? (c : K) : Option ℚ :=
  let w := ConstSpan.frame [(1 : K)] 1
  let v := ConstSpan.frame [(1 : K)] c
  match (List.finRange (ConstSpan.width [(1 : K)])).find? (fun j => w j ≠ 0) with
  | none => none
  | some j =>
    let r := v j / w j
    if (r : K) = c then some r else none

/-- **TD3.** The positive gcd of a list of rationals (`gcd` of numerators over `lcm` of
denominators; `0` for the empty or all-zero list). Every `r` is an integer multiple of it, and it
is an integer combination of them. -/
def qgcd (rs : List ℚ) : ℚ :=
  ((rs.foldl (fun (g : ℕ) r => Nat.gcd g r.num.natAbs) 0 : ℕ) : ℚ) /
    ((rs.foldl (fun (l : ℕ) r => Nat.lcm l r.den) 1 : ℕ) : ℚ)

/-- **TD3.** The ratio of the form `(a, b)` to `(a₀, b₀)`: `r ≠ 0` with `a = r·a₀`, `b = r·b₀`.
A zero ratio (the argument `0·θ₀`, a constant) is refused, as TD8's `r ≠ 0` (review H-1). -/
def ratioTo (a₀ b₀ : K) (ab : K × K) : Option ℚ := do
  let r ← ratOf? (ab.1 / a₀)
  if r ≠ 0 ∧ ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none

/-! ## TD4: the pullback to `K(t)` -/

/-- `t`, read as level 0's `x`. -/
abbrev tT : LvlK K 0 := LvlK.x 0

/-- **TD4.** `sin θ₀ = 2t/(1+t²)`. -/
def s1 : LvlK K 0 := 2 * tT / (1 + tT ^ 2)
/-- **TD4.** `cos θ₀ = (1−t²)/(1+t²)`. -/
def c1 : LvlK K 0 := (1 - tT ^ 2) / (1 + tT ^ 2)

/-- **TD4.** `(sin nθ₀, cos nθ₀)` for `n ≥ 0`, by the addition laws. -/
def scNat : ℕ → LvlK K 0 × LvlK K 0
  | 0 => (0, 1)
  | n + 1 => let p := scNat n; (p.1 * c1 + p.2 * s1, p.2 * c1 - p.1 * s1)

/-- **TD4.** `(sin nθ₀, cos nθ₀)` for `n ∈ ℤ` (parity for `n < 0`). -/
def scn (n : ℤ) : LvlK K 0 × LvlK K 0 :=
  if 0 ≤ n then scNat n.toNat else let p := scNat (-n).toNat; (-p.1, p.2)

/-- **TD4.** The multiple `n` with `arg = n·θ₀`, `θ₀ = q·(a₀x + b₀)`. -/
def mult (q : ℚ) (a₀ b₀ : K) (arg : ExprT K) : Option ℤ := do
  let ab ← linT arg
  let r ← ratioTo a₀ b₀ ab
  let m := r / q
  if m.den = 1 then pure m.num else none

/-- **TD4. The pullback** of a `TD8`-shaped expression to `K(t)`: `x` outside a trig node, a
trig argument that is not a multiple of `θ₀`, or an inverse of `0` gives `none`. -/
def pull (q : ℚ) (a₀ b₀ : K) : ExprT K → Option (LvlK K 0)
  | .x => none
  | .cst c => some (LvlK.const c)
  | .add a b => do pure ((← pull q a₀ b₀ a) + (← pull q a₀ b₀ b))
  | .mul a b => do pure ((← pull q a₀ b₀ a) * (← pull q a₀ b₀ b))
  | .neg a => do pure (-(← pull q a₀ b₀ a))
  | .inv a => do
      let v ← pull q a₀ b₀ a
      if v = 0 then none else pure v⁻¹
  | .zpow a k => do
      let v ← pull q a₀ b₀ a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | .sin a => do pure (scn (← mult q a₀ b₀ a)).1
  | .cos a => do pure (scn (← mult q a₀ b₀ a)).2

/-! ## TD5: the class check and the problem -/

/-- **TD5. The front half:** the first trig argument's form `(a₀, b₀)` (`a₀ ≠ 0`), every
argument's nonzero rational ratio to it (both coordinates), and `q` their gcd. No `K(t)`
arithmetic. -/
def front (e : ExprT K) : Option (ℚ × K × K) := do
  let forms ← e.trigArgs.mapM linT
  let (a₀, b₀) ← forms.head?
  if a₀ = 0 then none
  let rs ← forms.mapM (ratioTo a₀ b₀)
  let q := qgcd rs
  if q = 0 then none
  pure (q, a₀, b₀)

/-- **TD5.** `x` occurs outside every trig node. -/
def bareX : ExprT K → Bool
  | .x => true
  | .cst _ => false
  | .add a b | .mul a b => bareX a || bareX b
  | .neg a | .inv a | .zpow a _ => bareX a
  | .sin _ | .cos _ => false

/-- **TD5. The class, decided on the input alone** (ADR 0052's R1; review M-1): TP-S9
`inTanClass?_iff`. -/
def inTanClass? (e : ExprT K) : Bool := (front e).isSome && !bareX e

/-- **TD5. Why the run refused** (review M-1; meanings: `TanRefuse.Meaning`, TD7). -/
inductive TanRefuse where
  | outOfClass
  | undefined
  deriving DecidableEq, Repr

/-- **TD5.** The problem `toTan` computes from `e` (problem data only, rule 9c): the generator
`θ₀ = q·(a₀x + b₀)` and the pulled-back integrand `g = f(t)/t′`, `t′ = q·a₀·(1 + t²)/2`. -/
structure TanProblem (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  q : ℚ
  a₀ : K
  b₀ : K
  g : LvlK K 0

/-- **TD5. `toTan`:** the class check (`front`, `bareX`: `outOfClass`), then the pullback
(`none` there is an inverse of `0` in `K(t)`: `undefined`), and `g`. -/
def toTan (e : ExprT K) : Except TanRefuse (TanProblem K) :=
  match front e with
  | none => .error .outOfClass
  | some (q, a₀, b₀) =>
    if bareX e then .error .outOfClass
    else match pull q a₀ b₀ e with
      | none => .error .undefined
      | some f => .ok ⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩

end Front

/-! ## TD6: the run -/

section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD6.** The stage's answer: S2's answer on the base level for the computed `g`, or a refusal
(claims nothing). -/
inductive TanResult (e : ExprT K) where
  | ran (p : TanProblem K) (hp : toTan e = .ok p) (r : RischResultK (TowerK.base : TowerK K 0) p.g)
  | refused (why : TanRefuse)

/-- **TD6. The run.** -/
def tanRun (e : ExprT K) : TanResult e :=
  match h : toTan e with
  | .error why => .refused why
  | .ok p => .ran p h (rischK₀ PD checkTowerS TowerK.base p.g)

end Run

/-! ## TD7: what an answer means -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TD7. The meaning** in `T` at `X`, the parameters read by `κ : K →+* C` (ADR 0044's P-D7). -/
def TanResult.Holds {e : ExprT K} (κ : K →+* C) (T : TrigFns L) (X : L) : TanResult e → Prop
  | .ran _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) T X)
    | .invalidTower _ => ¬ IsRegularTowerK (TowerK.base : TowerK K 0)
    | .unknown => True
  | .refused _ => True

end Meaning

section Valid

variable {K : Type} [Field K]

open Risch.Analytic in
/-- **TD7. Valid inputs** (ADR 0052's `Valid`, review M-1): `e` is defined in some germ model of
TP-S7's kind (parameters read by some `κ : K →+* ℂ`, any `z₀`, any `TrigFns` on `M z₀`). -/
def TanValid (e : ExprT K) : Prop :=
  ∃ (κ : K →+* ℂ) (z₀ : ℂ) (T : TrigFns (M z₀)), e.Defined ((algebraMap ℂ (M z₀)).comp κ) T (X z₀)

variable [CharZero K]

/-- **TD7. What a refusal reason claims about `e`**, for a run on the scope `S` (ADR 0052's A-D3:
only the scope reason mentions `S`): `outOfClass`, that `e` is outside `S`; `undefined`, that `e`
is defined in no germ model. `undefined` does not mention `S` (re-review L-1), so
`TanCompleteOn` is monotone in `S` (test `TanCompleteOn.mono`). -/
def TanRefuse.Meaning (S : ExprT K → Prop) (e : ExprT K) : TanRefuse → Prop
  | .outOfClass => ¬ S e
  | .undefined => ¬ TanValid e

end Valid

/-! ## TD8: the precondition, without the run's functions -/

section Class

variable {K : Type} [Field K]

/-- **TD8.** `a` is the affine form `α·x + β`, syntactically (ADR 0022's `linK` shapes). -/
inductive Affine : ExprT K → K → K → Prop
  | x : Affine .x 1 0
  | cst (c : K) : Affine (.cst c) 0 c
  | add {a b α₁ β₁ α₂ β₂} : Affine a α₁ β₁ → Affine b α₂ β₂ → Affine (.add a b) (α₁ + α₂) (β₁ + β₂)
  | neg {a α β} : Affine a α β → Affine (.neg a) (-α) (-β)
  | mulL {a b β₁ α₂ β₂} : Affine a 0 β₁ → Affine b α₂ β₂ → Affine (.mul a b) (β₁ * α₂) (β₁ * β₂)
  | mulR {a b α₁ β₁ β₂} : Affine a α₁ β₁ → α₁ ≠ 0 → Affine b 0 β₂ →
      Affine (.mul a b) (α₁ * β₂) (β₁ * β₂)
  | inv {a β} : Affine a 0 β → β ≠ 0 → Affine (.inv a) 0 β⁻¹

/-- **TD8.** `e` is a rational expression over `K` in `sin` and `cos` of rational multiples of
`θ = α·x + β`, with `x` nowhere else. -/
inductive RatTrig (α β : K) : ExprT K → Prop
  | cst (c : K) : RatTrig α β (.cst c)
  | add {a b} : RatTrig α β a → RatTrig α β b → RatTrig α β (.add a b)
  | mul {a b} : RatTrig α β a → RatTrig α β b → RatTrig α β (.mul a b)
  | neg {a} : RatTrig α β a → RatTrig α β (.neg a)
  | inv {a} : RatTrig α β a → RatTrig α β (.inv a)
  | zpow {a} (k : ℤ) : RatTrig α β a → RatTrig α β (.zpow a k)
  | sin {a} (r : ℚ) : r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.sin a)
  | cos {a} (r : ℚ) : r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.cos a)

variable [CharZero K]

/-- **TD8. The stage's class:** some `θ = α·x + β` with `α ≠ 0` such that `e` is rational in
`sin`, `cos` of rational multiples of `θ`, with at least one trig node. -/
def InTanClass (e : ExprT K) : Prop :=
  e.trigArgs ≠ [] ∧ ∃ α β : K, α ≠ 0 ∧ RatTrig α β e

end Class

/-! ## TD9: the stage's `CompleteOn` -/

section CompleteOnT

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD9. ADR 0052's `CompleteOn` (A-D6) in this stage's realizations** (review M-1): sound in
every realization in which `e` is defined (TP-S3's), never refuses a valid input in scope `S`,
refuses every invalid input, and every refusal's reason is true of `e` for `S`. ADR 0052's rules
R1–R2 apply: `S` is a predicate on the input alone and `run` a specific computable `def`.
`sound` binds no `[CharZero L]` (A-D6 does): it is derivable, since `algebraMap C L` is injective
and `C` has characteristic 0 (re-review L-3). -/
structure TanCompleteOn (S : ExprT K → Prop) (run : (e : ExprT K) → TanResult e) : Prop where
  sound : ∀ (e : ExprT K) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : K →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (T : TrigFns L) (X : L), X′ = 1 →
    e.Defined ((algebraMap C L).comp κ) T X → (run e).Holds κ T X
  total : ∀ e, TanValid e → S e → ∀ why, run e ≠ .refused why
  refused_of_invalid : ∀ e, ¬ TanValid e → ∃ why, run e = .refused why
  refused_meaning : ∀ e why, run e = .refused why → why.Meaning S e

end CompleteOnT

end Risch.TanP


/-! # ADR 0053 (draft v2): the statements

Each is `sorry` in the draft; the proof plan is in its docstring. -/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF
open scoped Differential

universe u

/-! ## TP-S0: `TrigFns`'s derived laws (proof helpers, no new meaning) -/

section TrigLaws

variable {L : Type u} [Field L] [Differential L] [CharZero L] (T : TrigFns L)

/-- **TP-S0a.** `S 0 = 0`, `C 0 = 1`, parity. *Plan: the addition laws at `(0, 0)` and
`(a, −a)` with `S² + C² = 1` (the only solution of `S0 = 2·S0·C0`, `C0 = C0² − S0²`,
`S0² + C0² = 1` is `(0, 1)`).* -/
theorem TrigFns.zero_neg (a : L) (ha : a ∈ T.A) :
    T.S 0 = 0 ∧ T.C 0 = 1 ∧ T.S (-a) = -T.S a ∧ T.C (-a) = T.C a := by
  sorry

/-- **TP-S0b. The half-angle form.** If `a ∈ A`, `a′ ≠ 0`, then `1 + C a ≠ 0`, and with
`t = S a / (1 + C a)`: `1 + t² ≠ 0`, `S a = 2t/(1+t²)`, `C a = (1−t²)/(1+t²)`,
`t′ = a′·(1 + t²)/2`. *Plan: `C a = −1` forces `S a = 0` (`S² + C² = 1`), then
`0 = (S a)′ = a′·C a = −a′`; the rest is field algebra and the derivative laws (`deriv_S`,
TP-S0c).* -/
theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) (ha' : a′ ≠ 0) :
    1 + T.C a ≠ 0 ∧
      (let t := T.S a / (1 + T.C a)
       1 + t ^ 2 ≠ 0 ∧ T.S a = 2 * t / (1 + t ^ 2) ∧ T.C a = (1 - t ^ 2) / (1 + t ^ 2) ∧
         t′ = a′ * (1 + t ^ 2) / 2) := by
  sorry

/-- **TP-S0c. `cos`'s derivative law** (review L-2: no longer a field of `TrigFns`). *Plan:
differentiate `S² + C² = 1`: `2C·(C′ + a′S) = 0`; if `C a ≠ 0`, done; if `C a = 0`, then
`S a² = 1`, so `C (2a) = −1`, `S (2a) = 0`, and `0 = (S (2a))′ = 2a′·C (2a) = −2a′` gives `a′ = 0`
(characteristic `0`), so both sides are `0`.* -/
theorem TrigFns.deriv_C (a : L) (ha : a ∈ T.A) : (T.C a)′ = -(a′ * T.S a) := by
  sorry

end TrigLaws

/-! ## TP-S1: the front end's readers -/

section Readers

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S1a. `ratOf?` decides rationality** (sound and complete). *Plan: `frame_lin` at `F = [1]`
gives `frame [1] (r·1) = r • frame [1] 1`; `frame_inj` gives `frame [1] 1 ≠ 0`; the final
`(r : K) = c` check gives soundness.* -/
theorem ratOf?_spec (c : K) (r : ℚ) : ratOf? c = some r ↔ c = (r : K) := by
  sorry

/-- **TP-S1b. `linT` reads exactly the affine forms** of TD8. *Plan: induction on `e`; `Affine`'s
`mulL`/`mulR` split as `linT`'s `a₁ = 0` test.* -/
theorem linT_iff (e : ExprT K) (α β : K) : linT e = some (α, β) ↔ Affine e α β := by
  sorry

/-- **TP-S1c. `qgcd`.** For a nonempty list of nonzero rationals, `qgcd rs > 0`, every `r` is an
integer multiple of it, and it is an integer combination of them. *Plan: `Nat.gcd`/`Nat.lcm`
folds; Bézout for the numerators over the common denominator.* -/
theorem qgcd_spec (rs : List ℚ) (hne : rs ≠ []) (h0 : ∀ r ∈ rs, r ≠ 0) :
    0 < qgcd rs ∧ (∀ r ∈ rs, (r / qgcd rs).den = 1) ∧
      ∃ m : List ℤ, m.length = rs.length ∧ qgcd rs = (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum := by
  sorry

end Readers

/-! ## TP-S2: the pullback identity -/

section Pullback

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **TP-S2. The pullback.** If `toTan e = .ok p` and `e` is defined at `X` (`X′ = 1`,
constants `σ` with `(σ c)′ = 0`), then `θ₀ = σ(q·a₀)·X + σ(q·b₀) ∈ T.A`, `1 + C θ₀ ≠ 0`, and with
`t = S θ₀/(1 + C θ₀)` there is a ring hom `φ : K(t) → L` extending `σ` with `φ x = t`, and
`e`'s value is `φ g · t′` with `t′ ≠ 0`. *Plan: `θ₀` is an integer combination of the trig
arguments (TP-S1c), so in `T.A`; `θ₀′ = σ(q·a₀) ≠ 0`; TP-S0b; `t′ ≠ 0`, so `t` is transcendental
over `σ(K)` (a constant field: an algebraic element over constants is constant in characteristic
`0`), which gives `φ` (`Frac`'s lift); induction on `e` with `pull`'s cases, `scn` by the
addition laws and TP-S0a, each `inv` defined since `pull` checked `v ≠ 0` and `φ` is injective.* -/
theorem pull_eval (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) (σ : K →+* L)
    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) (hdef : e.Defined σ T X) :
    let θ₀ := σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀)
    θ₀ ∈ T.A ∧ 1 + T.C θ₀ ≠ 0 ∧
      (let t := T.S θ₀ / (1 + T.C θ₀)
       t′ ≠ 0 ∧ ∃ φ : LvlK K 0 →+* L, (∀ c, φ (LvlK.const c) = σ c) ∧ φ (LvlK.x 0) = t ∧
         e.eval σ T X = φ p.g * t′) := by
  sorry

end Pullback

/-! ## TP-S3: soundness -/

section Sound

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S3. The stage is sound.** For every `κ : K →+* C` (a field hom: the parameters go to
constants algebraically independent over `ℚ`) and every `T`, `X` (`X′ = 1`) at which `e` is
defined, `tanRun e`'s answer holds. No generation hypothesis is needed: the only answer the run
gives is `integral` (TP-S4). *Plan: TP-S2; `B = C⟮t⟯ ⊆ Scaled L s` (`s = (t′)⁻¹`; `ChangeGen`'s
`imageField`, `D`-stable, `L`'s constants) realizes the base level over `K` (`x ↦ t`, `κ`); S2's
soundness of `rischK₀` there (ADR 0039, D6e) gives an elementary integral of `g(t)` over `B`;
`ChangeGen.hasElementaryIntegral_of_changeGen` (`g(t) = s·f`) carries it to `f` over `L`. The
other cases are excluded by TP-S4.* -/
theorem tanRun_sound (e : ExprT K) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined ((algebraMap C L).comp κ) T X) : (tanRun e).Holds κ T X := by
  sorry

/-- **TP-S3A. At independent parameter values** (ADR 0044's P-S9A, over ADR 0047's `FQ k`): for
algebraically independent `γ`, the reading `cᵢ ↦ γᵢ` exists and TP-S3 holds for it.
*Plan: `evalFQ_exists`, then TP-S3.* -/
theorem tanRun_sound_indepFQ (k : ℕ) (e : ExprT (FQ k)) {C L : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L),
        X′ = 1 → e.Defined ((algebraMap C L).comp κ) T X → (tanRun e).Holds κ T X := by
  sorry

end Sound

/-! ## TP-S4 to TP-S10: completeness under the precondition, non-vacuity, refusals -/

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S4. Totality: whenever the problem is computed, the answer is `integral`** (never
`unknown`, `invalidTower` or `notElementary`). *Plan: `checkTowerS .base = .regular`; at level 0
`runXK` is `baseRunK`, which returns only `.int` or `.internalError`; `PD_total` (P-S8) excludes
`internalError` and a failing certificate check (`integrateP_ne_unknown` at `n = 0`).* -/
theorem tanRun_total (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    ∃ c h, tanRun e = .ran p hp (.integral c h) := by
  sorry

/-- **TP-S5. A computed problem means `e` is in the class.** *Plan: TP-S9 (`toTan = .ok` passes
`front` and `¬ bareX`, i.e. `inTanClass? e`).* -/
theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    InTanClass e := by
  sorry

/-- **TP-S6. Completeness under the precondition (⇒).** If `e` is in the class and defined in
some model (constants `σ` with `(σ c)′ = 0`, `X′ = 1`), the problem is computed, so (TP-S4) the
run answers `integral`. *Plan: TP-S9 gives `front e = some (q, a₀, b₀)` and `¬ bareX e`; TP-S1a–c
give the multiples. TP-S2 does not apply (its hypothesis is `toTan e = .ok p`), so the proof uses
a lemma on `pull` itself (review L-1; no new statement for sign-off, counted in T5): for `q`, `a₀`,
`b₀` from `front e`, every subterm `s` of `e` with `pull q a₀ b₀ s = some v` has
`s.eval σ T X = φ v`, with `φ` built from `θ₀` as in TP-S2. So `pull` can fail only at an
`inv`/negative `zpow` of `v = 0`, which `φ` maps to the subterm's value `0`, contradicting
`hdef`.* -/
theorem toTan_complete (e : ExprT K) (he : InTanClass e) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined σ T X) : ∃ p, toTan e = .ok p := by
  sorry

/-- **TP-S7. Non-vacuity** (checklist item 10): for every computed problem and every `κ : K →+* ℂ`,
the germ field `M z₀` (ADR 0037) at any `z₀` carries `TrigFns` at which `e` is defined, with
TP-S3's hypotheses (constants `ℂ`, `(X z₀)′ = 1`). *Plan: `S a = (expAn(i·a) − expAn(−i·a))/(2i)`,
`C a = (expAn(i·a) + expAn(−i·a))/2` on the analytic germs (`expAn_add`, `deriv`); `X_deriv`,
`const_deriv`, `constants`; definedness: TP-S2's `φ` is injective (`t` is a nonconstant germ, so
transcendental over `ℂ`), and `pull` checked every inverted `v ≠ 0`; affine arguments are
analytic.* -/
theorem tanRun_nonvacuous (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p)
    (κ : K →+* ℂ) (z₀ : ℂ) :
    ∃ T : TrigFns (Risch.Analytic.M z₀),
      (∀ c : ℂ, (algebraMap ℂ (Risch.Analytic.M z₀) c)′ = 0) ∧
      (∀ y : Risch.Analytic.M z₀, y′ = 0 → y ∈ (algebraMap ℂ (Risch.Analytic.M z₀)).range) ∧
      (Risch.Analytic.X z₀)′ = 1 ∧
      e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀) := by
  sorry

/-- **TP-S7b. Independent parameter values exist in `ℂ`** (so TP-S3A and TP-S7 are not vacuous
over `FQ k`). *Plan: `ℂ` is uncountable and the algebraic closure of a finitely generated field
over `ℚ` is countable; choose `γᵢ` outside it, inductively.* -/
theorem exists_indep_complex (k : ℕ) : ∃ γ : Fin (k + 1) → ℂ, AlgebraicIndependent ℚ γ := by
  sorry

/-- **TP-S8a. `outOfClass`, exactly** (review M-1: one iff per reason). *Plan: `toTan` refuses
with `outOfClass` exactly when `inTanClass? e = false`; TP-S9.* -/
theorem toTan_outOfClass_iff (e : ExprT K) :
    toTan e = .error .outOfClass ↔ ¬ InTanClass e := by
  sorry

/-- **TP-S8b. `undefined`, exactly:** in the class and defined in no germ model. Stated for
constant fields that embed in `ℂ` (`FQ k`: TP-S7b with `evalFQ_exists`). *Plan (review L-1's
directions): (⇒) `toTan` passed the class check, so `InTanClass e` (TP-S9); a germ model in which
`e` is defined would give `toTan e = .ok _` by TP-S6 (a germ model is one of TP-S6's: `const_deriv`,
`X_deriv`), so `¬ TanValid e`. (⇐) not `outOfClass` by TP-S8a; not `.ok p`, since then TP-S7 at
`hK`'s `κ` gives `TanValid e`; `toTan` has no other result.* -/
theorem toTan_undefined_iff (e : ExprT K) (hK : Nonempty (K →+* ℂ)) :
    toTan e = .error .undefined ↔ InTanClass e ∧ ¬ TanValid e := by
  sorry

/-- **TP-S9. The class is decided on the input alone** (ADR 0052's R1; review M-1), without `K(t)`
arithmetic. *Plan: (⇒) `front`'s readers give `RatTrig`'s witnesses: `α = q·a₀`, `β = q·b₀`, each
node's multiple `r/q` (nonzero, TP-S1c), `Affine` by TP-S1b, `RatTrig` by induction with
`¬ bareX`. (⇐) the witnesses `α`, `β`, `r` determine the forms: TP-S1b gives `linT`, the first
form is `r₀·(α, β)` with `r₀ ≠ 0` so `a₀ ≠ 0`, each ratio to it is `r/r₀ ≠ 0` (TP-S1a), and
`qgcd > 0` (TP-S1c); `RatTrig` has no `x` constructor, so `¬ bareX`.* -/
theorem inTanClass?_iff (e : ExprT K) : inTanClass? e = true ↔ InTanClass e := by
  sorry

/-- **TP-S10. The stage is `CompleteOn` its class** (TD9, ADR 0052's A-D6; review M-1), for
constant fields that embed in `ℂ`. *Plan: `sound` TP-S3; `total` TP-S6 on the germ model `TanValid`
gives, then TP-S4; `refused_of_invalid` TP-S8a/S8b (`¬ TanValid` means outside the class or
`undefined`, since a computed problem is valid by TP-S7); `refused_meaning` TP-S8a, TP-S8b.* -/
theorem tanRun_completeOn (hK : Nonempty (K →+* ℂ)) :
    TanCompleteOn (K := K) InTanClass tanRun := by
  sorry

end Complete

end Risch.TanP
```

## Appendix B: the tests (`~/scratch/adr53/TestsBody.lean`, verbatim; appended to the draft)

```lean

/-! # ADR 0053 (draft v2): tests (Appendix B) -/

namespace Risch.TanP.Tests

open Risch Risch.TanP Risch.S2 Risch.FF

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e : ExprT K} :
    TanResult e → String
  | .ran _ _ r => match r with
    | .integral .. => "integral" | .notElementary => "notElementary"
    | .unknown => "unknown" | .invalidTower _ => "invalidTower"
  | .refused .outOfClass => "outOfClass"
  | .refused .undefined => "undefined"

abbrev E := ExprT ℚ
def X : E := .x
def c (q : ℚ) : E := .cst q
def t : LvlK ℚ 0 := LvlK.x 0
def gOf (e : E) : Option (LvlK ℚ 0) := (toTan e).toOption.map (·.g)
def qOf (e : E) : Option ℚ := (toTan e).toOption.map (·.q)

/-! ## G1–G6: the pulled-back integrand, exactly (`t = tan(θ₀/2)`) -/

-- G1 `sin x`: `g = (2t/(1+t²))·(2/(1+t²))`
#guard gOf (.sin X) == some (4 * t / (1 + t ^ 2) ^ 2)
-- G2 `cos x`: `g = 2(1−t²)/(1+t²)²`
#guard gOf (.cos X) == some (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
-- G3 `sin 2x` beside `sin x` (θ₀ = x): `sin 2θ₀ = 2·s·c`
#guard gOf (.add (.sin X) (.sin (.mul (c 2) X))) ==
  some ((2 * t / (1 + t ^ 2) + 2 * (2 * t / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) *
    (2 / (1 + t ^ 2)))
-- G4 `cos 2x` beside `cos x`: `cos 2θ₀ = c² − s²`
#guard gOf (.add (.cos X) (.cos (.mul (c 2) X))) ==
  some (((1 - t ^ 2) / (1 + t ^ 2) + ((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2) *
    (2 / (1 + t ^ 2)))
-- G5 parity: `sin(−x)`, a negative multiple of the first form
#guard gOf (.add (.cos X) (.sin (.neg X))) ==
  some (((1 - t ^ 2) - 2 * t) / (1 + t ^ 2) * (2 / (1 + t ^ 2)))
-- G6 the scale `t′ = q·a₀·(1+t²)/2`: `sin(3x)` alone (θ₀ = 3x)
#guard gOf (.sin (.mul (c 3) X)) == some (4 * t / (3 * (1 + t ^ 2) ^ 2))

/-! ## G7–G9: the generator -/

-- G7 `sin 2x + sin 3x`: ratios 1, 3/2 to the first form; `q = 1/2` (θ₀ = x, not a node)
#guard qOf (.add (.sin (.mul (c 2) X)) (.sin (.mul (c 3) X))) == some (1 / 2)
-- G8 `sin(x/2) + sin(x/3)`: ratios 1, 2/3; `q = 1/3`
#guard qOf (.add (.sin (.mul (c (1/2)) X)) (.sin (.mul (c (1/3)) X))) == some (1 / 3)
-- G9 `qgcd`
#guard qgcd [2, 3] == 1
#guard qgcd [1/2, 1/3] == 1/6
#guard qgcd [-4, 6] == 2
#guard qgcd [] == 0

/-! ## G10–G12: the readers -/

#guard ratOf? (3/4 : ℚ) == some (3/4)
#guard ratOf? (FQ.fvar 0 0) == none
#guard ratOf? ((5 : ℚ) : FQ 1) == some 5
#guard linT (.mul (c 2) (.add X (c 1)) : E) == some (2, 2)
#guard linT (.mul X X : E) == none
#guard linT (.inv (c 0) : E) == none
#guard linT (.inv (c 4) : E) == some (0, 1/4)
#guard linT (.sin X : E) == none

/-! ## G13–G16: the answer on honest inputs (checklist item 3) -/

#guard kind (tanRun (.sin X)) == "integral"
#guard kind (tanRun (.mul (.sin X) (.cos X))) == "integral"
#guard kind (tanRun (.inv (.add (c 2) (.cos X)))) == "integral"
#guard kind (tanRun (.zpow (.add (c 2) (.cos X)) (-2))) == "integral"
#guard kind (tanRun (ExprT.tan (.mul (c (1/2)) X))) == "integral"
#guard kind (tanRun (ExprT.sec X)) == "integral"
-- zero integrand (`0·sin x`) and a zero power of a zero expression (`(s²+c²−1)²`)
#guard kind (tanRun (.mul (c 0) (.sin X))) == "integral"
#guard gOf (.mul (c 0) (.sin X)) == some 0
#guard kind (tanRun (.zpow (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) 2)) ==
  "integral"

/-! ## G17–G28: every refusal exit, with a deliberately wrong input -/

-- `x` outside a trig node
#guard kind (tanRun (.mul X (.sin X))) == "outOfClass"
-- a nonlinear argument
#guard kind (tanRun (.sin (.mul X X))) == "outOfClass"
-- no trig node
#guard kind (tanRun (c 3)) == "outOfClass"
-- a constant argument (`a₀ = 0`)
#guard kind (tanRun (.sin (c 2))) == "outOfClass"
-- the inverse of zero (`1/(s² + c² − 1)`): undefined
#guard kind (tanRun (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))))) ==
  "undefined"
-- a negative power of zero
#guard kind (tanRun (.zpow (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) (-1))) ==
  "undefined"
-- nested trig
#guard kind (tanRun (.sin (.sin X))) == "outOfClass"
-- two forms with different shifts (`sin x + sin(x + 1)`: same slope, not a rational multiple)
#guard kind (tanRun (.add (.sin X) (.sin (.add X (c 1))))) == "outOfClass"
-- `sin 0` (`a₀ = 0`, `b₀ = 0`): refused at `ratioTo`'s `r ≠ 0` (review L-5, M11's path)
#guard kind (tanRun (.sin (c 0))) == "outOfClass"
#guard front (.sin (c 0) : E) == none

/-! ## G29–G33: the zero multiple (review H-1), in both orders, and through `cos(x − x)` -/

#guard kind (tanRun (.add (.sin X) (.sin (.mul (c 0) X)))) == "outOfClass"
#guard kind (tanRun (.add (.sin (.mul (c 0) X)) (.sin X))) == "outOfClass"
#guard kind (tanRun (.mul (.sin X) (.cos (.add X (.neg X))))) == "outOfClass"
#guard ratioTo (1 : ℚ) 0 (0, 0) == none
-- honest neighbour: `sin x + sin(2·x)` is answered
#guard kind (tanRun (.add (.sin X) (.sin (.mul (c 2) X)))) == "integral"

/-! ## G34–G40: the class decided on the input alone (`inTanClass?`, TP-S9; review M-1) -/

#guard inTanClass? (.sin X : E) == true
#guard inTanClass? (.add (.sin (.mul (c 2) X)) (.sin (.mul (c 3) X)) : E) == true
-- in the class but undefined: `inTanClass?` says yes, the run says `undefined`
#guard inTanClass? (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) : E) == true
#guard inTanClass? (.mul X (.sin X) : E) == false
#guard inTanClass? (.add (.sin X) (.sin (.mul (c 0) X)) : E) == false
#guard inTanClass? (c 3 : E) == false
#guard inTanClass? (.add (.sin X) (.sin (.add X (c 1))) : E) == false
-- `x` outside a trig node is out of class even where the pullback would first meet an undefined
-- inverse (the class check comes first; TP-S8a)
#guard kind (tanRun (.add (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1))))) X)) ==
  "outOfClass"

/-! ## G41–G45: parameters (`FQ 1`: `a = c₀`, `b = c₁`) -/

abbrev F := ExprT (FQ 1)
def a : F := .cst (FQ.fvar 1 0)
def b : F := .cst (FQ.fvar 1 1)

#guard kind (tanRun (.sin (.add (.mul a .x) b))) == "integral"
#guard kind (tanRun (.inv (.add a (.cos .x)))) == "integral"
-- the zero multiple over `FQ 1` (review P4)
#guard kind (tanRun (.add (.sin (.mul a .x)) (.cos (.mul (.cst 0) .x)))) == "outOfClass"
-- an irrational ratio (`sin x + sin(a·x)`)
#guard kind (tanRun (.add (.sin .x) (.sin (.mul a .x)))) == "outOfClass"
-- a shift that is not the same multiple (`sin(a x) + sin(a x + b)`)
#guard kind (tanRun (.add (.sin (.mul a .x)) (.sin (.add (.mul a .x) b)))) == "outOfClass"

/-! ## Re-review L-1: `TanCompleteOn` is monotone in the scope (the fixed counterpart of the
re-review's `not_mono`) -/

theorem TanCompleteOn.mono {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    {S S' : ExprT K → Prop} {run : (e : ExprT K) → TanResult e} (hS : ∀ e, S' e → S e)
    (h : TanCompleteOn S run) : TanCompleteOn S' run where
  sound := h.sound
  total e hv hs := h.total e hv (hS e hs)
  refused_of_invalid := h.refused_of_invalid
  refused_meaning e why hr := by
    have hm := h.refused_meaning e why hr
    cases why with
    | outOfClass => exact fun hs => hm (hS e hs)
    | undefined => exact hm

/-- The re-review's `eU = 1/(sin² x + cos² x − 1)` (guard G-undef): the meaning of its
`undefined` refusal, for the smaller scope `InTanClass e ∧ e ≠ eU` of `not_mono`, no longer
mentions the scope, so the refusal's meaning no longer claims `S' eU`. -/
def eU : E := .inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1))))

example : TanRefuse.undefined.Meaning (fun e => InTanClass e ∧ e ≠ eU) eU ↔ ¬ TanValid eU :=
  Iff.rfl

#guard kind (tanRun eU) == "undefined"

end Risch.TanP.Tests
```
