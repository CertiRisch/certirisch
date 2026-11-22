# ADR 0053: the tan-pullback stage over `K(t)` (parametric trig integrands)

**Status:** **draft v1 (2026-11-21), for the lead's review brief.** Not signed off; no library
code (the definitions are on branch `adr53-tanpull` in `Risch/TanP/Defs.lean` only so that the
reach is measured through the compiled entry point; they are not for merge before sign-off).
- **Number:** reserved on `main` (`ca11199e`, rule 14b).
- **Branch:** `adr53-tanpull` (`~/scratch/wt-adr53`).
- **Lean draft:** Appendix A (`~/scratch/adr53/Draft.lean`, verbatim): the definitions TD1–TD8
  and the statements TP-S0–TP-S8. It compiles: 0 errors, 14 `sorry` (one per statement).
- **Tests:** Appendix B (`~/scratch/adr53/TestsBody.lean`, verbatim): 41 `#guard`s, all passing
  (draft and tests compile in 56 s).
- **Mutation spec:** `notes/decisions/0053-mutants.json` (a copy of `~/scratch/adr53/mutants.json`).

## The lead's decision (2026-11-21), verbatim

> Decision 3: option (c), first: a separate tan-pullback stage over ℚ(c)(t) (6,585 entries;
> reusing S2's log-tower run and the trig route's pullback), with its completeness under the
> precondition stated. The 1,929 producer failures: a separate stage before S2b: a complete Lean
> tower builder (the Risch structure theorems deciding algebraic independence of exp/log terms,
> symbolic powers as exp of log), serving every front end. Order: tan-pullback stage, tower
> builder, then S2b. […] Then draft the tan-pullback stage's ADR; full checklist; stop for my
> review brief.

## Summary

1. **The class.** Integrands over a `ConstSpan` constant field `K` (ADR 0047's `FQ k = ℚ(c₀…c_k)`
   the measured instance; `ℚ`, `QF d`, `NF P` too) that are **rational functions of `sin` and `cos`
   of rational multiples of one affine form `a·x + b`** (`a ≠ 0`), with `x` nowhere else
   (`InTanClass`, TD8, stated syntactically and without the run's functions).
2. **The run** (`tanRun`, TD6), all of it computed from `e` (rule 9c: there is no witness):
   - `toTan` (TD5): the first trig argument's form `(a₀, b₀)`, every argument's ratio to it
     (rational, in both coordinates: `ratOf?` reads rationality through `ConstSpan`'s frame and
     checks it), `q` the gcd of the ratios, so `θ₀ = q·(a₀x + b₀)`;
   - the pullback `pull` (TD4) along `t = tan(θ₀/2)`: `sin θ₀ = 2t/(1+t²)`,
     `cos θ₀ = (1−t²)/(1+t²)`, `sin nθ₀`, `cos nθ₀` by the addition laws; an inverse of `0` in
     `K(t)` refuses (the integrand is undefined);
   - `g = f(t)/t′` with `t′ = q·a₀·(1+t²)/2`, and **S2's run on the base level**:
     `rischK₀ PD checkTowerS .base g` (ADR 0039; ADR 0044's parameters `PD`), unchanged.
3. **What is proved (statements, Appendix A):**
   - **TP-S3 soundness:** in every differential field with `TrigFns` (TD2: derivative laws,
     addition laws, `S² + C² = 1`), constants `C` algebraically closed, parameters read by any
     field hom `κ`, the answer holds where `e` is defined; **TP-S3A** at algebraically independent
     values over `FQ k` (as ADR 0044's P-S9A).
   - **TP-S4 totality:** whenever the problem is computed, the answer is `integral` (never
     `unknown`, `invalidTower` or `notElementary`).
   - **TP-S5/TP-S6 completeness under the precondition:** a computed problem means `e` is in the
     class; an `e` in the class that is defined in some model has its problem computed.
   - **TP-S7 non-vacuity:** every computed problem is defined in the germ field `M z₀` (ADR 0037)
     with `TrigFns` built from `expAn`, at every `z₀` and every `κ : K →+* ℂ`; **TP-S7b:**
     independent values exist in `ℂ`.
   - **TP-S8:** the run refuses exactly outside the class or where `e` is defined in no model.
4. **Reach (through the compiled entry point, `speccorpus tanp`):** **4,542 of 5,972 translated entries answer `integral`; 1,430 time out at 60 s; 0
   refused, 0 `notElementary`, 0 `unknown`, 0 errors.** Every answer is on a Rubi-elementary entry
   (no rule-14 disagreement). Funnel: 6,585 (R3) → 6,527 rational in `sin`, `cos` (R3b) → 5,972
   translated (555 contain the imaginary unit, outside `FQ k`) → 4,542 answered (76% of translated,
   69% of R3's 6,585).
5. **Estimate:** 4,000–7,000 calibrated Lean lines for the build (§ "Stages").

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
  outside `FQ k`, and are out of the class.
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
   the analytic model's (ADR 0048 did it for the trig route). **Recommended: as P-D7 now.**
5. **Cost is not in scope** (the producer principle: efficiency after completeness). Many entries
   time out (§ "Reach": 1,430 of 5,972 at 60 s). A sample of 24 of them, profiled, puts the time in
   two places, about evenly: the pullback itself (`toTan`'s arithmetic in `FQ k(t)`, 11 of 24 still
   running at 300 s) and S2's base run `rischK₀` on the computed `g` (13 of 24). Peak RSS stays
   at or under 134 MB: these are slow, not runaway. They are counted, not addressed.

## The definitions for sign-off (Appendix A)

| | definition | role |
|---|---|---|
| TD1 | `ExprT`, `tan`/`cot`/`sec`/`csc`, `trigArgs` | the input language (sugar untrusted) |
| TD2 | `TrigFns`, `ExprT.eval`, `ExprT.Defined` | the meaning of an integrand |
| TD3 | `linT`, `ratOf?`, `qgcd`, `ratioTo` | readers (affine forms, rationality, the generator) |
| TD4 | `s1`, `c1`, `scNat`, `scn`, `mult`, `pull` | the pullback to `K(t)` |
| TD5 | `TanProblem`, `toTan` | the problem, computed from `e` |
| TD6 | `TanResult`, `tanRun` | the run |
| TD7 | `TanResult.Holds` | what an answer means |
| TD8 | `Affine`, `RatTrig`, `InTanClass` | the precondition, without the run's functions |

**Nothing signed off is changed:** `rischK₀`, `PD`, `checkTowerS`, `RischResultK`, `FQ k`,
`HasElementaryIntegral` are used as they are on `main`.

## The statements (Appendix A)

| | statement | content |
|---|---|---|
| TP-S0a | `TrigFns.zero_neg` | `S 0 = 0`, `C 0 = 1`, parity (helpers) |
| TP-S0b | `TrigFns.half_angle` | `1 + C a ≠ 0` when `a′ ≠ 0`; the half-angle forms; `t′ = a′(1+t²)/2` |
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
| TP-S8 | `tanRun_refused_iff` | refused ⇔ outside the class or defined nowhere (`K ↪ ℂ`) |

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

## Stages, estimate, stop triggers

| stage | content | raw lines |
|---|---|---|
| T0 | the definitions (exist: `Risch/TanP/Defs.lean`, 330 lines) | — |
| T1 | TP-S0, TP-S1 (laws, readers, `qgcd`) | 400–700 |
| T2 | TP-S2 (the pullback identity: `θ₀ ∈ A`, transcendence of `t`, `Frac`'s lift, induction) | 600–1,000 |
| T3 | TP-S3/S3A (the base realization in `C⟮t⟯ ⊆ Scaled L s`, S2's soundness, `ChangeGen`) | 400–800 |
| T4 | TP-S4 (base-level unfolding, `PD_total`) | 150–300 |
| T5 | TP-S5, TP-S6, TP-S8 | 500–900 |
| T6 | TP-S7, TP-S7b (`TrigFns` on germs from `expAn`; independent complex values) | 600–1,200 |
| T7 | statement check (`Test/Adr53Statements.lean`) and its negative controls, tests, lemma map, router-free corpus record | 300–500 |
| **total** | | **2,950–5,400 raw → ×1.3: 4,000–7,000** |

The factor is smaller than S1's 2× because the stage composes three proved results (`rischK₀`'s
soundness, `PD_total`, `ChangeGen`) rather than building a run.

**Stop triggers (proposed):**
1. The build passes 14,000 lines (2× the upper estimate).
2. Any rule-14 kind disagreement with Rubi (Rubi never claims non-elementarity here, so this is a
   `notElementary` answer, which TP-S4 excludes: it would mean a wrong statement).
3. TP-S7's germ model fails (no `TrigFns` on `M z₀` with `A` containing the affine germs): stop
   and report before choosing another model.
4. Any change to a signed-off definition or statement (none is planned).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage | input | kind |
|---|---|---|
| `toTan` | `e` | problem data |
| `toTan` | `(a₀, b₀)`, ratios, `q`, multiples, `g` | computed from `e` |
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
| `1/(sin² + cos² − 1)`, `(…)^(−1)` (undefined) | refused | guards; TP-S6 (*refused only if undefined in every model*) |
| constant integrand, no trig node | refused (out of class: `InTanClass` asks for a trig node) | guard |
| constant argument `sin 2` (`a₀ = 0`) | refused (out of class: `r ≠ 0`, `α ≠ 0`) | guard |
| repeated factors `(2 + cos x)^(−2)` | `integral` | guard |
| `x` outside, nonlinear argument, nested trig | refused | guards |
| same slope, other shift (`sin x + sin(x + 1)`) | refused (not a rational multiple of one form) | guard |
| irrational ratio (`sin x + sin(a·x)`, `a` a parameter) | refused | guard |
| a parameter-dependent slope `a` | accepted; specialization `a = 0` is not claimed (TP-S3 needs `κ` a field hom, so `κ a ≠ 0`) | TP-S3, TP-S3A |
| `1 + cos θ₀ = 0` (the chart's excluded point) | impossible as an element of `L` (TP-S0b: it forces `θ₀′ = 0`); in the germ model it is a pole of `t`, not a zero divisor | TP-S0b |
| degenerate witnesses | none: the stage takes no witness | — |
| inputs outside the call-site shape | TP-S2/TP-S3 hold for any `e`; their hypothesis is only `toTan e = some p` (resp. definedness) | statements |

### 3. Honest-input controls

Every refusal exit has an honest neighbour answered `integral` (Appendix B, G13–G16, G25–G26):
`sin x`, `sin x·cos x`, `1/(2 + cos x)`, `(2 + cos x)^(−2)`, `tan(x/2)`, `sec x`, `sin(a x + b)`,
`1/(a + cos x)`.

### 4. No unstated signatures

Every stage has a stated lemma (the table above); S2's run is ADR 0039's, with its statements.

### 5. Path coverage

`tanRun`: `toTan = none` → `refused` (TP-S8); `toTan = some p` → `rischK₀ PD checkTowerS .base g`:
`checkTowerS .base` = `regular` (TP-S4's plan) → `runXK` at level 0 = `baseRunK PD.stage0 g` →
`.int` (checked by `checkOkK`) or `.internalError` (excluded by `PD_total`) → certificate check →
`integral` (TP-S4). End-to-end: the corpus run (§ "Reach") flows every answered entry through
every step; the guards G1–G6 check `g` exactly.

### 6. Stand-ins

None. The reach run computes everything from the integrand.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| `x` outside a trig node is read as `t` | `inTanClass_of_toTan`, `pull_eval` |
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
| an `e` in the class is refused | `toTan_complete`, `tanRun_refused_iff` |
| no realization exists | `tanRun_nonvacuous`, `exists_indep_complex` |
| parameters specialized to dependent values | `tanRun_sound_indepFQ` |

Command and output (run from `~/scratch/wt-adr53`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0053-tan-pullback.md \
    --section "7. Failure-site table" --draft ~/scratch/adr53/Draft.lean --root .
ok   row `x` outside a trig node is read as `t`: inTanClass_of_toTan, pull_eval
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
ok   row an `e` in the class is refused: toTan_complete, tanRun_refused_iff
ok   row no realization exists: tanRun_nonvacuous, exists_indep_complex
ok   row parameters specialized to dependent values: tanRun_sound_indepFQ
failure-site check passed (14 rows, draft /home/claude/scratch/adr53/Draft.lean)
exit 0
```

### 8. Mutation table (the shared harness)

Spec `notes/decisions/0053-mutants.json` (18 mutants, no helpers: the draft proves nothing, so nothing is `sorry`'d beyond the statements). Command, under the memory cap:

```
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr53/mutants.json \
  --root ~/scratch/wt-adr53 --timeout 900 --memory-max 12288 --strict-listings
```

Its printed table (exit 0):

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (69.8 s, peak 4865 MB)
M1 s1 without the factor 2: 7 #guard failures, 0 other errors -> caught
M2 c1 with the wrong sign: 4 #guard failures, 0 other errors -> caught
M3 cos addition law with +: 1 #guard failures, 0 other errors -> caught
M4 no parity for negative multiples: 1 #guard failures, 0 other errors -> caught
M5 ratioTo drops the shift check: 2 #guard failures, 0 other errors -> caught
M6 mult accepts non-integer multiples: 0 #guard failures, 0 other errors -> survives (equivalent: mult is called only by pull inside toTan, with q = qgcd rs of every argument's ratio; every ratio is an integer multiple of qgcd (TP-S1c, qgcd_spec), so m.den = 1 always holds there. The check keeps pull's own meaning independent of the caller.)
M7 pull inverts zero: 1 #guard failures, 0 other errors -> caught
M8 pull takes negative powers of zero: 1 #guard failures, 0 other errors -> caught
M9 pull reads x outside a trig node as t: 1 #guard failures, 0 other errors -> caught
M10 toTan without the scale q·a₀: 1 #guard failures, 0 other errors -> caught
M11 toTan accepts a₀ = 0: 0 #guard failures, 0 other errors -> survives (equivalent: with a₀ = 0, ratioTo accepts a form only if a = r·0 = 0 and b = r·b₀ where r = ratOf?(a/0) = 0, so every accepted form is (0, 0), every ratio is 0, qgcd = 0, and toTan refuses at `if q = 0`; so the a₀ = 0 guard is implied (machine-checked by the guard on sin 2, refused both with and without it).)
M12 qgcd with lcm of numerators: 22 #guard failures, 0 other errors -> caught
M13 qgcd with gcd of denominators: 3 #guard failures, 0 other errors -> caught
M14 linT drops the constant factor: 7 #guard failures, 0 other errors -> caught
M15 linT inverts zero: 1 #guard failures, 0 other errors -> caught
M16 ratOf? without the final check: 1 #guard failures, 0 other errors -> caught
M17 trigArgs skips cos nodes: 7 #guard failures, 0 other errors -> caught
M18 toTan uses the first ratio, not the gcd: 2 #guard failures, 0 other errors -> caught
summary: 16 caught, 2 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

The first run (no listings) found the same 16 caught and **two survivors, M6 and M11**, exit 1. Both are guards that later checks already enforce, so they are listed as equivalent with reasons:
- **M6** (`mult`'s integrality check): `mult` is reached only with `q = qgcd` of every ratio, and every ratio is an integer multiple of it (TP-S1c). The check stays so that `pull`'s meaning does not depend on its caller.
- **M11** (`toTan`'s `a₀ = 0` check): with `a₀ = 0` every accepted form is `(0, 0)`, every ratio `0`, so `q = 0` and `toTan` refuses anyway; the guard `sin 2 ↦ refused` passes with and without it.

**Meanings are not mutated.** `TrigFns`, `ExprT.eval`/`Defined`, `TanResult.Holds` and TD8's class are Prop-valued or non-executable, and every statement is `sorry` in the draft, so the proofs-on mode (checklist item 8, rule 8) would catch nothing. They are for the review and for the build's statement check (`Test/Adr53Statements.lean`, with negative controls perturbing each of them).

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
`sin(x²)` from `sin x`; `sin x + sin(x + 1)` from `sin x + sin(2x)`; `1/(sin²+cos²−1)` from
`(sin²+cos²−1)²` (answered); `sin x + sin(a x)` from `sin(a x + b)`; `sin 2` from `sin(2x)`.

### 13. Implementations of a level's questions

None: the stage implements no level's questions; it calls S2's run at level 0, whose questions ADR
0039/0044 implement.

### 14. Statement check in ci.yml

At the build: `Test/Adr53Statements.lean` with its negative-control script, in `fullsuite.sh` and
`ci.yml` in the same merge.

## Commands run (2026-11-21)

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

## Appendix A: the Lean draft v1 (`~/scratch/adr53/Draft.lean`, verbatim)

```lean
import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ

/-!
# ADR 0053 (draft v1): the tan-pullback stage, definitions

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
- TD5 `TanProblem`, `toTan`: the problem, computed from `e` (rule 9c: no witness is supplied).
- TD6 `TanResult`, `tanRun`: the run.
- TD7 `TanResult.Holds`: the meaning (ADR 0044's P-D7 with `TrigFns` in place of `ExpLog`).
- TD8 `Affine`, `RatTrig`, `InTanClass`: the precondition, stated without the run's functions.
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
arguments: the derivative laws, the addition laws and `S² + C² = 1`. (`S 0 = 0`, `C 0 = 1`, the
parity laws and the half-angle forms follow; the derivative laws alone do not fix `S (2a)`.) -/
structure TrigFns (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  S : L → L
  C : L → L
  deriv_S : ∀ a ∈ A, (S a)′ = a′ * C a
  deriv_C : ∀ a ∈ A, (C a)′ = -(a′ * S a)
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
in `T.A`. -/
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

/-- **TD3.** The ratio of the form `(a, b)` to `(a₀, b₀)`: `r` with `a = r·a₀`, `b = r·b₀`. -/
def ratioTo (a₀ b₀ : K) (ab : K × K) : Option ℚ := do
  let r ← ratOf? (ab.1 / a₀)
  if ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none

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

/-! ## TD5: the problem -/

/-- **TD5.** The problem `toTan` computes from `e` (problem data only, rule 9c): the generator
`θ₀ = q·(a₀x + b₀)` and the pulled-back integrand `g = f(t)/t′`, `t′ = q·a₀·(1 + t²)/2`. -/
structure TanProblem (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  q : ℚ
  a₀ : K
  b₀ : K
  g : LvlK K 0

/-- **TD5. `toTan`:** the first trig argument's form `(a₀, b₀)` (`a₀ ≠ 0`), every argument's
ratio to it (rational, both coordinates), `q` their gcd, the pullback, and `g`. -/
def toTan (e : ExprT K) : Option (TanProblem K) := do
  let forms ← e.trigArgs.mapM linT
  let (a₀, b₀) ← forms.head?
  if a₀ = 0 then none
  let rs ← forms.mapM (ratioTo a₀ b₀)
  let q := qgcd rs
  if q = 0 then none
  let f ← pull q a₀ b₀ e
  pure ⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩

end Front

/-! ## TD6: the run -/

section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD6.** The stage's answer: S2's answer on the base level for the computed `g`, or a refusal
(claims nothing). -/
inductive TanResult (e : ExprT K) where
  | ran (p : TanProblem K) (hp : toTan e = some p) (r : RischResultK (TowerK.base : TowerK K 0) p.g)
  | refused (why : String)

/-- **TD6. The run.** -/
def tanRun (e : ExprT K) : TanResult e :=
  match h : toTan e with
  | none => .refused "not in the tan-pullback class, or undefined"
  | some p => .ran p h (rischK₀ PD checkTowerS TowerK.base p.g)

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

end Risch.TanP

/-! # ADR 0053 (draft v1): the statements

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
`0 = (S a)′ = a′·C a = −a′`; the rest is field algebra and the derivative laws.* -/
theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) (ha' : a′ ≠ 0) :
    1 + T.C a ≠ 0 ∧
      (let t := T.S a / (1 + T.C a)
       1 + t ^ 2 ≠ 0 ∧ T.S a = 2 * t / (1 + t ^ 2) ∧ T.C a = (1 - t ^ 2) / (1 + t ^ 2) ∧
         t′ = a′ * (1 + t ^ 2) / 2) := by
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

/-- **TP-S2. The pullback.** If `toTan e = some p` and `e` is defined at `X` (`X′ = 1`,
constants `σ` with `(σ c)′ = 0`), then `θ₀ = σ(q·a₀)·X + σ(q·b₀) ∈ T.A`, `1 + C θ₀ ≠ 0`, and with
`t = S θ₀/(1 + C θ₀)` there is a ring hom `φ : K(t) → L` extending `σ` with `φ x = t`, and
`e`'s value is `φ g · t′` with `t′ ≠ 0`. *Plan: `θ₀` is an integer combination of the trig
arguments (TP-S1c), so in `T.A`; `θ₀′ = σ(q·a₀) ≠ 0`; TP-S0b; `t′ ≠ 0`, so `t` is transcendental
over `σ(K)` (a constant field: an algebraic element over constants is constant in characteristic
`0`), which gives `φ` (`Frac`'s lift); induction on `e` with `pull`'s cases, `scn` by the
addition laws and TP-S0a, each `inv` defined since `pull` checked `v ≠ 0` and `φ` is injective.* -/
theorem pull_eval (e : ExprT K) (p : TanProblem K) (hp : toTan e = some p) (σ : K →+* L)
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

/-! ## TP-S4 to TP-S8: completeness under the precondition, non-vacuity -/

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S4. Totality: whenever the problem is computed, the answer is `integral`** (never
`unknown`, `invalidTower` or `notElementary`). *Plan: `checkTowerS .base = .regular`; at level 0
`runXK` is `baseRunK`, which returns only `.int` or `.internalError`; `PD_total` (P-S8) excludes
`internalError` and a failing certificate check (`integrateP_ne_unknown` at `n = 0`).* -/
theorem tanRun_total (e : ExprT K) (p : TanProblem K) (hp : toTan e = some p) :
    ∃ c h, tanRun e = .ran p hp (.integral c h) := by
  sorry

/-- **TP-S5. The class is exactly where the problem is computed, up to definedness (⇐).** A
computed problem means `e` is in the class. *Plan: `toTan`'s steps read `InTanClass`'s witnesses:
`α = a₀`, `β = b₀`, each node's `r` from `ratioTo` (TP-S1a), `Affine` from TP-S1b, `RatTrig` by
induction on `pull` (`x` gives `none`).* -/
theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = some p) :
    InTanClass e := by
  sorry

/-- **TP-S6. Completeness under the precondition (⇒).** If `e` is in the class and defined in
some model (constants `σ` with `(σ c)′ = 0`, `X′ = 1`), the problem is computed, so (TP-S4) the
run answers `integral`. *Plan: TP-S1a–c give the forms, ratios, `q > 0` and the multiples; `pull`
can fail only at an `inv`/negative `zpow` of `v = 0` in `K(t)`; then TP-S2's `φ` (built for the
subterm, which `toTan` reaches) maps `v` to the subterm's value, `0`, contradicting `hdef`.* -/
theorem toTan_complete (e : ExprT K) (he : InTanClass e) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined σ T X) : ∃ p, toTan e = some p := by
  sorry

/-- **TP-S7. Non-vacuity** (checklist item 10): for every computed problem and every `κ : K →+* ℂ`,
the germ field `M z₀` (ADR 0037) at any `z₀` carries `TrigFns` at which `e` is defined, with
TP-S3's hypotheses (constants `ℂ`, `(X z₀)′ = 1`). *Plan: `S a = (expAn(i·a) − expAn(−i·a))/(2i)`,
`C a = (expAn(i·a) + expAn(−i·a))/2` on the analytic germs (`expAn_add`, `deriv`); `X_deriv`,
`const_deriv`, `constants`; definedness: TP-S2's `φ` is injective (`t` is a nonconstant germ, so
transcendental over `ℂ`), and `pull` checked every inverted `v ≠ 0`; affine arguments are
analytic.* -/
theorem tanRun_nonvacuous (e : ExprT K) (p : TanProblem K) (hp : toTan e = some p)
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

/-- **TP-S8. The refusal, exactly** (TP-S4–S7): the run refuses iff `e` is outside the class or
defined in no model of TP-S6's kind; otherwise it answers `integral`. Stated for `K → ℂ` models
(TP-S7's germ fields), for constant fields that embed in `ℂ` (`FQ k`: TP-S7b with
`evalFQ_exists`). *Plan: (⇒) TP-S7 contrapositive with TP-S5; (⇐) TP-S6.* -/
theorem tanRun_refused_iff (e : ExprT K) (hK : Nonempty (K →+* ℂ)) :
    (∃ why, tanRun e = .refused why) ↔
      (¬ InTanClass e ∨ ∀ (κ : K →+* ℂ) (z₀ : ℂ) (T : TrigFns (Risch.Analytic.M z₀)),
        ¬ e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀)) := by
  sorry

end Complete

end Risch.TanP
```

## Appendix B: the tests (`~/scratch/adr53/TestsBody.lean`, verbatim; appended to the draft)

```lean
/-! # ADR 0053 (draft v1): tests (Appendix B) -/

namespace Risch.TanP.Tests

open Risch Risch.TanP Risch.S2 Risch.FF

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e : ExprT K} :
    TanResult e → String
  | .ran _ _ r => match r with
    | .integral .. => "integral" | .notElementary => "notElementary"
    | .unknown => "unknown" | .invalidTower _ => "invalidTower"
  | .refused _ => "refused"

abbrev E := ExprT ℚ
def X : E := .x
def c (q : ℚ) : E := .cst q
def t : LvlK ℚ 0 := LvlK.x 0
def gOf (e : E) : Option (LvlK ℚ 0) := (toTan e).map (·.g)
def qOf (e : E) : Option ℚ := (toTan e).map (·.q)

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

/-! ## G17–G24: every refusal exit, with a deliberately wrong input -/

-- `x` outside a trig node
#guard kind (tanRun (.mul X (.sin X))) == "refused"
-- a nonlinear argument
#guard kind (tanRun (.sin (.mul X X))) == "refused"
-- no trig node
#guard kind (tanRun (c 3)) == "refused"
-- a constant argument (`a₀ = 0`)
#guard kind (tanRun (.sin (c 2))) == "refused"
-- the inverse of zero (`1/(s² + c² − 1)`): undefined
#guard kind (tanRun (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))))) ==
  "refused"
-- a negative power of zero
#guard kind (tanRun (.zpow (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) (-1))) ==
  "refused"
-- nested trig
#guard kind (tanRun (.sin (.sin X))) == "refused"
-- two forms with different shifts (`sin x + sin(x + 1)`: same slope, not a rational multiple)
#guard kind (tanRun (.add (.sin X) (.sin (.add X (c 1))))) == "refused"

/-! ## G25–G28: parameters (`FQ 1`: `a = c₀`, `b = c₁`) -/

abbrev F := ExprT (FQ 1)
def a : F := .cst (FQ.fvar 1 0)
def b : F := .cst (FQ.fvar 1 1)

#guard kind (tanRun (.sin (.add (.mul a .x) b))) == "integral"
#guard kind (tanRun (.inv (.add a (.cos .x)))) == "integral"
-- an irrational ratio (`sin x + sin(a·x)`)
#guard kind (tanRun (.add (.sin .x) (.sin (.mul a .x)))) == "refused"
-- a shift that is not the same multiple (`sin(a x) + sin(a x + b)`)
#guard kind (tanRun (.add (.sin (.mul a .x)) (.sin (.add (.mul a .x) b)))) == "refused"

end Risch.TanP.Tests
```
