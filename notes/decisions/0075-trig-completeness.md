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

## T0: frozen draft (2026-12-20), for sign-off

**The lead (2026-12-20), verbatim:**

```
T2-gcd is on main (230ce092a). You can freeze T0 now: re-check against
the gcd chooseQ, re-run the random test with {2, 3} and {1/2, 1/3},
then send the frozen draft with items 7/8 (after P3-12N, or alongside,
as you prefer).
```

**Re-check against the gcd `chooseQ`.** The draft compiles unchanged on main after T2-gcd (`230ce092a`). Its only
contact with `chooseQ` is `InvsNonzero`'s `match`. Under the gcd `chooseQ`, `none` occurs only when every multiple is
`0` (S-T2a `chooseQ_spec`), and `InScopeT0`'s first two clauses exclude that. On the scope, `q` is now the signed gcd of
the multiples, so the zero test and the theorem run in `u = e^{iqx}` for that `q`. The `#guard`s below include
identities that need the gcd (`q = 1` for {2, 3} and `q = 1/6` for {1/2, 1/3}).

**What is drafted** (branch `adr75-t0`, not merged; the proofs are `sorry`, which this sign-off precedes):
- `Risch/Trig/T0.lean` (140 lines): the definitions and the three statements;
- `Test/Adr75T0.lean` (53 lines, 5 s): 19 `#guard`s on the scope and 5 on the route's answers (T0-N).

**Definitions (for sign-off).**
- **D-T0 `T0Expr`:** `rat q`, `sin r`, `cos r`, `tan r`, `cot r`, `sec r`, `csc r` (`r : ℚ`, the multiple of `x`),
  `add`, `mul`, `neg`, `inv`, `zpow a (k : ℤ)`.
- **D-T0 `T0Expr.toK`:** the tool's encoding over `ℚ(i)`, as `Tool/Trig.lean`'s `lowerK`:
  - `sin(rx) = (e^{irx} − e^{−irx})/(2i)` and `cos(rx) = (e^{irx} + e^{−irx})/2`;
  - `tan = sin/cos`, `cot = cos/sin`, `sec = 1/cos`, `csc = 1/sin`, as quotients.
- **`T0Expr.rs`** gives the multiples. **`T0Expr.invArgs`** gives the arguments of every inverse: each `inv a`, each
  `zpow a k` with `k < 0`, and the denominators `toK` writes for `tan`, `cot`, `sec` and `csc`.
- **D-IS `InScopeT0 te`:** `rs ≠ []` (at least one trig function), every `r ≠ 0`, and `InvsNonzero`.
  - `InvsNonzero`: no argument in `invArgs` has the empty normal form `nf q (.cst 1) a.toK = some []` in `ℚ(i)(u)`,
    with `q = chooseQ` of the route's own multiples.
  - It is decidable (two `instance`s of `Decidable`, not of `Differential`).
- **D-SN `sentenceT0`:** the scope-test row. "Every rational function with rational coefficients of sin(r·x), cos(r·x),
  tan(r·x), cot(r·x), sec(r·x) and csc(r·x), for nonzero rational r, that uses at least one of them and never divides
  by an expression that is identically zero, has an antiderivative in elementary terms, and the tool finds it (proved
  in Lean: routeTrig3_complete_T0)."

**Statements (for sign-off).**

```lean
theorem invArg_zero_exact (te : T0Expr) {q : ℚ} (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr)
    (ha : a ∈ te.invArgs) {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (hX : X′ = 1) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q) (hφc : ∀ c, φ (LvlK.const c) = σ c)
    (hdef : a.toK.Defined σ S X) :
    (nf q (.cst 1) a.toK = some [] → a.toK.eval σ S X = 0) ∧
    (Function.Injective φ → nf q (.cst 1) a.toK ≠ some [] → a.toK.eval σ S X ≠ 0)

theorem routeTrig3_complete_T0 (te : T0Expr) (h : InScopeT0 te) (pr : Producers) (pr2 : Producers2) :
    (routeTrig3 pr pr2 te.toK).verdict = some true

theorem toTrig_T0 (te : T0Expr) (h : InScopeT0 te) :
    ∃ p, toTrig te.toK = some p ∧ p.terms.all (fun t => t.1 = 0) = true
```

- **T0-Z `invArg_zero_exact` (the zero test is exact).**
  - An empty normal form means the argument is `0` in every realization where it is defined.
  - A non-empty one means it is nonzero in every realization where `u = e^{iqx}` is transcendental over the
    constants (`φ` injective), e.g. the functions of a real `x`.
  - So `InScopeT0` excludes exactly the divisions by an identically zero expression.
- **T0-S `routeTrig3_complete_T0`.** On the scope, the trig route answers `integral`, for every producer.
- **T0-T `toTrig_T0`.** The front end accepts every member with no radicand (every term's exponent `γ` is `0`), so the
  answer is the rational route's on `e_t ∈ ℚ(t)`.

**How the proofs will go** (the build, after sign-off).
- T0-T: `toTrig`'s steps on `toK`'s shape. Every leaf is `e^{±irx}` with `r/q ∈ ℤ` (S-T2a), so it is `u^k`. The sum
  has one term with `γ = 0`, and realness holds because `toK`'s coefficients are conjugation-symmetric.
- T0-S: by T0-T, `routeExpr3` gets `e_t` with no radical, and `direct` reaches rational integration. The proof shows
  that path does not refuse and that rational integration is total. Producers play no part: there is no radical.
- T0-Z: `nf_sound` gives the first half. For the second, `nf`'s output is a reduced `Frac` (`Frac.toRF_injective`),
  and `φ` is injective.

**Rule 9c.** There are no witnesses and no producers. `q` is computed (`chooseQ` of `te`'s own multiples), and the
normal form is computed by `nf`. T0-S holds for every `pr`, `pr2`.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| T0-F1 | a division by an identically zero expression (e.g. `1/(sin²x + cos²x − 1)`) is in scope, where no antiderivative exists | `invArg_zero_exact`, `routeTrig3_complete_T0` |
| T0-F2 | the zero test is not exact: a nonzero divisor declared zero (scope too small), or a zero one missed | `invArg_zero_exact` |
| T0-F3 | a multiple `r = 0` (`sin(0·x) = 0`, `cot(0·x)` undefined) | `routeTrig3_complete_T0` |
| T0-F4 | no trig function at all (a constant: `toTrig` refuses an input without `exp(irx)`) | `routeTrig3_complete_T0`, `toTrig_T0` |
| T0-F5 | multiples whose `q` needs the gcd ({2, 3}, {1/2, 1/3}; the old `chooseQ` refused them) | `toTrig_T0`, `chooseQ_spec` |
| T0-F6 | the front end produces a radicand or non-real coefficients on a member | `toTrig_T0` |
| T0-F7 | a producer that finds nothing makes the route fall back and refuse | `routeTrig3_complete_T0` |
| T0-F8 | rational integration of `e_t` refuses or is partial | `routeTrig3_complete_T0` |
| T0-F9 | the encoding of `tan`, `cot`, `sec`, `csc` differs from the tool's lowering (in Tool/Trig.lean) | `routeTrig3_complete_T0` (stated on `toK`; the build adds a test that the tool's lowering gives `toK`) |
| T0-F10 | the sentence claims more than the theorem (e.g. `x` outside the trig functions) | `routeTrig3_complete_T0` (the sentence names it; `sentenceT0` pinned by the statement check) |
| T0-F11 | no realization: the scope is empty (non-vacuity, item 10) | `routeTrig3_complete_T0` (T0-N `#guard`s: five members answered) |

**Checklist.**
- **Item 2, degenerate settings:** a zero divisor for each of the six functions' encodings, `zpow` with `k = −1`, `0`
  and `2`, a zero multiple (`sin 0`, `tan 0` beside `sin 1`), a constant (`rat 3`), and gcd-needing identities, each
  pinned by `#guard`. The zero derivation and characteristic `p` are not settings of T0-S, which is about the run.
  T0-Z assumes `X′ = 1` and constants with derivative `0`, as ADR 0022's statements do.
- **Item 3, honest inputs:** each out-of-scope identity has an in-scope twin with a nonzero denominator (e.g.
  `sin²x + cos²x − 2`, `tan x·cos x − cos x`, `sin 3x − sin 2x`).
- **Item 5, path coverage, and item 10, non-vacuity:** `sin x`, `tan x`, `sin 2x·cos 3x`, `1/(2 + cos x)`,
  `sec(x/2)·csc(x/3)` are answered `integral` by `routeTrig3` with the tool's producers (`#guard`).
- **Random test** (compiled, `~/scratch/adr75/RandS.lean`; depth = nesting depth of the generated expression):
  - before T2-gcd: {1, 2, 4}, {1, 1/2, 3}, {1, 3} at depths 2–3: 1,458 inputs finished, 0 counterexamples (one input
    over 1 h, known debt `2026-12-19-trig-t0-slow`);
  - after T2-gcd, {2, 3} depth 2 (seed 7): 400 inputs, 378 in scope, 3 excluded for a zero divisor, **0
    counterexamples**;
  - after T2-gcd, {1/2, 1/3} depth 2 (seed 12345): 400 inputs, 375 in scope, 1 excluded, **0 counterexamples**;
  - depth 3, rerun with a 60 s limit per input (the lead, 2026-12-20: each input on its own thread; a slow one is
    recorded and skipped; `notes/research/adr75/RandT.lean`):
    - {2, 3}, seed 99: 300 inputs, 281 in scope, 6 excluded for a zero divisor, **0 counterexamples**, 3 over 60 s;
    - {1/2, 1/3}, seed 2024: 300 inputs, 274 in scope, 7 excluded, **0 counterexamples**, 1 over 60 s;
    - {1, 2, 4}, seed 99 (the run that had stopped at input 158): 500 inputs, 464 in scope, 9 excluded, **0
      counterexamples**, 6 over 60 s.
    The 10 slow inputs are in known debt `2026-12-19-trig-t0-slow`, as are `(cos 3x·sin 2x + 1/cos 2x)⁻¹` and the
    three earlier inputs. T0-S claims an answer, not a time; these are a speed debt and do not contradict it. Every one
    is a reciprocal (or quotient) of a sum mixing multiples, with a high-degree irreducible denominator in `t` where
    measured.
- **Rule 14:** the statement check (`Test/Adr75Statements.lean`, a negative-control script, in `ci.yml` and
  `fullsuite.sh`) comes with the build.

**Size:** draft 140 lines and tests 53 so far. The proofs of T0-T and T0-S (through `toTrig` and `direct` on
`ℚ(t)`) and T0-Z are estimated at 500–750 more, which fits under the stop at 950.

`python3 scripts/check_failure_sites.py notes/decisions/0075-trig-completeness.md --section "T0: frozen draft"
--draft Risch/Trig/T0.lean`: "failure-site check passed (11 rows, draft Risch/Trig/T0.lean)", exit 0.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/adr75/mutants-t0.json --root . --strict-listings` (`mut-t0.out`), **exit 0**. BASE is clean (0
errors, 4.4 s). The mutants are definition mutants caught by `#guard`s. The statements' `prop_mutants` run with proofs
on at the build.

| mutant | result |
|---|---|
| M1 sinK: e^{ia} + e^{-ia} (sign) | caught (6 guards) |
| M2 cosK: factor 1 for 1/2 | caught (4) |
| M3 argK without i | caught (13) |
| M4 tan = cos/sin | caught (1) |
| M5 cot = sin/cos | caught (1) |
| M6 sec = 1/sin | caught (1) |
| M7 csc = 1/cos | caught (1) |
| M8 invArgs: inv a not listed | caught (7) |
| M9 invArgs: zpow with k ≤ 0 | caught (1) |
| M10 invArgs: zpow never listed | caught (1) |
| M11 invArgs: tan, sec list nothing | equivalent: they divide by `cos(rx)`, `r ≠ 0`, never identically zero |
| M12 InScopeT0 without r ≠ 0 | caught (2) |
| M13 InScopeT0 without a trig function | caught (1) |
| M14 InvsNonzero: ≠ none for ≠ some [] | caught (8) |
| M15 rs: tan's multiple not listed | caught (2) |
| M16 InvsNonzero: False when chooseQ = none | equivalent: unreachable on the scope (`chooseQ_spec`) |

**Frozen:** `Risch/Trig/T0.lean` sha256 `91eb74e52d452586492e59abb3870a5169093d8d8f5259b2fde15de758e30a86` (branch
`adr75-t0`); `Test/Adr75T0.lean` as committed.

## T0 signed off (the lead, 2026-12-20), verbatim

```
T0: signed off as frozen (Risch/Trig/T0.lean, sha256 91eb74e5…0a86):
T0Expr, toK, invArgs, InScopeT0, T0-Z, T0-S, T0-T, with one change to
sentenceT0: it must not say "the tool finds it". Say instead "…has an
elementary antiderivative, and CertiRisch's trig route always finds
one (proved in Lean: routeTrig3_complete_T0); some inputs can take
longer than the time limit." Claiming it for the tool needs a lemma
that the tool's lowering equals toK (failure site T0-F8): propose that
separately if it's cheap. Build, stop at 950.
```

**The change, made:** `sentenceT0` now reads "Every rational function with rational coefficients of sin(r·x), cos(r·x),
tan(r·x), cot(r·x), sec(r·x) and csc(r·x), for nonzero rational r, that uses at least one of them and never divides by
an expression that is identically zero, has an elementary antiderivative, and CertiRisch's trig route always finds one
(proved in Lean: routeTrig3_complete_T0); some inputs can take longer than the time limit." The lowering lemma is the
frozen table's row T0-F9 (the lead's message says T0-F8); it is proposed separately below if cheap.

## T0-Z amended (the lead, 2026-12-20), verbatim

```
Approved: add (hr : ∀ r ∈ te.rs, r ≠ 0) to T0-Z; everything else as
signed. Record it in ADR 0075 with the counterexample
sin x · (sin 0x)⁻¹, and keep that as a negative control showing T0-Z
without hr is false. Add a row to item 7's table for T0-Z at r = 0, and
note in the checklist that degenerate settings (item 2) apply to every
signed statement, not only the headline.
```

**What was wrong.** Found while planning T0-Z's proof at the build. As signed, T0-Z had no hypothesis on the
multiples, and its second half is false at `r = 0`. Take `te = sin x · (sin 0x)⁻¹`:
- `chooseQ (trigRs te.toK) = some 1`;
- `a = sin(0·x)` is in `te.invArgs`;
- `nf 1 (cst 1) a.toK = none`, since `trigNode?` rejects the multiple `0`, so it is not `some []`;
- yet `a.toK = (e⁰ − e⁰)/(2i)` is defined and equal to `0` in every realization, including those with `φ` injective.

These were checked by `#eval` and are kept as a negative control in `Test/Adr75T0.lean`. `InScopeT0` and T0-S are not
affected: `InScopeT0`'s clause "every `r ≠ 0`" excludes this input, so the scope decision stays exact.

**The amendment.** T0-Z gains `(hr : ∀ r ∈ te.rs, r ≠ 0)`; nothing else changes:

```lean
theorem invArg_zero_exact (te : T0Expr) (hr : ∀ r ∈ te.rs, r ≠ 0) {q : ℚ}
    (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr) (ha : a ∈ te.invArgs) ...
```

**Item 7, added row:**

| # | failure site | excluded by |
|---|---|---|
| T0-F12 | T0-Z at a multiple `r = 0`: a defined inverse argument such as `sin(0·x)` is `0` while its normal form is not `[]` (`nf = none`) | `invArg_zero_exact` (its new hypothesis on the multiples) |

**Checklist note.** Item 2 (degenerate settings) applies to **every** signed statement, not only the headline. The
frozen draft's item 2 tested `r = 0` against `InScopeT0` and T0-S only. T0-Z, a supporting statement, was not
checked against it, and was false there.

## T0: build log (2026-12-20; branch `adr75-t0`)

**Code** (`Risch/Trig/T0.lean`, 884 lines, imported from `Risch.lean`). The signed definitions and statements are
unchanged, apart from the sentence change and T0-Z's `hr`, both above. The proofs are in four parts:
- **Rational `e_t` is answered `integral`** (`integrateExpr_noEL`, `routeExpr3_noEL`). On an expression with no
  `exp`/`log` (`NoEL`) that is defined somewhere:
  - the checker's walk adds no tower step (`walk_n_zero`, through `Visited`);
  - `risch` on the base tower answers `integral` (`risch_base`: `baseRun` is always `int`, `Exp.baseRun_eq_int`, and
    `risch` is never `unknown`, `QLog.risch_ne_unknown`);
  - a report must be `undefined`, which `report_undefined` excludes at the defined point; the other kinds need an
    `exp`/`log` node;
  - `routable` is false on `ran`, so `routeExpr`, `routeExpr2` and `routeExpr3` return `integrateExpr`'s answer.
- **The normal form** (`nf_T0`). For a T0 expression with nonzero multiples dividing by `q` and no inverse of an empty
  normal form, `nf q 1 te.toK = some (mono c)`: one term `(0, c)`, or none. The values `sinV` and `cosV` are
  `(u^k ∓ u^{−k})/(2i or 2)`. `c` lies in `Sym`, the subfield where conjugation on coefficients agrees with
  `u ↦ 1/u` (`eqLocusField`, so closed under every field operation). The leaves are checked by `ring`.
- **Realness** (`toT_fixed`, `realQ_of_fixed`). For `c ∈ Sym`, `c(u(t))` with `u = (1 + it)/(1 − it)` is fixed by
  conjugation on coefficients, because conjugation sends `u(t)` to `1/u(t)` (`κ_M`). Its reduced form maps to itself
  (`Frac.mapF_num_den`), so every coefficient is real and `realQ` succeeds. `1 ≤ degXK mobU` is closed by
  `decide +kernel` (2 s), which adds no axiom.
- **Assembly.** `toTrig_T0_form`: `chooseQ` succeeds (a nonzero multiple occurs among the route's own, `argK_mem`);
  there is no radicand (`radNode_toK`); the terms are `[]` or `[(0, g)]`. Then T0-T, and T0-S through `routeTrig3_eq`
  and `et_routes`, in the tower model of `ℚ(x)`, where `x` is transcendental over `ℚ` (`x_transcendental`). T0-Z:
  `nf_sound` for the first half; for the second, `nf_T0` on `a` (its multiples and inverses are `te`'s,
  `invArgs_sub`; nested inverses are nonzero where defined, `invArgs_defined`) and `φ` injective.

**Tests:** `Test/Adr75T0.lean` (81 lines, 3 s):
- the frozen draft's 24 `#guard`s;
- the T0-Z negative control `sin x · (sin 0x)⁻¹`: four `#guard`s, `sin0_eval` (`sin(0·x)` is `0` in every
  structure) and `teZ_not_hr`;
- `#print axioms` for the three statements: `propext`, `Classical.choice`, `Quot.sound` only.

**Statement check (rule 14):** `Test/Adr75Statements.lean` pins D-T0, D-IS and D-SN by `rfl` equations, case by case,
and copies T0-Z (amended), T0-S and T0-T in `∀`-form with `type_of%` and `#same_binders`.
`scripts/test_adr75_statements.py`: "Adr75Statements negative control passed (2 positive, 17 negative controls;
path-test statement check passed (12 statements and #guards), 2 negative controls)". The negative controls include T0-Z
without `hr`, and `sentenceT0` saying "the tool finds it". The check is added to `ci.yml`'s statement step and to
`fullsuite.sh` in this merge. This is a new script in the established pattern; no existing logic changed.

**Mutation (item 8):** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py notes/research/adr75/mutants-t0.json
--root . --strict-listings` (`mut-t0-build.out`), **exit 0**:
- definition mutants: 14 caught by `#guard`s and 2 argued equivalent (M11, M16, as frozen);
- statement and definition mutants with proofs on: 6 of 6 caught (P1 T0-Z without `hr`, P2 without `φ` injective, P3
  T0-S `false`, P4 T0-T exponent 1, P5 and P6 `InScopeT0` without a clause).

**Lemma map:** row `RISCH-0075-1`.

**Size:** library 884 (the frozen 140 plus 744 of proofs) and tests 81: **965, past the stop at 950 by 15**. The
statement check (118) and its script (174) are trust-base files, not counted.

**The lowering lemma (failure site T0-F9), assessed and not cheap.**
- The tool's `lowerK` (`Tool/Trig.lean`) is a `partial def`, so Lean can prove nothing about it until it is rewritten
  by structural recursion.
- Its output differs from `toK` in syntax: `sin(x)` lowers to `exp(i·x)`, not `exp(i·(1·x))`, and constants are
  written `ofQ 2`. The true statement is "same normal form and same route answer", not equality.
- Estimate: a total `lowerK` (a `Tool/` change) plus a correspondence proof through `nf`, about 200–350 lines. A cheaper
  option is a compiled round-trip test (random `T0Expr` → source text → `lowerK` → route answer, compared with
  `te.toK`'s), with no Lean claim.
- The sentence makes its claim for the trig route, as changed at sign-off.

## T0: gate approved past the stop; T0-F9's round-trip test (the lead, 2026-12-20), verbatim

```
Approved: gate adr75-t0 at 965 lines (15 over the stop; work complete,
all checks pass); record the overrun in ADR 0075. For failure site
T0-F9: add the compiled round-trip test now (random T0 expressions
printed as source, lowered by the tool, route answer compared with
te.toK's), with a control; the total lowerK + correspondence proof is
deferred until the scope theorems need the tool-level claim.
```

**The overrun (recorded as asked):** library 884 and tests 81 make 965 at the build, 15 lines (1.6%) past the stop at
950. The work was complete when the stop was reached, and all checks pass. The round-trip test below is the lead's
addition after the stop and is counted separately.

**T0-F9's round-trip test:** `Test/Adr75Lower.lean`.
- Inputs: random T0 expressions at depth 2, 40 with multiples {1, 2, 1/2} and 20 with {2, 3}; the in-scope ones are
  kept, and there must be at least 40.
- Each is printed as source text (fully parenthesized), parsed by the tool, and lowered by its `lowerK`.
- The lowered expression must agree with `te.toK` on the front end's `e_t` (the route's whole input; the verdict alone
  is `integral` for every in-scope input, too coarse to compare) and on `routeTrig3`'s verdict.
- **Control:** a printer that writes `cot` for `tan` must break the agreement.
- This is a test, not a proof (`lowerK` is a `partial def`). The total `lowerK` with a correspondence proof is deferred
  until the scope theorems need the tool-level claim.
