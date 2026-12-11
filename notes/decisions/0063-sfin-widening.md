# ADR 0063: widening `sfIn`, the tower builder's class (scoping)

**Status:**
- Scoping signed off (2026-12-10; the decisions are in §7). §§1–6 are the scoping text as signed.
- Step 0 is done (§8).
- Step 2's statement texts are drafted, for sign-off (§9), with no proofs yet.
- Steps 2 and 3 are proved and merged (§9.9, §10.9).
- Step 4 is scoped (§11); the lead's decisions are in §11.9. Stage 4.0 is done (§11.10); 4.1 is signed off (§11.11); 4.2 is done on `adr63-step4`, not merged, merged (`eee30180`; §11.12, §11.13). 4.3 is at its checkpoint (§11.14): two decisions open, trust-base changes for sign-off; then the `notFree` ADR; trigger 11,000.
- **Number:** reserved on `main` (`987b7c7c`, rule 14b).
- **Branch:** `adr63-sfin-widen` (`~/scratch/wt-adr63`).
- **Scratch:** `~/scratch/adr63/`. The corpus scripts are `notsf.py` and `widen_b.py`; the compiled
  probe is `~/scratch/fqperf/bench5/Scripts/P30.lean`, with its output in `probe30.out`.

## The request (the lead, 2026-12-10), verbatim

> Next: a scoping ADR for widening sfIn, docs only. Cover: which nested
> shapes sfIn excludes, with examples; the mathematics (the Risch
> structure theorem for deciding whether a new exp/log is algebraic over
> the tower, with sources checked against the originals); what the
> builder and ADR 0055's proofs need to change; a survey of the existing
> machinery that carries over, before estimating; and a suggested order,
> smallest step first. Also note in the roadmap that from-expression
> completeness currently holds only on sfIn, so the public README can
> state it accurately. Stop for sign-off.

The roadmap note is in `notes/2026-11-21-roadmap.md` (commit `045dba7c`, on this branch).

## Summary

1. **27% of the corpus is outside `sfIn`.**
   - 900 of the 3,362 translated exp/log corpus entries are excluded.
   - 532 of them have an exp whose argument contains an x-dependent exp. These are mostly powers
     of exps, written `exp(m·log(exp(…)))`, and `exp(eˣ)`.
   - 155 have a log of a sum containing an exp.
2. **The mathematics allows nesting.**
   - Bronstein's Theorem 9.3.1 and Corollary 9.3.1, Risch 1979 and Rothstein–Caviness 1979 all take
     the new exp's or log's argument from the whole field below. None restricts nesting.
   - The decision is a ℚ-linear system in the tower's `Dtᵢ` and `Dtᵢ/tᵢ`.
3. **The limitation is in the proofs, not the algorithm.**
   - The builder already tests membership with `spanQS` at every level.
   - The integrator downstream decides on every regular tower (`rischK₀E_total`).
   - What is restricted to `sfIn` is TB-S8's proof, TB-S8a, argument (i), (Sat), and S2b's route
     lemmas.
4. **Compiled probes: 11 nested, symbol-free inputs already answer**, with a descent and no symbols.
   Examples: `exp(eˣ)`, `log(log x)`, `x^x`, `exp(x + eˣ)`, `1/(x·log x·log log x)`.
   - Two inputs build symbol-dependent towers and answer through `ranGen`: `x^{log 3}`, and
     `exp(x+1) + exp(x²) + exp(exp(x²+x))`.
   - The second contains no x-free constant at all. A symbol (`e`) arises from the constant offset
     between exp arguments.
5. **So there are two widenings.**
   - **W1, nested and symbol-free.** The tower descends to `K₀`, and the answers are
     unconditional.
   - **W2, symbol-dependent.** A constant symbol reaches a generator's derivation. `notElementary`
     answers are then conditional on independence (the Schanuel boundary, ADR 0051 W-3).
   - The second probe shows that no cheap input-only predicate separates W1 from W2. That choice
     is decision 1 below.
6. **Estimate (raw new lines, before the ~2× composition factor):** 5,000–12,000. The rewrite
   surface is about 6,500 lines of TB proofs keyed to `sfIn` and about 3,600 lines of S2b route
   lemmas. The figure is my guess from that surface, not a per-lemma estimate; step 0's
   measurement and step 1's design come first.

## 1. What `sfIn` excludes

**The class** (ADR 0055 TB-D8, `Risch/TB/Builder.lean` (`SFc`, `sfShape`, `sfIn`)).
- `sfShape` abstractly interprets where constant symbols can go. The symbols are the fresh
  parameters for x-free exp/log values such as `e` and `log 2`.
- Each subterm gets a class:
  - `P`: symbol-free;
  - `S`: `P` plus a constant;
  - `F`: a constant times `P`;
  - `C`: x-free, a symbol source;
  - `T`: anything else.
- An exp's value is always `F` (`exp(p + c) = e^c·e^p`), and a log's is always `S`
  (`log(c·p) = log c + log p`).
- `sfIn` requires every exp argument to be `P`, `S` or `C`, and every log argument `P`, `F` or `C`.
  Then the derivation of every generator is symbol-free.
- The class is a strict subclass of "the built tower is symbol-free" (review M-1). Some nested
  shapes build symbol-free and are still excluded.

**Corpus** (`~/scratch/adr63/notsf.py`, on the 3,362 translated entries of the C-S3b spike, with the
Python port of `sfShape` cross-checked against Lean on 985 entries in `s2bp/narrow`).
- The table classifies each excluded entry by its innermost failing exp or log, i.e. one whose
  argument is in `sfIn` but has an excluded class.
- 893 entries have one reason and 7 have two.

| reason | entries | examples (corpus) |
|---|---|---|
| exp of an `F` argument (contains an x-dependent exp) | 532 | `exp(c·log(exp(…)))`, powers of exps (`R-2.2-104`); `exp((a + b/(c+dx))·log a)` (`R-2.3-486`) |
| log of a `T` argument (a sum with an exp) | 155 | `log(c·exp(m·log(a + b·exp(n·log x))))` (`R-3.4-716`) |
| log of an `S` argument, mixed | 94 | `(a + b·log(c·exp(m·log(d+ex))))^m` (`R-3.3-832`) |
| exp of a `T` argument, mixed | 75 | `exp((a + b·exp(c·log x))·log a)` (`R-2.3-281`) |
| log of an `S` argument (a log in a sum) | 32 | `(a + b·log(c·x))^m` as `exp(m·log(a + b·log(cx)))` (`R-3.1.2-296`) |
| exp of a log times an x-dependent factor or a symbol | 15 | `exp(x·log x)` (constructed), `x^{e}` = `exp(e·log x)` (`R-2.3-1063`) |
| exp of a sum with an exp | 4 | `exp(x + eˣ)` (`R-2.3-1197`) |
| **total excluded** | **900** of 3,362 | |

Most of the 900 are Rubi's symbolic powers `u^m = exp(m·log u)` of nested bases.

**Compiled probes** (`P30`, built from the code merged in ADR 0051 fix (B); each probe alone, 120 s;
`probe30.out`).

| probe | `sfIn` | certificate | `runE` | kind |
|---|---|---|---|---|
| `exp x`, `log x` (controls) | yes | descent, ledger 0 | `viaP integral` | — |
| `exp(eˣ)·eˣ` | no | descent, ledger 0 | `viaP integral` | W1 |
| `exp(eˣ)` | no | descent, ledger 0 | `viaP notElementary` | W1 |
| `log(log x)/x` | no | descent, ledger 0 | `viaP integral` | W1 |
| `log(log x)` | no | descent, ledger 0 | `viaP notElementary` | W1 |
| `exp(x + eˣ)` | no | descent, ledger 0 | `viaP integral` | W1 |
| `log(x + eˣ)` | no | descent, ledger 0 | `viaP notElementary` | W1 |
| `exp(x·log x)` (`x^x`) | no | descent, ledger 0 | `viaP notElementary` | W1 |
| `x·e^{x²}·exp(e^{x²})` | no | descent, ledger 0 | `viaP integral` | W1 |
| `exp(2eˣ)·eˣ` | no | descent, ledger 0 | `viaP integral` | W1 |
| `1/(x·log x·log log x)` | no | descent, ledger 0 | `viaP integral` | W1 |
| `exp(eˣ + 1)·eˣ` | no | descent, ledger 0 | `viaP integral` | W1 |
| `x^{log 3} = exp(log 3·log x)` | no | no descent, ledger 1, free | `gen integral` | W2 |
| `exp(x+1) + exp(x²) + exp(exp(x²+x))` | no | no descent, ledger 1, free | `gen notElementary` | W2 |

Every probe answered in under 0.3 s. None was refused, and none produced a witness generator. Each
`notElementary` is the expected classical answer, but no theorem covers these runs; they are
observations, not evidence of completeness.

**The reviewer's two cheap widenings** (ADR 0055 review M-1):
- **(a) "An exp of a `P` argument with zero constant part is `P`" is unsafe.**
  - The last probe is a counterexample. `exp(x²+x)`'s constant part relative to `exp(x+1)·exp(x²)`
    is `−1`, so the builder adds `σ = e^{−1}`, and `exp(exp(x²+x))` gets a symbol in its derivation.
  - This was found by the survey agent's hand trace and confirmed compiled. "Zero constant part"
    would have to be relative to every combination of other exp arguments.
- **(b) "A log of a monic `P` argument is `P`" looks safe**, with caveats: the shifts of pass 2
  (`shiftsOf`), log constants from relations (`rwL`), and splits.
  - It admits at most **32** of the 900 (`widen_b.py`, an upper bound that ignores monicity).
  - So it is a small first proof step, not the widening.

## 2. The mathematics: structure theorems (sources checked against the originals)

The citations below were checked against page images by a read-only research agent (its report is
summarized here; scratch renders in `~/scratch/adr63/pdf/`). Page offsets were established from the
printed headers. I re-checked one by hand: Bronstein's PDF page 291 is printed p.283, "9.3 The Risch
Structure Theorems". Anything read in the text layer only is marked.

**Bronstein, *Symbolic Integration I* (2nd ed.), Ch. 9.**
- **Setting.** Definitions 5.1.3–5.1.4 (p.133, text layer): `t` is elementary over `k` if it is
  algebraic, a logarithm (`Dt = Db/b`) or an exponential (`Dt/t = Db`), for any `b ∈ k`. An
  elementary extension is a tower of such steps, **with each argument in the whole field below**.
- **Index sets** (9.6)–(9.7), p.282:
  - `E` is the set of exponential steps transcendental over the field below, and `L` the set of
    logarithmic ones.
  - Each `aᵢ ∈ k(t₁, …, tᵢ₋₁)`.
- **Lemma 9.3.1 (p.282).** If `Const(K) = Const(k) = C` and `∏_E tᵢ^{eᵢ} ∏_L aᵢ^{eᵢ} ∈ C` with
  `eᵢ ∈ ℤ`, then every `eᵢ = 0`.
- **Theorem 9.3.1 (Risch; p.283).**
  - Hypotheses: `C` is any field of characteristic 0, not assumed algebraically closed; `x` is
    transcendental over `C`; `(K, D)` is elementary over `(C(x), d/dx)` with `Const(K) = C`.
  - Conclusion: if `Dv = Du/u`, then there are `rᵢ ∈ ℚ` with
    `v + Σ_L rᵢtᵢ + Σ_E rᵢaᵢ ∈ C`.
- **Corollary 9.3.1 (p.284).**
  - (i) `Da/a` is a derivative in `K` iff `Σ_L rᵢDtᵢ + Σ_E rᵢDtᵢ/tᵢ = Da/a` (9.8) is solvable with
    `rᵢ ∈ ℚ`.
  - (ii) `Db` is the logarithmic derivative of a `K`-radical iff the same left side equals `Db`
    (9.9).
- **The decision procedure (p.285).** `K` must be given with `C = Const(K)`, and `E` and `L` must be
  known, computed bottom-up.
  - **A new `log a`:** if (9.8) is solvable, `c = t − v` is a new constant (the `log 2`
    phenomenon); otherwise `t` is a monomial with no new constants (Thm 5.1.1).
  - **A new `exp b`:** if (9.9) is solvable, `e·Db = Du/u` and `c = tᵉ/u` is a constant, so `t` is
    algebraic over `C(c)(t₁…tₙ)` (the Kummer case); otherwise `t` is a monomial (Thm 5.1.2).
  - **Solving:** Lemma 7.1.2 turns (9.8)/(9.9) into a linear system over `C`, projected on a
    ℚ-basis of `C` containing 1.
  - **Footnote 1:** "the integration algorithm requires an explicitly computable constant field."
- **Worked example (p.135).** `exp(x + ½·log x)` over `ℚ(x, e^{2x}, log x)` gives `r₁ = r₂ = ½`
  and `K ≅ ℚ(x, t₁, t₂, √(x·t₁))`: algebraic, not in `K`.
- **Theorem 9.3.2, the real version (p.288)**, and **Theorem 9.4.1, Rothstein–Caviness for
  log-explicit Liouvillian `K` (p.293)**: the same shape. Thm 9.3.2 and Cor. 9.4.1 were read in the
  text layer only.

**Risch 1979**, "Algebraic properties of the elementary functions of analysis" (pp.745, 748).
- Constants are algebraically closed, and the fields finitely generated.
- The Structure Theorem (p.748): a new `e^y` or `log z` algebraic over `𝔇₁` gives
  `y + Σ cᵢyᵢ = f` and `zⁿ∏zᵢ^{nᵢ} = g`.
- The `cᵢ` are rational when the base is `K(z)`. The example on pp.748–749 shows they need not be
  rational over other bases.
- Nesting is unrestricted.

**Rothstein and Caviness 1979** (pp.359, 363–364).
- Constants form a finite extension of ℚ; `F` is a generalized log-explicit extension.
- Theorem 3.1 and Corollaries 3.2–3.3 have the same shape. The credit to Singer (p.367) was read in
  the text layer only.
- The algorithm (§4) works inside-out, so nested arguments are handled, and equates coefficients to
  get a ℚ-linear system.
- On new constants (p.364): "there are no general methods known for determining the algebraic
  relationship of the constant c₁ to the constants in C."

**Bronstein 1990, p.171.**
- The monomial test is a prerequisite that the paper defers.
- "If an integral is found under the assumption that some constants are algebraically independent,
  then this integral is still correct even if the constants are in fact algebraically dependent.
  However, a result on non-integrability depends on the transcendence basis being correct."
- This is the source of the conditional `notElementary` for W2.

**Consequences for this ADR.**
1. **Nesting is in every theorem's scope.** The theorems need each earlier step certified a monomial
   with no new constants, processed bottom-up. That is what the builder's passes do.
2. **New constants are the hard part, not nesting.** Each solvable (9.8) creates a constant. The
   builder adjoins it as a symbol in `FQ(k+J)` and treats it as generic (ADR 0055). Theorems about
   the resulting tower then hold over `ℚ(c, σ)`. Answers transfer to real values only under
   independence: W2, and roadmap item 5.
3. **The Kummer case** (Cor. 9.3.1(ii), p.285) is the witness-generator and `notFree` territory of
   ADR 0051's `notFree` ADR (roadmap item 2). It is unchanged by this widening, except that it can
   now occur at higher levels.

## 3. What the builder and the proofs need to change

**The builder's algorithm needs little or no change.**
- `bstep`'s exp case tests `spanQS s.T.w (s.T.D v)` at the current level, against every generator
  (`Risch/TB/Builder.lean` (`bstep`)), and the log case tests `D v / v`. That is Cor. 9.3.1 at any
  level.
- Level 0 enters the code in only one place: the `K₀` mirror (`constOfK`) that computes an exp
  argument's dropped constant `q`. When the argument is not `S`-shaped, `q` defaults to 0. Step 0
  must check that this default is harmless for W1, or name the code change.
- `buildCT` turns `rootOverLog` off `sfIn` into `outOfScope "not sfIn"`. This exists only so that
  `RefuseC.Meaning .rootOverLog` can claim `sfIn`. Widening removes it and re-proves that meaning
  without `sfIn`.

**Signed statements that change** (each needs sign-off):
- `TowerBuilderFQ.complete` (an interface field, `Risch/TB/Interface.lean`) and TB-S8
  (`buildFQ_complete`): the hypothesis `sfIn e₀ = true` is widened.
- TB-S8a (`sfIn_towerSF`): restated on the W1 class, or replaced by a semantic statement if W2 is
  in scope.
- `RefuseC.Meaning .rootOverLog`, which claims `sfIn`.
- ADR 0051: `S2bIn`/`S2bInR` (C-D14) and the text of C-S2 (`integrateE_completeOn`, `…_repCanon`).
- Pins and perturbations in `Test/Adr55Statements.lean`, `Test/S2bStatements.lean` and their
  generators (trust base).
- The guards N1, N1′ and N1″ (signed `TestsBody`), which assert today's exclusions. Rule 14 applies
  to scope classifications only, as at debt 27.

**Proofs keyed to `sfIn`** (survey of 21 files, about 134 declarations; line counts by `wc -l`):

| file (lines) | what it uses `sfIn` for | intrinsic or method |
|---|---|---|
| `TB/SF.lean` (1,333), TB-S8a | induction on the walk: every generator's derivation lifts from `K₀` (`ValOK`, `visit_SInv`, `sfIn_sub`) | intrinsic to the statement "symbol-free"; the syntactic method is an artifact |
| `TB/Real3.lean` (1,382) | the walk realized in the germ model, by class (`ActOK`, `RI.visit`) | method (keyed to the four classes) |
| `TB/ArgI.lean` (1,484), argument (i) | every `F` value is a monomial, so split pieces are level-0 polynomials, nonzero at `r` (`split_arg`, `bstep_QA`) | **intrinsic to the level-0 formulation**: off `sfIn`, pieces are higher-level and can vanish at `r` (Probe9, `exp(½·log((x−1)/log x))`) |
| `TB/Sat.lean`, `SatK`, `SatW` (755 + 146 + 656), (Sat) | the root formulation on level-0 root sets | intrinsic; must be re-formulated (ADR 0055, the (Sat) review's P4) |
| `TB/L5b.lean` (305) | purity at exp nodes, via `split_arg` | partly intrinsic |
| `TB/Pass.lean`, `S8.lean`, `S6Root.lean`, `L5.lean` (187 + 286 + 135 + 191) | carrying the invariants along passes; the after-witness specialization (argument (i)); no root over log | plumbing |
| `TB/Fuel.lean` (1,015), TB-S12 | `sfIn` only through no-repeat and no-root | method |
| `S2b/NoWit*.lean` (about 865), `buildFQ_noW` | `L0Inv`: every exp argument lies in level 0, so no split and no witness | intrinsic to S2b's argument |
| `S2b/FreeExpF1.lean` (639), `FreeF` (881), `FreeLift` (231), `FreeRun` (136), `Claim` (990) | the free-ledger lemma and F1, reusing TB-S8's invariant and the level-0 shapes | method, mostly |
| `S2b/CompleteOn.lean` (291), `IntegrateE.lean` (258) | consume the above | plumbing |

Not keyed to `sfIn`:
- `buildFQ_ne_internal` (`TB/L17.lean`), unconditional;
- TB-S12a (`loopStep_fresh`);
- the checker;
- all soundness statements, including C-S7.

## 4. Existing machinery that carries over (surveyed before estimating)

- **Towers nest.** `TowerK`/`StepK` (`Risch/Tower/Level.lean`) build `.log u` and `.exp b` with
  `u, b` at any level. `checkTowerK` (ADR 0018) and `checkTowerS` (`Risch/Const/CheckSpanK.lean`,
  ADR 0039, over `ConstSpan`, so `FQ k`) check any level.
- **Membership at any level.** `spanQS` and `spanQS_spec` are proved, and the builder already
  calls them at the current level.
- **Structure theorems over ℚ** (ADR 0006, `Risch/Structure/`):
  - statements: `structure_radical` (Thm 9.3.1, radical form), `logDeriv_isDeriv_iff` (Cor. 9.3.1(i)),
    `deriv_isLogDerivRadical_iff` (Cor. 9.3.1(ii)), `checkTower_regular_iff`;
  - descent: `exp_step_descent`, `log_step_descent`, `base_descent`.
  - They are general on regular towers; nesting is allowed.
- **`Risch.CC.cc_tower`** (`Risch/Structure/CC/Tower.lean`, ADR 0007): a constant-coefficient
  Thm 9.3.1 over any field of characteristic 0 with constants exactly `C`, nesting allowed.
- **ADR 0018's `StructureK`** (`structure_radicalK`, `checkTowerK_regular_iff`) needs `ConstCoords`
  (finite ℚ-dimension, `Risch/TowerK/Check.lean`). That covers `QF d` and number fields, **not
  `FQ k`**. So over `FQ k` the builder's `spanQS` route is the one to reuse, not `StructureK`.
- **ADR 0008's builder** (`Risch/Build/Builder.lean`, 208 lines; untrusted, with checked
  certificates) builds nested towers over ℚ. Its docstring cites `log(log x)` at `Lvl 2`. x-free
  constants are reported, not answered. It is a reference for the walk, not a proof.
- **Downstream is not limited.**
  - `rischK₀E_total` (`S2b/Total.lean`, B-S3, every tower) and `rischDyn_decided`
    (`S2b/CompleteOn.lean`) decide on every regular `TowerK` over `FQ m`.
  - `viaP` answered all 11 W1 probes.
  - The `ranGen`, `ranAbsW` and `ranGenW` constructors exist.
- **`LogExt.lean`** (`notes/decisions/0055-draft/s2b/LogExt.lean`, 193 lines; a recorded artifact,
  not imported):
  - the germ field `M(z₀)(ℓ)` with `ℓ′ = 1/(z − z₀)`;
  - `not_deriv_eq_inv_sub`, `L1_constants` (no new constants) and `exists_log_L1`.
  - It is the prepared repair for pieces that vanish or have a pole at `r`, which is the off-`sfIn`
    obstacle to argument (i). ADR 0055 estimated that repair at 800–1,500 lines, via the identity
    theorem.
- **ADR 0061** (reserved): the generic-to-special transfer that makes `ranGen`'s `integral`
  answers unconditional. W2's `integral` side depends on it, or on C-D4 as amended (2026-12-03).

## 5. Suggested order, smallest step first

| step | what | changes to signed text | size (raw new lines) |
|---|---|---|---|
| 0 | **Measure, no proofs.** The 900 excluded entries, compiled, each alone, in heavy-run batches: builder result, descent or not (W1 or W2), ledger, witness, answer, time. Check `constOfK`'s default on W1. The probes above become candidate guards | none | runs only |
| 1 | **Widening (b)**, a log of a monic `P` argument is `P`: an amendment of `sfShape` that keeps TB-S8a, with the pass-2 shift, `rwL` and split caveats checked. It exercises the SF proofs on a small step (at most 32 corpus entries) | TB-D8 `sfShape`; `sfIn`'s guards | 300–800 |
| 2 | **W1's class and TB-S8 on it.** Either a semantic statement (the built tower descends to `K₀`, i.e. `sfB` on the trace) with an input-only sufficient condition, or a finer `sfShape` that tracks constant offsets between exp arguments. Argument (i) and (Sat) re-formulated for higher-level pieces, using `LogExt`. `rootOverLog`'s meaning without `sfIn` | TB-S8, TB-S8a, `TowerBuilderFQ.complete`, `RefuseC.Meaning`, ADR 0055 pins | 3,000–7,000 |
| 3 | **C-S2 on W1.** S2b's `L0Inv` widened to "every exp argument is symbol-free at its level"; the free-ledger lemma and F1 on the wider class | C-D14 `S2bIn`/`S2bInR`; ADR 0051 pins | 1,500–4,000 |
| 4 | **W2, symbol-dependent towers**, if the lead puts them in scope. TB-S8 without the symbol-free conclusion; C-S2 with `ranGen` answers; `notElementary` conditional on independence (roadmap item 5), `integral` unconditional (ADR 0061) | as 2–3, plus `ResultE.Hyp`'s use in C-S2 | unscoped; my guess 1,000–3,000 on top of 2–3 |

Steps 2–3 total 4,500–11,000, or 5,000–12,000 with step 1, before the composition factor. These
ranges are a guess from the rewrite surface (§3), to be widened at the draft stage, not narrowed.

**Stop triggers (proposed for the draft):**
- step 0 finds a W1 input that the builder refuses or answers wrongly;
- step 2's re-formulation of (Sat) exceeds 2× its share;
- any `integral` ↔ `notElementary` flip (rule 14).

## 6. Decisions for the lead

1. **The target class.**
   - (a) **W1 only:** unconditional answers. This needs an input-only predicate for "the tower
     descends", and the last probe shows the cheap syntactic route fails, so it is a finer
     abstract interpretation.
   - (b) **W1 and W2:** all of `InTransClass` with constants in `FQ k`, with `notElementary` on W2
     conditional on independence. This matches the target theorem's stated caveat (ARCHITECTURE
     §G.7 item 1) and needs no syntactic separation.
   - My recommendation is **(b) as the target, staged as W1 first**: steps 1–3, then 4. The
     scope's predicate stays input-only (`InTransClass` with `FQ k` constants), and the W1/W2
     split shows only in which answers are conditional.
2. **Step 0 now?** It is a measurement in heavy-run batches, run outside the gate lock.
3. **Whether the reviewer's widening (b) is worth a separate stage** (step 1), or folded into step
   2. It is small and exercises the proofs, but its corpus reach is at most 32 entries.

## 7. Decisions (the lead, 2026-12-10), verbatim

> ADR 0063 decisions: (1) target class agreed: the full transcendental class with FQ constants,
> notElementary conditional wherever a symbol enters; stage symbol-free towers first, stating step
> 2's theorem with a run-dependent hypothesis ("the builder introduces no constant symbol") that
> step 4 removes. (2) Run step 0 now in heavy-run batches: answers, refusals by reason, timeouts,
> crashes; any crash is a bug to fix regardless. (3) Fold the safe cheap widening into step 2.
> After step 0, draft step 2's statement texts and stop for sign-off before proofs.

## 8. Step 0: the 900 excluded entries, compiled (2026-12-10)

**Setup.**
- The driver is `~/scratch/fqperf/bench5/Scripts/P31.lean`, generated by `~/scratch/adr63/step0/gen.py`.
  It has one definition per entry and is built from `main`'s code at `ccef4566` (`Risch/` identical
  to (B)'s merge).
- Each entry runs alone through
  `heavy_run.sh --light timeout 300 capped.sh 8192 -- p31 <id>`, four at a time, with no gate lock
  (a correctness run). The runner is `~/scratch/adr63/step0/run.py`; results are in `results.jsonl`.
- Per entry, the driver records:
  - the builder's certificate through `towerBuilderFQ k`, checked by `repOfC` (witness generator,
    descent, ledger length, ledger freeness);
  - then `integrateE` with the dynamic proposer, the shipped path.
- `rep` is `repT` (the test representative), as in ADR 0051's measurements.

**Results.**

| outcome | entries |
|---|---|
| **crashes** (non-zero exit other than the timeout, a memory-cap kill, a panic) | **0** |
| **builder refusals**, any reason (including `outOfScope "not sfIn"`) | **0** |
| `integrateE` refusals, any reason (`builder`, `unchecked`, `notFree`, `undecided`) | **0** |
| timeouts at 300 s (35 after the certificate, 5 before it) | 40 |
| answered | 860 |

The 860 answers, by route and by the certificate's class:

| class (certificate) | route and answer | entries |
|---|---|---|
| W1: descent, ledger 0 | `viaP integral` | 28 |
| | `viaP notElementary` | 64 |
| | `abs integral` | 3 |
| W2: ledger ≥ 1, descent | `abs integral` | 22 |
| | `abs notElementary` | 105 |
| W2: ledger ≥ 1, no descent | `gen integral` | 199 |
| | `gen notElementary` | 439 |

- **Known answers.** 22 of the 900 carry an expected answer from their source: the hand-written,
  SymPy and Rubi exp/log entries with a reference result. All 22 agree: 12 `viaP integral`, 1
  `abs integral` and 9 `viaP notElementary`. No other entry has a reference answer in the
  translated corpus. So the other 838 answers are observations, not checks.
- **Rule 14.** No test expectation changed, and no flip arises: these entries are in no test today.
- **W1 vs W2.**
  - 96 entries build a symbol-free tower with a descent (W1). 95 answered and one timed out
    (`R-3.3-434`).
  - 799 have a ledger of length ≥ 1 (W2), and their answers come through `ranAbs` or `ranGen`.
    Under decision 1, each W2 `notElementary` (544) is conditional on independence (step 4).
  - 5 timed out before the certificate.
  - No entry produced a witness generator (`hasW=false` throughout).
- **Timeouts.**
  - All 40 are slow, not stuck at a refusal. All 40 come from Rubi's symbolic-power families
    (`R-2.2`, `R-2.3`, `R-3.1`–`R-3.5`), with 4 to 11 parameters.
  - In 35 of them the certificate was built (in 11 ms to 229 s) and `integrateE` timed out. In
    5, the builder itself ran past 300 s (`R-3.2.2-368/369`, `R-3.5-15/40/66`).
  - These match ADR 0051's known slow inputs (the FQ track, closed). They are recorded, not
    fixed here.
- **Times.** Certificate plus run: median 85 ms, 90th percentile 13.7 s. 643 entries took under
  1 s, and 22 took over 60 s.
- **`constOfK`'s default (§3).** When an exp's argument has no level-0 mirror, `bstep`'s exp case
  takes `q = 0` (`Risch/TB/Builder.lean`, the `getD 0` on `constOfK`).
  - Then no constant is split off: the new generator is `exp(v)` itself, with `w = Dv`.
  - That is symbol-free whenever `v` is, so the default can only avoid symbols. It never introduces
    one.
  - Later exps related to it go through `rwE`, whose `constOfK` is taken at the current level, not
    defaulted.
  - The step-0 data agree: the 96 W1 entries include `exp(eˣ + 1)`-type arguments, and none was
    refused. **No code change is needed.**
- **Stop trigger 1 (§5)** ("a W1 input that the builder refuses or answers wrongly") did not fire.

## 9. Step 2: statement texts (draft, for sign-off; no proofs)

**Draft file:** `notes/decisions/0063-draft/Step2Draft.lean` (a copy of `~/scratch/adr63/step2/`).
- It is not imported, and every statement is `sorry`.
- It type-checks against `main`'s build: `lake env lean -DautoImplicit=false`, run from a worktree
  whose `Risch/` matches `main`. The only output is the 6 `sorry` warnings.
- Its `#guard`s pass. One was flipped as a negative control (`NegCtl.lean`), and it fails with
  "did not evaluate to `true`".
- Primed names stand for the signed declarations they would replace. At implementation the
  signed text is amended in place.

### 9.1 Widening (b) is not safe as stated: folded in through the run hypothesis instead

Decision 3 asked to fold the reviewer's widening (b), "a log of a monic `P` argument is `P`", into
step 2.

**The draft and the counterexample.**
- I drafted it as `sfShape'` (S2-D1):
  - `ldE` computes an expression's degree and leading coefficient at infinity.
  - In the log case, an argument of class `P` that contains no exp or log and has leading
    coefficient 1 becomes `P` instead of `S`.
  - It differs from TB-D8 v5's `sfShape` in that clause only (checked by `diff`).
- A compiled probe (`~/scratch/fqperf/bench5/Scripts/P32.lean`, output in
  `~/scratch/adr63/step2/probe32.out`) shows it is **unsafe**:

| probe | `sfIn` | `sfIn'` | pass 1 trace SF | final tower SF | ledger | `runE` |
|---|---|---|---|---|---|---|
| B0 `log x` (control) | yes | yes | yes | yes | 0 | `viaP integral` |
| B1 `log(x + log x)` | no | yes | yes | yes | 0 | `viaP notElementary` |
| **B2 `log(2x) + log(x + log x)`** | no | **yes** | **no** | **no** | 1 | `gen notElementary` |
| B3 `log(x + log x) + log(2x)` (B2 reordered) | no | yes | yes | yes | 1 | `gen notElementary` |
| B4 `log(x + log(2x))` | no | no | yes | yes | 0 | `viaP notElementary` |
| B5 `log(2x)·log(x + log x)/x` | no | yes | no | no | 1 | `gen notElementary` |
| B6 `exp(x + 1)` (`sfIn`) | yes | yes | yes | yes | 0 | `viaP integral` |
| B7 `log(2x) + exp(log x)` (`sfIn`) | yes | yes | yes | yes | 1 | `abs integral` |

**Why B2 breaks it.**
- In B2, `log(2x)` is visited first and becomes the generator `θ`.
- `log x` is then in span and is rewritten (`rwL`) as `θ − log 2`.
- So `x + log x` carries the symbol `log 2`, and `log(x + log x)` gets it in its derivation.
- Monicity of the argument does not help, because the constant comes from *another* log's
  argument. This is the `rwL` caveat recorded in §1.

**The class is also more pessimistic than needed.**
- B4 is outside `sfIn'`, yet it builds a symbol-free tower: a new log generator's `w = Dv/v` is
  scale-invariant, so no constant appears unless a rewrite brings one in.
- B2 and B3 are the same function in a different order, and only one is symbol-free.
- So an input-only rule for logs would have to track every log argument's leading coefficient and
  the visit order. That is the "finer abstract interpretation" of §6, not a cheap widening.

**What I propose instead.** Widening (b) goes in through the run hypothesis itself.
- Its safe cases (B1, B3, B4) satisfy `NoSymRun`, and its unsafe cases (B2, B5) do not (§9.4).
- `sfShape'` stays in the draft file only as the recorded rejected candidate, with B2 as a guard.
- `sfIn` and TB-D8's `sfShape` are unchanged, so their pins do not move.

### 9.2 Definitions (new; sign-off needed)

**S2-D2a, `SymFreeSt cf b`.**
- Every `wⱼ` of the state's tower is `LvlK.mapF cf.ι` of a `K₀` element.
- This is TB-S8a's conclusion, stated on a state.

**S2-D2b, `NoSymRun cf e₀`: "the builder introduces no constant symbol"** (decision 1's
hypothesis; step 4 removes it).
- For every restart choice `rn` that pass 1 reaches (`Reached`, the existing inductive that
  TB-S12a uses), pass 1 from `rn` ends in a `SymFreeSt` state.
  - `Sup.BR.st`: every pass outcome carries its state, including refusals and restarts.
- **Pass 2 is not constrained.**
  - Its certificate is used only when its mirror gives a descent, and a descended tower is
    symbol-free (the first case of TB-S8a's proof). Otherwise the build falls back to pass 1's
    certificate.
  - B3 shows why this matters: pass 2's shifts bring `log 2` into a derivation, and the certificate
    is pass 1's, which is symbol-free. A variant that also checks pass 2 (`NoSymRun2`, measured in
    §9.4) rejects B3 and covers fewer inputs.
- **The reading is (D), symbols in a derivation**, not (L), an empty ledger.
  - (L) (S2-D2c, `NoLedgerRun`, kept for comparison) would exclude `sfIn` inputs such as B7, whose
    ledger holds `log 2` while the tower stays symbol-free.
  - (D) is what decision 1 means by "a symbol enters" (into a derivation). It is also what TB-S8a
    already proves for `sfIn`.
- **It is run-dependent and not vacuous for completeness.**
  - It constrains the states that passes *reach*, not the output.
  - A run that refuses or restarts still ends each pass in a state. So the hypothesis does not
    become true merely because the build fails, and S2-S1 then still claims the build succeeds.

**S2-D4, `noSymRunB cf e₀`.**
- A computable sufficient check. It is an untrusted helper: its spec S2-S5b is what counts.
- It follows `loopStep`'s restart chain from `{}` for at most `fuelOf e₀ + 1` passes, applying
  `sfB` (the existing computable SF reading) to each pass's state.
- It returns `false` if the chain does not end within that bound.
- It serves three purposes: the corpus-reach measurement (checklist item 9), the non-vacuity
  witness off `sfIn`, and guards.

**S2-D3, `RefuseC.Meaning` v6.**
- The `rootOverLog` clause drops its conjunct `sfIn e₀ = true`.
- `buildCT` (TB-D5, a signed provenance body) loses its first branch,
  `w = .rootOverLog ∧ sfIn e₀ = false → outOfScope "not sfIn"`, and nothing else.
- Step 0 met that branch on none of the 900 entries.

### 9.3 Statements (sign-off needed; proofs after)

| id | replaces | text (hypotheses → conclusion) |
|---|---|---|
| S2-S1 | TB-S8 `buildFQ_complete` | `RealK κ`, `Defined`, `ChainTrans`, `sfIn e₀ = true ∨ NoSymRun (cfFQ rep k (nEL e₀)) e₀` → `∃ c, buildFQ rep k e₀ = .ok c` |
| S2-S2 | TB-S8a `sfIn_towerSF` | the same disjunction, `buildFQ … = .ok c`, `repOfC … c = .ok o` → every `o.T.w j` lifts from `FQ k` |
| S2-S3 | TB-S12 `fuelOf_sufficient` | the same disjunction → `buildFQ … ≠ .error (.outOfScope "fuel")` |
| S2-S4 | TB-S6's `buildFQ_rootOverLog` | `buildFQ … = .error .rootOverLog` → `RefuseC.Meaning' e₀ .rootOverLog` (no `sfIn` conjunct) |
| S2-S5a | new | `sfIn e₀ = true` → `NoSymRun (cfFQ rep k (nEL e₀)) e₀` |
| S2-S5b | new | `noSymRunB (cfFQ rep k (nEL e₀)) e₀ = true` → `NoSymRun (cfFQ rep k (nEL e₀)) e₀` |
| S2-S6 | `TowerBuilderFQ.complete` (interface field) | S2-S1's hypothesis replaces `sfIn e₀ = true`; the other four fields unchanged |

**Why the disjunction keeps `sfIn`.** With S2-S5a it is equivalent to `NoSymRun` alone. Keeping
the disjunct makes each widened statement visibly imply the signed one (its pin becomes an
instance).

**What is not in step 2.**
- C-S2 and S2b's `S2bIn`/`S2bInR` belong to step 3.
- Removing `NoSymRun` and the conditional `notElementary` belong to step 4.
- `ResultE`'s meaning is untouched.

**Pins and guards that change** (trust base; listed for sign-off, changed only at implementation).
- `Test/Adr55Statements.lean`:
  - the texts of `buildFQ_complete`, `sfIn_towerSF` and `fuelOf_sufficient`;
  - `towerBuilderFQ`'s `complete` field;
  - `RefuseC_C`'s docstring (the `"not sfIn"` reason);
  - the pinned `buildCT` body;
  - `builder_builds_x`, which uses `sfIn x`.
- `scripts/test_adr55_statements.py`'s perturbations of those texts.
- `Test/S2bStatements.lean`'s uses of `TowerBuilderFQ.complete`, through `S2bIn_C` (unchanged in
  step 2, re-checked).
- New pins for S2-D2a/b, S2-D3, S2-D4 and S2-S1–S2-S6.

### 9.4 Corpus reach of the class (through the Lean entry point's check)

**Setup.**
- The driver is `~/scratch/fqperf/bench5/Scripts/P33.lean`, generated by `~/scratch/adr63/step2/gen33.py`.
  Per entry it computes, compiled:
  - `noSymRunB` (pass 1 only, the definition proposed);
  - `noSymRunB2` (pass 2 checked too, the stricter variant);
  - whether the final checked certificate's tower is symbol-free.
- Runner: `run33.py`, the same as step 0 (300 s, 8 GB, four at a time, no lock). Results are in
  `~/scratch/adr63/step2/results.jsonl`.

**Probes.**

| probe | `noSymRunB` | `noSymRunB2` | final tower SF |
|---|---|---|---|
| B1, B4, B7, C1 (`exp x`), N2 (`exp(eˣ)`) | true | true | yes |
| B3 | **true** | false | yes |
| B2, B5, N8 (`x^{log 3}`), N9 (`exp(x+1)+exp(x²)+exp(exp(x²+x))`) | false | false | no |

**The 900 entries outside `sfIn`.**

| `noSymRunB` | entries | final tower symbol-free |
|---|---|---|
| true | **174** | 174 (all) |
| false | 724 | 64 yes, 654 no, 6 not finished |
| timeout | 2 | — |

- **Reach.** Step 2's class takes in **174 of the 900** (19%) beyond `sfIn`.
  - All 96 W1 entries (step 0) are among them.
  - The other 78 have a ledger of length ≥ 1 with a symbol-free tower: the symbol sits in a
    coefficient of the integrand, not in a derivation, as in B7.
  - Their answers' unconditional meaning is step 3's question (S2b's free-ledger lemma and F1 on
    the wider class), not step 2's.
- **The pass-2 variant changes nothing on the corpus:** `noSymRunB2` agrees with `noSymRunB` on all
  896 entries where both finished (2 more timed out in `noSymRunB2`). Only B3 separates them, so the definition stays pass-1-only.
- **Consistency with S2-S2.** No entry has `noSymRunB = true` and a final tower with a symbol.
- **The gap: 64 entries build a symbol-free tower but fail the hypothesis.**
  - In each, pass 1's states carry a symbol, and pass 2's descended certificate is the one chosen.
  - A hypothesis that admitted them by looking at the chosen certificate would read the build's
    output. That is vacuous for completeness ("if the build returns a certificate with a descent,
    the build returns a certificate").
  - So they wait for step 4, or for a hypothesis on pass 2's states that `complete` can still use
    non-vacuously. I have not designed one.
- **Rest.** The other 654 build towers with a symbol in a derivation. They are step 4's (W2, with
  `notElementary` conditional).
- **No crash** in this run either. 2 entries timed out in `noSymRunB` (`R-3.2.2-368/369`, the same as step 0's
  builder timeouts), and 6 finished it (all `false`) but timed out later (`R-3.1.2-324`,
  `R-3.2.2-320/321`, `R-3.5-15/40/66`).

### 9.5 Pre-sign-off checklist (statement stage)

1. **Rule 9c.**
   - `NoSymRun` and `noSymRunB` read only the run's own passes, computed from `e₀` and `rep`.
   - No witness or sub-problem is supplied. `κ` and `r` are, as in TB-S8, only hypotheses about
     the input's realization.
2. **Degenerate settings.**
   - `e₀ = x`: no generators, so `SymFreeSt` holds vacuously and TB-S8's existing
     `builder_builds_x` carries over.
   - `log 0`: excluded by `Defined`; the builder refuses `undefined`.
   - A run that restarts: `Reached` covers every restart's pass.
   - A run whose first pass refuses before any symbol: `NoSymRun` holds, and S2-S1 claims success,
     so `ChainTrans` must exclude that refusal. That is S2-S4 for `rootOverLog`, and TB-S6 and
     `bpass_undef_cls` for `undefined`.
   - Machine-checked guards on the definitions are in the draft. Guards on `noSymRunB` over `FQ`
     are compiled (§9.4), because the interpreter is too slow on the builder.
3. **Honest-input controls.**
   - B1, B3 and B4, and the W1 corpus entries, satisfy the check (§9.4).
   - B2 and B5 fail it, as they should.
4. **No unstated signatures.** Every definition and statement above is Lean text in the draft
   file.
5. **Non-vacuity of `NoSymRun` off `sfIn`.** By S2-S5b and §9.4's compiled `noSymRunB = true` on B1
   (outside `sfIn`).
6. **Items 7–8** (the failure-site table and mutation table) come with the proofs' draft, not
   the statement texts.

**Risk for the proofs** (not a statement change).
- S2-S4 claims that `rootOverLog` off `sfIn` still means "not transcendental where defined".
- If argument (i)'s higher-level pieces can vanish at `r` (§3, Probe9), a `rootOverLog` refusal
  could have another cause. Then S2-S4 would be false as stated.
- The fallback would keep `buildCT`'s guard with `noSymRunB` in place of `sfIn`:
  `rootOverLog ∧ noSymRunB = false → outOfScope`.
- I will report that as soon as the proof attempt shows it, before changing anything.

### 9.6 Amendments after sign-off (the lead, 2026-12-10)

**Sign-off of §9's texts (verbatim):**

> Step 2 statement texts signed off: NoSymRun and noSymRunB, the amended RefuseC.Meaning and
> buildCT, the widened TB-S8/S8a/S12 and TowerBuilderFQ.complete, the two new statements, the §9.3
> pin changes, and (b) through the run hypothesis. Proofs riskiest first (rootOverLog without sfIn);
> if it fails, report before switching to the noSymRunB-keyed guard. Checkpoint at 2,500 lines,
> trigger at 8,000.

**Amendment 1: the guard is kept.**

The lead's decision, verbatim:

> Switch approved: RefuseC.Meaning .rootOverLog as signed, without the sfIn conjunct; buildCT keeps
> the guard (rootOverLog ∧ sfIn = false ∧ noSymRunB = false → outOfScope "symbol in a derivation").
> Update buildCT's pin and RefuseC_C's docstring accordingly, with a mutant that drops the guard;
> record in ADR 0063 that step 4 lifts it under the independence condition. Continue with the
> noSymRunB = true proof of S2-S4.

Why the guard stays:
- S2-S4 without any guard claims that `rootOverLog` means ¬ChainTrans on every run, including W2
  runs.
- At the refusal, the "algebraic" half holds on every input. Clearing denominators gives
  `exp(d·v) = c·Π uⱼ^{nⱼ}·Π θᵢ^{nᵢ}` with integer exponents.
- The "not in `F`" half is a Kummer argument: a split piece is not a `d`-th power. On W2 runs,
  pieces can carry symbols in their coefficients (`x + log 2`).
  - Under the actual constants, such a piece becomes a power, or two pieces share a root, only
    through a polynomial relation among `e`, `log 2`, ….
  - Ruling that out is the Schanuel question.
- So the claim stays guarded off `sfIn`. **Step 4 lifts the guard under the independence
  condition.**

**Amendment 2, option (A): `NoSymRun` replaced by `NoLedgerRun`; the guard keyed on `noLedgerB`.**

The lead's decision, verbatim:

> (A) signed off: step 2's hypothesis is sfIn e₀ = true ∨ NoLedgerRun; the buildCT guard is keyed
> on noLedgerB instead of noSymRunB. Update the signed texts of S2-S1–S2-S3, S2-S5a/b, S2-S6, the
> guard and the pins, with mutants; run the statement-check script. In ADR 0063, record why
> NoSymRun was insufficient (symbols in values, the log x + exp(x·log(2x) − x·log 2) example), and
> that the 78 symbol-free-tower entries with non-empty ledgers move to step 4 with the independence
> condition alongside the guard's lifting. Then the S2-S4 proof.

**Why `NoSymRun` was insufficient: symbols in values.**
- S2-S1 (completeness) and S2-S4 (`rootOverLog`'s meaning) rest on the same argument: L5 at an exp
  node.
  - A non-integral coordinate would make the actual exp value algebraic over the earlier chain
    without being in it, so ChainTrans fails.
  - That needs every built value related to the actual value of its subterm, node by node.
- The `sfIn` proof uses decoupled relations, `ActOK`:
  - `v = lift v₀ + c` with actual value `φ₀ v₀ + γ`;
  - `c` (a symbol) is unrelated to `γ` (an actual constant).
  - This works because `sfShape` keeps each value that reaches an exp or log in one of those
    shapes.
- `NoSymRun` keeps symbols out of the tower's derivations, but not out of values.
- **The example: `log x + exp(x·log(2x) − x·log 2)`.** It is outside `sfIn`: `x·log(2x)` is
  `P × S`, so `T`. Its run is in `NoSymRun`.
  - `log x` becomes the generator `θ`.
  - `log(2x)` is rewritten as `θ + σ`, with `σ = log 2` in the ledger.
  - The exp's argument is `x·(θ + σ) − x·σ = x·θ`, which is symbol-free only because `σ` cancels.
- To relate that argument to its actual value, `σ` must be set to the actual constant `log 2`
  wherever it occurs.
  - Doing so is a ring homomorphism on the values only if no denominator containing symbols
    vanishes at the actual constants. That is again the independence question.
  - Without it, a node whose relation is lost can feed a refusal, or an exp generator, whose
    relation the proof cannot reach.
- Branches are not a further problem. `cS` takes logs only of germs with rational imaginary part,
  where `log` is exactly additive (`Lgc_E`, `Ec_injOn`). A negative-argument input such as `log x` at
  `x < 0` is not `Defined`.

**Why an empty ledger is enough.** With no ledger entry in pass 1:
- no symbol occurs anywhere;
- no exp drops a constant, and no log rewrite adds one;
- every built value is the lift of a `K₀` value, and its relation to the actual value is exact.

The walk invariant is therefore "actual value `= φ₀(v₀)`, `v = lift v₀`" at every node, simpler than
`sfIn`'s four classes.

**Reach (compiled; `~/scratch/fqperf/bench5/Scripts/P34.lean`, `~/scratch/adr63/step2/results34.jsonl`).**
- `noLedgerB` is true on **exactly the 96 W1 entries** (step 0: descent, ledger 0) and on no other
  entry.
- The **78 entries** whose towers are symbol-free (`noSymRunB` true) but whose ledgers are not
  empty **move to step 4**, with the independence condition, alongside the guard's lifting.
- 4 entries timed out, as before.
- Probes:

| probe | `noSymRunB` | `noLedgerB` |
|---|---|---|
| B1, B4, N2 (`exp(eˣ)`), C1 (`exp x`) | true | true |
| B3, B7 (`sfIn`) | true | false |
| B2, B5, N8, N9 | false | false |

**The texts as amended** (draft file `notes/decisions/0063-draft/Step2Draft.lean`). It type-checks
against the branch build; the only output is the `sorry` warnings.
- S2-S1, S2-S2, S2-S3 and S2-S6 have the hypothesis `sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀`.
- S2-S5a becomes `noLedgerRun_noSymRun`: an empty ledger brings no symbol into a derivation. It
  serves S2-S2's case off `sfIn`.
  - v1's S2-S5a (`sfIn → NoSymRun`) is dropped. `sfIn` no longer implies the hypothesis (B7), so
    the disjunction is kept, with `sfIn`'s proof being the class walk.
- S2-S5b becomes `noLedgerB_spec`: `noLedgerB … = true → NoLedgerRun …`.
- The guard is `w = .rootOverLog ∧ sfIn e₀ = false ∧ noLedgerB cf e₀ = false → outOfScope "symbol in pass 1"`.
- **Implementation detail.**
  - `pin_def` cannot compare a `let rec`, so the check's loop is a named definition, `noLedgerGo`,
    with `noLedgerB` calling it. The behaviour is the signed text's.
  - `sfB` and `coeffsF` moved from `Interface.lean` to `Builder.lean`. `buildCT` reads them before
    `Interface.lean` is imported, and their names are unchanged.
- **Pins** (`Test/Adr55Statements.lean`): the copies of `noLedgerGo`, `noLedgerB`, `buildCT`'s
  body, `RefuseC.Meaning` and `RefuseC_C`'s docstring.
- **Mutants** (`scripts/test_adr55_statements.py`):
  - the guard dropped (`if false then`);
  - the guard keyed on `sfIn` only (v5's);
  - `noLedgerGo` accepting a pass with one ledger entry;
  - `noLedgerGo` true when the fuel runs out.
- **Statement check.** Run as `python3 scripts/test_adr55_statements.py --jobs 3` on branch
  `adr63-step2` (`5e4a12cb`). It passed, exit 0: "2 positive controls; 85 perturbed copies rejected
  by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder rejected at
  complete only".
- **On that branch:** `lake build` is green, with one `sorry`, `loopA_ne_root_nl` (the S2-S4 proof,
  next). The branch is not merged.

### 9.7 Amendment 3, option (A′): no witness generator in pass 1 (the lead, 2026-12-10)

The lead's decision, verbatim:

> (A′) signed off: step 2's hypothesis and guard become "pass 1 keeps an empty ledger and pushes no
> witness generator"; update NoLedgerRun, noLedgerGo, S2-S1–S2-S3, S2-S5, S2-S6, the guard and the
> pins, with mutants; run the statement check. In ADR 0063, add an explicit step 4 list with the
> reason each item moved: (1) lifting the rootOverLog guard under independence; (2) the 78
> symbol-free-tower entries with non-empty ledgers; (3) witness generators, with the global constant
> choice. Keep Tgt and mem_of_logDeriv_prim in the tree for step 4. Continue with S2-S4.

**Why witness generators were moved.**
- A witness generator is the log of a split piece. When the piece vanishes or has a pole at `r`, or
  its realization involves another witness generator, it has no logarithm among the germs.
- Its generator is then realized by a formal primitive, fixed only up to an additive constant.
  - `Tgt.exists_prim`: in the target or in a primitive extension with no new constants.
- A later `rwL` rewrite over such generators then holds only up to a constant: `cS`'s `Lg` is exactly
  additive only on its domain `P`.
- Off `sfIn`, a log value can be multiplied by a non-constant (`x·log v`). The offset then breaks
  the exact derivative relation of every exp generator built on it.
- The repair is a global choice of the primitives' constants over the whole pass:
  - all `rwL` relations at once, consistent by `Lg`'s additivity on `P`;
  - a homomorphism on the lattice they generate, extended to all pieces;
  - then a second walk with those constants.
  - My guess for its size: 1,500–3,000 lines.

**Reach** (compiled; `~/scratch/fqperf/bench5/Scripts/P35.lean`, `~/scratch/adr63/step2/results35.jsonl`).
- The new check is true on exactly the runs where the empty-ledger check alone was: the 96 W1
  entries.
- Among the probes it is true on B1, B4, `exp(eˣ)` and `exp x`.
- No entry is lost.

**Texts** (draft file v3).
- `NoLedgerRun`: every reached pass of pass 1 ends with an empty ledger and no `genW` annotation.
- `noLedgerGo` (`Risch/TB/Builder.lean`) checks both. The guard and the class of S2-S1–S2-S3, S2-S5
  and S2-S6 are unchanged in form: the hypothesis is `sfIn e₀ = true ∨ NoLedgerRun …`.
- New mutant: `noLedgerGo` accepting a witness generator.
- **Kept in the tree for step 4:** `Risch/TB/NL/Tgt.lean` (the bundled realization target and its
  primitive extension) and `Risch/TB/NL/Prim.lean` (`mem_of_logDeriv_prim`).
  - `Tgt.lean` depends on `Risch/TB/NL/LogExt.lean`, which moved unchanged from the ADR 0055 draft.

### 9.8 Step 4: what moved there, and why

1. **Lifting the `rootOverLog` guard under the independence condition** (§9.6, amendment 1).
   - On a run with symbols in its pieces' coefficients (`x + log 2`), "the root is not in `F`" can
     fail under the actual constants. A piece can become a power, or two pieces can share a root.
   - That happens only through a polynomial relation among the ledger's constants: the Schanuel
     question.
   - So `rootOverLog`'s meaning is claimed only on `sfIn` and on `NoLedgerRun` runs, and the guard
     answers `outOfScope "symbol in pass 1"` elsewhere.
2. **The 78 symbol-free-tower entries with non-empty ledgers** (§9.6, amendment 2).
   - Their towers have no symbol in any derivation (`noSymRunB` true), but symbols occur in values,
     e.g. `log x + exp(x·log(2x) − x·log 2)`.
   - Relating built values to actual values then means setting the symbols to their actual
     constants. That is a ring homomorphism only if no denominator containing symbols vanishes
     there, which is again the independence question.
3. **Witness generators, with the global choice of constants** (§9.7, amendment 3).
   - The ingredients are already proved: `Tgt` for primitives outside the germs, and
     `mem_of_logDeriv_prim` to bring `yᴺ` down to `F_p` when radicals involve witness generators.
   - The remaining work is the lattice argument for the constants and the second walk.

**Statement check after amendment 3.** Run as `python3 scripts/test_adr55_statements.py --jobs 3` on
branch `adr63-step2` (`cdb3f977`). It passed, exit 0: "2 positive controls; 86 perturbed copies
rejected by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder
rejected at complete only".

### 9.9 Step 2 proved (2026-12-10)

Every step 2 statement is proved on branch `adr63-step2`, with no `sorry`. The class is
`sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀` (§9.7).

| Statement | Lean name | Proof |
|---|---|---|
| S2-S1 (TB-S8, amended in place) | `buildFQ_complete` | Each refusal is excluded. The guard is excluded by `sfIn`, or by `noLedgerB` through the converse `NL.noLedgerB_of_run`. `undefined` after a witness generator is excluded because the run has none. `"repeat"` is excluded by `loopA_no_repeat` or `loopA_no_repeat_nl`. The fuel is excluded by S2-S3. |
| S2-S2 (TB-S8a, amended in place) | `sfIn_towerSF` (`Risch/TB/NL/TowerSF.lean`) | Factored into `towerSF_of_pass` in `SF.lean`. The `sfIn` case is ADR 0055's proof, kept as `sfIn_towerSF_sf`. The other case uses S2-S5a's pass-end lemma. |
| S2-S3 (TB-S12, amended in place) | `fuelOf_sufficient` | The proof is unchanged: it never used the class. The passes bound is extracted as `reached_passes_le`. |
| S2-S4 (the `rootOverLog` meaning) | `buildFQ_rootOverLog` (`S6Root.lean`) | The `noLedgerB` case is `NL.loopA_ne_root_nl'`: exact realization `RX`, split invariant `SIn`, and L5 through `flat_pure`. |
| S2-S5a | `noLedgerRun_noSymRun` | `NL.LX` needs no realization: the tower and the visited values lift exactly from `K₀` along every `go` step, for any tower scale and log combination. A non-`go` step keeps the tower or carries a witness generator (`NL.bstep_keepT`). |
| S2-S5b | `noLedgerB_spec` | `NL.noLedgerB_reached`. |
| S2-S6 | `TowerBuilderFQ.complete` | The field is widened. The instance passes `buildFQ_complete` unchanged. `builder_builds_x` and S2b's `CompleteOn` pass `Or.inl`. |

**Deviations from the signed texts.** None changes a statement's meaning.

- `NoLedgerRun` and `NoSymRun` read the pass's state through `Risch.TB.BR.st`, a new definition in
  `Builder.lean`. It is definitionally ADR 0055's `Sup.BR.st`. The draft's text names `Sup.BR.st`,
  but `Interface.lean`, where `TowerBuilderFQ.complete` needs `NoLedgerRun`, does not import
  `Support.lean`. `BR.st` is pinned by `pin_def`, and a mutant (`BR.st` forgetting the ledger) is
  rejected.
- `NoLedgerRun`, `SymFreeSt` and `NoSymRun` live in `Interface.lean`, in namespace `Risch.TB`. The
  two new theorems are `Risch.TB.noLedgerRun_noSymRun` and `Risch.TB.noLedgerB_spec`; the draft had
  namespace `Step2Draft`.

**Checks run on the branch (`f6a3453e`).**

- `lake build`: green (5873 jobs).
- `#print axioms` on `sfIn_towerSF`, `buildFQ_complete`, `fuelOf_sufficient`,
  `noLedgerRun_noSymRun`, `noLedgerB_spec`, `NL.noLedgerB_of_run` and `towerBuilderFQ`:
  `[propext, Classical.choice, Quot.sound]` for each.
- The `sorry`/`admit` scan over `Risch/` and `Test/` is empty.
- `python3 scripts/test_adr55_statements.py --jobs 3`: exit 0. "2 positive controls; 101 perturbed
  copies rejected by Lean; 15 perturbed texts rejected by the text check; the refuse-everything
  builder rejected at complete only."
  - The new mutants are each widened statement in its ADR 0055 text, `NoSymRun` in place of
    `NoLedgerRun`, `NoLedgerRun` without the witness conjunct or on the first pass only, a vacuous
    `SymFreeSt`, `BR.st` forgetting the ledger, S2-S5a reversed, and S2-S5b without its check or
    concluding `sfIn`.
- `scripts/ci_local/preflight.sh`: passed, after lemma-map row RISCH-0063-1.

Size: the branch's `Risch/` diff is +4619/−87 lines in 37 files, 4332 of them in `Risch/TB/NL/`.
That is above the 2,500-line checkpoint (reported at about 2,400) and below the 8,000-line trigger.

## 10. Step 3: C-S2 on step 2's class (statement texts, for sign-off; no proofs)

Lead's request (2026-12-10), verbatim: "After step 2's gate lands and §9.9 is merged: draft step 3's
statement texts (S2b's answer-level completeness, C-S2, on the step 2 class: sfIn or NoLedgerRun),
with what changes in S2bInR and the pins, and stop for sign-off before proofs."

Draft file: `notes/decisions/0063-draft/Step3Draft.lean`. It type-checks against step 2 as merged,
with `sorry` for the three proofs. The lead's preview (2026-12-10) agreed `S2bInW rep`, `S2bInR`
untouched, the conservativity lemma, and pinning the `repCanon` corollary. It asked for a
non-vacuity instance before final sign-off (§10.6, item 10).

### 10.1 The scope depends on the representative

- Step 2's class is `sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀`. Its second disjunct
  reads the run, and the run's configuration takes the representative `rep`.
- `S2bInR` (C-D14 v4) is input-only (R1): `ExprK (FQ k) → Prop`. So `NoLedgerRun` cannot be folded
  into it without fixing a representative.
- C-S2 already quantifies over `rep` before its scope (`∀ rep, lawful rep → ExpCompleteOn S (runE …
  rep)`). So a scope indexed by `rep` is well-formed, and neither C-D8 `ExpCompleteOn` nor C-D7
  `RefuseE.Meaning` changes.
- Whether `NoLedgerRun` is the same for every lawful representative is open. Pass 1 reads the
  representative through `opsFQ rep`:
  - `logConstAnn` uses `splitSym`, `logRel` and `logIndep`;
  - the mirror uses `back`, and through the mirror pass 1 reads the dropped constant `q` of an exp
    generator.

  A proof of independence would be a simulation of pass 1 across representatives; I have not
  estimated it.

**Options.**

| | scope | headline | cost |
|---|---|---|---|
| (1) **recommended** | `S2bInW rep` = `S2bInR ∨ (InTransClass ∧ NoLedgerRun (cfFQ rep …))` | C-S2 and A2-S8 amended in place, `S2bInR` → `S2bInW rep` | smallest (§10.4) |
| (2) | input-only: `NoLedgerRun (cfFQ repCanon …)` fixed | C-S2 for every lawful `rep` then needs `NoLedgerRun` independent of `rep` | (1) plus the simulation, unestimated |
| (3) | (1)'s class, as a separate theorem | C-S2 and A2-S8 unchanged; a new `integrateE_completeOn_nl` on the second disjunct only | as (1); `refused_meaning` then holds per scope, not on the union |

Under (1), the executed run (`repCanon`, A2-S8) has a decidable scope:

- `S2bInR` is decided by `sfIn` and `expArgHasLog`;
- the second disjunct is decided by `noLedgerB (cfFQ repCanon …)`, which equals `NoLedgerRun` there
  (S2-S5b and its converse `NL.noLedgerB_of_run`), together with ADR 0055's semantic
  `InTransClass`, which `S2bInR` already contains.

### 10.2 What changes in `S2bInR`

- **`S2bInR` (C-D14 v4) and `S2bIn` (C-D6) are unchanged.** They stay the input-only scope of the
  `sfIn` route. The `notFree` half is pinned on `S2bIn`.
- **A new definition, S3-D1 `S2bInW rep`** (C-D14′), adds the second disjunct. It drops
  `expArgHasLog` there: on `sfIn`, that condition serves only `buildFQ_noW` and
  `buildFQ_ledgerFree`, which `NoLedgerRun` replaces by S3-S1.

### 10.3 Statements

| # | Lean name | text | status |
|---|---|---|---|
| S3-D1 | `S2bInW` | `S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)` | new definition (sign-off) |
| S3-S1 | `buildFQ_noLedger_cert` | `NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ → buildFQ rep k e₀ = .ok c → c.hasW = false ∧ c.ledger = []` | new |
| S3-S2 | `S2bInW_of_S2bInR` | `S2bInR e₀ → S2bInW rep e₀`, conservativity | new (proved in the draft: `.inl`) |
| S3-S3 | `integrateE_completeOn` (C-S2) | `ExpCompleteOn (S2bInW rep) (runE (towerBuilderFQ k) rep)`, for lawful `rep` | amended in place |
| S3-S4 | `integrateE_completeOn_repCanon` (A2-S8) | `ExpCompleteOn (S2bInW repCanon) (runE (towerBuilderFQ k) repCanon)` | amended in place |
| S3-N1 | `NL.logLog_inTransClass` | `InTransClass logLog ∧ sfIn logLog = false`; the run half by evaluation (`#guard`) | new, **proved** (non-vacuity; checklist item 10) |
| (helper) | `NL.chainTrans_of_expFree` | a defined `e₀` without `exp` subterms has `ChainTrans` (constants of `L` in `C`, `X′ = 1`, constant parameters) | new, **proved** |

**How S3-S1 is meant to be proved.**

1. Pass 1 ends `.go b1` at a reached choice, so `NoLedgerRun` gives `b1.L = []` and no `genW` in
   `b1.anns`.
2. `b1.ev = []`, because `ev` grows only together with a new log entry (`bstep.logRw`, `isNew`).
   So `buildCT` picks among `[c1, c1']`, which are pass 1's.
3. `pass1_replay` gives `c.visit = b1.anns` and `c.ledger = setFlags [] … = []`.

**How S3-S3 is meant to be proved.** Totality on the second disjunct follows `runE_total`, with
S3-S1 in place of `buildFQ_noW` and `buildFQ_ledgerFree`:
- `viaP` is decided as before;
- the builder's certificate exists by S2-S1;
- with a descent, `ranAbs` is decided;
- without one, `freeE` on the empty ledger is true (`freeE_complete`, both hypotheses vacuous), and
  `ranGen` is decided.

`sound` is C-S7, unchanged. `refused_meaning` is unchanged: a builder refusal is TB-S6, and any
other refusal contradicts totality.

### 10.4 Size

| piece | estimate |
|---|---|
| S3-S1 (`ev` and the ledger, pass 1's candidates; reuses `towerSF_of_pass`'s case split and `pass1_replay`) | 150–300 lines |
| C-S2's totality on the disjunction (a second branch of `runE_total`) | 60–120 |
| pins and mutants (below) | 80–150 |
| **total** | **about 300–550**, well under ADR 0063 §5's step 3 estimate (1,500–4,000) |

The estimate is small because `NoLedgerRun` removes the free-ledger lemma and F1 from step 3's
path. ADR 0063 §5 had planned to widen them (`L0Inv`) for step 3. On `S2bInW`'s second disjunct the
ledger is empty, and the non-empty-ledger entries are step 4's (§9.8, item 2).

### 10.5 Pins (trust base: `Test/S2bStatements.lean`, `scripts/test_s2b_statements.py`)

- **New:**
  - `S2bInW_C`, pinned by `rfl`;
  - `buildFQ_noLedger_cert` and `S2bInW_of_S2bInR`, as theorem copies with `#same_type` and
    `#same_binders`;
  - `integrateE_completeOn_repCanon`, which is not pinned today; I propose pinning it, since it is
    the executed run's headline.
- **Changed:** C-S2's copy, `S2bInR` → `S2bInW rep`. The script's frozen text and its two C-S2
  mutants (without `hrep`; on `S2bIn`) are re-keyed to the new text.
- **New mutants**, each of which must fail:
  - `S2bInW` without the `S2bInR` disjunct;
  - without `InTransClass` on the second disjunct;
  - with `NoSymRun` for `NoLedgerRun` (§9.6: insufficient);
  - C-S2 in its v4 text (`S2bInR`), as a copy and in the text check;
  - S3-S1 concluding only `c.hasW = false`;
  - S3-S1 without `NoLedgerRun`;
  - A2-S8 at an arbitrary `rep`.
- **Unchanged:** `S2bInR_C`, `S2bIn_C` and the `expArgHasLog` pins. ADR 0055's pins are unchanged
  too (S3 changes no builder statement).
- **Lemma map:** RISCH-0051-19 is amended to `S2bInW`, and a row is added for S3-S1.

### 10.6 Pre-sign-off checklist (statement stage)

1. **Rule 9c.** No new inputs. `e₀` and `rep` are as in C-S2. `NoLedgerRun` quantifies over the
   run's own reached choices from `{}`; no sub-problem is supplied.
2. **Degenerate settings.**
   - `e₀ = x` is in `S2bInR` (`x_in_class`).
   - Constant inputs are in `sfIn`.
   - Representatives that are not lawful are excluded by `hrep`, as before. A lawful representative
     whose `back` fails changes only the mirror, so the certificate may lose its descent and be
     answered `ranGen`, which is still decided.
   - An empty ledger makes `freeE` true vacuously; that is S3-S3's own step, to be proved.
3. **Honest-input controls.** There is no new reject exit. The compiled run on the 96 W1 entries
   (§10.7) answers all but one, which timed out.
4. **No unstated signatures.** Every piece has a stated lemma (S3-S1 to S3-S4).
5. **Path coverage.** On the second disjunct, `integrateE` takes `viaP` (92 of 96 entries) or
   `fromBuilder` → `runCert` → `ranAbs` (3) or `ranGen` (none observed). Each lands in S3-S3's
   proof plan.
6. **Stand-ins.** None.
7. **Failure-site table.** It is to be generated with `check_failure_sites.py` against the draft
   once the lead picks an option. Rows: `builder`, `unchecked`, `notFree` (a witness or a non-free
   ledger; excluded by S3-S1), `undecided`.
8. **Mutation table.** Step 3 adds no executable code (a scope definition and proofs). So
   `mutate_common.py` has no code to mutate; the pins' perturbations (§10.5) are the controls.
9. **Corpus reach through the Lean entry points** (§10.7).
10. **Non-vacuity of the new disjunct** (the lead, 2026-12-10, option 2). `log(log x)` is in
    `S2bInW repCanon` and not in `S2bInR`.
    - **Proved:** `Risch.TB.NL.logLog_inTransClass : InTransClass logLog ∧ sfIn logLog = false`
      (`Risch/TB/NL/NonVac.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
      - `Defined` at `cS 3`: `x` and `log x` have germ logarithms `log z` and `log (log z)`, real
        near `3`.
      - `ChainTrans`: by the general lemma `chainTrans_of_expFree`, which says every defined
        expression without `exp` has a transcendental chain. Each `F_p` is closed under `′`, and a
        log's value has derivative in `F_p`, so the trace lemma `mem_of_isAlgebraic_deriv_mem`
        puts an algebraic log value in `F_p`.
      - Exps are not covered: for an exp, the trace argument gives only a power of the value in
        `F_p`.
    - **Checked by evaluation, not by a kernel proof:** the run half
      `NoLedgerRun (cfFQ repCanon 0 2) logLog`, as `#guard noLedgerB … = true` in
      `Test/Adr63NonVacuity.lean`, together with S2-S5b `noLedgerB_spec`.
      - The kernel cannot reduce `FQ` arithmetic: `decide +kernel` is stuck even on
        `(2 : FQ 0) + 1 = 3` (`notes/mathlib-feedback.md` §1.8).
      - Controls: probe B2 `log(2x) + log(x + log x)` fails the check, `x` passes it, and a flipped
        `#guard` on B2 is rejected.
    - Size: 399 lines (the trace lemma, the exp-free lemma, the instance, the test).
11. **Routing conservativity.** S3-S2 (`S2bInR → S2bInW rep`). No routing changes: `runE` is
    unchanged, so every answer, including those through a producer (`viaP`), is the same.

### 10.7 Reach (measured through the compiled entry points)

- **Step 0's driver** (`runE`, compiled, each entry alone, 300 s), joined with step 2's compiled
  `noLedgerB` over `repCanon`, gives 100 rows with `noLedgerB` true. Of these, 96 are corpus
  entries, all off `sfIn`.
- Their step-0 answers: 64 `viaP notElementary`, 28 `viaP integral`, 3 `ranAbs integral`, and 1
  timeout (`R-3.3-434`: the certificate was built with a descent, and the run did not finish in 300
  s). None was refused.
- Step 0 ran on `main` before step 2. Step 2 changed only `buildCT`'s refusal guard, so these
  answers carry over. **To be re-run on step 2's merged build before sign-off** (§10.8).
- So the widened C-S2 adds 96 corpus entries to the scope on which `runE` is proved to decide.

### 10.8 Re-run after step 2's merge, and the conditional sign-off

**The lead's message (2026-12-11, overnight), verbatim:**

> Overnight, conditional sign-off for step 3: after step 2's gate lands, merge §9.9 and the feedback
> note, re-run the 96 entries, and commit the draft and §10. If the re-run shows no new refusals,
> crashes or answer changes, and the statement texts are as drafted (S2bInW rep, S3-S1, the
> conservativity lemma, the amended C-S2 and repCanon corollary, with pins and mutants), treat them
> as signed off: run the statement check and start the proofs, then gate step 3. If the re-run shows
> anything unexpected or a text has to change, stop and report. Same documentation-only gate-failure
> rule as before.

- Step 2 merged at `0dde46f3`, with record `9b2523c2`: local CI passed in 0 h 45 m.
- §9.9 and the feedback note merged at `f9e898c7`.
- **The re-run** (`~/scratch/adr63/step3/rerun/`):
  - Setup: the step 0 driver (`runE` compiled, each entry alone, 300 s, 8 GB, 4 at a time, no
    lock), on step 2's builder, over the 96 corpus entries with `noLedgerB` true.
  - Answers: 28 `viaP integral`, 64 `viaP notElementary`, 3 `ranAbs integral`, and 1 timeout
    (`R-3.3-434`, as at step 0).
  - **No refusal, no crash, no answer changed against step 0.**
- **The statement texts are as drafted.** So by the lead's conditional sign-off, S3-D1 and S3-S1 to
  S3-S4 are **signed off (2026-12-11)**.

### 10.9 Step 3 proved and merged (2026-12-11)

- **Proved on `adr63-step3`:**
  - S3-S1 `buildFQ_noLedger_cert`, via `NL.pass_ev`: an empty ledger records no log constant, so
    pass 2 does not run.
  - S3-D1 `S2bInW rep` and S3-S2 `S2bInW_of_S2bInR`.
  - S3-S3 C-S2, `ExpCompleteOn (S2bInW rep) (runE (towerBuilderFQ k) rep)`. `runE_total` gets a
    second case through S3-S1 and `freeE_nil`; the shared core is factored out as
    `fromBuilder_decided`.
  - S3-S4 A2-S8 on `S2bInW repCanon`.
  - Non-vacuity S3-N1, `NL.logLog_inTransClass` (§10.6, item 10).
- **Size:** about 480 new lines in `Risch/` with the non-vacuity instance, against the 300–550
  estimate plus the instance.
- **Checks:**
  - `lake build`: green (5966 jobs).
  - The `sorry`/`admit` scan: empty.
  - `#print axioms`: `[propext, Classical.choice, Quot.sound]` for the step 3 theorems.
  - `test_s2b_statements.py`: exit 0, 160 negative controls.
  - `test_adr55_statements.py`: exit 0, 101 + 15.
  - `preflight.sh`: passed.
- **Merged** at `83573e8f`, with record `3cd4dbda`: local CI passed in 0 h 43 m.

## 11. Step 4: scoping (docs only; for sign-off)

### 11.0 The request (the lead, 2026-12-11), verbatim

> Step 3 merged; thanks. Next, docs only: scope ADR 0063 step 4 from its
> §9.8 list (lifting the rootOverLog guard under independence; the 78
> entries with non-empty ledgers; witness generators with the global
> constant choice). Address its overlap with the notFree ADR (S2b-W and
> the relation route, item 2 of the transcendental map), and propose
> whether to combine them. Say exactly how the independence condition
> is stated (which constants, what "independent" means formally, and
> where notElementary becomes conditional), with examples. Survey the
> reusable machinery (Tgt, mem_of_logDeriv_prim, the generalized (Sat))
> before estimating, and give a staged order, smallest step first. Stop
> for sign-off.

### 11.1 Summary

1. **Items 1 and 2 are one stage.**
   - Both need the same thing: setting the ledger's symbols to their actual constants is a ring
     homomorphism on everything the run builds.
   - That holds exactly when the actual constants are algebraically independent over the
     parameters' values. Formally, the reading `κ` of `FQ k` extends to a ring hom
     `κ' : FQ (k + J) →+* ℂ` that agrees with pass 1's ledger.
   - This is the same `κ'` that ADR 0051's C-D4 already requires of every `ranGen` answer.
   - Under it, step 2's walk goes through with `FQ (k + J)` in place of `K₀`. The generalized (Sat)
     (`SatG`) is stated for any field hom `ψ`, and it carries the Kummer half of `rootOverLog`
     ("not a power, no shared root") because a field hom keeps squarefreeness and coprimality.
2. **Item 3 (witness generators) has no measured corpus reach off `sfIn`.**
   - Step 0's 900 entries gave no witness certificate.
   - Constructed inputs do give one: `exp(½·log((log x)²))` builds a witness certificate with a
     non-free ledger, and `integrateE` refuses it `notFree`.
   - Its realization (`Tgt`, the global choice of constants, the second walk) is the same
     construction as S2b-W's `WitExt`.
3. **Recommendation: a partial combination.**
   - Step 4 keeps items 1 and 2. That covers the 799 non-`sfIn` entries with a non-empty ledger
     (all with a certificate and a free ledger; none with a witness).
   - Item 3 moves to the `notFree` ADR, which owns witness generators and non-free ledgers on both
     sides: the builder's completeness and the answers.
   - That ADR reuses step 4's independence predicate unchanged, with the relation route as its
     "modulo certified relations" form.
4. **Estimate for step 4 (items 1–2), raw new lines before the ~2× factor:** 3,700–8,400, plus
   400–900 for an optional non-vacuity proof with a non-empty ledger. This is higher than §5's
   guess of 1,000–3,000 on top of steps 2–3. The reason is that step 2's walk (`RX`, `LX`, the step
   and exit lemmas) is keyed to the empty ledger and has to be redone with the ledger branches.
   The model half (purity, L5, (Sat)) carries over.

### 11.2 What the 900 entries need (step 0 and step 2's reach, re-read)

From `~/scratch/adr63/step0/results.jsonl`, joined with `step2/results34.jsonl` (`noSymRunB`):

| certificate | `noSymRunB` | entries | §9.8 item |
|---|---|---|---|
| ledger 0, descent | true | 96 | done (steps 2–3) |
| ledger ≥ 1, free, descent | true | 75 | item 2 (the 78) |
| ledger ≥ 1, free, no descent | true | 3 | item 2 (the 78) |
| ledger ≥ 1, free, descent | false | 66 | item 1's class (symbols in derivations) |
| ledger ≥ 1, free, no descent | false | 655 | item 1's class |
| no certificate (timeout before it) | — | 5 | — |
| witness generator | — | **0** | item 3 |
| non-free ledger | — | **0** | the `notFree` ADR |

- **Ledger lengths:** 1 (662), 2 (110), 3 (21), 4 (6).
- **Parameters:** 22 of the 799 have `k = 0`, so their ledger constants are fixed numbers (`log 2`,
  `e`). The other 777 are Rubi's parametric families (`k` from 1 to 11).
- **The 78 are not a separate problem.**
  - The decision of §7 states step 4 as "removing the run-dependent hypothesis", which covers all
    799, not only the 78.
  - The 721 with symbols in their derivations need nothing beyond the 78, once the symbols have
    actual values through `κ'`: a derivation `σ/x` (from `x^{log 3}`) is realized as `log 3 / x`.
  - So §9.8's items 1 and 2 share one hypothesis and one walk.

### 11.3 The independence condition, stated exactly

**Which constants.**
- The constants are the ledger's symbols `σ₁, …, σ_J` (`symsFQ k J`, the last `J` variables of
  `FQ (k + J)`).
- Each ledger entry fixes its symbol's actual value through the structure `cS r`:
  - a log entry `logK _ c b _` gives `c·σᵢ = Lg(κ b)`, e.g. `σ = log 2` from `log(2x)`;
  - an exp entry `expK _ a` gives `σⱼ = E(κ a)`, e.g. `σ = e` from `exp(x + 1)`, or `σ = e^{c₀}`.
- These are TB-D7's `LedgerValues`. A symbol with no entry has no constraint.
- **The ledger is pass 1's, as computed by the run (rule 9c).** It is not chosen, and not the
  certificate's, so the hypothesis makes sense even where the builder fails. That is the form
  `NoLedgerRun` already has.

**What "independent" means: the definition (S4-D1, proposed).**

```lean
/-- The run's ledger can be read at the actual constants by one ring hom on all of `FQ (k + J)`. -/
def IndepRun (cf : BCfg (FQ k) (FQ (k + J))) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ) : Prop :=
  ∃ κ' : FQ (k + J) →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧
    ∀ st, Reached cf e₀ st → LedgerConsistent cf.σ st.L κ' (cS r)
```

- `FQ (k + J)` is a field, so `κ'` is injective. So `IndepRun` holds iff:
  - the used symbols' actual values `s_i` are **algebraically independent over the subfield
    `κ(FQ k)` of `ℂ`**;
  - and `κ` itself is injective. That is already the convention for parametric inputs: the
    parameters' values are algebraically independent over `ℚ`.
- Unused symbols can take any values independent of the rest, since `ℂ` has infinite transcendence
  degree.
- The equivalence with Mathlib's `AlgebraicIndependent` would be a pinned lemma (S4-S0), both as
  documentation and as a sanity test. The proofs use the `κ'` form.
- **Why this form.**
  - It is ADR 0051's C-D4 `ranGen` hypothesis (`∃ κ', … ∧ LedgerConsistent …`) on the run's own
    ledger. So a corollary can say that `IndepRun` gives the `κ'` part of every `ranGen` answer's
    `Hyp` (S4-S6).
  - It needs no new notion of independence.
  - It is not decidable (it is transcendence), so it is a hypothesis of statements, never a check.

**Where `notElementary` becomes conditional.**

| claim | hypothesis today | after step 4 |
|---|---|---|
| `viaP` answers (C-S7, C-S1) | none | unchanged |
| `ranAbs` answers (descent) | `LedgerValues` + `CertInA`: **unconditional** (`hyp_real`) | unchanged (141 of the 799) |
| `ranGen` answers, `integral` and `notElementary` | C-D4's `κ'`: conditional (Schanuel boundary; `integral` until ADR 0061) | unchanged in meaning; **new corollary S4-S6**: at a `κ` with `IndepRun`, the `Hyp` holds (658 of the 799: 199 `integral`, 439 `notElementary` at step 0) |
| the `rootOverLog` refusal (`RefuseC.Meaning`) | unconditional, but **guarded**: refused `outOfScope` off `sfIn` and `NoLedgerRun` | **conditional**: `∀ κ r, RealK κ → Defined → IndepRun … κ r → ¬ ChainTrans`; the guard is removed (S4-S3) |
| completeness (TB-S8, C-S2) | class `InTransClass ∧ (sfIn ∨ NoLedgerRun)` | adds `InTransClassI ∧ NoWitRun`, where `InTransClassI` is `InTransClass` witnessed at a `κ` with `IndepRun` (S4-D3) |

So completeness becomes conditional too: "the run answers" is promised only where independence
holds at a point where the input is defined and transcendental. The answers' meanings change
nowhere. They were already conditional exactly on `κ'`.

**Examples.** All were run through the compiled builder and `integrateE`
(`~/scratch/adr63/step4/P36.lean`, output `probe36.out`, on step 3's code).

| input | `k` | built (ledger) | answer today | `IndepRun` means | status of the condition |
|---|---|---|---|---|---|
| I1 `log x + exp(x·log(2x) − x·log 2)` (§9.6's example) | 0 | descent, `log 2` | `abs notElementary` | `log 2` transcendental | true (Hermite–Lindemann), not in Mathlib v4.35 (only `NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean`). The answer itself is unconditional (descent); only the completeness claim needs it |
| I2 `x^{log 3}` = `exp(log 3·log x)` | 0 | no descent, `log 3` (in a derivation) | `gen integral` | `log 3` transcendental | true (Hermite–Lindemann); not provable in Lean today |
| I3 `e^{x+1} + e^{x²} + e^{e^{x²+x}}` (probe N9) | 0 | no descent, `e` | `gen notElementary` | `e` transcendental | true (Hermite 1873); not in Mathlib |
| I4 `x^{log 2} + x^{log 3}` | 0 | no descent, `log 2`, `log 3` | `gen integral` | `log 2`, `log 3` algebraically independent | **open** (Schanuel's conjecture would imply it) |
| I6 `(log 2 − c₀)·exp(eˣ)` | 1 | no descent, `log 2` | `gen notElementary` | `κ c₀`, `log 2` algebraically independent | **false at `κ c₀ = log 2`**: there the integrand is `0`, which is integral, while the generic answer is `notElementary`. Correctly, the answer claims nothing there: no injective `κ'` sends both `c₀` and `σ` to `log 2` |
| I7 `exp(½·log(x + log 2) + ½·log(x + c₀))` | 1 | — | `refused builder outOfScope "symbol in pass 1"` (the guard) | as I6 | **why the guard exists**: generically the value is `√((x + σ)(x + c₀))`, algebraic and not in `F`, so the builder refuses `rootOverLog`. At `κ c₀ = log 2` the two logs coincide and the value is `x + log 2 ∈ F`, so the chain is transcendental there. The unguarded meaning would be false at that point; with `IndepRun` as a premise it is true |
| I8 `exp(½·log(x + log 2) + ½·log(x + log 3))` | 0 | — | guard (as I7) | `log 2`, `log 3` independent (open) | the Kummer argument needs only `log 2 ≠ log 3`, which is true. This is the narrowing recorded as roadmap item 5 (non-vanishing of a run-computed resultant), not proposed here |
| `exp(eˣ + c₀)` (constructed) | 1 | descent, **ledger 0** | `viaP notElementary` | — | already in step 2's class: `constOfK`'s default (§8) splits no constant off a nested argument, so no symbol arises |

### 11.4 The overlap with the `notFree` ADR (roadmap item 2)

**What the `notFree` ADR holds** (ADR 0051 v3.2's split; the placeholders of 2026-12-07):
- **S2b-W:** the answers on witness certificates (`ranAbsW`/`ranGenW`, today behind the signed
  refusal `runCert_hasW`). That means `WitExt`'s construction (a log-closed extension `L' ⊇ L` with
  its `ExpLog` structure), the transfers down, and `zrDyn` (the zero-log rebuild). Estimate
  1,300–3,200 (v3.5).
- **The relation route's completeness:** `relDyn`'s body (today the placeholder "no candidates"),
  iterated and composite relations. C-S4 (`relCert_sound`) and C-S5 (`kummer_elem_iff`) are
  already proved (S2b-R). The W spike's half was 1,550–3,600, of which the descent proof
  (600–1,500) is done.
- Its scope is `S2bIn`, i.e. `sfIn` inputs. On `sfIn` the builder is already complete with witness
  generators (TB-S8 on `sfIn` handles splits at level 0). So that ADR, as planned, needs nothing
  from ADR 0063.

**Where they overlap.**

| shared piece | step 4 | `notFree` ADR | verdict |
|---|---|---|---|
| realizing a witness generator (a formal primitive, fixed up to a constant; the constants chosen globally over the pass; a second walk) | item 3 (builder completeness off `sfIn`) | S2b-W's `WitExt` (answers on every witness certificate) | **the same construction, two consumers.** Build it once. The probes W6 `exp(½·log((log x)²))` and W7 `log x + W6` (witness certificates, ledger not free, refused `notFree`) need both |
| the independence hypothesis | `IndepRun` (S4-D1) | the relation route's `κ'` "without `σ_j`'s entry" (C-D4 `ranRel`) | **one predicate.** Certified relations (`σ² = 2`) make `IndepRun` provably false, and the relation route then replaces it by independence of the remaining symbols. Step 4 fixes the form; the `notFree` ADR states its relative version |
| non-free ledgers | not in step 4's corpus (0 of 799); excluded by `IndepRun` | the relation route | disjoint |
| the 799 W2 entries | all of step 4's reach | none (all free, no witness) | disjoint |

**Proposal: combine partially.**
- **(A, recommended)**
  - Step 4 = items 1 and 2 (stages 4.0–4.6 below).
  - Item 3 moves to the `notFree` ADR. When drafted, that ADR reserves its number and is renamed
    "witness generators and non-free ledgers". Its stages:
    1. N1, the relation route's completeness on `S2bIn`;
    2. N2, the shared witness realization (`Tgt` extended to an `ExpLog` structure; the global
       constants; the second walk);
    3. N3, S2b-W's answers on it;
    4. N4, the builder's completeness with witness generators off `sfIn`, under `IndepRun` (item 3).
  - Why:
    - the corpus weight is in step 4 (799 entries), not in witness generators (none measured);
    - the proofs are disjoint (step 2's walk with a field hom, against Kummer descent and formal
      primitives);
    - item 3's realization is exactly S2b-W's, so splitting it across two ADRs would build it twice.
- **(B)** One ADR for everything. It is larger (my guess 8,000–17,000 raw), and its first answers
  would wait behind the witness construction.
- **(C)** Keep §9.8 as listed: step 4 with item 3, and S2b-W separately. That builds the witness
  realization twice, or makes one ADR wait on the other's stage.

### 11.5 Reusable machinery (surveyed before estimating)

| piece | file (lines) | what it gives | used by |
|---|---|---|---|
| `Tgt`, `Tgt.ext`, `Tgt.exists_prim` | `TB/NL/Tgt.lean` (86) | a differential field over the germs `M z₀` with constants exactly `ℂ`, closed under adjoining a primitive (`modelNoNewConstants_of_primitive`, Bronstein Thm 5.1.1) | item 3 / N2 only. Missing: an `ExpLog` structure on the extension (S2b-W's `WitExt` needs one), and the global choice of constants |
| `mem_of_logDeriv_prim` | `TB/NL/Prim.lean` (198) | `g ∈ F(w)`, `w` a transcendental primitive, `g′/g ∈ F` ⇒ `g ∈ F` | item 3 / N2: brings `yᴺ` down to `F_p` when radicals involve witness generators. Not needed for items 1–2 |
| `LogExt` (`exists_log_L1`, `L1_constants`) | `TB/NL/LogExt.lean` (195) | a log of a germ that vanishes or has a pole at `r`, with no new constants | item 3 / N2 |
| **the generalized (Sat)**: `rsG`, `rsAxG`, `SatIG`, `satIG_snoc`, `rsAxL0`, `rsAxLs` | `TB/NL/SatG.lean`, `SatN.lean`, `SatL.lean` (156 + 137 + 85) | the root-set axioms with a piece's points taken as the normalized irreducible factors of its image under **any** `ψ : F₀ →+* E` (char 0), at every level, tagged by level; (Sat) by generator index | **items 1–2:** instantiated with `F₀` the levels over `FQ (k + J)` and `ψ` induced by `κ'`. Squarefreeness and gcds transfer along a field hom (`sq_map`, `map_gcdMonicG`), so a piece that is not a power and two coprime pieces stay so at the actual constants. That is the Kummer half of `rootOverLog`, and why `IndepRun` is stated as a field hom |
| purity, L5 at an exp node: `flat_pure`, `level_pure`, `nest_pure`, `l5_nl`, `QP.desc` | `FlatPure`, `LevelPure`, `NestPure`, `L5N` (191 + 151 + 105 + 442) | `Yᴺ = γ·Π pieces^{aⱼ}` forces divisibility of multiplicities at every level, so every coordinate is integral | items 1–2, with the pieces over `FQ (k + J)` (`QP.desc` becomes trivial, `φ = id`). `L5N` reads `QP`'s descent to `K₀` and is restated |
| the step 2 walk: `RX`, `LX`, `bstep_go_rx`, `bstep_keepT`, `SIn`, `XInv`, `exit_nl`, `loopA_ne_root_nl'` | `RX`, `RXStep`, `RXVisit`, `RXPush`, `RXRw`, `RXModel`, `LX`, `SIn`, `SInStep`, `SplitKeep`, `ExitN`, `RootN`, `Walk*`, `Mono`, `Spec` (about 2,500) | the realization invariant "actual = `φ₀(v₀)`, `v = lift v₀`" along an empty-ledger pass | **redone for items 1–2** as "actual = `κ'`-image of `v`". New are the branches that create entries: an exp's dropped constant `e^{v} = σ·e^{v−q}` with `σ = E(q)`, `rwL` and the log constant `log(c·u) = σ + log u`. They are exact by `LedgerConsistent`, with `cS`'s `E` additive on `A` and `Lg` additive on `P` (`Lgc_E`, `Ec_injOn`, §9.6). The plain visits and splits carry over with `K₀ := FQ (k + J)` |
| `EvP`, `pass_ev` | `TB/NL/Ev.lean` (144) | an empty ledger records no log constant, so pass 2 does not run | items 1–2: **pass 2 runs on ledger runs**. Its invariant is new work (in 4.3) |
| no-repeat, passes bound: `loopStep_no_repeat_nl`, `reached_passes_le` | `TB/S8.lean`, `TB/Fuel.lean` | TB-S8's termination on the class | items 1–2: the no-repeat lemma restated for ledger runs |
| the trace lemma, `chainTrans_of_expFree` | `NL/AlgDeriv.lean`, `NL/ChainLog.lean` (102 + 164) | `InTransClass` for exp-free inputs | non-vacuity (4.6) |
| `freeE_complete`, C-S9c (`exists_decPt`) | `S2b/PtDyn.lean` | `ledgerFreeB` passes on a free ledger | 4.2: `IndepRun ⇒ LedgerFree`, so `freeE` passes without re-proving F1 off `sfIn` |
| `rischK₀E_total`, `fromBuilder_decided`, C-S7, `hyp_real` | `S2b/Total.lean`, `CompleteOn.lean`, `HypReal.lean` | every regular tower decided; soundness for any certificate; `Hyp` at real values for `viaP`/`ranAbs` | 4.5 |
| `noLedgerGo`/`noLedgerB`, `noLedgerB_spec`, `noLedgerB_of_run` | `TB/Builder.lean`, `NL/Complete.lean` | the run check's pattern | 4.2: `noWitB` (no witness generator in pass 1) on the same pattern |

**Not reusable as is:** ADR 0006/0018's `StructureK` needs `ConstCoords`, which `FQ k` lacks
(§4). The builder's `spanQS` route stays the decision procedure.

### 11.6 Statements step 4 would add or change (to be drafted at 4.1; names provisional)

- **S4-D1** `IndepRun` (above).
- **S4-D2** `NoWitRun`, with its check `noWitB`: every reached pass-1 state has no `genW`
  annotation. This is `NoLedgerRun` without the empty-ledger half.
- **S4-D3** `InTransClassI e₀ := ∃ κ r, RealK κ ∧ Defined ∧ ChainTrans ∧ IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r`.
  It depends on `rep`, as `S2bInW` does.
- **S4-S0** `indepRun_iff`: `IndepRun ↔` the actual values of the ledger's symbols are
  `AlgebraicIndependent` over `κ(FQ k)`.
- **S4-S1** conservativity:
  - `NoLedgerRun → IndepRun` at every `κ` (the empty ledger constrains nothing);
  - so `InTransClass ∧ NoLedgerRun → InTransClassI ∧ NoWitRun`.
- **S4-S2** TB-S8, TB-S12 and `TowerBuilderFQ.complete` with the class
  `(InTransClass ∧ (sfIn ∨ NoLedgerRun)) ∨ (InTransClassI ∧ NoWitRun)`.
  - The interface field becomes FQ-specific in its hypothesis, as it already is through
    `NoLedgerRun`.
- **S4-S3** `RefuseC.Meaning .rootOverLog` gains the premise `sfIn ∨ NoLedgerRun ∨ IndepRun` at the
  quantified `κ`.
  - That is strictly weaker than today's text only off `sfIn` and `NoLedgerRun`, where today's
    guard refuses anyway.
  - `buildCT`'s guard is removed.
  - `RefuseC.Meaning` takes the run configuration (`rep`, `k`) as an argument; that is a
    signed-text change.
- **S4-S4** `IndepRun → LedgerFree` on `NoWitRun` runs, through C-S9c and `freeE_complete`.
- **S4-S5** C-S2 on `S2bInW₂ rep := S2bInW rep ∨ (InTransClassI ∧ NoWitRun)`, and its `repCanon`
  corollary.
- **S4-S6** `hyp_real` extended: on `InTransClassI ∧ NoWitRun`, at a `κ` with `IndepRun` (and the
  certificate's ledger equal to pass 1's, to be checked at 4.0), a `ranGen` answer's `Hyp` holds.
  This is the theorem that says `notElementary` is conditional **exactly** on independence.
- **Pins and mutants** (trust base) in `Test/Adr55Statements.lean`, `Test/S2bStatements.lean` and
  their scripts. Mutants:
  - `IndepRun` without the ledger clause;
  - with `κ'` not extending `κ`;
  - `noWitB` accepting a witness;
  - the meaning without the premise;
  - the guard kept.
- **Guards:** I6 and I7 as permanent tests of why the premise is needed. I7's refusal moves from
  `outOfScope` to `rootOverLog` once the guard is gone, which is a scope classification, not a
  rule 14 flip.

### 11.7 Staged order, smallest step first

| stage | what | signed text | raw new lines |
|---|---|---|---|
| 4.0 | **Measure, no proofs.** `noWitB` on the 900 (compiled, no lock). A build with the guard removed, on I7, I8 and the 799, recording which refusals appear. Whether pass 2 changes the ledger on ledger runs (S4-S6's side condition) | none | runs only |
| 4.1 | **Statement texts** S4-D1–D3, S4-S0–S6 in a draft file, with pins, mutants and the pre-sign-off checklist (non-vacuity, degenerate rows: `J = 0`, a symbol with no entry, `κ c₀` equal to a ledger value as in I6). Stop for sign-off | the ones listed in §11.6 | 300–600 |
| 4.2 | **The small lemmas:** `noWitB_spec` and its converse; S4-S1 (conservativity); S4-S0 (`AlgebraicIndependent`); S4-S4 (`IndepRun ⇒ LedgerFree`). Risk: a relation `Π bᵢ^{2mᵢ} = 1` gives `Σ 2mᵢ·log bᵢ ∈ 2πiℤ`; that `cS`'s `Lg` on `P` rules out the non-zero multiples needs checking. Fallback: freeness from the builder's per-entry decisions, as on `sfIn` | — | 500–1,100 |
| 4.3 | **The walk with ledgers:** the realization invariant under `κ'`; the ledger-creating branches; pass 2; L5 and (Sat) through `SatG` with `ψ` from `κ'`; no-repeat; TB-S8 on the class (S4-S2) | — | 1,800–4,000 |
| 4.4 | **`rootOverLog` under `IndepRun`**, guard removed (S4-S3): the contrapositive of 4.3's L5 | — | 300–800 |
| 4.5 | **C-S2 on `S2bInW₂`** (S4-S5) and S4-S6 | — | 400–1,000 |
| 4.6 | *(optional)* **non-vacuity with a non-empty ledger:** a `k = 1` input whose ledger entry is `log c₀`, at a real `κ c₀` where `κ c₀` and `log κ c₀` are algebraically independent. This needs a countability argument: `t ↦ P(t, log t)` is a non-zero analytic function for each non-zero `P ∈ ℚ[X, Y]`, so its zeros are countable, and countably many `P` cannot cover an interval. The `k = 0` cases need Hermite–Lindemann, which Mathlib lacks | — | 400–900 |

- **Total, 4.1–4.5:** 3,300–7,500 raw lines. With 4.0's scripts and the pins, 3,700–8,400.
  With 4.6, 4,100–9,300. These are before the ~2× composition factor, and they are guesses from
  the surface in §11.5, to be widened at 4.1.
- **Why 4.3 is the bulk.**
  - Step 2's walk files are about 2,500 lines keyed to the empty ledger.
  - The model half (about 1,300 lines: purity, L5, (Sat)) carries over through `SatG`'s `ψ`.
  - Pass 2 is new.
- **Proposed checkpoint and triggers.**
  - A checkpoint after 4.2, and at 2,500 new lines in 4.3.
  - A trigger at 8,000 for 4.1–4.5.
  - Stop if 4.0 shows a refusal other than `rootOverLog` once the guard is off, or if pass 2
    changes the ledger in a way S4-S6 cannot state.
  - Any `integral` ↔ `notElementary` flip (rule 14).
- **After step 4:** the `notFree` ADR as in §11.4 (A): N1, then N2–N4. Roadmap item 5 (narrowing
  `IndepRun` to run-computed non-vanishing, as I8 shows is possible) stays last.

### 11.8 Decisions for the lead

1. **Combination:** (A) partial (recommended), (B) one ADR, or (C) as §9.8 lists it (§11.4).
2. **The form of the independence hypothesis:** the field hom `κ'` on `FQ (k + J)` (S4-D1,
   recommended; C-D4's form), with the `AlgebraicIndependent` equivalence pinned as S4-S0.
3. **The `rootOverLog` guard:** lift it with the conditional meaning (S4-S3, recommended; 300–800),
   or keep it. Keeping it costs nothing in completeness, since under `IndepRun` and `ChainTrans` the
   guard never fires, but the refusal on I7-type inputs then claims nothing.
4. **Non-vacuity:** prove 4.6, or accept checklist item 10 as non-vacuity on empty-ledger runs
   (S4-S1 with step 3's `log(log x)`) plus a recorded mathematical fact for the ledger case:
   Hermite–Lindemann for I1, not formalized.
5. **Start 4.0 now?** It is runs only, outside the gate lock.

**Scratch:** `~/scratch/adr63/step4/`; the probe driver and its output are copied to `notes/decisions/0063-draft/step4/` (`P36.lean`, `probe36.out`). The probe driver was built in
`~/scratch/fqperf/bench5`, synced to step 3's code.

### 11.9 The lead's decisions (2026-12-11), verbatim

> Step 4 decisions: (1) option A. (2) IndepRun in κ′ form internally, but
> the headline hypotheses stated with Mathlib's AlgebraicIndependent
> (ledger values over κ(FQ k)), with the pinned equivalence lemma. (3)
> Lift the rootOverLog guard. (4) No 4.6: non-vacuity via the
> empty-ledger instance; record Hermite–Lindemann as known but
> unformalized, and add it to notes/mathlib-feedback.md (missing
> theory). (5) Start 4.0 now; at 4.1, re-estimate 4.3 with the
> statements fixed and stop for sign-off.

**What follows from them.**
- **(1)** Step 4 is items 1 and 2. Item 3 (witness generators with the global constant choice)
  moves to the `notFree` ADR, as its stage N4, with N2's shared witness realization.
- **(2)** The headline hypotheses (TB-S8's class, `RefuseC.Meaning .rootOverLog`, C-S2's scope and
  S4-S6) read "the values of pass 1's ledger symbols are `AlgebraicIndependent` over `κ(FQ k)`".
  The proofs use `IndepRun` (the `κ′` form), through the pinned equivalence S4-S0.
- **(4) Hermite–Lindemann, known but unformalized.** `e^α` is transcendental for non-zero algebraic
  `α`, so `log 2`, `log 3` and `e` are transcendental. So the hypothesis holds for I1, I2 and I3
  (§11.3), but it is not provable in Lean on the pinned Mathlib. Recorded in
  `notes/mathlib-feedback.md` §2.12. Non-vacuity (checklist item 10) uses the empty-ledger instance:
  S4-S1 with step 3's `log(log x)`.

### 11.10 Stage 4.0: measurement (2026-12-11; no proofs)

**Setup.**
- Driver `~/scratch/fqperf/bench5/Scripts/P37.lean`: step 0's 900 entries plus the 11 probes of
  P36, built on step 3's code.
- Runner `~/scratch/adr63/step4/m40/run.py`, copied to `0063-draft/step4/run40.py`. Each entry
  runs alone under `heavy_run.sh --light timeout 300 capped.sh 8192`, four at a time, with no gate
  lock. Results are in `m40/results.jsonl`.
- Per entry, the driver records:
  - **the unguarded result:** `loopA` directly, i.e. the refusal before `buildCT`'s guard, or
    pass 1's `go` state with its ledger length, whether pass 2 runs (`ev ≠ []`) and any `genW`;
  - the built certificate's ledger, compared with pass 1's last ledger (equal, or a prefix);
  - `noWitB` (S4-D2c).

**Results (911 rows).**

| outcome | rows |
|---|---|
| pass 1 `go`, ledger ≥ 1, pass 2 runs, certificate ledger = pass 1's, `noWitB` true | 793 (one without `noWitB`: timed out in that phase) |
| pass 1 `go`, ledger ≥ 1, pass 2 does not run, ledger equal, `noWitB` true | 4 |
| pass 1 `go`, ledger ≥ 1, pass 2 runs, **certificate ledger ≠ pass 1's** (not a prefix either) | 6 (two without `noWitB`) |
| pass 1 `go`, ledger 0 | 98 (the 96 W1 entries, `exp(eˣ + c₀)` and W1-probe `exp(½·log x + eˣ)`) |
| **unguarded refusal** | 4, all `rootOverLog`: I7, I8 (the guard's cases), W2 `exp(½·log(log x))` (empty ledger: already claimed), W3 (`sfIn`) |
| timeout at 300 s before pass 1 ends | 5 (the same 5 as step 0, `R-3.2.2-368/369`, `R-3.5-15/40/66`) |

**Findings.**
1. **No witness generator in pass 1 anywhere** among the 900 (`noWitB` true on all 902 rows where
   it finished; no `genW` in any `go` state). So `NoWitRun` loses nothing on the corpus.
2. **Lifting the guard changes no corpus answer.**
   - Without the guard, no corpus entry refuses at all; the only refusals are the probes.
   - With S4-D7 (the guard keyed on `noWitB`), I7 and I8 become `rootOverLog` with S4-D6's
     conditional meaning, instead of `outOfScope "symbol in pass 1"`. That is a scope
     classification, not a rule 14 flip.
3. **Pass 2 changes the ledger on 6 entries**: `R-3.1.2-292`, `R-3.2.2-320/321`, `R-3.4-135/788`,
   `R-3.5-110`.
   - In all 6 the certificate has a descent, so it is pass 2's (`buildCT` picks pass 2's
     certificate only when it has a descent). Its ledger has the same length as pass 1's, with
     different entries.
   - A certificate without a descent is pass 1's (`c1` or `c1'`), with pass 1's ledger.
   - So S4-S4 is stated as "no descent ⇒ the ledger is a reached pass-1 ledger", and S4-S5 assumes
     no descent. A descent answers `ranAbs`, whose hypothesis reads the certificate's own ledger
     (`LedgerValues`) and needs no `κ′` and no freeness.
   - This also settles S4-S6's side condition: a `ranGen` certificate is pass 1's.
4. **Stop triggers did not fire.** No refusal other than `rootOverLog` appears with the guard off,
   and the pass-2 ledger difference is confined to descent certificates, which S4-S4 can state.

### 11.11 Stage 4.1: the statement texts (draft, for sign-off; no proofs)

**Draft file:** `notes/decisions/0063-draft/Step4Draft.lean`.
- It type-checks against step 3's build (`lake env lean -DautoImplicit=false`, in
  `~/scratch/wt-adr63s3`). The only output is 12 `sorry` warnings, one per unproved statement.
- Two sanity lemmas are proved in it (below).

**Definitions.**

| id | name | what | where it goes in the build |
|---|---|---|---|
| S4-D1 | `IndepRun cf e₀ κ r` | the internal form: `∃ κ' : K →+* ℂ` extending `κ`, with every reached pass-1 ledger `LedgerConsistent` in `cS r` | `TB/Interface.lean`, section NoLedger |
| S4-D1h | `LedgerIndep cf e₀ κ r` | **the headlines' form** (decision 2): `∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (s on usedSyms) ∧ ∀ κ'` extending `κ` with `κ' σᵢ = sᵢ` on the used symbols, every reached pass-1 ledger is consistent | the same |
| — | `usedSyms cf e₀` | the indices of the entries of every reached pass-1 ledger | the same |
| S4-D2 | `NoWitRun cf e₀` | every reached pass-1 state has no `genW` | the same |
| S4-D2c | `noWitGo`, `noWitB` | the run check: `noLedgerGo` without the empty-ledger test | `TB/Builder.lean` |
| S4-D4 | `InTransClassI rep e₀` | `∃ κ r, RealK κ ∧ Defined ∧ ChainTrans ∧ LedgerIndep … κ r` (one `κ`, `r` for all four) | `TB/Interface.lean` |
| S4-D5 | `S2bInW₂ rep e₀` (C-D14″) | `S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun …)` | `S2b/IntegrateE.lean` |
| S4-D6 | `RefuseC.Meaning` (TB-D8 v6) | takes the run configuration; `rootOverLog` gets the premise `sfIn ∨ NoLedgerRun ∨ (NoWitRun ∧ LedgerIndep … κ r)` at the quantified `κ`, `r` | in place |
| S4-D7 | `buildCT`'s guard | keyed on `noWitB` instead of `noLedgerB`; reason `"witness generator in pass 1"`. The ledger half is lifted (decision 3); a witness generator (the `notFree` ADR's N4) still answers `outOfScope`. The second clause is unchanged | in place |

**Statements.**

| id | name | statement | kind |
|---|---|---|---|
| S4-S0 | `ledgerIndep_iff` | `LedgerIndep ↔ IndepRun` over `FQ` (pinned; decision 2) | new |
| S4-S1a | `noWitRun_of_noLedgerRun` | `NoLedgerRun → NoWitRun` | new (conservativity) |
| S4-S1b | `ledgerIndep_of_noLedgerRun` | `NoLedgerRun → LedgerIndep` at every `κ`, `r`. **Non-vacuity** with step 3's `log(log x)` (decision 4) | new |
| S4-S1c | `S2bInW₂_of_S2bInW` | the scope contains step 3's | new (proved: `.inl`) |
| S4-S2 | `buildFQ_complete` (TB-S8) and the field `TowerBuilderFQ.complete` | the third disjunct `NoWitRun ∧ LedgerIndep … κ r` | amended in place |
| S4-S2b | `fuelOf_sufficient` (TB-S12) | the hypothesis `sfIn ∨ NoWitRun`. Risk: if no-repeat on ledger runs needs independence, it takes `κ`, `r` and `LedgerIndep` as S4-S2 does | amended in place |
| S4-S3 | `buildFQ_refused_meaning` and the field `refused_meaning` | `why.Meaning (cfFQ rep k (nEL e₀)) e₀` (S4-D6) | amended in place |
| S4-S4 | `buildFQ_noWit_cert` | `NoWitRun`: `c.hasW = false`, and with no descent `c.ledger` is a reached pass-1 ledger (§11.10, finding 3) | new |
| S4-S5 | `ledgerFree_of_indep` | `NoWitRun ∧ LedgerIndep` at a real `κ` where `e₀` is defined, no descent ⇒ `LedgerFree` | new |
| S4-S6 | `hyp_real_indep` | on `NoWitRun` at a real `κ` where `e₀` is defined and `LedgerIndep` holds, every answer except `ranRel` has its `Hyp`, `ranGen` included: independence is exactly what a `ranGen` answer needs | new (C-S1 extended) |
| S4-S7 | `noWitB_spec` | `noWitB = true → NoWitRun` | new |
| S4-S8 | `integrateE_completeOn` (C-S2), `…_repCanon` (A2-S8) | `ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep)` | amended in place |

**Proved sanity lemmas (checklist item 2, degenerate rows).**
- `not_indep_of_mem_base`: a used symbol whose value lies in `κ(FQ k)` makes the independence
  false. This is I6 at `κ c₀ = log 2`, so nothing is claimed there.
- `indep_empty`: with no symbol used (`J = 0`), the condition holds.

**Pre-sign-off checklist (statement stage).**
1. **Rule 9c.** Every new input is problem data computed by the run (pass 1's reached ledgers,
   `usedSyms`, `noWitB`) or a hypothesis about actual values (`s`, `κ′`). No certificate field
   becomes trusted, and the guard reads only the run.
2. **Degenerate settings.**
   - `J = 0`: `indep_empty`, proved.
   - A value in the base field: `not_indep_of_mem_base`, proved.
   - A symbol with no entry: unconstrained by definition (`usedSyms`).
   - A zero ledger argument: excluded by the builder's entry invariants (`LedgerDefined`'s
     `κ c₀ ≠ 0` and `b ≠ 0`; ADR 0051 C-S6 for `log 1`).
   - The zero derivation and characteristic `p` do not arise (`cS r`, `ℂ`).
3. **Honest-input controls.** For the `rootOverLog` refusal with its premise, `W2`
   (`exp(½·log(log x))`, empty ledger) is refused `rootOverLog`, correctly (`√(log x)`). A ledger
   input in the class must not reach the refusal: I1–I4 build.
4. **No unstated signatures.** Every statement is in the draft.
5. **Path coverage.** On the class, pass 1 ends `go` (S4-S2), the certificate is witness-free
   (S4-S4), and then there are two cases:
   - a descent: `ranAbs`;
   - no descent: the ledger is free (S4-S5), so `freeE` passes and the answer is `ranGen`, decided
     by `rischK₀E_total`.

   End-to-end examples: I1 (`abs notElementary`) and I2–I4, I6 (`gen …`).
6. **Stand-ins:** none.
7. **Failure sites.**
   - "pass 1 refuses `rootOverLog`": S4-S2 (L5 under `κ′`).
   - "fuel runs out": S4-S2b.
   - "a witness generator": `NoWitRun`, S4-S4.
   - "the ledger is not free": S4-S5.
   - "pass 2 changes the ledger": S4-S4's descent case.
   - "no `κ′` exists": the hypothesis; `not_indep_of_mem_base` shows it can fail.
8. **Mutants** (for the pins at 4.2, from `scripts/mutate_common.py`):
   - `LedgerIndep` without its consistency clause;
   - `AlgebraicIndependent` over `⊥` instead of `κ.fieldRange`;
   - `IndepRun` with `κ′` not extending `κ`;
   - `noWitGo` true at fuel 0;
   - `noWitGo` accepting a `genW`;
   - the guard keyed back on `noLedgerB`;
   - the guard dropped;
   - S4-D6's premise dropped;
   - S4-S4 without `c.descent = none`.
9. **Reach** (measured through the compiled entry points, §11.2, §11.10):
   - the class adds the 799 ledger runs, all of which build a certificate;
   - at step 0, `integrateE` answered on all of them except those among step 0's 35
     after-certificate timeouts (`R-2.2`–`R-3.5` symbolic-power families, the closed FQ track);
   - the 5 entries that time out before pass 1 ends have no measured class.
10. **Non-vacuity:** S4-S1b with step 3's `log(log x)` (decision 4). For non-empty ledgers,
    Hermite–Lindemann is known but unformalized (§11.9).
11. **Conservativity:** S4-S1a–c. The guard change affects only I7- and I8-type inputs, none in
    the corpus (§11.10, finding 2).

**4.3 re-estimated with the statements fixed** (decision 5):

| piece | raw lines |
|---|---|
| the realization invariant under `κ′` (step 2's `RX` family, about 800 lines, generalized from "lift of `K₀`" to "`κ′`-image of `K`") | 900–1,600 |
| the ledger-creating branches: the exp's dropped constant, the log constant, `rwL` with symbols; exact by `LedgerConsistent` and `Lgc_E`/`Ec_injOn` | 400–900 |
| `SIn`/`SInStep`/`SplitKeep` re-instantiated with `K₀ := FQ (k + J)` | 200–500 |
| L5 and purity through `SatG` with `ψ` from `κ′` (`QP.desc` trivial) | 100–300 |
| the exit and restarts: step 2 used "no tower scale, no log combination, no shift on pass 1's choices" (`reached_shift`, `reached_scale_nl`); ledger runs can restart with a scale (not measured; `sfIn`'s `Real3` handles it) | 300–1,000 |
| pass 2 only for S4-S4 (the descent case); completeness needs only pass 1 and `pickC` | 200–500 |
| no-repeat on ledger runs (TB-S12) | 200–600 |
| the assembly: S4-S2, S4-S3 | 200–400 |
| **4.3 total** | **2,500–5,800** (was 1,800–4,000) |

- **The rise** comes from writing out the restarts-with-scale case and the ledger branches
  separately. Step 2 could exclude both: its runs never restart with a scale, and its pass 1 adds
  no ledger entry.
- **Revised totals:**

| stage | raw lines |
|---|---|
| 4.1 | 300–600 (this draft, the pins and mutants at 4.2's start) |
| 4.2 | 600–1,300 (with S4-S0's extension to unused symbols, by countability) |
| 4.3 | 2,500–5,800 |
| 4.4 | 300–800 |
| 4.5 | 400–1,000 |
| **total** | **4,100–9,500** raw lines, before the ~2× factor (no 4.6) |

- **Proposed checkpoint and triggers:**
  - a checkpoint after 4.2 and at 3,000 new lines in 4.3;
  - a trigger at 9,500 for 4.1–4.5;
  - the trust-base changes (pins, scripts) go to you before 4.2's gate.

**For sign-off:**
- S4-D1–D7;
- S4-S0–S8 as drafted;
- the re-estimate and triggers above.

### 11.12 Stage 4.2: done on `adr63-step4`, not merged (2026-12-11)

**What is proved** (branch `adr63-step4`, `f5e93357`..`fa30819f`; no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound`):
- the definitions S4-D1 `IndepRun`, S4-D1h `LedgerIndep` (with `usedSyms`), S4-D2 `NoWitRun`, S4-D2c
  `noWitGo`/`noWitB`, S4-D4 `InTransClassI`, S4-D5 `S2bInW₂`; `LedgerE.idx` moved to `Check.lean`;
- S4-S7 (`noWitB_spec`) and its converse over `FQ` (`noWitB_of_run`);
- S4-S1a (`noWitRun_of_noLedgerRun`), S4-S1b (`ledgerIndep_of_noLedgerRun`, the non-vacuity
  instance), S4-S1c (`S2bInW₂_of_S2bInW`);
- S4-S0, the direction the headlines use (`indepRun_of_ledgerIndep`): `κ′` exists by
  `fvar_algIndep`, a transcendence basis extending the used symbols' values, and countability
  (`tb_diff_infinite`) for the unused symbols;
- pass 1's ledger indices lie below `J` (`usedSyms_lt`);
- S4-S4's no-descent half (`buildFQ_noWit_cert_nodesc`).

**Moved to 4.3** (each needs a walk invariant):
- S4-S5: the log half through `LogRelOK` carried along split branches; the exponent half through a
  symbol-order invariant and the value argument (independence alone does not give the log half:
  the `2πi·n` case);
- S4-S0's converse (pass 1's ledgers involve only used symbols);
- S4-S4's descent half (pass 2 pushes no witness generator).
Estimated addition: 800–2,050 raw lines, so 4.3 becomes 3,300–7,850 and 4.1–4.5 about
5,000–10,700. **The 9,500 trigger can fire inside 4.3.**

**Sizes:** 683 lines in `Risch/` (`IndepExt` 217, `NoWit` 151, `Idx` 147, `NoWitCert` 80, the
rest in existing files); 294 in `Test/` and `scripts/`.

**Trust base, for the lead's sign-off before the gate** (`fa30819f`): pins in
`Test/Adr55Statements.lean` and `Test/S2bStatements.lean`, 21 + 7 new mutants, 3 new text
perturbations, the `STEP4` frozen texts, one existing mutant's pattern lengthened.
`test_adr55_statements.py`: 119 perturbed copies and 18 texts rejected, exit 0.
`test_s2b_statements.py`: 167 negative controls, exit 0. Preflight passed. The guard and
`Meaning` mutants wait for S4-D6/D7 (4.4).

**Measurement: the 2,462 `sfIn` entries through the headline's `runE`** (P38,
`~/scratch/adr63/step4/nf/`; 300 s, 8 GB per entry; correctness run, no lock):

| answer | entries |
|---|---|
| `abs notElementary` | 772 |
| `abs integral` | 485 |
| `viaP notElementary` | 459 |
| `viaP integral` | 425 |
| `gen integral` | 103 |
| `gen notElementary` | 101 |
| timeout (300 s; R and S families; 103 of them had a certificate) | 113 |
| `refused notFree` | 3 |
| `refused builder rootOverLog` | 1 |

No answer disagrees with an expected one. Certificates: 2,451 built (`hasW=false` on all; 2,231 with
a descent), 3 with a non-free ledger, 1 builder refusal. No witness certificate occurs.

**Comparison with the `notFree` ADR (§11.4, option A, stages N1–N4).**
- **Corpus reach: 3 entries** turn from refusals into answers, all through N1 (the relation route):
  `C-TD_eS` (`e^{½·log 2}·e^{x²}`, notElementary), `C-TD_eZ` and `C-TD_e4` (integrands equal to 0,
  through `σ² = 2` and `σ³ = 4`). The 900 entries outside `sfIn`: 0 (step 0). `C-exp_half_logx`
  (`√x`) is algebraic and outside both ADRs.
- **What else it covers:** constant radicals in general (`√2·e^{x²}`, `x + e^{½·log 2}`), logs with
  fractional coefficients in exp arguments, the witness probes W6/W7, CE2, and S2b-W's
  `ranAbsW`/`ranGenW` answers (today the signed refusal `runCert_hasW`; no corpus entry reaches
  them).
- **Size, given step 4:**
  - N1: 950–2,100 (the W spike's half, less the descent already proved);
  - N2+N3: 1,300–3,200, less about 200–400 reused from step 4 (`exists_ext`, `FQ_ringHom_ext`,
    `fvar_algIndep`, `IndepRun`);
  - N4: 600–1,500, after 4.3's walk invariants;
  - total 2,000–4,900 without N4, 2,600–6,400 with it.
- **Against 4.3:** 4.3 (3,300–7,850) is what turns step 4's 799 ledger entries into answers;
  the `notFree` ADR turns 3.

### 11.13 The lead's decisions at the 4.2 checkpoint (2026-12-11), verbatim

> Trust-base changes in fa30819f signed off; gate and merge 4.2. Then
> 4.3, before the notFree ADR (its last stage needs 4.3's walk
> invariants, and 4.3 covers the 799 entries). Step 4 trigger raised to
> 11,000; checkpoint at 3,000 new lines in 4.3 as planned. Separately,
> with the next trust-base batch: fix the docs-only merge script so its
> commit message isn't hard-coded.

**The reason for the order** (the lead, 2026-12-11), verbatim:

> For the ADR record of the 4.3-vs-notFree choice: the reason is
> mathematical scope and dependency, not corpus counts. Step 4 completes
> the pure transcendental class (conditional on independence of the
> ledger constants); the notFree ADR mainly concerns algebraic constants,
> at the edge of the mixed algebraic–transcendental work; and its last
> stage needs 4.3's walk invariants. Corpus figures are a measure of the
> theorem's reach over existing behaviour, not the reason for the order.

So §11.12's corpus counts (799 against 3) measure each theorem's reach over existing behaviour;
they are not the reason for the order.

### 11.14 Stage 4.3 checkpoint (2026-12-11; branch `adr63-step43`, not merged)

**Proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`; full `lake build`
green):
- **The realization on a realized ledger** (`NL/RXL.lean`): `RX` taken over `K` (`φ = id`, `κ''`
  reading the symbols); `LReal` (every entry `E(κ''a) = κ''b`) and `LReal.comb`; the visits that read
  the ledger (`RX.visit_genEq`, `RX.act_rwEq`, `RX.act_rwLq`) and `RX.visitL`.
- **Step 2's walk generalized**: its walk files (`RXStep`, `WalkN`, `ExitN`, `RootN`, `SInStep`,
  `L5N`'s `l5_nl`) take the builder's base field and input apart from the invariant's (proofs
  unchanged). `NL/WalkL.lean`: `walk_allL`, `bpass_nrL`, `reached_scaleL`, `loopA_ne_rootL`.
- **The class over `FQ`** (`NL/CompleteL.lean`): pass 1's log entries are exact (`NL/Ab.lean`), so
  consistency is realization; definedness and the chain transfer to `e₀.mapC ι`
  (`chainTrans_mapC`). On `NoWitRun` with `IndepRun`: `loopA_ne_root_indep`, `loopA_no_repeat_indep`.
- **S4-S2 and S4-S2b, as signed** (`TB/S8L.lean`): `buildFQ_complete` and the field
  `TowerBuilderFQ.complete` with the third disjunct; `fuelOf_sufficient` on `sfIn ∨ NoWitRun`.
- **The symbol order** (`NL/Ord.lean`, `OrdStep.lean`, `OrdPass.lean`): every pass-1 state without a
  witness generator lies over `SymF cf ℓ`, the subfield of `ι(K₀)` and the first `ℓ = L.length`
  symbols, and entry `i`'s data lie in `SymF cf i` (`bpass_OI`).
- **S4-S5, as signed** (`NL/FreeFQ.lean`, `NL/FreeL.lean`): `ledgerFree_of_indep`, by `rel_zero`
  (an integer relation among a realized ledger's exponents in symbol order is trivial: by its last
  nonzero entry) and `ledgerFree_of_ord`.

**Findings.**
1. **S4-S2b's recorded risk does not arise.** `fuelOf_sufficient`'s proof never used the class.
2. **S4-S2 needs no guard change.** On the class, pass 1 never refuses `rootOverLog`, so the guard
   `"symbol in pass 1"` never fires. The guard (S4-D7) and the refusal meaning (S4-D6, S4-S3) matter
   only for 4.4's `rootOverLog` claim on ledger runs.
3. **Shifts are zero in pass 1** (`reached_shift`), so the generator invariant needed no shift
   generalization; the ledger enters only through dropped constants and ledger vectors.
4. **S4-S5 needs less than signed.** Its hypotheses `RealK κ` and `Defined` are unused, and it uses
   only `IndepRun` (through S4-S0's `→`). The log half needs no `LogRelOK`: consistency puts every
   `κ''σᵢ` in `A`, where `E` is injective (`Lg ∘ E = id`), so §11.7's `2πi·n` risk does not arise in
   `cS r`.

**Sizes:** about 2,180 raw lines in `Risch/` for 4.3 so far; 97 in `Test/` and `scripts/`.

**Trust base, for sign-off before the gate:** the pins of S4-S2 (`buildFQ_complete`, the field),
S4-S2b and S4-S5 in `Test/Adr55Statements.lean`; `STEP4` frozen texts; 10 new mutants; 9 mutant
patterns moved to the amended texts.

**Decisions for the lead.**
- **D1, pass 2 (S4-S4's descent half).** When pass 1 records new log constants, pass 2 runs with
  shifts, and its certificate is taken when it has a descent; `runCert` refuses every witness
  certificate (`runCert_hasW`), with or without a descent. Pass 2's tower is pass 1's under the shift
  automorphism `t ↦ t − h`, which is not a coefficient map, so the base-change lemmas do not apply.
  - **(a, recommended)** Amend `buildCT` (TB-D5; a definition, for sign-off): take pass 2's
    certificate only when it has no witness generator, else pass 1's. Conservative: P38 found no
    witness certificate among the 2,451 built, so no corpus answer changes. S4-S4 then holds for
    pass-2 certificates by the guard. About 100–200 lines with pins and mutants.
  - **(b)** Prove that pass 2 pushes a witness generator only where pass 1 does: `decompLv`,
    `splitIn` and `spanQS` equivariant under `t ↦ t − h`. About 1,000–2,500 lines (the re-basing
    analogue, `CrossPass*`, is about 2,400).
- **D2, S4-S0's converse (`IndepRun → LedgerIndep`).** The headlines use only `→` (proved at 4.2).
  The symbol order is proved for witness-free passes only, and `ledgerIndep_iff` as signed has no
  `NoWitRun`.
  - **(a)** Extend the order invariant to witness pushes (`decompLv_lifts`, `splitIn_lifts` exist),
    then the converse: about 450 lines.
  - **(b, recommended)** Restate the converse under `NoWitRun` (the class has it): about 250 lines.
  - **(c)** Pin only `→`.

**Revised estimate:** D1 (a) 100–200; D2 (b) 250–400; 4.4 300–800; 4.5 400–1,000. Step 4 in all
(4.1–4.5) about 5,000–6,500 raw lines, under the 11,000 trigger.

### 11.15 The lead's decisions at the 4.3 checkpoint (2026-12-11), verbatim

> D1(a) signed off: buildCT takes pass 2's certificate only when it
> carries no witness generator, else pass 1's; pins and a mutant. D2(b)
> signed off: ledgerIndep_iff's converse restated under NoWitRun; update
> its signed text and pin. Pins in 47440490 signed off. Then gate 4.3,
> then 4.4 and 4.5.

### 11.16 Stages 4.4 and 4.5: two statement questions (2026-12-11)

**D1(a) and D2(b) done** (branch `adr63-step43`, in its gate):
- `buildCT` takes pass 2's certificate only when it carries no witness generator; S4-S4 in full
  (`buildFQ_noWit_cert`).
- S4-S0 restated under `NoWitRun` (`ledgerIndep_iff`, with `ledgerIndep_of_indepRun`).
- Pins and mutants: `test_adr55_statements.py` 132 copies and 18 texts rejected, exit 0;
  `test_s2b_statements.py` 170 negative controls, exit 0.

**E1 (4.4): S4-D6 reaches C-D7 and C-D8.** S4-D6 makes `RefuseC.Meaning` take the run's
configuration. S2b's `RefuseE.Meaning` (C-D7) reads a builder refusal as `w.Meaning e₀`, and has no
`rep`. Once the guard (S4-D7) lets `rootOverLog` through on ledger runs, the old unconditional
meaning cannot be proved there. So C-D7 gains `rep` (`.builder w => w.Meaning (cfFQ rep k (nEL e₀)) e₀`),
and `ExpCompleteOn`'s field (C-D8) reads `why.Meaning rep S e₀`, with `ExpCompleteOn`'s existing
implicit `rep`. Nothing else changes. These are signed definition texts, so they wait for sign-off.

**E2 (4.5): S4-S6 as signed quantifies over every `P`, `rel`, `zr`, `pp`.** When `freeE` fails on
the builder's certificate (a bad point proposer `pp` can make it fail on a free ledger), the
zero-log hook runs `runCert` on a certificate `c'` from `zr`, which can answer `ranGen c' …` with a
ledger that is not pass 1's. `LedgerIndep` constrains only pass 1's ledgers, so S4-S6 is not
provable as stated. Options:
- **(a, recommended)** State S4-S6 for the headline's run, `runE (towerBuilderFQ k) rep` (S2b's
  `ptDyn`, `zrDyn`, `relDyn`), which is all S4-S8 uses. There, on the class, the ledger is free
  (S4-S5), `freeE` passes, so a `ranGen` answer carries the builder's certificate and its hypothesis
  follows from `IndepRun` with S4-S4 (`CertInA` through `ψ := κ'`; the shifts are 0, `walk_sh`).
- **(b)** Keep the general parameters and add the hypothesis that a `ranGen` answer's certificate
  is the builder's.

### 11.17 Stages 4.4 and 4.5 (2026-12-11; branch `adr63-step44`, not merged)

**The lead's decisions (2026-12-11), verbatim:** "E1 signed off: C-D7 RefuseE.Meaning gains rep and
passes cfFQ rep k (nEL e₀) to the builder's meaning; C-D8's refused_meaning reads why.Meaning rep S
e₀. Update the signed texts and pins, with mutants. E2 option (a) signed off: S4-S6 stated for runE
(towerBuilderFQ k) rep; note in the ADR why the general-proposer version is false. Continue with 4.4
and 4.5."

**4.4 done** (`a81e4292`):
- S4-D6: `RefuseC.Meaning` amended in place; it takes `cf` and moved after `LedgerIndep`.
- E1: C-D7 and C-D8 as signed.
- S4-D7: the guard is keyed on `noWitB` (`outOfScope "witness generator in pass 1"`).
- S4-S3: `buildFQ_refused_meaning`, now in `S8L.lean`.
- One proof change: TB-S8 used to take its `rootOverLog` case from TB-S6's meaning. Under S4-D6
  that would be circular, since S4-S3's `rootOverLog` clause now comes from TB-S8: a refusal is pass
  1's own (`buildFQ_rootOverLog_fail`), and on the class TB-S8 builds. So TB-S8's `rootOverLog`
  cases now use the pass-1 lemmas directly (`loopA_ne_root_sfnl`, `loopA_ne_root_indep`).

**4.5, S4-S8 and S4-S8b done** (`6c0770cf`): C-S2 and A2-S8 are on `S2bInW₂`. On the step-4
disjunct:
- the builder builds (S4-S2);
- the certificate has no witness generator (S4-S4);
- a descent gives `ranAbs`;
- without a descent the ledger is free (S4-S5) and its log arguments are nonzero (`ledgerOK`), so
  `freeE` passes (`freeE_complete`) and `ranGen` is decided.

**E2 corrected: the general-proposer S4-S6 is not known false; (a) was adopted as sufficient for
S4-S8.** §11.16 said that when `freeE` fails, the zero-log hook can answer `ranGen` with a
certificate from `zr`. That was wrong:
- The hook runs only when the builder's ledger has a zero log entry (`zeroLogs`: `log` with
  `b = 1`).
- By S4-S4, a certificate without a descent has a reached pass-1 ledger.
- A consistent reading gives `E(c·sᵢ) = 1` with `c·sᵢ ∈ A`. So `c·sᵢ = 0` (C-S6 `expLog_eq_one`,
  in every exp/log structure), and `sᵢ = 0` since `c ≠ 0` (`ledgerOK`).
- `0 ∈ κ(FQ k)` contradicts `LedgerIndep` (`not_indep_of_mem_base`).

So on the class, a `ranGen` answer carries the builder's certificate whatever `P`, `rel`, `zr` and
`pp` are (`pp` only decides whether `freeE` passes). The general-proposer text is not proved here:
it is not known false, and option (a), the text for `runE (towerBuilderFQ k) rep`, was adopted as
sufficient for S4-S8 (the lead, 2026-12-11).

**E3: `ranGen`'s hypothesis asked for `CertInA`, whose third clause asks every ledger exponent to lie
in the subring `Subring.closure (range ι ∪ σ)`.**
- Pass 1's exp entries lie only in the subfield `SymF` (4.3's `LedOK`).
- Example, measured (probes `~/scratch/adr63/step4/s44/ProbeE.lean`, `ProbeR.lean`, run with `lake
  env lean`): `x·exp(1/log 2)` builds with no descent; its ledger is `[log σ₀ (b = 2), exp σ₁
  (a = 1/σ₀)]`, and `noWitB = true`. `runE (towerBuilderFQ 0) repCanon` answers `ranGen` (`integral`)
  on it, and the answer's ledger has the exp entry with `a = 1/σ₀`.
- `1/σ₀ ∉ ℚ(c)[σ₀, σ₁]`, so `CertInA` is false for that certificate at every `κ`, `κ'`. S4-S6 as
  signed therefore claimed there that `log 2` and `e^{1/log 2}` are dependent over `ℚ(κ c₀)`. That is
  open, and false under Schanuel.
- The input is also `sfIn`, so the gap was not specific to step 4's class.
- The subring is not needed for soundness: TB-S1 `repOfC_sound` uses only the shifts' values in `A`
  and the `genE` clause, and `ranGen`'s `Hyp` already gets the exponents' values in `A` from
  `LedgerConsistent`. (The subring is there for `ranAbs`, TB-S7, whose reading `ψ` exists only on the
  subring: `exists_psi`.)

**The lead's decision (2026-12-11), verbatim:** "E3: option (i) signed off: ranGen's and ranGenW's
hypothesis read the certificate through κ′ instead of CertInA; restate repOfC_sound with the same
proof minus the subring map; then prove S4-S6. Update the signed texts and pins, with a mutant
restoring CertInA. In the ADR, record E2's correction (the general-proposer S4-S6 is not known false;
(a) was adopted as sufficient for S4-S8) and E3 with the x·exp(1/log 2) example. Measure how many
corpus entries have an exp ledger entry outside the subring. Then the pin commit for sign-off as
planned."

**Done** (`a5a2ba7d`):
- TB-D7′ `CertInAκ` (`Interface.lean`): `CertInA`'s two clauses with `ψ` replaced by `κ'`. That is,
  the shifts and the ledger's exponents read by `κ'` lie in `A`, plus the `genE` division clause.
- TB-S1′ `repOfC_sound_κ`: TB-S1 with `CertInAκ`, the same proof minus `ψ`. TB-S1 is unchanged and
  is now its corollary (`certInAκ_of_certInA`). TB's own `ResultC.Holds` is unchanged.
- S2b's `ResultE.Hyp`: `ranGen` and `ranGenW` read `CertInAκ`; `ranGen`'s soundness goes through
  `repOfC_sound_κ`.
- S4-S6 `hyp_real_indep`, as signed for `runE`:
  - with `zrNone`, a `ranGen` answer carries the builder's certificate (`integrateE_genB`);
  - without a descent it is pass 1's (`buildFQ_pass1`), with shifts 0 (`bpass_go_sh`, from
    `bstep_go_sinv`);
  - `IndepRun`'s `κ'` reads the exponents into `A` (`LedgerConsistent`), and `cS_div` gives the
    division clause.

**Measurement: exp ledger entries outside the subring.** Correctness run, no lock. Driver:
`~/scratch/fqperf/bench5/Scripts/P63.lean`, a scratch copy of 4.0's driver, built against bench5's
library. Its pass 1 is the builder's, unchanged since; its certificate choice predates D1(a). Runner:
`~/scratch/adr63/step4/s44/m63/run.py`, the 4.0 set, each entry alone, 300 s and 8 GB, 4 at a time
via `heavy_run.sh --light`. Results in `m63/results.jsonl`.
- Test: an exp entry's exponent is in `ι(K₀)[σ]` exactly when the denominator of its reduced form
  (`repCanon`, coprime) mentions no symbol (`denFreeOfVar` for every `symVar k j`). Applied to pass
  1's last ledger and to the certificate's ledger.
- Controls:
  - `x·exp(1/log 2)`: 1 entry outside, no descent (positive);
  - `x·exp(2·log 3)` and `x·exp(log 2)`: 0 outside (negative).
- Corpus: 900 entries; 891 measured, 9 out of time (`R-3.1.2-324`, `R-3.1.5-322`, `R-3.2.2-320`,
  `-321`, `-368`, `-369`, `R-3.5-15`, `-40`, `-66`). 28 have an exp entry in pass 1's last ledger.
  **None has an exp entry outside the subring**, in pass 1's ledger or in the certificate's.
- Probes I1–I8 and W1–W3: none outside.

So E3 changed no corpus answer's reach. It was a gap in what S4-S6 could claim, shown by the
constructed input `x·exp(1/log 2)`.

**Retroactive effect of E3 (i) on `sfIn` inputs.** C-D4's `ranGen` hypothesis is read on every input,
not only on step 4's class: C-S7, soundness, is stated for every input. So E3 (i) changes the
meaning of `ranGen` answers already given before step 4, including on `sfIn` inputs.
- **Before:** on a `sfIn` input whose certificate has an exp exponent outside `ι(K₀)[σ]`, the old
  `ranGen` hypothesis (`CertInA`) could hold only if a Schanuel-type statement failed. For
  `x·exp(1/log 2)`, which is `sfIn`, it could hold only if `log 2` and `e^{1/log 2}` were dependent
  over `ℚ(κ c₀)`, at real `κ` where the constants are the actual ones. The answer was sound, but its
  claim was conditional on an open, conjecturally false statement, so in effect it claimed nothing
  there.
- **Now:** it reads through `κ'` (`CertInAκ`). The claim holds wherever a consistent `κ'` exists,
  for example under `LedgerIndep` (S4-S6).
- No answer changes, only what an answer claims. Soundness is re-proved for the weaker hypothesis
  (`ansSound_ranGen` through `repOfC_sound_κ`).
- `x·exp(1/log 2)` is `sfIn` but outside `S2bInR` (its exp's argument mentions a log), so C-S2's
  pre-step-4 scope (`S2bInR`) is not shown affected. Whether an `S2bInR` input can have such an
  exponent is not proved either way.
- In the corpus no measured entry has such an exponent (above), so no corpus answer's claim changes.
