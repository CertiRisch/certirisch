# ADR 0063: widening `sfIn`, the tower builder's class (scoping)

**Status:** scoping draft, for the lead's sign-off (2026-12-10). Documents only: no Lean, no
definitions proposed yet.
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
