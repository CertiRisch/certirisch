# ADR 0009: G0-Q, genus-0 radicals by a checked rational parametrization

**Date:** 2026-11-08
**Status:** **draft v1, for the lead's sign-off. Nothing here is signed off.** No library change.
- **The Lean draft:** `~/scratch/adr9/Draft.lean` (Appendix A, verbatim). Statements only: every
  proof is `sorry`, so it stays in scratch (CLAUDE.md rule 2).
- **Its tests:** `~/scratch/adr9/Tests.lean` (Appendix B, verbatim). They are compiled together with
  the draft as `DraftTests.lean`: 27 `#guard`s, all pass.
- **Branch:** `adr9-g0q`, on `main` at `4c1dcb8`.
- **Scoping:** `notes/research/v2-scope.md` (§2, §6, and the lead's decisions in §7).

## Context

v2's first target is G0-Q (the lead's decision 1, 2026-11-08). G0-Q covers integrands in a
**genus-0 radical** `y`, `yⁿ = a(x)` with `a ∈ ℚ(x)`, possibly under an exp/log tower, where the
curve has a **parametrization over ℚ**, so that `ℚ(x, y) = ℚ(t)`. A checked change of variable
`x = X(t)` turns `∫ f dx` into `∫ f·X′(t) dt`, an ordinary v1 problem over `ℚ(t)`.

- Torsion never arises (`v2-scope.md` §2.2).
- Places, divisors, integral bases and number fields are not needed.
- `risch` is used **as a black box**, through its signed-off statements (`risch_sound`,
  `risch_ne_internal`, `risch_unknown_sound`, `risch_ne_unknown_of_logTower`) and the lemma
  `exists_realization`. So this ADR can proceed in parallel with the conjecture K-plan (stop
  trigger T6 covers a change to those texts).

**The lead's decisions this draft implements (2026-11-08, `v2-scope.md` §7):**
- **(2)** Store the transformed tower with a checked parametrization certificate, and prove that
  the original integrand has an elementary integral iff the transformed one does. Algebraic tower
  steps are a stage-2 question.
- **(3)** A refusal answer is acceptable if it is clearly distinct from `unknown` and documented,
  like `invalidTower`.
- **(4)** The substitution lemma stays out unless it adds substantially (counts: "Corpus impact").
- **(5)** Number-field constants stay separate from residue arithmetic. Neither is used here.

## Scope

- **In:**
  - the radical input (D1);
  - the certificate and its checker (D2–D3);
  - the run and the refusal answer (D5);
  - the meaning of answers (D4, D6, D7);
  - the answer-correspondence theorem (G4) and the headlines G1–G10;
  - a Python front end that parametrizes and rewrites corpus entries (S3);
  - the corpus run (S5).
- **Out:**
  - algebraic steps inside `Tower`;
  - radicals above an exp/log step;
  - several radicals (composita);
  - genus ≥ 1;
  - conics with no ℚ-point (number-field constants);
  - the `x`-free substitution lemma (decision 4; an option, below);
  - a Lean producer (the certificate comes with the input; the statements hold for every producer);
  - any change to `risch`.

## Decisions proposed

1. **The problem is stated in a coordinate.** The input fixes the radical (`n`, `a`), a coordinate
   `t = Σ cᵢ(x)·yⁱ` (`coord`), and a v1 tower and integrand **written in `t`**. v1's level-0
   variable `Lvl.x 0` is read as `t`.
   - This is how decision (2)'s "stored transformed tower" is made precise without algebraic steps
     in `Tower`.
   - **Why the coordinate is problem data, not part of the witness (rule 9c).** The integrand's
     meaning in terms of `x, y` depends on which `t` it is written in. If `t` came from the
     witness, two certificates could make the same stored integrand mean different functions of
     `x, y`.
   - With `coord` in the problem, the witness `(X, Y)` is **unique** (G8). So the transformed
     sub-problem `(T, f·X′)` is computed from the problem alone.
   - The front end that writes a user's `f(x, √a)` in `t` is untrusted, exactly as SymPy's tower
     building is for v1. It is documented as such ("What changes for users").
2. **The certificate is the inverse map** `x = X(t)`, `y = Y(t)` (D2). It has **four checks**
   (D3):
   - `1 ≤ n`;
   - `Yⁿ = a(X)`;
   - `coord(X, Y) = t`;
   - `deg X = n`, where `deg X = max(deg num, deg den)` of the reduced fraction.

   No check of `X(coord) = x` modulo `yⁿ − a` is needed. Together these give
   `[ℚ(t) : ℚ(X)] = n = deg(Yⁿ − a)` (Mathlib's `RatFunc.finrank_eq_max_natDegree`), hence
   irreducibility (G1b), the isomorphism `ℚ(x)[y]/(yⁿ − a) ≅ ℚ(t)`, and `x = X(t)`, `y = Y(t)`
   in every realization (G1). Two of the clauses are shown to be load-bearing by forgeries that
   pass every check but one (checklist item 2).
3. **Meaning by a scaled realization.** An original realization (D4) is:
   - a differential field `L` with constants `C`;
   - `x, y ∈ L` with `x′ = 1` and `yⁿ = a(x)`;
   - the problem's levels embedded so that `t ↦ coord(x, y)`;
   - `L`'s derivation equal to `t′` times the tower's (the chain rule).

   With a checked certificate, this is exactly a v1 realization of the stored tower in
   `Scaled L (X′(t))`, which is `L` with the derivation `X′(t)·D`, where `t′ = 1` (G4a).
4. **G4, the answer-correspondence theorem.** It follows from G2: scaling the derivation by a
   nonzero `w` preserves "has an elementary integral" when the integrand is multiplied by `w`.
   Log, exp and algebraic steps, and the constants, are all invariant under scaling.
5. **The run** (`rischG0With prod inp`, D5) takes the producer as a parameter:
   - no certificate → refusal `noCertificate`;
   - a certificate that fails the check → refusal `certificateRejected`;
   - otherwise `answer c hc (risch T (f·X′))`.

   Every statement holds for **every** producer. For the corpus, the front end supplies the
   certificate with the input.
6. **The refusal is a separate constructor of `G0Result`, not a `RischResult`.** It cannot be
   confused with `unknown`: `unknown` is a mathematical claim about cited questions (G3b), while a
   refusal says only that no checked parametrization was available (G9). Its `Holds` is `True`,
   like `unknown`'s, and its documentation is G9's text.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| D1 | `G0Input` | `n`, `a : Lvl 0`, `coord : List (Lvl 0)`, `m`, `T : Tower m`, `f : Lvl m` | the problem a headline speaks about |
| D2 | `ParamCert` | `X Y : Lvl 0` | witness format (rule 9c) |
| D3 | `checkParam`, with helpers `subst`, `degX`, `evalCoord`, `from0` | the four checks | certificate language (a checker) |
| D4 | `OrigRealization` | `ρ`, `ev`, `y`; `x_deriv`, `rad`, `coord`, `deriv` (chain rule), `const`, `constants`, `gen` | the meaning of the original problem; headlines depend on it |
| D5 | `RefuseReason`, `G0Result`, `rischG0With`, `gOf` | the answer type and the run | the answer type of a headline |
| D6 | `G0Result.Holds` | integral / notElementary / invalidTower / unknown / refused | the meaning of answers |
| D7 | `Scaled`, its `Differential` instance, `toScaled`, `OrigRealization.w` | `L` with `w·D` | **a `Differential` instance** (on a type synonym; it never applies to `L` itself) |

**Sanity tests** (CLAUDE.md "When proposing a definition"):
- the honest certificates in Appendix B, under "Honest certificates":
  - `y² = x`;
  - `y² = x² + 1` with `t = x + y`;
  - `y³ = x/(x − 1)`;
  - `y² = 3x + 5`;
  - `n = 1`;
  - the coordinate `t = 2y`;
  - `y = 0`;
- the path tests, which run `risch` on four real inputs and one irregular one.

D4's non-vacuity is G5, a statement, not a test. Building a realization is S4's work.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| G1 | `checkParam_sound` | a checked certificate gives, in every realization, `x = X(t)`, `y = Y(t)`, `X′(t)·t′ = 1` |
| G1b | `checkParam_irreducible` | a checked certificate makes `Yⁿ − a` irreducible over `C(x)`, for every algebraically closed `C` of characteristic 0 |
| G2 | `hasElementaryIntegral_scale_iff` | generic: for `w ≠ 0`, `f` has an elementary integral in `F` iff `w·f` has one in `Scaled F w`; also with new constants |
| G4a | `OrigRealization.toRealization`, `toRealization_ρ` | with a checked certificate, an original realization is a v1 realization of `T` in `Scaled L w`, with the same embedding |
| **G4** | `rischG0_answer_iff` | **the answer correspondence:** the original integrand has an elementary integral iff the transformed `f·X′(t)` does, in the transformed realization; with and without new constants |
| G3 | `rischG0_sound` | every answer holds in every original realization, for every producer |
| G3b | `rischG0_unknown_sound` | if `unknown` cites questions (about the transformed problem) none of which holds, the original integrand is not elementary |
| G5 | `exists_origRealization` | non-vacuity: a checked certificate and a regular tower give original realizations over every algebraically closed `C` of characteristic 0 |
| G6 | `rischG0_ne_internal` | never `notYetImplemented` or `internalError`; never `unknown` on a log tower |
| G8 | `checkParam_unique` | two checked certificates are equal (rule 9c: the transformed sub-problem does not depend on the witness) |
| G9 | `rischG0_refused_iff` | `noCertificate` iff the producer returned none; `certificateRejected` iff it returned one that failed the check (no claim about `f`) |
| G10 | `rischG0_correct_logTower` | log towers, combined: realizations exist, the answer holds in each, never `unknown` |

**Proof sketches** (*our reading*; S1–S4):
- **G1, G1b, G8.** Map `C(x)` into `C(s)` by `x ↦ X(s)` (injective, since `X` is not constant).
  - By the check `Yⁿ = a(X)`, `Y(s)` is a root of the image of `Yⁿ − a`.
  - By the check `coord(X, Y) = t`, `s ∈ C(X(s), Y(s))`.
  - By the degree check, `[C(s) : C(X(s))] = n`.
  - So `Yⁿ − a` is irreducible, and `C(x)(y) ≅ C(s)` with `coord(x, y) ↦ s`. Pull back.
  - G8: two certificates give two such isomorphisms agreeing on `coord ↦ s`, so they are equal.
- **G2.** An elementary extension `M` of `L`, with `g′ = f`, becomes `Scaled M w` with
  `(w·D)g = w·f`. The `IsElementaryOver` disjuncts and `ContainConstants` are invariant under
  scaling. The converse direction uses `1/w`.
- **G4a.** For the chain rule: `(w·D)(ρ g) = w·ρ(T.D g)·t′ = ρ(T.D g)`, by G1. Constants are
  unchanged since `w ≠ 0`. Generation is unchanged.
- **G3, G3b, G6, G10.** These are `risch_sound`, `risch_unknown_sound`, `risch_ne_internal`,
  `risch_ne_unknown_of_logTower` on `(T, gOf inp c)` in `toRealization`, transported by G4.
- **G5.** Take v1's realization `ρ′` of `T` (from `exists_realization`, which needs `hreg`).
  - Set `L := Scaled L′ (1/X′)`, `x := ρ′(X)`, `y := ρ′(Y)`.
  - Then `x′ = 1`, `yⁿ = a(x)` by the check `Yⁿ = a(X)`, and `coord(x, y) = t` by the check
    `coord(X, Y) = t`.
  - `ev` is `ρ′ ∘ (x ↦ X)`.

## Corpus impact

From `notes/research/v2-scope-triage.py` (untrusted) on `corpus/explog_excluded.json` (124
entries, 79 with radicals), with one correction (below).

| | entries now excluded that G0-Q would answer |
|---|---|
| **this ADR** (bottom-level single radical, genus 0, ℚ-point found, exp/log tower above) | **24** |
| with the `x`-free substitution lemma (option, not proposed; decision 4) | **49** (+15 after `θ = e^{qx}`, +10 after `θ = log x`) |
| not reached by either | 30: 18 genuinely mixed; 6 composita; 2 conics without a ℚ-point; 1 genus 3 (its integrand lies in a genus-0 subfield); `2^{√x}`, `10^{√x}` (new constants); `log(sin √x)` (trig) |

**Correction to `v2-scope.md` §2.4 (25 → 24, 50 → 49).** R-log-369, `log(sin(√x))`, has a
bottom-level genus-0 radical, but `sin` is not an exp/log step. The triage counted it because it
checks only for `exp`/`log` nodes. The note on `main` still says 25/50; it is corrected on this
branch.

**The 24 entries:**
- **exp:** R-exp-345, 1081, 1086, 1106, 1107;
- **log:** R-log-221–227 (`log(4x + 4√(x(x−1)) − 1)` times `xᵏ`), 434, 454, 455, 456, 468, 483,
  524, 533, 574, 575, 577, 578.

**Effect on answers.**
- These entries move from "excluded" to an answer. That is **not a flip** between `integral` and
  `notElementary` (rule 14), but S5 records each.
- Rubi supplies an antiderivative for each, so the expected answer is `integral`. Stop trigger T4
  fires on any other answer.
- Two of the 24 already run end to end in the tests, with hand-supplied certificates:
  - R-exp-345 (`integral`);
  - R-log-468 (`integral`).

**Decision 4.**
- The lemma doubles the count (24 → 49). That is substantial by the measure asked for.
- It needs a second front-end transformation and a lemma about log extensions:
  `ℚ(x, θ, y)` over `ℚ(θ, y)`, with `x = (1/q)·log θ`, via `Risch.liouville` and
  `hasElementaryIntegral_of_liouville`. *Guess: 300–900 lines, 1–3 weeks.*
- **Proposal:** a separate small ADR after S5, so this one stays as decided. **The lead decides.**

## What changes for users

- A new entry point, `rischG0With`. `risch` itself is unchanged.
- **Input:** the radical (`n`, `a`), the coordinate `t`, the tower and integrand written in `t`,
  and a certificate. In the corpus, the untrusted front end (S3) produces all of these from a
  SymPy expression.
- **Answers:** v1's four answers, with v1's meaning, now about the original integrand (G3, G4),
  or a refusal.
- **Refusals.**
  - `noCertificate`: the front end could not parametrize. Reasons: genus > 0, no ℚ-point found,
    a radical above exp/log, several radicals.
  - `certificateRejected`: a front-end bug.
  - A refusal is **not** `unknown`: it claims nothing about the integrand. It is documented like
    `invalidTower`: what it means, why it happens, how to fix the input.
- **What the theorems do not cover:** that the front end wrote the user's expression faithfully in
  `t`. The statements speak about the stored problem, with its coordinate. This is the same
  caveat as v1's towers.

## Stages, timeboxes, stop triggers

Weeks are focused person-weeks, as in ADRs 0003–0007.

| stage | content | Lean lines | weeks | timebox (calendar) | uncertainty |
|---|---|---|---|---|---|
| **S0** | this draft; checklist; review; **sign-off** | ~350 (done: draft + tests) | 1 | — | low |
| **S1** | D7 (`Scaled`) and G2 | 200–600 | 1–2 | **2 days** | medium (instances on a type synonym, `ElementaryTower` transport) |
| **S2** | `subst`/`degX`/`evalCoord` specifications against Mathlib (`toRF`, `RatFunc` composition), G1, G1b, G8 | 600–1,800 | 2–4 | **4 days** | **medium–high** (the substitution transfer) |
| **S3** | the front end (Python, untrusted): parametrize (`n = 2`, squarefree part of degree ≤ 2, a ℚ-point at `∞` or by search; `n ≥ 3` with two rational branch points), choose `coord`, rewrite the integrand and tower in `t`, emit the certificate; negative controls (corrupted certificates must be refused) | 0 (Python 300–800) | 1–2 | 3 days | low–medium |
| **S4** | G4a, G4, G3, G3b, G5, G6, G9, G10; the tests become a test file | 500–1,500 | 2–4 | 4 days | medium |
| **S5** | corpus: runner, the 24 entries, records, rule-14 notes | 100–400 (+ Python 200–500) | 1 | 2 days | low |

- **Total Lean: 1,400–4,300 lines (S1–S5), 7–14 focused weeks; calendar guess 1–2 weeks.**
  `v2-scope.md` §6 estimated 2,000–6,800 lines. Decision (2), storing the transformed tower,
  removes the tower representation with `y` and its transport (the old S4 risk). The substitution
  option is excluded.
- **Calibration:**
  - P10 was estimated at about 1,200 lines and grew to 7,200–12,250 (ADR 0006).
  - ADR 0007's stage proofs came in **under** estimate: 210 lines against 600–1,000 (ADR 0007,
    "Estimates").
  - So the range is wide on purpose. The main unknown is S2's transfer between the computable
    `Frac` and Mathlib's `RatFunc`.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (S1).** Stop and report options at 2 days or 600 lines. Also stop if the `Scaled`
    instance forces any change under `Risch/DifferentialAlgebra/` (a sign-off area).
  - **T2 (S2).** Stop and report at 4 days or 800 lines for the `subst` ↔ `RatFunc` transfer
    alone. Fallback: replace `subst` by an explicit polynomial-composition certificate.
  - **T3.** If any statement turns out false (G8 is the least checked), stop. Do not patch the
    text; bring the counterexample.
  - **T4 (rule 14).** On any of the 24 entries answering other than `integral` (Rubi has an
    antiderivative), stop and report before committing.
  - **T5 (scope).** Stop if anything needs an algebraic step in `Tower`, places, divisors,
    number-field constants, or a radical above exp/log.
  - **T6 (parallel work).** If the conjecture K-plan changes the text of `risch_sound`,
    `risch_ne_internal`, `risch_unknown_sound`, `risch_ne_unknown_of_logTower` or
    `exists_realization`, stop and re-check G3/G3b/G5/G6/G10 against the new texts.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| stage / checker | input | witness or problem data | source |
|---|---|---|---|
| `checkParam` | `inp.n`, `inp.a`, `inp.coord` | problem data | the input |
| | `c.X`, `c.Y` | **witness** | producer (untrusted) |
| `gOf` | `inp.f` | problem data | the input |
| | `c.X` | witness, **unique** among passing ones (G8) | — |
| `risch` call | `inp.T` | problem data | the input |
| | `gOf inp c` | **computed** from `f` and the witness | — |
| `unknown`'s cited questions | `PLDQ inp.T` list | **computed** by `risch` from `(T, gOf inp c)` | not supplied; G3b states them as the run's |
| `rischG0With` | `prod` | untrusted producer; its output is a witness | statements hold for every `prod` |

- **No problem data is supplied by a witness.**
- The one judgment call: `coord`, `T` and `f` are problem data **written by an untrusted front
  end**, as v1's towers are (Decision 1). The theorems speak about the stored problem.

### 2. Degenerate settings (machine-checked where feasible; Appendix B)

| setting | result | backed by |
|---|---|---|
| `n = 0` (`a = 1`, constant `X`, `Y = t`) | **passes every check except `1 ≤ n`.** Without that clause, G5 would be false (`x = 5` contradicts `x′ = 1`), so the clause was **added because of this row** | `#guard`s: the forgery is rejected; its three other checks pass |
| `n = 1` | honest (a vacuous radical) | `#guard` |
| `a = 0`, `n = 1` (`y = 0`) | honest, accepted | `#guard` |
| `a = 0`, `n = 2` | rejected: `Y = 0`, and no `X` of degree 2 has `c₀(X) = t` | `#guard` (one forgery); general reason: degrees multiply under composition |
| `a` a perfect power (`y² = x²`, geometrically reducible) | **passes every check except the degree check** (`X = Y = t`). Without it, `ℚ(x, y) ≠ ℚ(t)` and G1b is false | `#guard`s: rejected; its two other checks pass |
| `a` constant (`y² = 2`) | rejected: `Y² = 2` has no solution in `ℚ(t)` | reason only (no finite test covers all `Y`); G1b's proof covers it |
| zero witnesses (`X = Y = 0`) | rejected | `#guard`s (`n = 1, a = 0` and `n = 2, a = x`) |
| `X` constant (a pole substituted) | rejected by the degree check; `subst 1 (1/(x−1)) = 0` shows the hazard it blocks | `#guard` |
| empty `coord`; wrong `coord` (`t = 2y` with the `t = y` certificate) | rejected | `#guard`s; honest control: `t = 2y` with `X = t²/4`, `Y = t/2` is accepted |
| non-reduced `X` (`t²(t+1)/(t+1)`, nominal degree 3) | impossible: `Lvl 0 = Frac ℚ` holds reduced fractions only, so `degX` is canonical | by type (`Frac`'s invariant) |
| zero integrand | `integral` | `#guard` (path) |
| characteristic `p` | not applicable: `Lvl 0` is over ℚ, and G1b/G2 assume `CharZero` | — |
| zero derivation | impossible: `x_deriv : x′ = 1` | — |
| scale factor `w = 0` | excluded: G1 gives `w·t′ = 1` | G1 (statement) |
| inputs outside the call-site shape: any `T`, any `f` | allowed: `risch` is sound on every tower; an irregular one gives `invalidTower` | `#guard` (path, `ℚ(t)(log 1)`) |

### 3. Honest-input controls (every reject or "no" exit)

- **`checkParam` false:** 7 honest certificates are accepted (Appendix B, "Honest certificates").
- **`refused noCertificate`:** a producer returning a certificate yields `answer` (the path tests).
  A producer returning none yields this refusal (`#guard`).
- **`refused certificateRejected`:** only on a failing certificate (`#guard`). Honest certificates
  pass (above).
- **`notElementary`:** v1's exit, with v1's controls. The integrable path tests
  (`∫ exp(√(3x+5))`, `∫ √(x²+1)`, `∫ x^{1/3} log x`) do not reach it.

### 4. No unstated signatures

Every stage has a stated lemma:
- the checker: G1, G1b, G8;
- the scaling: G2;
- the realization transfer: G4a, G4;
- the run: G3, G3b, G6, G9, G10;
- non-vacuity: G5.

The producer is untrusted and has no lemma by design; G9 states all that is claimed about it.

### 5. Path coverage

`rischG0With` has six exits. Each lands in a stated statement:

| exit | statement | end-to-end test (Appendix B) |
|---|---|---|
| `refused noCertificate` | G9 | `#guard` (producer `none`) |
| `refused certificateRejected` | G9 | `#guard` (degree-4 forgery) |
| `answer … integral` | G3 via G4 | R-exp-345 `∫ exp(√(3x+5))` (exp tower); R-log-468 `∫ x^{1/3} log x` (log tower, `n = 3`); `∫ √(x²+1)` (no tower, `t = x + y`); zero integrand |
| `answer … notElementary` | G3 via G4 | `∫ eˣ/√x` (transports to the Gaussian `∫ 2e^{t²}`) |
| `answer … invalidTower` | G3 | `ℚ(t)(log 1)` |
| `answer … unknown` | G3b | **no test.** It needs a transported exp-tower input on which `risch` answers `unknown` (the corpus has one such v1 entry). Any v1 input becomes a G0 input with `n = 1`, `coord = [x]`, certificate `(t, a)`, so S4 adds that test |

- The README fate table was not checked: G0-Q adds an entry point and changes no README claim
  about `risch`. The README gains a section at S5.

### 6. Stand-ins

All path tests hand-supply the certificate, standing in for S3's front end. S5 re-runs them with
the front end's output. Recorded here; the stand-ins are temporary.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a certificate is accepted whose `X, Y` do not invert `coord` in a realization | the transformed problem is about a different function | `checkParam_sound` |
| the radical is reducible (`y² = x²`), so `ℚ(x, y) ≠ ℚ(t)` | the answer is about a smaller field | `checkParam_irreducible`, `checkParam_sound` |
| `n = 0` or constant `X`: the scale factor is `0`, or `x` is constant | vacuous or false answers | `checkParam_sound`, `exists_origRealization` |
| the transferred realization changes constants or the derivation | v1's answer applies to the wrong field | `toRealization_ρ`, `rischG0_answer_iff` |
| the answer about `f·X′` is transferred wrongly to `f` | wrong `integral` or `notElementary` | `rischG0_answer_iff`, `hasElementaryIntegral_scale_iff`, `rischG0_sound` |
| the sub-problem depends on the chosen witness (rule 9c) | `unknown` cites chosen questions | `checkParam_unique`, `rischG0_unknown_sound` |
| a refusal read as a claim, or confused with `unknown` | an overclaim | `rischG0_refused_iff` |
| no realization exists | every statement holds vacuously | `exists_origRealization` |
| internal errors pass through | `internalError` answers | `rischG0_ne_internal` |
| log towers answer `unknown` | lost completeness | `rischG0_ne_internal`, `rischG0_correct_logTower` |

`check_failure_sites.py` output: Appendix C.

## Questions for the lead

1. **The coordinate as problem data** (Decision 1, rule 9c): acceptable? The alternative, the
   coordinate chosen by the witness, makes the stored integrand's meaning witness-dependent.
2. **The producer as a parameter**, with the certificate supplied by the front end: acceptable for
   the corpus? A Lean producer would be a separate, optional stage.
3. **The substitution lemma:** 24 → 49. A separate small ADR after S5, or never?
4. **D7, the `Scaled` instance** (a `Differential` instance on a type synonym): sign-off needed.
5. **The 25 → 24 correction** in `v2-scope.md` §2.4: fix on this branch (done here, docs-only)?

---

## Appendix A: the Lean draft (`~/scratch/adr9/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0009 draft v1: G0-Q, genus-0 radicals by a checked rational parametrization

**Scratch draft for sign-off. Statements only: every proof is `sorry`. Never on `main`.**

The problem (D1, `G0Input`): `∫ f dx` where `y` is a radical, `yⁿ = a(x)` with `a ∈ ℚ(x)`, and
the integrand and its exp/log tower are **written in a coordinate** `t = Σ cᵢ(x)·yⁱ` (the
problem's `coord`). The tower `T` is a v1 tower whose level-0 variable is read as `t` (v1's
`Lvl.x 0`); `f : Lvl m` is the integrand with respect to `d/dx`, written in `t`.

The witness (D2, `ParamCert`): the inverse map `x = X(t)`, `y = Y(t)`. The checker (D3,
`checkParam`) verifies `1 ≤ n`, `Y ⁿ = a(X)`, `coord(X, Y) = t`, `deg X = n`. These make
`ℚ(x, y) = ℚ(t)` and `yⁿ − a` absolutely irreducible (G1). The run (D5, `rischG0With`) then calls
v1's `risch` on `T` and `g = f · X′(t)`, computed from `f` and the witness (unique: G8).

Meaning (D4, D6): `OrigRealization` is a differential field `L` with constants `C`, `x, y ∈ L`,
`x′ = 1`, `yⁿ = a(x)`, and the problem's levels embedded with `t ↦ coord(x, y)`; `L`'s derivation
is `t′` times the tower's (the chain rule `d/dx = t′ · d/dt`). `Scaled L w` (D7) is `L` with the
derivation `w · D`: the transformed problem lives in `Scaled L (X′(t))`, where `t′ = 1`.
-/

universe u

namespace Risch.G0

open Risch Risch.Run
open scoped Differential

/-! ## Computable helpers -/

/-- `ℚ(x) → ℚ(t)`, `x ↦ z`: evaluate a reduced fraction at `z` (numerator over denominator,
each by `eval₂`). Division by zero gives `0`; `checkParam` only substitutes into `X` of positive
degree, where no denominator vanishes (G1). -/
def subst (z : Lvl 0) (g : Lvl 0) : Lvl 0 :=
  (show Frac ℚ from g).1.num.eval₂ (Rat.castHom (Lvl 0)) z /
    (show Frac ℚ from g).1.den.eval₂ (Rat.castHom (Lvl 0)) z

/-- The degree of a reduced fraction: `max(deg num, deg den)` (= `[ℚ(t) : ℚ(X)]`, by
`RatFunc.finrank_eq_max_natDegree`). Reduced representatives are canonical (`Frac`), so this
is a function of the element. -/
def degX (X : Lvl 0) : ℕ :=
  max (show Frac ℚ from X).1.num.natDegree (show Frac ℚ from X).1.den.natDegree

/-- `Σ cᵢ(X)·Yⁱ`: the coordinate polynomial evaluated at `x = X`, `y = Y`. -/
def evalCoord (coord : List (Lvl 0)) (X Y : Lvl 0) : Lvl 0 :=
  (coord.zipIdx.map fun p => subst X p.1 * Y ^ p.2).sum

/-- Level 0 inside level `m`. -/
def from0 : (m : ℕ) → Lvl 0 →+* Lvl m
  | 0 => RingHom.id _
  | m + 1 => Lvl.up.comp (from0 m)

/-! ## D1–D3: the input, the witness, the checker -/

/-- **D1.** The problem: the radical `yⁿ = a`, the coordinate `t = Σ coord[i]·yⁱ`, and the
v1 tower `T` with the integrand `f`, both written in `t` (`Lvl.x 0` read as `t`). All of it is
problem data (a front end writes the user's integrand in this form, as SymPy writes v1's
towers); nothing here is a witness. -/
structure G0Input where
  n : ℕ
  a : Lvl 0
  coord : List (Lvl 0)
  m : ℕ
  T : Tower m
  f : Lvl m

/-- **D2.** The witness: the inverse parametrization `x = X(t)`, `y = Y(t)`. -/
structure ParamCert where
  X : Lvl 0
  Y : Lvl 0

/-- **D3.** The checker. Equalities in `Lvl 0` are of reduced fractions, hence semantic. -/
def checkParam (inp : G0Input) (c : ParamCert) : Bool :=
  decide (1 ≤ inp.n) &&
  decide (c.Y ^ inp.n = subst c.X inp.a) &&
  decide (evalCoord inp.coord c.X c.Y = Lvl.x 0) &&
  decide (degX c.X = inp.n)

/-- The transformed integrand `g = f · X′(t)`, computed from the problem and the witness. -/
def gOf (inp : G0Input) (c : ParamCert) : Lvl inp.m :=
  inp.f * from0 inp.m (Tower.base.D c.X)

/-! ## D5: the answer and the run -/

/-- Why `rischG0` refused. **Not `unknown`:** a refusal makes no mathematical claim about `f`;
it says only that no checked parametrization was available. -/
inductive RefuseReason where
  /-- The producer returned no certificate (genus > 0, no ℚ-point found, or a radicand it
  does not handle). -/
  | noCertificate
  /-- The producer's certificate failed `checkParam` (a producer bug). -/
  | certificateRejected

/-- **D5.** The answer: v1's answer on the transformed problem, with the certificate that
defines it, or a refusal. -/
inductive G0Result (inp : G0Input) where
  | answer (c : ParamCert) (hc : checkParam inp c = true) (r : RischResult inp.T (gOf inp c))
  | refused (why : RefuseReason)

/-- **D5.** The run, for any (untrusted) producer of certificates. -/
def rischG0With (prod : G0Input → Option ParamCert) (inp : G0Input) : G0Result inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkParam inp c = true then .answer c hc (risch inp.T (gOf inp c))
    else .refused .certificateRejected

/-! ## D4, D6, D7: meaning -/

/-- **D7. The scaled derivation** (needs sign-off: a `Differential` instance). `Scaled L w` is
`L` with derivation `w · D`. A type synonym, so the instance never applies to `L` itself. -/
def Scaled (L : Type u) (_w : L) : Type u := L

instance {L : Type u} [Field L] (w : L) : Field (Scaled L w) := inferInstanceAs (Field L)

instance {L : Type u} [Field L] [Differential L] (w : L) : Differential (Scaled L w) :=
  ⟨(w • (Differential.deriv : Derivation ℤ L L) : Derivation ℤ L L)⟩

instance {C L : Type u} [Field C] [Field L] [Algebra C L] (w : L) : Algebra C (Scaled L w) :=
  inferInstanceAs (Algebra C L)

/-- The identity, `L → Scaled L w`. -/
def toScaled {L : Type u} [Field L] (w : L) : L →+* Scaled L w := RingHom.id L

/-- **D4.** A realization of the original problem in `L`, over the constants `C`. -/
structure OrigRealization (inp : G0Input) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  /-- The problem's levels (written in `t`) inside `L`. -/
  ρ : Lvl inp.m →+* L
  /-- Evaluation at `x`. -/
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ inp.n = ev inp.a
  coord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  /-- The chain rule: `D = t′ · d/dt` on the problem's levels. -/
  deriv : ∀ g, (ρ g)′ = ρ (inp.T.D g) * (ρ (from0 inp.m (Lvl.x 0)))′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The scale factor `w = X′(t)` of a realization. -/
def OrigRealization.w {inp : G0Input} (ρ : OrigRealization inp C L) (c : ParamCert) : L :=
  ρ.ρ (from0 inp.m (Tower.base.D c.X))

/-- **D6.** What an answer means for the original problem. `unknown` and refusals claim
nothing (their content is G3b and G9). -/
def G0Result.Holds {inp : G0Input} (ρ : OrigRealization inp C L) : G0Result inp → Prop
  | .answer _ _ (.integral _ _) => HasElementaryIntegral L (ρ.ρ inp.f)
  | .answer _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ inp.f)
  | .answer _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ (.unknown _) => True
  | .refused _ => True

/-! ## Statements for sign-off -/

/-- **G1** (the certificate's meaning). A checked certificate makes `x = X(t)`, `y = Y(t)`,
`t′ · X′(t) = 1` in every realization. -/
theorem checkParam_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (ρ : OrigRealization inp C L) :
    ρ.ev (Lvl.x 0) = ρ.ρ (from0 inp.m c.X) ∧ ρ.y = ρ.ρ (from0 inp.m c.Y) ∧
      ρ.w c * (ρ.ρ (from0 inp.m (Lvl.x 0)))′ = 1 := sorry

/-- **G1b** (absolute irreducibility). A checked certificate makes `Yⁿ − a` irreducible over
`C(x)` for every algebraically closed `C` of characteristic 0. -/
theorem checkParam_irreducible {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    Irreducible (Polynomial.X ^ inp.n - Polynomial.C (emb C 0 inp.a)) := sorry

/-- **G2** (generic: scaling the derivation by a unit). -/
theorem hasElementaryIntegral_scale_iff {F : Type u} [Field F] [CharZero F] [Differential F]
    {w : F} (hw : w ≠ 0) (f : F) :
    (HasElementaryIntegral F f ↔ HasElementaryIntegral (Scaled F w) (toScaled w (w * f))) ∧
    (HasElementaryIntegralAnyConstants F f ↔
      HasElementaryIntegralAnyConstants (Scaled F w) (toScaled w (w * f))) := sorry

/-- **G4a.** With a checked certificate, an original realization is a v1 realization of the
transformed tower in `Scaled L w`. -/
def OrigRealization.toRealization {inp : G0Input} (ρ : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) : Realization inp.T C (Scaled L (ρ.w c)) := sorry

/-- **G4a′.** `toRealization` is `ρ` (same embedding, new derivation). -/
theorem toRealization_ρ {inp : G0Input} (ρ : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (g : Lvl inp.m) :
    (ρ.toRealization hc).ρ g = toScaled (ρ.w c) (ρ.ρ g) := sorry

/-- **G4 (the answer-correspondence theorem, the lead's decision 2).** The original integrand
has an elementary integral iff the transformed one does, in the transformed realization; with
and without new constants. -/
theorem rischG0_answer_iff {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (ρ : OrigRealization inp C L) :
    (HasElementaryIntegral L (ρ.ρ inp.f) ↔
      HasElementaryIntegral (Scaled L (ρ.w c)) ((ρ.toRealization hc).ρ (gOf inp c))) ∧
    (HasElementaryIntegralAnyConstants L (ρ.ρ inp.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (ρ.w c)) ((ρ.toRealization hc).ρ (gOf inp c))) :=
  sorry

/-- **G3** (soundness), for every producer. -/
theorem rischG0_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (ρ : OrigRealization inp C L) : (rischG0With prod inp).Holds ρ := sorry

/-- **G3b** (`unknown`, transported): if no cited question holds, the original integrand is
not elementary. The questions are about the transformed problem `(T, gOf inp c)`, computed from
`f` and the witness (unique by G8). -/
theorem rischG0_unknown_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischG0With prod inp = .answer c hc (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : OrigRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ inp.f) := sorry

/-- **G5** (non-vacuity): with a checked certificate and a regular tower, original realizations
exist over every algebraically closed `C` of characteristic 0. -/
theorem exists_origRealization {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hreg : IsRegularTower inp.T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L) := sorry

/-- **G6** (totality, inherited): never `notYetImplemented` or `internalError`; never
`unknown` on a log tower. -/
theorem rischG0_ne_internal (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (r : RischResult inp.T (gOf inp c))
    (h : rischG0With prod inp = .answer c hc r) :
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) := sorry

/-- **G8** (witness uniqueness, rule 9c): two checked certificates are equal, so the
transformed sub-problem does not depend on the witness. -/
theorem checkParam_unique {inp : G0Input} {c₁ c₂ : ParamCert}
    (h₁ : checkParam inp c₁ = true) (h₂ : checkParam inp c₂ = true) : c₁ = c₂ := sorry

/-- **G9** (the refusal is exactly the producer's failure; no claim about `f`). -/
theorem rischG0_refused_iff (prod : G0Input → Option ParamCert) (inp : G0Input) :
    (rischG0With prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0With prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = false) := sorry

/-- **G10** (log towers, the combined headline): with a checked certificate on a regular log
tower, realizations exist, the answer holds in each, and it is never `unknown`. -/
theorem rischG0_correct_logTower (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hp : prod inp = some c)
    (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : OrigRealization inp C L),
      (rischG0With prod inp).Holds ρ) ∧
    ∀ r, rischG0With prod inp ≠ .answer c hc (.unknown r) := sorry

end Risch.G0
```

## Appendix B: the tests (`~/scratch/adr9/Tests.lean`, verbatim)

Compiled with the draft as `DraftTests.lean` (`{ cat Draft.lean; tail -n +2 Tests.lean; }`).

```lean
import Draft
/-! ADR 0009 checklist tests (scratch; imports the draft). -/
namespace Risch.G0.Test
open Risch Risch.Run Risch.G0

local notation "x" => Lvl.x 0
abbrev t : Lvl 0 := Lvl.x 0   -- level 0's variable, read as `t` in certificates

def inp (n : ℕ) (a : Lvl 0) (coord : List (Lvl 0)) : G0Input :=
  ⟨n, a, coord, 0, .base, 1⟩

/-! Honest certificates (non-vacuity; honest-input controls for the reject exit). -/
-- y² = x, t = y: x = t², y = t
#guard checkParam (inp 2 x [0, 1]) ⟨t ^ 2, t⟩
-- y² = x² + 1, t = x + y: x = (t² − 1)/(2t), y = (t² + 1)/(2t)
#guard checkParam (inp 2 (x ^ 2 + 1) [x, 1]) ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩
-- y³ = x/(x − 1), t = y: x = t³/(t³ − 1)
#guard checkParam (inp 3 (x / (x - 1)) [0, 1]) ⟨t ^ 3 / (t ^ 3 - 1), t⟩
-- y² = 3x + 5 (R-exp-345), t = y: x = (t² − 5)/3
#guard checkParam (inp 2 (3 * x + 5) [0, 1]) ⟨(t ^ 2 - 5) / 3, t⟩
-- n = 1 (a vacuous radical y = x² + 1), t = x
#guard checkParam (inp 1 (x ^ 2 + 1) [x]) ⟨t, t ^ 2 + 1⟩
-- the coordinate t = 2y is a different problem with its own honest certificate
#guard checkParam (inp 2 x [0, 2]) ⟨t ^ 2 / 4, t / 2⟩

-- degenerate but honest: n = 1, a = 0 (y = 0), t = x
#guard checkParam (inp 1 0 [x]) ⟨t, 0⟩

/-! Forgeries (rule 9b): each must be rejected. -/
-- zero witnesses
#guard !checkParam (inp 1 0 [x]) ⟨0, 0⟩
#guard !checkParam (inp 2 x [0, 1]) ⟨0, 0⟩
-- wrong coordinate value: Y = −t
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 2, -t⟩
-- degree 4 with Y = t² (Yⁿ = a(X) holds, coord fails)
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 4, t ^ 2⟩
-- the problem's coordinate t = 2y with the t = y certificate
#guard !checkParam (inp 2 x [0, 2]) ⟨t ^ 2, t⟩
-- empty coordinate
#guard !checkParam (inp 2 x []) ⟨t ^ 2, t⟩
-- a = 0, n = 2: Y = 0, and no X of degree 2 makes c₀(X) = t
#guard !checkParam (inp 2 0 [x]) ⟨t, 0⟩

/-! Load-bearing clauses: forgeries that pass every check but one. -/
-- (iv) degree: y² = x² is geometrically reducible (y = ±x). X = t, Y = t satisfies
-- Y² = a(X) and coord(X, Y) = t; only `degX X = n` rejects it.
#guard !checkParam (inp 2 (x ^ 2) [0, 1]) ⟨t, t⟩
#guard decide (t ^ 2 = subst t (x ^ 2)) && decide (evalCoord [0, 1] t t = x) && decide (degX t ≠ 2)
-- (n ≥ 1): n = 0, a = 1, constant X: Y⁰ = 1 = a(X), coord(X, Y) = Y = t, deg X = 0 = n.
-- Only `1 ≤ n` rejects it (without it, x = X(t) = 5 would contradict x′ = 1: G5 false).
#guard !checkParam (inp 0 1 [0, 1]) ⟨5, t⟩
#guard decide (t ^ 0 = subst 5 (1 : Lvl 0)) && decide (evalCoord [0, 1] 5 t = x) && decide (degX 5 = 0)
-- the hazard the degree clause blocks: substituting a constant into a pole gives 0
#guard decide (subst 1 (1 / (x - 1)) = 0)

/-! The run: refusal reasons, distinct from `unknown`. -/
def isRefused : {i : G0Input} → G0Result i → Option RefuseReason
  | _, .refused r => some r
  | _, .answer .. => none
def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .answer _ _ (.integral ..) => "integral"
  | _, .answer _ _ .notElementary => "notElementary"
  | _, .answer _ _ (.unknown _) => "unknown"
  | _, .answer _ _ (.invalidTower _) => "invalidTower"

#guard tag (rischG0With (fun _ => none) (inp 2 x [0, 1])) == "refused:noCertificate"
#guard tag (rischG0With (fun _ => some ⟨t ^ 4, t ^ 2⟩) (inp 2 x [0, 1])) == "refused:certificateRejected"

/-! Path tests (end to end, through v1's `risch`). The certificate is hand-supplied: a
stand-in for S3's producer (checklist item 6). -/
-- R-exp-345: ∫ exp(√(3x+5)) dx. t = y, tower ℚ(t)(e^t), f = e^t. g = e^t · 2t/3.
def P345 : G0Input := ⟨2, 3 * x + 5, [0, 1], 1, Tower.base.snoc (.exp (Lvl.x 0)), Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345) == "integral"
-- ∫ eˣ/√x dx: t = y, x = t², tower ℚ(t)(e^{t²}), f = e^{t²}/t. g = 2e^{t²} (the Gaussian).
def PGauss : G0Input :=
  ⟨2, x, [0, 1], 1, Tower.base.snoc (.exp (Lvl.x 0 ^ 2)), Lvl.t 0 / Lvl.up (Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGauss) == "notElementary"
-- ∫ √(x²+1) dx, t = x + y: purely algebraic, f = Y(t) = (t²+1)/(2t)
def PSqrt : G0Input := ⟨2, x ^ 2 + 1, [x, 1], 0, .base, (Lvl.x 0 ^ 2 + 1) / (2 * Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩) PSqrt) == "integral"
-- R-log-468: ∫ x^{1/3} log x dx. y³ = x, t = y, x = t³; log x = 3 log t: tower ℚ(t)(log t),
-- f = t·(3θ). g = 3tθ · 3t² = 9t³θ.
def P468 : G0Input := ⟨3, x, [0, 1], 1, Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0)),
  Lvl.up (Lvl.x 0) * (3 * Lvl.t 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468) == "integral"
-- an irregular transformed tower (ℚ(t)(log 1)): v1's `invalidTower`, passed through
def PInv : G0Input := ⟨2, x, [0, 1], 1, Tower.base.snoc (.log 1 one_ne_zero), Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PInv) == "invalidTower"
-- the zero integrand
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) ⟨2, x, [0, 1], 0, .base, 0⟩) == "integral"
end Risch.G0.Test
```

## Appendix C: commands run (2026-11-08)

- `git worktree add ~/scratch/wt-adr9 -b adr9-g0q origin/main` (`4c1dcb8`).
  `.lake/packages` is symlinked from the shared checkout. `.lake/build` is copied from
  `wt-v2scope`, whose build was copied from `wt-adr8` at the same source commit `ba1996f`; the
  `Risch/` sources are unchanged since. `lake build Risch`: "Build completed successfully (3014
  jobs)".
- `lake env lean ~/scratch/adr9/Draft.lean`: no errors; 13 `declaration uses 'sorry'` warnings
  (the statements and G4a's definition).
- `lake env lean ~/scratch/adr9/DraftTests.lean`: no errors, 27 `#guard`s pass (7.1 s). The six
  path guards give `integral`, `notElementary`, `integral`, `integral`, `invalidTower`,
  `integral`.
- **Negative controls on the tests** (rule 9):
  - `Mut.lean` flips one honest guard and one forgery guard: both fail ("error: Expression").
  - `Mut2.lean` changes the Gaussian path's expectation to `integral`: it fails.
- `~/venvs/risch/bin/python -I ~/scratch/adr9/list25.py corpus/explog_excluded.json
  notes/research`: the 25 single bottom-level genus-0 entries, R-log-369 among them (excluded
  above, `sin`).
- `python3 scripts/check_failure_sites.py notes/decisions/0009-g0q-genus0-radicals.md --section
  "7. Failure-site table" --draft ~/scratch/adr9/DraftTests.lean`:

```
ok   row a certificate is accepted whose `X, Y` do not invert `coord` in a realization: checkParam_sound
ok   row the radical is reducible (`y² = x²`), so `ℚ(x, y) ≠ ℚ(t)`: checkParam_irreducible, checkParam_sound
ok   row `n = 0` or constant `X`: the scale factor is `0`, or `x` is constant: checkParam_sound, exists_origRealization
ok   row the transferred realization changes constants or the derivation: toRealization_ρ, rischG0_answer_iff
ok   row the answer about `f·X′` is transferred wrongly to `f`: rischG0_answer_iff, hasElementaryIntegral_scale_iff, rischG0_sound
ok   row the sub-problem depends on the chosen witness (rule 9c): checkParam_unique, rischG0_unknown_sound
ok   row a refusal read as a claim, or confused with `unknown`: rischG0_refused_iff
ok   row no realization exists: exists_origRealization
ok   row internal errors pass through: rischG0_ne_internal
ok   row log towers answer `unknown`: rischG0_ne_internal, rischG0_correct_logTower
failure-site check passed (10 rows, draft /home/claude/scratch/adr9/DraftTests.lean)
exit 0
```

Negative control: `~/scratch/adr9/AdrMut.md` replaces the last-but-one row's cell with
`risch_ne_internal` (declared in `Risch/`, not in the draft). The check then fails on that row
("names no theorem/lemma of the draft"), exit 1.
