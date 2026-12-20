# ADR 0016: several square roots by symmetry splitting

Status: **Signed off (lead, 2026-11-10) as draft v2**, after the independent review
(`notes/reviews/2026-11-10-adr16.md`; H-1, M-1, M-2, L-1–L-3, N-1–N-4 resolved, "Changes in v2"
below). The only statement change from v1 is Q1's added hypothesis `ha : a ≠ 0` (H-1). **Built:** S1–S3 (build log below); S3
added `checkIndep_sound_univ` (Q1 for a field in any universe), signed off retroactively by the lead
(2026-11-10). **Next:** S4 (README, corpus results; done with S3's merge).
Follows `notes/research/v2-sqrt-split-scope.md` (cited **split-note**; approved as scoping by the
lead, 2026-11-10). Numbered 0016: 0014 is the expression routing, and 0015 is the constants
session's stage 2b-2 (quadratic residues on `y² = P`, branch `adr15-2b2-quadratic`).
Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

- **What it adds.** A sixth entry point, `rischSq`, for integrands in `x` and `k` square roots
  `yᵢ = √Pᵢ` (`Pᵢ ∈ ℚ[x]` squarefree, non-constant, pairwise coprime: *independent*). The run
  writes the integrand as `Σ_S c_S·y_S` (`y_S = ∏_{i∈S} yᵢ`, `c_S ∈ ℚ(x)`) and checks that against
  the source; each component `c_S·y_S` is a single-radical problem on `y_S² = R_S = ∏_{i∈S} Pᵢ`.
- **Stage 1: `integral` by the certificate identity.** Every component carries a certificate whose
  identity the run checks in `ℚ(x)`: v1's rational certificate (`S = ∅`), ADR 0013's log form on
  `y_S² = R_S` (any degree), or ADR 0009's parametrization plus v1's certificate in `t` (genus 0).
  The meaning is F3's: the source equals the sum of the certified derivatives, read in the
  realization; `HasElementaryIntegral` is the corollary. **No new theorem**: no splitting and no
  descent are needed for `integral`.
- **Stage 2: `notElementary` by one refuted component.** A component on `y_S² = R_S` with
  `deg R_S ≥ 3` refuted by stage 2a's checks (an inconsistency vector) proves the source not
  elementary. That needs **Lemma A** (splitting: the source is elementary iff every component is;
  averaging over the automorphisms `yᵢ ↦ −yᵢ`, as in H4) and **Lemma B** (descent: an elementary
  component in the big field is elementary in every realization of its own problem; trace and
  norm).
- **Corpus impact** (split-note's triage, untrusted, with this ADR's front-end rules applied; v2,
  review M-1): stage 1 answers **552** entries `integral` (15 more of the triage's 567 are refused
  by D4 or rule 2: shared factors or branch-sensitive square factors); stage 2 answers **587**
  `notElementary`, plus **8** where Rubi gives no result; 33 + 9 refused (irrational residues);
  0 differences from Rubi.
- **Plan.** S1–S4, 3,300–8,000 Lean lines, timebox caps summing to 15 working days; stop triggers
  T0–T7. **No change to `Risch/Hyp/`** (new files `Risch/Sqrt/`; ADR 0015's stage 2b-2 works in
  `Risch/HypK/` and plans no `Risch/Hyp/` edits either).

## Build log

- **S1–S2 (2026-11-10).** `Risch/Sqrt/Defs.lean` (D1–D9 verbatim), `Indep.lean` (Q1),
  `Source.lean` (Q2), `Comp.lean` (Q3, all four kinds; `g0` builds the ring hom `ℚ(t) → L`,
  `t ↦ coord(x, y_S)`, from ADR 0009's `IsParam` isomorphism and `AdjoinRoot.lift`, then v1's identity
  in `Scaled L w`), `Sound.lean` (Q4's `integral` case `rischSq_integral_holds`, Q4′, Q8 with the
  review's proof). About 1,050 Lean lines (estimate S1 700–1,500, S2 600–1,500). **Q4 itself is not
  yet stated in the library**: its `notElementary` case needs S3 (no `sorry` on `main`); the
  `integral` case is `rischSq_integral_holds`, and Q4′ follows from it. No change to `Risch/Hyp/`
  (T4); no statement changed (T2 did not fire).
- **Tests:** `Test/SqChecks.lean` (Appendix B, 51 guards; 2.99 s, 3.39 GB); `Test/SqSignedOff.lean`
  (Q1, Q2, Q3, Q4′, Q8 verbatim; 1.81 s, 3.38 GB); `Test/SqCorpus1–5.lean` (552 guards, all
  `integral`; 14.1–39.0 s, at most 3.53 GB).
- **Front end and runner:** `scripts/sq_frontend.py` (self-test: 11 checks, 6 negative controls; run
  by hand before front-end merges), `scripts/run_sqcorpus.py`: 1,318 candidates (square roots only,
  at least two radicands), **552 `integral`** (T7 met), 0 differences from Rubi; refusals: 587 + 8
  components refuted by stage 2a (S3's), 62 + 2 nested radicals, 39 constant radicands, 19 shared
  factors, 42 irrational residues, 5 rule 2, 2 not algebraic.
- **S3 (2026-11-10).** All of Q1–Q9 proved; no `sorry`; axioms `propext`, `Classical.choice`,
  `Quot.sound` only (`#print axioms` on `rischSq_sound`, `split_iff`, `descend`,
  `exists_sqRealization`, `sq_consistent`, `checkIndep_sound`). About 1,580 Lean lines (estimate
  2,000–5,000; T5 did not fire), one day of the 8-day cap. New files:
  - `Basis.lean`: `F = ψ(C(x))`; every element is an `F`-combination of the `y_S` (the adjoin of
    algebraic elements is the algebra they generate); **the degree and square lemmas**
    (`indep_and_square`, joint induction on `m`; `y_m ∉ F⟮y₀…y_{m−1}⟯` by Q1 at `S ∪ {m}`), from
    `NoSq` (Q1's conclusion over `C`).
  - `Lift.lean`: unique coordinates; `liftHom` (`Σ ψ(rₙ)·y_n ↦ Σ χ(rₙ)·z_n`, a ring hom for any
    `zᵢ² = χ(Pᵢ)`, commuting with the derivations when `χ` and the `zᵢ` do; `deriv_eq_of_adjoin`).
  - `Split.lean`: the sign changes `σ_J` (differential automorphisms fixing `F`); **Q5** by
    isolating one component a root at a time (`(h ± σ_{2ⁱ}h)/2`, H4's argument).
  - `Descend.lean`: **Q6**. The elements fixed by the `σ_J` fixing `y_T` are `F + F·y_T`; norms and
    traces over them descend a Liouville form; any realization of `compHyp` maps into `L`
    (`liftHom` from its one-root `SqRealization`) and the form pulls back. No Galois theory.
  - `Refute.lean`: **Q4** (both answers). `B = C⟮x, y_T⟯ ⊆ L` with `restrictDifferential` (via
    `adjoin_deriv_mem` and a local zero derivation on `C`, review N-2) as a `HypRealization` of
    `compHyp` (review L-1); `not_anyConstants_B` there.
  - `Exists.lean`: **Q7** by iterated `AdjoinRoot` (Mathlib's derivation; each step a field by the
    square lemma for the first `m` radicands; constants stay `C`), and **Q9**.
  - `Indep.lean` gained `checkIndep_sound_univ` (`K : Type*`; the universe of `C` in S3);
    `checkIndep_sound`'s signed-off statement is unchanged, now its `K : Type` case.
  - No change to `Risch/Hyp/` (T4; `Refute.lean` imports `Risch.Hyp.LogSound`), no new
    `Differential` instance (T1), no statement changed (T2).
- **S3 producer and corpus.** `sq_frontend.py` emits a refutation `(n, c₂)` when stage 2a refutes a
  component (`sq_cert`; a refutation decides even if another component is refused); self-test 16
  checks, 0 failures (the S2 "no refutation" checks replaced by: the refutation guard expects
  `notElementary`, certified entries carry `none`). `run_sqcorpus.py`: 1,318 candidates, **552
  `integral`** and **595 `notElementary`** (587 Rubi special, 8 Rubi no result; T7 met), 0
  differences from Rubi (T3). The only changed outcomes: 595 entries from "refused (stage 2a: an
  inconsistency vector)" to `notElementary`; no `integral` ↔ `notElementary` flip (rule 14).
  New `Test/SqCorpusNE1–5.lean` (595 guards); `Test/SqCorpus1–5.lean` changed only in the header.
- **S3 tests (T6, measured under the lock):** `Test/SqCorpusNE1–5.lean` 27.1–84.7 s, at most
  3.55 GB; `Test/SqSignedOff.lean` (now Q1–Q9, Q4′ and `checkIndep_sound_univ`) 1.95 s, 3.39 GB;
  `Test/SqChecks.lean` 2.98 s, 3.40 GB. All under the 6,144 MB cap.

## Context

- **The corpus.** Of Rubi's algebraic files' 5,309 parameter-free entries, 1,204 use several
  square roots (stage 2b note §9). The split-note's triage found:
  - 1,198 have **one** non-rational component: one radical `√(P₁⋯P_r)` written as a product of
    roots (e.g. `1/(√(1 − x)·√(1 + x))`);
  - 6 have two or three (all genus 0, e.g. `1/(√x + √(x + 1))`);
  - 0 have dependent radicands; 2 have branch-sensitive square factors (refused by rule 2); 14
    have reduced radicands that share a factor while being independent (refused by D4, which needs
    pairwise coprime radicands; review M-1), one of them also branch-sensitive.
- **Why not rewrite `√P₁·√P₂ ↦ √(P₁P₂)`.** That would route the 1,198 to the existing entry points
  with no new code, but it is branch-sensitive on the reals (`√(1 − x)·√(1 + x) = √(1 − x²)` only
  for `−1 < x < 1`), and it changes the user's problem. Keeping the product, `y_S = ∏ yᵢ` is exact
  in every realization (`y_S² = ∏ Pᵢ`, `y_S′ = (Σ Pᵢ′/(2Pᵢ))·y_S`).
- **Reuse:**
  - ADR 0013: `LogTerm`, `logOdd`, `checkLog` (the log form on `y_S² = R_S`; its soundness G1 is
    stated with `checkCurve`, i.e. `deg ≥ 3`; Q3's log case needs it for any non-constant
    squarefree `R_S`, so S1 re-proves the per-term identity in `Risch/Sqrt/`, not in
    `Risch/Hyp/`).
  - ADR 0011: `HypCert`, `checkCurve`, `crOf`, `checkInf`, `checkLin` (the refutation), H8's
    chain (`residueFree_algebraic`, `antideriv_poly_bound`, `checkLin_incons_sound`) and H10
    (`exists_hypRealization`, Q6's target).
  - ADR 0009: `checkParam`, `subst`, `evalCoord`, `degX`; v1: `checkTowerIntegral`,
    `checkTowerIntegral_sound_gen`; F3: `certVal`.

## Scope

- **In:** integrands in `x` and square roots of polynomials in `x` over `ℚ`, the radicands
  independent (D4), constants `ℚ`; `integral` when every component is certified, `notElementary`
  when one component on a genus `≥ 1` curve is refuted by stage 2a.
- **Out:**
  - dependent radicands, radicands with a denominator or a non-constant square factor (front-end
    refusals, §"Front-end rules");
  - constant radicands (`√2`): ADR 0012's constants;
  - irrational residues of a component (stage 2b-2, ADR 0015, then here by reuse);
  - `notElementary` from a refuted log part (ADR 0013's `notElementaryLog`) of a component, and
    exp/log towers above the radicals (later).

## Decisions proposed

1. **A new entry point, no change to the existing ones** (`rischSq`, D7). Its components are
   checked with the existing checkers on computed single-radical inputs (`compHyp`, `compG0`); no
   signed-off definition changes. New files `Risch/Sqrt/`; nothing in `Risch/Hyp/` (ADR 0015).
2. **Keep products of roots** (front-end rule 1): the source names each `√Pᵢ` once; `y_S` is
   formed by the run, never written as `√R_S`.
3. **Independence by Bézout pairs** (D4): squarefree, non-constant, pairwise coprime radicands.
   Then every `R_S` (`S ≠ ∅`) is squarefree and non-constant, so `y_S ∉ C(x)` and the `2ᵏ` products
   `y_S` are a basis of `L` over `C(x)` (Q1, Q7). The front end reduces radicands to a coprime basis
   or refuses.
4. **The inverse is checked, not trusted** (`mqInv?`): the conjugate-and-norm inverse is used only
   if `u·v = 1` holds in the multiquadratic algebra, so the source check's soundness (Q2) needs no
   Galois theory.
5. **Witnesses only (rule 9c).** The components are problem data stored by the front end and tied
   to the source by `checkSrcQ`; every component problem (`compHyp`, `compG0`: radicand `R_S`,
   integrand `c_S`) is computed by the run from the input. Certificates are witnesses.
6. **Meanings read the certificates** (F3's form): `integral` ⇒ the source is the sum of the
   components' certified derivatives (`compVal`); `HasElementaryIntegral` is the corollary Q4′.
7. **Stage order:** S1–S2 give `integral` (552 entries) with no new theory; S3 adds Lemmas A and B
   for `notElementary` (587 + 8).

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| D1 | `XYkExpr`, `XYkExpr.eval` | a source in `x` and roots `y i` | the problem's source type |
| D2 | `SqInput` | radicands, source, stored components (bitmask-indexed, length `2ᵏ`) | the problem |
| D3 | `radProd`, `mqMul`, `mqConst`, `mqY`, `popc`, `mqConj`, `mqInv?`, `toMQ`, `checkSrcQ` | the multiquadratic algebra and the source check | the checker |
| D4 | `IndepCert`, `pairs`, `checkIndep` | Bézout witnesses for squarefree and pairwise coprime radicands | the checker |
| D5 | `CompCert`, `compHyp`, `compG0`, `checkComp` | a component's certificate (`zero`, `rat`, `log`, `g0`) and its check on the computed component | the certificate language, the checker |
| D6 | `SqCert`, `checkAllComps`, `checkRefute`, `SqRefuse`, `SqResult` | the witness, the refutation check, the answer | the answer type |
| D7 | `rischSq` | the run | the headlines are about it |
| D8 | `SqRealization` | `x′ = 1`, `yᵢ² = Pᵢ(x)`, constants `C`, `L = C(x, y₀, …)` | the meaning |
| D9 | `srcVal`, `yS`, `evalAt`, `certValAt`, `compVal`, `SqResult.Holds` | the certificates' values in a realization; what an answer means | the meaning |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| Q1 | `checkIndep_sound` | checked radicands: no non-empty subset product is `a·f²` in `K(x)` | S1 |
| Q2 | `SqRealization.srcVal_eq` | with `checkSrcQ`, the source is `Σ_S ev(c_S)·y_S` | S1 |
| Q3 | `checkComp_identity` | a checked component certificate: `ev(c_S)·y_S = compVal` (its certified derivative) | S1–S2 |
| Q4 | `rischSq_sound` | every answer holds in every realization, for every producer | S2 (integral), S3 (notElementary) |
| Q4′ | `rischSq_hasElementaryIntegral` | an `integral` answer gives `HasElementaryIntegral L srcVal` | S2 |
| Q5 | `split_iff` | Lemma A: the source is elementary (any constants) iff every component is | S3 |
| Q6 | `descend` | Lemma B: an elementary component in a realization of the input is elementary in every realization of its own problem | S3 |
| Q7 | `exists_sqRealization` | non-vacuity: checked independence gives realizations over every `C` | S3 |
| Q8 | `rischSq_refused_iff` | each refusal reason occurs exactly when the checks fail in order | S2 |
| Q9 | `sq_consistent` | certified components and a checked refutation never coexist | S3 |

**Proof sketches** (*our reading*):
- **Q1.** For `S ≠ ∅`, `R_S` is a product of pairwise coprime squarefree polynomials, hence
  squarefree (Bézout pairs), and non-constant. A squarefree non-constant polynomial is not `a·f²`
  in `K(x)` (`Pc_not_sq`'s argument, ADR 0011).
- **Q2.** By induction on the source: `toMQ`'s value is multiplicative and additive in a
  realization (`yᵢ² = ev Pᵢ` gives `y_S·y_T = ev(R_{S∩T})·y_{S△T}`); the inverse case uses the
  checked `u·v = 1`.
- **Q3.**
  - `zero`, `rat`: trivial; `checkTowerIntegral_sound_gen` with `ψ = ev` (level 0, `x′ = 1`).
  - `log`: `y_S² = ev R_S`, `y_S′ = ev(R_S′/(2R_S))·y_S` (from the `yᵢ`), and ADR 0013's per-term
    identity with `N(u) ≠ 0` from Q1 (`y_S ∉ C(x)`).
  - `g0`: `t := Σ ev(coordᵢ)·y_Sⁱ`; `checkParam` gives `X(t) = x`, `Y(t) = y_S` (ADR 0009's
    `checkParam_sound`, re-proved for this realization), so `t` is transcendental and `evalAt t` is a
    ring hom with `(evalAt t h)′ = evalAt t (h′)·t′`, `t′ = 1/X′(t)`;
    `checkTowerIntegral_sound_gen` along it, times `t′`.
- **Q4.** `integral`: Q2, then Q3 per component, summed. `notElementary`: suppose the source is
  elementary; Q2 and Q5 make the refuted component elementary in `L`; Q6 moves it to a realization
  of `compHyp inp n`: **the subfield `B = C⟮x, y_S⟯ ⊆ L` itself, as a
  `HypRealization (compHyp inp n) C B` via `restrictDifferential`** (v2, review L-1: H10 is stated
  for `C : Type` only, and Q4 is universe-polymorphic; generalizing H10 would edit `Risch/Hyp/`,
  T4). H8's chain (`not_anyConstants_B`, public, `Risch/Hyp/LogSound.lean`, taking exactly
  `checkRefute`'s checks) on the inconsistency vector contradicts it; `constantsAlgClosed` is
  copied for `SqRealization` into `Risch/Sqrt/`.
- **Q5.** H4's proof for `(ℤ/2)ᵏ`: the automorphisms `σ_J` (`yᵢ ↦ ±yᵢ`) exist since the `y_S` are a
  basis and commute with `′`; averaging Liouville forms over the characters. **The basis is the
  multiquadratic degree lemma** (`[L : C(x)] = 2ᵏ` from Q1's "no subset product is `a·f²`": the
  Kummer argument, induction on `k`, squares in a multiquadratic field), **S3's main cost** (v2,
  review L-2): it serves Q5 (the `σ_J`), Q6 (`Gal(L/B)`, trace and norm) and Q7 (each step a
  field; or one quotient `C(x)[Y₀…Y_{k−1}]/(Yᵢ² − Pᵢ)` shown to be a field by the same lemma). The
  library has no trace or norm machinery yet.
- **Q6.** The intermediate field `B = C⟮x, y_S⟯ ⊆ L` with **`restrictDifferential B hB`** (ADR 0004
  S6, `Risch/DifferentialAlgebra/Restrict.lean`, used through `letI`; `B` is not finite-dimensional
  over `C`, so Mathlib's instance does not apply) and `hB` from **`adjoin_deriv_mem`** (`x′ = 1`,
  `y_S′ = (R_S′/(2R_S))·y_S`) is a differential field isomorphic to any realization of `compHyp inp n`
  (both are `C(x)(√R_S)` with the unique extension of `d/dx`); trace and norm from `L` down to it
  carry a Liouville form; transport along the isomorphism. **No new definition** (the lead's answer
  (c)). *Detail:* `adjoin_deriv_mem` assumes `[Differential C] [DifferentialAlgebra C L]`; in a
  realization these are `C` with the zero derivation and `R.const`, built locally (`letI`), or
  `D`-stability of `C⟮x, y_S⟯` is proved directly from the two derivatives above.
- **Q7.** Iterated `AdjoinRoot` over `RatFunc C`, extending the derivation at each step (H10's
  construction, `k` times; independence keeps each step a field).
- **Q8.** By the definition. **Q9.** Q7, Q4 for both answers.

## Front-end rules (proposed)

1. **Products of roots stay products.** `√P₁·√P₂` is two roots; the run forms `y_S`. A written
   `√(P₁P₂)` is its own root, independent of `√P₁`, `√P₂` only if the radicands pass D4.
2. **ADR 0009's rule 1 on each radicand:** `√(s²·P) = s·√P` only for a positive rational `s`; a
   radicand with a denominator or a non-constant square factor is refused (branch-sensitive);
   2 corpus entries.
3. **Pairwise coprime radicands:** radicands sharing a factor (`√(x − 1)`, `√(1 − x²)`) are refused
   **because D4 requires pairwise coprime radicands**, not because they are dependent (they may be
   independent; v2, review M-1): 14 corpus entries. Rewriting to a coprime basis
   (`√(1 − x²) = √(1 − x)·√(1 + x)`) would be the branch-sensitive rewrite this ADR rejects. Genuinely
   dependent radicands (0 corpus entries) are refused too; a constant radicand is refused (ADR 0012's
   constants).
4. **The stored components** are computed by the front end (SymPy) and must equal the run's
   `toMQ` of the source (`checkSrcQ`); the numerical cross-check at 12 points (ADR 0009's rule 3)
   guards the translation from SymPy to `XYkExpr`, with each `√` on its principal branch.
5. **Component certificates** come from the existing producers: v1 (rational), ADR 0013's log
   producer and stage 2a's producer (on `compHyp`), ADR 0009's parametrization (on `compG0`). A
   stage-2a `integral` component (Hermite part `h`, solution `b`) is emitted as **`.log (h + b) []`**:
   `checkLog` accepts it, since `c_S = w′ + w·R_S′/(2R_S)` with `w = h + b` (v2, review N-1).

## Corpus impact

From the split-note's triage (untrusted; `notes/research/v2-sqrt-split/split_triage.py`), on the
1,204 square-root entries:

| predicted (stage) | Rubi elementary | Rubi special | Rubi: no result (`0`) |
|---|---|---|---|
| `integral` (S2) | **552** | 0 | 0 |
| refused by D4 or rule 2 (shared factors, branch-sensitive square factors; review M-1) | 15 | 0 | 0 |
| `notElementary` (S3) | 0 | **587** | **8** |
| refused (irrational residues: stage 2b-2 first) | 2 | 31 | 9 |

- **0 differences from Rubi** (rule 14; T3). The 8 `notElementary` with no Rubi result are single
  genus-1 radicals `√(Q₁Q₂)` (1.2.1.5 lines 273, 302–304, 309–312); they would be proved where Rubi
  returns nothing.
- **Components** (the triage's, before M-1's 15): 559 genus 0 (`g0` certificates), 15 on `y² = P`
  integral (7 stage 2a, emitted as `.log (h + b) []`; 8 log form), 595 refuted by stage 2a, 23
  rational.
- **The 15 refused** (review M-1, `~/scratch/review-adr16/corpus/rules_vs_triage.py`): 2 by rule 2
  (1.2.1.5:43 `√(1 + 2x + x²)/√(1 + x²)`, 1.3.2:1285 `√(1 + 1/x)/√(1 − x²)`) and 14 with shared
  factors (one overlapping), e.g. 1.2.1.2:1426 `1/(√(x − 1)·√(1 − x²))`, 1.3.2:1527–1559. All are
  Rubi elementary and already in ADRs 0009/0010's class when written as one radical.
- **Rubi's `0`** is "no result" in every runner since `rubi-zero-noresult` (gated with this draft).

## What changes for users

- A new entry point, `rischSq`: `integral` with the printed antiderivative (the components'
  antiderivatives, each in its own `y_S`), or a proved `notElementary` (S3), or a refusal.
- No existing entry point or signed-off statement changes.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; checklist; review; **sign-off** | ~450 (draft + tests, done) | — | low |
| **S1** | D1–D9 verbatim in `Risch/Sqrt/`; Q1, Q2; the log-form identity for any non-constant squarefree `R_S` (re-proved in `Risch/Sqrt/`); Appendix B as `Test/SqChecks.lean` | 700–1,500 | **3 days** | low |
| **S2** | Q3 (all four kinds; `g0` reuses `Risch/G0/Param.lean`'s realization-free `IsParam` lemmas), Q4's `integral` case, Q4′, Q8 (the review's proof, `~/scratch/review-adr16/w/Q8.lean`, with attribution); the front end, producer glue, runner, `Test/SqCorpus*.lean` for the 552 | 600–1,500 (+ Python 500–900) | **3 days** | low–medium |
| **S3** | **the multiquadratic degree lemma** (S3's main cost, L-2); Q5 (the `σ_J`), Q6 (the subfield `B` via `restrictDifferential`, trace and norm, transport), Q7, Q4's `notElementary` case (with `B` as the component's realization, L-1), Q9; the 587 + 8 | 2,000–5,000 | **8 days** | **medium–high** |
| **S4** | README, build log, corpus results | — | 1 day | low |

- **Total Lean: 3,300–8,000 lines; caps sum to 15 working days.**
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, a new `Differential`
    instance (S3's subfield uses the existing `restrictDifferential`; if that does not serve, stop),
    or a change to a signed-off definition or statement of ADRs 0009–0013 or F3: stop and report.
    **Not a new instance** (v2, review N-2): Q6's local `letI : Differential C := ⟨0⟩` (with
    `DifferentialAlgebra C L` from `R.const`), used only inside the proof to apply
    `adjoin_deriv_mem`.
  - **T2 (a false statement).** If any of Q1–Q9 is false as stated, stop and report the
    counterexample.
  - **T3 (rule 14).** Any `integral` against Rubi special, `notElementary` against Rubi elementary,
    or other difference: stop.
  - **T4 (`Risch/Hyp/`).** If a proof needs a change in `Risch/Hyp/` (ADR 0015 works next to it),
    stop and report; copy the lemma into `Risch/Sqrt/` instead where possible.
  - **T5 (S3 cost; v2: all of S3, review L-2).** If S3 as a whole (the degree lemma, Q5–Q7, Q4's
    `notElementary`, Q9) passes 5,000 lines or its 8-day cap, stop with options (state Q4's
    `notElementary` for realizations built by Q7 only; restrict to `k = 2`; or a direct H5/H8 proof
    on `L`).
  - **T6 (memory, time).** Each new test file's time and peak memory before gating, against the
    6,144 MB cap.
  - **T7 (reach; v2: 552, review M-1).** Stop if S2 answers fewer than 552 `integral` or S3 fewer than
    587 `notElementary`.

## Questions for the lead

1. **Stage split:** merge S1–S2 (`integral`, no new theory) before S3, or build S1–S3 as one
   milestone?
2. **The `g0` kind** reuses ADR 0009's checks on a computed height-0 input (`compG0`) rather than
   calling `rischG0With` (whose input needs a tower and a stored integrand). Accept the direct check?
3. **Q6's subfield** needs a `Differential` instance on an intermediate field (T1). Acceptable in
   S3, or prefer stating Q4's `notElementary` only for realizations built by Q7 (no subfield)?

**The lead's answers (2026-11-10):**
1. **(a)** Yes: S1–S2 merge before S3 (a milestone through `gate_merge.sh` after S2).
2. **(b)** The direct `g0` check is acceptable, provided the new soundness statement gives F3's
   certificate identity and mutants show those checks are load-bearing. *As drafted:* Q4's
   `integral` meaning is F3's form (the source equals the sum of the components' certified
   derivatives, `compVal`; the `g0` case is `certValAt`, v1's identity read at `t = coord(x, y_S)`),
   and Q3 states each component's identity. **Load-bearing checks** (mutation table): dropping
   `checkParam` (A8) or the `X′` factor (A9) is caught by guards; the `deg ≤ 2` check (A7) is
   implied by `checkParam`. *Statement level (our reading; for the review):* without `checkParam`,
   Q3's `g0` case is false (the guard's wrong parametrization `X = t`, `Y = 1` gives
   `compVal = certValAt` of `∫ dt/(1 − t²)` at `t = coord(x, y_S)`, not `1/(1 − x²)·y_S`); without
   `X′`, it is false by the factor `X′(t)`.
3. **(c)** `Risch/DifferentialAlgebra/Restrict.lean` already provides it: `restrictDifferential`
   (a reducible `def`, used through `letI`) with `adjoin_deriv_mem` for `D`-stability. Q6 reuses it;
   **no new definition** (Q6's sketch and T1 updated).

## Follow-ups

- **F1 (factor-basis independence; review M-1 option (b), recorded 2026-11-10, the lead).**
  Generalize D4 to a factor-basis certificate: `Pᵢ = cᵢ·∏ⱼ Bⱼ^{eᵢⱼ}` with the `Bⱼ` squarefree and
  pairwise coprime (Bézout pairs), checked by exact multiplication, and the exponent rows
  independent over `𝔽₂`; the run then passes `compHyp`/`compG0` the squarefree part `R′_S` with
  `c_S·s_S`. It would answer the 14 shared-factor entries; it changes D4, D5 and Q1 and needs its
  own review. Not done here.

## Changes in v2 (the review's findings; `notes/reviews/2026-11-10-adr16.md`)

- **H-1:** Q1 has `ha : a ≠ 0` (it was false with `a = f = 0`; the review's `w/W2.lean`).
- **M-1 (option (a)):** the corpus is 552 `integral` plus 15 refused (D4, rule 2); T7 at 552; rule 3
  reworded (shared factors are refused because D4 needs pairwise coprime radicands, not because they
  are dependent); option (b) recorded as follow-up F1.
- **M-2:** the review's two KEEP guards (M18: `checkAllComps` without its length check); M18, and the
  review's equivalent M19 and M20, in the mutation table.
- **L-1:** Q4's `notElementary` uses the subfield `B = C⟮x, y_S⟯` as the component's
  `HypRealization` via `restrictDifferential` (no H10, within T4).
- **L-2:** the multiquadratic degree lemma named as S3's main cost; T5 covers all of S3; S3's estimate
  revised (2,000–5,000 lines, 8 days).
- **L-3:** the mutation table says which statement each check protects; A7 is "equivalent at both
  levels".
- **N-1:** rule 5: stage-2a `integral` components are emitted as `.log (h + b) []`.
- **N-2:** T1: Q6's local `Differential C := ⟨0⟩` is not a new instance.
- **N-3:** the failure-site check's name-only limit is recorded (checklist item 7).
- **N-4:** five KEEP guards (A1, A8, A11, A14, M18).
- **Build note:** S2 adopts the review's proof of Q8 (`~/scratch/review-adr16/w/Q8.lean`), with
  attribution.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `P` (radicands), `src` | `SqInput` | problem data (the front end's) | `toMQ P src`; every `R_S = radProd P n` |
| `comps` | `SqInput` | problem data, **tied to the source** by `checkSrcQ` | each component problem `compHyp inp n` (`R_S`, `c_S`), `compG0 inp n coord` |
| `indep` (Bézout pairs) | `SqCert` | witness | `checkIndep`: `s·P + t·P′ = 1`, `u·Pᵢ + v·Pⱼ = 1` |
| `comps` (component certificates) | `SqCert` | witnesses | `checkComp` on the computed component |
| `coord`, `X`, `Y` (`g0`) | `CompCert` | witnesses (the parametrization) | `checkParam` on `compG0`; the transformed integrand `c_S(X)·Y·X′` |
| `refute` (`n`, stage-2a certificate) | `SqCert` | witness | `checkRefute` on `compHyp inp n` |

The component problems are never supplied: the radicand and the integrand of each come from `P`
and the stored `comps` (tied to the source), and `compG0`'s other fields are not read by
`checkParam`. `notElementary` cites a component index; Q4's statement says which problem that is
(`compHyp inp n`, computed).

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | test |
|---|---|---|
| no component certificates (`comps = []`) | `componentRejected` (or the refutation); `checkAllComps`'s length check | two guards; **KEEP** (kills M18, review M-2) |
| no radicand (`P = []`) | `checkIndep` false (`notIndependent`) | guard |
| a square radicand (`x²`), a constant radicand (`2`), a shared factor (`x`, `x² + x`, honest Bézout pairs), a non-polynomial (`1/x`) | `checkIndep` false | four guards; **KEEP** the shared-factor one (kills A1) |
| a zero component | `.zero` accepted only when `c_S = 0` | two guards (kills A15) |
| an inverse of `0` | `mqInv?` gives `none` | guard |
| a root index out of range; a short component list | `toMQ` `none`; `checkSrcQ` false | two guards |
| stored components not the source | `sourceMismatch` | two guards |
| a genus-0 certificate on a genus-1 component | rejected (`checkParam` has no rational parametrization; and `deg ≤ 2`) | guard |
| a wrong parametrization whose transformed integrand v1 integrates | rejected by `checkParam` | guard; **KEEP** (kills A8) |
| a refutation of `S = ∅`, of a degree-1 component, by a solution witness, by a zero vector | rejected | four guards; **KEEP** the solution-witness one on an elementary component (kills A11) |
| a forged inconsistency vector on an elementary component | rejected | guard |
| a rational certificate at a non-empty index | rejected | guard; **KEEP** (kills A14) |
| certified components and a refutation offered together | `integral` (components first); Q9 says both cannot pass | guard |
| characteristic `p`; the zero derivation | out (`CharZero C`; `x′ = 1`) | — |
| **outside the call-site shape** (Q3 for any certificate, not only the producer's; Q5 for any element) | *our reading*: Q3 holds for any certificate passing `checkComp` (each case is an identity in `ℚ(x)` read through a ring hom); Q5 is stated for the components the run computes | the forgeries above |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `notIndependent` | `[1 − x, 1 + x]`, `[x, x² + 1]` with their Bézout pairs |
| `sourceMismatch` | `1/(√(1 − x)√(1 + x))`, `(√(x³ + x))′` written with `√x·√(x² + 1)`, `1/(√x√(x² + 1))`, `1/(√x + √(x + 1))` |
| `componentRejected` | the `g0` certificate (v1's own, through `risch`), the log form `w = 1`, the zero and rational certificates, the refutation `incons [1]` |
| `noCertificate` | every test with a producer |

### 4. No unstated signatures

`checkIndep` (Q1), `toMQ`/`checkSrcQ` (Q2), `checkComp` and its kinds (Q3), `checkRefute` and
`rischSq` (Q4, Q8, Q9), `split` (Q5), the descent (Q6), `SqRealization` (Q7). `compHyp`/`compG0`
are used only through `checkComp`/`checkRefute` (Q3, Q4).

### 5. Path coverage

`rischSq` has the exits `integral`, `notElementary`, `refused {noCertificate, notIndependent,
sourceMismatch, componentRejected}`; each is reached by a test. **End-to-end path tests:**
- `∫ dx/(√(1 − x)·√(1 + x))` (`arcsin x`): `toMQ` gives the one component `1/(1 − x²)·y_{0,1}`;
  `y² = 1 − x²` is parametrized by `x = 2t/(1 + t²)`; the transformed integrand `2/(1 + t²)`; v1's
  certificate (from `risch`); answer `integral`.
- `∫ dx/(√x·√(x² + 1))`: the component `dx/√(x³ + x)`; stage 2a's `incons [1]`; answer
  `notElementary` (its meaning is S3's).

The README has no claim about either yet (S4 writes them).

### 6. Stand-ins

The certificates in Appendix B are written by hand from known identities, except the `g0` ones,
which are v1's own (`risch`). S2 re-runs the path tests with the front end's and producers' output
before signing off completeness.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the stored components not the source | an answer about another integrand | `SqRealization.srcVal_eq`, `rischSq_sound` |
| the multiquadratic product or inverse wrong | a source decomposed wrongly | `SqRealization.srcVal_eq` (the inverse is checked) |
| dependent radicands (a subset product a square) | components that are not independent; Lemma A false | `checkIndep_sound`, `split_iff` |
| a component's certificate for another component (index) | an uncertified component | `checkComp_identity` |
| the log form's odd part wrong (ADR 0013's `logOdd`) on a component | a wrong antiderivative | `checkComp_identity` |
| the genus-0 parametrization or the `X′` factor wrong | an antiderivative of `c dt` for `c dx` | `checkComp_identity` |
| a refutation of a component that is elementary | `notElementary` for an elementary source | `rischSq_sound`, `descend` |
| the refuted component not elementary while the source is (splitting false) | `notElementary` for an elementary source | `split_iff` |
| `HasElementaryIntegral` lost | a weaker headline | `rischSq_hasElementaryIntegral` |
| realizations do not exist (vacuous meaning) | every statement true | `exists_sqRealization` |
| `integral` and `notElementary` for one input | two answers | `sq_consistent` |
| a refusal reported for the wrong reason | a misleading reason | `rischSq_refused_iff` |

**Known limit** (review N-3): `check_failure_sites.py` checks names only. In v1 its "dependent
radicands" row passed while citing the then-false Q1 (H-1); that a statement excludes its row's
failure is the review's to check (its witnesses `w/W1–W3.lean` did, for the rows on Q3, Q4).

`check_failure_sites.py` output:

```
ok   row the stored components not the source: SqRealization.srcVal_eq, rischSq_sound
ok   row the multiquadratic product or inverse wrong: SqRealization.srcVal_eq
ok   row dependent radicands (a subset product a square): checkIndep_sound, split_iff
ok   row a component's certificate for another component (index): checkComp_identity
ok   row the log form's odd part wrong (ADR 0013's `logOdd`) on a component: checkComp_identity
ok   row the genus-0 parametrization or the `X′` factor wrong: checkComp_identity
ok   row a refutation of a component that is elementary: rischSq_sound, descend
ok   row the refuted component not elementary while the source is (splitting false): split_iff
ok   row `HasElementaryIntegral` lost: rischSq_hasElementaryIntegral
ok   row realizations do not exist (vacuous meaning): exists_sqRealization
ok   row `integral` and `notElementary` for one input: sq_consistent
ok   row a refusal reported for the wrong reason: rischSq_refused_iff
failure-site check passed (12 rows, draft /home/claude/scratch/adr16/Draft.lean)
exit=0
```

Negative control (`sq_consistent` replaced by `sq_bogus` in `~/scratch/adr16/AdrMut.md`):

```
FAIL row `integral` and `notElementary` for one input: names no theorem/lemma of the draft; undeclared: sq_bogus
exit=1
```

### Mutation controls

`python3 ~/scratch/adr16/mutate.py`: each mutant of `Draft.lean`, compiled with Appendix B. "Protects"
names the statement that the check keeps true (v2, review L-3; the review machine-checked each with a
falsifying model, `~/scratch/review-adr16/w/W1–W3.lean`).

| mutant | what | protects | guards failing |
|---|---|---|---|
| A1 | checkIndep without pairwise coprimality | Q3, Q4 (a vanishing-norm log certificate on dependent radicands) | 1 (**KEEP**) |
| A2 | checkIndep without the squarefree identity | Q3, Q4 | 1 |
| A3 | checkIndep without non-constant | Q1 only (Q3/Q4 survive a constant radicand; refused by rule 3) | 1 |
| A4 | mqMul without the R_{S∩T} factor | Q2, Q4 | 11 |
| A5 | checkSrcQ without the length check | — | equivalent: every `toMQ` output has `2ᵏ` entries, so the equality forces the length |
| A6 | checkComp log without n != 0 | Q3, Q4 | 1 |
| A7 | checkComp g0 without deg <= 2 | — | **equivalent at both levels** (review L-3): `checkParam` with checked independence forces genus 0, and Q3's `g0` proof needs only `checkParam` |
| A8 | checkComp g0 without checkParam | Q3, Q4 (the g0 identity) | 1 (**KEEP**) |
| A9 | g0 integrand without X' | Q3, Q4 (the g0 identity) | 2 |
| A10 | checkRefute without deg >= 3 | — | equivalent: `checkCurve` (inside `checkRefute`) requires `deg ≥ 3` |
| A11 | checkRefute without incons | Q4 (`notElementary`) | 1 (**KEEP**) |
| A12 | checkRefute without n != 0 | — | equivalent: `R_∅ = 1` has degree 0 |
| A13 | mqInv? unchecked | — | equivalent: the norm is in index 0 for any radicands, so the checked inverse never fails (the review's `w/A13.lean`, 280 inputs); the check is what Q2's proof uses |
| A14 | checkComp rat without n == 0 | Q3, Q4 | 1 (**KEEP**) |
| A15 | checkComp zero accepts anything | Q3, Q4 | 2 |
| A16 | the run skips checkSrcQ | Q4 | 1 |
| A17 | the run skips checkIndep | Q3, Q4 | 1 |
| M18 | checkAllComps without the length check | Q4 (`integral` with no certificates) | 2 (**KEEP**, the review's) |
| M19 | checkRefute without n < 2^k | — | equivalent (review): out of range, `c = 0`, which `not_anyConstants_B` cannot refute on a checked curve |
| M20 | checkComp g0 without n != 0 | — | equivalent (review): `R_∅ = 1` forces `Y = ±1`, so `coord(X, Y) ≠ t` when `degX X = 2` |

13 of 20 caught; the other 7 are equivalent (each check implied by another, or by mathematics), kept
as defensive checks. Five were killed only by guards added for them (KEEP: A1, A8, A11, A14, M18;
review N-4).

## Commands run (2026-11-10, draft v2)

- `cat Draft.lean Tests.lean > Check.lean; lake env lean Check.lean` (worktree at `origin/main`
  `2ac80e1`+): 0 errors, 10 `sorry` warnings (Q1–Q9 with Q4′), all 51 guards pass; 3.35 s, 3.47 GB peak
  (`/usr/bin/time`, under the gate lock).
- `python3 ~/scratch/adr16/mutate.py`: 13 of 20 caught, 7 equivalent (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr16/Draft.lean`: passed, 12 rows; the negative control fails.
- The review's corpus check (`rules_vs_triage.py`): 15 entries refused by D4 or rule 2 (M-1).

## Appendix A: the Lean draft (`~/scratch/adr16/Draft.lean`, verbatim; draft v2)

```lean
import Risch

/-!
# ADR 0016 draft v2: several square roots by symmetry splitting

Definitions D1–D9 for sign-off and statements Q1–Q9 as sketches (`sorry`: proofs are stages
S1–S4). An integrand in `x` and `k` square roots `yᵢ = √Pᵢ` (`Pᵢ ∈ ℚ[x]`, squarefree, pairwise
coprime, non-constant: independent) is written by the run as `Σ_S c_S·y_S` (`y_S = ∏_{i∈S} yᵢ`,
`c_S ∈ ℚ(x)`, `S` a bitmask) and checked against the source (`checkSrcQ`). Each component
`c_S·y_S` is a single-radical problem `y_S² = R_S = ∏_{i∈S} Pᵢ`.
- **`integral` (stage 1):** every component has a certificate whose identity is checked in `ℚ(x)`
  (rational: v1's `checkTowerIntegral`; a log form on `y_S² = R_S`: ADR 0013's `checkLog`; genus 0:
  ADR 0009's parametrization and v1's certificate in `t`); the meaning is the sum of the
  identities, read in the realization (F3's form).
- **`notElementary` (stage 2):** one component on `y_S² = R_S`, `deg R_S ≥ 3`, refuted by stage 2a's
  checks (an inconsistency vector); the meaning needs Lemma A (splitting) and Lemma B (descent).
New files only; no change to `Risch/Hyp/` (stage 2b-2 works there, ADR 0015).
-/

universe u

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-! ## D1: the source -/

/-- **D1.** A source expression in `x` and the square roots `y i` (0-based), with rational
constants. -/
inductive XYkExpr where
  | x
  | y (i : ℕ)
  | rat (q : ℚ)
  | add (a b : XYkExpr)
  | neg (a : XYkExpr)
  | mul (a b : XYkExpr)
  | inv (a : XYkExpr)
  | pow (a : XYkExpr) (k : ℕ)
  deriving Repr, Inhabited

/-- **D1.** Its value, given `x` and the roots. -/
def XYkExpr.eval {L : Type u} [Field L] (x : L) (y : ℕ → L) : XYkExpr → L
  | .x => x
  | .y i => y i
  | .rat q => (q : L)
  | .add a b => a.eval x y + b.eval x y
  | .neg a => -a.eval x y
  | .mul a b => a.eval x y * b.eval x y
  | .inv a => (a.eval x y)⁻¹
  | .pow a k => a.eval x y ^ k

/-! ## D2: the input -/

/-- **D2.** The problem: the radicands `P` (`yᵢ² = Pᵢ`), the user's source, and the stored
components `comps` (index `n` = the bitmask of `S`; length `2ᵏ`). All problem data, written by an
untrusted front end; `checkSrcQ` ties `comps` to the source. -/
structure SqInput where
  P : List (Lvl 0)
  src : XYkExpr
  comps : List (Lvl 0)

/-! ## D3: the multiquadratic algebra (bitmask indices) and the source check -/

/-- `R_S = ∏_{i ∈ S} Pᵢ` for the bitmask `n`. -/
def radProd (P : List (Lvl 0)) (n : ℕ) : Lvl 0 :=
  ((List.range P.length).map fun i => if n.testBit i then P.getD i 1 else 1).prod

/-- The `n`-th component (`0` beyond the list). -/
def mqGet (u : List (Lvl 0)) (n : ℕ) : Lvl 0 := u.getD n 0

/-- **D3.** The product in `ℚ(x)[y₁ … y_k]/(yᵢ² − Pᵢ)`: `y_S·y_T = R_{S∩T}·y_{S△T}`. -/
def mqMul (P u v : List (Lvl 0)) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n =>
    ((List.range (2 ^ P.length)).map fun a =>
      mqGet u a * mqGet v (a ^^^ n) * radProd P (a &&& (a ^^^ n))).sum

/-- A constant `c` (index 0). -/
def mqConst (P : List (Lvl 0)) (c : Lvl 0) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n => if n = 0 then c else 0

/-- `yᵢ`. -/
def mqY (P : List (Lvl 0)) (i : ℕ) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n => if n = 2 ^ i then 1 else 0

/-- The number of set bits. -/
def popc (n : ℕ) : ℕ := (List.range (n.log2 + 1)).countP (n.testBit ·)

/-- The conjugate by `yᵢ ↦ −yᵢ` for `i ∈ J`. -/
def mqConj (J : ℕ) (u : List (Lvl 0)) : List (Lvl 0) :=
  u.mapIdx fun a c => if popc (a &&& J) % 2 = 1 then -c else c

/-- **D3.** The inverse, through the conjugates and the norm, **checked**: `none` unless
`u · v = 1` holds (so no Galois theory is needed for soundness). -/
def mqInv? (P u : List (Lvl 0)) : Option (List (Lvl 0)) :=
  let prod := (List.range (2 ^ P.length - 1)).foldl (fun acc j => mqMul P acc (mqConj (j + 1) u))
    (mqConst P 1)
  let nrm := mqGet (mqMul P u prod) 0
  if nrm = 0 then none else
    let v := prod.map (· / nrm)
    if mqMul P u v = mqConst P 1 then some v else none

/-- **D3.** A source expression in the basis `{y_S}`; `none` on an out-of-range root or an
inverse that fails its check. -/
def toMQ (P : List (Lvl 0)) : XYkExpr → Option (List (Lvl 0))
  | .x => some (mqConst P (Lvl.x 0))
  | .y i => if i < P.length then some (mqY P i) else none
  | .rat q => some (mqConst P (q : Lvl 0))
  | .add a b => do
      let u ← toMQ P a; let v ← toMQ P b
      pure ((List.range (2 ^ P.length)).map fun n => mqGet u n + mqGet v n)
  | .neg a => do let u ← toMQ P a; pure (u.map (- ·))
  | .mul a b => do pure (mqMul P (← toMQ P a) (← toMQ P b))
  | .inv a => do mqInv? P (← toMQ P a)
  | .pow a k => do
      let u ← toMQ P a
      pure ((List.range k).foldl (fun acc _ => mqMul P acc u) (mqConst P 1))

/-- **D3.** The source check: the stored components are the source, in the basis `{y_S}`. -/
def checkSrcQ (inp : SqInput) : Bool :=
  inp.comps.length == 2 ^ inp.P.length &&
  match toMQ inp.P inp.src with
  | some u => decide (u = inp.comps)
  | none => false

/-! ## D4: independence -/

/-- **D4.** The independence witness: Bézout pairs for `gcd(Pᵢ, Pᵢ′) = 1` (squarefree) and for
`gcd(Pᵢ, Pⱼ) = 1`, `i < j` (pairwise coprime), in the order of `pairs`. -/
structure IndepCert where
  sq : List (Lvl 0 × Lvl 0)
  cop : List (Lvl 0 × Lvl 0)

/-- The pairs `i < j`. -/
def pairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i => ((List.range k).filter (i < ·)).map fun j => (i, j)

/-- **D4.** Squarefree, non-constant, pairwise coprime polynomial radicands (`k ≥ 1`). Then every
`R_S`, `S ≠ ∅`, is a squarefree non-constant polynomial, so no subset product is a constant times
a square (Q1). -/
def checkIndep (P : List (Lvl 0)) (c : IndepCert) : Bool :=
  decide (1 ≤ P.length) && c.sq.length == P.length && c.cop.length == (pairs P.length).length &&
  (P.zip c.sq).all (fun q => isPoly q.1 && decide (1 ≤ pdeg q.1) && isPoly q.2.1 && isPoly q.2.2 &&
    decide (q.2.1 * q.1 + q.2.2 * D0 q.1 = 1)) &&
  ((pairs P.length).zip c.cop).all (fun q => isPoly q.2.1 && isPoly q.2.2 &&
    decide (q.2.1 * P.getD q.1.1 1 + q.2.2 * P.getD q.1.2 1 = 1))

/-! ## D5: component certificates -/

/-- **D5.** A component's certificate (witnesses only; each check computes the component from
the stored `comps` and `P`). -/
inductive CompCert where
  /-- `c_S = 0`. -/
  | zero
  /-- `S = ∅`: v1's rational certificate for `c_∅`. -/
  | rat (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0))
  /-- A log form on `y_S² = R_S` (ADR 0013's, any degree): `c_S = w′ + w·R′/(2R) + Σ c·logOdd`. -/
  | log (w : Lvl 0) (logs : List LogTerm)
  /-- Genus 0 (`deg R_S ≤ 2`): ADR 0009's parametrization `x = X(t)`, `y_S = Y(t)`, coordinate
  `t = Σ coord[i]·y_Sⁱ`, and v1's certificate for `g = c_S(X)·Y·X′` in `t`. -/
  | g0 (X Y : Lvl 0) (coord : List (Lvl 0)) (v : Lvl 0) (logs : List (ℚ × Lvl 0))
      (roots : List (RootSumX 0))

/-- The component problem `y_S² = R_S` with integrand `c_S·y_S`, as an ADR 0011 input (its
source is not read by the checks used here). -/
def compHyp (inp : SqInput) (n : ℕ) : HypInput :=
  ⟨radProd inp.P n, .rat 0, 0, mqGet inp.comps n⟩

/-- The genus-0 component problem, as an ADR 0009 input at height 0 (only `n`, `a`, `coord` are
read by `checkParam`). -/
def compG0 (inp : SqInput) (n : ℕ) (coord : List (Lvl 0)) : G0Input :=
  ⟨2, radProd inp.P n, coord, ⟨[], .rat 0⟩, 0, Tower.base, 0⟩

/-- **D5.** The check of one component's certificate. -/
def checkComp (inp : SqInput) (n : ℕ) : CompCert → Bool
  | .zero => decide (mqGet inp.comps n = 0)
  | .rat v logs roots => n == 0 && checkTowerIntegral Tower.base (mqGet inp.comps 0) ⟨v, logs, roots⟩
  | .log w logs => n != 0 && checkLog (compHyp inp n) ⟨0, 0, w, logs⟩
  | .g0 X Y coord v logs roots => n != 0 && decide (pdeg (radProd inp.P n) ≤ 2) &&
      checkParam (compG0 inp n coord) ⟨X, Y⟩ &&
      checkTowerIntegral Tower.base (subst X (mqGet inp.comps n) * Y * D0 X) ⟨v, logs, roots⟩

/-! ## D6–D7: the witness, the answer, the run -/

/-- **D6.** The witness: independence, one certificate per component (in index order), and an
optional refutation (a component index and a stage-2a certificate with an inconsistency vector
for `compHyp inp n`). -/
structure SqCert where
  indep : IndepCert
  comps : List CompCert
  refute : Option (ℕ × HypCert)

/-- **D6.** Every component certified. -/
def checkAllComps (inp : SqInput) (c : SqCert) : Bool :=
  c.comps.length == 2 ^ inp.P.length && (c.comps.zipIdx.all fun p => checkComp inp p.2 p.1)

/-- **D6.** The refutation: a non-empty `S` with `deg R_S ≥ 3`, and stage 2a's checks (H8's,
without the source check) with an inconsistency vector on `compHyp inp n`. -/
def checkRefute (inp : SqInput) : ℕ × HypCert → Bool
  | (n, c₂) => n != 0 && decide (n < 2 ^ inp.P.length) &&
      decide (3 ≤ pdeg (radProd inp.P n)) &&
      (let r := compHyp inp n
       checkCurve r c₂ && isPoly (crOf r c₂) && checkInf r c₂ && checkLin r c₂ &&
       match c₂.lin with | .incons _ => true | .sol _ => false)

/-- Why `rischSq` refused (claims nothing). -/
inductive SqRefuse where
  | noCertificate
  | notIndependent
  | sourceMismatch
  | componentRejected
  deriving DecidableEq, Repr

/-- **D6.** The answer. -/
inductive SqResult (inp : SqInput) where
  | integral (c : SqCert)
      (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true)
  | notElementary (c : SqCert) (r : ℕ × HypCert)
      (h : checkIndep inp.P c.indep && checkSrcQ inp && checkRefute inp r = true)
  | refused (why : SqRefuse)

/-- **D7.** The run, for any (untrusted) producer. -/
def rischSq (prod : SqInput → Option SqCert) (inp : SqInput) : SqResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hi : checkIndep inp.P c.indep = true then
      if hs : checkSrcQ inp = true then
        if ha : checkAllComps inp c = true then .integral c (by simp [hi, hs, ha])
        else match c.refute with
          | some r => if hr : checkRefute inp r = true then .notElementary c r (by simp [hi, hs, hr])
              else .refused .componentRejected
          | none => .refused .componentRejected
      else .refused .sourceMismatch
    else .refused .notIndependent

/-! ## D8–D9: realizations and meaning -/

/-- **D8.** A realization: `x′ = 1`, `yᵢ² = Pᵢ(x)` for `i < k`, constants `C`,
`L = C(x, y₀, …, y_{k−1})`. -/
structure SqRealization (inp : SqInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : ℕ → L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : ∀ i < inp.P.length, y i ^ 2 = ev (inp.P.getD i 1)
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ (fun i => y i) '' {i | i < inp.P.length}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source's value. -/
def SqRealization.srcVal {inp : SqInput} (R : SqRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y

/-- `y_S`. -/
def SqRealization.yS {inp : SqInput} (R : SqRealization inp C L) (n : ℕ) : L :=
  ((List.range inp.P.length).map fun i => if n.testBit i then R.y i else 1).prod

/-- A rational function of `t` evaluated at `z` (numerator over denominator; `0` on a vanishing
denominator). -/
noncomputable def evalAt (C : Type u) [Field C] [CharZero C] [Algebra C L] (z : L) (g : Lvl 0) :
    L :=
  (show Frac ℚ from g).1.num.eval₂ ((algebraMap C L).comp (algebraMap ℚ C)) z /
    (show Frac ℚ from g).1.den.eval₂ ((algebraMap C L).comp (algebraMap ℚ C)) z

/-- v1's certificate read at `t = z` with `L`'s derivation (F3's `certVal`, along `evalAt z`;
root sums over the distinct roots in `C`). -/
noncomputable def certValAt (C : Type u) [Field C] [CharZero C] [Algebra C L] (z : L)
    (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) : L :=
  letI := Classical.decEq C
  (evalAt C z v)′ +
    (logs.map fun cu => algebraMap C L (cu.1 : C) * Differential.logDeriv (evalAt C z cu.2)).sum +
    (roots.map fun rs =>
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          ((CompPoly.CPolynomial.toPoly rs.S).sum fun j a => evalAt C z a * algebraMap C L α ^ j)).sum

/-- **D9.** A component certificate's value in a realization: the derivative of its
antiderivative (the certificate's identity read in `L`). -/
noncomputable def SqRealization.compVal {inp : SqInput} (R : SqRealization inp C L) (n : ℕ) :
    CompCert → L
  | .zero => 0
  | .rat v logs roots => certVal C R.ev (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0)
  | .log w logs => (R.ev w * R.yS n)′ +
      (logs.map fun l => ((l.c : ℚ) : L) *
        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.yS n) -
          Differential.logDeriv (R.ev l.a - R.ev l.b * R.yS n))).sum
  | .g0 _ _ coord v logs roots =>
      certValAt C ((coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum) v logs roots

/-- **D9.** What an answer means. `integral`: the source is the sum of the components' certified
derivatives (F3's form; `HasElementaryIntegral` is the corollary Q4′). `notElementary`: no
elementary integral, with any constants. Refusals claim nothing. -/
def SqResult.Holds {inp : SqInput} (R : SqRealization inp C L) : SqResult inp → Prop
  | .integral c _ =>
      R.srcVal = (c.comps.zipIdx.map fun p => R.compVal p.2 p.1).sum
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-! ## Statements (sketches; `sorry` until S1–S4) -/

/-- **Q1 (independence).** Checked radicands: every non-empty subset product is a squarefree,
non-constant polynomial, hence not a non-zero constant times a square in `K(x)`, for any field `K`
of characteristic 0 (v2, review H-1: `a ≠ 0`). -/
theorem checkIndep_sound {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < 2 ^ P.length) (K : Type) [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    f ^ 2 ≠ RatFunc.C a * iota (C := K) (radProd P n) := by
  sorry

/-- **Q2 (the source check).** With `checkSrcQ`, the source is `Σ_S ev(c_S)·y_S` in every
realization. -/
theorem SqRealization.srcVal_eq {inp : SqInput} (R : SqRealization inp C L)
    (hs : checkSrcQ inp = true) :
    R.srcVal = ((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum := by
  sorry

/-- **Q3 (a component's identity).** With independence and a checked component certificate, the
component is its certificate's derivative, in every realization. -/
theorem checkComp_identity {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    {n : ℕ} (hn : n < 2 ^ inp.P.length) {cc : CompCert} (hc : checkComp inp n cc = true)
    (R : SqRealization inp C L) :
    R.ev (mqGet inp.comps n) * R.yS n = R.compVal n cc := by
  sorry

/-- **Q4 (soundness).** Every answer holds in every realization, for every producer. -/
theorem rischSq_sound (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) : (rischSq prod inp).Holds R := by
  sorry

/-- **Q4′ (the corollary).** An `integral` answer gives an elementary integral of the source. -/
theorem rischSq_hasElementaryIntegral (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) {c : SqCert}
    {h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true}
    (he : rischSq prod inp = .integral c h) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **Q5 (Lemma A, splitting).** With independence, the source has an elementary integral (any
constants) iff every component does. -/
theorem split_iff {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (R : SqRealization inp C L) :
    HasElementaryIntegralAnyConstants L
        (((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum) ↔
      ∀ n < 2 ^ inp.P.length,
        HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n) := by
  sorry

/-- **Q6 (Lemma B, descent).** With independence, a component with an elementary integral in a
realization of the input has one in every realization of its own problem (`compHyp`). -/
theorem descend {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) (R : SqRealization inp C L)
    (h : HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n))
    {L' : Type u} [Field L'] [Differential L'] [Algebra C L'] (R' : HypRealization (compHyp inp n) C L') :
    HasElementaryIntegralAnyConstants L' (R'.ev (mqGet inp.comps n) * R'.y) := by
  sorry

/-- **Q7 (non-vacuity).** Checked independence gives realizations over every algebraically closed
`C` of characteristic 0. -/
theorem exists_sqRealization {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SqRealization inp C L) := by
  sorry

/-- **Q8 (refusals).** Each refusal reason occurs exactly when the checks fail in order. -/
theorem rischSq_refused_iff (prod : SqInput → Option SqCert) (inp : SqInput) :
    (rischSq prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSq prod inp = .refused .notIndependent ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = false) ∧
    (rischSq prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = false) ∧
    (rischSq prod inp = .refused .componentRejected ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = true ∧
        checkAllComps inp c = false ∧ ∀ r, c.refute = some r → checkRefute inp r = false) := by
  sorry

/-- **Q9 (no contradictory certificates).** Certified components and a checked refutation never
coexist for one input. -/
theorem sq_consistent {inp : SqInput} {c₁ c₂ : SqCert} {r : ℕ × HypCert}
    (h₁ : checkIndep inp.P c₁.indep && checkSrcQ inp && checkAllComps inp c₁ = true)
    (h₂ : checkIndep inp.P c₂.indep && checkSrcQ inp && checkRefute inp r = true) : False := by
  sorry

end Risch.Sqrt
```

## Appendix B: the tests (`~/scratch/adr16/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0016 draft tests (Appendix B): compiled appended to `Draft.lean`

Honest inputs for every exit of `rischSq`, the forgeries (rule 9b) and degenerate rows. Examples:
- `1/(√(1 − x)·√(1 + x))`: one component, `y_S² = 1 − x²` (genus 0, `arcsin`): ADR 0009's
  parametrization `x = 2t/(1 + t²)`, `y_S = (1 − t²)/(1 + t²)`, `t = (1 − y_S)/x`, and v1's own
  certificate for `g = 2/(1 + t²)` (computed by `risch`, as ADR 0009's tests do);
- `(3x² + 1)/(2·(x³ + x))·√x·√(x² + 1)` = `(√(x³ + x))′`: one component on `y_S² = x³ + x`
  (genus 1), the log form with `w = 1`, no logs;
- `1/(√x·√(x² + 1))`: one component `dx/√(x³ + x)`, refuted by stage 2a (`incons [1]`). -/

namespace Risch.Sqrt.TestsQ

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Sqrt

local notation "X" => Lvl.x 0

def kindQ {inp : SqInput} : SqResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def runQ (inp : SqInput) (c : Option SqCert) : String := kindQ (rischSq (fun _ => c) inp)

/-- v1's own certificate (the run's integrator), for a level-0 integrand. -/
def v1cert (g : Lvl 0) : Option CompCert :=
  match risch Tower.base g with
  | .integral ic _ => some (.rat ic.v ic.logs ic.roots)
  | _ => none

def asG0 (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : Option CompCert → Option CompCert
  | some (.rat v logs roots) => some (.g0 Xp Yp coord v logs roots)
  | _ => none

/-! ## 1. `1/(√(1 − x)·√(1 + x))`: genus 0 -/

def P1 : List (Lvl 0) := [1 - X, 1 + X]
def src1 : XYkExpr := .inv (.mul (.y 0) (.y 1))
def comps1 : List (Lvl 0) := [0, 0, 0, 1 / (1 - X ^ 2)]
def inp1 : SqInput := ⟨P1, src1, comps1⟩
def ind1 : IndepCert := ⟨[(0, -1), (0, 1)], [(1 / 2, 1 / 2)]⟩
#guard toMQ P1 src1 == some comps1
#guard checkSrcQ inp1
#guard checkIndep P1 ind1
#guard radProd P1 3 == 1 - X ^ 2
-- the parametrization of y² = 1 − x² and the transformed integrand g = 2/(1 + t²)
def Xp : Lvl 0 := 2 * X / (1 + X ^ 2)
def Yp : Lvl 0 := (1 - X ^ 2) / (1 + X ^ 2)
def cd1 : List (Lvl 0) := [1 / X, -1 / X]
#guard subst Xp (mqGet comps1 3) * Yp * D0 Xp == 2 / (1 + X ^ 2)
def g1 : Option CompCert := asG0 Xp Yp cd1 (v1cert (2 / (1 + X ^ 2)))
#guard g1.isSome
#guard (g1.map fun c => checkComp inp1 3 c) == some true
def cert1 : SqCert := ⟨ind1, [.zero, .zero, .zero, g1.getD .zero], none⟩
#guard runQ inp1 (some cert1) == "integral"

/-! ## 2. `(√(x³ + x))′` written with `√x·√(x² + 1)`: genus 1, the log form -/

def P2 : List (Lvl 0) := [X, X ^ 2 + 1]
def ind2 : IndepCert := ⟨[(0, 1), (1, -X / 2)], [(-X, 1)]⟩
def src2 : XYkExpr := .mul (.mul (.y 0) (.y 1))
  (.mul (.add (.mul (.rat 3) (.pow .x 2)) (.rat 1))
    (.inv (.mul (.rat 2) (.add (.pow .x 3) .x))))
def comps2 : List (Lvl 0) := [0, 0, 0, (3 * X ^ 2 + 1) / (2 * (X ^ 3 + X))]
def inp2 : SqInput := ⟨P2, src2, comps2⟩
#guard checkIndep P2 ind2
#guard checkSrcQ inp2
#guard checkComp inp2 3 (.log 1 [])
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 1 []], none⟩) == "integral"
-- forgeries: the wrong algebraic part; a log form on the wrong component index
#guard !checkComp inp2 3 (.log 2 [])
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 2 []], none⟩) ==
  "refused Risch.Sqrt.SqRefuse.componentRejected"
#guard !checkComp inp2 0 (.log 1 [])
-- genus 1 is not genus 0: a `g0` certificate is rejected on deg R = 3
#guard !checkComp inp2 3 (.g0 Xp Yp cd1 0 [] [])

/-! ## 3. `1/(√x·√(x² + 1))`: `dx/√(x³ + x)`, refuted by stage 2a -/

def src3 : XYkExpr := .inv (.mul (.y 0) (.y 1))
def comps3 : List (Lvl 0) := [0, 0, 0, 1 / (X ^ 3 + X)]
def inp3 : SqInput := ⟨P2, src3, comps3⟩
def ref3 : ℕ × HypCert := (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
#guard checkSrcQ inp3
#guard checkRefute inp3 ref3
#guard runQ inp3 (some ⟨ind2, [.zero, .zero, .zero, .zero], some ref3⟩) == "notElementary"
-- forgeries: a solution witness; a wrong vector; a refutation of the empty index; of index 1
-- (R = x, degree 1)
#guard !checkRefute inp3 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .sol 0⟩)
#guard !checkRefute inp3 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [0]⟩)
#guard !checkRefute inp3 (0, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
#guard !checkRefute inp3 (1, ⟨0, 1, 0, .incons [1]⟩)
-- KEEP: an elementary component (inp2's) is not refuted by a forged vector
#guard !checkRefute inp2 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
-- a certified run is not overridden by a refutation (integral first)
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 1 []], some ref3⟩) == "integral"

/-! ## Independence (forgeries) and the source check -/

-- a square radicand, a constant radicand, a common factor, a non-polynomial
#guard !checkIndep [X ^ 2, X + 1] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩
#guard !checkIndep [2, X] ⟨[(1 / 2, 0), (0, 1)], [(1 / 2, 0)]⟩
#guard !checkIndep [X, X ^ 2 + X] ⟨[(0, 1), (1, -X)], [(1, 0)]⟩
#guard !checkIndep [1 / X, X + 1] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩
#guard !checkIndep [] ⟨[], []⟩
#guard runQ inp1 (some ⟨⟨[(0, 1), (0, 1)], [(1 / 2, 1 / 2)]⟩, cert1.comps, none⟩) ==
  "refused Risch.Sqrt.SqRefuse.notIndependent"
-- the stored components not the source: sourceMismatch
#guard !checkSrcQ ⟨P1, src1, [0, 0, 0, 2 / (1 - X ^ 2)]⟩
#guard runQ ⟨P1, src1, [0, 0, 0, 2 / (1 - X ^ 2)]⟩ (some cert1) ==
  "refused Risch.Sqrt.SqRefuse.sourceMismatch"
-- a root index out of range; a short component list
#guard toMQ P1 (.y 2) == none
#guard !checkSrcQ ⟨P1, src1, [0, 0, 0]⟩
-- no certificate
#guard runQ inp1 none == "refused Risch.Sqrt.SqRefuse.noCertificate"

/-! ## The algebra -/

-- y₀² = P₀, y₀·y₁ = y_{0,1}, and the checked inverse; `0` has none
#guard mqMul P2 (mqY P2 0) (mqY P2 0) == mqConst P2 X
#guard mqMul P2 (mqY P2 0) (mqY P2 1) == [0, 0, 0, 1]
#guard (mqInv? P2 [1, 1, 0, 0]).isSome
#guard (mqInv? P2 [1, 1, 0, 0]).map (mqMul P2 [1, 1, 0, 0]) == some (mqConst P2 1)
#guard mqInv? P2 [0, 0, 0, 0] == none
-- a two-component entry: 1/(√x + √(x + 1)) = √(x + 1) − √x
def P4 : List (Lvl 0) := [X, X + 1]
#guard toMQ P4 (.inv (.add (.y 0) (.y 1))) == some [0, -1, 1, 0]
-- the rational component and a zero component
#guard checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 0 ((v1cert X).getD .zero)
#guard checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 1 .zero
#guard !checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 0 .zero

/-! ## KEEP guards added for surviving mutants -/

-- KEEP (A1): squarefree radicands with honest Bézout pairs that share the factor x; only the
-- pairwise-coprime check rejects them
#guard !checkIndep [X, X ^ 2 + X] ⟨[(0, 1), (-4, 2 * X + 1)], [(1, 0)]⟩
-- KEEP (A8): a wrong parametrization (X = t, Y = 1) whose transformed integrand v1 still
-- integrates; only `checkParam` rejects it
#guard ((asG0 X 1 cd1 (v1cert (1 / (1 - X ^ 2)))).map fun c => checkComp inp1 3 c) == some false
-- KEEP (A11): a solution witness on an elementary component (b = 1 solves 2P·b′ + P′·b = 2c_r);
-- only the `incons` match rejects it as a refutation
#guard !checkRefute inp2 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .sol 1⟩)
-- KEEP (A14): a rational certificate (of c_∅ = 0) placed at index 3; only `n == 0` rejects it
#guard ((v1cert 0).map fun c => checkComp inp2 3 c) == some false

-- KEEP (M18; review M-2): no component certificates; only `checkAllComps`'s length check rejects
-- them (with it dropped, `zipIdx.all` is true on `[]` and the run answers `integral`)
#guard runQ inp3 (some ⟨ind2, [], some ref3⟩) == "notElementary"
#guard runQ inp1 (some ⟨ind1, [], none⟩) == "refused Risch.Sqrt.SqRefuse.componentRejected"

end Risch.Sqrt.TestsQ
```

## Note (2026-12-19): section hypotheses the proved statements leave out (`Risch.Lint.DroppedHyp`)

- `Risch.Sqrt.split_iff` leaves out the section's `hq : NoSq C inp.P` (Q5, S3; about the section's `inp`, which its own `{inp}` shadows): none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.

Lean leaves a section `variable` out of a theorem whose statement does not mention it. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, and each statement's elaborated binders were listed (a `run_cmd` over `forallTelescope`). Recorded at the lead's request (2026-12-19); the fix (`include … in` or `omit … in`) is deferred, and the entries are in the proposed linter's baseline (`Risch/Lint/DroppedHypBaseline.lean`, branch `lint-dropped-hyp`).
