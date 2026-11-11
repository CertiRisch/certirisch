# ADR 0015: stage 2b-2, log-part certificates over a quadratic field on `y² = P`

Status: **Signed off (lead, 2026-11-10) as draft v2 at `cc68952`**, after the independent review
(`notes/reviews/2026-11-10-adr15.md`; M-1, L-1–L-3 resolved, "Changes in v2" below). The only
statement change from v1 (`25a147d`) is M-1, L5's `hasGen` conjunct (no other change to Appendix A's
Lean text outside docstrings), so per the lead's instruction no re-review. The lead's answers to
questions 1–3 are recorded ("Questions for the lead", follow-up F3). **Built: S1–S3 done, M1–M8
proved** (build log below); the producer's tests run by hand before front-end merges.
Follows the lead's decision of 2026-11-10 ("(a) now, then an M2 scoping spike"): stage 2b-2 on
the Rubi-elementary hyperelliptic entries with quadratic residues, with ADR 0011's `Hyp` input and
ADR 0013's log certificates over `K = ℚ(√d)`. The curve and integrand stay rational (`ofQ`), a
realization carries an `agree` field as ADR 0012's E9, and `integral` means the certificate's
identity (as ADR 0010's F3 now does over `ℚ`). The 8 special entries are deferred (the lead's
count; this draft finds 15, see "Corpus impact"). Cites ADR 0013 (**2b-1**), ADR 0012 (**M1**,
`LvlK K`, signed off and built), the stage-2b scoping note `notes/research/v2-stage2b-scope.md`
(**2b-note**) and ADR 0016 (several square roots, signed off; it works in `Risch/Sqrt/` and
expects this ADR in `Risch/HypK/`).
Numbered 0015: free on `main` and on every open branch (`git ls-tree` over `origin/*`,
2026-11-10); ADR 0016 already cites "ADR 0015, stage 2b-2".
Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Build log (S1–S3, 2026-11-10)

- **S1–S2** (branch `hypk-build`, merged through `gate_merge.sh` as `c5575c8`, record `0754658`:
  local CI passed in 22 min). `Risch/HypK/LogCert.lean` (L1–L5 verbatim), `Sound.lean` (M1–M3,
  the converse `checkLogK_of_liouville` and `liouville_val`), `Run.lean` (M4–M6), `Exists.lean`
  (M7, M8; `rhoS_ofQ`): 475 Lean lines in all, with docstrings (v2's estimate: 300–800). M1, M5, M7,
  the converse and their helpers (`ofQ_P_not_sq`, `rhoS_ofQ`) are the review's proofs, adopted
  with attribution in their docstrings; M2–M4, M6 and M8 are new. Every theorem's axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Tests: `Test/HypKChecks.lean` (Appendix B, 34
  guards; 8.2 s, 3.4 GB), `Test/HypKSignedOff.lean` (M1–M8's statements verbatim; 2.2 s, 3.4 GB;
  negative control: weakening M5's statement in the library makes it fail, scratch, reverted).
  No change in `Risch/Hyp/` (T4 did not fire); T2 did not fire.
- **S3** (same branch). `scripts/hyp_k_producer.py` (from the prototype; `--selftest`: the six
  path entries certified, two negative controls refused, 0 failures); `scripts/run_hypcorpus.py
  --kstage` (the producer over `K` on ADR 0013's 126 irrational-residue refusals, 8 workers, 300 s
  per entry, 10 min); `Test/HypKCorpus1.lean` (45 guards, all `integralLogK`; 17.9 s, 3.4 GB);
  `corpus/hyp_results.json` (`k_outcome` per row) and `corpus/HYP_RESULTS.md`; README.
  **Result: 45 `integralLogK`** (`d = −1`: 21, `2`: 8, `3`: 7, `5`: 9), the prototype's count
  (T6 did not fire), **0 differences from Rubi** (T3 did not fire). The rest: 14 elementary
  entries (10 timeouts, 4 "no `u`"; F2), 1 residue field of degree 4 (F1), 13 special entries the
  producer reports as `notElementary` candidates (deferred, F3), 38 special entries over fields
  with no `Fact` instance in the corpus header (`d = −385, 1190, 210, −15, 51, ±26, ±7, −2`; the 51
  infinite-order ones and 2 torsion ones over `ℚ(√−2)`). The path tests' stand-ins (checklist
  item 6) are re-run: all six path entries (E0–E5) are among the 45 corpus guards, with the
  producer's own certificates.
- **F4 is done** by ADR 0013's Amendment F5-gen (another session; merged as `0900f49`): F5's
  `integralLog` and `notElementaryLog` clauses now begin with `inp.src.hasGen = false`.

**Changes in v2** (the lead's resolutions of the review, 2026-11-10):
- **M-1 (the only statement change):** L5's `integralLogK` clause begins
  `inp.src.hasGen = false ∧ …`, as F3's E7 and ADR 0012's E9 (`srcVal` reads a generator as `0`,
  so without the conjunct a source `gen 0` would satisfy the meaning). M4's plan adds
  `checkSrcH_hasGen`; a failure-site row; two `gen 0` → `sourceMismatch` guards (Appendix B). M1–M8's
  statement texts are unchanged.
- **L-1:** the `agree` witnesses are E1 and E3 (in a model with `evK(x) = −X`, M1 is false for
  them; for E0 it still holds); the `K(x)` guard is labelled a proxy.
- **L-2:** S1–S2 recalibrated (300–800 Lean lines with the review's proofs adopted), M7 low
  uncertainty by the `psi` route, S0's count corrected.
- **L-3:** untrusted claims reworded ("the producer reports"); the producer's stale `--torsion`
  docstring replaced.
- **Adopted proofs** (with attribution, the review's `~/scratch/review-adr15/probe/`): M1
  (`M1.lean`, `checkLogK_liouville'`, with `Keys.lean`'s `ofQ_P_not_sq`), M5 (`Inst.lean`,
  `rischHypK_base'`), M7 (`M1.lean`, `exists_hypRealizationK'`, with `Keys.lean`'s `rhoS_ofQ`), and
  the converse of M1 (`checkLogK_of_liouville`, with `liouville_val`). S1–S2 build from them. The
  converse is a helper lemma in the library, not a statement for sign-off.
- **The four cubic infinite-order entries are now exact** (the review's `exact_order.py`; untrusted
  script, exact arithmetic): "The irrational special entries".

## Summary

- **What it adds.** An `integral` answer for integrands `A + B·y` on `y² = P` (ADR 0011's class:
  `P ∈ ℚ[x]` squarefree, `deg P ≥ 3`, `A, B ∈ ℚ(x)`) whose odd part has residues in a quadratic
  field `K = ℚ(√d)`. Stage 2a and ADR 0013 refuse these today (`irrational residue`).
- **The certificate:** ADR 0013's Liouville form with coefficients in `K`,
  `B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, `uⱼ = aⱼ + bⱼ·y`, with `w, aⱼ, bⱼ ∈ K(x)` and
  `cⱼ ∈ K`. The run checks one identity in `K(x)` (`checkLogK`), with the rational `P` and `B` read
  through ADR 0012's `ofQ`:
  `ofQ B = w′ + w·P′/(2P) + Σⱼ cⱼ·2·(aⱼ(bⱼ′ + bⱼP′/(2P)) − aⱼ′bⱼ)/(aⱼ² − bⱼ²P)`.
- **The meaning** (L5, as ADR 0013's G9 and ADR 0012's E9): in every realization over `K`, the
  source is `ev A + (evK w·y)′ + Σ evK(c)·((log u)′ − (log σu)′)`. `HasElementaryIntegral` is the
  corollary (M3). A realization over `K` is ADR 0011's `HypRealization` plus a ring hom
  `evK : K(x) → L` that **agrees** with `ev` on `ℚ(x)` (L5's `agree`).
- **No new theorem.** M1 is ADR 0013's G1 computation over `evK`, with ADR 0012's K0
  (`deriv_eq_zero_of_isAlgebraic`: elements of an algebraic `K` are constants) in place of
  `derivation_ratCast`. M3 is G2's argument with constants `evK(c)`.
- **New files only.** `Risch/HypK/` (K-generic: `[Field K] [DecidableEq K] [CharZero K]`; the
  semantic statements add `[Algebra.IsAlgebraic ℚ K]`). Nothing in `Risch/Hyp/` (ADRs 0011 and
  0013; the radicals session owns it) is edited, and no signed-off definition changes.
- **The producer** (untrusted Python, `notes/research/adr15-producer-proto.py`) splits each residue
  `ρ = r₀ + r₁√d` into two divisors: `E₀ = Σ r₀[p]`, fixed by conjugation, and `E₁ = Σ r₁[p]`,
  negated by it. For each it finds `u` over `K` by ADR 0013's linear algebra (`a + b·v ≡ 0 mod
  q^{mk}`, and the places over infinity), checks the divisor exactly (`N(u) = const·∏ q^{mk}`, and
  the order at infinity), and takes `c₀ = ±1/(m·M)`, `c₁ = ±√d/(m·M)`. The remainder is rational,
  and ADR 0013's producer gives `w`; an exact check over `K` closes it.
- **Corpus impact** (untrusted): of the 60 Rubi-elementary entries with irrational residues, **59**
  have quadratic residue fields (`d = −1`: 21, `2`: 8, `3`: 17, `5`: 13; one has a larger field).
  The prototype certifies **45** of the 59 (`d = −1`: 21, `2`: 8, `3`: 7,
  `5`: 9), every one agreeing with Rubi; 14 are left (producer limits, below). With
  ADR 0013's 147 that makes **192 `integral`** answers on `y² = P`. No special entry gets
  `integral` (T3).
- **Infinite order (the lead's question).** Of the 66 Rubi-special entries with irrational
  residues (all genus 1), **51** have a residue divisor of **infinite order** in the Jacobian
  (numerical, untrusted: no multiple up to 120 is principal; for the four entries
  `1/((x+3)√(±(x³ ± 1)))` exact, by the review). The other **15** are torsion; for them the
  producer reports a log part over `K` and a non-elementary remainder (deferred, F3). Lists: "The
  irrational special entries".
- **Plan.** S1–S3, 450–1,200 Lean lines (M1, M5, M7 and the converse already proved by the review),
  timebox caps summing to 7 working days; stop triggers T0–T7.

## Context

- **ADR 0013** (built) answers `integralLog` when the log part has coefficients in `ℚ`, and
  `notElementaryLog` when a rational log part leaves a refuted remainder. Its producer refused 126
  entries for irrational residues: 60 Rubi elementary, 66 special (2b-1, "Corpus impact").
- **ADR 0012's M1** (built) made the tower parametric in the constant field: `LvlK K`, `TowerK`,
  `QF d = QuadraticAlgebra ℚ d 0` (a field under `Fact (¬ IsSquare d)`), `ofQ : Lvl 0 → LvlK K 0`,
  and K0, `deriv_eq_zero_of_isAlgebraic`. Its E9 meaning reads the certificate through an
  embedding that agrees with the problem's (`agree`).
- **The classification correction.** The 2b-note's triage counted "50 quadratic" by the field of
  the *poles' coordinates*. Classifying by the *residues'* minimal polynomials (what a certificate
  needs: its `c` must be in `K`) gives 59 quadratic, 1 larger
  (`x/((4 − x³)√(1 − x³))`: residues in a degree-4 field), 0 rational. The 8 Pell entries with
  non-square leading coefficient (2b-1, "Corpus impact") are among the 59, at infinity.
- **Why the curve stays over `ℚ`.** Every entry's `P`, source and `B` are rational; only the log
  part needs `K`. Keeping `HypInput` (ADR 0011's E1) means the source check (`checkSrcH`), the curve
  check (`checkCurve`) and ADR 0011's realizations are reused unchanged, and a realization over `K`
  only adds `evK` and `agree`. ADR 0016 does the same for its components.
- **Why there is no theorem** (as 2b-1): a Liouville form with constant coefficients is its own
  proof (`hasElementaryIntegral_of_hasLF`). Over `K` the coefficients `evK(c)` are constants by K0,
  since `K` is algebraic over `ℚ`.
- **Reuse:**
  - ADR 0011: `HypInput`, `checkCurve`, `checkSrcH`, `HypRealization` (`srcVal_eq`,
    `deriv_mul_y`), H4 (`hasElementaryIntegral_odd_iff`), H10 (`exists_hypRealization`: its model
    `AdjoinRoot (Qpol C inp)` over `RatFunc C`, with `iota`).
  - ADR 0013: `rischHypB` (run first, unchanged), `HypBResult.Holds`, `HypRealization.logDeriv_pair` (its proof, over `evK`), G1–G3,
    G6–G8 (`checkLog_liouville`, `checkLog_sound`, `rischHypB_sound`, `checkLog_consistent`,
    `checkRem_sound`, `checkRem_consistent`), its producer's Hermite reduction and `lin_witness`.
  - ADR 0012: `LvlK`, `TowerK`, `QF`, `ofQ`, K0, `chain_ruleK`, `deriv_const_eq_zero`, `ρS`
    (`ratFuncMap σ` after `toRK`: the embedding `K(x) → C(X)` used by its E9 realizations).

## Scope

- **In:** ADR 0011's class; inputs on which `rischHypB` refuses; an odd part whose log part has
  coefficients in a field `K` algebraic over `ℚ` and arguments in `K(x)(y)`. The answer is
  `integralLogK`. The run is generic in `K`; the producer and the corpus use `K = QF d`.
- **Out (deferred, the lead):** `notElementary` over `K`. The 15 Rubi-special entries whose residue
  divisor is torsion: the producer reports a log part over `K` and a rational, residue-free remainder
  that stage 2a's producer refutes (untrusted; nothing checks it in Lean yet); they need a `notElementaryLogK` (ADR 0013's F6/G7 over `K`).
- **Out:** residue fields of degree > 2 (1 entry); divisors of infinite order (51 special entries:
  2b-3's torsion theorem); several square roots (ADR 0016); genus 0 (ADRs 0009/0010).
- **Out (not attempted):** a Lean-executable producer (as ADRs 0011, 0013).

## Decisions proposed

1. **Run ADR 0013's `rischHypB` first; add a third run around it** (`rischHypK`, L4). Its answers
   are returned unchanged (M5); the `K` certificate is tried on every refusal. No signed-off
   definition changes; new files `Risch/HypK/`.
2. **Rational problem, `K` certificate.** `HypInput` is unchanged: `P`, `src`, `A`, `B` over `ℚ`.
   The certificate's `w`, `aⱼ`, `bⱼ` are in `LvlK K 0`, `cⱼ ∈ K`. The identity reads `P` and `B`
   through `ofQ`. The curve check stays over `ℚ` (`s, t ∈ ℚ(x)`, ADR 0011's `checkCurve`).
3. **`K` is a type parameter, not data** (rule 9c, *our reading*): every statement holds for every
   `K` with `[Field K] [DecidableEq K] [CharZero K] [Algebra.IsAlgebraic ℚ K]`, so choosing `K` is
   choosing a witness's type. The front end instantiates `K = QF d` per entry, with the
   non-square `Fact` proved by `decide +kernel` (as ADR 0012's tests). Question 1 asks whether the
   library should also have a single entry point that takes `d` as data.
4. **The meaning is the certificate's identity** (L5; the lead, as F3): `integralLogK c` means
   `src` names no generator and `srcVal = ev A + (evK w·y)′ + logValK` (v2, M-1: the `hasGen`
   conjunct as F3's E7). `HasElementaryIntegral` is M3, a corollary. The meaning is exactly the
   check: by the review's converse of M1 (`checkLogK_of_liouville`), with a checked curve, M1's
   conclusion in any one realization gives `checkLogK = true`, so every certificate the checker
   rejects falsifies the meaning in every realization (and M7 supplies realizations).
5. **`agree` ties the two embeddings** (L5): `evK (ofQ g) = ev g` for every `g ∈ ℚ(x)`. Without it,
   `evK` could send `x` elsewhere (e.g. `x ↦ −x`), and M1 fails: for E1 and E3 in the model
   `L = C(X)(y)` with `evK(x) = −X` (review L-1; for E0, whose right-hand side does not depend on
   `evK(x)`, it still holds). Appendix B's `B(−x)` guard is a proxy on the `K(x)` side only. With it, `evK` restricted to `ℚ(x)` is `ev`, so `ofQ B` maps to
   the source's `B`.
6. **Every embedding of `K` is a realization** (M7: one for each `σ : K →+* C`). A certificate and
   its Galois conjugate are both accepted (honest: the other embedding; Appendix B). Neither the
   run nor the statements fix a square root of `d`.
7. **No norm check** (2b-1's decision 3, over `K`): `P` squarefree of degree ≥ 3 over `ℚ` stays
   squarefree over `K`, so `a² − b²P = 0` only for `a = b = 0`, and such a term is inert on both
   sides (`logOddK = 0`; `logDeriv 0 = 0`). Tests keep this.
8. **Refusals claim nothing** (as 2b-1): `refused why whyLog whyK` carries stage 2a's reason, ADR
   0013's, and the `K` check's (`noCertificate`, `notCurve`, `sourceMismatch`, `identityFails`).

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| L1 | `LogTermK`, `HypLogCertK`, `HypLogCertK.toCert` | a log term `c·(log u − log σu)` with `c ∈ K`, `a, b ∈ K(x)`; the certificate `s, t` (over `ℚ`), `w ∈ K(x)`, `logs`; its curve part as a stage-2a certificate | the certificate language (rule 9c) |
| L2 | `logOddK`, `checkLogK` (and the abbreviation `DK`) | ADR 0013's `logOdd` over `K(x)`; the identity in `K(x)` with `ofQ P`, `ofQ B` | the checker |
| L3 | `HypKRefuse`, `HypKResult` | the answer: ADR 0013's (`base`), `integralLogK`, or `refused` with three reasons | the answer type of a headline |
| L4 | `rischHypK` | `rischHypB`, then the `K` certificate on its refusals: curve, source, identity | the headlines are about it |
| L5 | `HypRealizationK`, `HypLogCertK.logValK`, `HypKResult.Holds` | a realization with `evK` and `agree`; the log part's value; the meaning (decision 4: no generator, and the certificate's identity; v2) | the meaning of answers |

**Sanity tests** (Appendix B, 34 `#guard`s in v2, all pass):
- six path tests, one per class: `ℚ(i)` at a finite place (E0, E1), `ℚ(√2)` on a genus-2 curve
  (E2), two components over `ℚ(i)` (E3), `ℚ(√5)` with an algebraic part (E4), `ℚ(i)` at infinity
  only (E5, `u = x² − i·y`, norm `−1`);
- `logOddK` of a zero term is `0`; `K = ℚ` reads ADR 0013's certificate of `∫ dx/(x√(x³+1))` and
  passes.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| M1 | `checkLogK_liouville` | with a checked curve and identity, in every realization over `K`: `ev B·y = (evK w·y)′ + logValK` |
| M2 | `checkLogK_srcVal` | a checked curve, source and identity give `srcVal = ev A + (evK w·y)′ + logValK`: `integralLogK`'s meaning |
| M3 | `checkLogK_sound` | the same checks give `HasElementaryIntegral L srcVal` (the corollary) |
| M4 | `rischHypK_sound` | every answer of `rischHypK` holds in every realization over `K`, for every three producers |
| M5 | `rischHypK_base` | when `rischHypB` answers, `rischHypK` returns that answer |
| M6 | `rischHypK_refused_iff` | each `K` refusal reason occurs exactly when the checks fail in order |
| M7 | `exists_hypRealizationK` | a checked curve has a realization over `K` for every embedding `σ : K →+* C` (`C` algebraically closed, characteristic 0), with `evK(k) = σ(k)` |
| M8 | `checkLogK_consistent` | a checked `K` certificate never coexists with a fully checked stage-2a inconsistency vector, nor with a checked `notElementaryLog` pair |

`[Algebra.IsAlgebraic ℚ K]` is a hypothesis of M1–M4, M7 and M8 (K0 needs it; M5, M6 are about the
run only).

**Proof sketches** (*our reading*):
- **M1** (S1). **Proved by the review** (`probe/M1.lean`, about 70 lines with helpers; adopted
  with attribution). `chain_ruleK` with `deriv_const_eq_zero` and `agree` at `x` (`ofQ_x`) give
  `(evK g)′ = evK(DK g)`; `agree` at `P` and `HypRealization.deriv` give
  `y′ = evK(DK(ofQ P)/(2·ofQ P))·y`. Then ADR 0013's G1 term by term (the proof of
  `HypRealization.logDeriv_pair` repeated with `evK a`, `evK b`); its norm step is `ofQ P` not a
  square in `K(x)` (`ofQ_P_not_sq`: `toRK_ofQ`, `toRF_of_isPoly`, `ratFuncMap_algebraMap`,
  `checkCurve_separable`, `not_sq_of_squarefree`; the review notes this is shorter than v1's
  Bézout route, which would need `ofQ` to commute with `d/dx`). Then the sum and the identity
  mapped by `evK`.
- **M2** (S1). `srcVal_eq` (from `checkCurve`, `checkSrcH`), then M1.
- **M3** (S1). M1 is a Liouville form with constants `evK(const c)` (K0) and logs `u`, `σu`; then
  `hasElementaryIntegral_of_hasLF` and H4 for the even part, as G2.
- **M4** (S2). Cases: `base r` is ADR 0013's G3 on `R.toHypRealization`; `integralLogK` is
  `checkSrcH_hasGen` (v2) and M2; refusals are `True`.
- **M5** (S2): **proved by the review** (`probe/Inst.lean`, 4 lines: `unfold`, `split`).
- **M6** (S2): by the definition.
- **M7** (S2; low uncertainty: **proved by the review**, `probe/M1.lean`, 13 lines, plus
  `rhoS_ofQ`, 20 lines). The `psi` route: H10 (`exists_hypRealization`) gives some `R`;
  `evK := R.psi.comp (ρS C σ)`; `agree` from `rhoS_ofQ` (`ρS C σ ∘ ofQ = iota`:
  `IsLocalization.ringHom_ext`, `Polynomial.ringHom_ext`, `Subsingleton (ℚ →+* _)`) and `R.ev_eq`;
  the constants from `toRK_const`, `ratFuncMap_C`, `psi_C`. H10's model is not rebuilt. M7 does
  not use `[Algebra.IsAlgebraic ℚ K]` (harmless; the statement keeps it).
- **M8** (S2). `IsAlgClosed.lift` gives `K →ₐ[ℚ] AlgebraicClosure ℚ` (`K` algebraic); M7 a
  realization; M3 an elementary integral of the source; H8's `notElementary` branch, or ADR 0013's
  G7 conjunct 4, its negation.

## Corpus impact

Source: Rubi's 40 algebraic files. Input: the 126 entries ADR 0013's producer refuses for
irrational residues (`corpus/hyp_results.json`, `log_outcome`). Untrusted throughout.

**Classification** (`classify`: the minimal polynomials of the residues of the odd part's remainder
after Hermite, at the finite poles and at infinity):

| residue field | Rubi elementary | Rubi special |
|---|---|---|
| `ℚ(i)` | 21 | 11 |
| `ℚ(√2)` | 8 | 2 |
| `ℚ(√3)` | 17 | 0 |
| `ℚ(√5)` | 13 | 0 |
| `ℚ(√−2)` | 0 | 2 |
| `ℚ(√d)`, `d ∈ {1190, −385, 210, −15, 51, ±7, ±26}` | 0 | 51 |
| degree > 2 | 1 | 0 |
| **total** | **60** | **66** |

**The producer on the 59 quadratic Rubi-elementary entries** (300 s per entry; three runs, see
"Commands run"):

| `d` | entries | `integral` | left |
|---|---|---|---|
| −1 | 21 | 21 | 0 |
| 2 | 8 | 8 | 0 |
| 3 | 17 | 7 | 10 |
| 5 | 13 | 9 | 4 |
| **total** | **59** | **45** | **14** |

**The 14 left** are all in two families with residues at `x = 0` and at infinity:
`(3x² + 2)·Pᵉ/xᵏ` with `P = x⁴ + 5` (`d = 5`: 4 left, 9 certified) and `P = x⁴ + 5x² + 3`
(`d = 3`: 10 left, 6 certified; the seventh certified `d = 3` entry is
`1/(x√(x⁴ − 3x² + 3))`). 10 hit the 300 s timeout and 4 find no `u` within the search
bounds (`m ≤ 12`, degree slack ≤ 2). They are, by our evidence, a **producer limit, not a gap in
the method**: the (numerical, untrusted) torsion tool gives every component of all 14 order 2, as
for the 15 certified members of the same families, and Rubi's answers are elementary, so a `u`
should exist; this is not proved. The left ones have larger residue denominators (e.g. `−28.125`,
`−56.625` against `−2`, `−3`), hence larger `M`, higher degrees and slow SymPy linear algebra over
`K`. S3's producer addresses this under T6 (F2). A probe with wider bounds (`m ≤ 24`, slack ≤ 5)
on `(3x² + 2)√(x⁴ + 5)/x`: no answer within 900 s (killed by its timeout): the wider search is too slow
in SymPy, so S3 needs a faster solver (e.g. `DomainMatrix` with sparse rows, or a modular
nullspace), not wider bounds alone.

**The prototype's history** (rule 5): the first `--all` run gave 32; a sign bug (one sign tried for
a single term) and a bug that returned the trivial `u = 1` when the residue is at infinity only
(the nullspace's first vector; also the order at infinity was not checked exactly) were fixed; the
re-runs added 13. A regression run of the fixed prototype on the first run's 32 gives the same 32.

- **Every answer agrees with Rubi** (rule 14: 0 differences; T3). No special entry gets
  `integral`; no answer is `notElementary` (this stage has none). Flips: refusal → `integral`
  only.
- **Reach against the lead's "about 50":** 45, short of it by 5. All of `d = −1` (21) and `d = 2` (8) are certified, among them the 8 Pell
cases with non-square `lc` (7 over `ℚ(i)`, `x√(2x⁴ + 3)` over `ℚ(√2)`); the 14 left are the producer limit above. The 2b-note's "50" was a
different count (the poles' field, Context).
- **The 15 torsion special entries** get a log part over `K` and a refuted remainder from the
  producer (`notElementary` candidates, untrusted). They are deferred (the lead; the brief named
  8, the producer's run finds 15: `ℚ(i)`: 11, `ℚ(√−2)`: 2, `ℚ(√2)`: 2; listed below).

### The irrational special entries: residue divisors of finite and infinite order

Method (`notes/research/adr15-torsion-proto.py`, untrusted, numerical): each residue is split into
`ℚ`-rational components by PSLQ (`ρ = Σ qᵢ·βᵢ`); for each component the divisor `Σ qᵢ[p]` (degree 0)
is mapped to the elliptic curve (`x = r + 1/X`, `y = Y/X²` for a quartic with a rational root `r`
or after a translation; directly for a cubic), summed in `E(ℂ)` at 100 digits, and multiplied up to
`N = 120`: *torsion* when some multiple is `O` within tolerance, *infinite order* otherwise (not a
proof: 2b-3 would decide it by reduction mod `p`). Self-test: `(3, 5)` on `y² = x³ − 2` has no
finite order (it is a generator); the two rational special entries of 2b-1 have order 3; the
residue divisors of `1/(x√(x³+1))` and `1/(x√(x⁴+1))` have orders 3 and 2. **Controls:** of the
60 Rubi-elementary entries, the 52 of genus 1 are all torsion (an elementary integral needs it);
the other 8 have genus ≥ 2 (`x⁶ + 2`: 6, `x¹⁶ + 1`: 1, `1 − x¹⁰`: 1) and are outside the tool
(genus 1 only).

**Infinite order (51 entries; all genus 1, quartic but the last eight):**

| `d` | `P` | integrands (`k` the exponents present) | entries |
|---|---|---|---|
| 1190 | `−x⁴ + x² + 2` | `P^e/(5x²+7)ᵏ`, `e ∈ {±1/2, ±3/2}`, `k = 1..3` (all 12) | 12 |
| −385 | `x⁴ + 3x² + 4` | the same family, 11 of 12 (`P^{3/2}/(5x²+7)²` absent) | 11 |
| 210 | `x⁴ + 3x² + 2` | the same family, 8 of 12 (`√P/(5x²+7)`, `P^{3/2}/(5x²+7)^{2,3}`, `1/((5x²+7)P^{3/2})` absent), and `(315x² + 946)/((5x²+7)√P)` | 9 |
| −15 | `2x⁴ + 2x² + 1` | `√P/(x^{2k}(2x²+3))` (`k = 1..3`), `x^{2k}/((2x²+3)√P)` (`k = 0..2`), `1/(x^{2k}(2x²+3)√P)` (`k = 1, 2`) | 8 |
| 51 | `2x⁴ + 2x² + 1` | `P^{3/2}/(x^{2k}(3 − 2x²))`, `k = 1..3` | 3 |
| −26, 26 | `x³ + 1`, `−x³ − 1` | `1/((x+3)√P)`, `x/((x+3)√P)` | 2 + 2 |
| −7, 7 | `x³ − 1`, `1 − x³` | `1/((x+3)√P)`, `x/((x+3)√P)` | 2 + 2 |

Each has one `ℚ`-component (the other is zero), so "the residue divisor" is that component's
divisor.

**Exact for the four cubic entries `1/((x+3)√P)`, `P = ±(x³ ± 1)`** (the review's
`~/scratch/review-adr15/scripts/exact_order.py`; an untrusted script, but exact arithmetic):
the residue divisor is `[Q] − [−Q] ~ 2Q` with `Q = (−3, √P(−3))`, defined over `ℚ(√d)`. A torsion
point over a quadratic field has order at most 18 (Kamienny–Kenku–Momose; *unverified* citation,
from the review), and exact arithmetic in `ℚ(√d)` gives `nQ ≠ O` for all `n ≤ 18`: so all four
have **infinite order**. Control: `(2, 3)` on `y² = x³ + 1` has order 6. The four `x/((x+3)√P)`
entries and the 43 quartic ones remain numerical only. **These 51 need 2b-3** (a proof that the divisor has infinite order); the producer finds
no `u` for any of them, as expected.

**Torsion (15 entries; deferred):**

| `d` | `P` | integrands | order |
|---|---|---|---|
| −1 | `x⁴ + x² + 1` | `√P/(x²+1)ᵏ` (`k = 1, 3, 4`), `1/((x²+1)ᵏ√P)` (`k = 1..3`), `1/((x²+1)ᵏP^{3/2})` (`k = 1..3`) | 1 |
| −1 | `x³ − 1`, `−x³ − 1` | `x/((x+2)√(x³−1))`, `x/((2−x)√(−x³−1))` | 3 |
| −2, 2 | `x⁴ + 1`, `−x⁴ − 1` | `x²/((1 + x²)√P)` and `x²/((1 − x²)√P)` on each (`d = −2` for `(1 + x²)√(x⁴+1)` and `(1 − x²)√(−x⁴−1)`) | 1 |

Order 1 means the divisor itself is principal (`u` with `m = 1`).

## What changes for users

- A new entry point `rischHypK` wraps `rischHypB`: the same answers where it answers, and
  `integralLogK` on 45 more Rubi entries, with the antiderivative
  `w·y + Σ c·log(u/σu)` over `ℚ(√d)` (e.g. `∫ dx/(x√(x³−1)) = (i/3)·log((1 − i·y)/(1 + i·y))`,
  i.e. `(2/3)·arctan(√(x³−1))`).
- `rischHyp`, `rischHypB` and their signed-off statements are unchanged.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; checklist; review; **sign-off** | 386 (draft 220 + tests 166, v2; v1 was 375) | — | low |
| **S1** | L1–L5 verbatim in `Risch/HypK/LogCert.lean`; M1–M3 and the converse (`Risch/HypK/Sound.lean`; M1 and the converse adopted from the review); Appendix B as `Test/HypKChecks.lean`; the statements in `Test/HypKSignedOff.lean` | 200–500 | **2 days** | low (M1 proved) |
| **S2** | M4–M6 (M5 adopted); M7 (adopted, the `psi` route); M8 | 100–300 | **2 days** | low (M7 proved) |
| **S3** | the producer (`scripts/hyp_k_producer.py`, from the prototype, with the timeouts fixed or reported); the corpus runner (`run_hypcorpus.py` extended: `rischHypK` on ADR 0013's irrational refusals, `K = QF d` per entry); `Test/HypKCorpus*.lean` (45 guards; time and peak memory measured); README; build log | 150–400 (+ Python 500–900) | **3 days** | medium (producer time) |

- **Total Lean: 450–1,200 lines; caps sum to 7 working days.** Calibration (review L-2): ADR 0013
  came in at about 510 lines and one day against 900–2,400 lines and 8 days; here M1, M5, M7 and
  the converse (about 150 lines) are already proved, and S3's Python is the larger part.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, a `Differential` instance,
    a change to ADR 0011's E1–E7, ADR 0013's F1–F6, or ADR 0012's signed-off definitions: stop.
  - **T2 (a false statement).** If any of M1–M8 is false as stated, stop and report the
    counterexample before changing it.
  - **T3 (rule 14).** Stop on any `integralLogK` for a Rubi-special entry, or any other difference
    from Rubi.
  - **T4 (`Risch/Hyp/`).** If a proof needs a change in `Risch/Hyp/` (owned by the radicals
    session; ADR 0016's T4 mirrors this), stop and report; prefer a lemma in `Risch/HypK/`.
  - **T5 (memory, time).** Each new test file's time and peak memory before gating (6,144 MB
    per-job cap); anything under the gate lock gets `timeout 900`. `QF d` arithmetic in `#guard`s
    is the risk (E4's identity has degree-12 terms over `ℚ(√5)`).
  - **T6 (reach).** Stop and report if S3's producer gives fewer `integral` answers than the
    prototype's 45.
  - **T7 (scope).** `notElementary` over `K`, degree > 2 residue fields, infinite-order divisors:
    refuse, never extend this ADR.

## Questions for the lead

1. **One entry point or one per field.** `rischHypK` is generic in `K`; the corpus instantiates
   `K = QF d` per entry (a type, fixed at elaboration). Should S3 also add a wrapper that takes `d`
   as data (`rischHypQF (d : ℚ)`, deciding `IsSquare d` and refusing squares), so a single function
   answers every entry? Proposed: **no** in this ADR (the wrapper is a definition with its own
   `Fact` plumbing, and the corpus tests do not need it); a follow-up if ADR 0014's routing wants
   one.
2. **The 15 torsion special entries.** Your brief said 8; the producer finds 15 (11 over `ℚ(i)`).
   Deferred as you asked. A later `notElementaryLogK` needs ADR 0013's F6 (`remInput`) with `K`
   log terms and a *rational* remainder: a check that the remainder is in `ℚ(x)` (in `K(x)`, that
   its `√d`-part is zero) before stage 2a's checks. Proposed as the next stage after M2's spike,
   or folded into 2b-3.
3. **Producer tests** run by hand before front-end merges, as ADRs 0011 and 0013? Proposed: yes.

**The lead's answers (2026-11-10):**
1. No single entry point taking `d` as data in this ADR.
2. The 15 torsion special entries are recorded as a follow-up (F3: a `K` version of ADR 0013's
   remainder check), to be scheduled with the M2 spike or 2b-3.
3. Yes: the producer's tests run by hand before front-end merges, as for ADRs 0011 and 0013.

## Follow-ups

- **F1.** The degree > 2 entry (`x/((4 − x³)√(1 − x³))`): `K` of degree 4. The draft is generic
  in `K`; only the producer and an instance (`K` a tower of two `QF`s, or ADR 0012's M2) are
  missing.
- **F2.** The prototype's limits on the 14 left entries (see "Corpus impact") belong to S3,
  under T6.
- **F3 (lead, 2026-11-10; question 2).** The 15 Rubi-special entries with a torsion residue
  divisor (listed in "Corpus impact"): a `notElementaryLogK`, i.e. ADR 0013's remainder check
  (F6 `remInput`, G7) with `K` log terms, plus a check that the remainder is rational (its
  `√d`-part zero) before stage 2a's checks. To be scheduled with the M2 spike or 2b-3; not part of
  this ADR (T7).
- **F4 (review M-1, "a related pre-existing gap"; for the lead).** ADR 0013's built F5 has the same
  generator gap: `integralLog` and `notElementaryLog`'s meanings have no `hasGen` conjunct
  (`Risch/Hyp/LogCert.lean`), and `rischHypK`'s `base` case passes through to them. A change to
  ADR 0013's signed-off F5 in `Risch/Hyp/` (the radicals session's files), with its own sign-off;
  not changed here (T1, T4).

## Pre-sign-off checklist (CLAUDE.md), run on draft v1; re-run on v2

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `P`, `src`, `A`, `B` | `HypInput` | problem data (ADR 0011's; the front end's) | `ofQ P`, `ofQ B`, `DK (ofQ P)`; `toH P src` against `(A, B)` (`checkSrcH`) |
| `K` (with its instances) | the run's type parameter | witness side: the field the certificate is written in (decision 3); every statement holds for every algebraic `K` | — |
| `s`, `t` | `HypLogCertK` (as `toCert`) | witness (Bézout over `ℚ`) | checked: `s·P + t·P′ = 1`, polynomials (`checkCurve`) |
| `w` | `HypLogCertK` | witness (algebraic part, in `K(x)`) | `DK w + w·DK(ofQ P)/(2·ofQ P)` |
| `logs` (`c`, `a`, `b`) | `HypLogCertK` | witness (log part over `K`) | `logOddK (ofQ P) l` for each, the sum, the identity with `ofQ B` |
| ADR 0013's and stage 2a's certificates | `prodL inp`, `prodA inp` | their witnesses | `rischHypB`, unchanged |

No problem data is supplied by a witness, and no sub-problem is cited: `integralLogK` cites only
its certificate, and refusals claim nothing.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| no log term on an input with residues | `identityFails` | guard (E0, `logs := []`) |
| a zero log term (`a = b = 0`, any `c`) next to an honest one | still `integralLogK` (decision 7) | guard; `logOddK … ⟨_, 0, 0⟩ = 0` guard |
| a zero coefficient next to an honest term | still `integralLogK` | guard |
| the zero integrand, `w = 0`, no log terms | `integralLogK` | guard |
| no `K` certificate | `refused _ _ noCertificate` | guard |
| a wrong Bézout pair | `notCurve` | guard |
| a stored integrand that is not the source | `sourceMismatch` | guard |
| `K = ℚ` (the trivial extension) | ADR 0013's certificate read over `ℚ` passes | guard |
| `d` a square (`d = 4`) | no `Field (QF 4)`: the `Fact (¬ IsSquare 4)` cannot be built | `example : IsSquare (4 : ℚ)` |
| `K` not algebraic over `ℚ` (e.g. `ℚ(t)`) | the semantic statements need `[Algebra.IsAlgebraic ℚ K]`: without it `evK(const k)` need not be a constant, so M1 fails; the run itself is still defined | stated hypothesis (no executable `K` to test) |
| the Galois conjugate of an honest certificate | accepted (the other embedding, decision 6) | guard |
| the conjugate coefficient alone, the conjugate `u` alone | `identityFails` | two guards |
| the residue at infinity counted twice (E5, `c` doubled) | `identityFails` | guard |
| ADR 0013's or stage 2a's answer available | returned unchanged (M5): `integralLog`, `stage2a integral`, `stage2a notElementary`, even with a `K` certificate that would pass | three guards |
| characteristic `p`; the zero derivation | out: `CharZero K`, `CharZero C`; `x′ = 1` (`x_deriv`) | — |
| **outside the call-site shape**: M1–M3 for any `w`, any `logs` (not only the producer's), any algebraic `K` | the generality holds (*our reading*): M1 is an identity for any `a, b`, inert when `a = b = 0` | the forgeries; E3 (two components), E5 (infinity only) |
| an `evK` that disagrees with `ev` on `ℚ(x)` | excluded by `agree` (L5) | statement-level: E1 and E3 in the model `evK(x) = −X` (review L-1, `agree_witness.py`); the `K(x)` side has a proxy guard (`B(−x)` not certified) |
| a source naming a generator (`gen 0`, read as `0` by `srcVal`; v2, M-1) | `sourceMismatch` (`toH` refuses it) | two guards |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `notCurve` | E0–E5's Bézout pairs (`x³ − 1`, `x⁶ + 2`, `x⁴ − 1`, `x⁴ + 5`, `1 − x⁴`), `x³ + 1` |
| `sourceMismatch` | every path test's source passes `checkSrcH` |
| `identityFails` | E0–E5, the conjugate certificate, the zero-term and zero-coefficient variants, `K = ℚ`, the zero integrand |
| `noCertificate` | every test with a producer |

### 4. No unstated signatures

Every function has a statement: `logOddK`/`checkLogK` (M1–M3), `rischHypK` (M4–M6),
`HypKResult.Holds` and `logValK` (M2, M4), `HypRealizationK` (M7: non-vacuity), the pairing with
stage 2a and ADR 0013 (M8). `toCert` is used only through `checkCurve` (M1–M3).

### 5. Path coverage

`rischHypK` on its target class (ADR 0013's refusals with a quadratic log part) has the exits
`base _` (stage 2a's `integral`, `notElementary`; ADR 0013's `integralLog`, `notElementaryLog`),
`integralLogK`, and `refused _ _ {noCertificate, notCurve, sourceMismatch, identityFails}`.
`base (notElementaryLog _)` has no guard of its own here (ADR 0013's tests cover it; M5 states the
pass-through for every `base` answer); every other exit has one (Appendix B).

**End-to-end path test:** `∫ dx/(x√(x³ − 1))` (E0). Stage 2a and ADR 0013 refuse it (the
prototype's front end: `log producer: irrational residue`; in the guard, no stage-2a or ADR 0013
certificate is offered). The `K = ℚ(i)` certificate `w = 0`, `logs = [⟨i/3, 1, −i⟩]` passes
`checkCurve`, `checkSrcH` and `checkLogK`; the answer is `integralLogK`, with antiderivative
`(i/3)·log((1 − i·y)/(1 + i·y))`. E5 does the same at infinity. The README has no claim about
irrational residues yet (S3 writes it).

### 6. Stand-ins

The six path certificates (E0–E5) come from the producer prototype (`gen_tests.py` over
`adr15-producer-proto.py`), not by hand. The forgeries, the stage-2a certificates of the
pass-through guards (ADR 0011's, for `x²/√(x³+1)` and `1/√(x³+1)`) and the zero-integrand
certificate are hand-written. S3 re-runs the path tests with `scripts/hyp_k_producer.py`'s output
before signing off completeness.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the paired log's odd part computed wrongly over `K` (the factor 2, `P′/(2P)`, the sign of `a′b`, the norm, `b′`) | an `integral` whose identity is not a Liouville form of `B·y` | `checkLogK_liouville`, `checkLogK_sound` |
| the algebraic part's derivative wrong (`w′ + w·P′/(2P)`) | the same | `checkLogK_liouville` |
| `P` or `B` read into `K(x)` wrongly (`ofQ`), or `evK` not compatible with `ev` | the identity certifies another integrand | `checkLogK_liouville`, `checkLogK_srcVal` (both through `HypRealizationK`, whose agree field fixes the embedding of `K(x)` on `ℚ(x)`) |
| a coefficient `c ∈ K` that is not a constant in `L` | a Liouville form with non-constant coefficients | `checkLogK_sound` (its `Algebra.IsAlgebraic ℚ K` hypothesis; K0 `deriv_eq_zero_of_isAlgebraic`) |
| a log term with `u = 0` or `σu = 0` | a division by zero hiding a non-identity | `checkLogK_liouville` (both sides `0` when `a = b = 0`) |
| the even part ignored | `integral` for `A + B·y` when only `B·y` was certified | `checkLogK_sound` (through `hasElementaryIntegral_odd_iff`) |
| the stored `B` is not the source | an answer about another integrand | `checkLogK_srcVal`, `rischHypK_refused_iff` |
| `integralLogK`'s meaning not tied to its certificate | a vacuous `integral` claim | `checkLogK_srcVal`, `rischHypK_sound` |
| a source naming a generator (read as `0` by `srcVal`; v2, review M-1) | an `integral` claim vacuously true for `gen 0` (the F3 review's `toH` mutant would leave M2 true) | `checkLogK_srcVal`, `rischHypK_sound` (through L5's `hasGen` conjunct and `checkSrcH_hasGen`) |
| a realization over `K` that cannot exist (vacuous meaning) | every claim true for want of models | `exists_hypRealizationK` |
| only one embedding of `K` certified (a `√d` sign baked in) | a claim that depends on the choice of `√d` | `exists_hypRealizationK` (for every embedding), `rischHypK_sound` (every realization) |
| ADR 0013's or stage 2a's answers changed | a regression | `rischHypK_base`, `rischHypK_sound` |
| `integralLogK` next to a stage-2a or ADR 0013 `notElementary` for one input | two answers | `checkLogK_consistent` |
| a refusal reported for the wrong reason | a misleading reason | `rischHypK_refused_iff` |

Silent loss (a refusal where an answer exists) is not excluded by any statement: it is producer
incompleteness, measured by S3's run (T6).

`check_failure_sites.py` output (v2):

```
ok   row the paired log's odd part computed wrongly over `K` (the factor 2, `P′/(2P)`, the sign of `a′b`, the norm, `b′`): checkLogK_liouville, checkLogK_sound
ok   row the algebraic part's derivative wrong (`w′ + w·P′/(2P)`): checkLogK_liouville
ok   row `P` or `B` read into `K(x)` wrongly (`ofQ`), or `evK` not compatible with `ev`: checkLogK_liouville, checkLogK_srcVal, HypRealizationK
ok   row a coefficient `c ∈ K` that is not a constant in `L`: checkLogK_sound, deriv_eq_zero_of_isAlgebraic
ok   row a log term with `u = 0` or `σu = 0`: checkLogK_liouville
ok   row the even part ignored: checkLogK_sound, hasElementaryIntegral_odd_iff
ok   row the stored `B` is not the source: checkLogK_srcVal, rischHypK_refused_iff
ok   row `integralLogK`'s meaning not tied to its certificate: checkLogK_srcVal, rischHypK_sound
ok   row a source naming a generator (read as `0` by `srcVal`; v2, review M-1): checkLogK_srcVal, rischHypK_sound, hasGen, checkSrcH_hasGen
ok   row a realization over `K` that cannot exist (vacuous meaning): exists_hypRealizationK
ok   row only one embedding of `K` certified (a `√d` sign baked in): exists_hypRealizationK, rischHypK_sound
ok   row ADR 0013's or stage 2a's answers changed: rischHypK_base, rischHypK_sound
ok   row `integralLogK` next to a stage-2a or ADR 0013 `notElementary` for one input: checkLogK_consistent
ok   row a refusal reported for the wrong reason: rischHypK_refused_iff
failure-site check passed (14 rows, draft /home/claude/scratch/adr15/Draft.lean)
exit=0
```

Negative control (`checkLogK_consistent` replaced by `checkLogK_bogus` in a copy of this ADR):

```
FAIL row `integralLogK` next to a stage-2a or ADR 0013 `notElementary` for one input: names no theorem/lemma of the draft; undeclared: checkLogK_bogus
exit=1
```

### Mutation controls (Appendix B's guards against checker mutants)

`python3 ~/scratch/adr15/mutate.py` (each mutant under `flock ~/scratch/ci-local/lock timeout
900`): each mutant of `Draft.lean`, compiled with Appendix B, must make at least one guard fail.
K1–K12 are ADR 0013's M1–M9, R1, R2, R4 and R8 over `K`; K13–K15 are new.

| mutant | what | from | guards failing |
|---|---|---|---|
| K1 | checkLogK without the log terms | ADR 0013 M1 | 12 |
| K2 | logOddK without the factor 2 | M2 | 13 |
| K3 | logOddK with P'/P for P'/(2P) | M3 | 12 |
| K4 | checkLogK without w·P'/(2P) | M4 | 4 |
| K5 | logOddK with the sign of a'·b flipped | M5 | 4 |
| K6 | logOddK without the norm | M6 | 11 |
| K7 | the run skips checkSrcH | M7 | 3 in v2 (1 in v1; **KEEP**: the `sourceMismatch` guard and v2's two `gen 0` guards) |
| K8 | the run skips checkCurve | M8 | 1 (**KEEP**: the `notCurve` guard) |
| K9 | the K certificate before ADR 0013's answer | M9 | 1 (**KEEP**: the `stage2a integral` pass-through guard, whose `K` certificate also passes) |
| K10 | logOddK without DK b | R1 | 3 |
| K11 | logOddK norm with b for b^2 | R2 | 11 |
| K12 | checkLogK sums only the last term | R4 | 4 |
| K13 | checkLogK ignores the coefficients | new | 12 |
| K14 | logOddK norm a^2 + b^2 P (a conjugation slip) | new | 12 |
| K15 | logOddK with u's norm halved (log u alone, not the pair) | new | 12 |

All 15 caught (`mutate.out`: every line `caught`, no other errors).

**Statement-level controls.** K1–K6 and K10–K15 make M1 false (they change the identity, not the
realization); K7 and K8 change only the run and need `sorry` in the answer's proof field, so the
axiom check catches them first (and M4 is false). K9 makes M5 false. Dropping `agree` from L5 makes
M1 false: a realization with `evK(x) = −X` satisfies every other field, and M1 fails for E1 and E3
(review L-1: `agree_witness.py`, exact SymPy; for E0 it still holds, so Appendix B's `B(−x)` guard
on E0 is only a `K(x)`-side proxy). The review gave every checker mutant (K1–K6, K10–K15, and its
`ofQ`-reading K16, K17) a concrete forgery on a checked curve that the mutant accepts and the real
checker rejects (`probe/Forge.lean`), so by the converse of M1 each makes M1 false in every
realization; and witnesses for `checkCurve` (`P = x²`) and `checkSrcH`.

## Commands run (2026-11-10)

All in a worktree at `origin/main` `4a70698` (the Mathlib pin), branch `adr15-2b2-quadratic`;
Lean runs under `flock ~/scratch/ci-local/lock timeout 900`.
- `cat Draft.lean Tests.lean > All.lean; lake env lean All.lean`: 0 errors, 8 `sorry` warnings
  (M1–M8), all 32 guards pass; 7.42 s, 3.47 GB peak (`/usr/bin/time`).
- `lake env lean Checks.lean`: the 30 names cited by the draft's plans and this ADR that are not
  declared in the draft (`deriv_eq_zero_of_isAlgebraic`, `chain_ruleK`,
  `HypRealization.logDeriv_pair`, `exists_hypRealization`, `checkRem_sound`, `ρS`, `ratFuncMap`,
  `iota`, `IsAlgClosed.lift`, `AlgebraicClosure`, …): exit 0. (A first version cited
  `logDeriv_pair` unqualified, which does not exist; the plans now cite
  `HypRealization.logDeriv_pair` and say its proof, not the lemma, is reused over `evK`.)
- `python3 ~/scratch/adr15/mutate.py`: 15 of 15 mutants caught (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr15/Draft.lean`: passed, 13 rows; the negative control fails as it should.
- `~/venvs/risch/bin/python -I notes/research/adr15-producer-proto.py --selftest`: 0 failures (the
  six path entries E0–E5 `integral`; the infinite-order special entry `1/((x+3)√(x³+1))` not).
- `… adr15-producer-proto.py --all …` (8 workers, 300 s per entry): first run on the 126
  irrational refusals, 26 min (classification; 32 `integral`). The re-runs below are sequential
  (`~/scratch/adr15/rerun*.py`, the same `one()` per entry).
  Re-runs of the Rubi-elementary failures after the sign fix (56 min: 1 more) and after the
  infinity fix (52 min: 13 more), and a regression run on the first 32 (under a minute, all still
  `integral`). Final: 45 (32 + 13; the second run's 1 is among the third run's 13).
- `~/venvs/risch/bin/python -I notes/research/adr15-torsion-proto.py --selftest` (0 failures) and
  `--all` (126 entries, 5 s): 52 genus-1 controls torsion; special: 15 torsion, 51 infinite order.
- `~/scratch/adr15/gen_tests.py` (Appendix B's E0–E5 from the prototype's certificates).

**v2** (2026-11-10, after the review; branch merged with `origin/main` `51689bb` first, then
`lake build Risch`, 3135 jobs):
- `lake env lean All.lean` (v2: L5's `hasGen` conjunct, two `gen 0` guards, the proxy label):
  0 errors, 8 `sorry` warnings, all **34** guards pass; 8.04 s, 3.49 GB peak.
- `python3 ~/scratch/adr15/mutate.py` on v2: 15 of 15 caught, the same counts as v1 except K7 (1 → 3: the two `gen 0` guards).
- `check_failure_sites.py` on v2: passed, 14 rows (the M-1 row added); the negative control fails as it should.
- The review's provenance check: `~/scratch/adr15/prov.py` (see the review note).
- `adr15-producer-proto.py --selftest` after the docstring change: 0 failures.

## Appendix A: the Lean draft (`~/scratch/adr15/Draft.lean`, verbatim, v2)

```lean
import Risch

/-!
# ADR 0015 draft: stage 2b-2, log-part certificates over a quadratic field on `y² = P`

ADR 0013's log certificate (F1–F5) with coefficients in a constant field `K` (in practice
`K = ℚ(√d)`, ADR 0012's `QF d`). The curve `P`, the source and the integrand `A + B·y` stay
rational (ADR 0011's `HypInput`, unchanged); the certificate's `w`, `cⱼ`, `aⱼ`, `bⱼ` live in `K(x)`
and `K`, and the identity is checked in `K(x)` with `P` and `B` read by ADR 0012's `ofQ`.
A realization over `K` extends ADR 0011's `HypRealization` with a ring hom `evK` on `K(x)` that
agrees with `ev` on `ℚ(x)` (`agree`, as ADR 0012's E9).

New, `K`-generic code; nothing in `Risch/Hyp/` (ADRs 0011 and 0013, owned by the radicals
session) is edited. In the library these would be `Risch/HypK/*.lean`.
`sorry` marks the statements to prove.
-/

universe u

namespace Risch.Draft15

open Risch Risch.G0 Risch.G0K Risch.Hyp
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `d/dx` on `K(x)`. -/
abbrev DK (g : LvlK K 0) : LvlK K 0 := (TowerK.base : TowerK K 0).D g

/-! ## L1–L2: the certificate and its check -/

/-- **L1.** A log term `c·(log u − log σu)`, `u = a + b·y`, with `c ∈ K` and `a, b ∈ K(x)`. -/
structure LogTermK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  c : K
  a : LvlK K 0
  b : LvlK K 0

/-- **L1.** The certificate: ADR 0013's curve part (`s, t`: a Bézout pair for `P` squarefree,
over `ℚ`), the algebraic part `w ∈ K(x)`, and the log terms. Witnesses only (rule 9c). -/
structure HypLogCertK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  s : Lvl 0
  t : Lvl 0
  w : LvlK K 0
  logs : List (LogTermK K)

/-- The curve part, as a stage-2a certificate (`checkCurve` reads only `s`, `t`). -/
def HypLogCertK.toCert (c : HypLogCertK K) : HypCert := ⟨c.s, c.t, 0, .sol 0⟩

/-- **L2.** ADR 0013's `logOdd` over `K(x)`: the odd part of `(log u)′ − (log σu)′`, over `y`. -/
def logOddK (P : LvlK K 0) (l : LogTermK K) : LvlK K 0 :=
  2 * (l.a * (DK l.b + l.b * DK P / (2 * P)) - DK l.a * l.b) / (l.a ^ 2 - l.b ^ 2 * P)

/-- **L2.** The checked identity, in `K(x)`, with the rational `P` and `B` read by `ofQ`:
`B = w′ + w·P′/(2P) + Σ c·logOddK`. -/
def checkLogK (inp : HypInput) (c : HypLogCertK K) : Bool :=
  decide (ofQ inp.B = DK c.w + c.w * DK (ofQ inp.P) / (2 * ofQ inp.P) +
    (c.logs.map fun l => LvlK.const l.c * logOddK (ofQ inp.P) l).sum)

/-! ## L3–L4: the answer and the run -/

/-- **L3.** Why the `K` log check refused (it claims nothing). -/
inductive HypKRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | identityFails
  deriving DecidableEq, Repr

/-- **L3.** The answer: ADR 0013's answer when it gives one (stage 2a's, `integralLog`,
`notElementaryLog`), else `integralLogK` from a checked certificate over `K`, else a refusal with
the three reasons. -/
inductive HypKResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : HypBResult inp)
  | integralLogK (c : HypLogCertK K)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse)

/-- **L4.** The run: ADR 0013's `rischHypB` first (unchanged), then the certificate over `K` on
its refusals. -/
def rischHypK (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (inp : HypInput) : HypKResult K inp :=
  match rischHypB prodA prodL inp with
  | .refused why whyLog =>
    match prodK inp with
    | none => .refused why whyLog .noCertificate
    | some c =>
      if hcur : checkCurve inp c.toCert = true then
        if hsrc : checkSrcH inp = true then
          if hl : checkLogK inp c = true then .integralLogK c (by simp [hcur, hsrc, hl])
          else .refused why whyLog .identityFails
        else .refused why whyLog .sourceMismatch
      else .refused why whyLog .notCurve
  | r => .base r

/-! ## L5: realizations over `K`, and the meaning -/

/-- **L5.** A realization over `K`: ADR 0011's (`ev` on `ℚ(x)`, `y`, constants `C`), and a ring
hom `evK` on `K(x)` that agrees with `ev` on `ℚ(x)` (as ADR 0012's E9 `agree`: the problem is
embedded the same way on both sides). -/
structure HypRealizationK (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput)
    (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L]
    extends HypRealization inp C L where
  evK : LvlK K 0 →+* L
  agree : ∀ g : Lvl 0, evK (ofQ g) = ev g

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **L5.** The log part's value: `Σ evK(c)·((log u)′ − (log σu)′)`. -/
def HypLogCertK.logValK {inp : HypInput} (R : HypRealizationK K inp C L) (c : HypLogCertK K) :
    L :=
  (c.logs.map fun l => R.evK (LvlK.const l.c) *
    (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
      Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-- **L5.** What an answer means: ADR 0013's meaning for its answers; for `integralLogK`, the
source names no generator (`srcVal` reads generators as `0`; as F3's E7 and ADR 0012's E9; review
M-1), and it is the even part plus `(w·y)′` and the log part: the certificate's antiderivative
read through the realization (as ADR 0013's G9). Refusals claim nothing. -/
def HypKResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.Holds R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ + c.logValK R
  | .refused .. => True

/-! ## Statements -/

/-- **M1 (the Liouville form over `K`).** With a checked curve and identity, in every realization
over `K` the odd part is `(w·y)′ + Σ evK(c)·((log u)′ − (log σu)′)`. *Proved by the review
(`probe/M1.lean`, `checkLogK_liouville'`; adopted with attribution): `chain_ruleK` with
`deriv_const_eq_zero` and `agree` at `x` give `(evK g)′ = evK(DK g)`; `agree` at `P` and
`HypRealization.deriv` give `y′`; the pair over `evK` (`HypRealization.logDeriv_pair`'s proof),
whose norm step is `ofQ P` not a square in `K(x)` (`toRK_ofQ`, `checkCurve_separable`,
`not_sq_of_squarefree`; `probe/Keys.lean`); the sum; the identity mapped by `evK`.* -/
theorem checkLogK_liouville [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (hc : checkCurve inp c.toCert = true) (hl : checkLogK inp c = true)
    (R : HypRealizationK K inp C L) :
    R.ev inp.B * R.y = (R.evK c.w * R.y)′ + c.logValK R := by
  sorry

/-- **M2 (`integralLogK`'s meaning).** A checked curve, source and identity give the source as the
even part plus the certificate's antiderivative, differentiated, in every realization over `K`.
*Plan: `srcVal_eq` (ADR 0011), then M1. (`integralLogK`'s `hasGen` conjunct is
`checkSrcH_hasGen`, in M4.)* -/
theorem checkLogK_srcVal [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
    (R : HypRealizationK K inp C L) :
    R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ + c.logValK R := by
  sorry

/-- **M3 (the corollary).** A checked curve, source and identity give an elementary integral of the
source. *Plan: as ADR 0013's G2: M1 is a Liouville form with constants `evK(c)` (K0:
`deriv_const_eq_zero`), H4 for the even part, `hasElementaryIntegral_of_hasLF`.* -/
theorem checkLogK_sound [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
    (R : HypRealizationK K inp C L) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **M4 (soundness of the run), for every three producers.** *Plan: `base` is ADR 0013's G3 on
`R.toHypRealization`; `integralLogK` is `checkSrcH_hasGen` and M2; refusals are `True`.* -/
theorem rischHypK_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).Holds R := by
  sorry

/-- **M5 (ADR 0013's answers unchanged).** When `rischHypB` answers, `rischHypK` returns it.
*Proved by the review (`probe/Inst.lean`, `rischHypK_base'`: `unfold`, `split`).* -/
theorem rischHypK_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (inp : HypInput)
    (h : ∀ why whyLog, rischHypB prodA prodL inp ≠ .refused why whyLog) :
    rischHypK prodA prodL prodK inp = .base (rischHypB prodA prodL inp) := by
  sorry

/-- **M6 (refusals, exactly).** The `K` reason is the first check that fails. -/
theorem rischHypK_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (why : HypRefuse) (whyLog : HypLogRefuse) :
    (rischHypK prodA prodL prodK inp = .refused why whyLog .noCertificate ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧ prodK inp = none) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .notCurve ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = false) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .sourceMismatch ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = true ∧ checkSrcH inp = false) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .identityFails ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = true ∧ checkSrcH inp = true ∧
          checkLogK inp c = false) := by
  sorry

/-- **M7 (non-vacuity), for every embedding.** A checked curve has a realization over `K` for every
embedding `σ : K →+* C`. *Proved by the review (`probe/M1.lean`, `exists_hypRealizationK'`):
H10 (`exists_hypRealization`) gives `R`; `evK := R.psi.comp (ρS C σ)`; `agree` from
`ρS C σ ∘ ofQ = iota` (`probe/Keys.lean`, `rhoS_ofQ`: `IsLocalization.ringHom_ext`,
`Polynomial.ringHom_ext`) and `R.ev_eq`; the constants from `toRK_const`, `ratFuncMap_C`,
`psi_C`. (It does not use `[Algebra.IsAlgebraic ℚ K]`.)* -/
theorem exists_hypRealizationK [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypCert}
    (hc : checkCurve inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (R : HypRealizationK K inp C L), ∀ k : K, R.evK (LvlK.const k) = algebraMap C L (σ k) := by
  sorry

/-- **M8 (consistency with stage 2a and ADR 0013's `notElementaryLog`).** A checked certificate
over `K` never coexists with a fully checked stage-2a inconsistency vector, nor with a checked
`notElementaryLog` pair. *Plan: a realization over `AlgebraicClosure ℚ` with some `σ` (M7; `K`
is algebraic over `ℚ`, so an embedding exists); M3 gives an elementary integral of the source;
H8's `notElementary` branch, or ADR 0013's G7 conjunct 4, gives its negation.* -/
theorem checkLogK_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true) :
    (∀ c₂ : HypCert, ∀ lam, c₂.lin = .incons lam →
      ¬ (checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
        checkLin inp c₂ = true)) ∧
    (∀ (cL : HypLogCert) (c₂ : HypCert), (∃ lam, c₂.lin = .incons lam) →
      ¬ (checkCurve inp cL.toCert && checkSrcH inp && checkRem inp cL c₂ = true)) := by
  sorry

end Risch.Draft15
```

## Appendix B: the tests (`~/scratch/adr15/Tests.lean`, verbatim, v2; compiled appended to Appendix A)

```lean
/-! ## Appendix B: tests (appended to the draft for compilation; `Tests.lean`) -/

namespace Risch.Draft15.Tests
open Risch Risch.G0 Risch.G0K Risch.Hyp Risch.Draft15 CompPoly

local notation "X" => Lvl.x 0
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (2 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (5 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

def kkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → String
  | .base (.stage2a (.integral ..)) => "stage2a integral"
  | .base (.stage2a (.notElementary ..)) => "stage2a notElementary"
  | .base (.stage2a (.refused _)) => "stage2a refused"
  | .base (.integralLog ..) => "integralLog"
  | .base (.notElementaryLog ..) => "notElementaryLog"
  | .base (.refused ..) => "base refused"
  | .integralLogK .. => "integralLogK"
  | .refused _ _ .noCertificate => "refused noCertificate"
  | .refused _ _ .notCurve => "refused notCurve"
  | .refused _ _ .sourceMismatch => "refused sourceMismatch"
  | .refused _ _ .identityFails => "refused identityFails"

/-- The run with no stage-2a or ADR 0013 certificate and the given certificate over `K`. -/
def runK {K : Type} [Field K] [DecidableEq K] [CharZero K] (inp : HypInput)
    (c : Option (HypLogCertK K)) : String :=
  kkind (rischHypK (fun _ => none) (fun _ => none) (fun _ => c) inp)


/-! ### Path tests (the prototype's certificates: stand-ins for S3's producer)

`ℚ(i)`: `∫ dx/(x√(x³ − 1))` and `∫ dx/(x⁴√(x³ − 1))`; `ℚ(√2)` on a genus-2 curve; a two-component
log part over `ℚ(i)` (one rational coefficient with `u` over `K`, one `i`-coefficient); `ℚ(√5)` with
an algebraic part; a residue at infinity only over `ℚ(i)` (E5). Each entry is a stage-2a and
ADR 0013 refusal today (`log producer: irrational residue`). -/

-- 1/(x*sqrt(x**3-1)): K = Q(sqrt(-1)); w = 0; logs = [(I/3, 1, -I)]
def inpE0 : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (-1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0) * X ^ 1))⟩
def cE0 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (1/3 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

-- 1/(x**4*sqrt(x**3-1)): K = Q(sqrt(-1)); w = 1/(3*x**3); logs = [(I/6, 1, -I)]
def inpE1 : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (-1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow .x 4) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (-1 : Lvl 0) * X ^ 4))⟩
def cE1 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((cc (⟨(1/3 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 3)),
   [⟨(⟨(0 : ℚ), (1/6 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

-- 1/(x*sqrt(x**6+2)): K = Q(sqrt(2)); w = 0; logs = [(sqrt(2)/12, 1, -sqrt(2)/2)]
def inpE2 : HypInput := ⟨((1 : Lvl 0) * X ^ 6 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (2 : Lvl 0) * X ^ 1))⟩
def cE2 : HypLogCertK (QF (2)) :=
  ⟨(((1 : Lvl 0)) / ((2 : Lvl 0))), (((-1 : Lvl 0) * X ^ 1) / ((12 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (2))),
   [⟨(⟨(0 : ℚ), (1/12 : ℚ)⟩ : QF (2)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (2))), (cc (⟨(0 : ℚ), (-1/2 : ℚ)⟩ : QF (2)))⟩]⟩

-- x**2/(sqrt(x**4-1)*(x**4+1)): K = Q(sqrt(-1)); w = 0; logs = [(1/16, x**4 + 2*x**2 - 1, 2*x), (I/16, x**4 - 2*x**2 - 1, 2*I*x)]
def inpE3 : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0)), (.mul (.pow .x 2) (.inv (.mul .y (.add (.pow .x 4) (.rat (1 : ℚ)))))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 2) / ((1 : Lvl 0) * X ^ 8 + (-1 : Lvl 0)))⟩
def cE3 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(1/16 : ℚ), (0 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)⟩, ⟨(⟨(0 : ℚ), (1/16 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(-2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (2 : ℚ)⟩ : QF (-1)) * tt)⟩]⟩

-- (3*x**2+2)*sqrt(x**4+5)/x**7: K = Q(sqrt(5)); w = (-4*x**4 - 45*x**2 - 20)/(60*x**6); logs = [(sqrt(5)/40, x**4 + 20/3, -sqrt(5)*x**4/15 - 4*sqrt(5)/3)]
def inpE4 : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (5 : Lvl 0)), (.mul (.mul (.add (.mul (.rat (3 : ℚ)) (.pow .x 2)) (.rat (2 : ℚ))) .y) (.inv (.pow .x 7))), ((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7))⟩
def cE4 : HypLogCertK (QF (5)) :=
  ⟨(((1 : Lvl 0)) / ((5 : Lvl 0))), (((-1 : Lvl 0) * X ^ 1) / ((20 : Lvl 0))), ((cc (⟨(-1/15 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(-3/4 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 2 + cc (⟨(-1/3 : ℚ), (0 : ℚ)⟩ : QF (5))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 6)),
   [⟨(⟨(0 : ℚ), (1/40 : ℚ)⟩ : QF (5)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(20/3 : ℚ), (0 : ℚ)⟩ : QF (5))), (cc (⟨(0 : ℚ), (-1/15 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(0 : ℚ), (-4/3 : ℚ)⟩ : QF (5)))⟩]⟩


-- x/sqrt(1-x**4): K = Q(sqrt(-1)); w = 0; logs = [(-I/4, x**2, -I)] (residue at infinity only:
-- `u = x² − i·y` has norm `−1`, a unit, as ADR 0013's Pell cases but over `ℚ(i)`)
def inpE5 : HypInput := ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul .x (.inv .y)), ((0 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0)))⟩
def cE5 : HypLogCertK (QF (-1)) :=
  ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (-1/4 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

#guard runK inpE0 (some cE0) == "integralLogK"
#guard runK inpE1 (some cE1) == "integralLogK"
#guard runK inpE2 (some cE2) == "integralLogK"
#guard runK inpE3 (some cE3) == "integralLogK"
#guard runK inpE4 (some cE4) == "integralLogK"
#guard runK inpE5 (some cE5) == "integralLogK"
-- E5 with the coefficient doubled (the residue at infinity counted at both places): rejected
#guard runK inpE5 (some { cE5 with logs := [⟨⟨0, -1/2⟩, cc ⟨1, 0⟩ * tt ^ 2, cc ⟨0, -1⟩⟩] }) ==
  "refused identityFails"
#guard checkLogK inpE0 cE0 && checkLogK inpE3 cE3 && checkLogK inpE4 cE4

/-! ### Every refusal, with its honest control (the path tests above) -/

#guard runK inpE0 (none : Option (HypLogCertK (QF (-1)))) == "refused noCertificate"
#guard runK inpE0 (some { cE0 with s := 0 }) == "refused notCurve"
#guard runK { inpE0 with src := .y } (some cE0) == "refused sourceMismatch"
-- a source naming a generator (read as `0` by `srcVal`; review M-1): refused by `toH`
#guard runK { inpE0 with src := .gen 0 } (some cE0) == "refused sourceMismatch"
#guard runK ⟨(1 : Lvl 0) * X ^ 3 + 1, .gen 0, 0, 0⟩
  (some (⟨1, -X / 3, 0, []⟩ : HypLogCertK (QF (-1)))) == "refused sourceMismatch"
#guard runK inpE0 (some { cE0 with logs := [] }) == "refused identityFails"

/-! ### Forgeries (rule 9b) -/

-- the conjugate coefficient alone: rejected …
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, -1/3⟩, cc ⟨1, 0⟩, cc ⟨0, -1⟩⟩] }) ==
  "refused identityFails"
-- … the conjugate `u` alone: rejected …
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, 1/3⟩, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) ==
  "refused identityFails"
-- … the Galois conjugate of the whole certificate (both): accepted (honest: the other embedding)
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, -1/3⟩, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) == "integralLogK"
-- one of the two components of E3 alone: rejected (each is needed)
#guard runK inpE3 (some { cE3 with logs := cE3.logs.take 1 }) == "refused identityFails"
#guard runK inpE3 (some { cE3 with logs := cE3.logs.drop 1 }) == "refused identityFails"
-- the algebraic part dropped: rejected
#guard runK inpE1 (some { cE1 with w := 0 }) == "refused identityFails"
#guard runK inpE4 (some { cE4 with w := 0 }) == "refused identityFails"
-- `√2` read as `−√2` in the coefficient only: rejected
#guard runK inpE2 (some { cE2 with logs := [⟨⟨0, -1/12⟩, cc ⟨1, 0⟩, cc ⟨0, -1/2⟩⟩] }) ==
  "refused identityFails"
-- a certificate of another integrand (E1's for E0's problem): rejected
#guard runK inpE0 (some cE1) == "refused identityFails"

/-! ### Degenerate settings (checklist item 2) -/

-- a zero log term (`a = b = 0`) is inert (ADR 0013's decision 3, over `K`)
#guard runK inpE0 (some { cE0 with logs := cE0.logs ++ [⟨⟨5, 7⟩, 0, 0⟩] }) == "integralLogK"
-- a zero coefficient is inert
#guard runK inpE0 (some { cE0 with logs := cE0.logs ++ [⟨0, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) ==
  "integralLogK"
#guard logOddK (ofQ inpE0.P) (⟨⟨5, 7⟩, 0, 0⟩ : LogTermK (QF (-1))) == 0
-- `K = ℚ`: ADR 0013's certificate of `∫ dx/(x√(x³ + 1))`, read over `ℚ`, passes
def inpQ : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))),
  ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def cQ : HypLogCertK ℚ := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
#guard runK inpQ (some cQ) == "integralLogK"
-- the zero integrand with the empty certificate (`w = 0`, no log terms) over `ℚ(i)`
#guard runK ⟨(1 : Lvl 0) * X ^ 3 + 1, .rat 0, 0, 0⟩
  (some (⟨1, -X / 3, 0, []⟩ : HypLogCertK (QF (-1)))) == "integralLogK"
-- the empty certificate on an input with residues: rejected (E0 above, `logs := []`)
-- `d = 4` is a square: no `Field (QF 4)` instance can be built (its `Fact` is false)
example : IsSquare (4 : ℚ) := ⟨2, by norm_num⟩

/-! ### ADR 0013's answers are unchanged (M5): `rischHypB` answers first -/

def cQB : HypLogCert := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
#guard kkind (rischHypK (fun _ => none) (fun _ => some cQB) (fun _ => some cE0) inpQ) ==
  "integralLog"
-- stage 2a's answers pass through, `integral` and `notElementary`, whatever the `K` producer offers
def inpI2 : HypInput := ⟨(1 : Lvl 0) * X ^ 3 + 1, .mul (.pow .x 2) (.inv .y), 0, X ^ 2 / ((1 : Lvl 0) * X ^ 3 + 1)⟩
def inpN2 : HypInput := ⟨(1 : Lvl 0) * X ^ 3 + 1, .inv .y, 0, 1 / ((1 : Lvl 0) * X ^ 3 + 1)⟩
#guard kkind (rischHypK (fun _ => some ⟨1, -X / 3, 0, .sol (2/3)⟩) (fun _ => none)
  (fun _ => some (⟨1, -X / 3, cc ⟨2/3, 0⟩, []⟩ : HypLogCertK (QF (-1)))) inpI2) == "stage2a integral"
#guard runK inpI2 (some (⟨1, -X / 3, cc ⟨2/3, 0⟩, []⟩ : HypLogCertK (QF (-1)))) == "integralLogK"
#guard kkind (rischHypK (fun _ => some ⟨1, -X / 3, 0, .incons [1]⟩) (fun _ => none)
  (fun _ => some cE0) inpN2) == "stage2a notElementary"
-- a stage-2a refusal and an ADR 0013 refusal reach the `K` check
#guard kkind (rischHypK (fun _ => none) (fun _ => some cQB) (fun _ => some cE0) inpE0) ==
  "integralLogK"

/-! ### A proxy for the `agree` control (review L-1). No guard can see a realization field; the
statement-level witnesses are E1 and E3 (the checklist). This guard is only the `K(x)` side: the
certificate of `B` does not certify `B(−x)`. (On E0 itself, whose right-hand side does not depend
on `evK(x)`, M1 would still hold without `agree`.) -/
#guard !checkLogK { inpE0 with B := ((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1) } cE0

end Risch.Draft15.Tests
```
