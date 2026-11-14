# ADR 0027: the complete torsion test for genus 2–3 (Theorem K; one prime decides)

**Status:** draft v1.1 (2026-11-14): v1 with the lead's answers to the four open questions
(below), including one definition change (`checkK` loses its genus conjunct). Not signed off; the
independent review is starting.
- **Number:** reserved in `notes/decisions/RESERVED.md` on `main` (rule 14b). The row was recorded by
  the ADR 0028 session from this branch's reservation commit `9342798` ("Commands run").
- **Basis:**
  - the spike `spike/torsion-complete` (`REPORT.md`, `THEOREM-K.md`; commits `736d1f5`, `b94a091`,
    `15bd893`);
  - the independent review of Theorem K (`~/scratch/review-thmk/REPORT.md`, 2026-11-14): "no gap in
    the proof"; findings H-1, M-1 to M-3, L-1 to L-6;
  - the lead's brief of 2026-11-14 (below).
- **Lean draft:** Appendix A (`~/scratch/adr27/Draft.lean`, verbatim). It compiles against
  `origin/main` `6387cd0`, and again after merging `origin/main` `cf9fd6f` (branch `adb52a1`), with 0
  errors and 23 `sorry`, one per statement T1–T23.
- **Tests:** Appendix B (`~/scratch/adr27/Tests.lean`, verbatim; compiled appended to Appendix A).
  80 `#guard`s, all passing. Two deliberately false guards fail, as a control on the harness.
- **Mutation spec:** `notes/decisions/0027-mutants.json` (a copy of `~/scratch/adr27/mutants.json`);
  the table is under "Pre-sign-off checklist", item 8.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## The lead's answers to v1's open questions (2026-11-14)

1. **Keep ADR 0023's search in front.** `rischK` runs `rischJac` first, unchanged, as drafted
   (decision 1).
2. **The torsion verdict is not in this ADR.** Calling ADR 0013/0015's checkers on torsion answers
   is recorded as **the follow-up that completes integration end to end** ("Follow-ups").
3. **Yes: merge a soundness milestone K0–K5 before K6** ("Stages").
4. **Drop the genus conjunct from `checkK`; the genus `≤ 3` restriction belongs in T19.**
   - **The definition change (v1.1):** `checkK = checkRes && (prime part)`.
   - **Why it is safe:** soundness (T9–T11) holds in every genus.
   - **Where the restriction now lives:**
     - T19, which has `hscope : inScopeK inp = true`;
     - T21, which has the same hypothesis;
     - the run, whose search runs only in scope (`rischK`; T13/T18 unchanged).
   - **Draft, tests and mutation spec updated:**
     - T9/T10's embedded proofs read `h.1` for `h.1.1`;
     - one test comment changed;
     - mutant M36 (the conjunct) is removed from the spec, with its equivalence entry;
     - the mutation table was re-run (item 8).

## The lead's brief (2026-11-14)

"Draft the ADR … for the complete torsion test, genus 2–3:
- H-1: the checker verifies `deg f = 2g + 1`, `X.u` monic with `deg X.u ≤ g`, `deg X.v < deg X.u`,
  `(f − v²) % u = 0`; Prop. 5.1 stated for `X` reduced of degree `≤ g = (deg f − 1)/2`; `decide1`'s
  reducedness of `cnsmul` as a hypothesis or a check; both forgeries (`Forge.lean`) as permanent
  tests.
- M-1: the root-free construction of the per-disc factors (branch splitting via Weierstrass
  preparation or Hensel; characteristic polynomials of `y` and `x^g/y`), budgeted in K3/K4.
- M-2: the unramified model as pairs over `ℚ_[p]` with the max norm.
- M-3: cite Coleman Lemma 3.2; correct the Prop. 5 explanation.
- L-1 to L-6 as the review proposes; in particular L-5: state the completeness claim for good
  primes with `p > g`, split in `ℚ(√d)`, with `F_p`-rational centres, and plan K6 to prove such
  primes exist for genus `≤ 3` (all centres are rational there).

Statements and definitions verbatim in appendices, the full pre-sign-off checklist
(`mutate_common.py`, failure-site check, statement-level controls), stop triggers, and an
estimate."

## Summary

**What it answers.** On ADR 0023's inputs in genus 2 and 3 (`y² = P`, `deg P ∈ {5, 7}`, residue
divisor `D` over `ℚ(√d)`), the question "does `D` have finite order?" is **decided**, with no open
existence question. It is answered at the first prime that gives a certificate:
- **torsion:** `m·D = 0` exactly (the order divides `m`); or
- **`notElementaryK`:** `X = red(m·D)` is nonzero and passes the exact kernel criterion `kcheck`.

**The one-prime decision.**
1. Take an odd prime `p` where `P` has good reduction, `p > g`, and `p` splits in `ℚ(√d)` (any odd
   `p` for rational residue data).
2. The run computes `m = ord(D mod 𝔭)` (Cantor over `F_p`, ADR 0023's `ordMod`) and
   `X = red(m·D)` (Cantor over `ℚ(√d)`).
3. **`X = 0`:** `D` is torsion.
4. **`X ≠ 0`:** `X` lies in the kernel of reduction. **Theorem K** (the kernel of reduction is
   torsion-free for odd `p` and good reduction; Coleman 1985 Lemma 3.2, review M-3) makes `X`, and
   hence `D`, of infinite order.

The checker does not trust "`X` lies in the kernel". It certifies it from exact data (`kcheck`,
THEOREM-K §5):
- **validity and reducedness** (review H-1);
- **the finite part** (Newton polygon);
- **the reduced centres** (witnessed factorization);
- **even Weierstrass multiplicities**;
- **branch balance by exact traces**.

**Why this replaces ADR 0023's open question.**
- ADR 0023 searches for an admissible `B = red(kD + T)` with `E ≡ B`. Whether one always exists,
  N(D), is open, and false without shifts.
- Here no search over `k` or shifts is needed. Every eligible prime gives an answer (T19), and
  eligible primes exist (T20). So **the run never answers `noPrime` once the bounds are large
  enough (T21)**.

**What it adds to the library** (new files only, `Risch/JacK/`; ADR 0023's definitions are reused
unchanged):
- the computable definitions K1–K13;
- 23 statements T1–T23:
  - **the algebraic core** (T1–T6): the log congruence (T1, proved in scratch), its
    conjugate-pair form (T2, review M-2), power sums as residues (T3, T4), the rank lemma (T5), and
    the linear-algebraic core (T6);
  - **the geometric chain** (T7–T9): the criterion's soundness (T7, Prop. 5.1), Theorem K at curve
    level (T8), and the divisor facts (T9);
  - **the run's soundness and characterization** (T10–T18);
  - **completeness** (T19–T21);
  - **non-vacuity** (T22, T23).

**Corpus impact today: none** (as ADR 0023: no corpus entry needs a genus `≥ 2` refutation). The
value is a decision procedure in place of a characterized `unknown`.

**Plan:** stages K0–K6, an estimated **12,500–25,400 Lean lines** (my guess, "Stages"), with stop
triggers S1–S11. **The soundness milestone K0–K5 merges before K6** (lead, answer 3).

## Context

- **ADR 0023** (signed off, built through J5i):
  - `rischJac` answers `notElementaryJac` when a shifted certificate is found within the bounds;
  - it refuses with `noCertificate b` otherwise (V13, V14);
  - whether a certificate always exists is open (ADR 0023 "Decisions", item 3).
- **The spike `spike/torsion-complete`** (2026-11-14) found angle (b): one prime decides, through
  the kernel of reduction.
  - **Numerically:** `red(m·D)` was in the kernel at every good prime tested (308 of 308). Only
    10% of the cases lie entirely in the disc at `∞`. The rest are pairs `Q̄ + ιQ̄` (156 of 194 in
    genus 2) or Weierstrass pairs.
  - **Paper proof:** `THEOREM-K.md`.
  - **Lean:** the log congruence (proved, scratch) and the exact criterion (prototype, 46 guards).
  - **TC8:** 77 of 168 pair centres have conjugate points over `F_{p²}`, even in genus 2.
- **The review** (independent, 2026-11-14):
  - "No gap in the proof", and the statement is classical (Coleman 1985 Lemma 3.2).
  - **H-1:** the prototype `kcheck` accepted two forgeries. It did not check `deg f = 2g + 1` or
    `deg u ≤ g`.
  - **M-1** (root-free factors), **M-2** (the unramified model), **M-3** (citations),
    **L-1 to L-6**.
  - Resolutions are in the next section.

## Review findings and their resolution

| finding | resolution in this draft |
|---|---|
| **H-1** (unchecked preconditions; two forgeries accepted) | `kcheck` computes `g = (deg P − 1)/2` from `P` (no free `g`) and runs `validRed` (K2): `deg P` odd, `u` monic, `deg u ≤ g`, `v = 0 ∨ deg v < deg u`, `u ∣ P − v²`, plus `deg u ≥ 1` and `g < p`. T7 (Prop. 5.1) has no separate reducedness hypothesis: `validRed` is a conjunct of `kcheck`, so T7 holds for *every* `X` that passes. `decide1`'s reducedness is now a **check**: the run's `X = cnsmul …` must pass `validRed` like any other input (H-1's "hypothesis or check": check). Both forgeries are permanent tests (Appendix B, "The review's forgeries"): forgery 1 (`deg u = 6 > g`) is refused by `validRed`; forgery 2 (true genus 3 at `p = 3`) is refused by `g < p`, with `g` computed |
| **M-1** (root-free per-disc factors) | Budgeted in K3 and K4 ("Decisions", item 6). The branch split is by **idempotents**. On the `x`-disc algebra `A = ℚ_p⟦t⟧/(u_c)`, `ε = v·Y⁻¹` satisfies `ε² = 1`, so `e± = (1 ± ε)/2` split `A = A₊ × A₋` (`p` odd). Then `W_U` and `W_ι` are the characteristic polynomials of `t` on `A₊` and `A₋`. At the Weierstrass discs and at `∞`, the factors are the characteristic polynomials of `s = y` and of `t = x^g/y` on the disc algebra. The disc algebra itself comes from Weierstrass preparation of `u(c̃ + t)` (`PowerSeries.exists_isWeierstrassFactorization`, `#check`ed on the pinned Mathlib) |
| **M-2** (the unramified model) | Two parts. (a) **The algebra stays over `ℚ_p`:** for a conjugate pair, `P = A + √a B` and `Q = A − √a B`, and the log congruence is stated for `(A, B)` over `ℚ_p` (**T2**, `log_congr_conj`; GP: 0 violations in 7,540 checks, 2 negative controls fail). The Taylor coefficients are rescaled by `√a` (review M-2's normalization `y = √a·Y₀`), so `Λ`, `M·δ` and T6 are all over `ℚ_p`. (b) **Only `tiny_abel`'s conclusion `Λ = 0` for conjugate pairs needs the field `ℚ_p(√a)`.** It is modelled as pairs over `ℚ_[p]` with the max norm (stage K1b). This is a proof-internal object: no statement mentions it |
| **M-3** (citations) | "Sources" cites Coleman 1985 **Lemma 3.2** (p. 131, page image re-read) as the classical statement, Prop. 3.1 for the integrals criterion, and Silverman VII.3.1, VII.3.4(b), Application 3.5. The Prop. 5 explanation is corrected: Prop. 5 is a stronger, non-torsion statement whose bound `g ≤ p − 2` comes from a zero count, while Theorem K concerns only torsion, with the classical condition `e < p − 1` |
| **L-1** (Lemma S wording) | Taken into the proof sketch of T8: `a, b` coprime in the UFD `O_{𝒞,P̄}` (coprimality survives completion); "after enlarging `O` (unramified)" at non-rational closed points |
| **L-2** (the residue step) | T8's sketch states the termwise-residue argument. The Stichtenoth page stays "unverified" |
| **L-3** (hypothesis table) | Recorded: `p > g` is the criterion's need (T7), not Theorem K's (T8 has no `p > g`); rationality over an unramified extension suffices; `e ≤ p − 2` is not needed for this route, which uses split primes only (T8's `hσ`) |
| **L-4** (Lemma L in Lean matches) | T1 is the scratch statement, restated over the library's `Bdd` |
| **L-5** (completeness claims) | T19 is stated for **eligible** primes (K13): odd, `p > g`, good reduction, split in `ℚ(√d)` or rational data, `D` `𝔭`-integral. `F_p`-rational `x̄`-centres are automatic in genus `≤ 3` (THEOREM-K Remark 1.3) and are part of T19's proof, not a hypothesis. T20 (K6) proves eligible primes exist. Genus `≥ 4` is out of scope (`inScopeK`) |
| **L-6** (smaller checks) | No change needed |

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Coleman, "Torsion points on curves and p-adic Abelian integrals", *Annals* 121 (1985) | **Lemma 3.2, p. 131**: `K` the maximal unramified extension of `ℚ_p`, `G` a commutative group scheme over `R`, `U` a residue class with `U(K) ∩ G(ℂ_p)_Tor ≠ ∅`; if `p ≠ 2`, `Λ: U(K) ≅ pT(R)`. The proof reduces to `U` the kernel of reduction, "a well-known result on the logarithm of a formal group defined over `R`". Since `Λ` kills torsion and is injective on `U(K)`, the kernel is torsion-free. **Prop. 3.1**, same page: `ι(P) − ι(Q)` is torsion iff all `∫_Q^P ι*ω = 0` | page image checked (the reviewer's render, `~/scratch/review-thmk/img/c85-22.png`, re-read for this draft) |
| Coleman, *Effective Chabauty*, *Duke* 52 (1985), Prop. 5 p. 769 | `g ≤ p − 2`; `P₀, …, P_g` in one non-Weierstrass residue class are affinely independent. A non-torsion statement, proved by a zero count (its Lemma 2). **Not** the source of Theorem K | the reviewer (page image); ADR 0023's reading |
| Cassels–Flynn, *Prolegomena*, Ch. 7 §4, Thm 7.4.1 and Corollary, p. 70 | genus 2: torsion in the kernel is `p`-power torsion with `v(s) ≤ 1/(pⁿ − pⁿ⁻¹)`; over `ℚ_p` the kernel is torsion-free; hypotheses: integral coefficients | page image checked (spike, PDF p. 85; the reviewer, again) |
| Silverman, AEC (2nd ed.), VII.3.1 p. 192, VII.3.4(b) p. 193, Application 3.5 p. 194 | genus 1: `E₁(K)` has no prime-to-`p` torsion; the `pⁿ`-torsion bound (so for `g = 1`, Theorem K over `ℚ_p`, `p` odd); a 2-torsion point in `E₁(ℚ₂)` (so `p = 2` is genuinely excluded) | the reviewer (text layer) |
| Grant, "Formal groups in genus two", *Crelle* 411 (1990), Cor. 4.5, Thm 4.6, pp. 118–119 | genus 2: `J₀ ≅ 𝔪 × 𝔪`, integral formal group law | text layer (spike) |
| Stichtenoth, Cor. 4.3.3 (Residue Theorem) | used in T8's proof, over an algebraically closed constant field | **unverified page** (L-2) |
| `THEOREM-K.md` (spike step 2) and the review | the proof, and its check | this session's own work, and the reviewer's |
| ADR 0023, ADR 0020 | the residue witnesses, `checkRes`, Cantor, `ordMod`, `redMP`, `sqrtsFor`, the realization language | the repo at `6387cd0` |

## Scope

**In:**
- ADR 0023's inputs in **genus 2 and 3** (`deg P ∈ {5, 7}`): residue witnesses that pass
  `checkRes`, and `D` over `ℚ(√d)`.
- Rational residue data at any odd prime. Irrational data at split primes.

**Out:**
- **Genus `≥ 4`**: `outOfScope`, with ADR 0023's refusal kept. There, pair centres can be
  non-rational over `F_p` (the review found 7 of 32 at `p = 3`), and the criterion and the proof
  need unramified extensions in `x` as well.
- **Inert primes for irrational data:** skipped (they are not eligible). Theorem K holds there, but
  `kcheck` reduces through a degree-1 `𝔭`.
- **Even degree, superelliptic, general curves:** ADR 0023's "Toward general curves" stands.
- **The verdict on torsion `D`** (elementary or not): ADR 0013/0015's, as in ADR 0023. `torsionK m`
  is a refusal that cites `m`.

## Decisions proposed

1. **Architecture.** `rischK` (K9) runs ADR 0023's `rischJac` unchanged.
   - It acts only on `rischJac`'s `noCertificate b'` refusal. It then re-runs the same residue
     producer `prodR`, checks `checkRes` and the scope, and searches primes (`searchK`).
   - Every other `rischJac` answer is returned as `jac` (T13).
   - A caller may pass `b` with `maxP = maxK = 0` to skip ADR 0023's search (Appendix B's path
     tests do).
   - New files only (`Risch/JacK/`). No edits to `Risch/Jac/`, so no signed-off definition changes.
2. **The certificate** (K6, witnesses only, rule 9c): the residue witnesses (`TorCert`, checked by
   `checkRes`), the embedding `e = (p, s, k, sk)`, `m`, and the criterion's witnesses (centres,
   `q`, a squarefree witness).
   - **`X = cnsmul g (polyQF d P) D m` is computed by the checker** (`XK`), never supplied.
   - **`m` is not trusted:** any `m ≥ 1` whose check passes is sound.
3. **The criterion** (K5, `kcheck`):
   - `validRed` (H-1), `deg u ≥ 1`, `g < p` (`g` computed);
   - `P` `p`-integral, `lc(P)` a unit, `P̄` squarefree (witness `(s, t)`);
   - the finite part `ū_fin` (K3) equals `∏ (x − cᵢ)^{nᵢ}`, with distinct centres and `nᵢ ≥ 1`;
   - even multiplicities at Weierstrass centres;
   - the Bézout witness `q ≡ (x − a)^{−M} (mod u)`, with `a` and `M = #centres + g` computed;
   - at every non-Weierstrass centre, `Tᵢ = Tr(v · ∏_{j≠i}(x − cⱼ) · q) ≡ 0 (mod 𝔭)`.
4. **The `𝔭`-adic embedding of `ℚ(√d)`** (K1). `√d ↦ sk ∈ ℤ` with `p^k ∣ sk² − d` and `sk ≡ s`
   (`pembOK`; a witness, produced by Hensel, `henselSqrt`).
   - Valuations are read through `a + b·sk`, but only when *resolved*: the image's valuation is
     below `v_p(b) + k`.
   - Reductions need `v_p(b) + k ≥ 1`. Otherwise the check refuses, and the producer raises `k`
     (up to `maxK`).
   - For rational data, only real parts are read.
5. **The torsion answer** (K6, `checkKTor`): `checkRes`, `m ≥ 1`, and `(XK inp c).u` of degree 0.
   - T15: `m·D` is principal in every realization. T16: it excludes a non-torsion certificate on
     the same residue data.
6. **The proof architecture** (T1–T9). Steps 6–8 of THEOREM-K are the linear-algebraic core T6,
   fed by:
   - the log congruences T1 (split pairs, Weierstrass discs, `∞`) and T2 (conjugate pairs);
   - the power-sum identities T3, T4;
   - the rank lemma T5.

   The geometric chain is:
   - **T7** (Prop. 5.1): `kcheck` ⇒ the disc pattern (K1) over `ℚ̄_p = PadicAlgCl p` (K12's
     `K1Pattern`).
   - **T8** (Theorem K): the disc pattern ⇒ no positive multiple of `X` is principal, in a
     realization over `ℚ̄_p`.
   - **T9** (the divisor facts): the run's certificate ⇒ `N·X` is never principal, in any
     realization. Its proof, *our reading*: ADR 0023's V6 (`principal_descent`) with `E = X`,
     `B = 0` gives `A + B₁y` over `ℚ(√d)` in every realization; then a realization over
     `PadicAlgCl p` and an embedding agreeing with `e` (`pembOK` ⇒ Hensel), T7 and T8.
   - **The per-disc factors (M-1)** are built root-free inside the proofs of T7/T8 (item 6 of the
     review table above); no statement needs them.
7. **Completeness (L-5).**
   - **T19:** at an eligible prime (K13), `stepK` finds a certificate once `maxK` is large enough.
     The proof needs:
     - the reduction homomorphism: Lemma S in general form (nonzero per-disc degrees), and
       uniqueness of reduced representatives over `F_p`;
     - Cantor's relations V2/V3 over `F_p`;
     - the counting fuel.
   - **T20:** eligible primes exist. This is elementary: infinitely many primes split in `ℚ(√d)`
     avoid any finite set.
   - **T21:** the totality headline.
8. **The fuel for `m`** (K7, `ordFuelK`): `(g + 1)·p^{2g} + 1`, at least the number of reduced
   pairs over `F_p`.
   - No Weil bound is needed (ADR 0023's `ordFuel` is a Weil-bound fuel, untrusted there).
   - Here T19 needs the fuel to suffice, and counting gives that.
9. **Provenance bodies** (rule 9c; for sign-off as definitions): `stepK`, `searchK`, `rischK`. They
   fix which prime, `s`, `m` and witnesses are cited. Soundness does not depend on them (T12 holds
   for every producer), but the cited sub-problems do. The untrusted helpers are `multAt`,
   `bezout1`, `henselSqrt` and `kprod`.

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content |
|---|---|---|
| K1 | `vnat`, `vq`, `PEmb`, `embQ`, `resolved`, `vEmb`, `redEmb`, `pembOK`, `ratMP` | `p`-adic valuation of rationals (fuel); the `𝔭`-adic image of `ℚ(√d)` at precision `k`, resolved valuations and reductions; the embedding's check; rational pairs |
| K2 | `validRed` | **(H-1)** valid and reduced, `deg u ≤ (deg f − 1)/2`, `deg f` odd |
| K3 | `coeffs`, `ofList`, `finPart` | the finite part of `u` (Newton polygon) and its reduction |
| K4 | `psums`, `tr` | Newton's power sums; traces |
| K5 | `KWit`, `freeRes`, `qPoly`, `kcheck` | the criterion's witnesses and **the kernel criterion** |
| K6 | `KCert`, `XK`, `inScopeK`, `checkKPrime`, `checkK`, `checkKTor` | the certificate; `X = red(m·D)` computed; the checks. **v1.1:** `checkK` has no genus conjunct; `inScopeK` is the run's and T19/T21's scope only (lead, answer 4) |
| K7 | `multAt`, `bezout1`, `henselSqrt`, `kprod` (untrusted), `ordFuelK` | the producer; the counting fuel |
| K8 | `KBounds` | `maxP`, `maxK` |
| K9 | `stepK`, `searchK`, `rischK` | **provenance bodies**: one prime; the search; the run |
| K10 | `KRefuse`, `KResult` | `torsionK m`, `noPrime b bK`, `outOfScope b`; `jac`, `notElementaryK`, `refused` |
| K11 | `KResult.Holds` | `notElementaryK` as ADR 0023's J12; refusals claim nothing |
| K12 | `GoodRed`, `K1Pattern`, `polyCl`, `EmbAgrees`, `psumZ`, `revPS` | proof-side: good reduction; **the disc pattern over `ℚ̄_p`** (THEOREM-K Def. 1.1, with roots in `PadicAlgCl p`); the embedding agrees with `e`; power sums as residues; `W*` |
| K13 | `Eligible` | the eligible primes (L-5) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| T1 | `log_congr` | **Lemma L**: `L = −log(P/Q) ≡ −(P − Q) (mod p^{μ+1})` | K1 (proved in scratch) |
| T2 | `log_congr_conj` | **Lemma L for conjugate pairs**, over `ℚ_p` (M-2): `L₀ ≡ −2B` | K1 |
| T3 | `psum_gen` | **Lemma P**: `W* · Σ_{n≥1} Sₙ zⁿ = −z (W*)′` | K1 |
| T4 | `res_psum` | **Lemma P**: `res_W(F W′) = Σ Fₙ Sₙ(W)`, convergent | K1 |
| T5 | `rank_hermite` | **Lemma R's core**: Hermite interpolation with `t` top coefficients | K1 |
| T6 | `kernel_core` | **Steps 6–8**: congruences, `Λ = 0` and full column rank ⇒ every `Δ = 0` | K1 |
| T7 | `kcheck_pattern` | **Prop. 5.1**: `kcheck` passes ⇒ the disc pattern over `ℚ̄_p`, for an agreeing `σ` | K4 |
| T8 | `kernel_K` | **Theorem K**: odd `p`, good reduction, `X` valid, reduced, `1 ≤ deg ≤ g`, with the disc pattern, `σ(√d) ∈ ℚ_p` or `X` rational ⇒ `N·X` not principal (realization over `ℚ̄_p`) | K2, K3, K5 |
| T9 | `divisor_factsK` | V8′: a checked certificate ⇒ `N·X` not principal, any realization | K5 |
| T10 | `checkK_infinite_order` | V9′: `N·D` not principal | K5 |
| T11 | `checkK_not_elementary` | V10′: no elementary integral | K5 |
| T12 | `rischK_sound` | V11′: every answer holds, every producer, all bounds | K5 |
| T13 | `rischK_jac` | V12′: `rischJac`'s answers other than `noCertificate` are kept | K5 |
| T14 | `checkK_consistent` | V15′: never with a checked `integralLogK` | K5 |
| T15 | `checkKTor_principal` | the torsion certificate: `m·D` principal | K5 |
| T16 | `checkK_checkKTor` | the two certificates exclude each other | K5 |
| T17 | `searchK_none_iff` | the refusal, characterized: every prime `≤ maxP` stepped to nothing | K5 |
| T18 | `rischK_src` | where every K-answer comes from (unconditional) | K5 |
| T19 | `stepK_complete` | **completeness** at an eligible prime, for `maxK` large enough | K6 |
| T20 | `exists_eligible` | **K6**: an eligible prime exists | K6 |
| T21 | `rischK_total` | **totality**, genus 2–3: for large bounds, never `noPrime` | K6 |
| T22 | `kernel_K_nonvacuous` | T8's hypotheses are satisfiable (except principality) | K5 |
| T23 | `kcheck_nonvacuous` | T7's hypothesis is satisfiable | K0 |

**Proof sketches** (*our reading*; the full mathematics is `THEOREM-K.md`, reviewed).
- **T1:** the scratch proof (`spike/torsion-complete` `lean/LogCongr.lean`, 252 lines, standard
  axioms). `L` is compared with `Σ_{j<J} (−1)^j h^{j+1}/(j+1)`, `h = P/Q − 1`, through derivatives;
  the `j ≥ 2` terms have `‖1/(j+1)‖ ≤ p^{j−1}`.
- **T2:** the same method for `artanh`: only odd powers occur, and `h = √a B/A`. GP: `gp/t2conj.gp`
  (0 of 7,540; the two negative controls, a wrong constant and `A ≢ 1`, fail 148 of 1,450 and
  1,189 of 1,450 times).
  - At `p = 2` the statement also holds (2,900 of 2,900): the factor `2` absorbs the `j = 3` term.
    So `p = 2` is not a negative control for T2, and T2 keeps `p ≠ 2` only for uniformity.
- **T3, T4:** Newton's identities in generating-function form. `resP W (Xⁿ W′)` is the
  Lagrange-interpolation leading coefficient, `Σ αⁿ`. T4 rearranges the library's
  `res W A = Σₙ aₙ resP W (Xⁿ)` termwise.
- **T5:** the kernel of the map is `{∏(x − cᵢ)^{mᵢ}·h₁ : deg h₁ < g − t − Σmᵢ}`, of dimension
  `g − t − Σmᵢ`.
- **T6:** let `μ` be the least valuation of a coefficient of some `Δ i`, `≥ 1` by `hΔ1`. Then:
  - `hcong` at `μ` gives `ℓ + Δ ≡ 0 (mod p^{μ+1})`;
  - so `Λ_j ≡ −Σ_cols κ c Δ (mod p^{μ+1})`. The tail `n ∉ cols` is `≡ 0` because `Δ_n = 0` there;
  - `Λ = 0` makes `x = Δ/p^μ` an integral vector with a unit entry whose image has no unit entry,
    contradicting `hrank`.
- **T7:** THEOREM-K Prop. 5.1(a)–(d), now with `validRed` among the checks (H-1). The roots of `u`
  are taken in `PadicAlgCl p`. The partial sums over Galois-stable sets of roots lie in `ℚ_p`. The
  `𝔭`-adic images are within `p^{-k}·|b|` of `a + b·sk` (`EmbAgrees`). The estimate at `∞` uses
  `lc(P)` a unit and `M = #centres + g`.
- **T8:** THEOREM-K §3.
  - Step 1 (degree 0 per disc), Lemma S (with L-1's wording), the residue hypothesis (L-2), and
    `tiny_abel` (the library's, over `ℚ_p`; over the M-2 model for conjugate pairs, K1b).
  - Step 5 through T3/T4, with the per-disc factors root-free (M-1).
  - T1/T2, T5 (with the order computations of §2) and T6.
  - Step 8: `Δ = 0` gives a pair `P + ιP`, excluded by validity.
  - `hσ` keeps every disc unramified over `ℚ_p`. Without it, at `p = 3` ramified in `ℚ(√d)`,
    `e = 2 > p − 2` (review L-3).
- **T9–T18:** as ADR 0023's V8–V20, with `rischK` unfolded. T9 is outlined in decision 6.
- **T19:** at an eligible prime:
  - `D̄` is defined;
  - `ordMod` finds `m` within `ordFuelK` (counting, with uniqueness of reduced representatives
    over `F_p`);
  - `X = red(m·D)` reduces to `m·D̄ = 0`, by the reduction homomorphism. That is Lemma S in
    general form (`ord_{P̄} ψ̄ = deg_{disc} div ψ`) plus uniqueness over `F_p`. So `X` satisfies
    the disc pattern;
  - in genus `≤ 3` all `x̄`-centres are `F_p`-rational (THEOREM-K Remark 1.3), so `kprod` finds
    them, and its `q` and `(s, t)` exist;
  - with `k` large enough every element `kcheck` reads is resolved, and the traces are `≡ 0`
    (Prop. 5.1(d), read backwards: balance ⇒ `T̄ = 0`).
- **T20:** let `S` be the finite set of primes dividing `2·disc(P)·lc(P)·(denominators of D)·d`
  together with the primes `≤ g`. Primes `p ∉ S` with `(d/p) = 1` exist: take a prime factor of
  `(N·k)² − d` for `N = ∏S` and suitable `k`. Rational data need no splitting. Good reduction
  follows from `checkRes`'s certified squarefree `P` (stage 2a's Bézout pair) and `p ∤ disc`.
- **T21:** T20 gives `p`; T19 gives `k₀`. `searchK` scans primes in increasing order, so any
  `maxP ≥ p` and `maxK ≥ k₀` give `some c`. The run's branches turn `some c` into `torsionK` or
  `notElementaryK`, because `stepK` returns only certificates passing `checkKTor` or `checkK`.
- **T22:** the path test's certificate (`y² = x⁵ − x + 1`, `p = 3`, `m = 29`): `X = 29·D` satisfies
  the pattern by T7.
- **T23:** the smallest Appendix B kernel element. **Risk:** a kernel-checked proof may be too slow
  (S6).

## Statement-level controls

For each key hypothesis, a concrete input shows that dropping it makes the statement false. These
are machine-checked where a guard exists. At the build, `Test/Adr27Statements.lean` and
`scripts/test_adr27_statements.py` follow ADR 0023's pattern: verbatim restatements, `type_of%`
`rfl`, `#same_binders`, and this perturbation list.

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| T7 | `kcheck`'s `validRed` (`deg u ≤ g`) | forgery 1: `X = div(x³ + 7y) + 6∞` satisfies the pattern but is principal (`#guard !validRed …`; the review's PARI: `v(Λ) ≈ 39` while `μ = 1`) |
| T7 | `g` computed (`g < p` with the true `g`) | forgery 2: three points on one branch, not in the pattern (`#guard !kc PG 3 XG`) |
| T8 | `GoodRed` | TC3 (spike): order-10 torsion `X = 2D` on `x⁵ + (x² − 6x − 6)²` at `p = 3` has the disc pattern at the singular point |
| T8 | `hdeg : deg ≤ g` | forgery 1 (principal) |
| T8 | `hp2 : p ≠ 2` | Silverman Application 3.5: a 2-torsion point in `E₁(ℚ₂)` (genus 1); T1 fails at `p = 2` (spike TC4: 129 violations) |
| T8 | `hσ` (no ramified embedding) | *argued, no example constructed*: at `p = 3`, `e = 2 = p − 1` is the classical boundary where `p`-torsion can enter the kernel (Cassels–Flynn (7.4.1)) |
| T8 | `hX0 : 1 ≤ deg` | `X = 0` is principal |
| T1 | `hp2` | TC4: 129 of 13,920 violations at `p = 2` |
| T2 | `hA` (`A ≡ 1`) | `gp/t2conj.gp`: 1,189 of 1,450 violations with `A = 1 + z + …` |
| T6 | `hrank` | forgery 1's `m = 3 > g = 2` columns (the review's PARI) |
| T9, T10 | `checkK` | the spike's TC7: every nonzero `k·D`, `k < m`, refused (Appendix B `noneBelow`) |
| T19 | `Eligible` (good reduction) | spike TC2: at bad primes, two genus-1 `X = red(m·D)` are not in the kernel |
| T19, T21 | `hscope` (`inScopeK`, genus `≤ 3`; v1.1: the only place the restriction lives, with the run) | genus 4: 7 of 32 cases at `p = 3` have centres in `F_9` (review L-5), which `kcheck` cannot certify, so T19 fails there |

The non-vacuity statements T22 and T23 are the honest controls for T7 and T8.

## Reuse of ADR 0023's library

| library piece | role here | change |
|---|---|---|
| `Cantor.lean` (`MP`, `cnsmul`, `cadd`, `firstZero`), `CantorValid.lean` (`cadd_valid`) | `X = red(m·D)`; validity | none (reused) |
| `Defs.lean` (`checkRes`, `resDiv`, `polyQF`, `genus`, `ordMod`, `redMP`, `sqrtsFor`, `pbarPoly`, `rischJac`, `JacResult`, `mpDiv`, `HasDivG`) | the residue part, the run's first stage, the divisor language | none |
| `Descent.lean` (`principal_descent`, `reduced_principal`) | T9 (`E = X`, `B = 0`); T19 needs uniqueness over `F_p` as a new lemma | none; new F_p version |
| `Trager.lean` (`trager_step_odd`), `Sound.lean` (V9–V16 pattern) | T10–T14 | none |
| `Chain.lean` (`Prin`, the chain relations) | T15, T10 | none |
| `Disc/TinyAbel.lean`, `Series.lean`, `Decay.lean`, `Poly.lean` (`tiny_abel`, `res`, `resP`, `Dist`, `Growth`, `Bdd`) | T8 (split pairs, Weierstrass discs, `∞`), T1–T6 | none over `ℚ_p`; **a parallel copy over the M-2 model** for conjugate pairs (K1b), with no edits to the signed-off files |
| `Disc/Branch.lean` (`exists_branch`, `branch_unique`) | pair discs | none |
| `Disc/Spec*.lean`, `Disc/Residue*.lean`, `Disc/Trace.lean` | templates for Lemma S and the residue theorem per disc type | new lemmas for `∞`, Weierstrass discs, and both-branch pairs |
| `Disc/NewtonMulti.lean`, `Disc/Kernel.lean` (`newton`, `newton_multi`, `vdm_iso`) | — | not used (replaced by T1, T2, T5, T6) |
| `admissible`, `congNe`, `shiftMenu`, `searchJac`'s `k`/shift loops | — | not used by `rischK` (they remain in `rischJac`) |

## Evidence

- **The spike** (`spike/torsion-complete`):
  - TC2: kernel membership at good primes, 308 of 308;
  - TC3: torsion controls, including `p ∣ order`, and the bad-prime negative control;
  - TC4: the log congruence;
  - TC6: tiny Abel at `∞`;
  - TC7: the exact criterion against the p-adic classifier, 3,386 of 3,386 agreeing (113 accepted);
  - TC8: conjugate pair centres;
  - the Lean prototype (46 guards).
- **The review:**
  - `lam.gp`: an independent test of Steps 5–7, 150 of 150 plus the 4 examples, with mutation
    controls;
  - forgeries 1 and 2.
- **This draft:**
  - Appendix B: 80 guards on the draft's own definitions, including three end-to-end runs
    (non-torsion at `p = 3`, `m = 29`; torsion `5`; irrational data over `ℚ(√−29)` at `p = 3`,
    `s = 1`);
  - `gp/t2conj.gp` (T2);
  - the mutation table (item 8).

## The certificates and their sizes (untrusted)

`X = red(m·D)` has the same size class as ADR 0023's `E`. In the spike's TC2 (`tc2b.out`, good
primes, `m` capped at 300 in genus 2 and 140 in genus 3):
- genus 2: median 289 digits, maximum 66,222 (`p ≤ 31`);
- genus 3: median 156, maximum 9,924 (`p ≤ 13`).

The run takes the smallest eligible prime. Appendix B's path tests are 22–121 digits and run in
seconds.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| checker or stage | input | witness or problem data |
|---|---|---|
| `checkRes` (ADR 0023) | the residue witnesses | witnesses (unchanged) |
| `checkK`, `checkKTor` | `m` | witness. Any `m ≥ 1` that passes is sound; `X = cnsmul … m` is computed |
| `checkKPrime`, `pembOK` | `p`, `s`, `k`, `sk` | witnesses. `p` prime, odd; `sk² ≡ d (mod p^k)`, `sk ≡ s`; `d` from the canonical residue witnesses |
| `kcheck` | `cen` (centres, multiplicities), `q`, `(sqS, sqT)` | witnesses. `g`, `P̄`, `ū_fin`, `d_fin`, `a`, `M`, the `wᵢ` and the traces `Tᵢ` are computed from `P` and `X` |
| `stepK`, `searchK`, `rischK` | none | provenance bodies: the primes in increasing order, `sqrtsFor`, `ordMod`, `X`, the precision loop, all computed |

**No sub-problem is supplied.** `X` is computed from `D` and `m`. The statements quantify over
every passing witness.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `X = 0`; `u` non-monic; `deg v ≥ deg u`; `u ∤ P − v²`; `deg P` even | refused | guards ("Degenerate inputs") |
| `deg u > g`, principal (forgery 1) | refused (`validRed`) | guard |
| a wrong `g` (forgery 2): `g` is now computed | refused (`p ≤ g`) | guard |
| `p = 2`; `p ∣ lc(P)`; a prime of bad reduction (`x⁵ − x + 1` at 19) | refused | guards |
| `q = 0`; `q·p` (forged traces) | refused (Bézout check) | guards |
| `q + u` (non-canonical, valid) | accepted (correct) | guard |
| wrong centre, wrong multiplicity, multiplicity 0, duplicate residue (also with `q` recomputed: an unbalanced double point hidden), empty centre list | refused | guards |
| a centre written `c + p` | accepted (correct) | guard |
| odd Weierstrass multiplicity alone (`8D` on the genus-3 curve) and with another centre; a Weierstrass pair split into two claims | refused | guards |
| `m = 0`, `m = 1`, a wrong `m`; composite `p`; `p = 2` | refused | guards |
| irrational data: the other root's `s`, a precision beyond the Hensel lift, `k = 0`, a wrong `sk` | refused | guards |
| the torsion certificate on non-torsion data, with `m = 0`, with failing residue witnesses | refused | guards |
| failing residue witnesses under the same `D` | refused | guard |
| genus 4 | `outOfScope` | guard (run) |
| no residue producer; bad residue witnesses | ADR 0023's refusals kept | guards (run) |
| characteristic `p` / a zero derivation | not applicable: constants are those of ADR 0023's realizations (characteristic 0); `F_p` appears only through reductions | — |

### 3. Honest-input controls

Every refusal above has an accepting honest input:
- the four kernel shapes (pair, `∞`, Weierstrass pair, genus 3 pair plus `∞`);
- `2m·D`;
- the three end-to-end runs (non-torsion rational, torsion, irrational);
- the run with ADR 0023's search succeeding first (T13: `notElementaryJac` kept).

### 4. No unstated signatures

Every stage has a stated lemma:
- K1: T1–T6;
- K1b: T8's conjugate-pair input, through T2 and the M-2 model (proof-internal; no new statement:
  T8 covers it);
- K2/K3: T8;
- K4: T7;
- K5: T9–T18, T22;
- K6: T19–T21;
- K0: T23.

### 5. Path coverage

`rischK` on genus 2–3 inputs:
- `rischJac`'s answers other than `noCertificate`: returned (`jac`). Guards: `notElementaryJac`,
  `torsion 5`, `noResidue`, `badResidue`.
- `noCertificate`, then `prodR` and `checkRes`, then:
  - out of scope: `outOfScope` (guard, genus 4);
  - in scope: `searchK`, which gives one of:
    - `torsionK` (guard: `iT`, `m = 5`);
    - `notElementaryK` (guards: `i0` at `p = 3`; `iIrr` at `p = 3`, `s = 1`);
    - `noPrime` (guard: `maxP = 2`).

**End-to-end path tests on real examples flow through every stage:** residue witnesses → Cantor
over `ℚ(√d)` → `ordMod` over `F_p` → `kprod` → `kcheck` (finite part, centres, Bézout, traces) →
the answer.

### 6. Stand-ins

None. Every test's data comes from the producers. The witnesses are the producer's, or the
producer's with one field forged.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| `X` not reduced, or of degree `> g` (forgery 1: a principal divisor in the pattern) | `kcheck_pattern`, `kernel_K` |
| `g` not the curve's genus (forgery 2) | `kcheck_pattern` |
| points at `∞` miscounted (the Newton polygon read wrongly) | `kcheck_pattern` |
| a finite centre missed or mislabelled; a non-rational centre | `kcheck_pattern` |
| an unbalanced pair hidden (a forged `q`, a duplicated centre) | `kcheck_pattern` |
| an odd number of points at a Weierstrass centre | `kcheck_pattern` |
| a `𝔭`-adic image read beyond its precision; the wrong square root of `d` | `kcheck_pattern`, `divisor_factsK` |
| a prime of bad reduction (torsion in the disc-wise kernel, spike TC3) | `kernel_K`, `kcheck_pattern` |
| `p = 2` | `log_congr`, `kernel_K` |
| a ramified embedding (`e = 2` at `p = 3`) | `kernel_K` |
| conjugate pair centres (`ȳ ∉ F_p`) | `log_congr_conj`, `kernel_K` |
| power sums and residues confused (`deg W > 1`) | `psum_gen`, `res_psum` |
| a rank deficiency (more columns than `g`) | `rank_hermite`, `kernel_core` |
| a torsion `D` certified non-torsion | `checkK_infinite_order`, `checkK_checkKTor` |
| a torsion answer with `m·D ≠ 0` | `checkKTor_principal` |
| an answer from unchecked residue witnesses or a chosen sub-problem | `rischK_src`, `rischK_sound` |
| ADR 0023's answers altered | `rischK_jac` |
| `noPrime` although an eligible prime exists | `stepK_complete`, `exists_eligible`, `rischK_total` |

`python3 scripts/check_failure_sites.py notes/decisions/0027-complete-torsion-test.md --section "Failure-site table" --draft ~/scratch/adr27/Draft.lean`:

```
ok   row `X` not reduced, or of degree `> g` (forgery 1: a principal divisor in the pattern): kcheck_pattern, kernel_K
ok   row `g` not the curve's genus (forgery 2): kcheck_pattern
ok   row points at `∞` miscounted (the Newton polygon read wrongly): kcheck_pattern
ok   row a finite centre missed or mislabelled; a non-rational centre: kcheck_pattern
ok   row an unbalanced pair hidden (a forged `q`, a duplicated centre): kcheck_pattern
ok   row an odd number of points at a Weierstrass centre: kcheck_pattern
ok   row a `𝔭`-adic image read beyond its precision; the wrong square root of `d`: kcheck_pattern, divisor_factsK
ok   row a prime of bad reduction (torsion in the disc-wise kernel, spike TC3): kernel_K, kcheck_pattern
ok   row `p = 2`: log_congr, kernel_K
ok   row a ramified embedding (`e = 2` at `p = 3`): kernel_K
ok   row conjugate pair centres (`ȳ ∉ F_p`): log_congr_conj, kernel_K
ok   row power sums and residues confused (`deg W > 1`): psum_gen, res_psum
ok   row a rank deficiency (more columns than `g`): rank_hermite, kernel_core
ok   row a torsion `D` certified non-torsion: checkK_infinite_order, checkK_checkKTor
ok   row a torsion answer with `m·D ≠ 0`: checkKTor_principal
ok   row an answer from unchecked residue witnesses or a chosen sub-problem: rischK_src, rischK_sound
ok   row ADR 0023's answers altered: rischK_jac
ok   row `noPrime` although an eligible prime exists: stepK_complete, exists_eligible, rischK_total
failure-site check passed (18 rows, draft /home/claude/scratch/adr27/Draft.lean)
(exit 0)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr27/mutants.json` (spec beside the draft, copied to
`notes/decisions/0027-mutants.json`; **v1.1: 43 mutants**; no proved helpers in the draft):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 validRed: deg f odd: 1 #guard failures, 0 other errors -> caught
M2 validRed: u monic: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: X.u monic: the traces Tᵢ = Σ hₖ Sₖ(u) are sums over the roots, and finPart's Newton-polygon reading (v_min includes lc = 1) holds, only for monic u. A forgery (u scaled by 7^20, q shifted by a multiple of u) was tried and is refused by the other checks, because CPolynomial's % and finPart misread non-monic u; so no test reaches the conjunct)
M3 validRed: deg u <= g (H-1): 2 #guard failures, 0 other errors -> caught
M4 validRed: deg v < deg u: 1 #guard failures, 0 other errors -> caught
M5 validRed: u | f - v^2: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: u ∣ P − v²: Prop. 5.1(d) uses y = v(α) on the curve, so that v(α) is integral at finite roots and of absolute value |α|^{g+½} at ∞; within checkK, XK is valid by V1 (cadd_valid), so the conjunct is redundant in the run)
M6 kcheck: deg u >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: X.u = 1 makes every polynomial % 1 = 0 ≠ 1, so the Bézout conjunct (kept) refuses X = 0)
M7 kcheck: g < p: 1 #guard failures, 0 other errors -> caught
M8 kcheck: P p-integral: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: P p-integral: y = v(α) integral at the finite roots, and P̄ the reduction the centres are read against)
M9 kcheck: lc(P) a unit: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: lc(P) a unit: the bound |y| = |α|^{g+½} at the roots in the disc at ∞ (Prop. 5.1(d)), and deg P̄ = deg P)
M10 kcheck: P-bar squarefree: 1 #guard failures, 0 other errors -> caught
M11 kcheck: multiplicities >= 1: 1 #guard failures, 0 other errors -> caught
M12 kcheck: centres distinct mod p: 1 #guard failures, 0 other errors -> caught
M13 kcheck: product of centres = u_fin-bar: 1 #guard failures, 0 other errors -> caught
M14 kcheck: d_fin = sum of multiplicities: 0 #guard failures, 0 other errors -> survives (equivalent: ū_fin = monicize(red) has degree exactly d_fin (its coefficient at d_fin has valuation v_min, a unit after scaling), and the product conjunct (kept) makes Σ nᵢ = deg ū_fin)
M15 kcheck: Weierstrass multiplicities even: 2 #guard failures, 0 other errors -> caught
M16 kcheck: Bezout witness q: 2 #guard failures, 0 other errors -> caught
M17 kcheck: branch balance (trace): 8 #guard failures, 0 other errors -> caught
M18 kcheck: trace check at W centres too: 0 #guard failures, 0 other errors -> survives (equivalent: at a Weierstrass centre ȳ = 0, so by Prop. 5.1(d) T̄ᵢ = σᵢ·0·w̄ᵢ(cᵢ)(cᵢ − ā)^{−M} = 0 for every X passing the other checks: the trace check always passes there, and skipping it is an optimization)
M19 kcheck: exact-zero shortcut removed: 0 #guard failures, 0 other errors -> survives (equivalent: T = 0 gives redEmb e 0 = some 0 (embQ 0 = 0 is p-integral, im = 0), so the shortcut changes nothing)
M20 kcheck: M one smaller: 11 #guard failures, 0 other errors -> caught
M21 redEmb: p-integral image: 0 #guard failures, 0 other errors -> survives (equivalent: Prop. 5.1(d): when the other checks pass, every Galois-stable partial sum of T is p-integral, so T is; finPart's reductions are of p^{−v_min}·uⱼ, integral by the choice of v_min)
M22 redEmb: precision: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: EmbAgrees: |σ z − embQ e z| ≤ |b|·p^{−k}; reading z mod 𝔭 through embQ needs |b|·p^{−k} < 1)
M23 resolved: precision: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: EmbAgrees: v_𝔭(z) is read through embQ only when the error |b|·p^{−k} is below |embQ e z|)
M24 finPart: d_fin the smallest minimizer: 13 #guard failures, 0 other errors -> caught
M25 pembOK: p prime: 0 #guard failures, 0 other errors -> survives (equivalent: checkKPrime dispatches on `if hp : Nat.Prime c.e.p` first (else false), so pembOK's primality conjunct is never decisive (ADR 0023's M30/M34 pattern))
M26 pembOK: p odd: 0 #guard failures, 0 other errors -> survives (equivalent: kcheck requires g < p with g = (deg P − 1)/2 ≥ 2 (checkRes: deg P odd and ≥ 5), so p ≥ 3)
M27 pembOK: k >= 1: 1 #guard failures, 0 other errors -> caught
M28 pembOK: d p-integral: 0 #guard failures, 0 other errors -> survives (equivalent: checkRes's canonRes makes d an integer, so pInt p d always holds (ADR 0023's M3))
M29 pembOK: p does not divide d: 0 #guard failures, 0 other errors -> survives (required by divisor_factsK: p ∤ d: an embedding σ agreeing with e (EmbAgrees, for T7) with σ(√d) ∈ ℚ_p (T8's hσ) exists only for p unramified in ℚ(√d) (Hensel from sk² ≡ d, p ∤ 2d))
M30 pembOK: sk = s mod p: 2 #guard failures, 0 other errors -> caught
M31 pembOK: p^k | sk^2 - d: 1 #guard failures, 0 other errors -> caught
M32 pembOK: rational data skip the split test: 2 #guard failures, 0 other errors -> caught
M33 checkKPrime: m >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: m = 0 gives XK = MP.zero, which kcheck's Bézout conjunct refuses (as M6))
M34 checkKPrime: no pembOK: 4 #guard failures, 0 other errors -> caught
M35 checkK: checkRes: 1 #guard failures, 4 other errors -> caught
M37 checkKTor: checkRes: 1 #guard failures, 2 other errors -> caught
M38 checkKTor: m >= 1: 1 #guard failures, 2 other errors -> caught
M39 checkKTor: X = 0: 5 #guard failures, 0 other errors -> caught
M40 rischK: no torsion branch: 1 #guard failures, 0 other errors -> caught
M41 rischK: no scope test: 1 #guard failures, 0 other errors -> caught
M42 rischK: kernel test on every jac refusal: 5 #guard failures, 0 other errors -> caught
M43 stepK: torsion branch skipped: 1 #guard failures, 0 other errors -> caught
M44 searchK: primes in decreasing order: 2 #guard failures, 0 other errors -> caught
summary: 27 caught, 9 equivalent, 7 required by a statement, 0 unexplained survivors []
exit 0
```

**Exit code: 0.**
- **27 caught.** Every conjunct a test can reach is caught, including H-1's (`M3`, `deg u ≤ g`; `M7`,
  `g < p` with the computed `g`), the trace (`M17`), the Bézout witness (`M16`), the Weierstrass
  parity (`M15`), and the run's provenance (`M40`–`M44`).
- **9 equivalent** (reasons in the spec): `M6`, `M33` (`X = 0` fails the Bézout check mod 1); `M14`;
  `M18` (traces at Weierstrass centres always vanish); `M19`; `M21`; `M25`, `M26`, `M28` (implied by
  other conjuncts or by `checkRes`).
- **7 required by a statement** (rule 7; each is a build-stage debt: remove the conjunct and confirm
  the named proof fails):
  - `M2` (`u` monic), `M5` (`u ∣ P − v²`), `M8` (`P` `p`-integral), `M9` (`lc(P)` a unit), `M22`,
    `M23` (the `𝔭`-adic precision): by `kcheck_pattern` (T7).
  - `M29` (`p ∤ d`): by `divisor_factsK` (T9).
  - For `M2` a forgery was tried: `u` scaled by `7^20`, `q` shifted by a multiple of `u`. The other
    checks refuse it, because `finPart`'s Newton-polygon reading and `CPolynomial`'s `%` misread a
    non-monic `u`. So no test reaches the conjunct.
  - `M5` is redundant inside `checkK` (`XK` is valid by V1) but needed by T7, where `X` is
    arbitrary (H-1).
- **History:**
  - **v1, first run** (`mutate.v1.out`): 27 caught, 17 unexplained survivors. The tests were
    extended:
    - the duplicate-centre forgery with a recomputed `q`;
    - the multiplicity-0 centre;
    - failing residue witnesses;
    - the torsion certificate's `m = 0` and failing residue data;
    - genus 4 out of scope;
    - the bad prime 19;
    - the odd-Weierstrass-only `8D`.

    The classifications were then recorded.
  - **v1, second run** (`mutate.v1b.out`): 44 mutants, exit 0, 27/10/7. The tenth equivalent was
    `M36`, `checkK`'s genus conjunct.
  - **v1.1:** `M36` removed with its conjunct (lead, answer 4).
    - The first v1.1 run (`mutate.v11a.out`) stopped with exit 2, a harness error: `M35`'s pattern
      still contained the removed conjunct (`PATTERN COUNT 0`).
    - With the pattern updated, the re-run above gives the same counts as v1 for every remaining
      mutant.

### 9. Corpus reach

**No corpus reach is claimed.** ADR 0023's corpus finding stands: no hyperelliptic genus `≥ 2`
entry needs a refutation. The reach will be measured through the Lean entry point (`rischK`) when it
is wired into a front end (item 9).

## Stages, timeboxes, stop triggers

Estimates are my guesses, from the spike's and ADR 0023's measured sizes. ADR 0023's J1–J4 (the
kernel theorem) took about 3,300 lines; the spike's `LogCongr.lean` is 252.

| stage | content | lines (guess) | cap (working days) |
|---|---|---|---|
| K0 | the definitions K1–K13 as `Risch/JacK/Defs.lean`, Appendix B as `Test/JacK.lean`, T23 | 600–900 | 3 |
| K1 | T1 (port), T2, T3, T4, T5, T6 | 1,500–2,600 | 6 |
| K1b | the M-2 model `ℚ_p(√a)` as pairs over `ℚ_[p]` (max norm, multiplicative, value group `p^ℤ`); parallel copies of `TinyAbel`/`Series`/`Decay`/`Poly` over it | 1,000–2,500 | 6 |
| K2 | the disc at `∞`: `Z(t²)` by Lagrange inversion, the differentials, Lemma S at `∞`, the residue theorem through the trace to the `z`-line | 1,500–3,000 | 8 |
| K3 | pair discs (points on both branches) and Weierstrass discs: Lemma S, residues, the expansions; **M-1: the idempotent branch split and the characteristic polynomials** (500–1,000 of this) | 2,000–4,000 | 10 |
| K4 | T7: roots in `PadicAlgCl p`, Galois-stable partial sums, the Newton polygon, the trace estimate; **M-1: from the root pattern to the per-disc factors** (500–1,500 of this) | 2,000–4,500 | 10 |
| K5 | T8 (assembly: Steps 1–8), T9–T18, T22 | 1,000–2,000 | 6 |
| K6 | T19 (the reduction homomorphism: Lemma S with nonzero per-disc degrees; uniqueness of reduced representatives over `F_p`; Cantor's relations over `F_p`; the counting fuel), T20, T21 | 2,900–5,900 | 14 |

**Total: 12,500–25,400 lines, caps 63 working days.** This is above the spike's
10,500–21,000. The difference is K0 (the definitions are real code, now written) and the explicit
M-1 budget.

**Stop triggers** (each stops the work and reports to the lead):
- **S1:** any stage exceeds 1.5 times its cap.
- **S2:** a needed change to a signed-off definition or statement of ADR 0020 or 0023, including
  edits to `Risch/Jac/Disc/` (K1b must be a parallel copy).
- **S3:** T6 or T2 is found false as stated (a counterexample to a draft statement).
- **S4 (K4):** T7's proof needs `ℂ_p`-theory beyond `PadicAlgCl`'s `NormedField` (for example
  Krasner's lemma or continuity of roots) and that is not on the pinned Mathlib.
- **S5 (K2/K3):** Lemma S at `∞` or at a Weierstrass disc cannot be done by the library's norm and
  parity method, and needs a model (a smooth `ℤ_p`-scheme).
- **S6 (K0/K5):** a non-vacuity statement (T22 or T23) cannot be proved, or needs `native_decide`
  (rule 3).
- **S7 (K6):** the reduction homomorphism exceeds its cap. The lead then decides between continuing
  and shipping without T19–T21: sound, with a `noPrime` that classical theory rules out at eligible
  primes.
- **S8:** any eligible prime in an enlarged numerical run (the spike's TC2 dataset plus corpus-like
  residue divisors) where `kcheck` refuses the honest `X = red(m·D)`. That would contradict
  T19, so it means a bug.
- **S9:** a run on an Appendix-B-sized input exceeds the 300 s test budget, or memory beyond the
  parallel cap (6,144 MB).
- **S10:** the statement check (`Test/Adr27Statements.lean`) cannot restate a statement verbatim.
- **S11:** the mutation table at any stage has an unexplained survivor.

**Order:** K0, then K1 and K1b in parallel with K2, then K3, K4, K5. **The soundness milestone K0–K5
is merged through `gate_merge.sh` before K6** (lead, answer 3): a sound run whose `noPrime` is
classically impossible at eligible primes. Then K6 (milestone: totality). Merges at milestones
(rule 12).

## Open questions for the lead

None open. v1's four questions were answered by the lead on 2026-11-14 (see "The lead's answers
to v1's open questions", above).

## Follow-ups (recorded, not in this ADR)

- **Torsion answers: call ADR 0013/0015's checkers** with the cited `m` (`torsionK m`), and
  likewise ADR 0023's `torsion n`. This is **the follow-up that completes integration end to end**
  (lead, 2026-11-14, answer 2).
- **Genus `≥ 4`:** unramified extensions in `x` for non-rational centres. `kcheck`'s soundness
  already holds there (v1.1); the criterion refuses such centres today.
- **Inert primes for irrational data:** Theorem K holds there, but the criterion reduces through a
  degree-1 `𝔭`.

## Commands run (2026-11-14)

- **The reservation:**
  - in the worktree `~/scratch/wt-adr27`: `git worktree add … -b adr27-torsion-complete
    origin/main` (`6387cd0`);
  - the `RESERVED.md` row committed and pushed; `scripts/ci_local/docs_only.sh origin/main HEAD`
    printed `docs-only`;
  - `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr27/merge_reserve.sh`. It merges,
    re-checks docs-only and pushes. It did **not** push. Before it ran, the ADR 0028 session had recorded this
    branch's row on `main` from observation (`08b15e3`, "recorded from observation, by the ADR 0028
    session"), so the merge hit a text conflict in `RESERVED.md` and the script stopped (exit 1,
    nothing pushed). The leftover merge worktree was removed. The number is reserved on `main` by
    that row. The branch then merged `origin/main` (`cf9fd6f`), keeping `main`'s `RESERVED.md`
    verbatim (`adb52a1`).
  - An earlier queued run of the script (merging the branch tip) was stopped before it started, and
    re-queued pinned to the reservation commit `9342798`, so that the ADR draft could be pushed
    without reaching `main`.
- **The build:** `cp -a ~/scratch/wt-adr24/.lake/build .lake/build` (a read-only copy; identical
  `Risch/` sources), then `lake build Risch.Jac.Sound Risch.Jac.RunSpec`, which completed.
- **The draft:** `lake env lean ~/scratch/adr27/Draft.lean`: 0 errors, 23 `sorry` warnings.
- **The tests:** `cat Draft.lean Tests.lean > F.lean && lake env lean F.lean`: 0 errors, 80 guards.
  With two deliberately false guards appended (`Fneg.lean`), both fail.
- **GP:**
  - `gp -q gp/t2conj.gp` (T2);
  - `gp -q gp/wonly.gp` (found the odd-Weierstrass-only control `8D`).
- **The mutation table:** `python3 scripts/mutate_common.py ~/scratch/adr27/mutants.json` (item 8):
  v1 twice (`mutate.v1.out`, `mutate.v1b.out`), and v1.1 once (`mutate.v11.out`).
- **v1.1 (the lead's answer 4):** the draft and tests re-compiled (0 errors, 23 `sorry`, 80 guards).
  The v1 files are kept as `Draft.v1.lean`, `Tests.v1.lean` and `mutants.v1.json`.
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0027-complete-torsion-test.md --section "Failure-site table" --draft
  ~/scratch/adr27/Draft.lean` (item 7).
- No load-sensitive script (the mutation harness reports no timing).

## Appendix A: the Lean draft (`~/scratch/adr27/Draft.lean`, verbatim; draft v1)

```lean
import Risch.Jac.Sound
import Risch.Jac.RunSpec
import Risch.Jac.Disc.Series
import Mathlib.NumberTheory.Padics.Complex

/-!
# ADR 0027 draft v1.1: the complete torsion test for genus 2–3 (Theorem K; one prime decides)

Appendix A of `notes/decisions/0027-complete-torsion-test.md`, verbatim. Definitions K1–K11 are
computable and tested (Appendix B); statements T1–T23 are `sorry` (one each) except T1, whose proof
is in scratch (`spike/torsion-complete` `lean/LogCongr.lean`) and is restated here with `sorry` so
that the draft depends on `Risch` only.

Namespace `Risch.JacK`; new files only (ADR 0023's definitions are reused unchanged).
-/

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

/-! ## K1: p-adic valuations of rationals, and the 𝔭-adic image of `ℚ(√d)` (computable) -/

/-- **K1.** `v_p(n)` for `n ≥ 1` (fuel `n`; `0` for `n = 0`). -/
def vnat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≠ 0 ∧ 2 ≤ p ∧ n % p = 0 then 1 + vnat p fuel (n / p) else 0

/-- **K1.** `v_p(q)` for `q ≠ 0` (`0` for `q = 0`; callers test `q = 0` first). -/
def vq (p : ℕ) (q : ℚ) : ℤ :=
  (vnat p q.num.natAbs q.num.natAbs : ℤ) - (vnat p q.den q.den : ℤ)

/-- **K1.** A `𝔭`-adic embedding of `ℚ(√d)` at precision `k`: `√d ↦ sk ∈ ℤ`, with
`sk² ≡ d (mod p^k)` and `sk ≡ s (mod p)` (checked by `pembOK`). For rational data only the real
parts are read and `sk` is irrelevant. -/
structure PEmb where
  p : ℕ
  s : ℕ
  k : ℕ
  sk : ℤ
  deriving DecidableEq, Repr

/-- **K1.** The image of `z = a + b√d` at precision `k`: `a + b·sk ∈ ℚ`. -/
def embQ {d : ℚ} (e : PEmb) (z : QF d) : ℚ := z.re + z.im * e.sk

/-- **K1.** `z` is *resolved* at precision `k`: its image determines `v_𝔭(z)`. Either `z` is
rational, or `v_p(a + b·sk) < v_p(b) + k` (the error `b(√d − sk)` has valuation `≥ v_p(b) + k`). -/
def resolved {d : ℚ} (e : PEmb) (z : QF d) : Bool :=
  z.im == 0 || (embQ e z != 0 && decide (vq e.p (embQ e z) < vq e.p z.im + e.k))

/-- **K1.** `v_𝔭(z)` for `z ≠ 0` resolved (`none` otherwise). -/
def vEmb {d : ℚ} (e : PEmb) (z : QF d) : Option ℤ :=
  if z ≠ 0 ∧ resolved e z then some (vq e.p (embQ e z)) else none

/-- **K1.** `z mod 𝔭` for `𝔭`-integral `z`, when the precision suffices (`none` otherwise): the image
is `p`-integral and, unless `z` is rational, `v_p(b) + k ≥ 1`. -/
def redEmb {d : ℚ} (e : PEmb) (z : QF d) : Option (ZMod e.p) :=
  if pInt e.p (embQ e z) && (z.im == 0 || decide (1 ≤ vq e.p z.im + e.k)) then
    some (modP e.p (embQ e z))
  else none

/-- **K1.** The embedding's own check: `p` an odd prime, `k ≥ 1`; for irrational data, `d`
`p`-integral, `p ∤ d`, `sk ≡ s`, `p^k ∣ sk² − d` (then `|√d_𝔭 − sk| ≤ p^{-k}` by Hensel). -/
def pembOK (d : ℚ) (rat : Bool) (e : PEmb) : Bool :=
  decide (Nat.Prime e.p) && decide (e.p ≠ 2) && decide (1 ≤ e.k) &&
  (rat || (pInt e.p d && decide (modP e.p d ≠ 0) && decide ((e.sk : ZMod e.p) = (e.s : ZMod e.p)) &&
    (((e.sk : ℚ) ^ 2 - d) == 0 || decide ((e.k : ℤ) ≤ vq e.p ((e.sk : ℚ) ^ 2 - d)))))

/-- **K1.** The pair is rational: every coefficient has imaginary part `0` (computed). -/
def ratMP {d : ℚ} [Fact (¬ IsSquare d)] (X : MP (QF d)) : Bool :=
  (List.range (X.u.natDegree + 1)).all (fun i => (X.u.coeff i).im == 0) &&
  (List.range (X.v.natDegree + 1)).all (fun i => (X.v.coeff i).im == 0)

/-! ## K2: validity and reducedness of `X` (review H-1) -/

/-- **K2 (H-1).** `X` is a valid reduced Mumford pair on `y² = f`, `deg f` odd, of degree
`≤ g = (deg f − 1)/2`: `u` monic, `deg u ≤ g`, `v = 0` or `deg v < deg u`, `u ∣ f − v²`. -/
def validRed {K : Type} [Field K] [DecidableEq K] (f : Poly K) (X : MP K) : Bool :=
  decide (Odd f.natDegree) && (X.u.leadingCoeff == 1) &&
  decide (X.u.natDegree ≤ (f.natDegree - 1) / 2) &&
  (X.v == 0 || decide (X.v.natDegree < X.u.natDegree)) &&
  ((f - X.v * X.v) % X.u == 0)

/-! ## K3: the finite part of `u` (Newton polygon) -/

/-- **K3.** The coefficients `u₀, …, u_{deg u}`. -/
def coeffs {K : Type} [Field K] [DecidableEq K] (u : Poly K) : List K :=
  (List.range (u.natDegree + 1)).map u.coeff

/-- **K3.** A polynomial from its coefficients, lowest degree first. -/
def ofList {K : Type} [Field K] [DecidableEq K] (cs : List K) : Poly K :=
  ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum

/-- **K3.** `(d_fin, ū_fin)`: with `v_min = min v_𝔭(uⱼ)` and `d_fin` the largest `j` attaining it,
`ū_fin = monic(red(p^{-v_min} Σ_{j ≤ d_fin} uⱼ xʲ))` (the reduction of the roots of non-negative
valuation; `deg u − d_fin` roots lie in the disc at `∞`). `none` if a coefficient is unresolved. -/
def finPart {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)] (u : Poly (QF d)) :
    Option (ℕ × Poly (ZMod e.p)) := do
  let cs := coeffs u
  let vs ← ((List.range cs.length).filter (fun j => cs.getD j 0 ≠ 0)).mapM fun j =>
    (vEmb e (cs.getD j 0)).map fun v => (j, v)
  let vmin := (vs.map Prod.snd).foldl min (vq e.p 1)
  let j0 := (vs.filter fun jv => jv.2 = vmin).foldl (fun acc jv => max acc jv.1) 0
  let red ← (List.range (j0 + 1)).mapM fun j =>
    redEmb e (cs.getD j 0 * (((e.p : ℚ) ^ (-vmin) : ℚ) : QF d))
  pure (j0, monicize (ofList red))

/-! ## K4: traces by Newton's identities -/

/-- **K4.** Power sums `S₀, …, S_N` of the roots of a monic `u` (`S₀ = deg u`). -/
def psums {K : Type} [Field K] [DecidableEq K] (u : Poly K) (N : ℕ) : List K :=
  let n := u.natDegree
  (List.range N).foldl (fun (S : List K) k =>
    let k := k + 1
    let s := (if k ≤ n then (k : K) * u.coeff (n - k) else 0) +
      ((List.range (min (k - 1) n)).map fun i => u.coeff (n - (i + 1)) * S.getD (k - (i + 1)) 0).sum
    S ++ [-s]) [(n : K)]

/-- **K4.** `Tr_{K[x]/u}(h) = Σₖ hₖ Sₖ(u)` (`u` monic). -/
def tr {K : Type} [Field K] [DecidableEq K] (u h : Poly K) : K :=
  let S := psums u h.natDegree
  ((List.range (h.natDegree + 1)).map fun k => h.coeff k * S.getD k 0).sum

/-! ## K5: the witnesses and the kernel criterion -/

/-- **K5.** The witnesses of the kernel criterion: the centres `(c, n)` (`c` read mod `p`, `n ≥ 1`),
`q ≡ (x − a)^{-M} (mod u)` (coefficients `(re, im)`, lowest first), and a squarefree witness
`(s, t)` for `P̄` (`s P̄ + t P̄′ = 1`; coefficients mod `p`, lowest first). -/
structure KWit where
  cen : List (ℕ × ℕ)
  q : List (ℚ × ℚ)
  sqS : List ℕ
  sqT : List ℕ
  deriving DecidableEq, Repr

/-- **K5.** The least residue that is not a centre (computed). -/
def freeRes (p : ℕ) (cen : List (ℕ × ℕ)) : ℕ :=
  ((List.range p).find? fun a => !(cen.any fun cn => cn.1 % p = a)).getD 0

/-- **K5.** `q` as a polynomial over `ℚ(√d)`. -/
def qPoly (d : ℚ) [Fact (¬ IsSquare d)] (q : List (ℚ × ℚ)) : Poly (QF d) := ofList (q.map fun ab => (⟨ab.1, ab.2⟩ : QF d))

/-- **K5 (the kernel criterion; THEOREM-K §5, H-1).** For `P` (level 0, `deg P = 2g + 1`) and a
pair `X` over `ℚ(√d)`, at the embedding `e`:
1. `X` valid and reduced for `g = (deg P − 1)/2` (`validRed`), `deg u ≥ 1`; `p > g`;
2. `P` `p`-integral, `lc(P)` a unit, `P̄` squarefree (witness);
3. `ū_fin = ∏ (x − cᵢ)^{nᵢ}` (`finPart`), centres distinct mod `p`, `nᵢ ≥ 1`;
4. Weierstrass centres (`P̄(cᵢ) = 0`) have even `nᵢ`;
5. `(x − a)^M q ≡ 1 (mod u)` (`a = freeRes`, `M = #centres + g`), and at every other centre the
   trace `Tᵢ = Tr(v · ∏_{j ≠ i}(x − cⱼ) · q)` is `𝔭`-integral with `Tᵢ ≡ 0 (mod 𝔭)`. -/
def kcheck (P : Lvl 0) {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)]
    (X : MP (QF d)) (w : KWit) : Bool :=
  let p := e.p
  let PQ := polyQF d P
  let g := genus P
  let Pb := pbarPoly p P
  let q := qPoly d w.q
  let a := freeRes p w.cen
  let M := w.cen.length + g
  let isW := fun (c : ZMod p) => decide (CPolynomial.eval c Pb = 0)
  let wpoly := fun (i : ℕ) =>
    ((List.range w.cen.length).filter (· ≠ i)).foldl
      (fun acc j => acc * (CPolynomial.X - CPolynomial.C (((w.cen.getD j (0, 0)).1 : ℚ) : QF d))) 1
  -- 1. validity, reducedness, the prime
  validRed PQ X && decide (1 ≤ X.u.natDegree) && decide (g < p) &&
  -- 2. the curve mod p
  ((List.range (pdeg P + 1)).all fun i => pInt p (pcoeff P i)) &&
  decide (modP p (pcoeff P (pdeg P)) ≠ 0) &&
  (ofList (w.sqS.map fun n => (n : ZMod p)) * Pb +
    ofList (w.sqT.map fun n => (n : ZMod p)) * CPolynomial.derivative Pb == 1) &&
  -- 3. the centres
  (match finPart e X.u with
   | none => false
   | some (dfin, ub) =>
     (w.cen.all fun cn => decide (1 ≤ cn.2)) &&
     decide ((w.cen.map fun cn => ((cn.1 : ZMod p))).Nodup) &&
     (w.cen.foldl (fun acc cn => acc * (CPolynomial.X - CPolynomial.C (cn.1 : ZMod p)) ^ cn.2) 1
       == ub) &&
     decide (dfin = (w.cen.map Prod.snd).sum)) &&
  -- 4. Weierstrass centres: even multiplicity
  (w.cen.all fun cn => !isW (cn.1 : ZMod p) || cn.2 % 2 == 0) &&
  -- 5. the Bézout witness and the branch balance
  ((((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q) % X.u) == 1) &&
  ((List.range w.cen.length).all fun i =>
    isW ((w.cen.getD i (0, 0)).1 : ZMod p) ||
      (let T := tr X.u (X.v * wpoly i * q)
       T == 0 || (match redEmb e T with | some t => t == 0 | none => false)))

/-! ## K6: the certificate -/

/-- **K6.** The certificate: ADR 0020's residue witnesses, the embedding, `m` (any `m ≥ 1` whose check
passes; not trusted), and the criterion's witnesses (rule 9c: witnesses only). -/
structure KCert where
  res : TorCert
  e : PEmb
  m : ℕ
  w : KWit

/-- **K6.** `X = red(m·D)`, computed by the run (Cantor over `ℚ(√d)`, ADR 0023 J3). -/
def XK (inp : HypInput) (c : KCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  cnsmul (genus inp.P) (polyQF c.res.d inp.P) (resDiv inp.P c.res) c.m

/-- **K6.** The scope of the run and of completeness (T19, T21): genus 2 or 3 (`deg P ∈ {5, 7}`);
not a conjunct of `checkK`. -/
def inScopeK (inp : HypInput) : Bool := decide (pdeg inp.P = 5 ∨ pdeg inp.P = 7)

/-- **K6.** The non-torsion certificate's prime part. -/
def checkKPrime (inp : HypInput) (c : KCert) [Fact (¬ IsSquare c.res.d)] : Bool :=
  if hp : Nat.Prime c.e.p then
    haveI : Fact (Nat.Prime c.e.p) := ⟨hp⟩
    pembOK c.res.d (ratRes inp c.res) c.e && decide (1 ≤ c.m) &&
      kcheck inp.P c.e (XK inp c) c.w
  else false

/-- **K6.** The non-torsion certificate: the residue part (ADR 0023's `checkRes`) and the prime part.
No genus conjunct (lead, 2026-11-14, answer 4): soundness holds in every genus; the genus `≤ 3`
restriction is T19's (completeness) and the run's (`rischK`). -/
def checkK (inp : HypInput) (c : KCert) : Bool :=
  checkRes inp c.res &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    checkKPrime inp c
  else false

/-- **K6.** The torsion certificate: `m·D = 0` exactly (`m ≥ 1`). -/
def checkKTor (inp : HypInput) (c : KCert) : Bool :=
  checkRes inp c.res && decide (1 ≤ c.m) &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    decide ((XK inp c).u.natDegree = 0)
  else false

/-! ## K7–K9: the producer, the bounds, the answers, the run (provenance bodies: K9) -/

/-- **K7 (untrusted).** Multiplicity of the root `c` (fuel). -/
def multAt {p : ℕ} [Fact (Nat.Prime p)] (c : ZMod p) : ℕ → Poly (ZMod p) → ℕ
  | 0, _ => 0
  | fuel + 1, P =>
    if P ≠ 0 ∧ CPolynomial.eval c P = 0 then
      1 + multAt c fuel (P / (CPolynomial.X - CPolynomial.C c))
    else 0

/-- **K7 (untrusted).** `s a + t b = 1` from `xgcd` (when the gcd is a nonzero constant). -/
def bezout1 {K : Type} [Field K] [DecidableEq K] (a b : Poly K) : Poly K × Poly K :=
  let r := CPolynomial.xgcd a b
  let c := (r.1.coeff 0)⁻¹
  (CPolynomial.C c * r.2.1, CPolynomial.C c * r.2.2)

/-- **K7 (untrusted).** `√d mod p^k` by Hensel from `s` (`k` Newton steps on integers mod `p^k`). -/
def henselSqrt (p : ℕ) (d : ℚ) (s k : ℕ) : ℤ :=
  let pk : ℤ := (p : ℤ) ^ k
  let dk : ℤ := ((modP (p ^ k) d : ZMod (p ^ k)).val : ℤ)
  (List.range k).foldl (fun x _ =>
    let num := x * x - dk
    let inv := (((2 * x : ℤ) : ZMod (p ^ k))⁻¹).val
    (x - num * (inv : ℤ)) % pk) (s : ℤ)

/-- **K7 (untrusted).** The producer: the witnesses for `X` at `e`. -/
def kprod (P : Lvl 0) {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)]
    (X : MP (QF d)) : KWit :=
  let p := e.p
  let g := genus P
  let ub := ((finPart e X.u).map Prod.snd).getD 0
  let cen := ((List.range p).map fun (c : ℕ) => (c, multAt ((c : ℕ) : ZMod p) ub.natDegree ub)).filter
    fun cn => 1 ≤ cn.2
  let a := freeRes p cen
  let M := cen.length + g
  let q := (bezout1 ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M) X.u).1 % X.u
  let Pb := pbarPoly p P
  let st := bezout1 Pb (CPolynomial.derivative Pb)
  ⟨cen, (coeffs q).map fun z => (z.re, z.im), (coeffs st.1).map ZMod.val, (coeffs st.2).map ZMod.val⟩

/-- **K7.** The counting fuel for `m`: the number of reduced pairs over `F_p` is at most
`Σ_{i ≤ g} p^{2i} ≤ (g + 1) p^{2g}` (no Weil bound needed). -/
def ordFuelK (p g : ℕ) : ℕ := (g + 1) * p ^ (2 * g) + 1

/-- **K8.** The bounds: primes `p ≤ maxP`, precisions `k ≤ maxK`. -/
structure KBounds where
  maxP : ℕ
  maxK : ℕ
  deriving DecidableEq, Repr

/-- **K9 (provenance body).** One prime: every `s ∈ sqrtsFor p inp res`, `D̄` (`redMP`), `m` by
`ordMod` (fuel `ordFuelK`), then the torsion certificate or, for `k = 1 … maxK`, the producer's
witnesses at precision `k`; the first certificate whose check passes. -/
def stepK (bK : KBounds) (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (p : ℕ)
    [Fact (Nat.Prime p)] : Option KCert :=
  (sqrtsFor p inp res).findSome? fun s =>
    match redMP p s (resDiv inp.P res) with
    | none => none
    | some Dbar =>
      match ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuelK p (genus inp.P)) with
      | none => none
      | some m =>
        let X := cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m
        if X.u.natDegree = 0 then some ⟨res, ⟨p, s, 1, s⟩, m, ⟨[], [], [], []⟩⟩
        else
          (List.range bK.maxK).findSome? fun k =>
            let e : PEmb := ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩
            haveI : Fact (Nat.Prime e.p) := ‹Fact (Nat.Prime p)›
            let c : KCert := ⟨res, e, m, kprod inp.P e X⟩
            if checkK inp c then some c else none

/-- **K9 (provenance body).** The search: primes `p ≤ maxP` in increasing order; the first prime
whose step yields a certificate. -/
def searchK (bK : KBounds) (inp : HypInput) (res : TorCert) : Option KCert :=
  if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare hd
    ((List.range (bK.maxP + 1)).filter Nat.Prime).findSome? fun p =>
      if hp : Nat.Prime p then
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        stepK bK inp res p
      else none
  else none

/-- **K10.** Why the step refused (it claims nothing). -/
inductive KRefuse where
  /-- `m·D = 0` exactly for the cited `m` (from the first prime whose step answered): the class's
  order divides `m` (computational meaning) -/
  | torsionK (m : ℕ)
  /-- no prime `p ≤ maxP` gave a certificate (computational meaning; `rischK_noPrime_iff`) -/
  | noPrime (b : SearchBounds) (bK : KBounds)
  /-- the residue witnesses passed, but the input is outside genus 2–3 (ADR 0023's refusal kept) -/
  | outOfScope (b : SearchBounds)
  deriving DecidableEq, Repr

/-- **K10.** The answer. -/
inductive KResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | jac (r : JacResult K inp)
  | notElementaryK (c : KCert) (h : checkK inp c = true)
  | refused (r : TorResult K inp) (why : KRefuse)

/-- **K9 (provenance body).** The run: ADR 0023's `rischJac` first (unchanged); on its
`noCertificate b` refusal, the residue witnesses again (`prodR`, the same producer), then, in genus
2–3, `searchK bK`. -/
def rischK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds)
    (inp : HypInput) : KResult K inp :=
  match rischJac prodA prodL prodK prodT prodR b inp with
  | .refused r (.noCertificate b') =>
    match prodR inp with
    | none => .refused r (.outOfScope b')
    | some res =>
      if checkRes inp res && inScopeK inp then
        match searchK bK inp res with
        | none => .refused r (.noPrime b' bK)
        | some c =>
          if checkKTor inp c then .refused r (.torsionK c.m)
          else if h : checkK inp c = true then .notElementaryK c h
          else .refused r (.noPrime b' bK)
      else .refused r (.outOfScope b')
  | j => .jac j

/-! ## K11: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **K11.** `notElementaryK`: the source names no generator and has no elementary integral, with
any constants (as ADR 0023's J12); refusals claim nothing. -/
def KResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : KResult K inp → Prop
  | .jac r => r.Holds R
  | .notElementaryK .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## K12: the proof-side definitions the statements use (p-adic; noncomputable) -/

section PAdic

variable {p : ℕ} [Fact p.Prime]

/-- **K12.** Good reduction of `P` at `p` (level 0, rational): `p`-integral, `lc` a unit, `deg P`
odd, `P̄` squarefree. -/
def GoodRed (p : ℕ) [Fact p.Prime] (P : Lvl 0) : Prop :=
  (∀ i, pInt p (pcoeff P i) = true) ∧ modP p (pcoeff P (pdeg P)) ≠ 0 ∧ Odd (pdeg P) ∧
    Squarefree (CPolynomial.toPoly (pbarPoly p P))

open Classical in
/-- **K12 (the disc pattern (K1), THEOREM-K Def. 1.1)**, over `ℚ̄_p = PadicAlgCl p`, for `f, u, v`
over `ℚ̄_p`: for every centre `c` (`‖c‖ ≤ 1`) and every `y_c` with `y_c² = f(c)`, the roots `α` of
`u` near `c` (`‖α − c‖ < 1`) are even in number if `‖y_c‖ < 1` (a Weierstrass disc), and otherwise
as many have `v(α)` near `y_c` as near `−y_c` (a pair disc). Roots with `‖α‖ > 1` (the disc at
`∞`) are unconstrained. -/
def K1Pattern (f u v : Polynomial (PadicAlgCl p)) : Prop :=
  ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → ∀ yc : PadicAlgCl p, yc ^ 2 = f.eval c →
    (‖yc‖ < 1 → Even (u.roots.filter fun α => ‖α - c‖ < 1).card) ∧
    (‖yc‖ = 1 →
      (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α - yc‖ < 1).card =
      (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α + yc‖ < 1).card)

/-- **K12.** A polynomial over `ℚ(√d)`, mapped into `ℚ̄_p` by `σ`. -/
noncomputable def polyCl {d : ℚ} (σ : QF d →+* PadicAlgCl p) (f : Poly (QF d)) :
    Polynomial (PadicAlgCl p) :=
  (CPolynomial.toPoly f).map σ

/-- **K12.** `σ` is the embedding `e` describes: for irrational data, `|σ(√d) − sk| ≤ p^{-k}`. -/
def EmbAgrees {d : ℚ} (σ : QF d →+* PadicAlgCl p) (e : PEmb) (rat : Bool) : Prop :=
  rat = true ∨ ‖σ (QF.ω d) - ((e.sk : ℚ) : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(e.k : ℤ))

/-- **K12.** The power sums of a polynomial over `ℤ_p` as residues: `Sₙ(W) = resP W (Xⁿ W′)`. -/
noncomputable def psumZ (W : Polynomial ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  ((Risch.Jac.Padic.resP W (Polynomial.X ^ n * Polynomial.derivative W) : ℤ_[p]) : ℚ_[p])

/-- **K12.** `W* = xᵏ W(1/x)` as a power series over `ℚ_p`. -/
noncomputable def revPS (W : Polynomial ℤ_[p]) : PowerSeries ℚ_[p] :=
  Risch.Jac.Padic.ps W.reverse

end PAdic

/-! ## The statements (Appendix A; one `sorry` each) -/

section Statements

open Classical

variable {p : ℕ} [Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

/-- **T1 (Lemma L; proved in scratch, `lean/LogCongr.lean`).** `L = −log(P/Q) ≡ −(P − Q)
(mod p^{μ+1})` for `P ≡ Q ≡ 1 (mod p)`, `P − Q ≡ 0 (mod p^μ)`, `p` odd. -/
theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}
    (hP0 : PowerSeries.constantCoeff P = 1) (hQ0 : PowerSeries.constantCoeff Q = 1)
    (hQ : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Q - 1))
    (hδ : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (P - Q))
    (hL0 : PowerSeries.constantCoeff L = 0) (hL : P * Q * ∂ L = -(∂ P * Q - P * ∂ Q)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + (P - Q)) := by
  sorry

/-- **T2 (Lemma L, conjugate pairs; review M-2).** With `P = A + √a B`, `Q = A − √a B` (`a` a unit,
a non-square): `L₀ = −log(P/Q)/√a ≡ −2B (mod p^{μ+1})`, stated over `ℚ_p` only. -/
theorem log_congr_conj (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {a : ℚ_[p]} (ha : ‖a‖ = 1)
    {A B L : PSQ} (hA0 : PowerSeries.constantCoeff A = 1) (hB0 : PowerSeries.constantCoeff B = 0)
    (hA : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (A - 1))
    (hB : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) B)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : (A ^ 2 - PowerSeries.C a * B ^ 2) * ∂ L = -2 * (A * ∂ B - B * ∂ A)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + 2 * B) := by
  sorry

/-- **T3 (Lemma P, the generating function).** `W* · Σ_{n ≥ 1} Sₙ(W) zⁿ = −z (W*)′` for monic `W`. -/
theorem psum_gen {W : Polynomial ℤ_[p]} (hW : W.Monic) :
    revPS W * PowerSeries.mk (fun n => if n = 0 then 0 else psumZ W n) =
      -(PowerSeries.X * ∂ (revPS W)) := by
  sorry

/-- **T4 (Lemma P, residues as power sums).** For distinguished `W` and `F` of logarithmic growth,
`res_W(F W′) = Σₙ Fₙ Sₙ(W)` (the sum converges). -/
theorem res_psum {W : Polynomial ℤ_[p]} (hW : Risch.Jac.Padic.Dist W) {F : PSQ}
    (hF : Risch.Jac.Padic.Growth F) :
    Summable (fun n => PowerSeries.coeff n F * psumZ W n) ∧
    Risch.Jac.Padic.res W (F * Risch.Jac.Padic.ps (Polynomial.derivative W)) =
      ∑' n, PowerSeries.coeff n F * psumZ W n := by
  sorry

/-- **T5 (Lemma R, the algebraic core: Hermite interpolation with a degree drop).** Over a field,
for distinct centres `c i` with multiplicities `m i` and `t` top coefficients,
`Σ m i + t ≤ g`, every prescription of the first `m i` Taylor coefficients at each `c i` and of the
coefficients of `x^{g−1}, …, x^{g−t}` is met by some `h` of degree `< g`. -/
theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (c : Fin r → k) (hc : Function.Injective c)
    (m : Fin r → ℕ) (hsum : ∑ i, m i + t ≤ g) (a : (i : Fin r) → Fin (m i) → k)
    (b : Fin t → k) :
    ∃ h : Polynomial k, h.natDegree < g ∧
      (∀ i (j : Fin (m i)), (h.comp (Polynomial.X + Polynomial.C (c i))).coeff j = a i j) ∧
      (∀ j : Fin t, h.coeff (g - 1 - j) = b j) := by
  sorry

/-- **T6 (Steps 6–8, the linear-algebraic core).** Discs `i` with unit weights `κ i`, integral
Taylor coefficients `c i j n`, "logarithms" `ℓ i` and differences `Δ i` (supported on the finite
column sets `cols i`) satisfying the log congruence at every level `μ ≥ 1`; if every `Λ_j` vanishes
and the reduced column matrix has full rank (an integral vector with a unit entry is sent to a
vector with a unit entry), then every `Δ i = 0`. -/
theorem kernel_core {ι : Type*} [Fintype ι] {g : ℕ} (κ : ι → ℚ_[p]) (hκ : ∀ i, ‖κ i‖ = 1)
    (c : ι → Fin g → ℕ → ℚ_[p]) (hc : ∀ i j n, ‖c i j n‖ ≤ 1)
    (ℓ Δ : ι → PSQ) (cols : ι → Finset ℕ)
    (hsupp : ∀ i n, n ∉ cols i → PowerSeries.coeff n (Δ i) = 0)
    (hΔ1 : ∀ i, Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Δ i))
    (hcong : ∀ μ : ℕ, 1 ≤ μ → (∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (Δ i)) →
      ∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ i + Δ i))
    (hsum : ∀ i j, Summable (fun n => c i j n * PowerSeries.coeff n (ℓ i)))
    (hΛ : ∀ j, ∑ i, κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i) = 0)
    (hrank : ∀ x : (Σ i, cols i) → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, κ col.1 * c col.1 j col.2 * x col‖ = 1) :
    ∀ i, Δ i = 0 := by
  sorry

/-- **T7 (Prop. 5.1, the criterion is sound; H-1).** If `kcheck` passes, then for every embedding
`σ` that agrees with `e`, the pair `X` satisfies the disc pattern (K1) over `ℚ̄_p`. -/
theorem kcheck_pattern {P : Lvl 0} {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [Fact (Nat.Prime e.p)]
    {X : MP (QF d)} {w : KWit} (hk : kcheck P e X w = true) (σ : QF d →+* PadicAlgCl e.p)
    (hσ : EmbAgrees σ e (ratMP X)) :
    K1Pattern (polyCl σ (polyQF d P)) (polyCl σ X.u) (polyCl σ X.v) := by
  sorry

/-- **T8 (Theorem K, curve level).** Odd `p`, good reduction, `X` valid and reduced of degree
`1 ≤ deg ≤ g` with the disc pattern over `ℚ̄_p` through `σ`: no positive multiple of `X` is
principal, in a realization over `ℚ̄_p`. -/
theorem kernel_K (hp2 : p ≠ 2) {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (hgood : GoodRed p inp.P)
    {L : Type} [Field L] [Differential L] [Algebra (PadicAlgCl p) L]
    (R : HypRealization inp (PadicAlgCl p) L) (σ : QF res.d →+* PadicAlgCl p)
    (X : MP (QF res.d)) (hX : X.Valid (polyQF res.d inp.P)) (hdeg : X.u.natDegree ≤ genus inp.P)
    (hX0 : 1 ≤ X.u.natDegree)
    (hσ : ratMP X = true ∨ ∃ r : ℚ_[p], σ (QF.ω res.d) = (r : PadicAlgCl p))
    (hK1 : K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v))
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ Prin (checkCurve_of_checkRes hres) R ((N : ℤ) • mpDiv σ X) := by
  sorry

/-- **T9 (V8′, the divisor facts).** For a checked certificate, `N·X` is never principal, `N ≥ 1`, in
any realization through any `σ`. -/
theorem divisor_factsK {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (XK inp c)) := by
  sorry

/-- **T10 (V9′, infinite order).** For a checked certificate, `N·D` is never principal, `N ≥ 1`. -/
theorem checkK_infinite_order {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  sorry

/-- **T11 (V10′, no elementary integral).** -/
theorem checkK_not_elementary {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  sorry

/-- **T12 (V11′, soundness).** Every answer holds in every realization over `K`, for every producer
and all bounds. -/
theorem rischK_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (bK : KBounds) (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischK prodA prodL prodK prodT prodR b bK inp).Holds R := by
  sorry

/-- **T13 (V12′, ADR 0023's answers are kept).** Every answer of `rischJac` other than
`noCertificate` is returned unchanged. -/
theorem rischK_jac (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {j : JacResult K inp} (hj : rischJac prodA prodL prodK prodT prodR b inp = j)
    (hnc : ∀ r b', j ≠ .refused r (.noCertificate b')) :
    rischK prodA prodL prodK prodT prodR b bK inp = .jac j := by
  sorry

/-- **T14 (V15′, consistency).** A checked certificate never coexists with a checked
`integralLogK` certificate (ADR 0015). -/
theorem checkK_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : KCert}
    (h : checkK inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  sorry

/-- **T15 (the torsion certificate).** If `checkKTor` passes, `m·D` is principal in every
realization (so the class's order divides `m`). -/
theorem checkKTor_principal {inp : HypInput} {c : KCert} (h : checkKTor inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkKTor, Bool.and_eq_true] at h; exact h.1.1)) R w
      ((c.m : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  sorry

/-- **T16 (the torsion and non-torsion certificates exclude each other).** -/
theorem checkK_checkKTor {inp : HypInput} {c c' : KCert} (h : checkK inp c = true)
    (h' : checkKTor inp c' = true) (hres : c.res = c'.res) : False := by
  sorry

/-- **T17 (the refusal, characterized; V13′/V14′).** With checked residue witnesses in scope,
`searchK` finds nothing iff at every prime `p ≤ maxP`, every `s ∈ sqrtsFor p inp res`, the step
finds no passing certificate. -/
theorem searchK_none_iff (bK : KBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] :
    searchK bK inp res = none ↔
      ∀ p, p ≤ bK.maxP → (hp : Nat.Prime p) →
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        stepK bK inp res p = none := by
  sorry

/-- **T18 (where the answers come from; V19′/V20′, unconditional).** `notElementaryK`, `torsionK`
and `noPrime` come after `rischJac` refused with `noCertificate`, from residue witnesses that `prodR`
produced and that passed `checkRes`, in scope, with `searchK`'s result. -/
theorem rischK_src (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {res' : KResult K inp} (hres' : rischK prodA prodL prodK prodT prodR b bK inp = res')
    (hnot : ∀ j, res' ≠ .jac j) (hscope : ∀ r b', res' ≠ .refused r (.outOfScope b')) :
    ∃ r b' res, rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') ∧
      prodR inp = some res ∧ checkRes inp res = true ∧ inScopeK inp = true ∧
      ((searchK bK inp res = none ∧ res' = .refused r (.noPrime b' bK)) ∨
       ∃ c, searchK bK inp res = some c ∧ c.res = res ∧
         ((checkKTor inp c = true ∧ res' = .refused r (.torsionK c.m)) ∨
          (∃ h : checkK inp c = true, res' = .notElementaryK c h))) := by
  sorry

/-- **K13 (the eligible primes).** A prime is *eligible* for `(inp, res)` if it is odd, `p > g`,
`P` has good reduction at `p`, `p` splits in `ℚ(√d)` (or the residue data are rational), and `D` is
`𝔭`-integral for some `s ∈ sqrtsFor p inp res`. -/
def Eligible (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (p : ℕ) : Prop :=
  ∃ hp : Nat.Prime p, p ≠ 2 ∧ genus inp.P < p ∧
    (haveI : Fact (Nat.Prime p) := ⟨hp⟩; GoodRed p inp.P) ∧
    ∃ s ∈ sqrtsFor p inp res, (haveI : Fact (Nat.Prime p) := ⟨hp⟩;
      (redMP p s (resDiv inp.P res)).isSome)

/-- **T19 (completeness at an eligible prime; review L-5).** In genus 2–3, with checked residue
witnesses, the step at an eligible prime finds a certificate once the precision bound is large
enough (the reduction homomorphism; all centres are `F_p`-rational in genus `≤ 3`). -/
theorem stepK_complete {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    (hscope : inScopeK inp = true) [Fact (¬ IsSquare res.d)] {p : ℕ} (hel : Eligible inp res p) :
    ∃ k0, ∀ bK : KBounds, k0 ≤ bK.maxK →
      haveI : Fact (Nat.Prime p) := ⟨hel.1⟩
      (stepK bK inp res p).isSome := by
  sorry

/-- **T20 (K6: eligible primes exist).** With checked residue witnesses, some prime is eligible. -/
theorem exists_eligible {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] : ∃ p, Eligible inp res p := by
  sorry

/-- **T21 (totality, genus 2–3; the headline).** With residue witnesses that pass `checkRes`, in
genus 2–3, for all large enough bounds the run never answers `noPrime`: it answers through
`rischJac` (`base`, `notElementaryJac`, or a refusal other than `noCertificate`), `notElementaryK`,
or `torsionK`. -/
theorem rischK_total (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (inp : HypInput) {res : TorCert}
    (hR : prodR inp = some res) (hres : checkRes inp res = true) (hscope : inScopeK inp = true) :
    ∃ B : KBounds, ∀ bK : KBounds, B.maxP ≤ bK.maxP → B.maxK ≤ bK.maxK →
      ∀ r b' b'', rischK prodA prodL prodK prodT prodR b bK inp ≠ .refused r (.noPrime b' b'') := by
  sorry

/-- **T22 (non-vacuity of T8's hypotheses; as ADR 0023's V21).** On `y² = x⁵ − x + 1` at `p = 3`,
there are a realization over `ℚ̄_3`, an embedding and a valid reduced `X` of degree 1 with the disc
pattern and good reduction: every hypothesis of `kernel_K` except principality is satisfiable. -/
theorem kernel_K_nonvacuous :
    ∃ (inp : HypInput) (res : TorCert) (hres : checkRes inp res = true)
      (_ : Fact (¬ IsSquare res.d)) (L : Type) (_ : Field L) (_ : Differential L)
      (_ : Algebra (PadicAlgCl 3) L) (R : HypRealization inp (PadicAlgCl 3) L)
      (σ : QF res.d →+* PadicAlgCl 3) (X : MP (QF res.d)),
      GoodRed 3 inp.P ∧ X.Valid (polyQF res.d inp.P) ∧ X.u.natDegree ≤ genus inp.P ∧
      1 ≤ X.u.natDegree ∧ (ratMP X = true ∨ ∃ r : ℚ_[3], σ (QF.ω res.d) = (r : PadicAlgCl 3)) ∧
      K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v) := by
  sorry

/-- **T23 (T7 is not vacuous; the honest control).** Some `kcheck` call passes, with an agreeing
embedding (the four Appendix B kernel elements are instances). -/
theorem kcheck_nonvacuous :
    ∃ (P : Lvl 0) (d : ℚ) (_ : Fact (¬ IsSquare d)) (e : PEmb) (_ : Fact (Nat.Prime e.p))
      (X : MP (QF d)) (w : KWit), kcheck P e X w = true := by
  sorry

end Statements

end Risch.JacK
```

## Appendix B: the tests (`~/scratch/adr27/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0027 draft v1.1, Appendix B: the tests (compiled appended to Appendix A) -/

namespace Risch.JacK.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac Risch.JacK CompPoly

local notation "X" => Lvl.x 0

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 19) := ⟨by decide⟩
instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

abbrev Q2 := QF (-2)

/-- The rational embedding at `p` (rational data: `s`, `k`, `sk` are irrelevant). -/
abbrev eR (p : ℕ) : PEmb := ⟨p, 0, 1, 0⟩

/-- `n·D` over `ℚ(√−2)` on `y² = P` (Cantor, ADR 0023 J3). -/
def mulQ (P : Lvl 0) (D : MP Q2) (n : ℕ) : MP Q2 := cnsmul (genus P) (polyQF (-2) P) D n

/-- The criterion with the producer's witnesses. -/
def kc (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) : Bool :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kcheck P (eR p) Y (kprod P (eR p) Y)

def kw (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) : KWit :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kprod P (eR p) Y

def kcw (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) (w : KWit) : Bool :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kcheck P (eR p) Y w

/-- No nonzero `k·D`, `1 ≤ k < m`, passes (they are not in the kernel). -/
def noneBelow (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (D : MP Q2) (m : ℕ) : Bool :=
  (List.range' 1 (m - 1)).all fun k =>
    let Y := mulQ P D k
    Y.u.natDegree = 0 || !kc P p Y

def pt (a b : ℚ) : MP Q2 := ⟨CPolynomial.X - CPolynomial.C ((a : ℚ) : Q2), CPolynomial.C ((b : ℚ) : Q2)⟩

/-! ## The four kernel shapes (the spike's TC7 examples), accepted -/

def PPair : Lvl 0 := X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 4
def PInf : Lvl 0 := X ^ 5 + 3 * X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 2 * X + 1
def PW : Lvl 0 := X ^ 5 + X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 - 3 * X + 1
def P3 : Lvl 0 := X ^ 7 - 2 * X ^ 6 - X ^ 5 - X ^ 3 + 2 * X + 1

#guard genus PPair == 2 && genus P3 == 3
-- the orders mod p (the library's `ordMod`, fuel `ordFuelK`)
#guard ordMod 7 2 (pbarPoly 7 PPair) ⟨CPolynomial.X, CPolynomial.C 2⟩ (ordFuelK 7 2) == some 7
#guard ordMod 7 2 (pbarPoly 7 PInf) ⟨CPolynomial.X, 1⟩ (ordFuelK 7 2) == some 11
#guard ordMod 5 2 (pbarPoly 5 PW) ⟨CPolynomial.X, 1⟩ (ordFuelK 5 2) == some 5
#guard ordMod 7 3 (pbarPoly 7 P3) ⟨CPolynomial.X, 1⟩ (ordFuelK 7 3) == some 16

-- a pair at the centre 6 (p = 7)
#guard kc PPair 7 (mulQ PPair (pt 0 2) 7)
#guard (kw PPair 7 (mulQ PPair (pt 0 2) 7)).cen == [(6, 2)]
-- the disc at ∞ only (p = 7)
#guard kc PInf 7 (mulQ PInf (pt 0 1) 11)
#guard (kw PInf 7 (mulQ PInf (pt 0 1) 11)).cen == []
-- a Weierstrass pair (p = 5, centre 4, a root of P̄)
#guard kc PW 5 (mulQ PW (pt 0 1) 5)
#guard (kw PW 5 (mulQ PW (pt 0 1) 5)).cen == [(4, 2)]
-- genus 3: a pair at 4 and one point at ∞ (p = 7)
#guard kc P3 7 (mulQ P3 (pt 0 1) 16)
#guard (kw P3 7 (mulQ P3 (pt 0 1) 16)).cen == [(4, 2)]
-- 2m·D is in the kernel too
#guard kc PPair 7 (mulQ PPair (pt 0 2) 14)

/-! ## Non-kernel elements refused: every nonzero `k·D`, `1 ≤ k < m` -/

#guard noneBelow PPair 7 (pt 0 2) 7
#guard noneBelow PInf 7 (pt 0 1) 11
#guard noneBelow PW 5 (pt 0 1) 5
#guard noneBelow P3 7 (pt 0 1) 16

/-! ## Forged witnesses (rule 9b) -/

def XP : MP Q2 := mulQ PPair (pt 0 2) 7
def wP : KWit := kw PPair 7 XP
def Y3 : MP Q2 := mulQ PPair (pt 0 2) 3
def w3 : KWit := kw PPair 7 Y3

#guard kcw PPair 7 XP wP && !kcw PPair 7 Y3 w3
-- forged traces: q = 0 (every trace 0) and q·p (every trace ≡ 0): refused by the Bézout check
#guard !kcw PPair 7 Y3 { w3 with q := [] }
#guard !kcw PPair 7 Y3 { w3 with q := w3.q.map fun ab => (7 * ab.1, 7 * ab.2) }
-- a non-canonical but valid q (q + u): accepted (the trace sees q mod u only)
#guard kcw PPair 7 XP { wP with q := (coeffs (qPoly (-2) wP.q + XP.u)).map fun z => (z.re, z.im) }
-- wrong centre, wrong multiplicity, an extra centre of multiplicity 0, a duplicate residue
#guard !kcw PPair 7 XP { wP with cen := [(5, 2)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 1)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 2), (3, 0)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 1), (13, 1)] }
-- the same centre written as 6 + 7: accepted
#guard kcw PPair 7 XP { wP with cen := [(13, 2)] }
-- an empty centre list on a pair (pretending the points are at ∞): refused
#guard !kcw PPair 7 XP { wP with cen := [] }
-- a forged squarefree witness
#guard !kcw PPair 7 XP { wP with sqS := [] }
-- odd Weierstrass multiplicity (3D on PInf at p = 7: centres 2, and 3 a root of P̄): refused,
-- with the honest witnesses and with a forged even claim
#guard (kw PInf 7 (mulQ PInf (pt 0 1) 3)).cen == [(2, 1), (3, 1)]
#guard !kc PInf 7 (mulQ PInf (pt 0 1) 3)
#guard !kcw PInf 7 (mulQ PInf (pt 0 1) 3) { kw PInf 7 (mulQ PInf (pt 0 1) 3) with cen := [(3, 2)] }
-- a Weierstrass pair split into two claims at the same residue
#guard !kcw PW 5 (mulQ PW (pt 0 1) 5) { kw PW 5 (mulQ PW (pt 0 1) 5) with cen := [(4, 1), (9, 1)] }

/-! ## The review's forgeries (H-1), permanent tests -/

-- forgery 1: X = div(x³ + 7y) + 6∞ on PPair, principal, semi-reduced, degree 6 > g = 2, balanced
-- at the centre 0 at p = 7 (the prototype accepted it)
def XF : MP Q2 := ⟨ofList ([-196, 0, 0, -98, -147, -49, 1].map fun q : ℚ => (q : Q2)),
  ofList ([0, 0, 0, -1/7].map fun q : ℚ => (q : Q2))⟩
#guard XF.u.leadingCoeff == 1 && (polyQF (-2) PPair - XF.v * XF.v) % XF.u == 0
#guard !validRed (polyQF (-2) PPair) XF
#guard !kc PPair 7 XF
-- forgery 2: three points on one branch over 0 on y² = 1 + x(x−3)(x−6)(x⁴+1) (genus 3), at p = 3:
-- the prototype accepted it when told g = 2; here g is computed from deg P = 7, and p ≤ g refuses
def PG : Lvl 0 := X ^ 7 - 9 * X ^ 6 + 18 * X ^ 5 + X ^ 3 - 9 * X ^ 2 + 18 * X + 1
def XG : MP Q2 := ⟨ofList ([0, 18, -9, 1].map fun q : ℚ => (q : Q2)), 1⟩
#guard genus PG == 3 && validRed (polyQF (-2) PG) XG
#guard !kc PG 3 XG
-- and its p = 7 status is decided by the criterion on the same data (not in the kernel there)
#guard !kc PG 7 XG

/-! ## Degenerate inputs -/

-- X = 0, a non-monic u, deg v ≥ deg u, u ∤ f − v², deg P even: refused
#guard !kc PPair 7 MP.zero
#guard !kc PPair 7 { XP with u := CPolynomial.C (2 : Q2) * XP.u }
#guard !kc PPair 7 { XP with v := XP.v + XP.u }
#guard !kc PPair 7 { XP with v := XP.v + 1 }
#guard !validRed (polyQF (-2) (X ^ 6 + 1)) (pt 0 1)
-- p = 2, p dividing lc(P), a prime of bad reduction (P̄ not squarefree)
#guard !kc PPair 2 XP
#guard !kc (5 * X ^ 5 + 1) 5 (pt 0 1)
#guard !kc (X ^ 5 + 6 * X + 1) 3 (mulQ (X ^ 5 + 6 * X + 1) (pt 0 1) 4)

/-! ## The run, end to end (path tests) -/

-- the inputs (ADR 0023 Appendix B's path test, and an order-5 torsion divisor)
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

def sP : Lvl 0 := (1600/2869 : ℚ) * X ^ 3 + (2000/2869 : ℚ) * X ^ 2 + (2500/2869 : ℚ) * X + (3125/2869 : ℚ)
def tP : Lvl 0 := (-320/2869 : ℚ) * X ^ 4 + (-400/2869 : ℚ) * X ^ 3 + (-500/2869 : ℚ) * X ^ 2 +
  (-625/2869 : ℚ) * X + (256/2869 : ℚ)
def res0 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def i0 : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat (-1))) .y))
-- y² = x⁵ + 1, ∫ dx/(x y): D = 2((0, 1) − ∞), of order 5
def resT : TorCert := ⟨⟨1, (-1/5 : ℚ) * X, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
-- the irrational point (−2, √−29) (ADR 0023's iIrr): D over ℚ(√−29)
def iIrr : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat 2)) .y))
def rIrr : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -29, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/29⟩, ⟨0, 0, 0⟩⟩

def kindK {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} : KResult K i → String
  | .jac (.base _) => "base"
  | .jac (.notElementaryJac ..) => "notElementaryJac"
  | .jac (.refused _ w) => s!"jac refused {repr w}"
  | .notElementaryK c _ => s!"notElementaryK p={c.e.p} s={c.e.s} k={c.e.k} m={c.m}"
  | .refused _ w => s!"refused {repr w}"

def runK (i : HypInput) (r : Option TorCert) (b : SearchBounds) (bK : KBounds) : String :=
  kindK (rischK (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => r) b bK i)

#guard checkRes i0 res0 && checkRes iT resT && checkRes iIrr rIrr
-- ADR 0023's search skipped (maxP = 0): the kernel test answers at p = 3, m = 29
#guard runK i0 (some res0) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "notElementaryK p=3 s=0 k=1 m=29"
-- ADR 0023's search succeeds first: its answer is kept (T13)
#guard runK i0 (some res0) ⟨3, 2, 60⟩ ⟨10, 3⟩ == "notElementaryJac"
-- torsion: ADR 0023's enumeration finds n = 5 first; with maxN = 1 the kernel test answers m = 5
#guard runK iT (some resT) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.torsion 5"
#guard runK iT (some resT) ⟨0, 0, 1⟩ ⟨10, 3⟩ == "refused Risch.JacK.KRefuse.torsionK 5"
-- irrational residue data: p = 3 splits in ℚ(√−29) (s = 1 first)
#guard runK iIrr (some rIrr) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "notElementaryK p=3 s=1 k=1 m=29"
-- the bounds: no prime (maxP = 2) refuses; no residue witnesses and bad ones as ADR 0023
#guard runK i0 (some res0) ⟨0, 0, 60⟩ ⟨2, 3⟩ ==
  "refused Risch.JacK.KRefuse.noPrime { maxP := 0, maxK := 0, maxN := 60 } { maxP := 2, maxK := 3 }"
#guard runK i0 none ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.noResidue"
#guard runK i0 (some { res0 with e := 0 }) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.badResidue"

/-! ## Forged certificates at the checker (rule 9b) -/

instance : Fact (¬ IsSquare res0.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare rIrr.d) := QF.fact_not_isSquare (by decide)

def cOK : KCert := (searchK ⟨10, 3⟩ i0 res0).getD ⟨res0, eR 0, 0, ⟨[], [], [], []⟩⟩
def cIrr : KCert := (searchK ⟨10, 3⟩ iIrr rIrr).getD ⟨rIrr, eR 0, 0, ⟨[], [], [], []⟩⟩
#guard checkK i0 cOK && checkK iIrr cIrr && !checkKTor i0 cOK
-- m = 0, m = 1 (X = D: not in the kernel), a wrong m (28)
#guard !checkK i0 { cOK with m := 0 } && !checkK i0 { cOK with m := 1 } && !checkK i0 { cOK with m := 28 }
-- a composite p, p = 2
#guard !checkK i0 { cOK with e := { cOK.e with p := 9 } }
#guard !checkK i0 { cOK with e := { cOK.e with p := 2 } }
-- irrational data: the other square root's s with this sk, a precision claim beyond the Hensel
-- lift, k = 0, an sk that is not a root
#guard !checkK iIrr { cIrr with e := { cIrr.e with s := 2 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with k := 5 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with k := 0 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with sk := cIrr.e.sk + 1 } }
-- genus 4 is outside the run's scope (deg P = 9); `checkK` itself has no genus conjunct (v1.1)
#guard !inScopeK (inp (X ^ 9 + 1) (.inv (.mul .x .y)))
-- the torsion certificate on non-torsion data, and the non-torsion one on torsion data
#guard !checkKTor i0 { cOK with m := 29 }
#guard checkKTor iT ⟨resT, eR 3, 5, ⟨[], [], [], []⟩⟩ && !checkKTor iT ⟨resT, eR 3, 4, ⟨[], [], [], []⟩⟩

/-! ## Targeted controls (each check alone refuses a forgery; found for the mutation table) -/

/-- The producer's `q` recomputed for a (possibly forged) centre list. -/
def kwq (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) (cen : List (ℕ × ℕ)) : KWit :=
  let w := kw P p Y
  let a := freeRes p cen
  let q := (bezout1 ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : Q2)) ^ (cen.length + genus P))
    Y.u).1 % Y.u
  { w with cen := cen, q := (coeffs q).map fun z => (z.re, z.im) }

-- odd Weierstrass multiplicity alone: 8D on P3 at p = 7 has the single centre 2 (a root of P̄) of
-- multiplicity 3 and no other finite centre (no trace is computed)
#guard (kw P3 7 (mulQ P3 (pt 0 1) 8)).cen == [(2, 3)]
#guard !kc P3 7 (mulQ P3 (pt 0 1) 8)
-- a duplicated centre hides an unbalanced double point (2D on PW at p = 5, one branch over 0):
-- claimed as [(0, 1), (5, 1)] with q recomputed for that claim, every trace gains the factor x
#guard !kcw PW 5 (mulQ PW (pt 0 1) 2) (kwq PW 5 (mulQ PW (pt 0 1) 2) [(0, 1), (5, 1)])
-- an extra centre of multiplicity 0 with q recomputed: refused by the multiplicity check (it would be
-- harmless: no points there, so the trace check still refuses the non-kernel 3D)
#guard kcw PPair 7 XP (kwq PPair 7 XP [(6, 2), (3, 0)]) == false
#guard !kcw PPair 7 Y3 (kwq PPair 7 Y3 ((kw PPair 7 Y3).cen ++ [(3, 0)]))
-- the certificate with residue witnesses that fail checkRes (the same D): refused
#guard !checkK i0 { cOK with res := { res0 with e := 0 } }
-- the torsion certificate with m = 0, and with failing residue witnesses
#guard !checkKTor iT ⟨resT, eR 3, 0, ⟨[], [], [], []⟩⟩
#guard !checkKTor iT ⟨{ resT with e := 0 }, eR 3, 5, ⟨[], [], [], []⟩⟩
-- genus 4 (y² = x⁹ + 1, the order-9 point (0, 1)): out of scope for the run
def resT9 : TorCert := ⟨⟨1, (-1/9 : ℚ) * X, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT9 : HypInput := inp (X ^ 9 + 1) (.inv (.mul .x .y))
#guard checkRes iT9 resT9 && !inScopeK iT9
#guard runK iT9 (some resT9) ⟨0, 0, 1⟩ ⟨10, 3⟩ ==
  "refused Risch.JacK.KRefuse.outOfScope { maxP := 0, maxK := 0, maxN := 1 }"
-- a bad prime: x⁵ − x + 1 at p = 19 (19 ∣ disc = 2869): the producer's squarefree witness fails
#guard !kc (X ^ 5 - X + 1) 19 (mulQ (X ^ 5 - X + 1) (pt 1 1) 2)

/-! ## Mutation control: the trace is load-bearing -/

-- 2D on PW at p = 5 is a double point at the non-Weierstrass centre 0, both points on one branch
-- (not in the kernel): with every check but the trace it would pass (the centres and the
-- Bézout check pass)
#guard (kw PW 5 (mulQ PW (pt 0 1) 2)).cen == [(0, 2)]
#guard !kc PW 5 (mulQ PW (pt 0 1) 2)

end Risch.JacK.Tests
```
