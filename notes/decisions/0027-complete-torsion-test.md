# ADR 0027: the complete torsion test for genus 2–3 (Theorem K; one prime decides)

**Status:** draft v2 (2026-11-14). The independent review of v1
(`notes/reviews/2026-11-14-adr27.md`) is resolved below ("The ADR 0027 review and v2"). No statement
changed beyond those the lead's brief named: T5 gains `hg : 1 ≤ g`, and T23 gains `∃ σ, EmbAgrees`.
Docstrings changed: T5, T22, T23 and `KRefuse.noPrime`.
- **Sign-off: K0–K5 signed off by the lead** (2026-11-14, the brief below: "If no statement changed
  beyond T5's hypothesis and T23's ∃ σ, record K0–K5 as signed off by the lead and merge the ADR").
  That covers definitions K1–K13 and statements T1–T18, T22, T23.
- **K6 signed off by the lead (2026-11-15)**, after the K6 review and its re-review
  (`notes/reviews/2026-11-15-adr27-k6.md`, `notes/reviews/2026-11-15-adr27-k6v2.md`): the plan in
  "K6 plan (signed off by the lead, 2026-11-15)", with T19–T21 as in Appendix A (no statement
  changes). It supersedes the K6 row of "Stages" and its F1–F9 list.
- **K6 built (2026-11-15)** on branch `adr27-k6`: T19–T21 proved, no statement changed (see "K6
  build"). Merged through `gate_merge.sh` at the milestone.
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
  107 `#guard`s in v2 (80 in v1/v1.1), all passing. Two deliberately false guards fail, as a control
  on the harness.
- **Mutation spec:** `notes/decisions/0027-mutants.json` (a copy of `~/scratch/adr27/mutants.json`);
  the table is under "Pre-sign-off checklist", item 8.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## The ADR 0027 review and v2 (2026-11-14)

**The lead's brief:** "ADR 0027 review: copy … REPORT.md verbatim into notes/reviews/ with
resolutions and the provenance check. Then v2 (on top of v1.1's dropped conjunct): H-1 …, M-1 …,
M-2 …, M-3 …, L-1 to L-4 …. Re-run the checklist and spec. If no statement changed beyond T5's
hypothesis and T23's ∃ σ, record K0–K5 as signed off by the lead and merge the ADR (docs-only,
under the lock); build K0–K5 as the soundness milestone. K6 stays unsigned: stop for a short review
of its Mumford-level lemma list before building it."

| finding | resolution in v2 |
|---|---|
| **H-1** (T5 false at `g = 0`) | T5 gains `(hg : 1 ≤ g)`; every use has `g ≥ 2`. Stop trigger **S3** now covers any draft statement found false. The reviewer's machine-checked counterexample is recorded in the statement-level controls. It is not a test: it cannot be stated against v2's T5 |
| **M-1** (four "required" survivors are reachable) | The reviewer's four forgeries (M2, M5, M22, M29) and M-2's M3 control (`X2c`) are permanent tests (Appendix B, "The ADR 0027 review's forgeries and controls"). M2, M5, M22 and M29 are now **caught**. M8 is required by `kcheck_pattern` and `divisor_factsK`; M9 by `divisor_factsK` only (not T7). M23 stays required, with the reviewer's reachability analysis as its reason. M18 is reworded as "harmless for soundness, stricter" and M21 as "equivalent within T7's hypothesis". M36 left with v1.1's conjunct. Item 8 has the new table. **My M2 reason in v1 was wrong**: `CPolynomial`'s `%` is the field remainder scaled by `lc⁻¹`, and my `7^20` attempt failed only through `finPart`'s `vmin` fold starting at 0 |
| **M-2** (control table) | The rows are corrected ("Statement-level controls"): T7's real control `X2c`; T8's `hp2` on `iT`'s curve at `p = 2` (guarded pieces); the genus-4 row moved from T21 to T19 and labelled argued, since T21 is true without `hscope` (`rischK` answers `outOfScope`); `hσ` labelled argued; a new T19 `p > g` row (`P3` at `p = 3`, `m = 20`, guarded). The table's header now says which rows are argued |
| **M-3** (K6's `F_p` divisor language) | K6's lemma list is written at the Mumford level ("Stages", K6, F1–F9): `A + B·y` over `F̄_p`, orders through the norm, `L(d∞)` for `d ≤ g`. New stop trigger **S12**: the `F_p` side needs a divisor language beyond `A + B·y` |
| **L-1** | T22's docstring says `1 ≤ deg X ≤ g` (the example `29·D` has degree 2). T23 gains `∃ σ, EmbAgrees σ e (ratMP X)` |
| **L-2** | `KRefuse.noPrime`'s docstring cites T18 and T17, not the undeclared `rischK_noPrime_iff`. The Summary's numbers are K0–K6 and 12,500–25,400 (already corrected in v1.1) |
| **L-3** | T18's and T21's sketches state `ordMod`'s `m ≥ 1` (`firstZero` returns `n + 1`) |
| **L-4** | M-1's conjugate-pair refinement: `η = v·Y₀⁻¹` with `η² = a` makes the disc algebra a `ℚ_p(√a)`-module, and `W_U`, `W_ι` are characteristic polynomials over `ℚ_p(√a)`. So K1b's model is used in the per-disc construction too. K4's T7 proof uses no Galois-stable partial sums (the reviewer's argument). Both are in the stage table and the sketches |
| **L-5** | No change (the equivalences were rechecked by the reviewer) |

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

## Amendment during the build: T8's `hcen` (lead, 2026-11-14)

Found while building K5. **T8 as signed off was stronger than the proof plan covers.** The lead's
answer 4 dropped the genus conjunct from `checkK`, so T8 (and T9) cover genus `≥ 4`. There an `X`
with the disc pattern can have a disc whose `x`-centre lies in `F_{p^r}`, `r ≥ 2` (a pair centre
`c̄ ∈ F_{p²}` and its conjugate need 4 points). The proof (THEOREM-K Remark 1.3: in genus `≤ 3` every
centre is `F_p`-rational) assumes `F_p`-rational `x`-centres; its only extension field is `ℚ_p(√a)`
(K1b), for conjugate `y`-values.

**Signed off: option A.** T8 gains the hypothesis

    (hcen : ∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α − (c : PadicAlgCl p)‖ < 1)

and T22 gains the same conjunct. T9's statement is unchanged: its proof obtains `hcen` from `kcheck`
(`finPart_spec` and the centre product: the reduced integral roots of `u` are the centres
`cᵢ ∈ F_p`). So T8 covers exactly what the criterion certifies, in every genus. Appendix A is
updated; the statement check (`Test/Adr27Statements.lean`) gains T8 and T22 when they are proved,
with a negative-control perturbation that drops `hcen` (it must fail).

**Not taken:** option B, keeping T8 and extending the proof to `x`-centres in `F_{p^r}` (disc
theory over unramified `O_r`, the value group of `K_r`, and T1/T6 beyond `ℚ_p` or a Galois-orbit
aggregation; a guessed 3,000–6,000 lines). It is recorded as the genus `≥ 4` follow-up. Option C
(`genus ≤ 3` in T8) would need the genus conjunct back in `checkK`, reversing answer 4.

## Build record: T22's witness and K5's negative controls (lead, 2026-11-14)

**T22's witness.** T22's statement is unchanged (as amended: with the `hcen` conjunct). Its
docstring's example `X = 29·D` on `y² = x⁵ − x + 1` passes `kcheck` (Appendix B), but the Bézout
witness `q` for it has rational coefficients of about 600 digits, too large for a kernel check. The
proof (`Risch/JacK/NonVacuousK.lean`) uses instead the rational point `(7/9, 173/243)`
(`(7/9)⁵ − 7/9 + 1 = (173/243)²`) on the same curve at `p = 3`: `X = (x − 7/9, 173/243)`, of degree
`1 ≤ g = 2`, with Appendix B's input `i0` and residue witnesses `res0`. `checkRes i0 res0` and
`kcheck` at `e = (3, 0, 1, 0)` (witness `q = 81/49`) are checked by the kernel (`decide +kernel`,
about 16 s with the import; no `native_decide`), and `kcheck_facts`, T7 and `kcheck_hcen` give every
conjunct. `X`'s root has `‖7/9‖₃ = 9 > 1`, so the disc pattern and `hcen` hold with no integral
root.

**K5's negative controls.** Besides the two `hcen` perturbations of the amendment (T8 without
`hcen`, T22 without the `hcen` conjunct), `scripts/test_adr27_statements.py` has five from the
statement-level control table: T8 without `p ≠ 2`, without `GoodRed`, without `deg ≤ g`; T9 without
`N ≥ 1`; T16 without `c.res = c'.res` (confirmed by the lead, 2026-11-14). Run: "Adr27Statements
negative control passed (2 positive, 18 negative controls)".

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
| **M-1** (root-free per-disc factors) | Budgeted in K3 and K4 ("Decisions", item 6). The branch split is by **idempotents**. On the `x`-disc algebra `A = ℚ_p⟦t⟧/(u_c)`, `ε = v·Y⁻¹` satisfies `ε² = 1`, so `e± = (1 ± ε)/2` split `A = A₊ × A₋` (`p` odd). Then `W_U` and `W_ι` are the characteristic polynomials of `t` on `A₊` and `A₋`. At the Weierstrass discs and at `∞`, the factors are the characteristic polynomials of `s = y` and of `t = x^g/y` on the disc algebra. The disc algebra itself comes from Weierstrass preparation of `u(c̃ + t)` (`PowerSeries.exists_isWeierstrassFactorization`, `#check`ed on the pinned Mathlib). **v2 (review L-4):** for a conjugate pair `Y = √a·Y₀`, `ε` is not in `A`. There `η = v·Y₀⁻¹ ∈ A` satisfies `η² = a`, making `A` a `ℚ_p(√a)`-module (`η ↦ √a`), and `W_U`, `W_ι = A₀ ± √a B₀` are characteristic polynomials of `t` over `ℚ_p(√a)` |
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
| T8 | `kernel_K` | **Theorem K**: odd `p`, good reduction, `X` valid, reduced, `1 ≤ deg ≤ g`, with the disc pattern, `σ(√d) ∈ ℚ_p` or `X` rational, **`F_p`-rational `x`-centres (`hcen`, amendment 2026-11-14)** ⇒ `N·X` not principal (realization over `ℚ̄_p`) | K2, K3, K5 |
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
| T22 | `kernel_K_nonvacuous` | T8's hypotheses are satisfiable (except principality), `hcen` included (amendment 2026-11-14) | K5 |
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
  are taken in `PadicAlgCl p`. **v2 (review L-4): no Galois-stable partial sums.** In `ℚ̄_p`,
  `σ(T) − Σ_{α near cᵢ} h(α)` is a finite sum of terms of norm `< 1`, the terms near `cᵢ` sum to
  `σᵢ·U` with `‖U‖ = 1`, and `redEmb T = 0` with `EmbAgrees` gives `‖σᵢ‖ < 1`, hence `σᵢ = 0`. The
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
  - **T18 (v2, review L-3):** `rischK`'s third branch (a `some c` passing neither check) is
    unreachable. `stepK` returns only certificates passing `checkK`, or torsion ones, which pass
    `checkKTor` because `ordMod`'s `firstZero` returns `n + 1 ≥ 1`.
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
  `notElementaryK`, because `stepK` returns only certificates passing `checkKTor` (with `m ≥ 1`:
  `firstZero` returns `n + 1`; v2, review L-3) or `checkK`.
- **T22:** the path test's certificate (`y² = x⁵ − x + 1`, `p = 3`, `m = 29`): `X = 29·D`, of degree 2
  with both points in the disc at `∞`, satisfies the pattern by T7. Any small `X` with the pattern
  would do (review).
- **T23:** the smallest Appendix B kernel element, with `σ` any embedding when `X` is rational (v2:
  `∃ σ, EmbAgrees`). An irrational instance (`cIrr`) would also cover the Hensel branch. **Risk:** a
  kernel-checked proof may be too slow (S6).

## Statement-level controls

For each key hypothesis, an input shows that dropping it makes the statement false. Rows marked
**argued** have no constructed example. Every other row is a concrete input, machine-checked where a
guard is cited. At the build, `Test/Adr27Statements.lean` and `scripts/test_adr27_statements.py`
follow ADR 0023's pattern: verbatim restatements, `type_of%` `rfl`, `#same_binders`, and this
perturbation list.

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| T5 | `hg : 1 ≤ g` (v2, review H-1) | at `g = 0` (`r = t = 0`) the conclusion `natDegree < 0` is impossible. The reviewer's `example : False` from v1's T5 (`~/scratch/review-adr27/lean/Forge27.lean`) |
| T7 | `kcheck`'s `validRed` (`deg u ≤ g`) | v2 (review M-2): `P2c = x⁵ − 9x⁴ + 19x³ − 9x² + 18x + 1`, `X2c = (x(x − 3)(x − 6), 1)` at `p = 3`: three points on one branch, so not in the pattern, and the trace reads 0. Refused only by `deg u ≤ g` (`#guard !kc P2c 3 X2c`; mutant M3 accepts it). Forgery 1 *satisfies* the pattern, so it controls T8/T9, not T7 |
| T7 | `g` computed (`g < p` with the true `g`) | forgery 2: three points on one branch, not in the pattern (`#guard !kc PG 3 XG`) |
| T7 | `kcheck`'s `u` monic, `u ∣ P − v²`, `redEmb`'s precision | the reviewer's forgeries `XM2`, `XM5`, `XM22`: each satisfies `EmbAgrees` for every `σ` and fails the pattern; only the conjunct refuses it (guards; mutants M2, M5, M22 accept) |
| T8 | `GoodRed` | TC3 (spike): order-10 torsion `X = 2D` on `x⁵ + (x² − 6x − 6)²` at `p = 3` has the disc pattern at the singular point |
| T8 | `hdeg : deg ≤ g` | forgery 1: `X = div(x³ + 7y) + 6∞`, principal, in the pattern (`#guard !validRed …`; the review's PARI: `v(Λ) ≈ 39` while `μ = 1`) |
| T8 | `hp2 : p ≠ 2` | v2 (review M-2), genus 2 on Appendix B's `iT` curve: `y² = x⁵ + 1`, `X = (0, 1) − ∞`, `5X = div(y − 1)`. At `p = 2`, `GoodRed` holds (squarefree witness guarded), and the pattern holds because `ȳ = −ȳ` in characteristic 2 (by hand). Guards: `5X = 0`, validity, rationality, the witness. Also T1 fails at `p = 2` (spike TC4) |
| T8 | `hσ` (no ramified embedding) | **argued:** at `p = 3`, `e = 2 = p − 1` is the classical boundary where `p`-torsion can enter the kernel (Cassels–Flynn (7.4.1)). No example constructed |
| T8 | `hX0 : 1 ≤ deg` | `X = 0` is principal |
| T1 | `hp2` | TC4: 129 of 13,920 violations at `p = 2` |
| T2 | `hA` (`A ≡ 1`) | `gp/t2conj.gp`: 1,189 of 1,450 violations with `A = 1 + z + …`; the reviewer's `gp/t2rev.gp` controls also fail |
| T6 | `hrank` | forgery 1's `m = 3 > g = 2` columns (the review's PARI) |
| T9, T10 | `checkK` | the spike's TC7: every nonzero `k·D`, `k < m`, refused (Appendix B `noneBelow`); the reviewer's `cR29` (M29) |
| T19 | `Eligible`: good reduction | spike TC2: at bad primes, two genus-1 `X = red(m·D)` are not in the kernel |
| T19 | `Eligible`: `p > g` | v2 (review M-2): `P3` at `p = 3` (genus 3), `X = 20·D` is a genuine kernel element (one point at `∞` and a Weierstrass pair), refused by `g < p` (`#guard !kc P3 3 (mulQ P3 (pt 0 1) 20)`) |
| T19 | `hscope` (genus `≤ 3`) | **argued** (v2, moved from T21, which is true without `hscope` because `rischK` answers `outOfScope`): in genus `≥ 4` a kernel element at an eligible prime may have centres in `F_{p²}`, which `kcheck` cannot certify. The review found 7 of 32 such cases at `p = 3`, where `p ≤ g`, so not eligible. An eligible-prime example was not constructed (the reviewer's GP search timed out) |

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
  - Appendix B: 107 guards (v2) on the draft's own definitions, including three end-to-end runs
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

`python3 scripts/check_failure_sites.py notes/decisions/0027-complete-torsion-test.md --section "Failure-site table" --draft ~/scratch/adr27/Draft.lean` (re-run on v2):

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
`notes/decisions/0027-mutants.json`; **v2: 43 mutants**; tests: Appendix B with the review's
forgeries; no proved helpers in the draft):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 validRed: deg f odd: 1 #guard failures, 0 other errors -> caught
M2 validRed: u monic: 1 #guard failures, 0 other errors -> caught
M3 validRed: deg u <= g (H-1): 3 #guard failures, 0 other errors -> caught
M4 validRed: deg v < deg u: 1 #guard failures, 0 other errors -> caught
M5 validRed: u | f - v^2: 1 #guard failures, 0 other errors -> caught
M6 kcheck: deg u >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: X.u = 1 makes every polynomial % 1 = 0 ≠ 1, so the Bézout conjunct (kept) refuses X = 0)
M7 kcheck: g < p: 2 #guard failures, 0 other errors -> caught
M8 kcheck: P p-integral: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern, divisor_factsK: P p-integral: in a finite disc y = v(α) must reduce to ±ȳ_c (T7; with a non-integral P, v(α) ≢ ±y_c is possible inside a disc), and T8's GoodRed in T9's proof)
M9 kcheck: lc(P) a unit: 0 #guard failures, 0 other errors -> survives (required by divisor_factsK: lc(P) a unit: T8's GoodRed (good reduction) in T9's proof. Not needed by T7 (review M-1: with p ∣ lc the ∞-roots still satisfy |v(α)| ≤ |α|^{g+½}))
M10 kcheck: P-bar squarefree: 1 #guard failures, 0 other errors -> caught
M11 kcheck: multiplicities >= 1: 1 #guard failures, 0 other errors -> caught
M12 kcheck: centres distinct mod p: 1 #guard failures, 0 other errors -> caught
M13 kcheck: product of centres = u_fin-bar: 1 #guard failures, 0 other errors -> caught
M14 kcheck: d_fin = sum of multiplicities: 0 #guard failures, 0 other errors -> survives (equivalent: ū_fin = monicize(red) has degree exactly d_fin (its coefficient at d_fin has valuation v_min, a unit after scaling), and the product conjunct (kept) makes Σ nᵢ = deg ū_fin)
M15 kcheck: Weierstrass multiplicities even: 2 #guard failures, 0 other errors -> caught
M16 kcheck: Bezout witness q: 2 #guard failures, 0 other errors -> caught
M17 kcheck: branch balance (trace): 9 #guard failures, 0 other errors -> caught
M18 kcheck: trace check at W centres too: 0 #guard failures, 0 other errors -> survives (equivalent: harmless for soundness, not equivalent (review M-1): the mutant is stricter, adding the trace check at Weierstrass centres, where T̄ᵢ = 0 for every honest X (Prop. 5.1(d), ȳ = 0); at low precision that trace may be unreadable, so the mutant can refuse honest inputs the original accepts. No test distinguishes them at the producer's precision)
M19 kcheck: exact-zero shortcut removed: 0 #guard failures, 0 other errors -> survives (equivalent: T = 0 gives redEmb e 0 = some 0 (embQ 0 = 0 is p-integral, im = 0), so the shortcut changes nothing)
M20 kcheck: M one smaller: 12 #guard failures, 0 other errors -> caught
M21 redEmb: p-integral image: 0 #guard failures, 0 other errors -> survives (equivalent: equivalent within T7's hypothesis (review M-1): for an agreeing e, Prop. 5.1(d) makes T p-integral whenever the other checks pass, and finPart's reductions are of p^{−v_min}·uⱼ, integral by the choice of v_min. A kcheck call with a non-agreeing e (large k, v(T.im) < 0) distinguishes the mutant; harmless for soundness, since T7 assumes agreement)
M22 redEmb: precision: 1 #guard failures, 0 other errors -> caught
M23 resolved: precision: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: EmbAgrees: v_𝔭(z) is read through embQ only when the error |b|·p^{−k} is below |embQ e z|. Reachability (review M-1): a misread changes finPart only through a coefficient above the misread j0 whose true valuation is ≤ v_min < 0, since every other misread is caught by redEmb's precision; a bounded search (j·D for iIrr's D, j < 40, p ∈ {3, 5, 7}, k = 0) found no input where the original and the mutant differ)
M24 finPart: d_fin the smallest minimizer: 19 #guard failures, 0 other errors -> caught
M25 pembOK: p prime: 0 #guard failures, 0 other errors -> survives (equivalent: checkKPrime dispatches on `if hp : Nat.Prime c.e.p` first (else false), so pembOK's primality conjunct is never decisive (ADR 0023's M30/M34 pattern))
M26 pembOK: p odd: 0 #guard failures, 0 other errors -> survives (equivalent: kcheck requires g < p with g = (deg P − 1)/2 ≥ 2 (checkRes: deg P odd and ≥ 5), so p ≥ 3)
M27 pembOK: k >= 1: 1 #guard failures, 0 other errors -> caught
M28 pembOK: d p-integral: 0 #guard failures, 0 other errors -> survives (equivalent: checkRes's canonRes makes d an integer, so pInt p d always holds (ADR 0023's M3))
M29 pembOK: p does not divide d: 1 #guard failures, 0 other errors -> caught
M30 pembOK: sk = s mod p: 2 #guard failures, 0 other errors -> caught
M31 pembOK: p^k | sk^2 - d: 1 #guard failures, 0 other errors -> caught
M32 pembOK: rational data skip the split test: 2 #guard failures, 0 other errors -> caught
M33 checkKPrime: m >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: m = 0 gives XK = MP.zero, which kcheck's Bézout conjunct refuses (as M6))
M34 checkKPrime: no pembOK: 5 #guard failures, 0 other errors -> caught
M35 checkK: checkRes: 1 #guard failures, 4 other errors -> caught
M37 checkKTor: checkRes: 1 #guard failures, 2 other errors -> caught
M38 checkKTor: m >= 1: 1 #guard failures, 2 other errors -> caught
M39 checkKTor: X = 0: 5 #guard failures, 0 other errors -> caught
M40 rischK: no torsion branch: 1 #guard failures, 0 other errors -> caught
M41 rischK: no scope test: 1 #guard failures, 0 other errors -> caught
M42 rischK: kernel test on every jac refusal: 5 #guard failures, 0 other errors -> caught
M43 stepK: torsion branch skipped: 1 #guard failures, 0 other errors -> caught
M44 searchK: primes in decreasing order: 2 #guard failures, 0 other errors -> caught
summary: 31 caught, 9 equivalent, 3 required by a statement, 0 unexplained survivors []
exit 0
```

**Exit code: 0. 31 caught, 9 equivalent, 3 required.**
- **Caught.** Every conjunct a test reaches is caught. That includes H-1's (`M3`, now also by the
  T7 control `X2c`; `M7`) and **the four the review reached (v2): `M2`, `M5`, `M22` (T7
  counterexamples for the mutant) and `M29`** (a forged certificate at the ramified prime 29).
- **9 equivalent** (reasons in the spec):
  - `M6`, `M33`: `X = 0` fails the Bézout check mod 1;
  - `M14`;
  - `M18`: **harmless for soundness, stricter**. It can refuse honest inputs at low precision;
    no test distinguishes the two at the producer's precision;
  - `M19`;
  - `M21`: **equivalent within T7's hypothesis**; a non-agreeing `e` distinguishes it;
  - `M25`, `M26`, `M28`.
- **3 required by a statement** (rule 7; each is a build-stage debt: remove the conjunct and confirm
  the named proof fails):
  - `M8` (`P` `p`-integral): `kcheck_pattern`, `divisor_factsK`;
  - `M9` (`lc(P)` a unit): `divisor_factsK` only (review M-1: T7 does not need it);
  - `M23` (`resolved`'s precision): `kcheck_pattern`, with the reviewer's reachability analysis and
    bounded search (no input found).
- **The v1 record had an error** (review M-1). v1 listed `M2` as unreachable because "`CPolynomial`'s
  `%` and `finPart` misread a non-monic `u`". The `%` is the field remainder scaled by `lc⁻¹`. My
  `7^20` attempt failed only through `finPart`'s `vmin` fold starting at 0; the reviewer's
  unit-scaled forgery reaches it.
- **History:**
  - v1: 27 caught, then 17 survivors, then exit 0 at 27/10/7 (`mutate.v1.out`, `mutate.v1b.out`);
  - v1.1: 43 mutants, 27/9/7 (`mutate.v11.out`; one harness error first, `mutate.v11a.out`);
  - v2: 31/9/3. The reviewer's independent re-run on v1's spec plus the forgeries gave 31/10/3,
    and v2's 9 equivalents are those 10 minus `M36`.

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
| K1b | the M-2 model `ℚ_p(√a)` as pairs over `ℚ_[p]` (max norm, multiplicative, value group `p^ℤ`); parallel copies of `TinyAbel`/`Series`/`Decay`/`Poly` over it; **v2 (review L-4):** also used by K3's conjugate-pair factors | 1,000–2,500 | 6 |
| K2 | the disc at `∞`: `Z(t²)` by Lagrange inversion, the differentials, Lemma S at `∞`, the residue theorem through the trace to the `z`-line | 1,500–3,000 | 8 |
| K3 | pair discs (points on both branches) and Weierstrass discs: Lemma S, residues, the expansions; **M-1: the idempotent branch split (split pairs), `η² = a` and characteristic polynomials over `ℚ_p(√a)` (conjugate pairs; review L-4), and the characteristic polynomials of `y` and `x^g/y`** (500–1,000 of this) | 2,000–4,000 | 10 |
| K4 | T7: roots in `PadicAlgCl p`, the Newton polygon, the trace estimate (v2, review L-4: no Galois-stable partial sums); **M-1: from the root pattern to the per-disc factors** (500–1,500 of this) | 2,000–4,500 | 10 |
| K5 | T8 (assembly: Steps 1–8), T9–T18, T22 | 1,000–2,000 | 6 |
| K6 (**superseded:** see "K6 plan (signed off by the lead, 2026-11-15)") | T19 through the Mumford-level lemmas F1–F9 below (review M-3), T20, T21 | 2,900–5,900 (the least certain row) | 14 |

**K6 at the Mumford level (v2, review M-3; for the lead's short review before K6 is built).** The
library's divisor language (`HypRealization`, `Place`, `HasDivG`, `reduced_principal`, V2/V3) is
characteristic 0 only. K6 does not port it. It works with functions `φ = A + B·y`, `A, B ∈ k[x]`, on
`C̄ : y² = P̄` over `k = F̄_p` (or a finite extension of `F_p` large enough), `p` odd, `P̄`
squarefree of degree `2g + 1`:
- **F1 (orders through the norm).** `N(φ) = A² − B²P̄`.
  - At a non-Weierstrass point `Q = (a, b)`: `ord_Q φ = ord_t (A + B·Y_Q)(a + t)`, with
    `Y_Q ∈ k⟦t⟧` the branch, `Y_Q(0) = b` (`p` odd). Then `ord_Q φ + ord_{ιQ} φ = ord_{x=a} N(φ)`.
  - At a Weierstrass point `(r, 0)`: `ord = min(2·ord_r A, 1 + 2·ord_r B)`.
  - At `∞`: `ord_∞ φ = −max(2 deg A, 2 deg B + 2g + 1)`.
  - These are definitions, with their consistency with `N` proved.
- **F2 (degree zero).** For `φ ≠ 0`, the orders at the finite points (each `x`-root of `N` counted
  as above) sum to `−ord_∞ φ`. This comes from `deg N(φ)` and F1.
- **F3 (`L(d∞)`, `d ≤ g`).** If `ord_∞ φ ≥ −d` with `d ≤ g`, then `B = 0` and `deg A ≤ d/2`, since
  `2 deg B + 2g + 1 > d`.
- **F4 (uniqueness of reduced representatives over `k`).** A valid reduced Mumford pair `(ū, v̄)` over
  `k` with `deg ū ≤ g` that equals `div φ + deg ū·∞` (in F1's orders) has `ū = 1`. By F3, `φ` is a
  polynomial in `x` of degree `≤ deg ū/2`, so its zeros come in pairs `Q + ιQ` or `2W`, which reduced
  pairs exclude.
- **F5 (Cantor over `k`).** The divisor identities of composition and of one reduction step (ADR
  0023's V3/V2), stated with F1's orders: `(y + v)/u` and the composition's `d(x)` and Bézout data
  as explicit `A + B·y` quotients. No realization is used.
- **F6 (the order).** `firstZero` over `F_p` finds `m ≤ ordFuelK p g` with `m·D̄ ∼ 0`. This is
  pigeonhole on the `≤ (g+1)p^{2g}` reduced pairs, with F4 and F5.
- **F7 (Lemma S, general form).** For `φ = (A + B·y)` over `ℤ_p` (or `O_r`), Gauss-normalized
  (`φ̄ ≠ 0`): at every closed point `Q̄`, `ord_{Q̄}(φ̄)` (F1) equals the degree of `div φ` in the disc
  of `Q̄`. This is Weierstrass preparation per disc type: K2/K3's discs, with nonzero degrees.
- **F8 (the reduction homomorphism).**
  - `X = red(m·D)` over `ℚ(√d)` (Cantor, V1–V4), and V6's descent gives `φ` with
    `div φ = m·D − X` (over `ℚ(√d) ⊂ ℚ_p`).
  - By F7, `φ̄` has divisor `m·D̄ − X̄_fin + (…)·∞`, where `X̄_fin` specializes `X`'s finite points.
  - With F6, `X̄_fin − deg·∞ ∼ 0`. By F4, after cancelling `Q̄ + ιQ̄` and `2W̄`, nothing remains,
    which is the disc pattern.
- **F9 (the criterion's completeness).** The disc pattern with `F_p`-rational `x̄`-centres (genus
  `≤ 3`; THEOREM-K Remark 1.3) makes `kprod`'s witnesses pass `kcheck` at large enough `k`. This is
  Prop. 5.1(d) read backwards, plus the Bézout and squarefree witnesses' existence.

**Total: 12,500–25,400 lines, caps 63 working days.** This is above the spike's
10,500–21,000. The difference is K0 (the definitions are real code, now written) and the explicit
M-1 budget.

**Stop triggers** (each stops the work and reports to the lead):
- **S1:** any stage exceeds 1.5 times its cap.
- **S2:** a needed change to a signed-off definition or statement of ADR 0020 or 0023, including
  edits to `Risch/Jac/Disc/` (K1b must be a parallel copy).
- **S3 (v2, review H-1):** any draft statement is found false as stated (a counterexample to a statement).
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
- **S12 (K6; v2, review M-3):** the `F_p` side needs a divisor language beyond `A + B·y` (F1–F9): for
  example places of a function field over `F_p`, or a port of `HypRealization` to characteristic `p`.

**Order:** K0, then K1 and K1b in parallel with K2, then K3, K4, K5. **The soundness milestone K0–K5
is merged through `gate_merge.sh` before K6** (lead, answer 3): a sound run whose `noPrime` is
classically impossible at eligible primes. Then K6 (milestone: totality). Merges at milestones
(rule 12).

## K6 plan (signed off by the lead, 2026-11-15)

**Signed off by the lead (2026-11-15), no statement changes.** This section answers the K6 review
(`notes/reviews/2026-11-15-adr27-k6.md`): H-1's options (c′) and (a) assessed, option (a) chosen,
and M-1, M-2, M-3, L-1, L-2, L-3 and S13 folded in. It was revised after the re-review
(`notes/reviews/2026-11-15-adr27-k6v2.md`: M-1 normalize first, L-1 the residue field's algebraic
closure, L-2, L-3). It replaces the K6 row and F1–F9 above. **No statement or signed-off definition
changes.**

### H-1: the assessment

**What T19's proof needs at a closed point `Q̄` with `x̄ ∉ F_p`.** F8 reads `χ̄`'s divisor point by
point. Two kinds of points can have `x̄ ∉ F_p`:
- `D`'s points (the reviewer's `iQ2` at `p = 3, 11, 13`);
- `X`'s points, before the pattern is proved (Remark 1.3's rationality is a consequence of the
  pattern, which is what F8 proves).

**Option (c′): narrow T19 to primes where `D`'s support splits completely.**

- **Is the statement sound?** Yes. The narrowed T19′ is a special case of T19, which is true
  classically.
- **Does it need the Galois closure at run time?** No.
  - The condition is computable on the run's own data: `ū_D` has `deg ū_D` roots in `F_p`,
    counted with multiplicity. That is `D`'s points with `x̄ ∈ F_p`, and `ȳ = v̄_D(x̄) ∈ F_p`.
  - The Galois closure appears only inside T20′'s existence proof, abstractly. Mathlib provides
    the splitting field of `N(u_D)·(x² − d)` over `ℚ`, `IsGalois`, and a primitive element `θ`
    with monic minimal polynomial `f ∈ ℤ[x]`. Normality gives polynomials `h_j` with
    `f(h_j(x)) ≡ 0 (mod f)` and `∏(h_j − h_k)² ≡ disc f (mod f)`, and polynomials `g_i` for the
    roots of `u_D`.
  - Schur's lemma (for `f(0) ≠ 0`: `f(f(0)·k·∏S)/f(0) ≡ 1 (mod ∏S)`, about 150–300 lines) gives
    infinitely many `p` with `p ∣ f(n)` for some `n`. At such `p`, outside finitely many bad primes, `f̄` and then `ū_D` split.
  - So nothing is computed or certified; T20′ is an existence proof. Estimate: 900–1,800 lines.
- **Does it remove the degree > 1 discs from the proof? No.** It removes `D`'s, but not `X`'s:
  - The `x`-line norm is Galois-free (`finRed`/`finPart_spec` already reduce the roots of an
    integral polynomial). It fixes only the **sum** `ord_{Q̄} χ̄ + ord_{ιQ̄} χ̄` at a
    non-Weierstrass `Q̄` (at a Weierstrass `Q̄ = ιQ̄` it gives the single order).
  - Frobenius ties counts only along `Q̄`'s orbit. When `ιQ̄` is not in that orbit (`ȳ ∈ F_p(x̄)`,
    not conjugate), nothing ties the two branches. (If `ιQ̄` is in the orbit, the balance is
    automatic, as in Remark 1.3's conjugate-`ȳ` case.)
  - So the balance at `X`'s degree-`r` discs needs the per-branch order, which is option (a)'s
    lemma (re-review L-2).
- **Cost.** (c′) is (a)'s per-disc lemma (for `X`), plus T20′ (900–1,800), plus a changed
  `Eligible`/T19/T20 (sign-off).
- **Not recommended.** The reviewer's (c) already noted that `X`'s discs remain.

**Option (a): F7 at every closed point, over an unramified `𝒪_r`.** All the needed Mathlib pieces
exist on the pin (`#check`ed 2026-11-15):
- `PowerSeries.exists_isWeierstrassFactorization` over any complete local ring (already used over
  `ℤ_p` in `Pkg.lean` and over `𝒪₂` in `O2.lean`);
- `Polynomial.IsDistinguishedAt`;
- `IsAdicComplete.henselianRing`.

What is missing is a model of `𝒪_r` and a generic per-disc lemma:

- **`𝒪_r` (500–900 lines).**
  - For `F̄ ∈ F_p[x]` irreducible of degree `r` (`r ≤ 6`: `F_p(x̄, ȳ)` has degree `≤ 2·3`), take
    a root `θ ∈ 𝕂` of a monic lift.
  - `𝒪_r := ℤ_p[θ] ⊂ 𝕂`. It has `‖Σ uᵢθⁱ‖ = maxᵢ ‖uᵢ‖`, since the residues `1, θ̄, …, θ̄^{r−1}`
    are a basis.
  - It is local with maximal ideal `(p)`, and `IsAdicComplete` holds coordinatewise.
  - This is `O2.lean`'s 262 lines, generalized from 2 coordinates to `r`.
- **Centres and branches (400–800 lines).**
  - Each `Q̄ = (ξ, η) ∈ C̄(𝓀[𝕂])` lifts to `c ∈ 𝒪_r` with `rd c = ξ`.
  - Off Weierstrass points, the branch `Y ∈ 𝒪_r⟦t⟧` comes by Hensel (`2` a unit).
  - At Weierstrass points, `y` is the parameter (`PkgW.lean`'s method).
  - The conjugate-`ȳ` case is subsumed by taking `r` the degree of `F_p(ξ, η)`. K1b's `𝒪₂` stays,
    for T8.
- **Per-disc F7 (600–1,200 lines).**
  - Weierstrass factorization of `(a + b·Y)(c + t)` over `𝒪_r` gives a distinguished `Z` with
    `deg Z = ord_t` of the reduction.
  - The roots of `Z` are the points of the divisor in the disc. This generalizes K5's
    `DistRoots`/`EvAt` from `ℤ_p`/`𝒪₂` to `𝒪_r`.
- **No Galois-orbit aggregation.** F8 works over `k = 𝓀[𝕂]` (the residue field of `ℚ̄_p`,
  algebraically closed), and every point of `C̄(k)` gets its own disc.
- **Total for F7 in general: 1,500–2,900 lines.** This replaces "F7 at rational discs only"; it is
  not added to it.

**Recommendation: (a).**
- It keeps T19–T21 and K13 as signed off, so no statement changes.
- It is the only option of the two whose proof closes the circle at `X`'s discs.
- It needs no Galois closure.
- It also covers genus `≥ 4` centres on the specialization side. That is a first step towards the
  `hcen` amendment's Option B; T1/T6 beyond `ℚ_p` would still be needed for T8 there.

### The other findings, folded in

| finding | resolution in the plan |
|---|---|
| **M-1** | **No new descent lemma.** `Descent.lean`'s `cnsmul_fn` (ADR 0023, merged) already gives an explicit `Fn` `(a + b·y)/den` over `ℚ(√d)`, `(cnsmulFn g PQ D m).2`, with `HasDivG` of `m·mpDiv D − mpDiv X` in **every** realization, and `cnsmulFn_fst` identifies `X` with `XK`. The review missed it. **Normalize first (re-review M-1, option (i)):** `cnsmulFn`'s raw numerator also vanishes at Cantor's intermediate pairs (closed points of degree up to 8 in genus 3), so F7 is not applied to it. Instead `ψ := χ·u_X = A + B·y`: `div ψ = m·D + ιX − (…)·∞` has no finite poles, so `ψ = A + B·y` with `A, B ∈ 𝕂[x]` (`Rep.lean`'s `exists_AB`), and by `decomp_unique` `A = a·u_X/den`, `B = b·u_X/den`, over `ℚ(√d)`. Its zeros are `m·D + ιX` only: `D`'s discs (degree `≤ 3`) and `X`'s (degree `≤ 6`), so **`r ≤ 6`**. Elsewhere `ord ψ̄ = 0` Galois-free (the Gauss-normalized `N(ψ) = c·u_D^{2m}·u_X²` reduces with roots only at `D̄`'s and `X̄_fin`'s `x̄`, and both branch orders of `Ā + B̄·y` are `≥ 0`). The **bridge** is then exactly T8's `divisor_factsT8` shape (F1–F3 for `A + B·y` with a known divisor), generalized from `N·X` to `m·D + ιX` (300–600, plus 100–200 for the normalization). F7's right-hand side is stated as these counts |
| **M-2** | Added. **F1′** is multiplicativity of F1's orders (at Weierstrass points through the parameter map `y ↦ t`, `x − r ↦ t²/h`, `p` odd). **F3′** is integrality: no finite poles ⇒ `A + B·y`, the `F̄_p` version of `Rep.lean`'s `exists_AB`. Both are Mumford-level |
| **M-3** | F9 is restated as **producer correctness**: `multAt` returns the multiplicity; `henselSqrt` satisfies `pembOK`; `finPart`'s and the traces' readings are resolved for `k` large; `freeRes` is not a root of `u`; and the **reverse trace identity** (pattern ⇒ `T̄ᵢ = 0`) is assembled from `pattern_core`'s per-term lemmas (600–1,200) |
| **L-1** | T20 uses `M = d·(N/d)²·k² − 1` with `k = 2` (`M = 4d(N/d)² − 1`, so `M ≥ 3` or `M ≤ −5`; re-review L-3), with `d ∣ N` (`canonRes`: `d` a squarefree integer). Any prime `q ∣ M` has `q ∉ S`, `q ∤ d`, and `d` a square mod `q`. Good reduction comes from `checkRes`'s Bézout pair `(s, t)` for `gcd(P, P′)`. No Dirichlet, no Chebotarev |
| **L-2** | Added: `redMP` of an integral valid pair is valid over `F_p`, and its divisor is the specialization (part of the F8 bridge); **F4 at the divisor level** (effective, degree `≤ g`, no `Q + ιQ` or `2W`, `∼ 0` ⇒ `0`); **Remark 1.3** as a lemma (multiplicities `≥ 2`, Frobenius-equal, `2r ≤ g ≤ 3` ⇒ `r = 1`); **base change**: Cantor (`xgcd`, `/`, `%`, `monicize`) commutes with `ZMod p → k`, where `k = 𝓀[𝕂]`, so that F7's `rd` and F1–F6 use the same field; **`k` is algebraically closed** (re-review L-1; not on the pin): lift a monic polynomial over `k` to `𝒪_𝕂`, its roots in `𝕂` are integral and reduce to roots over `k` (in F2's row) |
| **L-3** | **S12** is clarified: quotients `(A + B·y)/n(x)` are inside the allowed language. **S13** is added (below) |

### The revised K6 row and stop triggers

| part | content | lines (my guess) |
|---|---|---|
| F1, F1′ | orders through the norm; multiplicativity | 400–800 |
| F2–F4, F3′ | degree zero, `L(d∞)`, integrality, F4 at the divisor level; `𝓀[𝕂]` algebraically closed (re-review L-1, +50–150) | 500–1,050 |
| F5 | Cantor over `k` (V2/V3's algebra reused, the orders redone with F1) | 600–1,200 |
| F6 | the order (`firstZero`, pigeonhole), base change `ZMod p → k` | 250–500 |
| F7 | `𝒪_r`, centres and branches, per-disc Weierstrass counts | 1,500–2,900 |
| F8 | `cnsmul_fn`'s function normalized to `ψ = χ·u_X = A + B·y` (re-review M-1, +100–200), the bridge, `redMP` validity, Remark 1.3, the pattern | 600–1,300 |
| F9 | producer correctness, the reverse trace identity | 600–1,200 |
| T19–T21 | assembly; T20 with L-1's integer | 300–600 |
| **total** | | **4,750–9,550** |

**Cap: 24 working days.** That is the plan's other rows' planning rate of about 400 lines a day,
applied to the upper estimate (9,550 lines; re-review L-3: v1's 22 days undercounted 9,200 / 400).
The `iQ2` spike (scratch, `~/scratch/adr27/f7spike/REPORT.md`) suggests F7 at 1,300–2,200 lines,
below its row; the row is kept until the build confirms it. For comparison, K1–K5 together added 14,214 lines (insertions) under
`Risch/JacK/` on 2026-11-14 (`git log --numstat`), well above that rate. S1 (1.5 × cap) applies.

**Stop triggers, revised:**
- S12 stays, with the clarification above.
- **S13 (K6; review L-3, as revised after the re-review):** F7 needs residue discs beyond the
  unramified `𝒪_r` model with `r ≤ 6`: for example a point of `C̄` that carries a zero or pole of
  the normalized `ψ` and whose residue field has degree `> 6`. Stop and report before building
  them. (Ramified centres do not arise: centres are lifts of `F̄_p`-points; zeros in a disc may be
  ramified, but they are roots of the distinguished `Z ∈ 𝒪_r[t]`.)
- S7 stays as the cost fallback: ship K0–K5 without T19–T21.

**Order inside K6:**
1. F7 first: the model and the per-disc lemma, the least certain part, continuing from the `iQ2`
   spike at `p = 3` (degree-2 points of `D`, degree-3 points of the residual).
2. Then F1–F6 and F8–F9.
3. Then T19–T21.
4. Merge at the milestone (T21).

### K6 build (2026-11-15)

T19 (`stepK_complete`), T20 (`exists_eligible`) and T21 (`rischK_total`) are proved with the
signed-off statements, checked verbatim by `Test/Adr27Statements.lean` (five new negative controls
in `scripts/test_adr27_statements.py`); `#print axioms` on each: `propext`, `Classical.choice`,
`Quot.sound`. About 6,350 lines in `Risch/JacK/` (Unram*, Mum*, F8*, CantorMap, TraceComplete,
Precision, FinPartComplete, Producer, Remark13, HenselSqrt, KcheckComplete, CompleteK, EligibleK),
inside the plan's 4,750–9,550 estimate and its 24-day cap. No stop trigger fired.

Where the build departs from the plan's wording (no statement or signed-off definition changed):

- **Rational residue data at non-split primes.** `Eligible` admits rational data at any odd prime,
  where `ℚ(√d)` need not embed in `ℚ_p`, so the char-0 function `ψ` over `ℚ(√d)` need not have
  `ℤ_p`-coefficients. The build proves that Cantor's algorithm commutes with field embeddings
  (`CantorMap.lean`, about 200 lines) and runs the char-0 argument over `ℚ` (`pattern_rat`).
- **Gauss's lemma** is not used: the reduced function is `h̄·(Ā + B̄·y)` from the `gcd` split
  (`exists_spec_fn`).
- **F6's termination** (`ordMod` finds `m ≤ ordFuelK`) is a pigeonhole on reduced pairs plus F4
  (`MumOrder.lean`), not a separate counting argument.
- **Remark 1.3** is proved as: every centre carries at least two integral roots of `u`, so in genus
  `≤ 3` there is one centre, and `ū_fin = (x − ξ)^n` over `F_p` with `n < p` makes `ξ` rational.

## Open questions for the lead

None open. v1's four questions were answered by the lead on 2026-11-14 (see "The lead's answers
to v1's open questions", above).

## Follow-ups (recorded, not in this ADR)

- **Torsion answers: call ADR 0013/0015's checkers** with the cited `m` (`torsionK m`), and
  likewise ADR 0023's `torsion n`. This is **the follow-up that completes integration end to end**
  (lead, 2026-11-14, answer 2).
- **Genus `≥ 4`:** unramified extensions in `x` for non-rational centres. `kcheck`'s soundness
  already holds there (v1.1); the criterion refuses such centres today. **Option B of the 2026-11-14
  amendment:** drop T8's `hcen` by extending its proof to `x`-centres in `F_{p^r}`.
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
- **v2 (the review):**
  - the draft and tests re-compiled: 0 errors, 23 `sorry`, 107 guards;
  - `python3 scripts/mutate_common.py ~/scratch/adr27/mutants.json` → `mutate.v2.out` (item 8);
  - the failure-site check, re-run;
  - the review note's provenance: `python3 ~/scratch/adr27/prov27.py <reviewer transcript>` (in
    `notes/reviews/2026-11-14-adr27.md`);
  - `gp -q gp/pg.gp` (the T19 `p > g` control: `P3` at `p = 3`, `m = 20`, in the kernel).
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
# ADR 0027 draft v2: the complete torsion test for genus 2–3 (Theorem K; one prime decides)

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
  /-- no prime `p ≤ maxP` gave a certificate (computational meaning: T18 `rischK_src` gives
  `searchK = none`, and T17 `searchK_none_iff` characterizes it) -/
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
`Σ m i + t ≤ g` and `g ≥ 1` (v2, review H-1: false at `g = 0`), every prescription of the first `m i` Taylor coefficients at each `c i` and of the
coefficients of `x^{g−1}, …, x^{g−t}` is met by some `h` of degree `< g`. -/
theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (hg : 1 ≤ g) (c : Fin r → k)
    (hc : Function.Injective c) (m : Fin r → ℕ) (hsum : ∑ i, m i + t ≤ g) (a : (i : Fin r) → Fin (m i) → k)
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
`1 ≤ deg ≤ g` with the disc pattern over `ℚ̄_p` through `σ`, and every integral root of `u` in the
disc of a point of `ℤ_p` (`hcen`; amendment of 2026-11-14, found during the build): no positive
multiple of `X` is principal, in a realization over `ℚ̄_p`. -/
theorem kernel_K (hp2 : p ≠ 2) {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (hgood : GoodRed p inp.P)
    {L : Type} [Field L] [Differential L] [Algebra (PadicAlgCl p) L]
    (R : HypRealization inp (PadicAlgCl p) L) (σ : QF res.d →+* PadicAlgCl p)
    (X : MP (QF res.d)) (hX : X.Valid (polyQF res.d inp.P)) (hdeg : X.u.natDegree ≤ genus inp.P)
    (hX0 : 1 ≤ X.u.natDegree)
    (hσ : ratMP X = true ∨ ∃ r : ℚ_[p], σ (QF.ω res.d) = (r : PadicAlgCl p))
    (hK1 : K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v))
    (hcen : ∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - (c : PadicAlgCl p)‖ < 1)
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

/-- **T22 (non-vacuity of T8's hypotheses; as ADR 0023's V21).** At `p = 3` there are an input with
checked residue witnesses and good reduction, a realization over `ℚ̄_3`, an embedding and a valid
reduced `X` with `1 ≤ deg X ≤ g` and the disc pattern (v2, review L-1: e.g. `X = 29·D` on
`y² = x⁵ − x + 1`, of degree 2): every hypothesis of `kernel_K` except principality is
satisfiable. -/
theorem kernel_K_nonvacuous :
    ∃ (inp : HypInput) (res : TorCert) (hres : checkRes inp res = true)
      (_ : Fact (¬ IsSquare res.d)) (L : Type) (_ : Field L) (_ : Differential L)
      (_ : Algebra (PadicAlgCl 3) L) (R : HypRealization inp (PadicAlgCl 3) L)
      (σ : QF res.d →+* PadicAlgCl 3) (X : MP (QF res.d)),
      GoodRed 3 inp.P ∧ X.Valid (polyQF res.d inp.P) ∧ X.u.natDegree ≤ genus inp.P ∧
      1 ≤ X.u.natDegree ∧ (ratMP X = true ∨ ∃ r : ℚ_[3], σ (QF.ω res.d) = (r : PadicAlgCl 3)) ∧
      K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v) ∧
      (∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[3], ‖α - (c : PadicAlgCl 3)‖ < 1) := by
  sorry

/-- **T23 (T7 is not vacuous; the honest control).** Some `kcheck` call passes, together with an
embedding that agrees with `e` (v2, review L-1: `∃ σ, EmbAgrees`; the four Appendix B kernel elements
are instances). -/
theorem kcheck_nonvacuous :
    ∃ (P : Lvl 0) (d : ℚ) (_ : Fact (¬ IsSquare d)) (e : PEmb) (_ : Fact (Nat.Prime e.p))
      (X : MP (QF d)) (w : KWit), kcheck P e X w = true ∧
        ∃ σ : QF d →+* PadicAlgCl e.p, EmbAgrees σ e (ratMP X) := by
  sorry

end Statements

end Risch.JacK
```

## Appendix B: the tests (`~/scratch/adr27/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0027 draft v2, Appendix B: the tests (compiled appended to Appendix A) -/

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

/-! ## The ADR 0027 review's forgeries and controls (v2, review M-1 and M-2; permanent tests)

Verbatim from the reviewer's `~/scratch/review-adr27/lean/Forge27.lean`, except its first item, the
T5 counterexample at `g = 0`. That item cannot be stated against v2's T5 (`hg : 1 ≤ g`); it is
recorded in the statement-level controls. -/

namespace Review

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac Risch.JacK Risch.JacK.Tests CompPoly

/-! ## M2 (`u` monic): reachable. `X = (2(x + 1), 2)` on `PPair` at `p = 7`: the point `(−1, 2)`
(centre 6, `P̄(6) = 4 ≠ 0`), `u` scaled by the unit 2. `CPolynomial`'s `%` by a non-monic `u` is
the field remainder scaled by `lc(u)⁻¹` (`Raw.mod`), so the Bézout check asks `x³q ≡ 2 (mod x + 1)`;
`q = −2 − u = −2x − 4` meets it, and the shift by `u` makes `tr` (which reads `u` as monic) exactly `0`. -/

def XM2 : MP Q2 := ⟨CPolynomial.C (2 : Q2) * (CPolynomial.X + 1), CPolynomial.C (2 : Q2)⟩
def wM2 : KWit := { Tests.wP with cen := [(6, 1)], q := [(-4, 0), (-2, 0)] }
-- every conjunct of kcheck but `u` monic holds:
#guard (polyQF (-2) PPair - XM2.v * XM2.v) % XM2.u == 0
#guard (((CPolynomial.X - CPolynomial.C ((0 : ℚ) : Q2)) ^ 3 * qPoly (-2) wM2.q) % XM2.u) == 1
#guard tr XM2.u (XM2.v * qPoly (-2) wM2.q) == 0
instance : Fact (Nat.Prime (eR 7).p) := ⟨by decide⟩
#guard finPart (eR 7) XM2.u == some (1, CPolynomial.X - CPolynomial.C (6 : ZMod 7))
-- the original refuses (only because `u` is not monic)
#guard !kcw PPair 7 XM2 wM2

/-! ## M5 (`u ∣ P − v²`): reachable. `u = (x + 1)(x − 1/7)` (one finite root at centre 6, one root in
the disc at `∞`), `v` the line through `(−1, 2)` and `(1/7, 2/343)`: the `∞`-root's term cancels the
finite one, so the trace is exactly `0`. Not on the curve at `1/7`. -/

def uM5 : Poly Q2 := (CPolynomial.X + 1) * (CPolynomial.X - CPolynomial.C ((1/7 : ℚ) : Q2))
-- v = a + b x with v(−1) = 2, v(1/7) = 2/343: b = (2/343 − 2)/(1/7 + 1), a = 2 + b
def bM5 : ℚ := (2/343 - 2) / (1/7 + 1)
def XM5 : MP Q2 := ⟨uM5, CPolynomial.C (((2 + bM5 : ℚ)) : Q2) + CPolynomial.C ((bM5 : ℚ) : Q2) * CPolynomial.X⟩
def wM5 : KWit := kw PPair 7 XM5
#guard wM5.cen == [(6, 1)]
#guard (polyQF (-2) PPair - XM5.v * XM5.v) % XM5.u != 0
#guard tr XM5.u (XM5.v * qPoly (-2) wM5.q) == 0
#guard !kc PPair 7 XM5

/-! ## M22 (`redEmb`'s precision): reachable. The point `(−3, 5√−2)` on `PPair` (`P(−3) = −50`),
at `p = 7` with `k = 0`, `sk = 0`: `|σ(√−2) − 0| = 1 ≤ 7⁰` for both `σ` (EmbAgrees holds). The trace
`T = 5√−2 · (−3)^{−3}` has `v₇(T.im) = 0`, so its reduction is unreadable at `k = 0`; without the
precision conjunct `embQ T = 0` reads as `0`. -/

def XM22 : MP Q2 := ⟨CPolynomial.X + 3, CPolynomial.C (⟨0, 5⟩ : Q2)⟩
def eM22 : PEmb := ⟨7, 0, 0, 0⟩
instance : Fact (Nat.Prime eM22.p) := ⟨by decide⟩
def wM22 : KWit := kprod PPair eM22 XM22
#guard (polyQF (-2) PPair - XM22.v * XM22.v) % XM22.u == 0 && XM22.u.natDegree == 1
#guard wM22.cen == [(4, 1)] && !ratMP XM22
#guard !kcheck PPair eM22 XM22 wM22

/-! ## M29 (`pembOK`: `p ∤ d`): reachable at the checker. A forged certificate for `iIrr` at its
ramified prime 29 (`s = sk = 0`, `k = 1`, `m = 1`). The run never gets there (`sqrtsFor 29 = []`, and
`D`'s `v` is not `29`-integral), but `checkK` takes any certificate: `X = D = 2(Q − ∞)` with `Q`
reducing to the Weierstrass point `(−2, 0)`, so `D̄ = 0`, and every check but `p ∤ d` passes. -/

instance : Fact (Nat.Prime 29) := ⟨by decide⟩
#guard sqrtsFor 29 iIrr rIrr == [] && (redMP 29 0 (resDiv iIrr.P rIrr)).isNone
def eR29 : PEmb := ⟨29, 0, 1, 0⟩
instance : Fact (Nat.Prime eR29.p) := ⟨by decide⟩
instance : Fact (¬ IsSquare (⟨rIrr, eR29, 1, ⟨[], [], [], []⟩⟩ : KCert).res.d) :=
  QF.fact_not_isSquare (by decide)
def cR29 : KCert := ⟨rIrr, eR29, 1, kprod iIrr.P eR29 (XK iIrr ⟨rIrr, eR29, 1, ⟨[], [], [], []⟩⟩)⟩
instance : Fact (¬ IsSquare cR29.res.d) := QF.fact_not_isSquare (by decide)
#guard cR29.w.cen == [(27, 2)]
#guard kcheck iIrr.P eR29 (XK iIrr cR29) cR29.w
#guard !checkK iIrr cR29

/-! ## A T7 control for `deg u ≤ g` (forgery 1 satisfies the pattern, so it controls T8/T9, not T7).
`P = 1 + x(x − 3)(x − 6)(x² + 1)` (genus 2, good at 3), `X = (x(x − 3)(x − 6), 1)`: three points on
one branch over `x̄ = 0`, so not in the pattern; `σ = 3 ≡ 0 (mod 3)`, so the trace reads `0`. Only
`deg u ≤ g` refuses it (mutant M3 accepts it: a T7 counterexample). -/

def P2c : Lvl 0 := X ^ 5 - 9 * X ^ 4 + 19 * X ^ 3 - 9 * X ^ 2 + 18 * X + 1
def X2c : MP Q2 := ⟨ofList ([0, 18, -9, 1].map fun q : ℚ => (q : Q2)), 1⟩
#guard genus P2c == 2 && (polyQF (-2) P2c - X2c.v * X2c.v) % X2c.u == 0
#guard (kw P2c 3 X2c).cen == [(0, 3)]
#guard tr X2c.u (X2c.v * qPoly (-2) (kw P2c 3 X2c).q) != 0
#guard (haveI : Fact (Nat.Prime (eR 3).p) := ⟨by decide⟩;
  redEmb (eR 3) (tr X2c.u (X2c.v * qPoly (-2) (kw P2c 3 X2c).q))) == some 0
#guard !kc P2c 3 X2c

/-! ## A genus-2 control for T8's `p ≠ 2` (the ADR cites a genus-1 example): on `iT`'s curve
`y² = x⁵ + 1` (`checkRes iT resT` passes), `X = (0, 1) − ∞` is valid, rational, of degree 1, and
`5X = div(y − 1)`. At `p = 2` the Lean `GoodRed` holds (`x⁵ + 1` is integral, monic, of odd degree, and
squarefree mod 2: `(x + 1)(x⁴ + x³ + x² + x + 1)`), and the pattern holds: `ȳ = −ȳ` in
characteristic 2, so both branch counts are 1. -/

#guard (mulQ (X ^ 5 + 1) (pt 0 1) 5).u == 1
#guard validRed (polyQF (-2) (X ^ 5 + 1)) (pt 0 1) && ratMP (pt 0 1)
#guard (haveI : Fact (Nat.Prime 2) := ⟨by decide⟩;
  (bezout1 (pbarPoly 2 (X ^ 5 + 1)) (CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)))).1 *
    pbarPoly 2 (X ^ 5 + 1) +
  (bezout1 (pbarPoly 2 (X ^ 5 + 1)) (CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)))).2 *
    CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)) == 1)

/-! ## A control for T19's `p > g` (v2, review M-2): a genuine kernel element at `p = 3` in genus 3
(`P3`, `m = 20`, `X = 20·D`: one point at `∞` and a Weierstrass pair; spike classifier) is refused by
`g < p`, so T19 needs `p > g` in `Eligible`. -/

#guard ordMod 3 3 (pbarPoly 3 P3) ⟨CPolynomial.X, 1⟩ (ordFuelK 3 3) == some 20
#guard validRed (polyQF (-2) P3) (mulQ P3 (pt 0 1) 20) && (mulQ P3 (pt 0 1) 20).u.natDegree == 3
#guard !kc P3 3 (mulQ P3 (pt 0 1) 20)

end Review

end Risch.JacK.Tests
```

## Mutation spec re-targeted at the library (2026-11-19)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0027-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr27/Draft.lean`, whose `import
Risch` redeclared it).

- **Draft:** 62 modules of `Risch/JacK/`, in dependency order. They are `Risch/JacK/Defs.lean`,
  where every mutant's pattern is, plus each module that is downstream of Defs and imported, directly
  or transitively, by `Risch.JacK.KcheckPattern` or `Risch.JacK.DivFactsT9`. Those two modules
  declare the statements that M8, M9 and M23 are `required` by (`kcheck_pattern`, `divisor_factsK`).
  Rule 7 needs those statements declared in the draft: with Defs alone as the draft, the spec is a
  rule-7 spec error (exit 2 before any compile).
- **Tests:** `Test/JacK.lean` (Appendix B against the library), with its `import Risch` narrowed
  to `import Risch.JacK.Defs`; the 62 modules are draft files, so a test may not import them
  (rule 10's chain check).
  - **Equivalence check:** before and after, the same messages and the same 75 constants with the
    same hashes. Peak memory went from 4477 MB to 3620 MB.
  - **Negative control:** the same check with the test's `Fact (Nat.Prime 19)` instance changed
    to 17 reports the two versions not equivalent.
- **Per-file sections (rule 10, merged d484b960):** this spec found the bug they fix. Before the
  fix the concatenated BASE had 101 errors, because a top-level `open` in one module leaked into
  the modules after it. Each draft file's body now sits in its own `section … end`, and the scopes
  the file leaves open are closed first.
- **Rule 12** sorries 398 library proofs in the executable phase. It keeps 9 equation-style proofs
  and lists them.
- **Result:** this run used main's harness after d484b960, at nice 19, in 28 min. It matches the
  table recorded at sign-off (v2, 43 mutants) mutant for mutant: 31 caught, 9 equivalent, 3
  required, exit 0, with no unexplained survivors, timeouts, or stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0027-mutants.json --strict-listings
proofs sorried (rule 12): 398; kept: ['mapM_some_mem (equations)', 'mapM_some_getD (equations)', 'mapM_some_length (equations)', 'foldl_min_le (equations)', 'foldl_min_mem (equations)', 'foldl_max_ge (equations)', 'foldl_max_mem (equations)', 'foldl_mul_eq (equations)', 'list_prod_range_getD (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (27.8 s)
M1 validRed: deg f odd: 1 #guard failures, 0 other errors -> caught
M2 validRed: u monic: 1 #guard failures, 0 other errors -> caught
M3 validRed: deg u <= g (H-1): 3 #guard failures, 0 other errors -> caught
M4 validRed: deg v < deg u: 1 #guard failures, 0 other errors -> caught
M5 validRed: u | f - v^2: 1 #guard failures, 0 other errors -> caught
M6 kcheck: deg u >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: X.u = 1 makes every polynomial % 1 = 0 ≠ 1, so the Bézout conjunct (kept) refuses X = 0)
M7 kcheck: g < p: 2 #guard failures, 0 other errors -> caught
M8 kcheck: P p-integral: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern, divisor_factsK: P p-integral: in a finite disc y = v(α) must reduce to ±ȳ_c (T7; with a non-integral P, v(α) ≢ ±y_c is possible inside a disc), and T8's GoodRed in T9's proof)
M9 kcheck: lc(P) a unit: 0 #guard failures, 0 other errors -> survives (required by divisor_factsK: lc(P) a unit: T8's GoodRed (good reduction) in T9's proof. Not needed by T7 (review M-1: with p ∣ lc the ∞-roots still satisfy |v(α)| ≤ |α|^{g+½}))
M10 kcheck: P-bar squarefree: 1 #guard failures, 0 other errors -> caught
M11 kcheck: multiplicities >= 1: 1 #guard failures, 0 other errors -> caught
M12 kcheck: centres distinct mod p: 1 #guard failures, 0 other errors -> caught
M13 kcheck: product of centres = u_fin-bar: 1 #guard failures, 0 other errors -> caught
M14 kcheck: d_fin = sum of multiplicities: 0 #guard failures, 0 other errors -> survives (equivalent: ū_fin = monicize(red) has degree exactly d_fin (its coefficient at d_fin has valuation v_min, a unit after scaling), and the product conjunct (kept) makes Σ nᵢ = deg ū_fin)
M15 kcheck: Weierstrass multiplicities even: 2 #guard failures, 0 other errors -> caught
M16 kcheck: Bezout witness q: 2 #guard failures, 0 other errors -> caught
M17 kcheck: branch balance (trace): 9 #guard failures, 0 other errors -> caught
M18 kcheck: trace check at W centres too: 0 #guard failures, 0 other errors -> survives (equivalent: harmless for soundness, not equivalent (review M-1): the mutant is stricter, adding the trace check at Weierstrass centres, where T̄ᵢ = 0 for every honest X (Prop. 5.1(d), ȳ = 0); at low precision that trace may be unreadable, so the mutant can refuse honest inputs the original accepts. No test distinguishes them at the producer's precision)
M19 kcheck: exact-zero shortcut removed: 0 #guard failures, 0 other errors -> survives (equivalent: T = 0 gives redEmb e 0 = some 0 (embQ 0 = 0 is p-integral, im = 0), so the shortcut changes nothing)
M20 kcheck: M one smaller: 12 #guard failures, 0 other errors -> caught
M21 redEmb: p-integral image: 0 #guard failures, 0 other errors -> survives (equivalent: equivalent within T7's hypothesis (review M-1): for an agreeing e, Prop. 5.1(d) makes T p-integral whenever the other checks pass, and finPart's reductions are of p^{−v_min}·uⱼ, integral by the choice of v_min. A kcheck call with a non-agreeing e (large k, v(T.im) < 0) distinguishes the mutant; harmless for soundness, since T7 assumes agreement)
M22 redEmb: precision: 1 #guard failures, 0 other errors -> caught
M23 resolved: precision: 0 #guard failures, 0 other errors -> survives (required by kcheck_pattern: EmbAgrees: v_𝔭(z) is read through embQ only when the error |b|·p^{−k} is below |embQ e z|. Reachability (review M-1): a misread changes finPart only through a coefficient above the misread j0 whose true valuation is ≤ v_min < 0, since every other misread is caught by redEmb's precision; a bounded search (j·D for iIrr's D, j < 40, p ∈ {3, 5, 7}, k = 0) found no input where the original and the mutant differ)
M24 finPart: d_fin the smallest minimizer: 19 #guard failures, 0 other errors -> caught
M25 pembOK: p prime: 0 #guard failures, 0 other errors -> survives (equivalent: checkKPrime dispatches on `if hp : Nat.Prime c.e.p` first (else false), so pembOK's primality conjunct is never decisive (ADR 0023's M30/M34 pattern))
M26 pembOK: p odd: 0 #guard failures, 0 other errors -> survives (equivalent: kcheck requires g < p with g = (deg P − 1)/2 ≥ 2 (checkRes: deg P odd and ≥ 5), so p ≥ 3)
M27 pembOK: k >= 1: 1 #guard failures, 0 other errors -> caught
M28 pembOK: d p-integral: 0 #guard failures, 0 other errors -> survives (equivalent: checkRes's canonRes makes d an integer, so pInt p d always holds (ADR 0023's M3))
M29 pembOK: p does not divide d: 1 #guard failures, 0 other errors -> caught
M30 pembOK: sk = s mod p: 2 #guard failures, 0 other errors -> caught
M31 pembOK: p^k | sk^2 - d: 1 #guard failures, 0 other errors -> caught
M32 pembOK: rational data skip the split test: 2 #guard failures, 0 other errors -> caught
M33 checkKPrime: m >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: m = 0 gives XK = MP.zero, which kcheck's Bézout conjunct refuses (as M6))
M34 checkKPrime: no pembOK: 5 #guard failures, 0 other errors -> caught
M35 checkK: checkRes: 1 #guard failures, 1 other errors -> caught
M37 checkKTor: checkRes: 1 #guard failures, 0 other errors -> caught
M38 checkKTor: m >= 1: 1 #guard failures, 0 other errors -> caught
M39 checkKTor: X = 0: 5 #guard failures, 0 other errors -> caught
M40 rischK: no torsion branch: 1 #guard failures, 0 other errors -> caught
M41 rischK: no scope test: 1 #guard failures, 0 other errors -> caught
M42 rischK: kernel test on every jac refusal: 5 #guard failures, 0 other errors -> caught
M43 stepK: torsion branch skipped: 1 #guard failures, 0 other errors -> caught
M44 searchK: primes in decreasing order: 2 #guard failures, 0 other errors -> caught
summary: 31 caught, 9 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
