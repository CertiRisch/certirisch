# ADR 0035: GI5a, integration with rational residues on general curves

Status: **signed off by the lead, as draft v4 (2026-11-16).** v1 (`011ba05b`) was
reviewed (`notes/reviews/2026-11-16-adr35.md`); v2 (`f65856f5`) resolved that review as the lead
decided (§"Changes in v2") and had a targeted re-review (`notes/reviews/2026-11-16-adr35-rereview.md`).
**GI5-D3 (v2's reshaped run) is signed off** (the lead, 2026-11-16). v3 resolves the re-review as the
lead decided (§"Changes in v3"); v3 (`b8a83626`) had a brief check of GI5-S7 and GI5-S7b
(`notes/reviews/2026-11-16-adr35-briefcheck.md`), and v4 resolves it as the lead decided (§"Changes
in v4"). The lead's brief for v4 signs the ADR off if the only statement change is (ii″) → (ii″e),
which is so (§"Changes in v4"). Lean draft: Appendix A
(`~/scratch/adr35/Draft.lean`, verbatim; definitions complete, statements `sorry`). Tests: Appendix B (`Tests.lean`, `Ctl35.lean`, verbatim; data from
`~/scratch/adr35/py/prod35.py`). Mutation spec: `notes/decisions/0035-mutants.json`.
Session: the general-curves session (ADRs 0025, 0029, 0032); branch `adr35-gi5a`
(`~/scratch/wt-adr35`); from the spike `~/scratch/spike-gi5/REPORT.md`.

## The lead's instruction (2026-11-16)

> Draft GI5a as a new ADR (reserve the next free number in RESERVED.md first, rule 14b): rational
> residues read off G2's place witnesses, each log term certified by an exhibited principal multiple
> via ADR 0029's checkPrin, the residue-free remainder through GI1–GI4, and the PCert producer.
> notElementary only where the whole log part is exhibited and the remainder fails GI4; other
> residue cases refused until G5, characterized. Keep answers in the shape ADR 0034 settled (checked
> both sides, F3-style meaning, non-vacuity statement), so S3 can re-present it as an instance.
> Constructed corpus on the Picard curve and x⁴ + y⁴ = 1. Full checklist (items 11–13); stop for my
> review brief. GI5b waits for the generic integrator's constants stage.

## The lead's answers to draft v1's questions (2026-11-16)

> Answers: Q1 move the residue identity and checkPrin's order checks out of the trusted run into a
> separate characterization check (S5–S7, S9 proved at a later milestone; soundness needs only
> u ≠ 0 and GI1–GI4 on the remainder); Q2 hb acceptable, F-1 recorded; Q3 the place index is
> enough. Add a docs-only erratum to ADR 0032 for the x²/y control (residues ∓1, not ±1/3).
> Record these; the review is starting.

Recorded during the review: Q2 (`hb` kept, F-1) and Q3 (the index only) stand. **Q1 is replaced** by
the review's H-2 shape (the lead's v2 brief, below). The erratum is merged (ADR 0032 Erratum E1,
`b3061478`).

## The lead's brief for v2 (2026-11-16)

> ADR 0035 review: copy ~/scratch/review-adr35/REPORT.md verbatim into notes/reviews/ with the
> provenance check. My Q1 decision is replaced by the reviewer's H-2 shape. Then v2:
> - H-2: answers gate only on checkInv and the remainder's run; the characterization check charLog
>   (readRes values, the residue identity, checkPrin's orders) is consulted only after a refusal:
>   charLog = false gives logPartUnproved D, true gives remainder r; readRes stays in the run.
>   Re-sign-off of GI5-D3 as a provenance body.
> - H-1: restate GI5-S7 semantically (D equals N times g's residues at every listed place, residues
>   zero elsewhere, so all residues are rational), +200–400 lines; R1 becomes required by S7; the
>   failure-site row cites it; Pess written over wdivFun; the reviewer's R5-without-supported
>   certificate as a permanent control.
> - M-1: correct the estimate (GI5-S1 is needed either way).
> - M-2: add S5 clauses for refused (.remainder r) and integral; the corollary Holds (.integral …) →
>   HasElementaryIntegralAnyConstants.
> - L-1 (drop hb for integral pairs; narrow it to the fields used), L-2 (correct R5's argument;
>   #guard supported S_pic5 0 == false), L-3 (a negative control for pcert's comparison; reproduce
>   every test certificate or say which aren't), L-4, L-5 (MB); for GI5b, strengthen S6 to "at every
>   place through A's witness".
> Re-run the checklist; push; stop for a targeted re-review.

## Changes in v2 (the review of v1; the lead's brief)

| finding | change |
|---|---|
| **H-2** | **The run (GI5-D3, a provenance body: re-sign-off).** The answers gate only on `checkInv` (new, GI5-D2: `checkPrin`'s support, shapes and product `u·u⁻¹ = δδ'`, without the orders) and ADR 0032's run on the computed remainder. The characterization check `charLog` (v1's `checkLog`, renamed: `checkPrin` in full and the residue identity over `readRes`'s values) is consulted only after a refusal: an inverse fails (then `charLog` is false, since it contains `checkInv`), or the remainder's run refuses; `charLog = false` gives `logPartUnproved D`, `true` gives `remainder r`. `readRes` stays in the run (`residuesIrrational A` and `D` are computed from it). GI5-S2's hypothesis is now `checkInv` (the run's check). GI5-S5 is restated (below) |
| **H-1** | **GI5-S7 is semantic:** in every realization, with `N > 0`, (i) `D(A) = N·res_p(g dx)` at every place `p` through every listed `A`'s witness, (ii) `res_p(g dx) = 0` at every place through no listed witness, (iii) every residue is rational. New definitions `GReal.ThroughAt`, `GReal.Through` (GI5-D4). Mutant R1 is now required by GI5-S7 (ii) as well as caught (by R5). The failure-site row "a residue hidden off the listed fibres" cites `rischGC5_unproved`. `Pess` is written over `wdivFun` (`PessTorsion`, GI5-D5, compiles). The review's certificate is a permanent control (R5', `readResNS`: the mutated reading would cite `D = −3·∞`) |
| **M-1** | The estimate is corrected: GI5-S1 is needed either way (S6, S7); v1's Q1 premise ("keeping them costs the GI5-S1 proofs") was wrong. New total below |
| **M-2** | GI5-S5 is exhaustive: clauses for `refused (.remainder r)` and `integral c ts`. New corollary **GI5-S3b** `GResult5.Holds.elementary`: `Holds (.integral …) → HasElementaryIntegralAnyConstants L R.gVal` |
| **L-1** | GI5-S9 is split. **S9a** (`integral` pairs): no `hb`. **S9b** (`notElementary` pairs): `hb` narrowed to `(p₁ inp).base.s.inf.places = (p₂ inp).base.s.inf.places`, the only field `GReal.Fam` reads. Mixed pairs: GI5-S8 |
| **L-2** | R5's argument corrected (`p % 0 = 0` on this toolchain); `#guard supported S_pic5 0 == false` and `#guard (pX % 0) == 0` are permanent tests. **R5 is caught**, no longer listed as equivalent |
| **L-3** | `pcert.py`'s self-test reproduces **every** honest `PCert` of the tests (14: the 8 of v1 and C2's `x − 1`, C4's `x² − 2`, S1's `y − x³` on `y² = x⁶ + 2`, L5's `x²`, L6's `1`, PC1's `x` on `pic5c`), and has 5 negative controls for its comparison (one perturbed field each, reported as exactly that field). 86 checks, exit 0 |
| **L-4** | The counts are corrected: 24 `rischGC5` answers in `Tests.lean`: 16 `integral`, 4 `notElementary` (P3b, P4, F4 new; P8 ADR 0032's, kept), 2 `residuesIrrational`, 2 `logPartUnproved` |
| **L-5** | Memory is stated in MB (max RSS in kB from `/usr/bin/time -v`, divided by 1,024) |
| **Info (GI5b)** | **GI5-S6 is strengthened:** the run's value `v` at `A` (recomputable), `v` irrational mod `μ`, and at **every** place through `A`'s witness under the embedding `θ`, `res_p(g dx) = v(θ)`; then some residue is not in `ℚ` |

**Changed test expectations (rule 14).** One: **L9** (`Ctl35.lean`), `logPartUnproved [[0], [0], [0],
[4, 0, 0]] [-1]` (v1) → **`integral/1`** (v2). Why: L9 claims the wrong divisor `m` for `u = y − 1`;
`u`'s inverse checks and the remainder is `0`, so the answer is true, and `m` is now read only by
`charLog` (after a refusal). Not a flip between `integral` and `notElementary`. **L9b** (new) keeps
the orders' role: the same certificate with the remainder's witness dropped is `logPartUnproved`, its
twin with the right divisor `remainder hermiteRejected`. New controls: L12 (`log 0` beside an honest
log part: without `checkInv` the run would answer `integral` with a false meaning), R5' (the review's
H-1 certificate), the `checkInv` guards, `supported S_pic5 0 == false`. No other expectation changed.

**Statements changed in v2:** GI5-S2 (hypothesis `checkInv`), GI5-S5 (restated, exhaustive), GI5-S6
(strengthened), GI5-S7 (semantic), GI5-S9 (split into S9a, S9b); new GI5-S3b. **Definitions changed:**
GI5-D2 (`checkInv` new; `checkLog` renamed `charLog`, body unchanged), GI5-D3 (`rischGC5`'s routing),
GI5-D4 (`ThroughAt`, `Through` new), GI5-D5 (`PessTorsion`, new; for S3/G5).

## The lead's brief for v3 (2026-11-16)

> ADR 0035 re-review: copy ~/scratch/review-adr35v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check. GI5-D3 (the reshaped
> run) is signed off. Then v3:
> - H-1: restate GI5-S7 by the reviewer's option (a): (ii′) at every
>   place over no listed fibre and not over ∞ (NN (p.φ R.x), p.φ(π(x))
>   of order 0 for every listed finite π), p.res g = 0; (ii″) every place
>   over a listed fibre or over ∞ has, for some listed A, the valuation
>   of a place through A's witness; (iii) restricted to places through a
>   listed witness. Update the failure-site row, the statement-level
>   control row (R5' against (ii′)), and add the T1 note.
> - M-1: add GI5-S7b for remainder r (at every place through a listed
>   witness, p.res g = Σ aₜ·ord_p(uₜ); none off the listed fibres by
>   (ii′)), +100–200 lines; cite it in the failure-site row.
> - L-1: strip m from answers (return (a, pc)); L-2's text fixes.
> Re-run the checklist; push; stop for a brief check of S7 and S7b only.

## Changes in v3 (the re-review of v2; the lead's brief)

| finding | change |
|---|---|
| **H-1** | **GI5-S7 restated by option (a)** (v2's clause (ii) was false: a `DPlace` is an embedding, so a reparametrized copy `σ ∘ p.φ`, `σ : F(t) ↦ F(t²)`, of a place through a listed witness goes through no listed witness and has residue `2·res`). Now, with `N > 0`: (i) unchanged; **(ii′)** at every `p` with `NN (p.φ R.x)` and `(p.φ (R.vx π)).order = 0` for every listed finite `π` (over no listed fibre, not over `∞`), `res_p(g dx) = 0`; **(ii″)** every `p` with a pole of `x` or `0 < (p.φ (R.vx π)).order` for a listed `π` has, for some listed `A` and some `q` through `A`'s witness, the valuation of `q` up to a positive integer factor (`(p.φ z).order = k·(q.φ z).order` for every `z : L`, `k ≥ 1`); **(iii)** residues rational at places through a listed witness only. No clause asks for literal identity of embeddings except where it says `Through`. The failure-site row cites (ii′); the statement-level control row is R5' against (ii′); T1 note added (§Stages) |
| **M-1** | **New GI5-S7b** `rischGC5_remainder`: on `remainder r`, in every realization, every `uₜ ≠ 0`; at every place through a listed witness `res_p(g dx) = Σ aₜ·ord_p(uₜ)`; and (ii′) as in GI5-S7. So `g₁` has no residue at the witnessed places nor off the listed fibres: the log part is complete. Cited in the failure-site rows "a refusal reason steered by the producer" and (new) "a `remainder` refusal with an incomplete log part". Estimate +100–200 lines |
| **L-1** | **Answers carry `(a, pc)` only:** `GResult5.integral`/`notElementary` take `List (ℚ × PCert)`, built by the run with the new `LogTerm.out` (GI5-D2); `GReal.logPart`, `Holds`, S3b, S5, S8, S9a/b follow. The claimed divisor `m` is read only by `charLog`. Control L9′: L9's answer and its twin `CEf1`'s carry the same terms (guarded), though their `m`s differ (guarded); P2's answer carries `1/4` (guarded). Mutants O1, O2 |
| **L-2** | §Shape's "positives checked" (`checkInv`, not `checkPrin`) and "negatives checked" (the remainder's `checkNil`/`checkResInf` pass); checklist 3's `remainder r` row (L9b's log part is complete; the incomplete examples are P7, L8, L13, L13b); the estimate table (the M-1 correction paragraph moved below the table) |
| **Rule 9b** | The re-review's forgeries are permanent controls: **L13** (half of `log x` for P4, honest remainder Hermite witness, three nilpotency witnesses), **L13b** (the same with `m = 2·(x)`, so the residue identity holds), **L14** (P7 with an honest remainder Hermite witness: the same reason). All `logPartUnproved`, guarded. New statement-level control **FC1** for (ii″): the Picard fibre `x` without `p0w` fails `checkFibre` (guarded) |

**GI5-D3 after sign-off.** v3 changes the signed-off run in one place only, as L-1 directs: the
answers' term lists are `c5.logs.map LogTerm.out` instead of `c5.logs`. The routing, the checks and
the cited data are unchanged.

**Changed test expectations (rule 14):** none. **Statements changed in v3:** GI5-S7 (restated, option
(a)); new GI5-S7b; GI5-S3b, S5, S8, S9a, S9b only in the answer's term type (`List (ℚ × PCert)`).
**Definitions changed:** GI5-D2 (`LogTerm.out`, new), GI5-D3 (`GResult5`'s term type; the run's
answers), GI5-D4 (`logPart`, `Holds`: terms `(a, pc)`).

## The lead's brief for v4 (2026-11-16)

> ADR 0035 brief check: copy ~/scratch/review-adr35v3/REPORT.md verbatim
> into notes/reviews/ with the provenance check. Then:
> - M-1: replace (ii″) by the embedding form (ii″e) (for every listed
>   finite fibre, every root α, and ∞: K > 0 and n injective embeddings
>   over τ, each lsub ∘ q.φ with q through a listed witness), stated
>   once as a lemma under checkCurveG (refactoring
>   GReal.embOver_badfin / embOver_inf without the NN w conjunct), cited
>   by GI5-S7 and GI5-S7b; re-estimate (+100–250 lines).
> - L-1: the reviewer's FC1b (Rev4.lean) as a permanent control in
>   Ctl35.lean.
> Re-run the checklist. If the only statement change is (ii″) → (ii″e),
> record ADR 0035 as signed off by the lead, merge it (docs-only, under
> the lock), and build it under its stages and stop triggers, merging
> through gate_merge.sh at milestones.

## Changes in v4 (the brief check of v3; the lead's brief)

| finding | change |
|---|---|
| **M-1** | **(ii″) replaced by the embedding form (ii″e), stated once.** New GI5-D4 definitions `GReal.EmbThrough s τ` (`n` injective embeddings `L →+* Ck⸨t⸩` over `τ`, each `lsub l k ∘ q.φ` with `q` `Through` some listed `A`) and `GReal.ListedEmb s` (`EmbThrough` over `τ_fin α K` for every listed finite fibre and every root `α` of its `π`, and over `τ_inf K`, each with some `K > 0`). New lemma **GI5-S7c** `GReal.listedEmb`: under `checkCurveG inp c = true`, `R.ListedEmb c.s` in every realization. GI5-S7's clause (ii″) is now `R.ListedEmb s`, and GI5-S7b gains the same clause (the review: an S3/G5 reader looks for it there); both cite GI5-S7c. Proof: ADR 0032's `GReal.embOver_badfin`/`embOver_inf` without the `NN w` conjunct. Estimate +100–250 lines (the valuation route, 450–1,000, is not taken) |
| **L-1** | The review's **FC1b** (`Rev4.lean`) is a permanent control in `Ctl35.lean`: `p01` claimed with `e = 3` through the imprimitive expansion `x = t³`, `y = (1 + t¹²)^{1/3}`, with `p0w` dropped, so `Σ e·f = 3 = n`; `checkPlace` and `checkFibre` refuse it (guarded) |

**The only statement change is (ii″) → (ii″e):** GI5-S7's clause (ii″) is replaced by `R.ListedEmb s`;
the same clause is added to GI5-S7b; (ii″e) is stated once, as GI5-S7c, with its two definitions
(GI5-D4), as the brief directs. No other statement or definition changed; the run is unchanged.
**Changed test expectations (rule 14):** none.

## Summary

- **What it answers.**
  - **Input:** ADR 0032's: an integrand `g = (Σ numᵢ(x)·yⁱ)/den(x)` on a general curve `f(x, y) = 0`.
  - **The new class:** `g dx` has **rational residues** (finite or at infinity). GI1–GI4 refuse every
    integrand with residues; GI5a takes those whose residues are all in `ℚ`.
  - **Answers:**
    - `integral`, with the antiderivative `h + Σ c_{ji}xⁱvⱼ + Σ aₜ·log uₜ` (`aₜ ∈ ℚ`), stated as its
      identity in the realization (F3);
    - `notElementary`, only when **the whole log part is exhibited** (it removes every residue) and the
      residue-free remainder fails GI4's system.
  - **Refused, characterized:**
    - `residuesIrrational A`: the run reads a residue outside `ℚ` at the listed place `A` (GI5b);
    - `logPartUnproved D`: the residues are rational, but the given log part is not certified
      complete (`charLog` false, after a refusal). `D = N·ρ` is **computed by the run**, and is `N`
      times `g`'s residues at the places through the listed witnesses in every realization, with no
      residue over an unlisted fibre (GI5-S7, v3). G5's input: `D` non-torsion would give
      `notElementary`;
    - `residueCheckFailed`: a residue witness fails (a producer error);
    - `remainder r`: the log part is certified complete (`charLog` true; in every realization it
      removes every residue, GI5-S7b, v3) and ADR 0032's run refuses the remainder (a producer failure
      on the remainder: a front-end refusal);
    - `base r`: ADR 0032's other refusals on the input.
- **How.** ADR 0032's run first, unchanged (**conservative**: its answers are kept, GI5-S4). On its
  residue refusals:
  1. **residues read off G2's place witnesses.** At every listed place, finite (new, `resFinAt`) or
     over `∞` (`resInfAt`, ADR 0032's `checkResInfAt` with the value of `res_at_inf`), a
     quotient-series witness `q` is checked by multiplication. The run computes the residue from
     `q`, and `q` is unique (`D̃(0) ≠ 0`). `readRes` also checks that `r`'s denominator is supported on
     the listed fibres, so no pole can hide off them;
  2. **rationality**, decided from the read values (`isRat`: constant mod `μ`);
  3. **the log part:** terms `(a, m, pc)`. The run checks each `u = aElem pc`'s **inverse**
     (`checkInv`: ADR 0029's `checkPrin` without its order checks), so `u ≠ 0`. Answers carry
     `(a, pc)` only (v3): `m` is not checked on an answer path;
  4. **the remainder** `g₁ = g − Σ a·u′/u` is **computed by the run** in G1's basis: `u′` by the
     derivative matrix (`dcoord`), `u⁻¹` from the `PCert` (`prodCoords`). ADR 0032's run then goes
     through GI1–GI4 on `g₁` with the remainder's witnesses. Its `integral` and `notElementary` are
     the answers;
  5. **after a refusal only** (an inverse fails, or the remainder's run refuses), the
     **characterization check** `charLog` (`checkPrin` in full, so `(u) = m`, and the read residues
     equal `Σ a·m` at every listed place) decides the reason: `logPartUnproved D` or `remainder r`.
- **What soundness rests on** (§Decisions 3). `integral` and `notElementary` need only that each
  `u ≠ 0` (`checkInv`), `a ∈ ℚ`, and GI1–GI4 on the computed `g₁`. v2 builds the run that way (the
  review's H-2): the residue identity and the orders are not on any answer path. They decide only
  which refusal is reported, and the cited data are characterized semantically (GI5-S6, S7).
  Mutants M5 and L2 in Appendix B show the remainder's own checks catching what the residue identity
  would.
- **Evidence:**
  - the draft compiles (definitions complete, 14 statements `sorry`);
  - **136 `#guard`s pass** (57 tests, 79 controls; 107 s, max RSS 4,321 MB) on five curves:
    - **the Picard curve `y³ = x⁴ + 1`**: its bad fibre `x⁴ + 1` is certified by ADR 0033's `ZCert`
      (ADR 0032 could not certify it);
    - **`x⁴ + y⁴ = 1`**: its place at `∞` has residue field `ℚ(ζ₈)`, also by `ZCert`;
    - three coverage curves: the cusp `y² = x³` (basis `{1, y/x}`), `y² = x⁶ + 2` (two places at
      `∞`), and the Picard curve with `c = 8` at `∞`;
  - **24 `rischGC5` answers in the tests:** 16 `integral`, 4 `notElementary` (3 new: P3b, P4, F4;
    and P8, ADR 0032's answer kept), 2 `residuesIrrational`, 2 `logPartUnproved`;
  - **the run caught this draft's own data error**: P3b, with the wrong `(xy)′`, was answered
    `notElementary`, which is true (`dx/y²` is holomorphic);
  - **the `PCert` producer** (`py/pcert.py`, untrusted) reproduces all 14 honest hand-written
    certificates of the tests and their divisors from independent expansions. Self-test: 86 checks,
    with 4 producer refusals and 5 negative controls for the comparison;
  - the shared mutation harness: 62 caught, 1 argued equivalent (K2), 0 required by a statement, 0 unexplained survivors; exit 0 (§8).
- **Corpus reach: none claimed** (no Lean entry point routes to `rischGC5`; as ADR 0032). The
  constructed corpus is measured through `rischGC5` itself (item 9).
- **Plan:** one stage, GI5a, **2,550–4,550 Lean lines** (a guess; v3: + GI5-S7b; v4: + GI5-S7c), with stop
  triggers T1–T6.

## Context

- **The spike** (`~/scratch/spike-gi5/REPORT.md`, 2026-11-16; backed up on `spike/general-curves`,
  `gi5/REPORT.md`). It proposed the GI5a/GI5b/G5 split, the residue reading at G2's places, log
  terms by `checkPrin`, and the remainder through GI1–GI4. It confirmed rational residues on the
  Picard curve and `x⁴ + y⁴ = 1` with Trager's `R(Z)` (untrusted prototype).
- **ADR 0032** (GI1–GI4, complete on `main`, `f93ab10`), extended here, not changed:
  - its run `rischGC`, its answer type and meaning;
  - its soundness GI-S7 (`rischGC_sound`) and non-vacuity GI-S9 (`exists_gReal`);
  - its proof-internal places (`DPlace`, `GReal.Fam`, `GReal.complete`).
- **ADR 0029** (G3–G4): `checkPrin` (G4-D12), `prin_sound` (D-S6), `aElem`, `ordFin`, `ordInf`,
  `prodCoords`.
- **ADR 0033** (N1, N3 on `main`): `checkIrrQZ` with `ZCert`s certifies `x⁴ + 1` and `z⁴ + 1`, so
  the Picard curve's bad fibre and `x⁴ + y⁴ = 1`'s place at `∞` pass G2. N2 (`NF`) is GI5b's,
  not used here.
- **ADR 0034** (S0, signed off as v2.2): the answer shape (§Shape for ADR 0034).
- **Amendment F3** (ADRs 0009/0010/0011): `integral` states the certificate's identity, not only
  `HasElementaryIntegral`.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Trager, *On the Integration of Algebraic Functions* (1984), `~/sources-local/trager1984-thesis.pdf` | p.56: the residue of `f dx` at a place of branch index `r` over `x₀` is the value of `r(x − x₀)f`. p.57: with simple finite poles, `g = fD`, the residue is `rg/D′`. p.58: `R(Z)` and the "no escaping" splitting-field cost (why GI5a keeps residues in `ℚ`) | page images (`~/scratch/spike-gi5/tr-56.png`–`tr-58.png`), read 2026-11-16 by this session (the spike) |
| same | pp.59–62: constructing divisors for a residue basis; pp.64, 67: principal divisors, torsion order by reduction (G5's) | page images, read 2026-11-16 (the spike) |
| same | p.55: the residues of `du/u` are `ord u` (used by GI5-S9's proof sketch, through ADR 0032's `DPlace.res_logDeriv`) | page image (`tr-55.png`), read 2026-11-15 for ADR 0032 |
| Bronstein, JSC 9 (1990), pp.135–138 | Def. 2.3, Props 2.6, 2.9 (residues, the resultant, the generalized Rothstein condition): background only; no statement here depends on them | through `notes/research/algebraic-case-bronstein-1990.md`; *not re-read* |

The residue formulas used by the checks are derived in Lean-checkable form (Decisions 5, 6), not
cited: at `∞`, ADR 0032's proved `res_at_inf`; at finite places, the same computation with
`x = α + c·tᵉ` (`dx/dt = e·c·t^{e−1}`).

## Scope

**In:**
- ADR 0032's curves and certificates (G1, G2 over the listed fibres, a rational place, the cover),
  with G2's fibres extended by any fibres the log part needs (`checkCover` allows extra fibres);
- integrands whose residues are **all rational**, with a log part `Σ aₜ log uₜ`, `aₜ ∈ ℚ`, each `uₜ`
  given with its divisor on the listed places;
- realizations as ADR 0032's (`GReal`: constants algebraically closed, characteristic 0).

**Out (refused, characterized):**
- irrational residues (`residuesIrrational`): **GI5b**, after the generic integrator's constants stage
  (the lead, 2026-11-16);
- rational residues with no exhibited principal multiple (`logPartUnproved`): **G5** (torsion);
- everything ADR 0032 refuses for other reasons.

**Out (not attempted):**
- a producer that searches for principal multiples. The `PCert` producer certifies a given `u`; it
  does not find `u` from the residue divisor (Riemann–Roch search: `rr.py` could, a follow-up);
- an entry point (routing), as ADR 0032.

## Decisions proposed

1. **ADR 0032's run first, unchanged.** GI5a calls `rischGC` on the base certificate and keeps every
   answer it gives (GI5-S4). Only `residueFinite` and `residueAtInfinity` enter GI5a's path.
   Every other refusal passes through as `base r`.
2. **Residues are read, not supplied.** The witness is a quotient series per listed place. The run
   computes each residue value from it, and the value is unique: `D̃(0) ≠ 0` fixes `q`'s coefficients
   up to `K`. So a forger cannot zero a residue (control R2) or make an irrational one rational (R3).
3. **Soundness rests on the remainder; the characterization check only routes refusals** (v2,
   review H-2). `g = g₁ + Σ aₜ uₜ′/uₜ` holds in every realization (GI5-S2, from `checkInv`, the
   inverse's product check, and GI-S2's derivative matrix). Then:
   - `integral`: GI-S7 on `g₁`;
   - `notElementary`: `hasElemAny_sub_logDeriv` (`Risch/Monomial/ElemExtend.lean`) gives
     `g` elementary iff `g₁` is, and GI-S7 on `g₁`.

   So the run gates its answers only on `checkInv` and the remainder's run. A wrong log part leaves
   residues in `g₁`, which the remainder's `checkNil`/`checkResInf` refuse (control M5); a partial
   log part is never answered `notElementary` (the review's item-1 check). The residue identity and
   `checkPrin`'s orders form **`charLog`**, consulted only after a refusal:
   - `charLog = false` (the log part is not certified complete): `logPartUnproved D`, with `D`
     characterized semantically (GI5-S7);
   - `charLog = true` (certified complete): `remainder r`, the remainder producer's failure.

   Why not drop the identity altogether (v1's Q1, read literally): then the refusal reason is the
   producer's choice. The review's experiment shows P7 refused `hermiteRejected` or `residueFinite`
   depending on the remainder witness, and the main `logPartUnproved` exits (P7, F7) disappear, so
   G5's question would never be cited. `charLog` keeps the reason a function of the checks (GI5-S5).
4. **The remainder is computed, never supplied** (rule 9c). `remG` subtracts `Σ a·ldElt(pc)` from
   the source's basis coordinates. `ldElt` is `u′·u⁻¹` in G1's basis: `dcoord` with the checked
   derivative matrix, times the `PCert`'s inverse by `prodCoords`. `toInput` restates `g₁` in
   `y`-powers for ADR 0032's run, whose `checkSrcG` re-checks it.
5. **The residue at a finite place** (`resFinAt`).
   - Let `φ(r) = num/den` (G2's expansion), `o = ord_t den` and `den = tᵒ·D̃`. With
     `x = α + c·tᵉ`, `dx = e·c·t^{e−1}dt`, so `res_P(r dx) = e·c·[t^{o−e}](num/D̃)`.
   - **The check:** `q·D̃ ≡ num` below `o − e + 1 ≤ |ys|` (`num` is exact below `|ys|`).
   - `some 0` when `o < e`: no pole of `r dx` there.
6. **The residue over `∞`** (`resInfAt`) is ADR 0032's `checkResInfAt` with the value
   `−e·c⁻¹·c^{−S}·[s^{e+eS}](A/Q̃)` of the proved `res_at_inf`. `c^{−1−S}` is computed through the
   checked inverse `cinv` (`cPowNeg`).
7. **The cited divisor is computed:** `D = N·ρ`, with `ρ` the read rational residues and `N`
   (`denLcm`) their least common denominator. It is G5's input. **Its meaning is stated** (GI5-S7,
   v3): in every realization `D(A) = N·res_p(g dx)` at every place through each listed witness;
   `g dx` has no residue at a place over no listed fibre and not over `∞` (from `readRes`'s
   `supported`: no pole of `r` off the listed fibres); and over every listed fibre and `∞` there are
   `n` embeddings, each a substitution after a place through a listed witness (GI5-S7c, v4). Residues at
   reparametrized places over a listed fibre are not stated (F-1; the re-review's H-1). `residuesIrrational` names the first listed place
   whose residue is irrational (`firstIrr`); GI5-S6 states the value at every place through it.
8. **The answer type extends ADR 0032's:**
   - `integral c ts` and `notElementary c ts` carry the remainder's certificate `c` and the log terms
     `ts` as pairs `(a, pc)` (`LogTerm.out`; v3, re-review L-1: no unchecked divisor), `ts = []` on
     ADR 0032's path;
   - five refusals (`base`, `residueCheckFailed`, `residuesIrrational`, `logPartUnproved`,
     `remainder`);
   - no `unknown`, no internal error.
9. **Meaning (F3):** `integral c ts` means every `uₜ ≠ 0` and `g = (antider c)′ + Σ aₜ·logDeriv uₜ`
   in every realization. `notElementary` means `¬ HasElementaryIntegralAnyConstants`. Refusals
   claim nothing; their data are characterized by statements. The conjunct `uₜ ≠ 0` matters:
   Lean's `logDeriv 0 = 0` would otherwise let a zero `u` satisfy the identity vacuously (checklist
   item 2, control L3).

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| GI5-D1 | `resFinAt`, `cPowNeg`, `resInfAt`, `ResW`, `RVals`, `WSupp.idx`, `RVals.at`, `Mults.at`, `supported`, `readRes`, `isRat`, `firstIrr`, `ratRes`, `denLcm`, `scaleD` | residues read at listed places; rationality; the cited divisor | certificate language; cited data (rule 9c) |
| GI5-D2 | `LogTerm`, `LogTerm.out` (v3), `Mults.zeroOn`, `checkInv` (v2), `charLog` (v1's `checkLog`, renamed), `ldElt`, `bsub`, `remG`, `toInput` | the log part: the run's inverse check, the characterization check, the computed remainder | certificate language; the sub-problem passed down (rule 9c) |
| GI5-D3 | `RemW`, `GCert.withRem`, `GCert5`, `GRefuse5`, `GResult5`, `rischGC5` | the certificate, the answers, **the run (a provenance body; v2 routing signed off 2026-11-16; v3: answers carry `(a, pc)`)** | a headline's answer type; the run fixes the remainder, the cited data and which refusal is reported |
| GI5-D4 | `GReal.uVal`, `GReal.logPart`, `GResult5.Holds`, `GReal.ThroughAt`, `GReal.Through` (v2), `GReal.EmbThrough`, `GReal.ListedEmb` (v4) | values, the meaning of answers, places through a listed witness | the meaning of answers; GI5-S6/S7's meaning |
| GI5-D5 | `PessTorsion` (v2) | G5's pessimistic answer to the torsion question on `D`, over ADR 0029's `wdivFun` (no GI5a statement uses it) | S3's cited-question meaning (§Shape) |
| — | `deriving instance DecidableEq for Mults` | for `GRefuse5`'s `DecidableEq` (tests) | not an instance of `Differential`; listed for completeness |

`GReal`, `antider`, `gVal`, `eVal` are ADR 0032's (signed off), unchanged.

**Sanity tests** (Appendix B; "When proposing a definition"):
- `resFinAt`, `resInfAt` read residues `1` (P1, at `p01`, `p0w`), `−3` (P1, at `∞`), `1` at a ramified
  place (P9: `e = 3`; F8: `e = 4`; C1: `2` at `e = 2`), `∓1` at two places at `∞` (S1), `θ` (P6),
  `3/4` (F5), `−3` with `c = 8` at `∞` (PC1). A zeroed, scaled or rationalized witness is refused
  (R1–R3, R6).
- `supported` holds for `x` on the Picard support, fails when the fibre `x` is not listed (R5), and
  fails for `d = 0` (`supported S_pic5 0 == false`, v2).
- `isRat`: `θ` mod `θ² + θ + 1` is irrational, `θ³` rational (D4).
- `checkInv`: honest `u`s pass (`PCx`, every answered log case); `u = 0` (L3, L12) and a wrong
  inverse (L4) fail.
- `charLog`: the honest log parts pass; a wrong coefficient (L1), a wrong divisor with a compensating
  coefficient (L2), half a log part (L8) and a wrong divisor alone (L9b) fail.
- `ThroughAt`, `Through`, `PessTorsion`: Prop-valued, no `#guard`; non-vacuity through GI5-S6's and
  S7's proofs (`exists_witnessedPlace`/`Inf` give places through each witness).
- `EmbThrough`, `ListedEmb` (v4): Prop-valued, no `#guard`; non-vacuity is GI5-S7c itself (it proves
  `ListedEmb` for every checked support), and FC1/FC1b show the support checks they rest on refusing
  an incomplete fibre.
- `LogTerm.out`: L9's answer and its twin's carry the same `(a, pc)` while their `m`s differ; P2's
  answer carries `1/4` (L9′, v3).
- `remG`: the remainder of `log x` for `1/x` is `0` coordinatewise (P1, F1, L5, L6, L10); P3's is
  `(xy)′`.
- `rischGC5`: every branch (§Checklist 5).
- `Holds`: non-vacuity is GI-S9 (unchanged `GReal`).

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| GI5-S1a | `GReal.res_fin_read` | the residue `resFinAt` reads at a listed finite place is `res_p(r dx)` at every place `p` of the realization through the witness (`p.φ ∘ toFF = lmap θ ∘ ε`) |
| GI5-S1b | `GReal.res_inf_read` | the same over `∞` (ADR 0032's `res_r_inf`, with the value) |
| GI5-S2 | `GReal.ldElt_eval` | with `checkInv` (v2; the run's check): `u ≠ 0` and `ldElt` evaluates to `logDeriv u` in every realization |
| **GI5-S3** | `rischGC5_sound` | every answer holds in every realization, for every producer |
| GI5-S3b | `GResult5.Holds.elementary` (v2) | an `integral` answer's meaning gives `HasElementaryIntegralAnyConstants L R.gVal` |
| GI5-S4 | `rischGC5_conservative` | where ADR 0032's run answers, GI5a gives the same answer with no log terms |
| GI5-S5 | `rischGC5_iff` | **every exit** (five refusals, `integral`, `notElementary`) occurs exactly when the checks say so, in the run's order; `logPartUnproved` and `remainder` differ only by `charLog` (v2) |
| GI5-S6 | `rischGC5_irrational` | `residuesIrrational A`: the run's value `v` at `A` is irrational mod `μ`, and at every place through `A`'s witness (embedding `θ`) the residue of `g dx` is `v(θ)`; so some residue is outside `ℚ` (v2: strengthened for GI5b) |
| GI5-S7 | `rischGC5_unproved` | `logPartUnproved D`, in every realization, with `N > 0`: (i) `D(A) = N·res_p(g dx)` at every place through every listed witness; (ii′) `res_p(g dx) = 0` at every place over no listed fibre and not over `∞`; (ii″e) `R.ListedEmb s` (GI5-S7c; v4, replacing v3's valuation form (ii″)); (iii) the residue is rational at every place through a listed witness (v3: option (a), re-review H-1) |
| GI5-S7b | `rischGC5_remainder` (v3) | `remainder r`, in every realization: every `uₜ ≠ 0`; at every place through a listed witness `res_p(g dx) = Σ aₜ·ord_p(uₜ)`; (ii′) as in GI5-S7; (ii″e) `R.ListedEmb s` (v4). The log part is complete (re-review M-1) |
| GI5-S7c | `GReal.listedEmb` (v4) | under `checkCurveG inp c = true`, in every realization, `R.ListedEmb c.s`: over every root `α` of every listed finite fibre and over `∞`, some `K > 0` and `n` injective embeddings over `τ_fin α K` (resp. `τ_inf K`), each `lsub ∘ q.φ` with `q` through a listed witness (brief check M-1) |
| GI5-S8 | `rischGC5_consistent` | two producers never give `integral` and `notElementary` on one input |
| GI5-S9a | `rischGC5_logPart_canonical_int` (v2) | two producers whose runs answer `integral` give the same log part in every realization (no shared base) |
| GI5-S9b | `rischGC5_logPart_canonical_ne` (v2) | the same for `notElementary` answers, when the base certificates list the same witnesses over `∞` (`hb`, narrowed) |

**Non-vacuity** is ADR 0032's GI-S9 (`exists_gReal`), unchanged: every answer path passes
`checkCurveG` first (§Checklist 10).

**Proof sketches** (*our reading*):
- **GI5-S1a.** As `res_r_inf` (`Risch/GCInt/ResInf.lean`), at a finite witness.
  - `elemSeries` gives `φ(r)·den = num` modulo `t^{|ys|}`, through ADR 0032's `res_r_finite`
    machinery: G2's `IsExpansion` and `lmap`.
  - Then a `res_at_fin` lemma, the analogue of `res_at_inf`:
    `res(Z·ld(α + c tᵉ)) = e·c·[t^{o−e}](Num·D̃⁻¹)`, with `Z·tᵒ·D̃ = Num`.
  - `coeff_quot_eq_zero`'s argument generalizes to nonzero coefficients (`q·D̃ ≡ num` determines
    `q` below `K + 1`).
  - **Risk** T2 (the truncation bookkeeping at ramified places).
- **GI5-S1b.** `res_r_inf`'s proof, keeping the coefficient instead of showing it zero; `cPowNeg`
  through `c·cinv ≡ 1`.
- **GI5-S2.**
  - `checkInv`'s product check gives `vecL u · vecL u' = δδ'` in `FF C` (the part of `prin_sound`'s
    proof that uses `leqN`, not the orders), so `u ≠ 0`; transfer through `R.toFF` (injective).
  - `dcoord` is `u′` over `δ²E` (GI-S2 `GReal.deriv_bL`, as in `herm_sound`), and `prodCoords` is
    the product (ADR 0029's structure constants).
- **GI5-S3.**
  - The base path: GI-S7.
  - The log path: `toInput`'s `checkSrcG` (checked by the run) and GI-S3 give `R.gVal(inp₁) =
    eVal g₁`, and `remG`'s algebra with GI5-S2 gives `eVal g₁ = gVal − logPart`. The cast
    `GReal inp ↦ GReal inp₁` is definitional: `inp₁.C = inp.C`.
  - `integral`: GI-S7 on `inp₁`.
  - `notElementary`: `hasElemAny_sub_finset`/`hasElemAny_sub_logDeriv` (rational coefficients are
    constants, `deriv_ratCast'`) and GI-S7.
  - `charLog` is never read on these paths.
- **GI5-S3b.** `(antider c)′` is a derivative in `L`; adjoin `log uₜ` for the `uₜ ≠ 0`
  (`hasElemAny_sub_finset`/`hasElemAny_sub_logDeriv` with `aₜ ∈ ℚ` constants), so `gVal` has an
  elementary integral.
- **GI5-S4, GI5-S5.** Definitional (unfold `rischGC5`); S5's `logPartUnproved` clause uses
  `charLog = true → inv = true` (`checkPrin` contains `checkInv`'s conjuncts) for the first branch.
- **GI5-S7** (v3, option (a); +200–400 lines).
  - GI5-S5 gives `v` with `readRes = some v`, `firstIrr = none`, and `D = scaleD N ρ`, `N = denLcm ρ`
    (so `N > 0`: an lcm of denominators, starting at 1).
  - (i) At listed `A` and `p` through `A`'s witness: GI5-S1a/b give `res_p(r dx) = v_A(θ)`, `isRat`
    makes `v_A(θ) = ρ_A`, `res_p(h′) = 0` (`DPlace.res_deriv`), and Hermite's identity
    (`checkHerm`, GI-S3) gives `res_p(g) = res_p(r)`; `D(A) = N·ρ_A` by `scaleD` (an integer, since
    `N` clears the denominator).
  - (ii′) `NN (p.φ x)` and order `0` at every listed `π(x)`: `r.d ∣ Π πᵢ^{kᵢ}` (`supported`), so
    `p.φ(r.d(x))` has order `0`; the basis elements are integral over `ℚ[x]` (`checkMaxAt`), so their
    images are `NN` (they satisfy monic equations over `NN` series); hence `p.φ(r)` is `NN` and so is
    `p.φ(r)·p.w`, provided `p.w` is `NN`: `p.w` is `ld(p.φ x)` up to `p.φ(x′) = 1`, and `ld` of an
    `NN` series with no pole is `NN`. So `res_p(r) = 0`, and `res_p(g) = res_p(r)` as in (i). No
    literal identity is needed: the argument is about orders, invariant under reparametrization.
  - (ii″e) (v4) GI5-S7c, since the run reaches this exit only after ADR 0032's `checkCurveG` passed
    on the same support.
  - (iii) From (i): `res_p(g) = D(A)/N ∈ ℚ` at places through a listed witness.
- **GI5-S7c** (v4, brief check M-1; +100–250 lines). A refactor of ADR 0032's
  `GReal.embOver_badfin` and `embOver_inf` (`Risch/GCInt/GIS4.lean`): their construction gives, for
  `E = Π eᵢ`, the `n` injective embeddings `σ = lsub(λζ, E/eᵢ) ∘ P i θ` over `τ_fin α E` (resp.
  `τ_inf E`) from `embOver_fibre`, with `P i θ` from `exists_witnessedPlace`/`Inf`; the `NN w`
  conjunct (`hw`) is dropped. What is new: each `P i θ` is `Through` the index `A` of `fw`'s place `i`
  (its `ThroughAt` is `hP'` with `ρθ = AdjoinRoot.lift θ`, and `A ∈ s.idx` with `s.placeAt A` that
  place). The valuation route of v3's sketch (a valuation of `L` trivial on `Ck` is a multiple of a
  place's; the review: 450–1,000 lines) is not taken. **Risk:** matching `fins`/`inf` positions to
  `s.idx` entries (`WSupp.idx`, `placeAt`) is list bookkeeping; T5 if it exceeds the estimate.
  ADR 0032's two lemmas are restated through the new one or kept as corollaries (their signed-off
  statements unchanged).
- **GI5-S7b** (v3, re-review M-1; +100–200 lines).
  - GI5-S5 gives `charLog = true` on this exit: every term passes `checkPrin` with `mD := m`,
    `mE := 0`, and `ρ_A = Σ aₜ·mₜ(A)` at every listed `A`.
  - `u ≠ 0`: GI5-S2 (`checkPrin` contains `checkInv`).
  - At `p` through `A`'s witness: ADR 0029's `prin_sound` gives `(uₜ) = wdivFun mₜ`, so
    `ord_p(uₜ) = mₜ(A)` at a literal place through the witness (the expansion is in a uniformizer);
    `res_p(g) = ρ_A` as in GI5-S7 (i). Hence `res_p(g) = Σ aₜ·ord_p(uₜ)`, i.e. `res_p(g₁) = 0`
    (`DPlace.res_logDeriv`).
  - (ii′): GI5-S7's argument (it uses only `readRes`, which the run passed on this exit too).
- **GI5-S6.**
  - GI5-S5 gives the irrational value `v` at the listed place `A` (`firstIrr`'s `find?`: `A ∈ s.idx`
    and `isRat` false).
  - **At every place through `A`'s witness** (v2): GI5-S1a/b give `p.res(r) = v(θ)`, and
    `res_p(h′) = 0` (`DPlace.res_deriv`), so `res_p(g) = v(θ)`.
  - **Some such place exists:** ADR 0032's `exists_witnessedPlace` (finite) or
    `exists_witnessedPlaceInf` gives a place `p` through `A`'s witness and a root `θ` of `μ`.
  - `v(θ) ∈ ℚ` would give `v ≡ q mod μ`, because `μ` is the minimal polynomial of `θ`; this
    contradicts `isRat`.
- **GI5-S8.** GI5-S3 and GI-S9, as `rischGC_consistent`.
- **GI5-S9a** (`integral` pairs; v2, review L-1). By GI5-S3, `gVal = h₁′ + lp₁ = h₂′ + lp₂`, so
  `lp₁ − lp₂ = v′` with `v = h₂ − h₁`. With `N` a common denominator of all the `aₜ`,
  `W = Π uₜ^{N aₜ} / Π u'ₜ^{N a'ₜ}` has `W′/W = N·v′`, so `ord_p W = res_p(N·v′) = 0` at **every**
  `DPlace` (`DPlace.res_logDeriv`, `DPlace.res_deriv`). `GReal.complete` with `c₁`'s family gives
  `W′ = 0`, so `lp₁ = lp₂`. No shared base.
- **GI5-S9b** (`notElementary` pairs). At every family place `p` (`GReal.Fam` of `c₁`):
  - **The family-place residues agree.** Both remainders pass ADR 0032's `checkNil`/`checkResInf`
    (through their run), so `res_p(g₁) = res_p(g₁') = 0` at every place of their own families;
    `GReal.Fam` reads only `s.inf.places` (and `x`'s finite places), so with `hb` the families
    agree. Hence `res_p(logPart) = res_p(logPart')`.
  - **Integral powers** as in S9a: `ord_p W = 0`; `GReal.complete` gives `W′ = 0`.
  - **Risk** T3: the cross-base version needs the residue's invariance under reparametrization at
    `∞` (follow-up F-1).

## Statement-level controls

| statement | hypothesis | control (the statement without it is false or unprovable) |
|---|---|---|
| GI5-S1a/b | `hp` (the place through the witness) | argued: another place over the same fibre has another residue (P1: `p01` and `∞` read `1` and `−3`) |
| GI5-S2 | `checkInv` | **machine-checked:** L3 (`u = 0`) and L4 (a wrong inverse) fail `checkInv` (guarded). Without it, `logDeriv 0 = 0` makes the conclusion's identity vacuous and `u ≠ 0` false. L12: without `checkInv` in the run, `log x + log 0` would be answered `integral` |
| GI5-S3 | (none: every producer) | the forgeries of Appendix B (R1–R8, L1–L12, M1–M5), each refused at its exit |
| GI5-S3b | the `integral` meaning (with `u ≠ 0`) | without `u ≠ 0` the identity holds for `u = 0` vacuously, but the corollary still holds (the term contributes `0`); the hypothesis is the meaning itself |
| GI5-S6 | the refusal | P1's residues are rational (`resRead`), and no such place exists for it: the conclusion fails for honest rational inputs |
| GI5-S6, S7 | `[Fact (Irreducible inp.C.toPolyK)]` | needed for `ThroughAt` to typecheck (`FF inp.C`'s field structure, as in ADR 0032's `GReal.Fam`). Not vacuous on these exits: they are reached only after `checkCurveG` passed, and `checkCurveG_irr` proves the fact |
| GI5-S7 (ii′) | `readRes`'s `supported` (in the run) | **machine-checked:** R5' (the review's certificate). Without `supported`, R5's certificate (the fibre `x` unlisted) reads `D = −3·∞` (`readResNS`, guarded), while `1/x dx` has residue `1` at the places over `x = 0`, which are over no listed fibre (`x` is not a listed `π`) and not over `∞`: (ii′) fails. With it, `readRes` refuses (guarded). Mutant R1 is required by S7 (ii′) and caught by R5. (v2's (ii) failed with or without R1, the re-review's H-1; (ii′) fails only under R1) |
| GI5-S7c, GI5-S7 and S7b (ii″e) | `checkCurveG` (fibre completeness, `checkFibre`, in the base run) | **machine-checked:** FC1 and FC1b. FC1: the Picard support's fibre `x` with `p0w` dropped (`p01` alone) fails `checkFibre` (guarded; its twin `FW_pic50` passes). FC1b (v4, the brief check's L-1, rule 9b): the adversarial twin that keeps `Σ e·f = n`, `p01` claimed with `e = 3` through the imprimitive expansion `x = t³`, `y = (1 + t¹²)^{1/3}`; `checkPlace` and `checkFibre` refuse it (guarded). Without fibre completeness, the embeddings through `p0w`'s witness would have no listed `A`, and (ii″e) would fail there; an imprimitive witness would give embeddings that are not over `τ` with the claimed sheets |
| GI5-S7b | the `remainder` exit (`charLog = true`) | **machine-checked data:** P7 (empty log part, guarded `logPartUnproved`): at `p01` the residue is `1` and `Σ aₜ·ord = 0`, so (i) fails for its data; likewise L8, L13 (half of `log x`: `1 ≠ 1/2`). Each is routed to `logPartUnproved`, not `remainder` (guarded) |
| GI5-S9a | (no `hb`) | none needed (v2, review L-1) |
| GI5-S9b | `hb` (the same witnesses over `∞`) | **not known to be needed** (the conclusion is true without it, *our reading*); needed by the proof route (`GReal.Fam` depends on `s.inf.places`). Follow-up F-1, not a control |

## Shape for ADR 0034 (S3's re-presentation)

GI5a keeps ADR 0034's settled answer shape.

| ADR 0034 | GI5a |
|---|---|
| **positives checked** (re-checked answers) | `integral`: the identity `g = (antider c)′ + logPart` is checked coordinatewise (Hermite and the linear system's solution on the computed remainder, each `u`'s inverse by `checkInv`; v3, re-review L-2), and its meaning is the identity (F3) |
| **negatives checked** ("prefer a checkable negative", §6.3) | `notElementary`: a re-checked inconsistency vector on the remainder, whose `checkNil`/`checkResInf` pass, so the log part removes every residue (v3, re-review L-2). No explicit, unchecked `no` exists in the run |
| **F3-style meaning** | `GResult5.Holds .integral` is the certificate's identity read through `GReal` |
| **non-vacuity statement** | GI-S9 (`exists_gReal`) for every curve the run accepts |
| `Res.pos` / `Res.neg` / `report` | `integral` ↦ `pos`; `notElementary` ↦ `neg` with `cited = []` (GI5a asks no oracle questions) |
| `refused` (front ends only, D8b) | `base`, `residueCheckFailed`, and (v2) `remainder r`: a presentation outside the class, a failed witness, or a log part certified complete (`charLog`; its meaning GI5-S7b, v3) whose remainder the producer could not certify: front-end refusals |
| **cited questions** (S3, after pass-through) | `logPartUnproved D` ↦ `unknown [torsion? D]` (O11), with `Pess D := PessTorsion C s D` (GI5-D5, in Appendix A: no positive multiple of `wdivFun C s D` is principal; realization-independent, a statement about `FF C`). `residuesIrrational A` ↦ GI5b's question (O0c: a constant extension). Both cited data are computed from `f` (GI5-S5) **and characterized semantically** (GI5-S6: the residue value at every place through `A`; GI5-S7: `D` is `N` times `g`'s residues at the places through the listed witnesses, with none over an unlisted fibre). `PessFaithful` and the G5 theorem `Pess D → ¬ elementary` are S3's/G5's obligations; with GI5-S7 the latter is a statement about `g` (it still needs the link between places through a witness and ADR 0029's `PlaceIs`, G5's) |
| `ImplSound` / `ImplDecides` (item 13) | §Checklist 13 |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | stage | kind | how it is fixed |
|---|---|---|---|
| `inp` (`C`, `num`, `den`) | all | **problem data** | given |
| `c5.base` (ADR 0032's `GCert`) | base run | witness | ADR 0032's table; `checkSrcG` ties `g` to `inp` |
| `c5.rw` (quotient series) | `readRes` | witness | checked by multiplication. **The residue values are computed**, and unique (`D̃(0) ≠ 0`) |
| residue values, `ρ` | `firstIrr`, `charLog`, `scaleD` | computed | from `c5.rw` and the base, by the run |
| `A` (`residuesIrrational`) | refusal | **computed** (`firstIrr`) | cited data |
| `D` (`logPartUnproved`) | refusal | **computed** (`scaleD (denLcm ρ) ρ`) | cited data; G5's input; its meaning in GI5-S7 |
| `c5.logs` (`a`, `pc`) | `checkInv` (run), `charLog` (after a refusal) | witness | `checkInv`: the inverse; `charLog`: `checkPrin` in full and the residue identity |
| `c5.logs` (`m`) | `charLog` only | witness | read only to choose the refusal reason; no answer depends on it or carries it (L9, L9′; v3) |
| `g₁` (the remainder) | remainder run | **computed** (`remG`) | from the base's `g` and the logs. **Its value is canonical** (GI5-S9a; S9b with the same witnesses over `∞`), not chosen |
| `toInput g₁` | remainder run | computed | re-checked by ADR 0032's `checkSrcG` |
| `c5.rem` | remainder run | witness | ADR 0032's checks on `g₁` |
| `D∞` (remainder) | remainder run | computed (`dInf`) | as ADR 0032 |

No problem data is supplied. GI5a cites no question. Its two characterized refusals cite data the run
computes, with semantic statements (GI5-S6, S7). Which refusal is reported is a function of the
checks (GI5-S5), not of the producer's choice among witnesses that pass. The remainder, which S3
would pass down, has a canonical value (GI5-S9a; S9b with the same witnesses over `∞`, F-1).

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | evidence |
|---|---|---|
| characteristic `p` | excluded: `ℚ` data, `CharZero Ck`/`L` in `GReal` | (hypothesis) |
| zero derivation | excluded: `GReal.x_deriv : x′ = 1` | (hypothesis) |
| `g = 0` | ADR 0032's path, `integral/0` | **D1** |
| all residues `0` but ADR 0032's `checkNil` witness wrong | residue path reads `ρ = 0`, the empty log part passes, the remainder answers | **D2** |
| repeated factors | `r.d` squarefree by the Bézout pair (ADR 0032). `u` with a zero of order 4 (`y − 1`, P2, F1) and order 2 (`x` on the cusp) | **P2, F1, C1** |
| fractional residues | `N = 4`, `D = 4ρ` | **D3, F7** |
| **degenerate witnesses:** `u = 0` | refused (`checkInv`'s product), alone or beside an honest log part | **L3, L12** |
| `a = 0`; constant `u` with `m = 0` | accepted, harmless | **L6** |
| empty log part, nonzero residues | refused `logPartUnproved` (never `notElementary`) | **P7, L7, F7** |
| zeroed / rationalized / scaled / missing residue witness | refused `residueCheckFailed` | **R1–R4, R6–R8** |
| a pole on an unlisted fibre | refused (`supported`) | **R5** |
| `u` with a denominator (`δ ≠ 1`) | accepted | **L10** |
| `r.d = 0` (never reached by the run) | `resFinAt` reads nothing (`none`); `supported s 0` is false (`p % 0 = 0` on this toolchain, so the `d != 0` conjunct is what refuses it) | **D6**, `supported S_pic5 0 == false` |
| a wrong divisor `m` with a correct `u` | not on any answer path: `integral` (true) when the remainder answers; `logPartUnproved` (orders) when it refuses | **L9, L9b** |
| a witness too short for the pole order | `resFinAt`, `resInfAt` read nothing | **D7** |
| **outside the call-site shape:** GI5-S1's `r` need not be a Hermite remainder (only `r.d ≠ 0`) | the residue formula does not need `r.d` squarefree: `resFinAt` reads `0` for `1/x²` and `1` for `(1 + x)/x²` at `p01` | **D5** |

### 3. Honest-input controls (every reject exit)

| exit | honest input not rejected there |
|---|---|
| `residueCheckFailed` | every log case reads its residues (P1–P9, F1–F8, C1–C4, S1, PC1) |
| `residuesIrrational` | P1's residues are rational and pass (`resRead`) |
| `logPartUnproved` | P1–P5, P9, F1–F5, F8, C1–C4, S1, PC1 pass `checkInv` and answer; their log parts also pass `charLog`, so a remainder refusal is reported as `remainder` (CEf1b, M1–M4) |
| `remainder r` | P3's remainder `(xy)′` passes every check (`integral`); P4's answers; an incomplete log part with a refused remainder is `logPartUnproved`, not `remainder` (P7, L8, L13, L13b, L14). L9b's log part is complete (only its claimed `m` is wrong): it shows that `charLog`'s orders route a complete part with a wrong `m` to `logPartUnproved` (v3, re-review L-2) |
| `base r` | P8 (ADR 0032's `notElementary`) and D1 (`integral`) |
| `notElementary` | P1–P3, P5 answer `integral` (an elementary integrand with residues is not refused or negated) |

### 4. No unstated signatures

Every stage has a statement:
- the residue reading: GI5-S1a/b;
- the log term: GI5-S2;
- the remainder: GI-S7 through GI5-S3;
- the run: GI5-S3–S5;
- the refusals' data: GI5-S6, S7; the `remainder` exit's log part: GI5-S7b (v3); the embeddings over
  the listed fibres: GI5-S7c (v4);
- consistency: GI5-S8;
- the `integral` meaning's elementarity: GI5-S3b;
- canonicity: GI5-S9a, S9b;
- non-vacuity: GI-S9.

### 5. Path coverage

Every branch of `rischGC5`, with its tests:

| branch | tests |
|---|---|
| base `integral` | D1 |
| base `notElementary` | P8 |
| base refusal (not residue) | B1 (`sourceMismatch`), B2 (`linRejected`) |
| base `residueFinite` → GI5a | every log case |
| base `residueAtInfinity` → GI5a | **S1** (two places at `∞`; ADR 0032's `checkNil` passes) |
| `readRes = none` | R1–R8, R5' |
| `residuesIrrational` | P6, F6 |
| `checkInv` fails → `logPartUnproved` | L3, L4, L12 |
| remainder refused, `charLog = false` → `logPartUnproved` | P7, F7, L1, L2, L7, L8, L9b, L11, L13, L13b, L14 |
| remainder refused, `charLog = true` → `remainder r` | M1–M4, CEf1b (L9b's twin) |
| remainder `integral` | P1–P3, P5, P9, F1–F3, F5, F8, C1–C4, S1, PC1, L5, L6, L9, L10 |
| remainder `notElementary` | P3b, P4, F4, D2 |

- **End to end:** every honest case flows through ADR 0032's base checks, the residue reading,
  `checkInv`, the computed remainder and ADR 0032's full run on it.
- **The README:** it makes no claim about general-curve residues (checked: `grep`), so the fate
  table has nothing there to contradict. At the build, the README's status gains GI5a's class.

### 6. Stand-ins

None: no stage's output is hand-supplied. The residue values, the cited divisor, the remainder and
its `D∞` are computed by the run in every test. The witnesses are untrusted producer output:
- curve data: `prod35.py`;
- quotient series and linear witnesses: the Lean helpers `qFin` (with `invMod`, the inverse in `ℚ(θ)`), `qProd5`, `solveLin5`;
- Bézout pairs: sympy;
- `PCert`s and Hermite witnesses: hand-written. `py/pcert.py` reproduces all 14 honest `PCert`s of the
  tests and their divisors (its self-test, v2). The `PCert`s it does not reproduce are the
  forgeries, by design: L3's `u = 0` (it refuses `u = 0`), L4's wrong inverse, and the pairs of L2,
  L9 with a wrong `m` (their `u`, `PCx` and `PCy1f`, are reproduced).

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a log term with `u = 0` (`log 0`, `logDeriv 0 = 0`) | `GReal.ldElt_eval` (with `checkInv`), `rischGC5_sound` |
| `ldElt` not the logarithmic derivative of `u` | `GReal.ldElt_eval` |
| the remainder's antiderivative wrong | `rischGC5_sound` (through `rischGC_sound`) |
| a false `notElementary`: the subtracted part not elementary | `rischGC5_sound` (through `hasElemAny_sub_logDeriv`, `GReal.ldElt_eval`) |
| a false `notElementary`: the remainder has residues | `rischGC5_sound` (through `rischGC_sound`, `residueFree_algebraic`) |
| a residue read wrongly at a finite place | `GReal.res_fin_read` |
| a residue read wrongly at a place over `∞` | `GReal.res_inf_read` |
| a residue hidden at a pole off the listed fibres | `rischGC5_unproved` (its clause (ii′): no residue at a place over no listed fibre and not over `∞`), `rischGC5_remainder` (the same on the remainder exit) |
| an irrational residue claimed where there is none | `rischGC5_irrational` |
| a cited divisor chosen, not computed (rule 9c) | `rischGC5_iff` (the body equation) |
| a cited divisor that is not `g`'s residue divisor | `rischGC5_unproved` (clauses (i), (ii′), (ii″e)), `GReal.listedEmb` |
| an answer presenting an unchecked divisor `m` (rule 9c) | `rischGC5_iff` (answers carry `LogTerm.out`, `(a, pc)`) |
| a remainder chosen by the producer (rule 9c) | `rischGC5_logPart_canonical_int`, `rischGC5_logPart_canonical_ne` |
| an `integral` answer that is not an elementary integral | `GResult5.Holds.elementary` |
| an ADR 0032 answer changed | `rischGC5_conservative` |
| a refusal reported at the wrong check | `rischGC5_iff` |
| a refusal reason steered by the producer (`logPartUnproved` vs `remainder`) | `rischGC5_iff` (the `charLog` clauses), `rischGC5_remainder` (the remainder exit only with a complete log part) |
| a `remainder` refusal with an incomplete log part (G5's question dropped) | `rischGC5_remainder` |
| a vacuous meaning (no realization) | `rischGC5_consistent` (with `exists_gReal`) |
| `integral` and `notElementary` on one input | `rischGC5_consistent` |

`python3 scripts/check_failure_sites.py notes/decisions/0035-gc-rational-residues.md --section "7. Failure-site table" --draft ~/scratch/adr35/Draft.lean` (v3):

```
ok   row a log term with `u = 0` (`log 0`, `logDeriv 0 = 0`): GReal.ldElt_eval, checkInv, rischGC5_sound
ok   row `ldElt` not the logarithmic derivative of `u`: GReal.ldElt_eval
ok   row the remainder's antiderivative wrong: rischGC5_sound, rischGC_sound
ok   row a false `notElementary`: the subtracted part not elementary: rischGC5_sound, hasElemAny_sub_logDeriv, GReal.ldElt_eval
ok   row a false `notElementary`: the remainder has residues: rischGC5_sound, rischGC_sound, residueFree_algebraic
ok   row a residue read wrongly at a finite place: GReal.res_fin_read
ok   row a residue read wrongly at a place over `∞`: GReal.res_inf_read
ok   row a residue hidden at a pole off the listed fibres: rischGC5_unproved, rischGC5_remainder
ok   row an irrational residue claimed where there is none: rischGC5_irrational
ok   row a cited divisor chosen, not computed (rule 9c): rischGC5_iff
ok   row a cited divisor that is not `g`'s residue divisor: rischGC5_unproved
ok   row an answer presenting an unchecked divisor `m` (rule 9c): rischGC5_iff, LogTerm.out
ok   row a remainder chosen by the producer (rule 9c): rischGC5_logPart_canonical_int, rischGC5_logPart_canonical_ne
ok   row an `integral` answer that is not an elementary integral: GResult5.Holds.elementary
ok   row an ADR 0032 answer changed: rischGC5_conservative
ok   row a refusal reported at the wrong check: rischGC5_iff
ok   row a refusal reason steered by the producer (`logPartUnproved` vs `remainder`): rischGC5_iff, charLog, rischGC5_remainder
ok   row a `remainder` refusal with an incomplete log part (G5's question dropped): rischGC5_remainder
ok   row a vacuous meaning (no realization): rischGC5_consistent, exists_gReal
ok   row `integral` and `notElementary` on one input: rischGC5_consistent
failure-site check passed (20 rows, draft /home/claude/scratch/adr35/Draft.lean)
exit 0
```

### 8. Mutation table (the shared harness)

Command (from `~/scratch/wt-adr35`; spec `notes/decisions/0035-mutants.json`, a copy of `~/scratch/adr35/mutants.json`; run at nice 19, 2026-11-16):

```
nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr35/mutants.json --root ~/scratch/wt-adr35
```

Printed table, verbatim (exit code appended by the wrapper; log `~/scratch/adr35/mutate6.log`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
F1 resFin T guard: 1 #guard failures, 0 other errors -> caught
F2 resFin pole-free 0: 20 #guard failures, 0 other errors -> caught
F3 resFin truncation: 1 #guard failures, 0 other errors -> caught
F4 resFin quotient check: 3 #guard failures, 0 other errors -> caught
F5 resFin unit e: 6 #guard failures, 0 other errors -> caught
F6 resFin unit c: 4 #guard failures, 0 other errors -> caught
F7 resFin no shift: 62 #guard failures, 0 other errors -> caught
F8 resFin K = o: 67 #guard failures, 0 other errors -> caught
F9 resFin den without R.d: 40 #guard failures, 0 other errors -> caught
I1 resInf sign: 34 #guard failures, 0 other errors -> caught
I2 cPowNeg swapped: 1 #guard failures, 0 other errors -> caught
I3 cPowNeg dropped: 1 #guard failures, 0 other errors -> caught
I4 resInf quotient check: 1 #guard failures, 0 other errors -> caught
I5 resInf truncation: 1 #guard failures, 0 other errors -> caught
I6 resInf K<0 value: 1 #guard failures, 0 other errors -> caught
R1 readRes supported: 2 #guard failures, 0 other errors -> caught
R2 readRes fin length: 1 #guard failures, 0 other errors -> caught
R3 readRes inf length: 1 #guard failures, 0 other errors -> caught
R4 readRes place count: 1 #guard failures, 0 other errors -> caught
R5 supported d ≠ 0: 1 #guard failures, 0 other errors -> caught
R6 supported product: 3 #guard failures, 0 other errors -> caught
Q1 isRat always: 3 #guard failures, 0 other errors -> caught
Q2 firstIrr negated: 50 #guard failures, 0 other errors -> caught
Q3 ratRes fin coeff 1: 33 #guard failures, 0 other errors -> caught
Q4 ratRes inf coeff 1: 34 #guard failures, 0 other errors -> caught
Q5 denLcm constant: 2 #guard failures, 0 other errors -> caught
Q6 scaleD unscaled fin: 2 #guard failures, 0 other errors -> caught
Q7 scaleD unscaled inf: 1 #guard failures, 0 other errors -> caught
Q8 idx drops inf: 1 #guard failures, 0 other errors -> caught
Q9 idx drops fins: 2 #guard failures, 0 other errors -> caught
L1 charLog no checkPrin: 3 #guard failures, 0 other errors -> caught
L2 charLog no identity: 11 #guard failures, 0 other errors -> caught
L3 charLog mE := m: 5 #guard failures, 0 other errors -> caught
K1 checkInv no product: 3 #guard failures, 0 other errors -> caught
K2 checkInv no checkSupp: 0 #guard failures, 0 other errors -> survives (equivalent: on this branch ADR 0032's run has already passed checkCurveG on the same base certificate, and checkCurveG contains checkSupp C c.B c.mc c.Bi c.mci c.s (Risch/GCInt/Fam.lean, checkCurveG_supp); GI5-S2 takes hc : checkCurveG as a hypothesis, so the conjunct is redundant in the run and in S2 (kept so that checkPrin, hence charLog, contains checkInv conjunct by conjunct))
K3 checkInv δ' dropped: 30 #guard failures, 0 other errors -> caught
E1 ldElt δ once: 2 #guard failures, 0 other errors -> caught
E2 ldElt dcoord without δ: 2 #guard failures, 0 other errors -> caught
E3 ldElt u for u⁻¹: 39 #guard failures, 0 other errors -> caught
E4 ldElt no δ': 36 #guard failures, 0 other errors -> caught
E5 ldElt no E: 39 #guard failures, 0 other errors -> caught
B1 bsub sign: 40 #guard failures, 0 other errors -> caught
B2 bsub denominator: 16 #guard failures, 0 other errors -> caught
B3 remG ignores terms: 39 #guard failures, 0 other errors -> caught
T1 toInput denExcept: 1 #guard failures, 0 other errors -> caught
T2 toInput den: 1 #guard failures, 0 other errors -> caught
W1 withRem keeps base lin: 26 #guard failures, 0 other errors -> caught
W2 withRem keeps base g: 32 #guard failures, 0 other errors -> caught
X1 base integral dropped: 1 #guard failures, 0 other errors -> caught
X2 base notElementary dropped: 1 #guard failures, 0 other errors -> caught
X3 residueAtInfinity not routed: 2 #guard failures, 0 other errors -> caught
X4 every base refusal routed: 2 #guard failures, 0 other errors -> caught
X5 irrational ignored: 2 #guard failures, 0 other errors -> caught
X6 checkInv skipped: 1 #guard failures, 0 other errors -> caught
X6b charLog ignored: always remainder: 14 #guard failures, 0 other errors -> caught
X6c charLog ignored: always unproved: 5 #guard failures, 0 other errors -> caught
X6d inverse failure as residueCheckFailed: 3 #guard failures, 0 other errors -> caught
X7 remainder = g: 29 #guard failures, 0 other errors -> caught
X8 log answer drops terms: 22 #guard failures, 0 other errors -> caught
O1 LogTerm.out coefficient 1: 1 #guard failures, 0 other errors -> caught
O2 LogTerm.out pc default: 1 #guard failures, 0 other errors -> caught
X9 remainder refusal as notElementary: 18 #guard failures, 0 other errors -> caught
X10 unproved cites ρ unscaled: 1 #guard failures, 0 other errors -> caught
summary: 62 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors []
exit 0
```

**Mutants and statements (v2, v3).** R1 (`readRes` without `supported`) is caught by R5's guard and is
also **required by a statement**: GI5-S7 (ii′) is false under it (R5', the review's certificate; v3:
(ii′), not v2's (ii), which was false regardless). (In the statements' sense: the harness's `required` list is for survivors only, and R1 is caught, so it is not listed there and the summary counts 0.)
R5 (`supported` without `d ≠ 0`) is **caught** by `supported S_pic5 0 == false`; v1 listed it as
equivalent with a half-false argument (`p % 0` is `0`, not `p`, on this toolchain; review L-2). K2
(`checkInv` without `checkSupp`) is argued equivalent: the run reaches `checkInv` only after ADR
0032's `checkCurveG` passed on the same base certificate, and `checkCurveG` contains `checkSupp`
(`checkCurveG_supp`); GI5-S2 has `checkCurveG` as a hypothesis. v3 adds O1 (`LogTerm.out` with
coefficient `1`) and O2 (with a default `PCert`), against L9′'s guards; X8's text follows L-1.

### 9. Corpus reach

**None claimed.** No Lean entry point routes to `rischGC5`, as with ADR 0032. The constructed corpus
is measured through the Lean entry point `rischGC5` itself, not through prototypes (item 9):

| curve | case | integrand | answer (guarded) |
|---|---|---|---|
| Picard `y³ = x⁴ + 1` | P1 | `1/x` | `integral`, `log x` |
| | P2 | `(1/4)(y − 1)′/(y − 1)` | `integral`, `(1/4) log(y − 1)`: `p01 − ∞` has order 4, its multiple `(y − 1)` exhibited |
| | P3 | `1/x + (xy)′` | `integral`, `xy + log x` (`D∞ = 7·∞`) |
| | P3b | `1/x + (xy)′ + 1/y²` | `notElementary` |
| | P4 | `1/x + 1/y` | `notElementary` |
| | P5 | `2/x − (1/2)(y − 1)′/(y − 1)` | `integral`, two terms |
| | P9 | `(4/3)x³/(x⁴ + 1)` | `integral`, `log y` (ramified, `e = 3`) |
| | P6 | `y/x` | `residuesIrrational` at `p0w` (residue a cube root of unity) |
| | P7 | `1/x`, no log part | `logPartUnproved`, `D = p01 + p0w − 3·∞` |
| | P8 | `1/y` (residue-free) | `notElementary` (ADR 0032's, kept) |
| `x⁴ + y⁴ = 1` | F1 | `(y − 1)′/(y − 1)` | `integral`, `log(y − 1)` |
| | F2 | `1/x` | `integral`, `log x` |
| | F3 | `1/x + (xy)′` | `integral` (`D∞ = 2·∞`) |
| | F4 | `1/x + 1/y³` | `notElementary` |
| | F5 | `(1/4)(y − 1)′/(y − 1) − 1/x` | `integral`, two terms (residue `3/4` at `∞`) |
| | F8 | `x³/(x⁴ − 1)` | `integral`, `log y` (ramified, `e = 4`) |
| | F6 | `y/x` | `residuesIrrational` at `f0i` (residue `i`) |
| | F7 | F5's, no log part | `logPartUnproved`, `D = −4·f0m − 4·f0i + 3·∞` |
| cusp `y² = x³` | C1 | `1/x` | `integral`, `log x` (basis `{1, y/x}`, residue `2`) |
| | C2 | `1/(x(x − 1))` | `integral`, `log(x − 1) − log x` (residue `0` at `∞`) |
| | C3 | `1/x + 1 + y′` | `integral`, `x + y + log x` (a nonzero remainder on the non-power basis, `L(3·∞)`) |
| | C4 | `1/(x(x² − 2))` | `integral`, `−(1/2) log x + (1/4) log(x² − 2)` (residue `1/4` at a degree-4 place; no pole at `∞`, `K < 0`) |
| `y² = x⁶ + 2` | S1 | `x²/y` | `integral`, `−(1/3) log(y − x³)` (ADR 0032 refuses `residueAtInfinity`) |
| Picard, `c = 8` at `∞` | PC1 | `1/x` | `integral` |

- **Count** (from the guards, v2; review L-4): 24 `rischGC5` answers in `Tests.lean`: 16 `integral`,
  4 `notElementary` (P3b, P4, F4 new; P8, ADR 0032's answer kept: conservativity), 2
  `residuesIrrational` (P6, F6), 2 `logPartUnproved` (P7, F7).
- **Not reached:** the spike's `R(Z)` examples (`u = y − x` on the Picard curve, `u = x + y` on
  `x⁴ + y⁴ = 1`). Their zero fibres have residue fields of degree 8; their `ZCert`s and fibre
  witnesses are follow-up F-2.

### 10. Non-vacuity

- **Every answer's meaning quantifies over `GReal`** (all realizations).
- **Every answer path passes `checkCurveG`** (ADR 0032's base run checks it first; the remainder's
  run on the same curve again). GI-S9 (`exists_gReal`) then gives a realization over `ℚ̄`.
- **The failure-site row** "a vacuous meaning" cites it (with GI5-S8).
- **`Holds` needs no new realization notion:** `uVal`, `logPart` are values in ADR 0032's `GReal`.

### 11. Routing conservativity

- GI5a changes no routing (no entry point).
- **It extends ADR 0032's run, and the analogue is tested:**
  - GI5-S4 states conservativity;
  - **P8** is a residue-free input where ADR 0032's run answers `notElementary` through its producer.
    GI5a's answer is the same, with no log terms;
  - **D1**: likewise for `integral`;
  - **B2**: a base refusal stays a base refusal.

### 12. Negative controls are non-vacuous

- **Every control in `Ctl35.lean` names its honest twin**, a certificate the run accepts, and
  perturbs one witness.
- **Near-honest forgeries:**
  - **L2** keeps the residue identity true and fails only `checkPrin`'s orders; a guard checks the
    identity holds. Its `u` passes `checkInv`, so it reaches the remainder's run, which refuses (the
    residue `1/2` remains), and `charLog` reports `logPartUnproved`;
  - **L12** (v2) adds `log 0` to an honest log part: the remainder is still `0`, so only `checkInv`
    stands between it and a false `integral`;
  - **L9b** (v2) differs from its twin only in the claimed `m`: `logPartUnproved` against `remainder`;
  - **R5'** (v2) is the review's H-1 certificate: R5's support with `readRes` minus `supported`
    (`readResNS`) cites a divisor of degree `−3`;
  - **L13, L13b, L14** (v3) are the re-review's: half a log part with an honest Hermite witness for
    the remainder under three nilpotency witnesses, the same with the divisor doubled so that the
    residue identity holds (only `checkPrin`'s orders fail), and P7 with an honest remainder witness.
    Each is `logPartUnproved`, never `remainder` or `notElementary`;
  - **L9′** (v3) shows the forged `m` of L9 unobservable in the answer (its twin's answer carries the
    same `(a, pc)`);
  - **FC1b** (v4) is the brief check's: an incomplete fibre whose count `Σ e·f = n` is kept right by
    an imprimitive expansion (`e = 3`); its twin `FW_pic50` passes `checkFibre` (guarded);
  - **R2** zeroes exactly the residue coefficient, and its twin's `q₀ = 1` is guarded;
  - **R3** rationalizes exactly the irrational residue;
  - **R5** passes `checkCurveG` (guarded) and fails only `supported`;
  - **M1**, **M2** flip only the remainder's linear witness;
  - **M5** shows the remainder's own checks refusing a wrong log part with an honest Hermite witness
    (guarded).
- **No control uses an empty or trivially refused certificate.** R4, R7 and R8 drop one witness each
  from an otherwise accepted certificate.

### 13. `ImplSound` and `ImplDecides` (ADR 0034 §7.12; item 13)

- **GI5a does not yet implement a level's questions** (no `Impl`). S3 re-presents it as an instance
  (§Shape). What S3 needs, recorded now:
  - **`ImplSound`:** GI5a's only negative answer is a **checkable negative**: a re-checked
    inconsistency vector on the remainder, with each `u`'s inverse checked (v2: `charLog` is not on
    the answer path; a partial log part leaves residues the remainder's own checks refuse). As an `Impl`, it returns
    `.ans` (re-checked) or `open` (every refusal), **never an explicit `.no`**, so `ImplSound` holds
    trivially;
  - **producers:** they supply witnesses only. No producer output determines a negative. The
    `PCert` producer and the quotient-series helpers sit outside the run;
  - **`ImplExact`/`ImplDecides`:** GI5a makes **no completeness, `unknown`-iff or never-`unknown`
    claim**, so neither is owed now. `ImplDecides` will fail by design on `logPartUnproved` and
    `residuesIrrational` (GI5a returns `open` there). S3's iff would cite G5's and GI5b's questions,
    which is the intended `unknown`;
  - **`PessFaithful`:** the proposed `Pess` of the torsion question (§Shape) is faithful by
    construction ("no multiple of `D` principal" is exactly "the question has no positive answer").
    Its controls (a `D` where it holds, one where it fails) belong to G5's ADR. GI5a's P2 is a
    failing instance (`4·D` principal).

## Stages, estimate, stop triggers

**One stage, GI5a** (2,550–4,550 Lean lines, a guess; v2, review M-1; v3 + GI5-S7b; v4 + GI5-S7c):

| part | lines |
|---|---|
| definitions (Appendix A, verbatim; v2 adds `checkInv`, `ThroughAt`, `Through`, `PessTorsion`; v4 `EmbThrough`, `ListedEmb`) | 350 |
| GI5-S1a (`res_at_fin`, the finite residue reading) | 500–900 |
| GI5-S1b (`res_r_inf` with the value) | 200–400 |
| GI5-S2 (`ldElt` in the realization, from `checkInv`) | 300–500 |
| GI5-S3, S3b, S4, S5, S8 (S5 exhaustive) | 350–700 |
| GI5-S6 (every place through `A`'s witness; irrationality) | 200–350 |
| GI5-S7 (option (a): GI5-S1, `supported`; (ii″e) from GI5-S7c; v3, v4) | 200–400 |
| GI5-S7c (`listedEmb`: ADR 0032's `embOver_badfin`/`embOver_inf` without `NN w`; v4, brief check M-1) | 100–250 |
| GI5-S7b (`remainder r`: `prin_sound`, GI5-S1, `res_logDeriv`; v3, re-review M-1) | 100–200 |
| GI5-S9a, S9b (canonicity through `GReal.complete`) | 250–500 |
| tests (`Test/Adr35Checks.lean`), statement check (`Test/Adr35Statements.lean` + script), lemma-map rows | — |

**Correction (review M-1).** v1's Q1 said that keeping the residue identity and the orders in the run
"costs the GI5-S1 proofs (700–1,300 lines)". That was wrong: GI5-S6 and GI5-S7 use GI5-S1 whichever
way the identity goes. The identity and the orders serve only to route refusals (v2: `charLog`); the
saving from moving them out of the answer path is in the soundness proof's case analysis, not in
lines.

Plus the producer: `prod35.py` and `pcert.py` move to `scripts/gc/` with their self-tests. The
self-tests are run by hand; wiring them into fullsuite needs the lead's sign-off.

**Stop triggers:**
- T1: a statement needs a change;
- T2: GI5-S1a's truncation needs a witness beyond `|ys|` (then the check changes: a definition
  change);
- T3: GI5-S9a or S9b needs more than `GReal.complete` (then F-1, or a weaker statement for sign-off);
- T4: any GI-S statement needs a change;
- T5: the line cap above is exceeded by 50%;
- T6: the tests' memory exceeds the parallel cap (max RSS 4,321 MB now; the cap is 6,144 MB).
- T1's scope includes GI5-S7 (if `supported` and fibre completeness do not give (ii′)/(ii″e), the
  statement or the check changes), GI5-S7b, GI5-S7c, and GI5-D3's routing (signed off).
- **T1 note (v3, re-review H-1).** GI5-S7 is the **second** statement in this ADR whose hypotheses or
  conclusions depend on what a `DPlace` is (an embedding `L →+* Ck⸨t⸩`, not a place: no normalization
  of `t`). The first is GI5-S9b, through F-1. GI5-S7 avoids literal identity of embeddings except in
  `Through` (clauses (i), (iii)) and states (ii′) through orders, which are invariant up to a
  factor; (ii″e) (v4) asserts embeddings that exist, each built from a place through a witness, and
  claims nothing about other `DPlace`s. If its proof needs more (e.g. residues at reparametrized places), that is F-1, and T1.

## Open questions for the lead (v1; answered 2026-11-16; Q1 replaced by the v2 brief)

- **Q1 (Decisions 3).** The residue identity and `checkPrin`'s orders are not needed for soundness.
  They serve characterization (GI5-S5–S7) and canonicity (GI5-S9). Keep them in the trusted run
  (this draft, as instructed), or move them to a separate characterization check? Keeping them costs
  the GI5-S1 proofs (700–1,300 lines); GI5-S9's proof does not use them.
- **Q2.** GI5-S9 is stated for producers sharing the base certificate (`hb`). The cross-base version
  needs residues invariant under reparametrization. Accept `hb` (F-1 recorded), or require the
  stronger statement?
- **Q3.** `GRefuse5.residuesIrrational` carries the place index `A` and `logPartUnproved` the divisor
  `D`. Should `residuesIrrational` also carry the residue value (for GI5b's question), or is the
  index enough, given that the value is recomputable?

## Findings to report (not fixed here; rule 6)

- **ADR 0032's statement-level control table** says that on `y² = x⁶ + 2`, `g = x²/y` has "residues
  `±1/3` at `∞±`". GI5a's residue reading gives **`∓1`** (S1, guarded). A hand check agrees: near
  `∞+`, `x = 1/t`, `y ≈ t⁻³`, so `x²/y·dx ≈ −dt/t`. The integral is `−(1/3) log(y − x³)`: the
  coefficient is `1/3`, the residues are `∓1`. The control's conclusion (an elementary log, no
  antiderivative in `L`) stands. Only the residue values in its text are wrong (a documentation
  erratum for ADR 0032). **Filed** as ADR 0032 Erratum E1 (docs-only; the lead, 2026-11-16).

## Follow-ups

- **F-1:** residue invariance under reparametrization (`res_{σ∘φ} = k·res_φ` for a substitution of
  order `k`): GI5-S9b across base certificates (at `∞`), and GI5-S7 at every place over a listed fibre
  (option (b) of the re-review's H-1, not taken). S9a needs no shared base (v2).
- **F-2:** the spike's `R(Z)` examples (degree-8 residue fields: `ZCert`s and fibre witnesses).
- **F-3:** a Riemann–Roch search for principal multiples (`rr.py`), turning `logPartUnproved` into
  answers when a multiple exists.
- **GI5b** (number-field residues, `NF`) and **G5** (torsion) as recorded; GI5b after the generic
  integrator's constants stage (the lead, 2026-11-16).

## Commands run (2026-11-16)

All from `~/scratch/wt-adr35` (branch `adr35-gi5a`, based on `origin/main` at reservation time, with
`.lake/build` seeded from `wt-gi2` and rebuilt: `lake build`, **4,556 jobs, exit 0**). Re-run for v4
on 2026-11-16 unless marked v1.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr35/Draft.lean` | compiles; **14 `sorry` warnings** (the statements; v3 adds GI5-S7b, v4 GI5-S7c), no error |
| `~/venvs/risch/bin/python -I py/prod35.py ~/scratch/wt-adr35 > prod/Data35.v2.lean; cmp prod/Data35.lean prod/Data35.v3.lean` | exit 0; identical (curve data for `pic5`, `fer`, `pic5c`, `cusp`, `six2`; `ZCert`s for `x⁴ + 1`/`z⁴ + 1`) |
| (v1) `lake env lean prod/Pass1.lean > prod/psi.out`, then `prod35.py … --linv prod/psi.out` | 29 band matrices; 8 `L(D)` certificates with left inverses (unchanged in v2, v3) |
| `~/scratch/adr35/assemble.sh Ctl35.lean && nice -n 19 /usr/bin/time -v lake env lean ~/scratch/adr35/All.lean` | **136 `#guard`s pass** (57 in `Tests.lean`, 79 in `Ctl35.lean`); 14 `sorry` warnings; no error; exit 0; **1:46.7 wall, max RSS 4,425,148 kB = 4,321 MB** |
| `~/venvs/risch/bin/python -I py/pcert.py ~/scratch/wt-adr35` | `pcert self-test passed`, exit 0 (**86 checks**: 14 certificates × 5 fields, 7 degree-0 checks, 4 producer refusals, 5 negative controls for the comparison) |
| `python3 scripts/check_failure_sites.py …` | 20 rows, exit 0 (§7) |
| `python3 scripts/mutate_common.py ~/scratch/adr35/mutants.json --root ~/scratch/wt-adr35` | §8 |

## Appendix A: the Lean draft (`~/scratch/adr35/Draft.lean`, verbatim; draft v4)
```lean
import Risch

/-!
# ADR 0035 draft (GI5a): integration with rational residues on general curves

Appendix A of `notes/decisions/0035-gc-rational-residues.md` (draft v4). Definitions complete;
statements `sorry` (they are the sign-off targets, proved at the build).

* **GI5-D1, residues read off G2's place witnesses:** at every listed place (finite and over `∞`),
  the residue of `r dx` is read from a quotient-series witness (`resFinAt`, `resInfAt`); the
  run computes the values. `readRes` also checks that `r`'s denominator is supported on the
  listed fibres.
* **GI5-D2, the log part:** terms `(a, m, pc)` with `a ∈ ℚ`. The run checks only each `u`'s
  inverse (`checkInv`: `checkPrin`'s product `u·u⁻¹ = δδ'`, so `u ≠ 0`). The remainder
  `g₁ = g − Σ a·u′/u` is **computed by the run** (`ldElt`, `remG`) from `g` and the `u`s, in G1's
  basis. **The characterization check** `charLog` (`checkPrin` in full, with the orders `(u) = m`,
  and the residue identity: the read residues equal `Σ a·m` at every listed place) is consulted
  only after a refusal (v2: review H-2, the lead's decision).
* **GI5-D3, the run `rischGC5`** (a provenance body): ADR 0032's run first. On a residue
  refusal it reads the residues, refuses irrational ones, checks the inverses, and runs ADR 0032's
  run on the computed `g₁`. Answers gate only on `checkInv` and that run. After a refusal,
  `charLog = false` gives `logPartUnproved D`, `charLog = true` gives `remainder r`.
* **GI5-D4, meaning:** `integral` states the certificate's identity in the realization (F3):
  `g = (antiderivative)′ + Σ a·logDeriv(u)` with every `u ≠ 0`; `notElementary` as ADR 0032.
  `GReal.ThroughAt`/`Through`: a place of the realization through a listed witness (for GI5-S6,
  S7).
* **GI5-D5 (for S3/G5; no GI5a statement uses it):** `PessTorsion`, G5's pessimistic answer to the
  torsion question on the cited `D`, over ADR 0029's `wdivFun`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

deriving instance DecidableEq for Mults

/-! ## GI5-D1: residues read at listed places -/

/-- **GI5-D1.** The residue of `r dx` at a listed **finite** place (`x = α + c·tᵉ`), read from the
quotient series `q`. With `φ(r) = num/den`, `o = ord_t den` and `den = tᵒ·D̃` (`D̃(0) ≠ 0`), the
residue is `e·c·[t^{o−e}](num/D̃)`; `q` is checked by `q·D̃ ≡ num` below `o − e + 1 ≤ |ys|`.
`some 0` when `o < e` (no pole of `r dx`); `none` if a check fails. -/
def resFinAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Option PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  if !(decide (o < T)) then none
  else if K < 0 then some 0
  else if decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q dsh) j - lget num j) == 0)
    then some (nred w.μ (pC (w.e : ℚ) * w.c * lget q K.toNat))
    else none

/-- `c^{-1-S}` in `ℚ(θ)`, from `c` and its checked inverse `cinv`. -/
def cPowNeg (w : PlaceW) (S : ℤ) : PQ :=
  if 0 ≤ -1 - S then w.c ^ (-1 - S).toNat else w.cinv ^ (1 + S).toNat

/-- **GI5-D1.** The residue of `r dx` at a listed place **over `∞`** (`t = 1/x = c·sᵉ`), read
from `q` as in `checkResInfAt` (ADR 0032 GI-D2), now with its value: `res_at_inf`'s
`−e·c⁻¹·c^{−S}·[s^{e+eS}](A/Q̃)`. -/
def resInfAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Option PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  if K < 0 then some 0
  else if decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0)
    then some (nred w.μ (pC (-(w.e : ℚ)) * cPowNeg w S * lget q K.toNat))
    else none

/-- **GI5-D1.** The residue witnesses: one quotient series per listed place, in `WSupp` order. -/
structure ResW where
  fin : List (List (List PQ))
  inf : List (List PQ)
deriving Inhabited

/-- Values per listed place (residues in `ℚ(θ)`, or rationals), in `WSupp` order. -/
structure RVals (α : Type) where
  fin : List (List α)
  inf : List α
deriving Inhabited

/-- The listed places as indices `(isInf, fibre, place)`, as ADR 0029's `WSupp.placeAt`. -/
def _root_.Risch.GC.WSupp.idx (s : WSupp) : List (Bool × ℕ × ℕ) :=
  ((List.range s.fins.length).flatMap fun i =>
    (List.range (s.fins.getD i default).places.length).map fun j => (false, i, j)) ++
  (List.range s.inf.places.length).map fun j => (true, 0, j)

def RVals.at {α : Type} [Inhabited α] (v : RVals α) (A : Bool × ℕ × ℕ) : α :=
  if A.1 then v.inf.getD A.2.2 default else (v.fin.getD A.2.1 []).getD A.2.2 default

def _root_.Risch.GC.Mults.at (m : Mults) (A : Bool × ℕ × ℕ) : ℤ :=
  if A.1 then m.inf.getD A.2.2 0 else (m.fin.getD A.2.1 []).getD A.2.2 0

/-- `d` is supported on the listed fibres: `d ≠ 0` and `d ∣ Π πₖ` (for squarefree `d`, every
irreducible factor is a listed `π`). -/
def supported (s : WSupp) (d : PQ) : Bool :=
  d != 0 && piPow (s.fins.map (·.π)) (s.fins.map fun _ => 1) % d == 0

/-- **GI5-D1. The residues of `r dx` at every listed place**, computed by the run from the
witnesses (`none` if a witness fails, the shapes differ, or `r.d` is not supported on the listed
fibres, so that `r` has no pole at an unlisted finite place). -/
def readRes (C : Curve) (c : GCert) (rw : ResW) : Option (RVals PQ) :=
  let R := c.hw.r
  if !(supported c.s R.d) || rw.fin.length != c.s.fins.length ||
      rw.inf.length != c.s.inf.places.length then none
  else do
    let fins ← (c.s.fins.zip rw.fin).mapM fun fq =>
      if fq.2.length != fq.1.places.length then none
      else (fq.1.places.zip fq.2).mapM fun wq => resFinAt C c.B R wq.1 wq.2
    let infs ← (c.s.inf.places.zip rw.inf).mapM fun wq => resInfAt C c.B R wq.1 wq.2
    pure ⟨fins, infs⟩

/-- A residue value is rational: its reduction mod `μ` is a constant. -/
def isRat (μ v : PQ) : Bool := (nred μ v).natDegree == 0

/-- The first listed place whose residue is not rational (computed). -/
def firstIrr (s : WSupp) (v : RVals PQ) : Option (Bool × ℕ × ℕ) :=
  s.idx.find? fun A => !isRat (s.placeAt A).μ (v.at A)

/-- The rational residues. -/
def ratRes (s : WSupp) (v : RVals PQ) : RVals ℚ :=
  ⟨(s.fins.zip v.fin).map (fun fv => (fv.1.places.zip fv.2).map fun wv => (nred wv.1.μ wv.2).coeff 0),
   (s.inf.places.zip v.inf).map fun wv => (nred wv.1.μ wv.2).coeff 0⟩

/-- The least common denominator of the rational residues. -/
def denLcm (ρ : RVals ℚ) : ℕ :=
  (ρ.fin.flatten ++ ρ.inf).foldl (fun a q => Nat.lcm a q.den) 1

/-- **The cited divisor** `D = N·ρ` (integral; `N = denLcm ρ`), computed by the run. -/
def scaleD (N : ℕ) (ρ : RVals ℚ) : Mults :=
  ⟨ρ.fin.map (·.map fun q => (q * (N : ℚ)).num), ρ.inf.map fun q => (q * (N : ℚ)).num⟩

/-! ## GI5-D2: the log part and the remainder -/

/-- **GI5-D2.** A log term `a·log u`: `a ∈ ℚ`, and `u = aElem pc` with divisor `m` (ADR 0029's
`checkPrin` with `mD := m`, `mE := 0`). -/
structure LogTerm where
  a : ℚ
  m : Mults
  pc : PCert
deriving Inhabited

/-- **GI5-D2. What an answer carries of a log term** (v3, re-review L-1): `(a, pc)`, the coefficient
and `u`'s witness, both checked on the answer path (`checkInv` and the remainder's run). The claimed
divisor `m` is read by `charLog` only, after a refusal, so it is not carried (rule 9c). -/
def LogTerm.out (t : LogTerm) : ℚ × PCert := (t.a, t.pc)

/-- The zero multiplicities on a support. -/
def _root_.Risch.GC.Mults.zeroOn (s : WSupp) : Mults :=
  ⟨s.fins.map (fun fw => fw.places.map fun _ => 0), s.inf.places.map fun _ => 0⟩

/-- **GI5-D2. The inverse check (in the run):** `checkPrin`'s support, shapes and product
`u·u⁻¹ = δδ'`, without its order checks. It gives `u ≠ 0` (GI5-S2). -/
def checkInv (C : Curve) (c : GCert) (pc : PCert) : Bool :=
  let n := C.n
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSupp C c.B c.mc c.Bi c.mci c.s &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length &&
  pc.aexp'.length == ps.length &&
  leqN n (prodCoords n c.mc pc.u pc.u') (lscale (δ * δ') c.mc.one)

/-- **GI5-D2. The characterization check** (consulted only after a refusal): every term's divisor
is certified (`checkPrin` in full, so `(u) = m` exactly and the inverse), and the read residues
equal `Σ a·m` at every listed place. `charLog = true` implies every `checkInv` (`checkPrin`
contains its conjuncts). -/
def charLog (C : Curve) (c : GCert) (ρ : RVals ℚ) (ts : List LogTerm) : Bool :=
  ts.all (fun t => checkPrin C c.B c.mc c.Bi c.mci c.s t.m (Mults.zeroOn c.s) t.pc) &&
  c.s.idx.all fun A => ρ.at A == (ts.map fun t => t.a * (t.m.at A : ℚ)).sum

/-- **GI5-D2.** `u′/u` in G1's basis: `u′` by the derivative matrix (`dcoord`, over `δ²E`), times
`u⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (`prodCoords`): coordinates over `δ²·E·δ'`. -/
def ldElt (n : ℕ) (c : GCert) (pc : PCert) : BElt :=
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  ⟨prodCoords n c.mc ((List.range n).map (dcoord n c.dw ⟨pc.u, δ⟩)) pc.u', δ * δ * c.dw.E * δ'⟩

/-- `g − a·e` in the basis (cross-multiplied denominators). -/
def bsub (n : ℕ) (g e : BElt) (a : ℚ) : BElt :=
  ⟨(List.range n).map fun k => lget g.c k * e.d - pC a * lget e.c k * g.d, g.d * e.d⟩

/-- **GI5-D2. The remainder** `g₁ = g − Σ a·u′/u`, computed by the run from the source's basis
coordinates and the log terms' `u`s (rule 9c: no remainder is supplied). -/
def remG (n : ℕ) (c : GCert) (ts : List LogTerm) : BElt :=
  ts.foldl (fun g t => bsub n g (ldElt n c t.pc) t.a) c.g

/-- The remainder as problem data for ADR 0032's run: `Σ gⱼ bⱼ / g.d` in `y`-powers. -/
def toInput (C : Curve) (B : OrderBasis) (g : BElt) : GInput :=
  ⟨C, lsum C.n (fun j => lscale (lget g.c j * denExcept B C.n j) (B.num.getD j [])),
   g.d * denExcept B C.n C.n⟩

/-! ## GI5-D3: the certificate, the answers, the run -/

/-- **GI5-D3.** The remainder's witnesses for ADR 0032's run (its `g` is computed, not supplied). -/
structure RemW where
  hw : HermW
  k : ℕ
  Q : List PQ
  qs : List (List PQ)
  lc : LCert
  lin : LinW
deriving Inhabited

/-- The remainder's certificate: the base's curve witnesses, the computed `g₁`, the remainder's
witnesses. -/
def GCert.withRem (c : GCert) (g : BElt) (w : RemW) : GCert :=
  { c with g := g, hw := w.hw, k := w.k, Q := w.Q, qs := w.qs, lc := w.lc, lin := w.lin }

/-- **GI5-D3. The certificate** (witnesses only, rule 9c): ADR 0032's certificate for `g`; the
residue witnesses; the log terms; the remainder's witnesses. -/
structure GCert5 where
  base : GCert
  rw : ResW
  logs : List LogTerm
  rem : RemW
deriving Inhabited

/-- **GI5-D3.** Refusals. `base` carries ADR 0032's refusals other than the two residue ones;
`remainder` those of ADR 0032's run on the computed remainder. `residuesIrrational` names the
first listed place with an irrational residue; `logPartUnproved` cites the divisor
`D = N·ρ` computed by the run (G5's input). -/
inductive GRefuse5 where
  | base (r : GRefuse)
  | residueCheckFailed
  | residuesIrrational (A : Bool × ℕ × ℕ)
  | logPartUnproved (D : Mults)
  | remainder (r : GRefuse)
deriving DecidableEq, Inhabited

/-- **GI5-D3.** Answers. `integral c ts`: the antiderivative `antider c + Σ a·log u` (`ts = []` on
ADR 0032's path). Each term is `(a, pc)` (`LogTerm.out`; v3, re-review L-1: no unchecked `m`). -/
inductive GResult5 (inp : GInput) where
  | integral (c : GCert) (ts : List (ℚ × PCert))
  | notElementary (c : GCert) (ts : List (ℚ × PCert))
  | refused (r : GRefuse5)
deriving Inhabited

/-- **GI5-D3. The run** (a provenance body, rule 9c; v2). ADR 0032's run on the base certificate;
on a residue refusal: read the residues (computed), refuse an irrational one, check each log term's
inverse (`checkInv`), and run ADR 0032's run on the remainder `g₁` the run computes. Answers gate
only on `checkInv` and that run. **After a refusal** (an inverse fails, or the remainder's run
refuses) the characterization check decides the reason: `charLog = false` gives
`logPartUnproved D` (`D` computed from the read residues), `charLog = true` gives `remainder r`
(the log part is certified complete; the refusal is the remainder producer's). When an inverse
fails, `charLog` is false (it contains `checkInv`). -/
def rischGC5 (prod : GInput → GCert5) (inp : GInput) : GResult5 inp :=
  let c5 := prod inp
  let c := c5.base
  let n := inp.C.n
  match rischGC (fun _ => c) inp with
  | .integral c' => .integral c' []
  | .notElementary c' => .notElementary c' []
  | .refused r =>
    if r = .residueFinite ∨ r = .residueAtInfinity then
      match readRes inp.C c c5.rw with
      | none => .refused .residueCheckFailed
      | some v =>
        match firstIrr c.s v with
        | some A => .refused (.residuesIrrational A)
        | none =>
          let ρ := ratRes c.s v
          let unproved : GResult5 inp := .refused (.logPartUnproved (scaleD (denLcm ρ) ρ))
          if !(c5.logs.all fun t => checkInv inp.C c t.pc) then unproved
          else
            let g₁ := remG n c c5.logs
            match rischGC (fun _ => c.withRem g₁ c5.rem) (toInput inp.C c.B g₁) with
            | .integral c' => .integral c' (c5.logs.map LogTerm.out)
            | .notElementary c' => .notElementary c' (c5.logs.map LogTerm.out)
            | .refused r' => if charLog inp.C c ρ c5.logs then .refused (.remainder r') else unproved
    else .refused (.base r)

/-! ## GI5-D4: meaning -/

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The value of a log term's `u = δₐ⁻¹ Σ uₖ bₖ` in `L`. -/
noncomputable def GReal.uVal (R : GReal inp Ck L) (B : OrderBasis) (s : WSupp) (pc : PCert) : L :=
  R.eVal B ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩

/-- The log part `Σ a·u′/u` in `L` (terms `(a, pc)`). -/
noncomputable def GReal.logPart (R : GReal inp Ck L) (c : GCert) (ts : List (ℚ × PCert)) : L :=
  (ts.map fun t => algebraMap ℚ L t.1 * Differential.logDeriv (R.uVal c.B c.s t.2)).sum

/-- **GI5-D4. A place of the realization through the listed place `A`'s witness**, under the
embedding `θ ↦ Ck` (`θ` a root of the witness's `μ`): G2's expansion at the witness, composed with
`phiInf` over `∞` (as ADR 0032's `GReal.Fam` and GI5-S1a/b's `hp`). -/
def GReal.ThroughAt [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (A : Bool × ℕ × ℕ) (θ : Ck)
    (hθ : (CPolynomial.toPoly (s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L) :
    Prop :=
  ∃ (_ : Fact (Irreducible (CPolynomial.toPoly (s.placeAt A).μ))),
    if A.1 then
      ∃ ε : FF inp.C.atInf →+* LaurentSeries (Kμ (s.placeAt A).μ),
        IsExpansion inp.C.atInf (s.placeAt A) (RingEquiv.refl _) ε ∧
        p.φ.comp R.toFF =
          ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom
    else
      ∃ ε : FF inp.C →+* LaurentSeries (Kμ (s.placeAt A).μ),
        IsExpansion inp.C (s.placeAt A) (RingEquiv.refl _) ε ∧
        p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε

/-- **GI5-D4.** `p` goes through `A`'s witness under some embedding. -/
def GReal.Through [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (A : Bool × ℕ × ℕ) (p : DPlace Ck L) : Prop :=
  ∃ θ hθ, R.ThroughAt s A θ hθ p

/-- **GI5-D4.** `n` distinct embeddings of `L` over `τ`, each a substitution `lsub` after a place
through a listed witness (the embedding form (ii″e), v4: brief check M-1). -/
def GReal.EmbThrough [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (τ : R.Kx →+* LaurentSeries Ck) : Prop :=
  ∃ σ : Fin inp.C.n → (L →+* LaurentSeries Ck), Function.Injective σ ∧
    (∀ i, (σ i).comp (algebraMap R.Kx L) = τ) ∧
    ∀ i, ∃ A ∈ s.idx, ∃ q : DPlace Ck L, R.Through s A q ∧
      ∃ (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k), σ i = (lsub l hl k hk).comp q.φ

/-- **GI5-D4. (ii″e)** over every root of every listed finite fibre and over `∞`: some `K > 0` and
`EmbThrough` over `τ_fin α K` (resp. `τ_inf K`). -/
def GReal.ListedEmb [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp) : Prop :=
  (∀ fw ∈ s.fins, ∀ α ∈ rootsπ Ck fw, ∃ (K : ℕ) (hK : 0 < K), R.EmbThrough s (R.τfin α K hK)) ∧
    ∃ (K : ℕ) (hK : 0 < K), R.EmbThrough s (R.τinf K hK)

/-- **GI5-D4. What an answer means** (F3: the certificate's identity read through the realization).
`integral c ts`: every `u ≠ 0` and `g = (antider c)′ + Σ a·u′/u`. `notElementary`: no elementary
integral, new constants allowed. Refusals claim nothing (their data are characterized by GI5-S5–S7). -/
def GResult5.Holds (R : GReal inp Ck L) : GResult5 inp → Prop
  | .integral c ts =>
      (∀ t ∈ ts, R.uVal c.B c.s t.2 ≠ 0) ∧ R.gVal = (R.antider c)′ + R.logPart c ts
  | .notElementary _ _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-! ## Statements for sign-off (GI5-S1–S9) -/

/-- **GI5-S1a. The residue read at a listed finite place is the residue** at every place of the
realization through the witness (`θ` a root of `μ`; `ε` G2's expansion). -/
theorem GReal.res_fin_read (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck inp.C B π w)
    {ε : FF inp.C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resFinAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by
  sorry

/-- **GI5-S1b. The residue read at a listed place over `∞` is the residue** (ADR 0032's
`res_r_inf`, with a value). -/
theorem GReal.res_inf_read (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) (hn : 0 < inp.C.n) {Bi : OrderBasis}
    {r : BElt} (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (pc : PlaceCheck inp.C.atInf Bi pX w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resInfAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by
  sorry

/-- **GI5-S2. A log term with a checked inverse is a logarithmic derivative:** `u ≠ 0` and `ldElt`
evaluates to `u′/u` in every realization (v2: from `checkInv`, the run's check; `checkPrin`
contains it). -/
theorem GReal.ldElt_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {pc : PCert}
    (hp : checkInv inp.C c pc = true) :
    R.uVal c.B c.s pc ≠ 0 ∧
      R.eVal c.B (ldElt inp.C.n c pc) = Differential.logDeriv (R.uVal c.B c.s pc) := by
  sorry

/-- **GI5-S3. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC5_sound (prod : GInput → GCert5) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5 prod inp).Holds R := by
  sorry

/-- **GI5-S3b. An `integral` answer is an elementary integral** (new constants allowed): the
meaning's identity with `u ≠ 0` and `a ∈ ℚ` (for S3's `pos`, and GI5-S8's proof; v2, review M-2). -/
theorem GResult5.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    (h : (GResult5.integral (inp := inp) c ts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  sorry

/-- **GI5-S4. Conservativity:** where ADR 0032's run answers, GI5a gives the same answer with no
log terms. -/
theorem rischGC5_conservative (prod : GInput → GCert5) (inp : GInput) (c : GCert) :
    (rischGC (fun i => (prod i).base) inp = .integral c → rischGC5 prod inp = .integral c []) ∧
    (rischGC (fun i => (prod i).base) inp = .notElementary c →
      rischGC5 prod inp = .notElementary c []) := by
  sorry

/-- **GI5-S5. Every exit, exactly** (in the run's order; v2: exhaustive, review M-2, and the H-2
routing). `inv`: every log term's inverse checks; `run₁`: ADR 0032's run on the computed remainder.
`logPartUnproved` and `remainder` are told apart by the characterization check `charLog` only. -/
theorem rischGC5_iff (prod : GInput → GCert5) (inp : GInput) :
    let c5 := prod inp
    let c := c5.base
    let base := rischGC (fun _ => c) inp
    let resid := base = .refused .residueFinite ∨ base = .refused .residueAtInfinity
    let inv := c5.logs.all fun t => checkInv inp.C c t.pc
    let g₁ := remG inp.C.n c c5.logs
    let run₁ := rischGC (fun _ => c.withRem g₁ c5.rem) (toInput inp.C c.B g₁)
    let ok := fun v => readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = none
    (∀ r, rischGC5 prod inp = .refused (.base r) ↔
      base = .refused r ∧ r ≠ .residueFinite ∧ r ≠ .residueAtInfinity) ∧
    (rischGC5 prod inp = .refused .residueCheckFailed ↔ resid ∧ readRes inp.C c c5.rw = none) ∧
    (∀ A, rischGC5 prod inp = .refused (.residuesIrrational A) ↔
      resid ∧ ∃ v, readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = some A) ∧
    (∀ D, rischGC5 prod inp = .refused (.logPartUnproved D) ↔
      resid ∧ ∃ v, ok v ∧ D = scaleD (denLcm (ratRes c.s v)) (ratRes c.s v) ∧
        (inv = false ∨ ((∃ r', run₁ = .refused r') ∧ charLog inp.C c (ratRes c.s v) c5.logs = false))) ∧
    (∀ r, rischGC5 prod inp = .refused (.remainder r) ↔
      resid ∧ ∃ v, ok v ∧ inv = true ∧ run₁ = .refused r ∧
        charLog inp.C c (ratRes c.s v) c5.logs = true) ∧
    (∀ c' ts, rischGC5 prod inp = .integral c' ts ↔
      (ts = [] ∧ base = .integral c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .integral c')) ∧
    (∀ c' ts, rischGC5 prod inp = .notElementary c' ts ↔
      (ts = [] ∧ base = .notElementary c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .notElementary c')) := by
  sorry

/-- **GI5-S6. An irrational residue, characterized** (v2, for GI5b: the value at every place
through `A`'s witness). The run read the value `v` at `A` (recomputable from `f` and the
witnesses), `v` is irrational mod `μ`, and at **every** place of the realization through `A`'s
witness (under the embedding `θ`), the residue of `g dx` is `v(θ)`; so some residue is not in
`ℚ`. -/
theorem rischGC5_irrational (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ)
    (h : rischGC5 prod inp = .refused (.residuesIrrational A)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ vs v, readRes inp.C (prod inp).base (prod inp).rw = some vs ∧ v = vs.at A ∧
      A ∈ s.idx ∧ isRat (s.placeAt A).μ v = false ∧
      (∀ (θ : Ck) (hθ : (CPolynomial.toPoly (s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ) ∧
      ∃ p : DPlace Ck L, p.res R.gVal ∉ Set.range (algebraMap ℚ Ck) := by
  sorry

/-- **GI5-S7c. (ii″e), stated once under `checkCurveG`** (v4: brief check M-1). For every
listed finite fibre, every root `α` of its `π`, and `∞`: `K > 0` and `n` injective embeddings of
`L` over `τ_fin α K` (resp. `τ_inf K`), each `lsub ∘ q.φ` with `q` through a listed witness. It is a
fact about the checked support, not about an exit; GI5-S7 and GI5-S7b cite it. Proof: ADR 0032's
`GReal.embOver_badfin`/`embOver_inf` (`Risch/GCInt/GIS4.lean`) without their `NN w` conjunct,
with each `exists_witnessedPlace` place shown `Through` its index. -/
theorem GReal.listedEmb (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) : R.ListedEmb c.s := by
  sorry

/-- **GI5-S7. The cited divisor of `logPartUnproved`, characterized semantically** (v3, re-review
H-1 option (a): no clause asks a `DPlace` to be literally a witness's expansion unless it says so).
In every realization, with `N > 0` (the run's `denLcm`):
(i) at every listed place `A` and every place `p` through `A`'s witness, `D(A) = N·res_p(g dx)`;
(ii′) at every place over no listed finite fibre and not over `∞` (`p.φ(x)` has no pole, and
`p.φ(π(x))` has order `0` for every listed `π`), `res_p(g dx) = 0` (`readRes`'s `supported`, and
`checkMaxAt`);
(ii″e) `R.ListedEmb s` (v4, brief check M-1): over every root of every listed finite fibre and over
`∞`, `n` injective embeddings over `τ`, each `lsub ∘ q.φ` with `q` through a listed witness
(GI5-S7c `GReal.listedEmb`; the run has passed ADR 0032's `checkCurveG` on this support);
(iii) at every place through a listed witness, `res_p(g dx)` is rational.
So `D` is `N` times `g`'s residue divisor on the listed places, a function of `g` (rule 9c), and no
residue lies over an unlisted fibre. Residues at places over a listed fibre that are not literally
through a witness (a reparametrized `DPlace`) are not stated: that is F-1. -/
theorem rischGC5_unproved (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (D : Mults)
    (h : rischGC5 prod inp = .refused (.logPartUnproved D)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ N : ℕ, 0 < N ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        ((D.at A : ℤ) : Ck) = (N : Ck) * p.res R.gVal) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) := by
  sorry

/-- **GI5-S7b. A `remainder r` refusal has a complete log part** (v3, re-review M-1). In every
realization: every `u ≠ 0`; at every place `p` through a listed witness,
`res_p(g dx) = Σ aₜ·ord_p(uₜ)` (so `g₁ = g − Σ a·u′/u` has no residue there, by
`DPlace.res_logDeriv`); and at every place over no listed fibre and not over `∞`,
`res_p(g dx) = 0` (as GI5-S7 (ii′)); and (ii″e) `R.ListedEmb s` (GI5-S7c). So the refusal is the remainder producer's, and `remainder r`
cites no question honestly (§Shape). -/
theorem rischGC5_remainder (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5 prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let c := (prod inp).base
    let s := c.s
    let ts := (prod inp).logs
    (∀ t ∈ ts, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal = (ts.map fun t => (t.a : Ck) * ((p.φ (R.uVal c.B s t.pc)).order : Ck)).sum) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  sorry

/-- **GI5-S8. Consistency:** two producers never give `integral` and `notElementary` on one input. -/
theorem rischGC5_consistent (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) : False := by
  sorry

/-- **GI5-S9a. The log part is canonical for `integral` answers** (rule 9c; v2, review L-1: no
shared base needed). Two producers whose runs answer `integral` give the same log part in every
realization. -/
theorem rischGC5_logPart_canonical_int (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .integral c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  sorry

/-- **GI5-S9b. The log part is canonical for `notElementary` answers** (rule 9c), for producers
whose base certificates list the same witnesses over `∞` (`hb`, narrowed in v2 to the field the
proof uses: ADR 0032's family `GReal.Fam` reads only `s.inf.places`). The cross-base version is
F-1. Mixed pairs are excluded by GI5-S8. -/
theorem rischGC5_logPart_canonical_ne (p₁ p₂ : GInput → GCert5) (inp : GInput)
    (hb : (p₁ inp).base.s.inf.places = (p₂ inp).base.s.inf.places) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .notElementary c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  sorry

/-! ## GI5-D5 (for S3 and G5; no GI5a statement uses it) -/

/-- **GI5-D5. G5's pessimistic answer to the torsion question on the cited `D`** (§Shape): no
positive multiple of the divisor `wdivFun C s D` (ADR 0029's witnessed divisor) is principal.
Realization-independent: a statement about `FF C`. -/
def PessTorsion (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (D : Mults) : Prop :=
  ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ (E : Divisor C) (a : FF C),
    ⇑E = (fun P => (k : ℤ) * wdivFun C s D P) ∧ PrincipalRel C E 0 a

end Risch.GCInt
```

## Appendix B: the tests (`~/scratch/adr35/Tests.lean`, `Ctl35.lean`, verbatim)
Compiled appended to Appendix A, after the producer's data `prod/Data35.lean` and `prod/Linv35W.lean` (`~/scratch/adr35/py/prod35.py`, two passes; untrusted, 1,100 lines of literals, not reproduced here). Assembly: `~/scratch/adr35/assemble.sh Ctl35.lean`.

### Tests.lean

```lean
/-! # ADR 0035 draft, Appendix B: tests (`#guard`s; curve data from `py/prod35.py`, untrusted) -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Untrusted producers (Lean, for the tests)

The quotient series at places over `∞` and the linear solve are ADR 0032's (`Test/Adr32Checks.lean`,
`qProd`, `solveLin`), copied. The finite-place quotient series `qFin` is new; it inverts `D̃(0)`
in `ℚ(θ)` by the extended Euclidean algorithm (`invMod`). -/

def qProd5 (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  let d0inv : ℚ := ((lget den 0).coeff 0)⁻¹
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget den (k - i)).sum
    q ++ [nred w.μ (pC d0inv * (lget num k - acc))]) []

/-- `a⁻¹ mod μ` by the extended Euclidean algorithm (untrusted; `0` if `a ≡ 0`). -/
def invMod (μ a : PQ) : PQ :=
  let rec go : ℕ → PQ → PQ → PQ → PQ → PQ
    | 0, _, _, _, _ => 0
    | k + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0.natDegree = 0 then nred μ (pC ((r0.coeff 0)⁻¹) * s0) else 0)
      else let q := r0 / r1; go k r1 (r0 - q * r1) s1 (s0 - q * s1)
  go (μ.natDegree + 3) μ (nred μ a) 0 1

def qFin (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  let d0 := nred w.μ (lget dsh 0)
  let inv : PQ := if d0.natDegree = 0 then pC ((d0.coeff 0)⁻¹) else invMod w.μ d0
  if K < 0 then [] else
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget dsh (k - i)).sum
    q ++ [nred w.μ (inv * (lget num k - acc))]) []

def solveLin5 (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let deg := (rhs ++ cols.flatten).foldl (fun a p => max a (p.natDegree + 1)) 1
  let rowsIdx := (List.range n).flatMap fun k => (List.range deg).map fun m => (k, m)
  let nr := rowsIdx.length
  let nc := cols.length
  let rows : List (List ℚ) := (List.range nr).map fun r =>
    let (k, m) := rowsIdx.getD r (0, 0)
    (cols.map fun col => (lget col k).coeff m) ++ [(lget rhs k).coeff m] ++
      (List.range nr).map fun r' => if r = r' then 1 else 0
  let step := fun (st : List (List ℚ) × List (ℕ × ℕ) × ℕ) (col : ℕ) =>
    let (rs, piv, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, piv, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, piv ++ [(r0, col)], r0 + 1)
  let (rs, piv, rk) := (List.range nc).foldl step (rows, [], 0)
  match (List.range rs.length).find? (fun i => rk ≤ i ∧ (rs.getD i []).getD nc 0 ≠ 0) with
  | some i =>
    let lamFlat := ((rs.getD i []).drop (nc + 1))
    .incons ((List.range n).map fun k => (List.range deg).map fun m => lamFlat.getD (k * deg + m) 0)
  | none =>
    .sol ((List.range nc).map fun col =>
      match piv.find? (fun pc => pc.2 = col) with
      | some (r, _) => (rs.getD r []).getD nc 0
      | none => 0)

/-- The residue witnesses for a certificate's remainder `c.hw.r`. -/
def mkRW (C : Curve) (c : GCert) : ResW :=
  ⟨c.s.fins.map (fun fw => fw.places.map (qFin C c.B c.hw.r)),
   c.s.inf.places.map (qProd5 C c.B c.hw.r)⟩

/-- Fill in a certificate's `qs` and linear witness (ADR 0032's `finish2`). -/
def finishG (C : Curve) (c : GCert) : GCert :=
  let c := { c with qs := c.s.inf.places.map fun w => qProd5 C c.B c.hw.r w }
  { c with lin := solveLin5 C.n c }

/-- The remainder's witnesses, finished against the remainder the run computes. -/
def finishRem (C : Curve) (c : GCert) (ts : List LogTerm) (w : RemW) : RemW :=
  let c1 := finishG C (c.withRem (remG C.n c ts) w)
  { w with qs := c1.qs, lin := c1.lin }

/-- A GI5a certificate whose base Hermite remainder is `g` itself (`h = 0`, Bézout pair `s, t`),
with computed residue witnesses and a finished remainder. -/
def mk5 (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm) (w : RemW) : GCert5 :=
  let c := finishG C { base with g := g, hw := ⟨⟨[], 1⟩, g, s, t⟩, k := 1, Q := [] }
  ⟨c, mkRW C c, ts, finishRem C c ts w⟩

/-- A result's tag (for the guards). -/
def tag5 {inp : GInput} : GResult5 inp → String
  | .integral _ ts => s!"integral/{ts.length}"
  | .notElementary _ ts => s!"notElementary/{ts.length}"
  | .refused (.base r) => s!"base {repr r}"
  | .refused .residueCheckFailed => "residueCheckFailed"
  | .refused (.residuesIrrational A) => s!"irrational {A}"
  | .refused (.logPartUnproved D) => s!"unproved {D.fin} {D.inf}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- The rational residues the run reads (for the guards). -/
def resRead (C : Curve) (c5 : GCert5) : Option (List (List ℚ) × List ℚ) :=
  (readRes C c5.base c5.rw).map fun v => let ρ := ratRes c5.base.s v; (ρ.fin, ρ.inf)

/-! ## Bézout pairs (sympy, untrusted) -/

def BZs_x : PQ := ofList [(0 : ℚ)]
def BZt_x : PQ := ofList [(1 : ℚ)]
def BZs_3xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/12 : ℚ)]
def BZt_3xEp : PQ := ofList [(1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/12 : ℚ)]
def BZs_xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEp : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_3Ep : PQ := ofList [(1/3 : ℚ)]
def BZt_3Ep : PQ := ofList [(0 : ℚ), (-1/12 : ℚ)]
def BZs_Ep : PQ := ofList [(1 : ℚ)]
def BZt_Ep : PQ := ofList [(0 : ℚ), (-1/4 : ℚ)]
def BZs_xEf : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEf : PQ := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_Ef : PQ := ofList [(-1 : ℚ)]
def BZt_Ef : PQ := ofList [(0 : ℚ), (1/4 : ℚ)]

/-! ## The Picard curve `y³ = x⁴ + 1` (fibres `x`, `x⁴ + 1`; the rational place at `∞`) -/

def Ep : PQ := ofList [(1 : ℚ), 0, 0, 0, 1]

/-- `E·bᵢ′ = Σ Mᵢₖ bₖ` on the power basis: `y′ = (4x³/3)·y/(x⁴ + 1)`. -/
def DWp : DerivW := ⟨Ep, [[0, 0, 0], [0, pC (4/3) * pX ^ 3, 0], [0, 0, pC (8/3) * pX ^ 3]]⟩

/-- `−f + (y/3)·f_y = x⁴ + 1` (fibres `[x, x⁴ + 1]`, exponents `[0, 1]`). -/
def COVp : CoverW := ⟨[0, 1], [pC (-1)], [0, pC (1/3)]⟩

def baseP : GCert :=
  { a := IA_pic5, irr := IC_pic5, B := B_pic5, mc := MC_pic5, Bi := Bi_pic5, mci := MCi_pic5,
    s := S_pic5, A := (true, 0, 0), cov := COVp, dw := DWp, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = p01 + p0w − 3·∞`: `u = x`, `u⁻¹ = 1/x`. -/
def PCx : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
def Mx : Mults := ⟨[[1, 1], [0]], [-3]⟩
/-- `(y − 1) = 4·p01 − 4·∞` (order 4 in `Pic⁰`): `u⁻¹ = (y² + y + 1)/x⁴`. -/
def PCy1 : PCert := ⟨[pC (-1), 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
def My1 : Mults := ⟨[[4, 0], [0]], [-4]⟩

def Tx : LogTerm := ⟨1, Mx, PCx⟩
def Ty1q : LogTerm := ⟨1/4, My1, PCy1⟩

/-- The remainder `0`: `h = 0`, `r = 0`, `L(0)`. -/
def RZp : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_p5_zero, .sol []⟩

/-- **P1.** `∫ dx/x = log x`. -/
def INp1 : GInput := ⟨C_pic5, [1], pX⟩
def Gp1 : BElt := ⟨[1, 0, 0], pX⟩
def CEp1 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [Tx] RZp

/-- **P2.** `∫ (1/4)·(y − 1)′/(y − 1) = (1/4)·log(y − 1)`: `g = (E + y + y²)/(3xE)`; the divisor
`p01 − ∞` has order 4 (its principal multiple `(y − 1)` is exhibited). -/
def INp2 : GInput := ⟨C_pic5, [Ep, 1, 1], pC 3 * pX * Ep⟩
def Gp2 : BElt := ⟨[Ep, 1, 1], pC 3 * pX * Ep⟩
def CEp2 : GCert5 := mk5 C_pic5 baseP Gp2 BZs_3xEp BZt_3xEp [Ty1q] RZp

/-- **P3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `(xy)′` goes through ADR 0032's linear system
(`D∞ = 7·∞`). -/
def G3c : PQ := ofList [3, 0, 0, 0, 7]
def INp3 : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3c], pC 3 * pX * Ep⟩
def Gp3 : BElt := ⟨[pC 3 * Ep, pX * G3c, 0], pC 3 * pX * Ep⟩
def RWp3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3c, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3c ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3 : GCert5 := mk5 C_pic5 baseP Gp3 BZs_3xEp BZt_3xEp [Tx] RWp3

/-- **P3b.** `1/x + y(7x⁴ + 6)/(3E) = 1/x + (xy)′ + 1/y²` (this draft's first P3, with the numerator
of `(xy)′` on `y³ = x⁴ + 2` copied by mistake): the remainder `(xy)′ + dx/y²` (`dx/y²` holomorphic)
fails the system, and the run answers `notElementary`, which is true. -/
def G3b : PQ := ofList [6, 0, 0, 0, 7]
def INp3b : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3b], pC 3 * pX * Ep⟩
def Gp3b : BElt := ⟨[pC 3 * Ep, pX * G3b, 0], pC 3 * pX * Ep⟩
def RWp3b : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3b, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3b ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3b : GCert5 := mk5 C_pic5 baseP Gp3b BZs_3xEp BZt_3xEp [Tx] RWp3b

/-- **P4.** `1/x + 1/y`: the log part `log x` is exhibited; the remainder `1/y = y²/E` (a
holomorphic differential) fails ADR 0032's system: `notElementary`. -/
def INp4 : GInput := ⟨C_pic5, [Ep, 0, pX], pX * Ep⟩
def Gp4 : BElt := ⟨[Ep, 0, pX], pX * Ep⟩
def RWp4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, 0, 1], Ep⟩, BZs_Ep, BZt_Ep⟩, 3, [Ep, 0, 0], [], LCL_p5_zero, .sol []⟩
def CEp4 : GCert5 := mk5 C_pic5 baseP Gp4 BZs_xEp BZt_xEp [Tx] RWp4

/-- **P5.** Two log terms: `∫ (2/x − (1/2)(y − 1)′/(y − 1)) = 2 log x − (1/2) log(y − 1)`;
`g = (4E − 2y − 2y²)/(3xE)`. Residues `0` at `p01`, `2` at `p0w`, `−4` at `∞`. -/
def INp5 : GInput := ⟨C_pic5, [pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Gp5 : BElt := ⟨[pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Ty1h : LogTerm := ⟨-1/2, My1, PCy1⟩
def Tx2 : LogTerm := ⟨2, Mx, PCx⟩
def CEp5 : GCert5 := mk5 C_pic5 baseP Gp5 BZs_3xEp BZt_3xEp [Tx2, Ty1h] RZp

/-- **P6.** `y/x`: residue `θ` (a cube root of unity) at `p0w`: `residuesIrrational` (GI5b). -/
def INp6 : GInput := ⟨C_pic5, [0, 1], pX⟩
def Gp6 : BElt := ⟨[0, 1, 0], pX⟩
def CEp6 : GCert5 := mk5 C_pic5 baseP Gp6 BZs_x BZt_x [] RZp

/-- **P7.** `1/x` with no log part: `logPartUnproved`, citing `D = p01 + p0w − 3·∞`. -/
def CEp7 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [] RZp

/-- **P8 (conservativity).** `1/y = y²/E`, residue-free: ADR 0032's run answers `notElementary`
through its producer; GI5a's answer is the same, with no log terms. -/
def INp8 : GInput := ⟨C_pic5, [0, 0, 1], Ep⟩
def Gp8 : BElt := ⟨[0, 0, 1], Ep⟩
def baseP8 : GCert := finishG C_pic5
  { baseP with g := Gp8, hw := ⟨⟨[], 1⟩, Gp8, BZs_Ep, BZt_Ep⟩, k := 3, Q := [Ep, 0, 0], lc := LCL_p5_zero }
def CEp8 : GCert5 := ⟨baseP8, default, [], default⟩

/-! ## `x⁴ + y⁴ = 1` (fibres `x − 1`, `x + 1`, `x² + 1`, `x`; `∞` with residue field `ℚ(ζ₈)`) -/

def Ef : PQ := ofList [(-1 : ℚ), 0, 0, 0, 1]

/-- `y′ = x³·y/(x⁴ − 1)`. -/
def DWf : DerivW := ⟨Ef, [[0, 0, 0, 0], [0, pX ^ 3, 0, 0], [0, 0, pC 2 * pX ^ 3, 0], [0, 0, 0, pC 3 * pX ^ 3]]⟩

/-- `f − (y/4)·f_y = x⁴ − 1 = (x − 1)(x + 1)(x² + 1)`. -/
def COVf : CoverW := ⟨[1, 1, 1, 0], [1], [0, pC (-1/4)]⟩

def baseF : GCert :=
  { a := IA_fer, irr := IC_fer, B := B_fer, mc := MC_fer, Bi := Bi_fer, mci := MCi_fer,
    s := S_fer, A := (false, 0, 0), cov := COVf, dw := DWf, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = f01 + f0m + f0i − ∞` (the place at `∞` has degree 4). -/
def PCxf : PCert := ⟨[pX, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]⟩
def Mxf : Mults := ⟨[[0], [0], [0], [1, 1, 1]], [-1]⟩
/-- `(y − 1) = 4·f01 − ∞`: `u⁻¹ = −(y³ + y² + y + 1)/x⁴`. -/
def PCy1f : PCert := ⟨[pC (-1), 1, 0, 0], [0, 0, 0, 0], [pC (-1), pC (-1), pC (-1), pC (-1)], [0, 0, 0, 4]⟩
def My1f : Mults := ⟨[[0], [0], [0], [4, 0, 0]], [-1]⟩

def RZf : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_f_zero, .sol []⟩

/-- **F1.** `∫ (y − 1)′/(y − 1) = log(y − 1)`: `g = (Ef − y − y² − y³)/(x·Ef)`. -/
def INf1 : GInput := ⟨C_fer, [Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def Gf1 : BElt := ⟨[Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def CEf1 : GCert5 := mk5 C_fer baseF Gf1 BZs_xEf BZt_xEf [⟨1, My1f, PCy1f⟩] RZf

/-- **F2.** `∫ dx/x = log x` (residue `1` at three places over `x = 0`, `−1` at `∞`). -/
def INf2 : GInput := ⟨C_fer, [1], pX⟩
def Gf2 : BElt := ⟨[1, 0, 0, 0], pX⟩
def CEf2 : GCert5 := mk5 C_fer baseF Gf2 BZs_x BZt_x [⟨1, Mxf, PCxf⟩] RZf

/-- **F3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `y(2x⁴ − 1)/Ef` (`D∞ = 2·∞`). -/
def G3f : PQ := ofList [-1, 0, 0, 0, 2]
def INf3 : GInput := ⟨C_fer, [Ef, pX * G3f], pX * Ef⟩
def Gf3 : BElt := ⟨[Ef, pX * G3f, 0, 0], pX * Ef⟩
def RWf3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3f, 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4,
  [-(G3f ^ 4), 0, 0, 0], [], LCL_f_2inf, .sol []⟩
def CEf3 : GCert5 := mk5 C_fer baseF Gf3 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf3

/-- **F4.** `1/x + 1/y³`: the remainder `−y/Ef` (`dx/y³`, holomorphic) fails the system:
`notElementary`. -/
def INf4 : GInput := ⟨C_fer, [Ef, -pX], pX * Ef⟩
def Gf4 : BElt := ⟨[Ef, -pX, 0, 0], pX * Ef⟩
def RWf4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, pC (-1), 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4, [pC (-1), 0, 0, 0], [],
  LCL_f_zero, .sol []⟩
def CEf4 : GCert5 := mk5 C_fer baseF Gf4 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf4

/-- **F5.** `∫ ((1/4)(y − 1)′/(y − 1) − 1/x) = (1/4) log(y − 1) − log x`: residue `3/4` at `∞`. -/
def INf5 : GInput := ⟨C_fer, [pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def Gf5 : BElt := ⟨[pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def CEf5 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [⟨1/4, My1f, PCy1f⟩, ⟨-1, Mxf, PCxf⟩] RZf

/-- **F6.** `y/x`: residue `θ` (`θ² = −1`) at `f0i`: `residuesIrrational`. -/
def INf6 : GInput := ⟨C_fer, [0, 1], pX⟩
def Gf6 : BElt := ⟨[0, 1, 0, 0], pX⟩
def CEf6 : GCert5 := mk5 C_fer baseF Gf6 BZs_x BZt_x [] RZf

/-- **F7.** F5's integrand with no log part: `logPartUnproved` cites `D = 4·ρ` (`N = 4`). -/
def CEf7 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [] RZf

/-! ## Curve-level checks -/

#guard checkCurveG INp1 baseP
#guard checkCurveG INf1 baseF
#guard checkDeriv C_pic5 B_pic5 DWp
#guard checkDeriv C_fer B_fer DWf
#guard checkPrin C_pic5 B_pic5 MC_pic5 Bi_pic5 MCi_pic5 S_pic5 Mx (Mults.zeroOn S_pic5) PCx
#guard checkPrin C_pic5 B_pic5 MC_pic5 Bi_pic5 MCi_pic5 S_pic5 My1 (Mults.zeroOn S_pic5) PCy1
#guard checkPrin C_fer B_fer MC_fer Bi_fer MCi_fer S_fer Mxf (Mults.zeroOn S_fer) PCxf
#guard checkPrin C_fer B_fer MC_fer Bi_fer MCi_fer S_fer My1f (Mults.zeroOn S_fer) PCy1f

/-! ## Honest inputs: the residues read, and the answers -/

#guard resRead C_pic5 CEp1 = some ([[1, 1], [0]], [-3])
#guard resRead C_pic5 CEp2 = some ([[1, 0], [0]], [-1])
#guard resRead C_pic5 CEp5 = some ([[0, 2], [0]], [-4])
#guard resRead C_fer CEf1 = some ([[0], [0], [0], [4, 0, 0]], [-1])
#guard resRead C_fer CEf5 = some ([[0], [0], [0], [0, -1, -1]], [3/4])

#guard tag5 (rischGC5 (fun _ => CEp1) INp1) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEp2) INp2) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEp3) INp3) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEp3b) INp3b) = "notElementary/1"
#guard tag5 (rischGC5 (fun _ => CEp4) INp4) = "notElementary/1"
#guard tag5 (rischGC5 (fun _ => CEp5) INp5) = "integral/2"
#guard tag5 (rischGC5 (fun _ => CEp6) INp6) = "irrational (false, (0, 1))"
#guard tag5 (rischGC5 (fun _ => CEp7) INp1) = "unproved [[1, 1], [0]] [-3]"
#guard tag5 (rischGC5 (fun _ => CEf1) INf1) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEf2) INf2) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEf3) INf3) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEf4) INf4) = "notElementary/1"
#guard tag5 (rischGC5 (fun _ => CEf5) INf5) = "integral/2"
#guard tag5 (rischGC5 (fun _ => CEf6) INf6) = "irrational (false, (3, 2))"
#guard tag5 (rischGC5 (fun _ => CEf7) INf5) = "unproved [[0], [0], [0], [0, -4, -4]] [3]"

-- ADR 0032's run alone refuses every log case (`residueFinite`).
#guard (match rischGC (fun _ => CEp1.base) INp1 with | .refused .residueFinite => true | _ => false)
#guard (match rischGC (fun _ => CEf3.base) INf3 with | .refused .residueFinite => true | _ => false)

-- The computed remainder of P1 and F1 is `0` (all coordinates), of P3 `(xy)′`.
#guard (remG 3 CEp1.base CEp1.logs).c.all (· == 0)
#guard (remG 4 CEf1.base CEf1.logs).c.all (· == 0)
#guard (remG 3 CEp3.base CEp3.logs).c.getD 0 1 == 0

/-! ## Conservativity (CLAUDE.md item 11's shape): ADR 0032's answer through its producer -/

#guard (match rischGC (fun _ => CEp8.base) INp8 with | .notElementary _ => true | _ => false)
#guard tag5 (rischGC5 (fun _ => CEp8) INp8) = "notElementary/0"

/-! ## Ramified places, a non-power basis, two places at `∞`, `c ≠ 1` at `∞` -/

/-- **P9.** `∫ (4/3)x³/(x⁴ + 1) = log y`: residue `1` at the ramified place over `x⁴ + 1` (`e = 3`),
`−4` at `∞`; `(y) = p4 − 4·∞`, `u⁻¹ = y²/(x⁴ + 1)`. -/
def INp9 : GInput := ⟨C_pic5, [pC (4/3) * pX ^ 3], Ep⟩
def Gp9 : BElt := ⟨[pC (4/3) * pX ^ 3, 0, 0], Ep⟩
def PCy : PCert := ⟨[0, 1, 0], [0, 0], [0, 0, 1], [0, 1]⟩
def My : Mults := ⟨[[0, 0], [1]], [-4]⟩
def CEp9 : GCert5 := mk5 C_pic5 baseP Gp9 BZs_Ep BZt_Ep [⟨1, My, PCy⟩] RZp

/-- **F8.** `∫ x³/(x⁴ − 1) = log y` on `x⁴ + y⁴ = 1`: residue `1` at the three ramified places
(`e = 4`) over `x − 1`, `x + 1`, `x² + 1`; `u⁻¹ = −y³/(x⁴ − 1)`. -/
def INf8 : GInput := ⟨C_fer, [pX ^ 3], Ef⟩
def Gf8 : BElt := ⟨[pX ^ 3, 0, 0, 0], Ef⟩
def PCyf : PCert := ⟨[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, pC (-1)], [1, 1, 1, 0]⟩
def Myf : Mults := ⟨[[1], [1], [1], [0, 0, 0]], [-1]⟩
def CEf8 : GCert5 := mk5 C_fer baseF Gf8 BZs_Ef BZt_Ef [⟨1, Myf, PCyf⟩] RZf

/-- **The cusp `y² = x³`** (genus 0; G1's basis `{1, y/x}`, not the power basis). `(y/x)′ = (1/(2x))·(y/x)`;
`−f + (y/2)·f_y = x³`. **C1.** `∫ dx/x = log x`: residue `2` at the ramified place over `0` (`e = 2`). -/
def DWc : DerivW := ⟨pC 2 * pX, [[0, 0], [0, 1]]⟩
def COVc : CoverW := ⟨[3, 0, 0], [pC (-1)], [0, pC (1/2)]⟩
def baseC : GCert :=
  { a := IA_cusp, irr := IC_cusp, B := B_cusp, mc := MC_cusp, Bi := Bi_cusp, mci := MCi_cusp,
    s := S_cusp, A := (false, 0, 0), cov := COVc, dw := DWc, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }
def INc1 : GInput := ⟨C_cusp, [1], pX⟩
def Gc1 : BElt := ⟨[1, 0], pX⟩
def CEc1 : GCert5 := mk5 C_cusp baseC Gc1 BZs_x BZt_x
  [⟨1, ⟨[[2], [0, 0], [0]], [-2]⟩, ⟨[pX, 0], [0, 0, 0], [1, 0], [1, 0, 0]⟩⟩]
  ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_c5_zero, .sol []⟩

/-- **`y² = x⁶ + 2`** (ADR 0032's; two rational places at `∞`). **S1.** `x²/y = −(1/3)·(y − x³)′/(y − x³)`:
no finite residues (ADR 0032's `checkNil` passes, `k = 2`), residues `∓1` at `∞±`: ADR 0032 refuses
`residueAtInfinity`; GI5a answers `−(1/3)·log(y − x³)` (`y − x³` a unit, `(y − x³)(y + x³) = 2`). -/
def E6 : PQ := ofList [(2 : ℚ), 0, 0, 0, 0, 0, 1]
def DW6 : DerivW := ⟨E6, [[0, 0], [0, pC 3 * pX ^ 5]]⟩
def COV6 : CoverW := ⟨[1], [pC (-1)], [0, pC (1/2)]⟩
def base6 : GCert :=
  { a := IA_six2, irr := IC_six2, B := B_six2, mc := MC_six2, Bi := Bi_six2, mci := MCi_six2,
    s := S_six2, A := (true, 0, 0), cov := COV6, dw := DW6, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }
def INs1 : GInput := ⟨C_six2, [0, pX ^ 2], E6⟩
def Gs1 : BElt := ⟨[0, pX ^ 2], E6⟩
def Ts1 : LogTerm := ⟨-1/3, ⟨[[0]], [3, -3]⟩, ⟨[-(pX ^ 3), 1], [0], [pC (1/2) * pX ^ 3, pC (1/2)], [0]⟩⟩
def RZ6 : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_s2_zero, .sol []⟩
def CEs1 : GCert5 :=
  let c := finishG C_six2 { base6 with g := Gs1, hw := ⟨⟨[], 1⟩, Gs1, pC (1/2), pC (-1/12) * pX⟩, k := 2, Q := [pX ^ 4, 0] }
  ⟨c, mkRW C_six2 c, [Ts1], finishRem C_six2 c [Ts1] RZ6⟩

/-- **PC1.** P1 on the Picard curve with the place at `∞` witnessed with `c = 8` (`resInfAt`'s unit
`c^{−1−S}` through `cinv`). -/
def basePc : GCert :=
  { baseP with a := IA_pic5c, irr := IC_pic5c, B := B_pic5c, mc := MC_pic5c, Bi := Bi_pic5c, mci := MCi_pic5c, s := S_pic5c }
def INpc1 : GInput := ⟨C_pic5c, [1], pX⟩
def CEpc1 : GCert5 := mk5 C_pic5c basePc Gp1 BZs_x BZt_x [Tx]
  ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_p5c_zero, .sol []⟩

#guard checkCurveG INc1 baseC
#guard checkCurveG INs1 base6
#guard checkCurveG INpc1 basePc
#guard checkDeriv C_cusp B_cusp DWc
#guard checkDeriv C_six2 B_six2 DW6
#guard resRead C_pic5 CEp9 = some ([[0, 0], [1]], [-4])
#guard resRead C_fer CEf8 = some ([[1], [1], [1], [0, 0, 0]], [-1])
#guard resRead C_cusp CEc1 = some ([[2], [0, 0], [0]], [-2])
#guard resRead C_six2 CEs1 = some ([[0]], [-1, 1])
#guard resRead C_pic5c CEpc1 = some ([[1, 1], [0]], [-3])
#guard (match rischGC (fun _ => CEs1.base) INs1 with | .refused .residueAtInfinity => true | _ => false)
#guard tag5 (rischGC5 (fun _ => CEp9) INp9) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEf8) INf8) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEc1) INc1) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEs1) INs1) = "integral/1"
#guard tag5 (rischGC5 (fun _ => CEpc1) INpc1) = "integral/1"


/-- **C2.** `∫ dx/(x(x − 1)) = log(x − 1) − log x` on the cusp: two terms; residue `0` at `∞` (no pole
of `r dx` there: `resInfAt`'s `K < 0` branch). -/
def INc2 : GInput := ⟨C_cusp, [1], pX ^ 2 - pX⟩
def Gc2 : BElt := ⟨[1, 0], pX ^ 2 - pX⟩
def LogXm1c : LogTerm := ⟨1, ⟨[[0], [1, 1], [0]], [-2]⟩, ⟨[pX - 1, 0], [0, 0, 0], [1, 0], [0, 1, 0]⟩⟩
def LogXc : LogTerm := ⟨-1, ⟨[[2], [0, 0], [0]], [-2]⟩, ⟨[pX, 0], [0, 0, 0], [1, 0], [1, 0, 0]⟩⟩
def CEc2 : GCert5 := mk5 C_cusp baseC Gc2 (pC (-4)) (pC 2 * pX - 1) [LogXm1c, LogXc]
  ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_c5_zero, .sol []⟩

/-- **C3.** `∫ (1/x + 1 + y′) = x + y + log x` on the cusp: a nonzero remainder `1 + (3/2)·(y/x)` on the
non-power basis, with a `b₀`-coordinate (`toInput`'s `denExcept B n 0 = x`), through `L(3·∞)`. -/
def INc3 : GInput := ⟨C_cusp, [1 + pX, pC (3/2)], pX⟩
def Gc3 : BElt := ⟨[1 + pX, pC (3/2) * pX], pX⟩
def CEc3 : GCert5 := mk5 C_cusp baseC Gc3 BZs_x BZt_x [⟨1, ⟨[[2], [0, 0], [0]], [-2]⟩, ⟨[pX, 0], [0, 0, 0], [1, 0], [1, 0, 0]⟩⟩]
  ⟨⟨⟨[], 1⟩, ⟨[1, pC (3/2)], 1⟩, 1, 0⟩, 1, [1, pC (3/2)], [], LCL_c5_3inf, .sol []⟩

#guard resRead C_cusp CEc2 = some ([[-2], [1, 1], [0]], [0])
#guard tag5 (rischGC5 (fun _ => CEc2) INc2) = "integral/2"
#guard resRead C_cusp CEc3 = some ([[2], [0, 0], [0]], [-2])
#guard tag5 (rischGC5 (fun _ => CEc3) INc3) = "integral/1"

/-- **C4.** `∫ dx/(x(x² − 2)) = −(1/2) log x + (1/4) log(x² − 2)` on the cusp: residue `1/4` at the
degree-4 place over `x² − 2`; at `∞` no pole of `r dx` (`resInfAt`'s `K < 0` branch, `K = −2`). -/
def INc4 : GInput := ⟨C_cusp, [1], pX ^ 3 - pC 2 * pX⟩
def Gc4 : BElt := ⟨[1, 0], pX ^ 3 - pC 2 * pX⟩
def CEc4 : GCert5 := mk5 C_cusp baseC Gc4 (pC (-9/8) * pX) (pC (3/8) * pX ^ 2 - pC (1/2))
  [⟨-1/2, ⟨[[2], [0, 0], [0]], [-2]⟩, ⟨[pX, 0], [0, 0, 0], [1, 0], [1, 0, 0]⟩⟩,
   ⟨1/4, ⟨[[0], [0, 0], [1]], [-4]⟩, ⟨[pX ^ 2 - pC 2, 0], [0, 0, 0], [1, 0], [0, 0, 1]⟩⟩]
  ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_c5_zero, .sol []⟩
#guard resRead C_cusp CEc4 = some ([[-1], [0, 0], [1/4]], [0])
#guard tag5 (rischGC5 (fun _ => CEc4) INc4) = "integral/2"

end Risch.GCInt
```

### Ctl35.lean (controls and forgeries)

```lean
/-! # ADR 0035 draft, Appendix B: controls and forgeries (rules 9, 9b; checklist items 2, 3, 12)

Each control names its honest twin (an accepted certificate it perturbs), so its failure is connected
to what it tests (item 12). -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Residue witnesses (GI5-D1) -/

/-- R1: P1's witness at `p01` emptied. Twin: `CEp1` (reads residue `1` there). -/
def CEr1 : GCert5 := { CEp1 with rw := { CEp1.rw with fin := [[[], [1]], [[]]] } }
#guard tag5 (rischGC5 (fun _ => CEr1) INp1) = "residueCheckFailed"

/-- R2 (forgery: zero the residue). `q₀ = 0` at `p01`, claiming residue `0` where it is `1`; with the
log part dropped, a passing witness would send `1/x` to the remainder. The quotient is unique
(`D̃(0) ≠ 0`), so `q·D̃ ≡ num` fails. Twin: `CEp1`. -/
def CEr2 : GCert5 := { CEp1 with rw := { CEp1.rw with fin := [[[0], [1]], [[]]] }, logs := [] }
#guard (CEp1.rw.fin.getD 0 []).getD 0 [] = [1]
#guard tag5 (rischGC5 (fun _ => CEr2) INp1) = "residueCheckFailed"

/-- R3 (forgery: hide the irrational residue). P6's `θ` at `p0w` replaced by the rational `1`.
Twin: `CEp6` (reads `θ`). -/
def CEr3 : GCert5 := { CEp6 with rw := { CEp6.rw with fin := [[[1], [1]], [[]]] } }
#guard tag5 (rischGC5 (fun _ => CEr3) INp6) = "residueCheckFailed"

/-- R4: a residue witness missing at `∞`. Twin: `CEp1`. -/
def CEr4 : GCert5 := { CEp1 with rw := { CEp1.rw with inf := [] } }
#guard tag5 (rischGC5 (fun _ => CEr4) INp1) = "residueCheckFailed"

/-- R5 (forgery: an unlisted pole). The fibre `x` (where `1/x` has its poles) left out of the support
(and the cover's exponents adjusted): the curve still checks, but `r.d = x` is not supported on the
listed fibres, so no residue there can be hidden. Twin: `CEp1`. -/
def S_pic5_no0 : WSupp := ⟨[FW_pic51], FWi_pic5⟩
def baseP_no0 : GCert := { baseP with s := S_pic5_no0, cov := ⟨[1], [pC (-1)], [0, pC (1/3)]⟩ }
def CEr5 : GCert5 := mk5 C_pic5 baseP_no0 Gp1 BZs_x BZt_x [] RZp
#guard checkCurveG INp1 baseP_no0
#guard !supported S_pic5_no0 pX
#guard supported S_pic5 pX
#guard tag5 (rischGC5 (fun _ => CEr5) INp1) = "residueCheckFailed"
-- v2 (review L-2): `p % 0 = 0` on this toolchain, so `supported`'s `d != 0` is what refuses `d = 0`
#guard (pX % (0 : PQ)) == 0
#guard supported S_pic5 0 == false

/-- R5' (v2, the review's H-1 demonstration, permanent): `readRes` **without** `supported` (mutant R1)
reads R5's certificate and would cite `D = −3·∞`, of degree `−3`, not `1/x`'s residue divisor
`p01 + p0w − 3·∞` (P7). GI5-S7 (ii) excludes it: `1/x` has residues at the unlisted fibre's places. -/
def readResNS (C : Curve) (c : GCert) (rw : ResW) : Option (RVals PQ) :=
  let R := c.hw.r
  if rw.fin.length != c.s.fins.length || rw.inf.length != c.s.inf.places.length then none
  else do
    let fins ← (c.s.fins.zip rw.fin).mapM fun fq =>
      if fq.2.length != fq.1.places.length then none
      else (fq.1.places.zip fq.2).mapM fun wq => resFinAt C c.B R wq.1 wq.2
    let infs ← (c.s.inf.places.zip rw.inf).mapM fun wq => resInfAt C c.B R wq.1 wq.2
    pure ⟨fins, infs⟩
#guard ((readResNS C_pic5 CEr5.base CEr5.rw).map fun v =>
  let ρ := ratRes CEr5.base.s v; let D := scaleD (denLcm ρ) ρ; (D.fin, D.inf)) == some ([[0]], [-3])
#guard (readRes C_pic5 CEr5.base CEr5.rw).isNone

/-- R6: the residue at infinity is read with its value: P1's `−3` at `∞` (the unit `−e·c^{−1−S}`).
A witness at `∞` scaled by 2 is refused. Twin: `CEp1`. -/
def CEr6 : GCert5 :=
  { CEp1 with rw := { CEp1.rw with inf := CEp1.rw.inf.map (·.map (pC 2 * ·)) } }
#guard tag5 (rischGC5 (fun _ => CEr6) INp1) = "residueCheckFailed"

/-! ## Log terms (GI5-D2) -/

/-- L1: the wrong coefficient (`2·log x` for `1/x`): the residue identity fails. Twin: `CEp1`. -/
def CEl1 : GCert5 := { CEp1 with logs := [⟨2, Mx, PCx⟩] }
#guard tag5 (rischGC5 (fun _ => CEl1) INp1) = "unproved [[1, 1], [0]] [-3]"

/-- L2 (forgery near the honest certificate). `m = 2·(x)` with `a = 1/2`: the residue identity holds
(`(1/2)·2 = 1`), but `u = x` does not have divisor `2·(x)`, so `checkPrin` refuses. Twin: `CEp1`. -/
def M2x : Mults := ⟨[[2, 2], [0]], [-6]⟩
def CEl2 : GCert5 := { CEp1 with logs := [⟨1/2, M2x, PCx⟩] }
#guard S_pic5.idx.all fun A =>
  (ratRes S_pic5 ((readRes C_pic5 CEp1.base CEp1.rw).getD default)).at A == (1/2 : ℚ) * (M2x.at A : ℚ)
#guard !checkPrin C_pic5 B_pic5 MC_pic5 Bi_pic5 MCi_pic5 S_pic5 M2x (Mults.zeroOn S_pic5) PCx
#guard tag5 (rischGC5 (fun _ => CEl2) INp1) = "unproved [[1, 1], [0]] [-3]"

/-- L3 (degenerate witness: `u = 0`). The meaning would read `logDeriv 0 = 0`; the run's inverse
check `checkInv` (`u·u⁻¹ = δδ'`) refuses it. Twin: `CEp1`. -/
def CEl3 : GCert5 := { CEp1 with logs := [⟨1, Mx, ⟨[0, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩⟩] }
#guard tag5 (rischGC5 (fun _ => CEl3) INp1) = "unproved [[1, 1], [0]] [-3]"
#guard !checkInv C_pic5 baseP (CEl3.logs.headD default).pc
#guard checkInv C_pic5 baseP PCx

/-- L12 (v2, forgery: `log 0` beside an honest log part). `log x + 1·log 0` for `1/x`: the zero `u`
contributes `ldElt = 0`, so the remainder is still `0` and, without `checkInv`, the run would answer
`integral` with a term whose meaning is false (`u ≠ 0`). `checkInv` refuses it, and `charLog` is
false. Twin: `CEp1`. -/
def CEl12 : GCert5 := { CEp1 with logs := CEp1.logs ++ CEl3.logs }
#guard (remG 3 CEl12.base CEl12.logs).c.all (· == 0)
#guard tag5 (rischGC5 (fun _ => CEl12) INp1) = "unproved [[1, 1], [0]] [-3]"

/-- L4: a wrong inverse witness (`u⁻¹ = (1 + y)/x`): `checkInv` refuses. Twin: `CEp1`. -/
def CEl4 : GCert5 := { CEp1 with logs := [⟨1, Mx, ⟨[pX, 0, 0], [0, 0], [1, 1, 0], [1, 0]⟩⟩] }
#guard tag5 (rischGC5 (fun _ => CEl4) INp1) = "unproved [[1, 1], [0]] [-3]"
#guard !checkInv C_pic5 baseP (CEl4.logs.headD default).pc

/-- L5 (another honest decomposition, canonicity): `(1/2)·log x²` for `1/x`. Accepted, with the
remainder `0`, as `log x` (GI5-S9's content on one input). -/
def CEl5 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [⟨1/2, M2x, ⟨[pX ^ 2, 0, 0], [0, 0], [1, 0, 0], [2, 0]⟩⟩] RZp
#guard tag5 (rischGC5 (fun _ => CEl5) INp1) = "integral/1"
#guard (remG 3 CEl5.base CEl5.logs).c.all (· == 0)

/-- L6 (degenerate witnesses accepted harmlessly): a zero coefficient, and a constant `u` with
`m = 0` (`5·log 1`). Twin: `CEp1`. -/
def CEl6 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x
  [Tx, ⟨0, Mx, PCx⟩, ⟨5, Mults.zeroOn S_pic5, ⟨[1, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩⟩] RZp
#guard tag5 (rischGC5 (fun _ => CEl6) INp1) = "integral/3"
#guard (remG 3 CEl6.base CEl6.logs).c.all (· == 0)

/-- L7 (the whole log part, or no `notElementary`): P4 without its log part is refused, not answered.
Twin: `CEp4` (`notElementary`). -/
def CEl7 : GCert5 := mk5 C_pic5 baseP Gp4 BZs_xEp BZt_xEp [] RWp4
#guard tag5 (rischGC5 (fun _ => CEl7) INp4) = "unproved [[1, 1], [0]] [-3]"

/-- L8: half the log part (`(1/2)·log x` for `1/x`): refused (the residues are not removed). -/
def CEl8 : GCert5 := { CEp1 with logs := [⟨1/2, Mx, PCx⟩] }
#guard tag5 (rischGC5 (fun _ => CEl8) INp1) = "unproved [[1, 1], [0]] [-3]"

/-- L9: on `x⁴ + y⁴ = 1`, `log(y − 1)` with the divisor of `x` claimed (shapes agree; `checkPrin`
refuses). **v2 (H-2): `integral/1`** (v1: `unproved [[0], [0], [0], [4, 0, 0]] [-1]`). The answers
gate only on `checkInv` and the remainder's run; `u = y − 1` has a checked inverse and the remainder
is `0`, so `integral` is true; only the claimed `m` was wrong, and `m` is read by `charLog` only
(v3: and the answer no longer carries it, L9′).
Twin: `CEf1`. -/
def CEl9 : GCert5 := { CEf1 with logs := [⟨1, Mxf, PCy1f⟩] }
#guard tag5 (rischGC5 (fun _ => CEl9) INf1) = "integral/1"
#guard !checkPrin C_fer B_fer MC_fer Bi_fer MCi_fer S_fer Mxf (Mults.zeroOn S_fer) PCy1f

/-- L9′ (v3, re-review L-1: answers carry `(a, pc)` only). L9's answer and its twin `CEf1`'s (the
divisor right) carry the same terms: the forged `m` is not observable in an answer. -/
def outKey {inp : GInput} : GResult5 inp → List (ℚ × List PQ × List ℕ × List PQ × List ℕ)
  | .integral _ ts | .notElementary _ ts => ts.map fun t => (t.1, t.2.u, t.2.aexp, t.2.u', t.2.aexp')
  | .refused _ => []
#guard outKey (rischGC5 (fun _ => CEl9) INf1) == outKey (rischGC5 (fun _ => CEf1) INf1)
#guard outKey (rischGC5 (fun _ => CEl9) INf1) == [(1, PCy1f.u, PCy1f.aexp, PCy1f.u', PCy1f.aexp')]
#guard !(Mxf.fin == (CEf1.logs.head!).m.fin)
#guard (outKey (rischGC5 (fun _ => CEp2) INp2)).map (·.1) == [1/4]

/-- L9b (v2: `charLog`'s orders decide the refusal reason). L9's certificate with the remainder's
Hermite witness dropped: the remainder's run refuses, and `charLog` is false (the orders), so
`logPartUnproved`. Twin: the same forgery on `CEf1` (the divisor right): `remainder`. -/
def CEl9b : GCert5 := { CEl9 with rem := { CEl9.rem with hw := default } }
def CEf1b : GCert5 := { CEf1 with rem := { CEf1.rem with hw := default } }
#guard tag5 (rischGC5 (fun _ => CEl9b) INf1) = "unproved [[0], [0], [0], [4, 0, 0]] [-1]"
#guard tag5 (rischGC5 (fun _ => CEf1b) INf1) = "remainder Risch.GCInt.GRefuse.hermiteRejected"

/-! ## The remainder (GI5-D2/D3: ADR 0032's run on the computed `g₁`) -/

/-- M1 (forgery: integral for a non-elementary remainder). P4 with `sol [0]`. Twin: `CEp4`. -/
def CEm1 : GCert5 := { CEp4 with rem := { CEp4.rem with lin := .sol [0] } }
#guard tag5 (rischGC5 (fun _ => CEm1) INp4) = "remainder Risch.GCInt.GRefuse.linRejected"

/-- M2 (forgery: notElementary for an elementary remainder). P1 with an inconsistency vector.
Twin: `CEp1`. -/
def CEm2 : GCert5 := { CEp1 with rem := { CEp1.rem with lin := .incons [[1], [0], [0]] } }
#guard tag5 (rischGC5 (fun _ => CEm2) INp1) = "remainder Risch.GCInt.GRefuse.linRejected"

/-- M3: the remainder's Hermite witness perturbed (P3's `r₁` numerator `+1`). Twin: `CEp3`. -/
def CEm3 : GCert5 := { CEp3 with rem := { CEp3.rem with
  hw := { CEp3.rem.hw with r := ⟨[0, G3c + 1, 0], pC 3 * Ep⟩ } } }
#guard tag5 (rischGC5 (fun _ => CEm3) INp3) = "remainder Risch.GCInt.GRefuse.hermiteRejected"

/-- M4: P3's remainder against `L(0)` instead of `L(7·∞)` (the computed `D∞`). Twin: `CEp3`. -/
def CEm4 : GCert5 := { CEp3 with rem := { CEp3.rem with lc := LCL_p5_zero } }
#guard tag5 (rischGC5 (fun _ => CEm4) INp3) = "remainder Risch.GCInt.GRefuse.boundRejected"

/-! M5 (the residue identity is not the only guard): with the log part `(1/2)·log x` *and* the
residue identity skipped (simulated by running ADR 0032's run on the computed remainder directly,
with an honest Hermite witness `r₁ = 1/(2x)`), the remainder has residues and is refused there
(`residueFinite`). -/
def LH : List LogTerm := [⟨1/2, Mx, PCx⟩]
def RWm5 : RemW := { CEp1.rem with hw := ⟨⟨[], 1⟩, ⟨[pC (1/2), 0, 0], pX⟩, 0, 1⟩ }
#guard (match rischGC (fun _ => CEp1.base.withRem (remG 3 CEp1.base LH) RWm5)
    (toInput C_pic5 B_pic5 (remG 3 CEp1.base LH)) with
  | .refused .residueFinite => true | _ => false)
#guard checkHerm C_pic5 B_pic5 DWp (remG 3 CEp1.base LH) RWm5.hw

/-! ## Base refusals pass through (GI5-S5's first clause) -/

/-! B1: the source check fails (the integrand `2/x` against P1's certificate): `base sourceMismatch`. -/
#guard tag5 (rischGC5 (fun _ => CEp1) ⟨C_pic5, [2], pX⟩) = "base Risch.GCInt.GRefuse.sourceMismatch"

/-- B2: a residue-free input whose base linear witness is forged: `base linRejected`, never the
residue path. Twin: `CEp8`. -/
def CEb2 : GCert5 := { CEp8 with base := { CEp8.base with lin := .sol [1] } }
#guard tag5 (rischGC5 (fun _ => CEb2) INp8) = "base Risch.GCInt.GRefuse.linRejected"

/-! ## Degenerate inputs (checklist item 2) -/

/-- D1: `g = 0`: ADR 0032's path, `integral` with antiderivative `0`, no log terms. -/
def INz : GInput := ⟨C_pic5, [], 1⟩
def baseZ : GCert := { baseP with g := ⟨[], 1⟩, hw := ⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, k := 1, Q := [], lc := LCL_p5_zero }
def CEz : GCert5 := ⟨finishG C_pic5 baseZ, default, [], default⟩
#guard tag5 (rischGC5 (fun _ => CEz) INz) = "integral/0"

/-- D2: all residues zero but ADR 0032's nilpotency witness wrong (`k = 1`): the residue path reads
`ρ = 0`, the empty log part passes, and the remainder (`g` itself, with a correct witness) answers.
Twin: `CEp8`. -/
def CEd2 : GCert5 := mk5 C_pic5 baseP Gp8 BZs_Ep BZt_Ep [] RWp4
#guard resRead C_pic5 CEd2 = some ([[0, 0], [0]], [0])
#guard tag5 (rischGC5 (fun _ => CEd2) INp8) = "notElementary/0"

/-! D3: `denLcm` and `scaleD` on fractional residues (F7: `N = 4`). -/
#guard denLcm ⟨[[0], [0], [0], [0, -1, -1]], [3/4]⟩ = 4
#guard scaleD 4 ⟨[[0], [0], [0], [0, -1, -1]], [3/4]⟩ = ⟨[[0], [0], [0], [0, -4, -4]], [3]⟩

/-! D4: `isRat` on `ℚ(θ)`: `θ` mod `θ² + θ + 1` is irrational, `θ³` mod `θ² + θ + 1` (`= 1`) rational. -/
#guard !isRat (ofList [1, 1, 1]) pX
#guard isRat (ofList [1, 1, 1]) (pX ^ 3)

/-- R7: P6's finite residue witnesses dropped (`rw.fin = []`), hiding the irrational residue.
Twin: `CEp6`. -/
def CEr7 : GCert5 := { CEp6 with rw := { CEp6.rw with fin := [] } }
#guard tag5 (rischGC5 (fun _ => CEr7) INp6) = "residueCheckFailed"

/-- R8: P6's fibre `x` with one witness short (the place `p0w`, where the residue is irrational).
Twin: `CEp6`. -/
def CEr8 : GCert5 := { CEp6 with rw := { CEp6.rw with fin := [[(CEp6.rw.fin.getD 0 []).getD 0 []],
  CEp6.rw.fin.getD 1 []] } }
#guard tag5 (rischGC5 (fun _ => CEr8) INp6) = "residueCheckFailed"

/-- L10 (a `u` with a denominator, honest): `−log(1/x)` for `1/x` (`u = 1/x`: `δ = x`,
`u⁻¹ = x`). Exercises `ldElt`'s `δ`. -/
def CEl10 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x
  [⟨-1, ⟨[[-1, -1], [0]], [3]⟩, ⟨[1, 0, 0], [1, 0], [pX, 0, 0], [0, 0]⟩⟩] RZp
#guard tag5 (rischGC5 (fun _ => CEl10) INp1) = "integral/1"
#guard (remG 3 CEl10.base CEl10.logs).c.all (· == 0)

/-! D5 (outside the call-site shape): `resFinAt` on elements that are not Hermite remainders (`r.d`
not squarefree): `1/x²` has residue `0` at `p01`, `(1 + x)/x²` residue `1`. -/
def Rq1 : BElt := ⟨[1, 0, 0], pX ^ 2⟩
def Rq2 : BElt := ⟨[1 + pX, 0, 0], pX ^ 2⟩
#guard resFinAt C_pic5 B_pic5 Rq1 PW_pic5_p01 (qFin C_pic5 B_pic5 Rq1 PW_pic5_p01) == some 0
#guard resFinAt C_pic5 B_pic5 Rq2 PW_pic5_p01 (qFin C_pic5 B_pic5 Rq2 PW_pic5_p01) == some 1

/-! D6: `resFinAt` with `r.d = 0` at the cusp's ramified place (`e = 2`): `none`, whatever `q`
(the run never reaches it: ADR 0032's Bézout pair forces `r.d ≠ 0`). -/
#guard resFinAt C_cusp B_cusp ⟨[], 0⟩ PW_cusp_c0 (List.replicate 30 1) == none

/-! D7 (truncation): a witness too short for the pole order reads nothing. At `p01` with `ys` cut to
one term, `(1 + x)/x²` needs `t¹` (`K = 1 ≥ |ys|`); at `∞` with `ys = []`, `1/x` needs `K ≥ 0`. -/
def PW01t : PlaceW := { PW_pic5_p01 with ys := [1] }
def PWinft : PlaceW := { PW_pic5_pinf with ys := [] }
#guard resFinAt C_pic5 B_pic5 Rq2 PW01t (qFin C_pic5 B_pic5 Rq2 PW01t) == none
#guard resInfAt C_pic5 B_pic5 Gp1 PWinft (qProd5 C_pic5 B_pic5 Gp1 PWinft) == none

/-! D8: `scaleD` scales the places at `∞` (`(1/2)·4 = 2`, not `num (1/2) = 1`). -/
#guard scaleD 4 ⟨[[1/4]], [1/2]⟩ = ⟨[[1]], [2]⟩

/-- L11 (a mismatch only at `∞`): S1 with the wrong sign (`+(1/3)·log(y − x³)`): the finite residues
(none) agree, the two places at `∞` do not. Twin: `CEs1`. -/
def CEl11 : GCert5 := { CEs1 with logs := [{ Ts1 with a := 1/3 }] }
#guard tag5 (rischGC5 (fun _ => CEl11) INs1) = "unproved [[0]] [-1, 1]"


/-! ### The re-review's forgeries (v3; rule 9b: permanent tests; `~/scratch/review-adr35v2/src/Rev3.lean`) -/

/-- L13: half of `log x` for P4's `1/x + 1/y`, with an honest Hermite witness for the remainder and
three nilpotency witnesses (the honest shape and two forged). The remainder keeps the residue `1/2`,
so its run refuses, and `charLog` is false: `logPartUnproved` every time (never `remainder`, never
`notElementary`). Twin: `CEp4` (`notElementary/1`). -/
def LHalf : List LogTerm := [⟨1/2, Mx, PCx⟩]
def g1half : BElt := remG 3 CEp4.base LHalf
def rHalf : BElt := ⟨[pC (1/2) * Ep, 0, pX], pX * Ep⟩
def RWh (k : ℕ) (Q : List PQ) : RemW :=
  { CEp4.rem with hw := ⟨⟨[], 1⟩, rHalf, BZs_xEp, BZt_xEp⟩, k := k, Q := Q }
def CEhalf (k : ℕ) (Q : List PQ) : GCert5 :=
  { CEp4 with logs := LHalf, rem := finishRem C_pic5 CEp4.base LHalf (RWh k Q) }
#guard checkHerm C_pic5 B_pic5 DWp g1half (RWh 3 []).hw
#guard tag5 (rischGC5 (fun _ => CEhalf 3 [Ep, 0, 0]) INp4) = "unproved [[1, 1], [0]] [-3]"
#guard tag5 (rischGC5 (fun _ => CEhalf 1 [0, 0, 0]) INp4) = "unproved [[1, 1], [0]] [-3]"
#guard tag5 (rischGC5 (fun _ => CEhalf 0 [1, 0, 0]) INp4) = "unproved [[1, 1], [0]] [-3]"
#guard tag5 (rischGC5 (fun _ => CEp4) INp4) = "notElementary/1"

/-- L13b: the same half log part with the divisor claimed doubled (`m = 2·(x)`), so that the residue
identity `ρ = a·m` holds; `checkPrin`'s orders refuse `m`, so `charLog` is false:
`logPartUnproved`. -/
def LHalf2 : List LogTerm := [⟨1/2, ⟨[[2, 2], [0]], [-6]⟩, PCx⟩]
def CEhalf2 : GCert5 :=
  { CEp4 with logs := LHalf2, rem := finishRem C_pic5 CEp4.base LHalf2 (RWh 3 [Ep, 0, 0]) }
#guard tag5 (rischGC5 (fun _ => CEhalf2) INp4) = "unproved [[1, 1], [0]] [-3]"
#guard !charLog C_pic5 CEp4.base
  (ratRes CEp4.base.s ((readRes C_pic5 CEp4.base CEp4.rw).getD default)) LHalf2

/-- L14: P7 (`1/x`, no log part) with an honest Hermite witness for the remainder: the same reason
as with the draft's witness (v1's split was steerable: `hermiteRejected` vs `residueFinite`). -/
def CEp7h : GCert5 :=
  { CEp7 with rem := { CEp7.rem with hw := ⟨⟨[], 1⟩, Gp1, BZs_x, BZt_x⟩, k := 1, Q := [] } }
#guard tag5 (rischGC5 (fun _ => CEp7h) INp1) = tag5 (rischGC5 (fun _ => CEp7) INp1)
#guard tag5 (rischGC5 (fun _ => CEp7h) INp1) = "unproved [[1, 1], [0]] [-3]"


/-- FC1 (v3; GI5-S7c's (ii″e) statement-level control: fibre completeness). The Picard support's fibre
`x` with the place `p0w` dropped (`p01` alone) fails `checkFibre` (so `checkCurveG`): the support
cannot omit a place over a listed fibre, which (ii″e) needs. Twin: `FW_pic50`. -/
def FW_pic50miss : FibreW := ⟨FW_pic50.π, [PW_pic5_p01], []⟩
#guard checkFibre C_pic5 B_pic5 FW_pic50
#guard !checkFibre C_pic5 B_pic5 FW_pic50miss

/-- FC1b (v4; brief check L-1, the review's `Rev4.lean`, rule 9b): an adversarial twin of FC1 that
keeps the count right. `p01` is claimed with `e = 3`, through the imprimitive expansion `x = t³`,
`y = (1 + t¹²)^{1/3}` (which satisfies `f` identically), and `p0w` is dropped: `Σ e·f = 3 = n`. Both
`checkPlace` and `checkFibre` refuse it. -/
def ysE3 : List PQ :=
  (List.range 24).map (fun i => if i = 0 then (1 : PQ) else if i = 12 then pC (1/3) else 0)
def PW_p01e3 : PlaceW := { PW_pic5_p01 with ys := ysE3, z0 := pC (-1/9), e := 3 }
#guard PW_p01e3.e == 3 && PW_p01e3.ys.length == 24
def FW_e3 : FibreW := ⟨FW_pic50.π, [PW_p01e3], []⟩
#guard !checkPlace C_pic5 B_pic5 FW_pic50.π PW_p01e3
#guard !checkFibre C_pic5 B_pic5 FW_e3

end Risch.GCInt
```
