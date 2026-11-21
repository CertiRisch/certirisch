# ADR 0032: residue-free integration on general curves (roadmap GI1–GI4)

**Status:** **accepted** (signed off by the lead, 2026-11-15, on draft v2). The lead's condition: "If no
statement changed beyond GI-S6's hypothesis, record ADR 0032 as signed off by the lead, merge it
(docs-only, under the lock), and build GI1 as the first milestone." Draft v2 changes only GI-S6's
hypothesis (the review's H-1 fix; Appendix A diff, v1 → v2). The review: `notes/reviews/2026-11-15-adr32.md`;
resolutions in "Changes in v2". The lead's answers to v1's questions are recorded below. Number reserved on `main`
(`071c934`, rule 14b). Not signed off: nothing here is on `main`.

**The lead's instruction** (2026-11-15): "Next, the GI1–GI4 ADR: residue-free integration on
general curves. The integration-spike session scoped it (…: the Hermite certificate with the
derivative matrix and the remainder; residues by the nilpotency witness; residue-free Liouville on
a general curve as the deep theorem; Trager's 'normal at infinity' basis = Hess's reduced basis from
ADR 0029) … Reserve the number (rule 14b), include the non-vacuity statement for any 'every
realization' meaning (the new checklist item), cite D-S10–D-S12 for the exact constant field, and
run the full checklist. Stop for my review brief."

## The lead's answers to draft v1's questions (2026-11-15)

1. **GI-D6, the instance:** a **local** instance in the proof files (Mathlib's
   `Differential (AdjoinRoot p)` via the spike's `instFactMonic`); no global instance.
2. **The input language:** `ℚ(x)[y]` coefficients for this ADR. Source expressions come later, as
   a front-end amendment.
3. **GI1 first:** GI1 may merge alone, as the first milestone.
4. **The `x⁴ + 1` reach gap:** the number-fields spike (`spike/numfield`) is prototyping a full
   Zassenhaus-style irreducibility certificate that handles `x⁴ + 1`. **The Picard-curve gap is
   recorded as depending on it:** GI refuses `y³ = x⁴ + 1` (`notCurve`) until that certificate
   replaces `checkIrrQ` for fibre polynomials.

**The producer fix** (the lead: "port your fix to ADR 0029's producer … to main as a small merge
with a self-test case reproducing it").
- **ADR 0029's producer is not on `main`.** `prod.py` and its modules (`rr.py`, `maxcert.py`,
  `emit.py`, `places.py`) live in scratch, backed up on `spike/general-curves` (checked by
  `git grep` on `origin/main`, 2026-11-15).
- **What was done instead:** the fix and its self-test went to the backup branch, where the producer
  lives.
- **Bringing the producer to `main` is reported to the lead** (see the session's report).

## Changes in v2 (the review of v1; the lead's brief, 2026-11-15)

| finding | resolution |
|---|---|
| **H-1** (GI-S6 false as stated: `r.d = 0`) | **GI-S6 gains `(hh : checkHerm inp.C c.B c.dw c.g c.hw = true)`**, as GI-S4 and GI-S5 have it (the reviewer's fix). The reviewer's control (`cX`, `gis6_counter`) is a permanent test (Appendix B, `Ctl32.lean`). It is in the statement-level controls table. **Checklist item 2 is re-run against each stage statement's own hypotheses** (§2, second table), not only against the run. No other instance was found |
| **M-1** (R2 reachable: short witnesses at `∞`) | The reviewer's `CE8s` (short place witnesses on `y² = x⁶ + 2`, `g = x⁸y`) is a permanent test (`Ctl32.lean`). **R2 is now caught** in the mutation table; it is no longer listed as required |
| **M-2** (`Key` is not generic in the coefficient field) | **Route (a): generalize `Key` from `ℚ[X]` to `K[X]`.** `Key`'s lemmas (`LocalData`, `Key.fin_dvd`, `Key.inf_deg`) are proof helpers of ADR 0029's G3b (lemma map RISCH-171). No signed-off statement mentions them: ADR 0029's Appendix A has no occurrence. So the change needs no sign-off, and T4's first clause does not apply. GI-S5's sketch states the route. GI4 is re-estimated (+400–800 lines) |
| **L-1** (I2 is run-equivalent) | The reach sentence is corrected. I2 is equivalent at the run level (`checkResInf` first, on the same data). It is required only by GI-S5, which does not assume `checkResInf`. Its listing says so |
| **L-2** (`FF C ⊗ Ck` is a domain) | GI-S1's sketch is corrected: the extension is regular (`ℚ` perfect and algebraically closed in `FF C`), so `FF C ⊗_ℚ Ck` is a domain whose fraction field is `Ck(x)[Y]/(f)` |
| **L-3** (the failure-site check certifies names, not truth) | Recorded in §7. The GI-S6 row stays, now naming a true statement |
| **Info: Trager** | The thesis was `~/sources-local/trager1984-thesis.pdf` in the repository when reviewed; since 2026-11-21 it is `~/sources-local/trager1984-thesis.pdf`. Printed page numbers equal PDF indices for pp.27, 28, 49, 55 (the reviewer's renders). pp.27–28 are "Section 3. Normalize at infinity"; the identification with Hess's reduced basis is not stated there and stays *our reading* |
| **Info: T2** | The generic Hensel places can use Mathlib's `IsAdicComplete (span {X}) (PowerSeries R)` (`Mathlib/RingTheory/AdicCompletion/Completeness.lean`) with `IsAdicComplete.henselianRing` (`Mathlib/RingTheory/Henselian.lean`). T2 is rated lower |

**Statements changed in v2:** only GI-S6's hypothesis `hh`. No definition changed.

## Summary

- **What it answers.**
  - **Input:** an integrand `g = (Σ numᵢ(x)·yⁱ)/den(x)` on a curve `f(x, y) = 0`. The curve is
    general: any `n`, any singularities, given as G1's monic `f`.
  - **The class:** the Hermite remainder `r` of `g` has **no residues**, finite or at infinity.
  - **Answers:**
    - `integral`, with a checked antiderivative `h + Σ c_{ji} xⁱvⱼ`;
    - `notElementary`, with a proof.
  - **Refused:** integrands with residues, and curves whose bad primes G2 cannot witness (§Scope).
  - This is ADR 0011/0019 (`y² = P`, `yⁿ = T`) generalized to every curve that G1, G2 and ADR 0029
    certify.
- **How.** An untrusted producer supplies witnesses. The run multiplies and compares:
  1. **the curve:**
     - G1's irreducibility and maximal bases (finite, and at infinity);
     - G2's fibres over the bad primes and over `∞` (ADR 0029's `checkSupp`);
     - **a listed place of residue degree 1**, so the constant field is exactly `ℚ` (ADR 0029
       **D-S10–D-S12**);
     - **the cover**: `A·f + Bc·f_y = Π πₖ^{exₖ}`, so every bad prime is listed;
  2. **the source** `g` in G1's basis, cross-multiplied mod `f`;
  3. **Hermite** (GI1, the spike's): a derivative matrix `E·bᵢ′ = Σ Mᵢₖbₖ`; `g = h′ + r`
     coordinatewise; `r = G/D₁` with `D₁` squarefree (a Bézout pair);
  4. **no finite residues** (GI2): `Gᵏ = D₁·Q` (`checkNil`), so `ord_P(r dx) ≥ 0` at every finite
     place;
  5. **no residue at infinity** (GI2): at each place over `∞`, a quotient-series witness, checked by
     multiplication below the place witness's precision;
  6. **the bound** (GI4): the run computes `D∞ = Σ_{P∣∞} max(0, e_P − ord_P r)·P` (Trager's Lemma 3,
     p.49, read for this draft). It checks ADR 0029's `L(D∞)` certificate (Hess's reduced basis is
     Trager's normal basis);
  7. **the linear system** `Σ c_{ji}(xⁱvⱼ)′ = r` over `ℚ`: a solution gives `integral`; an
     inconsistency vector gives `notElementary`.
- **The deep theorem** is **GI-S4**, residue-free Liouville on a general curve. If `r dx` has no
  residues and `∫ r` is elementary (new constants allowed), then `∫ r ∈ L`. The argument is Trager
  p.55, with p.49's "the derivative of any algebraic function has zero residue everywhere" (both
  read for this draft). Its new ingredients are explicit places in the realization (§Decisions 4) and
  "no zeros or poles ⇒ constant" over `L`.
- **The bound GI-S5** carries ADR 0029's key lemma from `ℚ` to the realization's constants `Ck`.
- **Non-vacuity, GI-S9:** a checked curve has realizations over every algebraically closed `Ck` of
  characteristic 0 (the new checklist item; §Checklist 10).
- **Evidence:**
  - the draft compiles (definitions complete, statements `sorry`);
  - **64 `#guard`s pass** on two curves (20.2 s, peak 3.9 GB; v2 adds the review's controls);
  - the run's answers include `∫ (x⁴ + 2)^{1/3} dx` as `notElementary`, which **agrees with
    Chebyshev's criterion** (an independent check);
  - the shared mutation harness: **32 caught, 8 equivalent, 1 required, exit 0** (v2).
- **Corpus reach: none claimed.** No Lean entry point routes to `rischGC` yet. The spike's triage
  found 0 genuinely general curves among 96 entries.
- **A reach finding.** G2 cannot witness the bad prime of the Picard curve `y³ = x⁴ + 1`:
  `x⁴ + 1` is reducible mod every prime, so no single-prime `checkIrrQ` certificate exists. GI
  refuses such curves (`notCurve`). This is ADR 0029's T8 gap. The tests use `y³ = x⁴ + 2` (Galois
  group D4, which has a 4-cycle) and `y² = x⁶ + 2`.
- **Plan:** stages GI1–GI4, **7,000–14,500 Lean lines** (a guess), with stop triggers T1–T8.

## Context

- **The spike** (`spike/gc-integrate`, 08a3ec4 and 72427a6; `~/scratch/spike-gc-integrate/REPORT.md`):
  - the Hermite certificate prototype (`lean/HermCert.lean`). Proved there, standard axioms:
    `deriv_bE`, `deriv_val`, `herm_sound`, `mem_prime_of_checkNil`. It compiles against current
    `main` (checked 2026-11-15);
  - the nilpotency route for finite residues (§2.2). The trace-dual alternative needs the tame
    upper bound on the different, which Mathlib lacks;
  - the staged plan GI1–GI5. This ADR is GI1–GI4: the residue-free class. GI5 (exhibited log parts)
    needs function fields over number-field constants.
- **ADR 0011** (`y² = P`) and **ADR 0019** (`yⁿ = T`): the shape reused here:
  - Hermite checked, not normalized;
  - H5, residue-free Liouville;
  - H6, the bound;
  - H7, the linear system;
  - H10, non-vacuity.

  **Their H5 used explicit places in the realization.** For general curves the places come from
  witnesses (Decisions 4).
- **ADR 0025** (G1, G2) and **ADR 0029** (places as `HeightOneSpectrum`, `L(D)` certificates, the
  residue lemma), and **ADR 0029 Amendment 1** (D-S10–D-S12: a rational place makes the constant
  field exactly `ℚ`; signed off and merged 2026-11-15, `f60face`).

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Trager, *On the Integration of Algebraic Functions*, MIT thesis (1984), `~/sources-local/trager1984-thesis.pdf` (in the repository until 2026-11-21; printed pages equal PDF indices for pp.27, 28, 49, 55: v2, review Info) | **p.49:** Lemma 3, `v_p u′ = v_p u + r` at a place over `∞` of ramification `r` (the `D∞` formula); "the derivative of any algebraic function has zero residue everywhere" (GI-S4) | page image (the spike's render `tr-49.png`), read 2026-11-15 by this session |
| same | **p.55:** "the residues of each `du_k/u_k` must be zero everywhere. This implies that each `u_k` has order zero everywhere, is thus a constant" (GI-S4's last step) | page image (`tr-55.png`), read 2026-11-15 |
| same | pp.27–28: "Section 3. Normalize at infinity" | the reviewer's page renders (v2). The identification with Hess's reduced basis is not stated there: *our reading* |
| same | pp.43–48 (the integral basis, the derivative matrix eq. (9), Hermite eq. (11)); pp.54, 56–63 | **unverified by this session:** the spike's reading (REPORT.md §1.1, §2.1) |
| Hess, JSC 33 (2002), Thm 5.1 (pp.431–432) | the `L(D)` certificate (ADR 0029's D-S4) | read for ADR 0029 |

## Scope

**In:**
- curves `f(x, y) = 0` (G1's `Curve`: monic in `y`, degree `n ≥ 2`) with certificates:
  - G1: `checkIrr`, `checkMax`, `checkMaxAt` at infinity;
  - G2: fibres over the bad primes and over `∞`;
  - a rational place;
  - the cover;
- integrands in `ℚ(x)[y]` given by `y`-coefficients over a common denominator (problem data,
  independent of every witness);
- the residue-free class;
- constants of realizations algebraically closed of characteristic 0 (as ADRs 0009–0011).

**Out (refused):**
- **residues present** (`residueFinite`, `residueAtInfinity`). That is GI5: exhibited log parts over
  number fields;
- **curves G2 cannot witness:**
  - a bad prime whose irreducible factor has no single-prime certificate (`x⁴ + 1`; any factor
    whose Galois group has no `n`-cycle);
  - curves with no rational place (D-S10's hypothesis).

**Out (not attempted):**
- source expressions in `x`, `y` (an `XYExpr` front end, as ADR 0011's `checkSrcH`). The input here
  is already in `ℚ(x)[y]`, and routing is a follow-up;
- a Trager-congruence producer. Producers are untrusted: the spike's `py/herm.py` and ADR 0029's
  `prod.py`; for the tests, the Lean helpers `qProd` and `solveLin`;
- torsion (G5, deferred).

## Decisions proposed

1. **Problem data is the curve and `g` in `y`-powers**, never in the witness basis (rule 9c).
   `checkSrcG` ties the basis coordinates to it.
2. **The exact constant field by certificate** (ADR 0029 D-S11/D-S12): the certificate names a listed
   place with `deg μ = 1`, finite or at infinity (`A : Bool × ℕ × ℕ`, as `checkRed`). GI-S1 turns it
   into absolute irreducibility of `f`, which the realization's `L = Ck(x)[Y]/(f)` needs.
3. **Bad primes are listed by a witness** (`checkCover`): `A·f + Bc·f_y = Π πₖ^{exₖ}` in
   `ℚ[x][Y]`. At any `α` off the listed fibres, `f(α, Y)` is separable, so the places over `α`
   are Hensel places (`x = α + t`). This identity replaces a discriminant computation (no gcd, no
   resultant: rule 9c's "witnesses, not instances", and ADR 0003 §6).
4. **Places in the realization, proof-internal.** GI-S4's proof uses one ring hom
   `φ_p : L → Ck⸨t⸩` per place, compatible with the derivation:
   - **generic places:** over each `α ∈ Ck` off the listed fibres, the `n` Hensel roots of
     `f(α, Y)`;
   - **witnessed places:** G2's expansions (ADR 0025 S6) composed with each embedding
     `θ ↦ θⱼ ∈ Ck` of the residue field;
   - **the places over `∞`:** S9's fibre, through `phiInf`.

   As in ADR 0011, no statement mentions places. The statements speak of the checks and of
   `(x, y)` only, so the definitions for sign-off stay few.
5. **No finite residues by nilpotency.** `Gᵏ = D₁Q`, with `D₁` squarefree and `ord_P(D₁) = e_P`,
   gives `k·ord_P G ≥ e_P`, so `ord_P G ≥ 1` and `ord_P(r dx) = ord_P G − e_P + (e_P − 1) ≥ 0`. This
   holds at **every** place of the family directly from the expansions: no prime ideals, no
   different, no tame bound.
6. **The residue at infinity by a quotient series** (`checkResInfAt`). With
   `φ(r)·t^S·Q̃(t) = A(s, w)` (ADR 0029's `infCoords`) and `t = c·sᵉ`, the residue of `r dx` is a
   unit times the coefficient of `s^{e+eS}` in `A/Q̃(t(s))`.
   - **The witness:** `q`, checked by `q·den ≡ num` below `e + eS + 1 ≤ |ys|`.
   - **Uniqueness:** `den(0) = Q̃(0) ≠ 0` makes `q` unique, so a forger cannot zero the residue (a
     guard checks this).
7. **`D∞` is computed by the run** (`dInf`, from ADR 0029's exact `ordInf`). `D∞ = 0` when `r = 0`,
   so an exact integrand still goes through the checked system with the solution `0`.
8. **The answer type and the run** follow ADR 0011:
   - seven refusals, in the run's check order;
   - no `unknown`, no internal error.
   - **`integral`'s meaning is the identity** `g = (h + Σ c_{ji}xⁱvⱼ)′` in every realization;
   - **`notElementary`'s is** `¬ HasElementaryIntegralAnyConstants`.

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| GI-D1 | `ldx`, `ldy`, `fL`, `lsum`, `DerivW`, `checkDeriv`, `BElt`, `HermW`, `dcoord`, `checkHerm`, `cpow`, `checkNil` | the GI1 checkers (the spike's, verbatim) | certificate language |
| GI-D2 | `GInput`, `CoverW`, `LinW`, `GCert`, `leqY`, `checkCover`, `checkCurveG`, `checkSrcG`, `checkResInfAt`, `checkResInf`, `dInf`, `gIdx`, `wElt`, `linCols`, `linRhs`, `checkLinG` | problem data; witnesses (rule 9c); the remaining checks; `D∞` computed | problem data, certificate language |
| GI-D3 | `GRefuse`, `GResult` | the answer type | a headline's answer type |
| GI-D4 | `rischGC` | **the run (a provenance body)** | the headlines are about it; it fixes which sub-problems are cited (rule 9c) |
| GI-D5 | `GReal`, `GReal.vx`, `vy`, `gVal`, `bL`, `eVal`, `antider`, `GResult.Holds` | a realization (`x′ = 1`, `f(x, y) = 0`, constants `Ck`, `L = Ck(x, y)`); values; the meaning of answers | the meaning of problems and answers |
| GI-D6 | (build-time) the local instance `Differential (FF C)` (Mathlib's `AdjoinRoot` extension, via the spike's `instFactMonic`) | used **inside proofs only** (GI-S2/S3 through `FF C → L`); no statement mentions it | "any instance of `Differential`" (CLAUDE.md): proposed as a **local** instance in the proof files |

**Sanity tests** (Appendix B; "When proposing a definition"):
- `checkDeriv`: the derivative matrix of the power basis on `y³ = x⁴ + 2` and on `y² = x⁶ + 2`
  passes; a perturbed `M` and `E = 0, M = 0` are refused.
- `checkHerm`: four certificates pass:
  - `1/y`;
  - `(xy)′`;
  - `x³/y²` (`h = ¾y`, `r = 0`);
  - `1` (`h = x`).
  Five forgeries are refused.
- `checkNil`: passes for `y²/P` (`k = 3`), for `(7x⁴+6)y/(3P)` (`k = 3`), for `x²y/P` on the genus-2
  curve (`k = 2`), and for `r = y` over `D₁ = 1` (`k = 1`). Wrong `Q`, wrong `k`, and `k = 0` are
  refused.
- `GReal`: non-vacuity is GI-S9, a statement.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| GI-S1 | `checkCurveG_absIrr` | a checked curve: `f` irreducible over `Ck(x)` for every algebraically closed `Ck` of characteristic 0 (via D-S10–D-S12) | GI2 |
| GI-S2 | `GReal.deriv_bL` | in a realization, `E·bᵢ′ = Σₖ Mᵢₖ bₖ` | GI1 |
| GI-S3 | `GReal.herm_sound` | source and Hermite checks: `g = h′ + r` in every realization | GI1 |
| **GI-S4** | `residueFree_algebraic` | **residue-free Liouville on a general curve:** checked curve, `checkNil`, `checkResInf`; if `r` has an elementary integral (new constants allowed), `∃ v ∈ L, v′ = r` | GI2, GI3 |
| GI-S5 | `antideriv_bound` | with ADR 0029's `L(D∞)` certificate for the computed `D∞`: an antiderivative of `r` is `a + Σ c_{ji}xⁱvⱼ`, `a, c ∈ Ck` | GI4 |
| GI-S6 | `checkLinG_incons_sound` | with `checkHerm` (v2, review H-1), an accepted inconsistency vector excludes every `Ck`-combination with derivative `r` | GI4 |
| GI-S7 | `rischGC_sound` | every answer holds in every realization, for every producer | GI4 |
| GI-S8 | `rischGC_refused_iff` | each refusal occurs exactly when the checks fail in the run's order | GI4 |
| **GI-S9** | `exists_gReal` | **non-vacuity:** a checked curve has a realization over every algebraically closed `Ck` of characteristic 0 | GI3 |
| GI-S10 | `rischGC_consistent` | two producers never give `integral` and `notElementary` on one input | GI4 |

**Proof sketches** (*our reading*):
- **GI-S1.** D-S11/D-S12 give `constField_eq_rat` for `FF C`. The extension `FF C/ℚ` is then
  regular (`ℚ` is perfect and algebraically closed in `FF C`), so `FF C ⊗_ℚ Ck` is a **domain**. Its
  fraction field is `Ck(x)[Y]/(f)`, so `f` stays irreducible over `Ck(x)` (v2, review L-2: a
  domain, not a field: `ℚ(x) ⊗_ℚ ℂ` is not a field).
  **Mathlib check needed** at the build: `IsAlgClosed`/`Algebra.IsSeparable` base-change lemmas.
  Risk: T5.
- **GI-S2, GI-S3.**
  - The spike's `deriv_bE`, `herm_sound` in `FF C` (proved).
  - Transfer them through the injective differential ring hom `FF C → L` (`x ↦ x`, `y ↦ y`), which
    exists by GI-S1 and `gen`. Two derivations of `ℚ(x)` agreeing on `x` agree (ADR 0011's H3
    pattern), and the extension to the separable `FF C` is unique.
  - The source check: cross-multiplication mod `f`.
- **GI-S4.** ADR 0011's H5 argument (`Risch/Hyp/Liouville.lean`, `residueFree_algebraic`) over the
  family of Decisions 4.
  - **Liouville** (`liouville_anyConstants`): `r = v₀′ + Σ cᵢ uᵢ′/uᵢ`.
  - **Residues at every family place** (each place is a ring hom `φ_p` with `φ_p(z′)·s′ = d/dt φ_p(z)`):
    - `res_p(v₀′) = 0` (`Laurent.res_deriv`);
    - `res_p(u′/u) = ord_p u` (`Laurent.res_logDeriv`);
    - `res_p(r) = 0`: finite places by Decisions 5; places over `∞` by `checkResInf` and
      Decisions 6.
  - **Over a ℚ-basis of the cᵢ:** `Σ βⱼ ord_p(wⱼ) = 0`, hence `ord_p(wⱼ) = 0` everywhere in the
    family.
  - **"No zeros or poles at the family ⇒ constant"** over `L`. This is the new step, through the
    characteristic polynomial: for `w ∈ L`, `χ_w(Z) ∈ Ck(x)[Z]` factors over each `α` as
    `Π_{places over α} Π_{ζᵉ = 1} (Z − φ_p(w)(ζt))`, with the `n` embeddings of the family (`Σ e f = n`
    from S8, and `n` Hensel roots off the listed fibres).
    - Pole-free `φ_p(w)` everywhere means the coefficients of `χ_w` have no poles in `Ck(x) ∪ {∞}`,
      so they are constants.
    - So `w` is algebraic over `Ck`, hence in `Ck` (`Ck` is algebraically closed in `L`, by the
      realization's `constants`).
  - Hence `r = v₀′`. **Risks: T2, T3.**
- **GI-S5.** `v′ = r` and `ord(r dx) ≥ 0` at finite places mean `v` has no finite poles. At
  `P ∣ ∞`, `ord_P(v) = ord_P(r) − e_P` when `v` has a pole (Trager's Lemma 3, p.49). So
  `v ∈ L_Ck(D∞)`.
  - **Route (a)** (v2, review M-2): generalize ADR 0029's key lemma (`LocalData`, `Key.fin_dvd`,
    `Key.inf_deg`) from `ℚ[X]` to `K[X]` for a field `K`. Today the field `F` and the residue rings
    are generic, but the polynomial ring is fixed at `ℚ[X]`. These are proof helpers (RISCH-171),
    not signed-off statements. ADR 0029's uses (`localData_fin`, `localData_inf`) instantiate them
    at `K = ℚ`, unchanged.
  - **Then** apply them with `K = Ck` and the family's expansions over `Ck`. The band identities
    and left inverses are over `ℚ(θ)` and map to `Ck` under `θ ↦ θⱼ`: `L·Ψ = I` over `ℚ` gives
    injectivity over `Ck`. So `v = a + Σ c_{ji} xⁱvⱼ` with `a, c ∈ Ck`.
  - **Risk:** T4's line cap only.
- **GI-S6.** As ADR 0011's H7: `λ` is a ℚ-linear form on the coefficient vectors and extends
  `Ck`-linearly. The coordinates over `{bⱼ}` are unique over `Ck(x)`: independence holds by GI-S1
  and because `B` is a `ℚ(x)`-basis. A combination with derivative `r` gives `Σ cₜ colₜ = rhs` over
  `Ck[x]`, and `λ` kills the left side but not the right.
- **GI-S7.**
  - `integral`: GI-S3 and the checked system (`Σ c (xⁱvⱼ)′ = r`), with GI-S2 for the derivatives.
  - `notElementary`: if `g` were elementary, so would be `r = g − h′` (GI-S3). GI-S4 then gives
    `v ∈ L`, GI-S5 bounds it, and GI-S6 excludes it.
- **GI-S8** is definitional.
- **GI-S9.** `L = Frac(Ck(x)[Y]/(f))`, a field by GI-S1, carrying Mathlib's `Differential` on
  `AdjoinRoot` over the repo's `RatFunc` instance (ADR 0016's construction, as ADR 0019's H10′).
  The constants stay `Ck`: an algebraic extension of `Ck(x)`, `Ck` algebraically closed. This needs
  an `n`-coordinate argument, as ADR 0019's L-1.
- **GI-S10** from GI-S7 and GI-S9, as ADR 0011's H12.

## Statement-level controls

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| GI-S1 | the rational place (in `checkCurveG`) | **machine-checked** in ADR 0029 G4c (`sq2_control`): on `y² = 2x²`, `y/x = √2`; `f` splits over `ℚ(√2)(x)` |
| GI-S4 | `checkResInf` | `y² = x⁶ + 2`, `g = x²/y` (Appendix B): no finite poles (`checkNil` passes), residues `∓1` at `∞±` (corrected by Erratum E1; draft text said `±1/3`), and `∫ g` is elementary (a log), with no antiderivative in `L` |
| GI-S4 | `checkNil` | `y³ = x⁴ + 2`, `g = 1/x`: `∫ g = log x` is elementary with no antiderivative in `L` (argued: `x` has a zero at the places over `0`) |
| GI-S6 | `checkHerm` (v2, review H-1) | **machine-checked** (`Ctl32.lean`, the reviewer's): `cX`, case 1's certificate with `r.d = 0`, passes `checkCurveG`, `checkDeriv` and `checkLinG`, but not `checkHerm`. `gis6_counter`: in every realization, `cs = 0` gives `(Σ 0)′ = 0 = r` (Lean's `x/0 = 0`), so the conclusion fails |
| GI-S5 | `checkL` for the computed `D∞` | Appendix B: case 2 (`(xy)′`) certified against `L(0)`. The linear system alone accepts an inconsistency there (a guard shows it), and the answer would be a false `notElementary`. Refused by `checkL` |
| GI-S6 | `checkCurveG` (`B` a basis) | argued: with a non-basis `B` (dependent `bⱼ`), coordinates are not unique and `λ` reads one representation only |
| GI-S7 | (none: every producer) | the forgeries of Appendix B, each refused at its exit |
| GI-S9 | `checkCurveG` | argued: for reducible `f`, `Ck(x)[Y]/(f)` is not a field, and no `L = Ck(x, y)` exists with `f(x, y) = 0` and `[L : Ck(x)] = n` |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `inp.C` (`f`), `inp.num`, `inp.den` | the run, every check | **problem data** |
| `a, irr` | `checkIrr` | witness |
| `B, mc`, `Bi, mci` | `checkSupp` (`checkMax`, `checkMaxAt`) | witnesses |
| `s` (fibres) | `checkSupp`, `checkCover`, `checkResInf`, `dInf`, `checkL` | witness (fibres checked by G2's `checkFibre`) |
| `A` | `checkCurveG` (rationality) | witness (an index; the place it names is checked) |
| `cov` | `checkCover` | witness (Bézout-type identity) |
| `dw` | `checkDeriv` | witness |
| `g` (in the basis) | `checkSrcG`, `checkHerm` | witness, **tied to the problem data by `checkSrcG`** |
| `hw` (`h`, `r`, `s`, `t`) | `checkHerm` | witnesses |
| `k, Q` | `checkNil` | witnesses |
| `qs` | `checkResInf` | witnesses (unique when accepted: Decisions 6) |
| `D∞` | `checkL`, `linCols` | **computed by the run** (`dInf`), never supplied |
| `lc` | `checkL` | witness (for the computed `D∞`) |
| `lin` | `checkLinG` | witness; the columns and right side are **computed** (`linCols`, `linRhs`) |

**No sub-problem is supplied.**
- The remainder `r` is a witness whose relation to `g` is checked.
- `D∞` and the system are computed from `r`, the certified basis and the derivative matrix.
- **What an answer cites** (the `integral` antiderivative, the `notElementary` inconsistency) is
  about the computed system for this `r`.

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | result | test |
|---|---|---|
| characteristic `p` | not applicable: `ℚ`-data, realizations of characteristic 0 (`CharZero L` in `GReal`) | — |
| zero derivation | excluded: `x′ = 1` in `GReal` | — |
| `g = 0` | `integral` (antiderivative `0`) | `IN5` |
| `g` constant (`g = 1`) | `integral` (`h = x`) | `IN4` |
| `r = 0` (exact integrand) | `D∞ = 0`; the system's solution `0`; `integral` | `IN3`, `IN4`, `IN5` |
| `D₁ = 1` (constant denominator, `r = y`) | `checkNil` passes with `k = 1`; the run decides (`notElementary`, agreeing with Chebyshev) | `IN7` |
| `den = 0`, `g.d = 0`, `g = 0/0` | `sourceMismatch` | three guards |
| `E = 0, M = 0`; `h.d = 0`; `r.d = 0` | `hermiteRejected` | four guards |
| `k = 0` | `residueFinite` | guard |
| empty `qs` | `residueAtInfinity` | guard |
| default `LCert` | `boundRejected` | guard |
| `λ = 0`; empty solution | `linRejected` | guards |
| no fibre listed over the bad prime | `notCurve` (the cover fails) | guard |
| `A` out of range; `A` naming a degree-4 place | `notCurve` | guards |
| a support failing `checkSupp` (a fibre listed twice) | `notCurve` | guard |
| repeated factors in `D₁` | refused by the Bézout pair (`hermiteRejected`) | guard (`r` over `P²`) |
| inputs outside the call-site shape | per stage statement: second table below (v2, review H-1) | — |

**Per stage statement** (v2, review H-1). Each statement's degenerate witnesses, checked against that
statement's **own** hypotheses, not against the run:

| statement | degenerate witness | excluded by its own hypotheses? | test |
|---|---|---|---|
| GI-S2 | `E = 0` | yes: `checkDeriv` (`w.E ≠ 0`) | guard (`E = 0, M = 0`) |
| GI-S2 | `dⱼ = 0` | yes: `checkDeriv` and `hc` (`checkMax`) | — |
| GI-S3 | `g.d = 0`, `den = 0` | yes: `hs` (`checkSrcG`) | three guards |
| GI-S3 | `h.d = 0`, `r.d = 0` | yes: `h` (`checkHerm`) | guards |
| GI-S4 | `r.d = 0` | yes: `hh` | — |
| GI-S4 | `k = 0` | yes: `hn` then forces `D₁` constant (`Gᵏ = 1 = D₁Q`), and `r` has no finite poles | guard (`k = 0` refused when `D₁` is not constant) |
| GI-S4 | empty `qs` | yes: `hi` (`qs.length` = the number of places) | guard |
| GI-S4 | short place witnesses at `∞` | yes: `hi`'s precision conjunct (R2) | `CE8s` (M-1) |
| GI-S5 | `r = 0` | yes: `D∞ = 0` and `L(0) = Ck` (the conclusion holds with `a = v`) | `IN3`–`IN5` |
| GI-S5 | an inexact order at `∞` | yes: `hD` (`dInf` returns `none`) | — (I2, required) |
| GI-S6 | `r.d = 0` | **v1: no** (H-1). **v2: yes**, by `hh` | `cX`, `gis6_counter` |
| GI-S6 | `λ = 0` | yes: `form(rhs) ≠ 0` | guard |
| GI-S9 | a reducible `f` | yes: `hc` (GI-S1) | `sq2_control` (ADR 0029) |

### 3. Honest-input controls (every reject or "no" exit)

| exit | an honest input it does not reject |
|---|---|
| `notCurve` | `y³ = x⁴ + 2` and `y² = x⁶ + 2`, with their certificates |
| `sourceMismatch`, `hermiteRejected`, `residueFinite`, `boundRejected`, `linRejected` | the cases `IN1`–`IN5`, `IN7` (all pass to an answer) |
| `residueAtInfinity` | `y² = x⁶ + 2`, `g = y′` (exact: residue 0 at both places over `∞`) |
| `notElementary` | `IN2`, `(xy)′`: a solution exists and the run answers `integral` |

### 4. No unstated signatures

Every check is used by a stated statement:
- `checkCurveG`: GI-S1, S2, S4–S6, S9;
- `checkSrcG`, `checkHerm`: GI-S3;
- `checkNil`, `checkResInf`: GI-S4;
- `dInf`, `checkL`: GI-S5;
- `checkLinG`: GI-S6;
- the run: GI-S7, S8, S10.

### 5. Path coverage

The run on its target class, the residue-free integrands on certified curves:
- curve → source → Hermite → nilpotency → residue at `∞` → `D∞` → `checkL` → system → answer;
- every branch lands in a stated statement:
  - refusals: GI-S8;
  - `integral`: GI-S7 via S2, S3;
  - `notElementary`: GI-S7 via S3–S6.

**End-to-end path tests on real examples of the class** (each flows through every stage):

| input | answer | the stages it exercises |
|---|---|---|
| `IN1`, `1/y` | `notElementary` | nilpotency `k = 3`; `D∞ = 0`; an inconsistency |
| `IN2`, `(xy)′` | `integral` | `D∞ = 7∞`; `L(7∞)`; the solution `xy` |
| `IN3`, `x³/y²` | `integral` | Hermite alone |
| `IN7`, `y` | `notElementary` | `D∞ = 7∞`, an inconsistency |
| `IN6`, `x²/y` on `y² = x⁶ + 2` | refused at the residue exit | — |

### 6. Stand-ins

The Hermite, nilpotency and cover witnesses of the tests are written by hand (they are
certificates, checked). `qs` and `lin` are computed by untrusted Lean helpers (`qProd`,
`solveLin`). The curve data, place witnesses and `L(D)` certificates come from ADR 0029's
producer, extended (`prod/prod32.py`).

**No stage's output is hand-supplied in place of a check:** every answer goes through all checks.

**A producer defect found:** ADR 0029's `local_cert` dropped a valid Bézout pair when the Smith
data's `gᵢ` was a non-monic associate of the gcd (`t/2` versus `t`). `checkMaxAt` then failed at
infinity for `y³ = x⁴ + 2`. It is fixed in this draft's copy (`prod/prod29.py`) by scaling
`(al, be)` by the unit `gᵢ/gcd`. The checker was right to refuse.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a remainder `r` unrelated to `g` | `GReal.herm_sound` (with `checkSrcG`, `checkHerm`) |
| the stored basis coordinates not the input integrand | `GReal.herm_sound` (`checkSrcG`) |
| a wrong derivative matrix | `GReal.deriv_bL` |
| `f` reducible over `Ck(x)` (a larger constant field) | `checkCurveG_absIrr` |
| finite residues of `r dx` (log terms at finite places) | `residueFree_algebraic` (`checkNil`) |
| residues at the places over `∞` | `residueFree_algebraic` (`checkResInf`) |
| an antiderivative outside the certified span (`D∞` too small) | `antideriv_bound` |
| an inconsistency vector that does not exclude every combination over `Ck` | `checkLinG_incons_sound` |
| an answer false in some realization | `rischGC_sound` |
| a refusal reported at the wrong check | `rischGC_refused_iff` |
| a vacuous meaning (no realization at all) | `exists_gReal` |
| `integral` and `notElementary` on one input | `rischGC_consistent` |

*The check certifies names, not truth* (review L-3): in v1 it passed with a row citing GI-S6, which
was false (H-1). The row stays, now naming a true statement.

`python3 scripts/check_failure_sites.py notes/decisions/0032-gc-residue-free.md --section "7. Failure-site table" --draft ~/scratch/adr32/Draft.lean`:

```
ok   row a remainder `r` unrelated to `g`: GReal.herm_sound, checkSrcG, checkHerm
ok   row the stored basis coordinates not the input integrand: GReal.herm_sound, checkSrcG
ok   row a wrong derivative matrix: GReal.deriv_bL
ok   row `f` reducible over `Ck(x)` (a larger constant field): checkCurveG_absIrr
ok   row finite residues of `r dx` (log terms at finite places): residueFree_algebraic, checkNil
ok   row residues at the places over `∞`: residueFree_algebraic, checkResInf
ok   row an antiderivative outside the certified span (`D∞` too small): antideriv_bound
ok   row an inconsistency vector that does not exclude every combination over `Ck`: checkLinG_incons_sound
ok   row an answer false in some realization: rischGC_sound
ok   row a refusal reported at the wrong check: rischGC_refused_iff
ok   row a vacuous meaning (no realization at all): exists_gReal
ok   row `integral` and `notElementary` on one input: rischGC_consistent
failure-site check passed (12 rows, draft /home/claude/scratch/adr32/Draft.lean)
```

Exit code: **0**.

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr32/mutants.json` (the spec is beside the draft, and
committed with this ADR as `notes/decisions/0032-mutants.json`; v2 adds the review's `Ctl32.lean`
to the tests):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
D1 deriv E ≠ 0: 1 #guard failures, 0 other errors -> caught
D2 deriv den ≠ 0: 0 #guard failures, 0 other errors -> survives (equivalent: checkDeriv's B.den ≠ 0 is also checkMax's (c0) on the same B, inside checkCurveG's checkSupp; the run checks the curve first and every statement assumes checkCurveG)
D3 deriv identity: 1 #guard failures, 0 other errors -> caught
D4 deriv C.Valid: 0 #guard failures, 0 other errors -> survives (equivalent: C.Valid is also checkIrr's first conjunct, inside checkCurveG (checked first; assumed by every statement))
H1 herm checkDeriv: 2 #guard failures, 0 other errors -> caught
H2 herm g.d ≠ 0: 0 #guard failures, 0 other errors -> survives (equivalent: checkSrcG (checked before checkHerm in the run; assumed by GI-S3) has g.d ≠ 0)
H3 herm h.d ≠ 0: 1 #guard failures, 0 other errors -> caught
H4 herm r.d ≠ 0: 0 #guard failures, 0 other errors -> survives (equivalent: the Bézout pair s·r.d + t·r.d′ = 1 forces r.d ≠ 0)
H5 herm Bézout: 1 #guard failures, 0 other errors -> caught
H6 herm identity: 1 #guard failures, 0 other errors -> caught
N1 nil r.d ≠ 0: 0 #guard failures, 0 other errors -> survives (equivalent: checkHerm (before checkNil in the run; assumed by GI-S4) has r.d ≠ 0)
N2 nil identity: 3 #guard failures, 0 other errors -> caught
V1 cover length: 0 #guard failures, 0 other errors -> survives (equivalent: a short ex makes piPow's zip take a sub-product of the listed π; the identity A·f + Bc·f_y = (sub-product) then still shows f(α, Y) separable off the listed fibres (fewer fibres only strengthens it))
V2 cover identity: 2 #guard failures, 0 other errors -> caught
C1 curve checkIrr: 1 #guard failures, 0 other errors -> caught
C2 curve checkSupp: 1 #guard failures, 0 other errors -> caught
C3 curve index bounds: 0 #guard failures, 0 other errors -> survives (equivalent: an out-of-range A makes placeAt return the default PlaceW, whose μ = 0 has natDegree 0 ≠ 1, so the rationality conjunct (C4) refuses it (as ADR 0029's R3))
C4 curve rational place: 1 #guard failures, 0 other errors -> caught
C5 curve cover: 2 #guard failures, 0 other errors -> caught
S1 src g.d ≠ 0: 1 #guard failures, 0 other errors -> caught
S2 src den ≠ 0: 1 #guard failures, 0 other errors -> caught
S3 src identity: 3 #guard failures, 0 other errors -> caught
R1 resinf skipped: 5 #guard failures, 0 other errors -> caught
R2 resinf precision: 1 #guard failures, 0 other errors -> caught
R3 resinf quotient: 1 #guard failures, 0 other errors -> caught
R4 resinf residue zero: 2 #guard failures, 0 other errors -> caught
R5 resinf length: 1 #guard failures, 0 other errors -> caught
I1 dinf zero shortcut always: 9 #guard failures, 0 other errors -> caught
I2 dinf exactness: 0 #guard failures, 0 other errors -> survives (required by antideriv_bound: D∞ uses exact orders only (ordInf's precision conjunct). (v2, review L-1) Equivalent at the run level: checkResInf runs first on the same infCoords, S, numerator and N, so an inexact order means ord r > e, where the correct multiplicity max(0, e − ord r) is 0, as the mutant's getD 0 gives. Required only by GI-S5, which does not assume checkResInf: at the build, remove the conjunct and confirm GI-S5's proof fails)
I3 dinf multiplicity: 8 #guard failures, 0 other errors -> caught
L1 lin sol length: 0 #guard failures, 0 other errors -> survives (equivalent: the check (cs.zip cols) and the meaning (antider: cs.zip gIdx) truncate alike, cols being gIdx mapped, so a short or long cs denotes the combination the check examined)
L2 lin sol identity: 1 #guard failures, 0 other errors -> caught
L3 lin incons columns: 1 #guard failures, 0 other errors -> caught
L4 lin incons rhs: 2 #guard failures, 0 other errors -> caught
G1 run src: 5 #guard failures, 0 other errors -> caught
G2 run herm: 6 #guard failures, 0 other errors -> caught
G3 run nil: 3 #guard failures, 0 other errors -> caught
G4 run resinf: 6 #guard failures, 0 other errors -> caught
G5 run bound: 2 #guard failures, 0 other errors -> caught
G6 run lin: 5 #guard failures, 0 other errors -> caught
G7 run curve: 6 #guard failures, 0 other errors -> caught
summary: 32 caught, 8 equivalent, 1 required by a statement, 0 unexplained survivors []
```

Exit code: **0**.
- **Caught: 32.**
  - In v1, four were first survivors (C2, S1, S2, L3), each closed by a forgery added for it.
  - **In v2, R2 is caught** by the review's `CE8s` (M-1).
- **Equivalent: 8,** with reasons in the spec: D2, D4, H2, H4, N1, V1, C3, L1. The reviewer checked
  and agreed with each.
- **Required by a statement: 1,** I2, required by GI-S5 only (v2, review L-1). It is equivalent at
  the run level: `checkResInf` comes first, on the same data, and an inexact order means
  `ord r > e`, where the correct multiplicity is `0`. **At the build,** remove it and confirm
  GI-S5's proof fails.
- **Not mutated here:** `checkIrr`, `checkSupp`, `checkL` (ADRs 0025 and 0029, mutated there). This
  ADR uses them unchanged.

### 9. Corpus reach

**None claimed.**
- No Lean entry point routes to `rischGC`. Routing is a follow-up ADR, with the source front end.
- The spike's triage (untrusted, numerical) found 0 genuinely general curves among 96 entries.
- The class's value is the lead's stated one: completeness on general curves, and the base for
  GI5.

### 10. Non-vacuity of "every realization" (the lead's new item, 2026-11-15)

**The meaning:** `GResult.Holds` is stated for every realization `R : GReal inp Ck L`.

**GI-S9 (`exists_gReal`)** states that a checked curve has a realization over every algebraically
closed `Ck` of characteristic 0, in the same universe. So `rischGC_sound` is not vacuous on any
checked input: refusals claim nothing, and every answer is reached only after `checkCurveG`.

*Note:* the item's text is not yet in `CLAUDE.md` on `main` (its checklist ends at item 9,
2026-11-15). This section follows the lead's wording in the brief.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| GI1 | GI-D1–D3 (the checkers, the answer type); GI-S2, GI-S3 (port the spike's proofs; the transfer `FF C → L`) | 800–1,500 (≈ 440 done) | 3 days | low |
| GI2 | GI-S1 (absolute irreducibility from D-S10–D-S12); the place family of Decisions 4 (generic Hensel places; witnessed places under `θ ↦ θⱼ`; places over `∞`); derivation compatibility; no finite residues (Decisions 5); the residue at infinity (Decisions 6) | 2,000–4,000 | 6 days | **high** |
| GI3 | GI-S4's Liouville part (ADR 0011's H5 over the family); "no zeros or poles ⇒ constant" over `L` (the characteristic polynomial and the `n` embeddings); GI-S9 | 2,000–4,500 | 6 days | **high** |
| GI4 | GI-S5 (route (a): `Key` generalized from `ℚ[X]` to `K[X]`, then applied over `Ck`), GI-S6, the run GI-D4, GI-S7, S8, S10; the required listing I2 discharged | 2,600–5,300 (v2: +400–800 for `Key`'s generalization, review M-2) | 6 days | medium |
| **total** | | **7,400–15,300** | **caps 21 days** | |

**Merges:** GI1 alone as the first milestone (lead, answer 3), then GI2–GI4 at the second.

**Stop triggers:**
- **T1:** a forgery passes a final checker (rule 9b).
- **T2:** the place family needs Newton–Puiseux as a theorem rather than per-witness, or exceeds
  2,500 lines. (v2: rated lower. The generic Hensel places can use Mathlib's
  `IsAdicComplete.henselianRing`; review Info.)
- **T3:** "no zeros or poles ⇒ constant" over `L` needs Riemann–Roch, the genus, or the tame
  different.
- **T4:** `Key`'s generalization to `K[X]` (route (a)) needs a change to ADR 0029's signed-off
  statements (none mention `Key`: v2 checked), or the transfer exceeds 1,500 lines.
- **T5:** GI-S1's base change (linear disjointness) exceeds 1,000 lines. Fallback: state over `ℚ̄`
  only.
- **T6:** a statement or its encoding needs to change (stop and report).
- **T7:** a `Test/` file over 300 s or 6 GB.
- **T8:** any stage over 1.5× its upper estimate or its timebox.

## Open questions for the lead

1. **GI-D6, the instance.** Use Mathlib's `Differential (AdjoinRoot p)` as a **local** instance in
   the proof files (the spike's `instFactMonic`), or define the derivation on `FF C` explicitly?
2. **The input language.** `ℚ(x)[y]` coefficients (this draft), or ADR 0011's `XYExpr` source with a
   source check, now or at routing?
3. **GI1 first.** Merge GI1 alone (the checkers and the identity-level soundness), as the spike
   suggested, or everything at the milestone?
4. **The `x⁴ + 1` reach gap.** It now blocks GI on every curve whose bad prime has no single-prime
   certificate. Should a multi-prime irreducibility certificate (degree patterns from several
   primes; the ADR 0012 note) be scheduled before routing? (**Answered:** it depends on
   `spike/numfield`'s Zassenhaus-style certificate; see the lead's answers.)

## Commands run (2026-11-15)

- `lake build` on `main` (`f60face`, with ADR 0029 G4c): `Build completed successfully (3857 jobs).`
- `lake env lean ~/scratch/adr32/All.lean` (Appendix A + B): exit 0; v1: 50 `#guard`s, 11.94 s, peak
  RSS 4.02 GB; **v2 (with `Ctl32.lean`): 64 `#guard`s, 20.22 s, peak RSS 3.87 GB** (`/usr/bin/time -v`).
- `python3 scripts/mutate_common.py ~/scratch/adr32/mutants.json`: exit 0 (table above; v2: 32 caught, 8 equivalent, 1 required).
- `python3 scripts/check_failure_sites.py …`: output in §7.
- The producer: `~/venvs/risch/bin/python -I prod/prod32.py > Data32.lean` (exit 0), the pass-2
  `lake env lean prod/Pass2.lean`, and `prod32.py --linv psi.out > Linv32.lean`.

## Appendix A: the Lean draft (`~/scratch/adr32/Draft.lean`, verbatim; draft v2)

```lean
import Risch

/-!
# ADR 0032 draft: residue-free integration on general curves (roadmap GI1–GI4)

Definitions for sign-off (complete) and statements for sign-off (`sorry`). The GI1 checkers
(`checkDeriv`, `checkHerm`, `checkNil`) are the integration spike's (`spike/gc-integrate`,
`lean/HermCert.lean`), where `deriv_bE`, `deriv_val`, `herm_sound` and `mem_prime_of_checkNil` are
proved; the rest is new.

* **GI1, the Hermite certificate:** a derivative matrix `E·bᵢ′ = Σ Mᵢₖ bₖ` on G1's basis; `g = h′ + r`
  coordinatewise with `r = G/D₁`, `D₁` squarefree; the source check `g = Σ numᵢ yⁱ / den`.
* **GI2, residues:** `Gᵏ = D₁·Q` (no finite poles of `r dx`); at each place over `∞`, the residue by a
  quotient-series witness; the bad primes are listed (`checkCover`), so off the listed fibres every
  place is a Hensel place.
* **GI3, residue-free Liouville** on a general curve, with the exact constant field from ADR 0029
  D-S10–D-S12 (a rational place).
* **GI4, the decision:** `D∞ = Σ_{P∣∞} max(0, e_P − ord_P r)·P`, computed by the run; ADR 0029's
  `L(D∞)` certificate; the linear system `Σ c_{ji} (xⁱ vⱼ)′ = r` with a solution or an inconsistency
  vector.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

/-! ## GI-D1: the GI1 checkers (the spike's, verbatim) -/

/-- `∂/∂x`, coefficientwise, of a polynomial in `y` (a list of `y`-coefficients). -/
def ldx (u : List PQ) : List PQ := u.map CPolynomial.derivative

/-- `∂/∂y` of a polynomial in `y`. -/
def ldy (u : List PQ) : List PQ :=
  (List.range (u.length - 1)).map fun i => pC ((i + 1 : ℕ) : ℚ) * lget u (i + 1)

/-- `f = yⁿ + Σ lowᵢ yⁱ` as a list. -/
def fL (C : Curve) : List PQ := C.low ++ [1]

/-- `Σ_{k<n} g k` for lists. -/
def lsum (n : ℕ) (g : ℕ → List PQ) : List PQ :=
  (List.range n).foldl (fun acc k => ladd acc (g k)) []

/-- **The derivative-matrix witness**: `E · bᵢ′ = Σₖ Mᵢₖ · bₖ`. Curve-level, produced once. -/
structure DerivW where
  E : PQ
  M : Mat
deriving Inhabited

/-- **GI-D1. The derivative-matrix check.** With `bᵢ = Nᵢ(y)/dᵢ` and `y′ = −f_x/f_y`,
`f_y dᵢ² bᵢ′ = f_y (∂ₓNᵢ dᵢ − Nᵢ dᵢ′) − dᵢ ∂_yNᵢ f_x`; both sides of `E bᵢ′ = Σ Mᵢₖ bₖ` are
multiplied by `f_y dᵢ² Π_k d_k` and compared mod `f`. -/
def checkDeriv (C : Curve) (B : OrderBasis) (w : DerivW) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  let fx := ldx (fL C)
  let fy := ldy (fL C)
  C.Valid && B.num.length == n && B.den.length == n && w.E != 0 &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  (List.range n).all fun i =>
    let N := num i
    let d := lget B.den i
    leqN n
      (yreduce n C.low (lscale (w.E * dall)
        (ladd (lmul fy (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
          (lscale (-d) (lmul (ldy N) fx)))))
      (yreduce n C.low (lscale (d * d)
        (lmul fy (lsum n fun k => lscale (mget w.M i k * denExcept B n k) (num k)))))

/-- An element `Σⱼ cⱼ bⱼ / d`, by coordinates over a common denominator. -/
structure BElt where
  c : List PQ
  d : PQ
deriving Inhabited

/-- **The Hermite witness**: the rational part `h`, the remainder `r`, and `s·r.d + t·r.d′ = 1`. -/
structure HermW where
  h : BElt
  r : BElt
  s : PQ
  t : PQ
deriving Inhabited

/-- Coordinate `k` of `h′`, over the denominator `h.d² · E` (with `E bⱼ′ = Σ Mⱼₖ bₖ`):
`E (Hₖ′ h.d − Hₖ h.d′) + h.d Σⱼ Hⱼ Mⱼₖ`. -/
def dcoord (n : ℕ) (w : DerivW) (h : BElt) (k : ℕ) : PQ :=
  w.E * (CPolynomial.derivative (lget h.c k) * h.d - lget h.c k * CPolynomial.derivative h.d) +
    h.d * ((List.range n).map fun j => lget h.c j * mget w.M j k).sum

/-- **GI-D1. The Hermite check**: `g = h′ + r`, coordinate by coordinate (cross-multiplied), and
`r.d` squarefree by a Bézout pair. -/
def checkHerm (C : Curve) (B : OrderBasis) (w : DerivW) (g : BElt) (hw : HermW) : Bool :=
  let n := C.n
  let H := hw.h
  let R := hw.r
  checkDeriv C B w && g.d != 0 && H.d != 0 && R.d != 0 &&
  hw.s * R.d + hw.t * CPolynomial.derivative R.d == 1 &&
  (List.range n).all fun k =>
    lget g.c k * (H.d * H.d * w.E * R.d) ==
      g.d * R.d * dcoord n w H k + lget R.c k * (g.d * H.d * H.d * w.E)

/-- `uᵏ` by coordinates. -/
def cpow (c : MaxCert) (n : ℕ) (u : List PQ) (k : ℕ) : List PQ :=
  (List.range k).foldl (fun acc _ => cmul c n acc u) c.one

/-- **GI-D1. The nilpotency check:** `Gᵏ = D₁ · Q` coordinatewise (`r = G/D₁`). -/
def checkNil (C : Curve) (c : MaxCert) (R : BElt) (k : ℕ) (Q : List PQ) : Bool :=
  R.d != 0 && (List.range C.n).all fun j => lget (cpow c C.n R.c k) j == R.d * lget Q j

/-! ## GI-D2: problem data, witnesses, the remaining checks -/

/-- **GI-D2. Problem data:** the curve `f(x, y) = 0` and the integrand `g = (Σ numᵢ(x) yⁱ)/den(x)`,
given independently of every witness (rule 9c: the basis is a witness). -/
structure GInput where
  C : Curve
  num : List PQ
  den : PQ
deriving Inhabited

/-- The bad primes are listed: `A·f + Bc·f_y = Π πₖ^{exₖ}` over the listed fibres (polynomials in
`y` over `ℚ[x]`). Off the listed fibres, `f(α, Y)` is separable. -/
structure CoverW where
  ex : List ℕ
  A : List PQ
  Bc : List PQ
deriving Inhabited

/-- The linear-system witness: a solution `c` (indexed by `LIdx`, in `gIdx` order), or an
inconsistency vector `lam` (indexed by coordinate `k < n` and power `xᵐ`). -/
inductive LinW where
  | sol (c : List ℚ)
  | incons (lam : List (List ℚ))
deriving Inhabited

/-- **GI-D2. The certificate** (witnesses only, rule 9c):
* `a, irr` (G1's irreducibility); `B, mc` (`checkMax`); `Bi, mci` (`checkMaxAt` at infinity);
* `s` (the fibres over the bad primes and the fibre at infinity, ADR 0029's `WSupp`); `A` (a listed
  place of residue degree 1, so the constant field is `ℚ`: ADR 0029 D-S11/D-S12); `cov`;
* `dw` (derivative matrix); `g` (the integrand in the basis); `hw` (Hermite); `k, Q` (nilpotency);
* `qs` (per place over `∞`, the quotient series of the residue check); `lc` (ADR 0029's `L(D∞)`
  certificate, for the `D∞` the run computes); `lin`. -/
structure GCert where
  a : ℚ
  irr : IrrCert
  B : OrderBasis
  mc : MaxCert
  Bi : OrderBasis
  mci : MaxCert
  s : WSupp
  A : Bool × ℕ × ℕ
  cov : CoverW
  dw : DerivW
  g : BElt
  hw : HermW
  k : ℕ
  Q : List PQ
  qs : List (List PQ)
  lc : LCert
  lin : LinW
deriving Inhabited

/-- Equality of polynomials in `y` (lists, trailing zeros ignored). -/
def leqY (u v : List PQ) : Bool := (List.range (max u.length v.length)).all fun i => lget u i == lget v i

/-- **GI-D2. The cover check.** -/
def checkCover (C : Curve) (s : WSupp) (w : CoverW) : Bool :=
  w.ex.length == s.fins.length &&
  leqY (ladd (lmul w.A (fL C)) (lmul w.Bc (ldy (fL C)))) [piPow (s.fins.map (·.π)) w.ex]

/-- **GI-D2. The curve check:** irreducible over `ℚ(x)` (G1), maximal bases at the finite primes
and at infinity, a checked support, a listed place of residue degree 1 (the exact constant field),
and the bad primes listed. -/
def checkCurveG (inp : GInput) (c : GCert) : Bool :=
  checkIrr inp.C c.a c.irr && checkSupp inp.C c.B c.mc c.Bi c.mci c.s &&
  (if c.A.1 then c.A.2.2 < c.s.inf.places.length
   else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
  (c.s.placeAt c.A).μ.natDegree == 1 &&
  checkCover inp.C c.s c.cov

/-- **GI-D2. The source check:** `g = Σⱼ gⱼ bⱼ / g.d` equals `Σ numᵢ yⁱ / den` (cross-multiplied,
mod `f`). -/
def checkSrcG (inp : GInput) (c : GCert) : Bool :=
  let n := inp.C.n
  let B := c.B
  c.g.d != 0 && inp.den != 0 &&
  leqN n
    (yreduce n inp.C.low (lscale inp.den
      (lsum n fun j => lscale (lget c.g.c j * denExcept B n j) (B.num.getD j []))))
    (yreduce n inp.C.low (lscale (c.g.d * denExcept B n n) inp.num))

/-- The residue check at one place `w` over `∞`, for `r = vecL R.c / R.d`. With
`φ(r)·t^S·Q̃(t) = A(s, w)` (`infCoords`, `t = c·sᵉ`), the residue of `r dx` is a unit times the
coefficient of `s^{e + eS}` in `A/Q̃`; `q` is the quotient series, checked by multiplication below the
precision. -/
def checkResInfAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Bool :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  decide (K < 0) ||
    (decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0) &&
     nred w.μ (lget q K.toNat) == 0)

/-- **GI-D2. No residue at any place over `∞`.** -/
def checkResInf (C : Curve) (c : GCert) : Bool :=
  c.qs.length == c.s.inf.places.length &&
  (c.s.inf.places.zip c.qs).all fun wq => checkResInfAt C c.B c.hw.r wq.1 wq.2

/-- **GI-D2. `D∞`**, computed by the run: `max(0, e_P − ord_P r)` at each place over `∞` (`none` if
an order is not exact within the precision), and `0` at the listed finite places; `D∞ = 0` when
`r = 0` (so an exact integrand goes through the linear system with the solution `0`). -/
def dInf (C : Curve) (c : GCert) : Option Mults :=
  let os := c.s.inf.places.map fun w => (ordInf C c.B c.hw.r.d w c.hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)
  if c.hw.r.c.all (· == 0) then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), c.s.inf.places.map fun _ => 0⟩
  else if os.all Option.isSome then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), os.map (·.getD 0)⟩
  else none

/-- The index list of the certified basis `{xⁱ vⱼ : j < n, 0 ≤ i ≤ dⱼ}` (ADR 0029's `LIdx`). -/
def gIdx (n : ℕ) (lc : LCert) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (lc.d.getD j 0 + 1).toNat).map fun i => (j, i)

/-- The basis element `xⁱ vⱼ` as a `BElt` (`vⱼ = vecL Nⱼ / δ`). -/
def wElt (n : ℕ) (s : WSupp) (lc : LCert) (ji : ℕ × ℕ) : BElt :=
  ⟨(colN lc.N n ji.1).map (pX ^ ji.2 * ·), piPow (s.fins.map (·.π)) lc.dexp⟩

/-- The linear system's columns (`R.d · (xⁱvⱼ)′`, coordinate `k`, over `δ²E`) and right side
(`R.c_k · δ² E`): `Σ c_{ji} (xⁱvⱼ)′ = r` iff `Σ c_{ji} col_{ji} = rhs`. -/
def linCols (n : ℕ) (c : GCert) : List (List PQ) :=
  (gIdx n c.lc).map fun ji => (List.range n).map fun k => c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc ji) k

def linRhs (n : ℕ) (c : GCert) : List PQ :=
  let δ := piPow (c.s.fins.map (·.π)) c.lc.dexp
  (List.range n).map fun k => lget c.hw.r.c k * (δ * δ * c.dw.E)

/-- **GI-D2. The linear-system check.** -/
def checkLinG (n : ℕ) (c : GCert) : Bool :=
  let cols := linCols n c
  let rhs := linRhs n c
  match c.lin with
  | .sol cs =>
    cs.length == cols.length &&
    (List.range n).all fun k =>
      ((cs.zip cols).map fun cc => pC cc.1 * lget cc.2 k).sum == lget rhs k
  | .incons lam =>
    let form (u : List PQ) : ℚ :=
      ((List.range n).map fun k => ((List.range (lam.getD k []).length).map fun m =>
        (lam.getD k []).getD m 0 * (lget u k).coeff m).sum).sum
    cols.all (fun col => form col == 0) && form rhs != 0

/-! ## GI-D3: the answer type and the run -/

/-- **GI-D3.** Refusals, in the run's check order. -/
inductive GRefuse where
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | residueFinite
  | residueAtInfinity
  | boundRejected
  | linRejected
deriving DecidableEq, Repr, Inhabited

/-- **GI-D3.** Answers. -/
inductive GResult (inp : GInput) where
  | integral (c : GCert)
  | notElementary (c : GCert)
  | refused (r : GRefuse)
deriving Inhabited

/-- **GI-D4. The run** (a provenance body, rule 9c): every check is on the producer's witnesses
against `inp`; `D∞` is computed. -/
def rischGC (prod : GInput → GCert) (inp : GInput) : GResult inp :=
  let c := prod inp
  let n := inp.C.n
  if !checkCurveG inp c then .refused .notCurve
  else if !checkSrcG inp c then .refused .sourceMismatch
  else if !checkHerm inp.C c.B c.dw c.g c.hw then .refused .hermiteRejected
  else if !checkNil inp.C c.mc c.hw.r c.k c.Q then .refused .residueFinite
  else if !checkResInf inp.C c then .refused .residueAtInfinity
  else match dInf inp.C c with
    | none => .refused .boundRejected
    | some mD =>
      if !checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc then .refused .boundRejected
      else if !checkLinG n c then .refused .linRejected
      else match c.lin with
        | .sol _ => .integral c
        | .incons _ => .notElementary c

/-! ## GI-D5: meaning -/

/-- **GI-D5. A realization** of the curve in `L` over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`,
the constants are `Ck`, and `L = Ck(x, y)`. -/
structure GReal (inp : GInput) (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def GReal.vx (R : GReal inp Ck L) (p : PQ) : L := (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) R.x

/-- `Σ uᵢ(x) yⁱ` in `L`. -/
noncomputable def GReal.vy (R : GReal inp Ck L) (u : List PQ) : L :=
  ∑ i ∈ Finset.range u.length, R.vx (lget u i) * R.y ^ i

/-- The integrand's value. -/
noncomputable def GReal.gVal (R : GReal inp Ck L) : L := R.vy inp.num / R.vx inp.den

/-- The basis element `bⱼ = Nⱼ(y)/dⱼ(x)` in `L`. -/
noncomputable def GReal.bL (R : GReal inp Ck L) (B : OrderBasis) (j : ℕ) : L :=
  R.vy (B.num.getD j []) / R.vx (lget B.den j)

/-- A `BElt`'s value `Σⱼ cⱼ bⱼ / d` in `L`. -/
noncomputable def GReal.eVal (R : GReal inp Ck L) (B : OrderBasis) (e : BElt) : L :=
  (∑ j ∈ Finset.range inp.C.n, R.vx (lget e.c j) * R.bL B j) / R.vx e.d

/-- The antiderivative an `integral` answer carries: `h + Σ c_{ji} xⁱ vⱼ`. -/
noncomputable def GReal.antider (R : GReal inp Ck L) (c : GCert) : L :=
  R.eVal c.B c.hw.h +
    match c.lin with
    | .sol cs => ((cs.zip (gIdx inp.C.n c.lc)).map fun cj =>
        algebraMap ℚ L cj.1 * R.eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum
    | .incons _ => 0

/-- **GI-D5. What an answer means**, about the integrand `g` in `x`, `y`. `integral`: `g` is the
derivative of the certificate's antiderivative; `notElementary`: no elementary integral, new
constants allowed. Refusals claim nothing. -/
def GResult.Holds (R : GReal inp Ck L) : GResult inp → Prop
  | .integral c => R.gVal = (R.antider c)′
  | .notElementary _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-! ## Statements for sign-off -/

/-- **GI-S1 (GI2/GI3).** A checked curve is absolutely irreducible: `f` is irreducible over
`Ck(x)` for every algebraically closed `Ck` of characteristic 0 (from ADR 0029 D-S10–D-S12: the
listed place of residue degree 1 makes the constant field of `FF C` exactly `ℚ`). -/
theorem checkCurveG_absIrr (c : GCert) (h : checkCurveG inp c = true) :
    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
      (Polynomial.mapRingHom (algebraMap ℚ Ck)))) := by
  sorry

/-- **GI-S2 (GI1).** In a realization, the derivative matrix holds: `E·bᵢ′ = Σₖ Mᵢₖ bₖ`. -/
theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (h : checkDeriv inp.C c.B c.dw = true) (i : ℕ) (hi : i < inp.C.n) :
    R.vx c.dw.E * (R.bL c.B i)′ = ∑ k ∈ Finset.range inp.C.n, R.vx (mget c.dw.M i k) * R.bL c.B k := by
  sorry

/-- **GI-S3 (GI1).** The Hermite check and the source check: `g = h′ + r` in every realization. -/
theorem GReal.herm_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :
    R.gVal = (R.eVal c.B c.hw.h)′ + R.eVal c.B c.hw.r := by
  sorry

/-- **GI-S4 (GI2 + GI3), residue-free Liouville on a general curve.** With a checked curve, a
remainder `r` with no finite poles of `r dx` (`checkNil`) and no residue at the places over `∞`
(`checkResInf`): if `r` has an elementary integral (new constants allowed), it has an antiderivative
in `L`. -/
theorem residueFree_algebraic (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (hi : checkResInf inp.C c = true)
    (he : HasElementaryIntegralAnyConstants L (R.eVal c.B c.hw.r)) :
    ∃ v : L, v′ = R.eVal c.B c.hw.r := by
  sorry

/-- **GI-S5 (GI4), the bound.** An antiderivative of `r` lies in `Ck + span_Ck {xⁱ vⱼ}`, the span of
ADR 0029's certified basis of `L(D∞)` for the `D∞` the run computes. -/
theorem antideriv_bound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (mD : Mults) (hD : dInf inp.C c = some mD) (hl : checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true)
    (v : L) (hv : v′ = R.eVal c.B c.hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), v = algebraMap Ck L a +
      ((gIdx inp.C.n c.lc).map fun ji => algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum := by
  sorry

/-- **GI-S6 (GI4).** On a checked curve, with a checked Hermite certificate (so `r.d ≠ 0`; v2, review
H-1), an accepted inconsistency vector excludes every combination of the basis whose derivative is
`r`, over `Ck`. -/
theorem checkLinG_incons_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (lam : List (List ℚ)) (hlam : c.lin = .incons lam)
    (h : checkLinG inp.C.n c = true) (cs : ℕ × ℕ → Ck) :
    (((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum)′ ≠ R.eVal c.B c.hw.r := by
  sorry

/-- **GI-S7. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC_sound (prod : GInput → GCert) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC prod inp).Holds R := by
  sorry

/-- **GI-S8.** Each refusal occurs exactly when the checks fail in the run's order. -/
theorem rischGC_refused_iff (prod : GInput → GCert) (inp : GInput) (r : GRefuse) :
    rischGC prod inp = .refused r ↔
      let c := prod inp
      (r = .notCurve ∧ checkCurveG inp c = false) ∨
      (r = .sourceMismatch ∧ checkCurveG inp c = true ∧ checkSrcG inp c = false) ∨
      (r = .hermiteRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = false) ∨
      (r = .residueFinite ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = false) ∨
      (r = .residueAtInfinity ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = false) ∨
      (r = .boundRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = true ∧
        ∀ mD, dInf inp.C c = some mD → checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = false) ∨
      (r = .linRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = true ∧
        (∃ mD, dInf inp.C c = some mD ∧ checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true) ∧
        checkLinG inp.C.n c = false) := by
  sorry

/-- **GI-S9. Non-vacuity** (every "every realization" meaning has one): a checked curve has a
realization over every algebraically closed `Ck` of characteristic 0, in a field of the same
universe. -/
theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) (Ck : Type u) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L),
      Nonempty (GReal inp Ck L) := by
  sorry

/-- **GI-S10. Consistency:** two producers never give `integral` and `notElementary` on one input. -/
theorem rischGC_consistent (p₁ p₂ : GInput → GCert) (inp : GInput) (c₁ c₂ : GCert)
    (h₁ : rischGC p₁ inp = .integral c₁) (h₂ : rischGC p₂ inp = .notElementary c₂) : False := by
  sorry

end Risch.GCInt
```

## Appendix B: the tests (`~/scratch/adr32/prod/Data32.lean`, `prod/Linv32W.lean`, `Tests.lean`, `Ctl32.lean`, verbatim; compiled appended to Appendix A)

Data from `prod/prod32.py` (untrusted; ADR 0029's producer extended). The left inverses come from the checker's own band matrices (a second pass). `Ctl32.lean` is the reviewer's `d/CtlH.lean`, verbatim (v2: review H-1, M-1; permanent tests).

### Data32.lean

```lean
-- Generated by ~/scratch/adr32/prod/prod32.py (untrusted data for the checkers).

namespace Risch.GC

open CompPoly

def C_pic2 : Curve := ⟨3, [ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-108 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-108 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/8 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_pic2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-108 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-108 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/6 : ℚ)]], [(0 : PQ), ofList [(1/6 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)], ofList [(2 : ℚ)]], al := [(0 : PQ), ofList [(1/2 : ℚ)], ofList [(1/2 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ)], ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_pic2_q4 : PlaceW := { πIrr := ⟨5, [([0, 0, 0, 4], [3])]⟩, μ := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 4], [3])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/8 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/768 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/12288 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/294912 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11/679477248 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-19/10871635968 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)] }

def FW_pic20 : FibreW := ⟨ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_pic2_q4], []⟩

def PW_pic2_qinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(2/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic2 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic2_qinf], []⟩

def S_pic2 : WSupp := ⟨[FW_pic20], FWi_pic2⟩

def IA_pic2 : ℚ := (0 : ℚ)
def IC_pic2 : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_six2 : Curve := ⟨2, [ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/12 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (8 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_six2_r6 : PlaceW := { πIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, μ := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(0 : ℚ), (-1/12 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), ofList [(-5/48 : ℚ)], (0 : PQ), ofList [(85/13824 : ℚ)], (0 : PQ), ofList [(-55/663552 : ℚ)], (0 : PQ), ofList [(-1309/382205952 : ℚ)], (0 : PQ), ofList [(-371/2038431744 : ℚ)], (0 : PQ), ofList [(-7055/5283615080448 : ℚ)], (0 : PQ), ofList [(176545/253613523861504 : ℚ)], (0 : PQ), ofList [(17463139/292162779488452608 : ℚ)], (0 : PQ), ofList [(16996793/14023813415445725184 : ℚ)], (0 : PQ), ofList [(-826787141/4038858263648368852992 : ℚ)], (0 : PQ), ofList [(-467012105/21540577406124633882624 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)] }

def FW_six20 : FibreW := ⟨ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_six2_r6], []⟩

def PW_six2_rinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/8 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six2_rinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/8 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six2 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six2_rinfp, PW_six2_rinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six2 : WSupp := ⟨[FW_six20], FWi_six2⟩

def IA_six2 : ℚ := (0 : ℚ)
def IC_six2 : IrrCert := ⟨3, [([0, 2], [1])]⟩

def M_g_zero : Mults := ⟨[[(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_g_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_g_7inf : Mults := ⟨[[(0 : ℤ)]], [(7 : ℤ)]⟩
def LC_g_7inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

end Risch.GC
```

### Linv32W.lean

```lean
namespace Risch.GC
open CompPoly
def LCL_g_zero : LCert := { LC_g_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_g_7inf : LCert := { LC_g_7inf with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
end Risch.GC
```

### Tests.lean

```lean
/-! # ADR 0032 draft, Appendix B: tests (`#guard`s; data from `prod/prod32.py`, untrusted) -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Untrusted producers (Lean, for the tests): the residue quotient series and the linear solve -/

/-- The quotient series `q` with `q·den ≡ num` (mod `s^{K+1}`) at a place over `∞` (`den(0)` is a
nonzero rational: `Q̃(0) ≠ 0` and `t(0) = 0`). -/
def qProd (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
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

/-- Gaussian elimination over `ℚ` with row combinations tracked: a solution of `Σ cₜ colₜ = rhs`
(coefficients of `xᵐ` in each coordinate) or a row combination `λ` killing every column but not
`rhs`. -/
def solveLin (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let deg := (rhs ++ cols.flatten).foldl (fun a p => max a (p.natDegree + 1)) 1
  let rowsIdx := (List.range n).flatMap fun k => (List.range deg).map fun m => (k, m)
  let nr := rowsIdx.length
  let nc := cols.length
  -- augmented rows: [coefficients of columns | rhs | identity (row combination)]
  let rows : List (List ℚ) := (List.range nr).map fun r =>
    let (k, m) := rowsIdx.getD r (0, 0)
    (cols.map fun col => (lget col k).coeff m) ++ [(lget rhs k).coeff m] ++
      (List.range nr).map fun r' => if r = r' then 1 else 0
  -- forward elimination, recording pivot columns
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
  -- an inconsistent row: zero on the columns, nonzero on rhs
  match (List.range rs.length).find? (fun i => rk ≤ i ∧ (rs.getD i []).getD nc 0 ≠ 0) with
  | some i =>
    let lamFlat := ((rs.getD i []).drop (nc + 1))
    .incons ((List.range n).map fun k => (List.range deg).map fun m => lamFlat.getD (k * deg + m) 0)
  | none =>
    .sol ((List.range nc).map fun col =>
      match piv.find? (fun pc => pc.2 = col) with
      | some (r, _) => (rs.getD r []).getD nc 0
      | none => 0)

/-! ## The curve `y³ = x⁴ + 2` (genus 3): witnesses -/

def P2 : PQ := ofList [(2 : ℚ), 0, 0, 0, 1]

/-- `E bᵢ′ = Σ Mᵢₖ bₖ` on the power basis: `y′ = (4x³/3)·y/P`, `(y²)′ = (8x³/3)·y²/P`. -/
def DW2 : DerivW := ⟨P2, [[0, 0, 0], [0, pC (4/3) * pX ^ 3, 0], [0, 0, pC (8/3) * pX ^ 3]]⟩

/-- `−f + (y/3)·f_y = x⁴ + 2`. -/
def COV2 : CoverW := ⟨[1], [pC (-1)], [0, pC (1/3)]⟩

/-- The curve-level witnesses (the rational place: the place at infinity, `A = (true, 0, 0)`). -/
def base2 : GCert :=
  { a := IA_pic2, irr := IC_pic2, B := B_pic2, mc := MC_pic2, Bi := Bi_pic2, mci := MCi_pic2,
    s := S_pic2, A := (true, 0, 0), cov := COV2, dw := DW2, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- Fill in `qs` (one quotient series per place over `∞`) and the linear witness. -/
def finish2 (c : GCert) : GCert :=
  let c := { c with qs := c.s.inf.places.map fun w => qProd C_pic2 c.B c.hw.r w }
  { c with lin := solveLin 3 c }

/-- **Case 1, `notElementary`:** `g = 1/y = y²/P` (a holomorphic differential `dx/y`). `h = 0`,
`r = g`; `(y²)³ = P²`; `D∞ = 0`, `L(0) = ℚ`. -/
def IN1 : GInput := ⟨C_pic2, [0, 0, 1], P2⟩
def HW1 : HermW := ⟨⟨[], 1⟩, ⟨[0, 0, 1], P2⟩, pC (1/2), pC (-1/8) * pX⟩
def CE1 : GCert := finish2
  { base2 with g := ⟨[0, 0, 1], P2⟩, hw := HW1, k := 3, Q := [P2, 0, 0], lc := LCL_g_zero }

/-- **Case 2, `integral` through the linear system:** `g = (xy)′ = y(7x⁴ + 6)/(3P)`. `h = 0`,
`r = g`; `D∞ = 7·∞`; the system finds `xy`. -/
def IN2 : GInput := ⟨C_pic2, [0, ofList [6, 0, 0, 0, 7]], pC 3 * P2⟩
def G2c : PQ := ofList [6, 0, 0, 0, 7]
def Q2 : List PQ := [pC (1/3) * G2c ^ 3, 0, 0]
def HW2 : HermW := ⟨⟨[], 1⟩, ⟨[0, G2c, 0], pC 3 * P2⟩, pC (1/6), pC (-1/24) * pX⟩
def CE2 : GCert := finish2
  { base2 with g := ⟨[0, G2c, 0], pC 3 * P2⟩, hw := HW2, k := 3, Q := Q2, lc := LCL_g_7inf }

/-- **Case 3, `integral` by Hermite alone:** `g = x³/y² = x³y/P = ((3/4)y)′`; `r = 0`, `D∞ = 0`. -/
def IN3 : GInput := ⟨C_pic2, [0, pX ^ 3], P2⟩
def HW3 : HermW := ⟨⟨[0, pC (3/4), 0], 1⟩, ⟨[], 1⟩, 1, 0⟩
def CE3 : GCert := finish2 { base2 with g := ⟨[0, pX ^ 3, 0], P2⟩, hw := HW3, k := 1, Q := [], lc := LCL_g_zero }

/-! ## Honest inputs: every check passes, and the run answers -/

#guard checkCurveG IN1 CE1
#guard checkSrcG IN1 CE1 && checkSrcG IN2 CE2 && checkSrcG IN3 CE3
#guard checkHerm C_pic2 B_pic2 DW2 CE1.g CE1.hw && checkHerm C_pic2 B_pic2 DW2 CE2.g CE2.hw &&
  checkHerm C_pic2 B_pic2 DW2 CE3.g CE3.hw
#guard checkNil C_pic2 MC_pic2 CE1.hw.r 3 CE1.Q && checkNil C_pic2 MC_pic2 CE2.hw.r 3 CE2.Q &&
  checkNil C_pic2 MC_pic2 CE3.hw.r 1 CE3.Q
#guard checkResInf C_pic2 CE1 && checkResInf C_pic2 CE2 && checkResInf C_pic2 CE3
#guard (dInf C_pic2 CE1).map (·.inf) == some [0] && (dInf C_pic2 CE2).map (·.inf) == some [7] &&
  (dInf C_pic2 CE3).map (·.inf) == some [0]
#guard checkL C_pic2 B_pic2 MC_pic2 Bi_pic2 MCi_pic2 S_pic2 M_g_zero LCL_g_zero &&
  checkL C_pic2 B_pic2 MC_pic2 Bi_pic2 MCi_pic2 S_pic2 M_g_7inf LCL_g_7inf
#guard checkLinG 3 CE1 && checkLinG 3 CE2 && checkLinG 3 CE3
#guard match rischGC (fun _ => CE1) IN1 with | .notElementary _ => true | _ => false
#guard match rischGC (fun _ => CE2) IN2 with | .integral _ => true | _ => false
#guard match rischGC (fun _ => CE3) IN3 with | .integral _ => true | _ => false

/-! ## Forgeries (rule 9b): each refused, at its exit (degenerate witnesses included) -/

def reason (r : GResult inp) : Option GRefuse := match r with | .refused x => some x | _ => none

-- notCurve: the bad prime not listed (no fibre over `x⁴ + 2`; the cover's product is then `1`)
def S2nofib : WSupp := ⟨[], FWi_pic2⟩
#guard reason (rischGC (fun _ => { CE1 with s := S2nofib, cov := ⟨[], [pC (-1)], [0, pC (1/3)]⟩ }) IN1) == some .notCurve
-- notCurve: the "rational place" is the degree-4 place over `x⁴ + 2`
#guard reason (rischGC (fun _ => { CE1 with A := (false, 0, 0) }) IN1) == some .notCurve
-- notCurve: the place index out of range (the default witness is not rational either way)
#guard reason (rischGC (fun _ => { CE1 with A := (true, 5, 5) }) IN1) == some .notCurve
-- notCurve: a cover with the wrong multiplier
#guard reason (rischGC (fun _ => { CE1 with cov := ⟨[1], [pC (-2)], [0, pC (1/3)]⟩ }) IN1) == some .notCurve
-- notCurve: another curve's irreducibility certificate (`y³ − 2` at `x = 1` is `y³ − 3`)
#guard reason (rischGC (fun _ => { CE1 with a := 1 }) IN1) == some .notCurve

-- sourceMismatch: case 1's integrand in the basis, for case 2's input
#guard reason (rischGC (fun _ => CE1) IN2) == some .sourceMismatch
-- sourceMismatch (degenerate): `g.d = 0`, and `den = 0` in the input
#guard reason (rischGC (fun _ => { CE1 with g := ⟨[0, 0, 1], 0⟩ }) IN1) == some .sourceMismatch
#guard reason (rischGC (fun _ => CE1) ⟨C_pic2, [0, 0, 1], 0⟩) == some .sourceMismatch

-- hermiteRejected: a perturbed derivative matrix; degenerate `E = 0, M = 0`
#guard reason (rischGC (fun _ => { CE1 with dw := ⟨P2, [[0, 0, 0], [0, pX ^ 3, 0], [0, 0, pC (8/3) * pX ^ 3]]⟩ }) IN1) == some .hermiteRejected
#guard reason (rischGC (fun _ => { CE1 with dw := ⟨0, []⟩ }) IN1) == some .hermiteRejected
-- hermiteRejected: the remainder perturbed (`r = g + 1`)
#guard reason (rischGC (fun _ => { CE1 with hw := { HW1 with r := ⟨[P2, 0, 1], P2⟩ } }) IN1) == some .hermiteRejected
-- hermiteRejected: a non-squarefree denominator (`r = g` over `P²`; no Bézout pair exists, the
-- forger's best is the one for `P`)
#guard reason (rischGC (fun _ => { CE1 with hw := { HW1 with r := ⟨[0, 0, P2], P2 * P2⟩ } }) IN1) == some .hermiteRejected
-- hermiteRejected (degenerate): `h.d = 0`, `r.d = 0`
#guard reason (rischGC (fun _ => { CE1 with hw := { HW1 with h := ⟨[], 0⟩ } }) IN1) == some .hermiteRejected
#guard reason (rischGC (fun _ => { CE1 with hw := { HW1 with r := ⟨[0, 0, 1], 0⟩ } }) IN1) == some .hermiteRejected

-- residueFinite: a wrong nilpotency quotient; the wrong power; `k = 0`
#guard reason (rischGC (fun _ => { CE1 with Q := [P2 + 1, 0, 0] }) IN1) == some .residueFinite
#guard reason (rischGC (fun _ => { CE1 with k := 2 }) IN1) == some .residueFinite
#guard reason (rischGC (fun _ => { CE1 with k := 0, Q := [1, 0, 0] }) IN1) == some .residueFinite

-- residueAtInfinity: a perturbed quotient series; an empty list of series
#guard reason (rischGC (fun _ => { CE1 with qs := CE1.qs.map fun q => q.map (· + 1) }) IN1) == some .residueAtInfinity
#guard reason (rischGC (fun _ => { CE1 with qs := [] }) IN1) == some .residueAtInfinity

-- boundRejected: **case 2 certified against `L(0)`** (the run computes `D∞ = 7·∞`; accepting
-- `L(0)` would give a false `notElementary`, since `L(0) = ℚ` has no antiderivative of `r`)
#guard reason (rischGC (fun _ => { CE2 with lc := LCL_g_zero, lin := solveLin 3 { CE2 with lc := LCL_g_zero } }) IN2) == some .boundRejected
-- the forgery's linear system alone would accept the inconsistency (so the refusal is `checkL`'s)
#guard match solveLin 3 { CE2 with lc := LCL_g_zero } with
  | .incons _ => checkLinG 3 { CE2 with lc := LCL_g_zero, lin := solveLin 3 { CE2 with lc := LCL_g_zero } }
  | _ => false
-- boundRejected (degenerate): the default `LCert`
#guard reason (rischGC (fun _ => { CE2 with lc := default }) IN2) == some .boundRejected

-- linRejected: an inconsistency vector for case 2 (a solution exists); a perturbed solution; `λ = 0`
#guard reason (rischGC (fun _ => { CE2 with lin := CE1.lin }) IN2) == some .linRejected
#guard reason (rischGC (fun _ => { CE2 with lin := match CE2.lin with | .sol cs => .sol (cs.map (· + 1)) | l => l }) IN2) == some .linRejected
#guard reason (rischGC (fun _ => { CE1 with lin := .incons [[], [], []] }) IN1) == some .linRejected
-- linRejected: a solution vector of the wrong length (the empty one) for case 1
#guard reason (rischGC (fun _ => { CE1 with lin := .sol [] }) IN1) == some .linRejected

/-! ## The residue exit: `y² = x⁶ + 2` (genus 2, two rational places at infinity)

`g = x²/y = x²y/P` has no finite poles (`(x²y)² = x⁴·P`), but residues `±1/3` at `∞±`
(`∫ x² dx/y` has a log part). The run refuses it (`residueAtInfinity`): the honest input of that
exit. A forger cannot claim a zero residue: `den(0) ≠ 0` makes the quotient series unique. -/

def P6 : PQ := ofList [(2 : ℚ), 0, 0, 0, 0, 0, 1]
def DW6 : DerivW := ⟨P6, [[0, 0], [0, pC 3 * pX ^ 5]]⟩
def IN6 : GInput := ⟨C_six2, [0, pX ^ 2], P6⟩
def HW6 : HermW := ⟨⟨[], 1⟩, ⟨[0, pX ^ 2], P6⟩, pC (1/2), pC (-1/12) * pX⟩
def CE6 : GCert :=
  let c : GCert :=
    { a := IA_six2, irr := IC_six2, B := B_six2, mc := MC_six2, Bi := Bi_six2, mci := MCi_six2,
      s := S_six2, A := (true, 0, 0), cov := ⟨[1], [pC (-1)], [0, pC (1/2)]⟩, dw := DW6,
      g := ⟨[0, pX ^ 2], P6⟩, hw := HW6, k := 2, Q := [pX ^ 4, 0], qs := [], lc := default, lin := .sol [] }
  { c with qs := c.s.inf.places.map fun w => qProd C_six2 c.B c.hw.r w }

#guard checkCurveG IN6 CE6 && checkSrcG IN6 CE6 && checkHerm C_six2 B_six2 DW6 CE6.g CE6.hw &&
  checkNil C_six2 MC_six2 CE6.hw.r 2 CE6.Q
#guard reason (rischGC (fun _ => CE6) IN6) == some .residueAtInfinity
-- the forgery: the quotient series with its residue coefficient zeroed
#guard reason (rischGC (fun _ => { CE6 with qs := CE6.qs.map fun q => q.dropLast ++ [0] }) IN6) ==
  some .residueAtInfinity
-- the honest residue-free integrand on the same curve, `g = y′ = 3x⁵y/P`
-- passes the residue check (exact differentials have zero residues)
def HW6e : HermW := ⟨⟨[], 1⟩, ⟨[0, pC 3 * pX ^ 5], P6⟩, pC (1/2), pC (-1/12) * pX⟩
def CE6e : GCert :=
  let c : GCert := { CE6 with g := ⟨[0, pC 3 * pX ^ 5], P6⟩, hw := HW6e, k := 2, Q := [pC 9 * pX ^ 10, 0] }
  { c with qs := c.s.inf.places.map fun w => qProd C_six2 c.B c.hw.r w }
#guard checkResInf C_six2 CE6e && checkNil C_six2 MC_six2 CE6e.hw.r 2 CE6e.Q

/-! ## Forgeries added for the mutation run's survivors (C2, S1, S2, L3) -/

-- C2: a support failing `checkSupp` (the fibre listed twice: distinct `π` fails), with a cover
-- that still holds (`ex = [1, 0]`)
#guard reason (rischGC (fun _ => { CE1 with s := ⟨[FW_pic20, FW_pic20], FWi_pic2⟩, cov := ⟨[1, 0], [pC (-1)], [0, pC (1/3)]⟩ }) IN1) == some .notCurve
-- S1: the integrand in the basis as `0/0` (the cross-multiplication alone accepts it)
#guard reason (rischGC (fun _ => { CE1 with g := ⟨[], 0⟩ }) IN1) == some .sourceMismatch
-- S2: the input `0/0` with case 1's certificate (without `den ≠ 0` the run would answer
-- `notElementary` for an integrand whose value is `0`)
#guard reason (rischGC (fun _ => CE1) ⟨C_pic2, [], 0⟩) == some .sourceMismatch
-- L3: for case 2 (a solution exists), a form that hits the right side (`x⁰` of coordinate 1, `12`)
-- without killing the columns
#guard reason (rischGC (fun _ => { CE2 with lin := .incons [[], [1], []] }) IN2) == some .linRejected

/-! ## Degenerate inputs (checklist 2): a constant integrand, and the zero integrand -/

-- `g = 1`: `h = x`, `r = 0`; `integral`
def IN4 : GInput := ⟨C_pic2, [1], 1⟩
def HW4 : HermW := ⟨⟨[pX, 0, 0], 1⟩, ⟨[], 1⟩, 1, 0⟩
def CE4 : GCert := finish2 { base2 with g := ⟨[1, 0, 0], 1⟩, hw := HW4, k := 1, Q := [], lc := LCL_g_zero }
#guard match rischGC (fun _ => CE4) IN4 with | .integral _ => true | _ => false
-- `g = 0`: `h = 0`, `r = 0`; `integral` (the antiderivative `0`)
def IN5 : GInput := ⟨C_pic2, [], 1⟩
def HW5 : HermW := ⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩
def CE5 : GCert := finish2 { base2 with g := ⟨[], 1⟩, hw := HW5, k := 1, Q := [], lc := LCL_g_zero }
#guard match rischGC (fun _ => CE5) IN5 with | .integral _ => true | _ => false
-- a constant remainder denominator `D₁ = 1` with `r = G` integral and nonzero (`r = y`, no finite poles):
-- `checkNil` accepts it with `k = 1`, `Q = G`; the run then decides `∫ y` (`notElementary`, as
-- Chebyshev's criterion agrees: `∫ (x⁴ + 2)^{1/3} dx`, `(m + 1)/n + p = 7/12 ∉ ℤ`; `D∞ = 7·∞`)
def IN7 : GInput := ⟨C_pic2, [0, 1], 1⟩
def HW7 : HermW := ⟨⟨[], 1⟩, ⟨[0, 1, 0], 1⟩, 1, 0⟩
def CE7 : GCert := finish2 { base2 with g := ⟨[0, 1, 0], 1⟩, hw := HW7, k := 1, Q := [0, 1, 0], lc := LCL_g_7inf }
#guard checkNil C_pic2 MC_pic2 CE7.hw.r 1 CE7.Q
#guard (dInf C_pic2 CE7).map (·.inf) == some [7]
#guard match rischGC (fun _ => CE7) IN7 with | .notElementary _ => true | _ => false

end Risch.GCInt
```

### Ctl32.lean (the review's controls)

```lean

/-! # Review controls (ADR 0032 v1 review; appended to Appendix A + B) -/

namespace Risch.GCInt
open Risch.GC CompPoly

/-! ## C1. GI-S6 (`checkLinG_incons_sound`) is false as stated: `r.d = 0` -/

/-- Case 1's certificate with the remainder's denominator `0` (GI-S6 does not assume `checkHerm`),
the default `LCert`, and `λ = [[1]]`. -/
def cX : GCert := { CE1 with hw := { HW1 with r := ⟨[1, 0, 0], 0⟩ }, lc := default, lin := .incons [[1]] }

#guard checkCurveG IN1 cX                      -- hc
#guard checkDeriv IN1.C cX.B cX.dw             -- hd
#guard checkLinG IN1.C.n cX                    -- h (all columns are 0; form(rhs) = 2)
#guard checkHerm IN1.C cX.B cX.dw cX.g cX.hw == false   -- the run never gets here: checkHerm refuses

universe v

/-- In **every** realization, `cs = 0` gives `(Σ 0)′ = 0 = r` (`r = (…)/0 = 0` in Lean). So GI-S6's
conclusion fails for `cX`, while its hypotheses hold (the guards above). -/
theorem gis6_counter {Ck L : Type v} [Field Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
    (R : GReal IN1 Ck L) :
    (((gIdx IN1.C.n cX.lc).map fun ji =>
      algebraMap Ck L ((fun _ => (0 : Ck)) ji) * R.eVal cX.B (wElt IN1.C.n cX.s cX.lc ji)).sum)′ =
      R.eVal cX.B cX.hw.r := by
  have h0 : R.vx (0 : PQ) = 0 := by
    simp [GReal.vx, CPolynomial.toPoly_zero]
  simp only [GReal.eVal, cX, h0, div_zero, map_zero, zero_mul, List.map_const', List.sum_replicate,
    smul_zero, Derivation.map_zero]

/-! ## C2. The R2 mutant is reachable: short place witnesses at infinity on `y² = x⁶ + 2` -/

/-- `w = ±1 + t²Z` on `w² = 1 + 2t⁶`: `N = M = 2`, `h(Z) = ±2Z`, simple root `0`. -/
def PWs_p : PlaceW := { PW_six2_rinfp with ys := [1, 0], M := 2, z0 := 0, dinv := pC (1/2) }
def PWs_m : PlaceW := { PW_six2_rinfm with ys := [-1, 0], M := 2, z0 := 0, dinv := pC (-1/2) }
def FWis : FibreW := ⟨pX, [PWs_p, PWs_m], [[pC (-1), 1]]⟩
def S_short : WSupp := ⟨[FW_six20], FWis⟩

#guard checkFibre C_six2.atInf Bi_six2 FWis
#guard checkSupp C_six2 B_six2 MC_six2 Bi_six2 MCi_six2 S_short

/-- `g = r = x⁸y` (`D₁ = 1`): residues `∓1/2·unit` at `∞±` (`y = ±(x³ + x⁻³ − x⁻⁹/2 + …)`).
`∫ x⁸ √(x⁶+2) dx = algebraic − (1/6) log(x³ + y)` is elementary. -/
def IN8 : GInput := ⟨C_six2, [0, pX ^ 8], 1⟩
def HW8 : HermW := ⟨⟨[], 1⟩, ⟨[0, pX ^ 8], 1⟩, 1, 0⟩
def mk8 (s : WSupp) : GCert :=
  let c : GCert := { CE6 with s := s, g := ⟨[0, pX ^ 8], 1⟩, hw := HW8, k := 1, Q := [0, pX ^ 8] }
  { c with qs := c.s.inf.places.map fun w => qProd C_six2 c.B c.hw.r w }
def CE8s : GCert := mk8 S_short
def CE8 : GCert := mk8 S_six2

#guard checkCurveG IN8 CE8s && checkSrcG IN8 CE8s && checkHerm C_six2 B_six2 DW6 CE8s.g CE8s.hw &&
  checkNil C_six2 MC_six2 CE8s.hw.r 1 CE8s.Q
-- honest witnesses: the residue coefficient (index K = e + eS = 12) is nonzero; refused
#guard (CE8.qs.map fun q => lget q 12) == [pC (-1/2), pC (1/2)]
#guard reason (rischGC (fun _ => CE8) IN8) == some .residueAtInfinity
-- short witnesses: the draft refuses only because K = 12 ≥ N = 2 (R2's conjunct)
#guard reason (rischGC (fun _ => CE8s) IN8) == some .residueAtInfinity
#guard (CE8s.qs.map fun q => lget q 12) == [0, 0]

/-- The R2 mutant (`decide (K < N) &&` removed), verbatim otherwise. -/
def checkResInfAtR2 (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Bool :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  decide (K < 0) ||
    ((List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0) &&
     nred w.μ (lget q K.toNat) == 0)
def checkResInfR2 (C : Curve) (c : GCert) : Bool :=
  c.qs.length == c.s.inf.places.length &&
  (c.s.inf.places.zip c.qs).all fun wq => checkResInfAtR2 C c.B c.hw.r wq.1 wq.2

-- the mutant accepts the residue-ful remainder (residues ±1/2 read as 0) …
#guard checkResInfR2 C_six2 CE8s
-- … and the run would continue with exact orders (D∞ = 12∞₊ + 12∞₋), to `checkL` and the system
#guard (dInf C_six2 CE8s).map (·.inf) == some [12, 12]
-- the honest-witness control: the mutant still refuses CE8
#guard checkResInfR2 C_six2 CE8 == false

end Risch.GCInt
```

## Build record: GI1 (the first milestone), branch `gc-gi1` (2026-11-15)

**Proved** (standard axioms only), statements verbatim from Appendix A: GI-S2 `GReal.deriv_bL`,
GI-S3 `GReal.herm_sound`. No statement or encoding changed (T6 not reached).

**Files** (`Risch/GCInt/`, 990 lines; estimate 800–1,500):
- `Defs.lean`: Appendix A's definitions GI-D1–GI-D5, verbatim.
- `Herm.lean`: the spike's `deriv_bE`, `deriv_val`, `herm_sound`, `mem_prime_of_checkNil` in `FF C`,
  unchanged except for the namespace. **GI-D6 is a local instance** (`instFactMonic`), as the lead
  answered.
- `Real.lean`: the differential ring hom `R.toFF : FF C → L`:
  - `x` is transcendental over `ℚ` in `L` (its minimal polynomial `q` would give `q′(x)·x′ = 0`
    with `x′ = 1`, against separability);
  - `Φ₀ : ℚ(x) → L` (`RatFunc.liftRingHom`) commutes with the derivations (the quotient rule);
  - `AdjoinRoot.lift Φ₀ y` commutes with them (Mathlib's `deriv_aeval_eq` on both sides; `f(y) = 0`
    pins `y′`);
  - its values on `ιA`, `yval`, `bE` and `BElt.val`.
- `GI1.lean`: the source check in `FF C` (`src_val`); GI-S2 and GI-S3, transferred by `R.toFF`.

**Tests:**
- `Test/Adr32Checks.lean` (Appendix B verbatim, against `main`'s definitions): 64 `#guard`s pass,
  12.2 s, peak RSS 4.0 GB (T7 not reached).
- `Test/Adr32Statements.lean` (GI-S2, GI-S3 verbatim; `type_of%` compared at universe `0`, the
  statements being universe-polymorphic; `#same_binders`) with `scripts/test_adr32_statements.py`
  (2 positive, 9 negative controls; passes), and its `fullsuite.sh` step. **Trust base: signed off by
  the lead, 2026-11-15.**
- Lemma map: RISCH-178.

**Commands run** (on `gc-gi1`, based on `main` after ADR 0032 and `gc-producers` landed):
- `lake build`: `Build completed successfully (3867 jobs).`
- `scripts/check_axioms.sh`: `axiom audit passed (16613 declarations, 25 CompPoly bridge declarations)`
- `python3 scripts/check_imports.py`: `import check passed (557 files under Risch/, all imported)`
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (234 proved rows, 24 superseded rows,
  22 headlines checked, 373 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`
- `scripts/ci_local/preflight.sh`: `preflight: passed`
- `python3 scripts/test_adr32_statements.py`: `Adr32Statements negative control passed (2 positive, 9 negative controls)`
- `#print axioms` for GI-S2 and GI-S3: `[propext, Classical.choice, Quot.sound]`

**Sign-off (the lead, 2026-11-15):** the statement check, its control and the fullsuite step. In the
same merge: the two leftover `#print axioms` lines removed from `Risch/GC/Div/G4c.lean` (the lead).
Next: the gate (`gate_merge.sh gc-gi1`), then GI2.


## Amendment A1 (found during the build; T5; signed off by the lead, 2026-11-15)

**The finding.** GI-S1 claims `f` irreducible over `Ck(x)` for every algebraically closed `Ck` of
characteristic 0 (`ℂ` included).
- Step 1 is proved on `gc-gi2` (`irreducible_map_FF`: with a rational place, an irreducible
  `m ∈ ℚ[Z]` stays irreducible over `FF C`).
- The rest, for arbitrary `Ck`, needs regular-extension theory: `Ck ⊗_ℚ FF C` a domain. That means a
  reduction to finitely generated subfields, an induction along a transcendence basis, and a finite
  separable step.
- Mathlib has only the finite Galois case of linear disjointness, and geometric integrality only for
  schemes. The estimate is 1,200–2,500 lines, over **T5**'s 1,000-line cap.

**The lead's decision (option (c)):**
1. **GI-D5's realization gains `deg : [L : Ck(x)] = n`**
   (`Module.finrank (IntermediateField.adjoin Ck {x}) L = inp.C.n`).
   - It holds for every curve the checks accept: their constant field is exactly `ℚ` (ADR 0029
     D-S10), so `f` stays irreducible over `Ck(x)`.
   - So the meaning of answers is unchanged on every accepted input, and it still speaks of every
     algebraically closed `Ck`.
   - The places of GI-S4's family use `deg`, through `L ≅ Ck(x)[Y]/(f)`.
2. **GI-S9 is restated over `ℚ̄`.** Non-vacuity needs one realization, and over `ℚ̄` option (b)'s
   argument suffices:
   - a factorization of `f` over `ℚ̄(x)` lives over a number field `ℚ(θ)`;
   - step 1 makes `FF C[Z]/(m_θ)` a field of degree `n` over `ℚ(θ)(x)`;
   - so `f` is irreducible over `ℚ̄(x)`, and `Frac(ℚ̄(x)[Y]/(f))` is a realization.
3. **GI-S1** is needed only inside GI-S9's proof, at `Ck = ℚ̄`. It is restated with
   `Ck := AlgebraicClosure ℚ`.

**Follow-up (a)** (recorded, not scheduled): regular-extension theory, to drop `deg` and state GI-S1
and GI-S9 for every algebraically closed `Ck`.

**The new texts** (Appendix A's GI-D5 gains the field; GI-S1 and GI-S9 are restated):

```lean
  /-- **(ADR 0032 amendment A1, the lead 2026-11-15.)** `[L : Ck(x)] = n`. It holds for every curve
  the checks accept: their constant field is exactly `ℚ` (ADR 0029 D-S10), so `f` stays irreducible
  over `Ck(x)`. Removing it needs regular-extension theory (`Ck ⊗_ℚ FF C` a domain for every
  algebraically closed `Ck`), recorded as follow-up (a). -/
  deg : Module.finrank (IntermediateField.adjoin Ck {x}) L = inp.C.n

/-- **GI-S1 (GI2; amendment A1).** A checked curve is irreducible over `ℚ̄(x)`. -/
theorem checkCurveG_absIrr (c : GCert) (h : checkCurveG inp c = true) :
    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))
      (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) := by
  sorry

/-- **GI-S9 (amendment A1). Non-vacuity:** a checked curve has a realization over `ℚ̄`. -/
theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by
  sorry
```

**Checks:**
- The statement check pins the field (`example … := R.deg` in `Test/Adr32Statements.lean`).
  Removing the field from `GReal` makes that file fail: checked on `gc-gi2` by removing it,
  rebuilding, and compiling (`Invalid field 'deg'`).
- Two new perturbations (the pin with the wrong degree; the pin over `Ck(y)`) fail. The negative
  control: 2 positive, 11 negative, passes.
- `Test/Adr32Checks.lean` compiles unchanged: no test constructs a `GReal`.
- GI-S2 and GI-S3 are unaffected (their proofs read no field of `GReal` but `x`, `y`, `x_deriv` and
  `curve`).

**Statements changed:** GI-D5 (the field), GI-S1 and GI-S9 (restated). No other statement changed.

## Build record: GI2–GI4 (the second milestone), branch `gc-gi2` (2026-11-16)

**Proved** (standard axioms only), every statement verbatim from Appendix A as amended by A1:
GI-S1 `checkCurveG_absIrr`, GI-S4 `residueFree_algebraic`, GI-S5 `antideriv_bound`, GI-S6
`checkLinG_incons_sound`, GI-S7 `rischGC_sound`, GI-S8 `rischGC_refused_iff`, GI-S9 `exists_gReal`,
GI-S10 `rischGC_consistent`. With GI1's GI-S2 and GI-S3, **all of ADR 0032's statements are proved**.
No statement or encoding changed beyond amendment A1 (signed off during the build).

**Files** (`Risch/GCInt/`, 4,664 new lines):

| stage | files | lines | estimate |
|---|---|---|---|
| GI2 | `AbsIrr`, `AbsIrrQbar` (GI-S1), `Family` (the base-agnostic `DPlace`, `residueFree_of_family`), `Places`, `PlaceOf` (a place of `L` from series data; derivation compatibility), `Cover` (the cover check; Hensel places), `Witnessed` (witnessed places, finite and over `∞`), `Nil`, `NilCheck` (Decisions 5), `ResInf` (Decisions 6), `Fam` (the family and its residues), `GIS9` | 2,050 | 2,000–4,000 |
| GI3 | `Complete` (the embedding lemma; `t ↦ λsᵏ`; the closing step), `Embed` (good fibres), `EmbedFib` (witnessed fibres: `n` distinct embeddings over each root of `π`), `GIS4` (listed fibres, `∞`, completeness, GI-S4) | 1,193 | 2,000–4,500 |
| GI4 | `Run` (GI-S8), `Lin` (G1's basis over `Ck(x)`; GI-S6), `Bound`, `Coords`, `Descent`, `GIS5` (GI-S5), `GIS7` (GI-S7, GI-S10) | 1,421 | 2,600–5,300 |

**How the proofs go** (proof-internal; no statement mentions places):
- *The family* (Decisions 4): a ring hom `FF C → Ck((t))` with non-constant `x` gives a place of `L`
  (`GReal.placeOf`, via `L = Ck(x)[Y]/(f)`, i.e. A1's `deg`), with `ld ∘ φ = (φ ∘ ′)·ld s`
  (`deriv_eq_of_adjoin` on `{x, y}` and the bivariate chain rule). Hensel places at every root off the
  listed fibres (`checkCover`), G2's witnessed places under each `θ ↦ θⱼ`, and the places over `∞`
  through `phiInf`.
- *Residues* (Decisions 5, 6): `res_p(r dx) = 0` at every place where `x` has no pole
  (`GReal.res_r_finite`, the nilpotency check and the squarefree bound) and at every witnessed place over
  `∞` (`GReal.res_r_inf`, the quotient-series witness); `GReal.res_fam`.
- *Completeness* ("no zeros or poles ⇒ constant"): `n = [L : Ck(x)]` distinct embeddings over a common
  `τ` bound the coefficients of every minimal polynomial (`coeff_minpoly_mem`). At the good fibres they
  are the Hensel places; at a witnessed fibre (finite or `∞`) the places `(i, θ, ζ)` reparametrized by
  `t ↦ λζ s^{E/eᵢ}` (`lsub`), distinct by the separator, residue-generator and uniformizer witnesses,
  and exactly `n` over each root of `π` (at most `n` by `card_algHom_le_finrank`, `n·deg π` in total by
  the fibre sum). A pole-free rational function is constant (Hyp's `ratFunc_const`).
- *GI-S5*: the antiderivative's orders (`≥ 0` where `x` has no pole; `≥ -D∞(P)` at `∞`, Trager's
  Lemma 3 through `ld φ(v) = φ(r)·w`); polynomial coordinates `Hπ(x)ᴺ v = Σ Pₖ(x) bₖ` (at an unlisted
  `α`, the values `[σᵢ(bₖ)](0)` at the `n` Hensel points are invertible: the Vandermonde of the `βᵢ`
  factors through them); a `ℚ`-basis `γ` of the coefficients gives `v = Σ γ_s z_s` with `z_s ∈ FF C`;
  each `z_s` lies in ADR 0029's `L(D∞)` over `ℚ` (descent: `Σ γ_s ρ_θ(c_s) = 0` at all conjugates `θ`
  forces `c_s = 0`), so D-S4 (`L_basis`) applies.

**Deviation from the plan (proof-internal, recorded):** route (a) planned to generalize ADR 0029's
`Key` lemmas to `K[X]` and apply them over `Ck`. The build generalized them (31654a2) and then proved
GI-S5 by the descent above, which uses ADR 0029's `ℚ` theorem unchanged; the generalization, unused and
deferred by the lead as the integrator spike's item 3, was reverted (56c156e). `gc-gi2` changes no file
under `Risch/GC/`.

**Integrator architecture §4.3** (lead, 2026-11-15): items 1, 2 and 6 adopted proof-internally
(`implicit_gen`, `φP_deriv_gen`, `DPlace.ld_x`; the per-place residue lemmas apart from completeness;
`x′ = 1` only in `GReal.ld_s_eq`, `DPlace.w_eq`, `aeval_x_ne_zero_Ck`). GI-D1's derivation as a value
waits for the integrator's S3/S4 (lead). Items 3–5 wait.

**Required listing I2 discharged:** with the mutant (`os.all Option.isSome` → `true` in `dInf`)
applied, GI-S5's proof fails at `Bound.lean:138` (`v_bound_inf`, where `dInf`'s exactness gives the
order of `r` at `Pᵢ`). Reverted.

**Tests:**
- `Test/Adr32Statements.lean`: all ten statements verbatim (`type_of%` at universe `0` where
  polymorphic; `#same_binders`); A1's degree pin. `scripts/test_adr32_statements.py`: 2 positive,
  22 negative controls, passes. The rows added during the build (GI-S1, GI-S9, GI-S4 with the `open`
  line change: approved by the lead, 2026-11-16; GI-S5, S6, S7, S8, S10: rows in the established
  pattern, reported).
- `Test/Adr32Checks.lean` unchanged (Appendix B).
- Lemma map: RISCH-178 extended to all of ADR 0032's statements.
- Times and peak memory (`/usr/bin/time -v lake env lean`, under the gate lock): `Test/Adr32Checks.lean`
  20.5 s, 3.8 GB; `Test/Adr32Statements.lean` 2.2 s, 3.9 GB (T7 not reached).

**After ADR 0033's N3 landed** (merge 161f40b): the first gate (merged onto 3a62fcd) was started
before the rename and cannot build. `main` was merged again (0e91b18) and the mechanical rename applied
at 25 use sites (07d0df8: `irreducible_of_checkIrrQ _ _ pc.μIrr` → `irreducible_of_checkIrrQZ _ _ _
pc.μIrr`, `monic_of_checkIrrQ` → `monic_of_checkIrrQZ`, `card_roots_irr` takes `checkIrrQZ`). No
statement changed.

**Commands run** (on `gc-gi2` at 07d0df8, `main` at 3a62fcd merged):
- `lake build`: `Build completed successfully (4548 jobs).`
- `scripts/check_axioms.sh`: `axiom audit passed (17998 declarations, 25 CompPoly bridge declarations)`
- `python3 scripts/check_imports.py`: `import check passed (635 files under Risch/, all imported)`
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (240 proved rows, 24 superseded rows,
  22 headlines checked, 420 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`
- `scripts/ci_local/preflight.sh`: `preflight: passed`
- `python3 scripts/test_adr32_statements.py`: `Adr32Statements negative control passed (2 positive, 22 negative controls)`
- `#print axioms` for GI-S1, S4–S10: `[propext, Classical.choice, Quot.sound]`

Next: the gate (`gate_merge.sh gc-gi2`).

## Erratum E1 (documentation only; the lead, 2026-11-16)

The statement-level control row for GI-S4 (§"Statement-level controls") said that on `y² = x⁶ + 2`,
`g = x²/y` has "residues `±1/3` at `∞±`". The residues are **`∓1`**. Near `∞+`, with `x = 1/t`,
`y ≈ t⁻³`, so `x²/y · dx ≈ −dt/t` (residue `−1`; `+1` at `∞−`). The antiderivative is
`−(1/3) log(y − x³)`: `1/3` is the log term's coefficient, not a residue. Found by ADR 0035's
residue reading (GI5a, S1, guarded in its tests) and confirmed by hand. The control's conclusion is
unchanged: `checkNil` passes, `∫ g` is an elementary log with no antiderivative in `L`, and no
test, statement, definition or answer of this ADR depended on the residue values. Only the row's
text is corrected (above).

## Amendment B (signed off by the lead, 2026-11-21): an Eisenstein witness for the base place

`checkCurveG`'s rational-place conjunct widened to "residue degree 1, or an Eisenstein witness"
(`EisW`, `checkEis`, `GCert.eis := default`); no statement text changes; GI-S1 gains a branch, GI-S9
and the consistency statements follow by their existing proofs. The ADR:
`0032-amendment-B-eisenstein-base.md`; the review: `notes/reviews/2026-11-21-adr32B.md`. Build on
branch `adr32b-build`.
