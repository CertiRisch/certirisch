# ADR 0038 amendment G: G5c's milestone W (witnesses for the places of `E`; C5-S1 unconditional)

**Status:** **signed off by the lead (2026-11-19), v2.** Signed off: G-S1–G-S6, with review L-1
applied (G-S3b without its precision condition, G-S3 without `∃ N₀`; the review's `RevSep.lean`
lemmas adopted) and L-2 (P4 listed as equivalent; G-S3's `w.e = 1` hypothesis dropped; `e = 1` kept in
the conclusions). Review: `notes/reviews/2026-11-19-adr38G.md`. v1 (`7ab719ca`) was the reviewed
draft.

- **Branch:** `adr38-amendG` (`~/scratch/wt-adr38g`).
- **Scratch:** `~/scratch/adr38g/` (`Draft.lean`, `Tests.lean`, `mutants.json`, logs).
- **Inputs:**
  - amendment D's W row (W1–W5) and W's stop triggers;
  - amendment F (signed off as v2; milestone 4 built, `g5c-m4`): F-D3 `WitnessExt` (three
    conjuncts) is W's statement, and F-S2 `rischG5_total_enum_of_W` consumes it;
  - the W1 scoping note `~/scratch/w1-scope/SCOPE.md` (the lead: "noted for W's amendment");
  - ADR 0033 (`ZCert`, `checkIrrZ`; S1 soundness) and ADR 0029 (`PlaceW`, `checkPlace`, `FibreW`,
    `checkFibre`; G2–G3 soundness, `fibre_complete`).
- **Draft environment:** the draft imports `Risch.G5.CompFS2` (milestone 4) and
  `Risch.NumField.Irreducible`. It compiles only once milestone 4 is on `main`, or on branch `g5c-m4`;
  it is compiled in `~/scratch/wt-g5c-m4` (v2, review nit).

## The lead's sign-off (2026-11-19), verbatim

> ADR 0038 amendment G review: copy ~/scratch/review-adr38G/REPORT.md
> verbatim into notes/reviews/ with the provenance check. Signed off:
> G-S1–G-S6, with L-1 applied: drop G-S3b's precision condition and
> G-S3's ∃ N₀ (adopt a/RevSep.lean's lemmas); L-2: list P4 as
> equivalent (rev_e_one_of_coprime), drop G-S3's w.e = 1 hypothesis,
> keep e = 1 in conclusions if convenient. Fold in: L-3 the
> non-vacuous replacement guard; L-4 list Y1–Y3 as required by G-S5;
> L-5 the re-priced estimate (≈ 3,945–8,660); the nits (W1-T3 restored
> as a trigger; a W4 trigger; the D = 2 certificate test; the G-S3b
> and G-S3 text; the draft-environment line). Record the sign-off,
> merge the amendment (docs-only, under the lock) once milestone 4 is
> on main, and build W: W1 and W2–W5 in parallel against G-S1's
> statement, under G-T1–G-T6 plus the new triggers.

## The lead's answers on the open questions (2026-11-19), verbatim

> Answers: (1) G-S3's "any witnesses past N₀" form, if the review
> confirms it holds; (2) G-S2 with a free precision N₀, as drafted;
> (3) yes, build Part 2 in parallel with W1 against G-S1's signed
> statement, after sign-off. The review is starting.

(The review confirmed (1), and more: no `N₀` is needed, L-1; G-S3 is in that form in v2.)

## Changes in v2 (the review's findings; resolutions in the review note)

- **L-1:** G-S3b loses its precision conjunct and G-S3 its `∃ N₀` (and the `N₀ ≤ #ys` hypothesis):
  the separator readings of `checkFibre` are place-intrinsic at any precision. The review's
  `a/RevSep.lean` is adopted in the draft, its names without the `rev_` prefix (`sepI_of_mem`,
  `sepJ_of_not_mem`, `elemSeries_snd`, `den_visible`, `sepI_transfer`, `sepJ_transfer`). Mutant P6
  (the precision condition) is gone with it.
- **L-2:** `e_one_of_coprime` (the review's `rev_e_one_of_coprime`, adopted): a checked witness over a
  `π` coprime to `f` has `e = 1`. P4 is listed as equivalent; G-S3's `w.e = 1` hypothesis is dropped;
  `e = 1` stays in G-S2's and G-S4's conclusions. G-T2 cannot fire (every place W touches is over such
  a `π`).
- **L-3:** the vacuous `checkIrrQ` guard is replaced by the review's `frobFix` guards (`X^{q²} ≡ X mod
  (z⁴ + 1)` for `q = 3, 5, 7`, defeating every Rabin witness), with its contrasts; the review's
  per-conjunct guards of the reducible-quadratic forgery are added.
- **L-4:** the review's Y1–Y3 are in the spec, listed as required by G-S5 (pinned by its proof at the
  build).
- **L-5:** re-priced: W3b 300–800, W3c 100–300; total 3,945–8,660; G-T5 = 12,990.
- **Nits:** W1-T3 restored as a trigger (G-T7); a W4 trigger (G-T8); the `D = 2` certificate test; the
  G-S3b and G-S3 text (controls, sketch); the draft-environment line.

> Signed off: commit 1c7406b6 (F-D1–F-D3 by rfl, F-S1–F-S3 verbatim,
> nine negative controls). Cite checkSupp_of_extS as is; no rev_-named
> copies. The separate Test/Adr38FTests.lean is approved. Run
> gate_merge.sh g5c-m4. Then milestone W: draft its amendment, with W1
> (ZCert completeness: multi-factor Hensel existence, per
> ~/scratch/w1-scope/SCOPE.md) as its first part, the witness
> construction for every place of E as its second; estimates on the
> refined calibration; full checklist (--strict-listings); stop for my
> review brief.

## Summary

- **What milestone W delivers.** Amendment F's `WitnessExt` (W's statement, signed off) proved at
  every good prime with `x_A` integral and `y_A` a unit (G-S5), and with it **C5-S1 unconditionally**
  (G-S6 `rischG5_total_enum`: amendment C's text with the Bézout pair; proved in the draft from F-S2
  and G-S5).
- **Part 1, W1 (G-S1): `ZCert` completeness.** Every monic irreducible `m ∈ ℚ[z]` has a certificate
  `checkIrrZ` (ADR 0033) accepts. Place witnesses carry irreducibility certificates for `π` and `μ`,
  and `IrrCert` (Rabin mod one prime) cannot serve (`z⁴ + 1`; a test). The construction is the
  scoping note's: one pattern prime with `f mod p` squarefree, its factorization, Rabin witnesses
  (Mathlib's `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`), **multi-factor Hensel
  lifting (existence; the one new piece)**, and the exhaustion passing by irreducibility alone.
- **Part 2, the witnesses for every place of `E` (G-S2–G-S5).**
  - G-S2 (W2): a checked unramified witness for each place over an irreducible `π` coprime to `f`, at
    any precision.
  - G-S3 (W3): checked witnesses naming each place over `π` once, at any precision, form a checked
    fibre with some separators (CRT in `OC C`); G-S3b: re-witnessing a checked fibre place by place,
    at any precision, keeps its old separators (the replacement `r` of `WitnessExt`). (v2, L-1.)
  - G-S4 (W4): at a good prime, a place all of whose points reduce to `Ā` has a checked witness
    passing `inDisc`, rational at `(x_A, y_A)` for `A`'s place.
  - G-S5 (W5): the assembly into `WitnessExt`.
- **No new definitions.** W proves F-D3, signed off; G-S1–G-S6 are statements over existing
  definitions.
- **Estimate:** 3,945–8,660 (§Estimate; v2, review L-5), on the refined calibration. Amendment D carried W at
  5,600–12,400 (the blanket 2×).

## Statements for sign-off (`~/scratch/adr38g/Draft.lean`, Appendix A)

| # | name | statement (informal) | part |
|---|---|---|---|
| G-S1 | `checkIrrZ_complete` | monic irreducible `m ∈ ℚ[z]` ⇒ `∃ c, checkIrrZ m c = true` | 1 (W1) |
| G-S2 | `exists_placeW` | `checkMax`; `π` monic irreducible, coprime to `f`; `v` over `π`; any `N₀` ⇒ a witness `w` with `checkPlace C B π w`, `PlaceIs C w v`, `e = 1`, `N₀ ≤ #ys` | 2 (W2) |
| G-S3 | `exists_fibreW` | `π` as in G-S2 ⇒ any checked witnesses naming each place over `π` exactly once have separators with `checkFibre` (v2: no `N₀`, no `e = 1` hypothesis) | 2 (W3) |
| G-S3b | `checkFibre_rep` | a checked fibre, re-witnessed position by position (checked, same place, any precision), with its old `π` and `sep`, is checked (v2: no precision condition) | 2 (W3) |
| G-S4 | `exists_placeW_disc` | `goodRed5`, `gcd = 1`, `A` on `C`, `x_A` integral, `y_A` a unit; every point over `v` reduces to `Ā`; `v` over `π` ⇒ a witness as in G-S2 that passes `inDisc`, and has `deg μ = 1`, `ratPt = (x_A, y_A)` when `v` carries `(x_A, y_A)` | 2 (W4) |
| G-S5 | `witnessExt_holds` | `hf`, the Bézout pair, `gcd = 1`, `A` on `C` with `y_A ≠ 0` ⇒ amendment F's `hWit`, verbatim | 2 (W5) |
| G-S6 | `rischG5_total_enum` | C5-S1 (amendment C's text with the Bézout pair) | proved in the draft from F-S2 and G-S5 |

**Proved in the draft:** `checkIrrQZ_complete` (G-S1 for ADR 0029's `checkIrrQZ`),
`ctl_checkIrrZ_reducible` (G-S1 is false without irreducibility: `z²` would be certified, against
ADR 0033's S1), G-S6, and (v2, adopted from the review) the separator readings `sepI_of_mem`,
`sepJ_of_not_mem`, `sepI_transfer`, `sepJ_transfer` (with `elemSeries_snd`, `den_visible`) and
`e_one_of_coprime`.

**Tests (Appendix B):** the one-prime, lifted shape W1 constructs passes `checkIrrZ` (ADR 0033's
corpus certificates `z⁴ + 1`, `x⁴ − 10x² + 1`, `x⁴ − 16x² + 4`, verbatim); a reducible quadratic is
refused, failing only at the exhaustion (the review's per-conjunct guards); v2: `X^{q²} ≡ X mod
(z⁴ + 1)` for `q = 3, 5, 7` (no Rabin witness can certify it; the v1 guard was vacuous, review L-3),
and a `D = 2` certificate (`z² − 1/2`) passes, refused with `D = 1`.

**Proof sketches** (*our reading*):

- **G-S1 (W1)** follows `~/scratch/w1-scope/SCOPE.md` §2, steps 1–8:
  1. scale `m` to an integral monic `fz` (irreducible);
  2. a prime `p` with `fz mod p` squarefree, from a Bézout pair `s·fz + t·fz′ = 1` over `ℚ` and `p`
     past its denominators;
  3. one pattern prime: `fz mod p` as the product of its normalized monic irreducible factors
     (`UniqueFactorizationMonoid.prod_normalizedFactors`), distinct by squarefreeness;
  4. Rabin witnesses for each factor (`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, both
     directions; coprimality gives the Bézout witnesses), read by `rabinCheck` through `toPoly_frob`;
  5. **multi-factor Hensel lifting mod `pᵏ`** (existence; by induction on the number of factors,
     splitting one off with its Bézout pair mod `p` and lifting the two-factor identity);
  6. `k` past the Mignotte bound (`4·c²·‖fz‖² < p^{2k}`);
  7. the exhaustion passes: a zero remainder would give a monic integer factor of degree strictly
     between `0` and `n` (`remMonic_eq_zero_iff`), against irreducibility;
  8. assembly (`checkModFac`'s and `checkLift`'s converse readings; the `n = 1` branch).
- **G-S2 (W2).** `κ(v)` is a finite extension of `ℚ`; take a primitive element `θ` of `κ(v)` over
  `ℚ` (`Field.exists_primitive_element`) with minimal polynomial `μ` (G-S1 certifies `μ` and `π`).
  `e = 1` since `π ∤ f`: `x − x(v)` is a uniformizer (`unif` = `π(x)`'s coordinates). `α` = `x mod v`,
  `c = cinv = 1`, `ys` the expansion of `y` over `ℚ(θ)` (`yⁿ = f(α + t)`, `f(α)` a unit at `v`;
  ADR 0029's `Hensel.lean` and C0-S3's `extend` for the precision), `z0`, `dinv` the Hensel root and
  `1/G_Z`, and `resgen` the coordinates of a lift of `θ` in the basis `B` (`checkMax`). The checks
  read the expansion within the truncation: C0-S3's approximation lemmas (`sord_eq_of_approx`,
  `sord_ge_of_approx`, `nred_resgen_of_approx`) in the converse direction.
- **G-S3 (W3).** The places over `π` are finitely many (`fibre_complete`'s argument);
  `Σ eᵢ fᵢ = n` is `Ideal.sum_ramification_inertia_eq_finrank` (as in `Fibre.lean`), with `eᵢ = 1`
  and `fᵢ = deg μᵢ / deg π` (`placeOf_spec`). Separators by CRT
  (`IsDedekindDomain.exists_forall_sub_mem_ideal`: an element in `Pᵢ`, `≡ 1` mod `Pⱼ`), its coordinates
  in `B`. v2 (review L-1): any checked witnesses read the separators correctly, at any precision
  (`sepI_of_mem`, `sepJ_of_not_mem`), so no `N₀`. **G-S3b:** the separator readings transfer between
  any two checked witnesses of a place (`sepI_transfer`, `sepJ_transfer`), and `e`, `deg μ` are place
  invariants (`placeOf_spec`), so re-witnessing at any precision keeps the fibre checked.
- **G-S4 (W4).** As the review of amendment F answered (its §3): every conjugate of a point over `v`
  reduces to `Ā`, so `y_P ∈ ℚ(x_P)` and `κ(v) = ℚ(x_P)`; take `θ = x_P`, `μ = π_v`, `α = z`. `μ ≡
  (z − x̄_A)^{deg μ}` mod `p`, so `α − x_A` is topologically nilpotent; `ys₀ − y_A` likewise, by the
  binomial series for `y_A·(f(x_A + t)/f(x_A))^{1/n}` (`p`-integral coefficients, `p ∤ n`) and
  `ℚ[z]/(μ) ∩ ℤ_p[z]/(μ) = ℤ_(p)[z]/(μ)`. `A`'s place: `μ = z − x_A`, `α = z`, `ys₀ = y_A`.
- **G-S5 (W5).** For a checked `s` and `V`: each `v ∈ V` lies over some `π_v` (`v ∩ ℚ[x]`), coprime to
  `f` (`f(x_P) ≡ y_Aⁿ` is a unit). For `π_v` already a fibre of `s`: replace the `V`-places'
  witnesses by G-S4's at no lower precision, keep the rest; G-S3b. For new `π_v`: one new fibre per
  `π`, G-S4 for its `V`-places and G-S2 for the others, precision past G-S3's `N₀`; G-S3. The new `π`
  are distinct from `s`'s and each other, so `checkSupp` holds; `inDisc` and `A`'s rational witness
  come from G-S4.
- **G-S6.** F-S2 with G-S5 for `hWit` (proved in the draft).

## Reuse

| from | what | used for |
|---|---|---|
| ADR 0033 | `checkIrrZ`'s readers (`checkModFac_spec`, `modFac_spec`, `rabinCheck_spec`), `remMonic_eq_zero_iff`, `hensel_unique`, `isCoprime_of_map`, the candidate bridges | G-S1 |
| ADR 0029 | `exists_expansion`, `placeOf_spec`, `fibre_complete(_of_checkMaxAt)`, `eq_of_expansion`, `Hensel.lean` | G-S2, G-S3 |
| amendment C (C0-S3) | `extend`, `extW`, `checkPlace_extW`, `sord_eq_of_approx`, `sord_ge_of_approx`, `nred_resgen_of_approx` | G-S2, G-S3b |
| milestones 2–4 | `evIdeal`, `exists_ratPlace`, `overPl_rat_eq`, `redPt_eq_of_redDiv`, `ys_ne_nil_of_inDisc`, `pos_unique`, `placeIs_unique`, `exists_mults_of_div` | G-S4, G-S5 |
| amendment F (milestone 4) | F-S2 `rischG5_total_enum_of_W` | G-S6 |
| Mathlib (checked on the pin, §Commands run) | `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, `UniqueFactorizationMonoid.prod_normalizedFactors`, `Polynomial.Separable.squarefree`, `Field.exists_primitive_element`, `IsDedekindDomain.exists_forall_sub_mem_ideal`, `Ideal.sum_ramification_inertia_eq_finrank` | G-S1–G-S3 |

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| G-S1 | `hirr` | **machine-checked (`ctl_checkIrrZ_reducible`):** `z²` would be certified, against ADR 0033's S1 |
| G-S1 | `hm` (monic) | `checkIrrZ` asks `lc m = 1`: `2z` is irreducible and refused. Argued |
| G-S2 | `π` coprime to `f` | at a place over a factor of `f` (a branch point) `e = n ≠ 1`: no witness has `e = 1`. Argued (G-T2's case). The conclusion's `e = 1` is implied by it (`e_one_of_coprime`, proved; P4 equivalent) |
| G-S3 | each place named exactly once | a duplicate breaks `Σ e·f = n`; a missing place too. Argued |
| G-S3b | (v1: no lower precision) | v2: dropped, as unnecessary (review L-1): the denominator's visibility is `checkPlace`'s uniformizer conjunct, and the readings transfer (`sepI_transfer`, `sepJ_transfer`, proved) |
| G-S4 | every point over `v` reduces to `Ā` | a place on another sheet over `x̄_A` (the fibre-mate: `ys₀ ≡ ζʳ y_A`) has no witness passing `inDisc`. Argued (the general-curves spike's N7) |
| G-S5 | `pUnit p y_A` | it is F-S2's `hWit` verbatim; G-S6's proof pins the form (mutant P8) |
| G-S6 | the Bézout pair | **machine-checked (amendment F's `checkK5_false_of_common_factor`):** a repeated factor admits no non-torsion certificate |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No checker and no certificate field is added or changed. W proves that witnesses **exist**; the
witnesses it constructs are certificates' inputs (place witnesses, separators, `ZCert`s), and the
problem data (`C`, `f`, the support `s`, `V`) are the statements' hypotheses, not chosen. The places
of `V` come from F-S2's run (`E`'s places and `A`'s place), not from W.

### 2. Degenerate settings

| setting | result | where |
|---|---|---|
| `deg m = 1` in G-S1 | `checkIrrZ`'s `n = 1` branch accepts any certificate | G-S1's sketch (step 8) |
| `z⁴ + 1` (reducible mod every prime) | `IrrCert` fails, `ZCert` passes (one prime, lifted) | **tests** |
| a reducible `m` | refused; G-S1 false without `hirr` | **`ctl_checkIrrZ_reducible`**, test |
| `V = ∅` | the identity replacement, no new fibres | amendment F's `witnessExt_empty` |
| `π` of degree 1, a fibre with one place | G-S2/G-S3 with `μ = z − α` | argued |
| every place over `π` in `V` | G-S4 for all of them | argued |
| a `V`-place in an existing fibre of `s` | G-S3b | G-S5's sketch |
| `N₀ = 0` | trivial precision | statements |
| a branch place (`π ∣ f`) | excluded by coprimality; never in `V` (`f(x_P) ≡ y_Aⁿ` a unit) | G-S2's `hπf`; G-T2 |
| `f` with a repeated factor | G-S6 false without the Bézout pair | amendment F's control |

### 3. Honest-input controls

ADR 0033's corpus certificates of the one-prime shape pass (tests); amendment F's `cPA` on `C_g5f`
is an end-to-end non-torsion answer (`Test/Adr38FTests.lean`).

### 4. No unstated signatures

G-S1–G-S6 are stated; W1's steps 1–8 and W2–W5's pieces are lemmas at build (G-T6).

### 5. Path coverage

C5-S1's paths after W: the torsion route (C4-S2) and the non-torsion route (F-S2's steps, with W at
step 5). Every branch lands in a stated statement: F-S2 (signed off, proved), G-S5 (this amendment).
End-to-end test of the non-torsion route: `cPA` at `p = 7` (`Test/Adr38FTests.lean`); none for a
generic input (the enumeration producer is not practical; amendment C, L-1).

### 6. Stand-ins

None.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a place witness needs an irreducibility certificate `checkIrrQ` cannot give | `checkIrrZ_complete`, `checkIrrQZ_complete` |
| `checkIrrZ` certifies a reducible polynomial (the statement too strong) | `ctl_checkIrrZ_reducible` |
| a place of `E` outside every listed fibre has no checked witness | `exists_placeW` |
| a new fibre cannot be completed (separators, the count) | `exists_fibreW` |
| re-witnessing an old fibre breaks its separators | `checkFibre_rep`, `sepI_transfer`, `sepJ_transfer` |
| a witness over a `π` coprime to `f` is ramified | `e_one_of_coprime` |
| a place of `E` has no witness passing `inDisc` | `exists_placeW_disc` |
| `A`'s place has no rational witness at `(x_A, y_A)` | `exists_placeW_disc` |
| W's statement fails at some good prime | `witnessExt_holds` |
| C5-S1 still conditional | `rischG5_total_enum` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

**v2.** Spec `~/scratch/adr38g/mutants.json` (copied to `notes/decisions/0038G-mutants.json`). No new
computable definitions, so no `#guard` mutants; 11 statement-level mutants (proofs on). Changes from
v1: P6 (G-S3b's precision condition) removed with the condition (review L-1: it was equivalent); P5's
text follows G-S3's v2 form; P4 listed as **equivalent** (`e_one_of_coprime`, review L-2); the
review's Y1–Y3 added, listed as required by G-S5 (L-4). Command (in `~/scratch/wt-g5c-m4`, nice 19,
no lock): `python3 scripts/mutate_common.py ~/scratch/adr38g/mutants.json --root ~/scratch/wt-g5c-m4 --strict-listings`.
Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.8 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (2.9 s)
P1 G-S1 without irreducibility: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 G-S1 conclusion weakened to True: 0 #guard failures, 3 other errors -> caught (proofs on)
P3 G-S2 without coprimality to f: 0 #guard failures, 0 other errors -> survives (listed: false without it: at a place over a factor of f (a branch point, e = n) no witness has e = 1 (argued; G-T2's case))
P4 G-S2 without e = 1: 0 #guard failures, 0 other errors -> survives (listed: equivalent (review L-2): a checked witness over a π coprime to f has e = 1 (e_one_of_coprime, adopted from the review's RevE.lean, proved in the draft); e = 1 is kept in the conclusion for convenience)
P5 G-S3 each place named at least once (not exactly once): 0 #guard failures, 0 other errors -> survives (listed: false without uniqueness: a place listed twice breaks checkFibre's count Σ e·f = n (argued))
P7 G-S4 without the disc hypothesis: 0 #guard failures, 0 other errors -> survives (listed: false without it: a place on another sheet over x̄_A (the fibre-mate) has ys₀ ≡ ζʳy_A, so no witness passes inDisc (argued; the general-curves spike's N7))
P8 G-S5 without y_A a unit: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 G-S6 without the Bézout pair: 0 #guard failures, 2 other errors -> caught (proofs on)
Y1 G-S2 conclusion without PlaceIs: 0 #guard failures, 0 other errors -> survives (listed: required by G-S5 (review L-4): W5's assembly consumes this exact conclusion (Y1, Y2: G-S5 unprovable from a G-S2/G-S4 without PlaceIs/inDisc; Y3: repFibre keeps fw.sep, so the replacement needs the old separators, not fresh ones); pinned by G-S5's proof at the build)
Y2 G-S4 conclusion without inDisc: 0 #guard failures, 0 other errors -> survives (listed: required by G-S5 (review L-4): W5's assembly consumes this exact conclusion (Y1, Y2: G-S5 unprovable from a G-S2/G-S4 without PlaceIs/inDisc; Y3: repFibre keeps fw.sep, so the replacement needs the old separators, not fresh ones); pinned by G-S5's proof at the build)
Y3 G-S3b with fresh separators: 0 #guard failures, 0 other errors -> survives (listed: required by G-S5 (review L-4): W5's assembly consumes this exact conclusion (Y1, Y2: G-S5 unprovable from a G-S2/G-S4 without PlaceIs/inDisc; Y3: repFibre keeps fw.sep, so the replacement needs the old separators, not fresh ones); pinned by G-S5's proof at the build)
proofs-on summary: 4 caught, 7 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **Caught by a proved consumer:** P1, P2 (`checkIrrQZ_complete`), P8, P9 (G-S6). P1's catch is by
  arity only; its real control is `ctl_checkIrrZ_reducible` (proved).
- **Listed:** P3, P5, P7 false without their hypotheses (argued); P4 equivalent (proved); Y1–Y3
  required by G-S5, pinned by its proof at the build.

**v1** (`7ab719ca`), for the record: 4 caught, 5 listed (P3–P7; P4 and P6 wrongly as necessary,
review L-1, L-2), exit 0 after removing P1's stale listing.

### 9. Corpus reach

None claimed.

### 10. Non-vacuity

G-S5's hypotheses hold on `iPA` (`C_g5f`, `A = (0, 1)`); C5-S1's on the same input (amendment F §10).
G-S1's on ADR 0033's corpus.

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

`ctl_checkIrrZ_reducible` derives `False` from G-S1 without `hirr` (proved). The statement-level
mutants (§8) change one hypothesis or conclusion each.

### 13. `ImplSound` and `ImplDecides`

`ImplSound` is unchanged. G-S6 is C5-S1, the `ImplDecides`-style totality for the enumeration
producer; the practical producer stays out of scope (amendment C, L-1). G-S2–G-S3 are the
completeness of ADR 0029's place-witness language for unramified non-branch places.

### 14. Statement check in CI

At W's merge, `Test/Adr38Statements.lean` gains G-S1–G-S6 with negative controls (trust base:
proposed with the build). G-S6 is C5-S1; amendment C's target leaves the "not in `Risch/`" list.

## Estimate (milestone W)

The refined calibration (the lead, 2026-11-19): 0.45× for reuse, ports, composition and bridges
already built; 0.85× for new infrastructure; 2× for a new bridge, and for bookkeeping over witnessed
supports.

| piece | content | kind | raw | calibrated |
|---|---|---|---|---|
| W1a | scaling, irreducibility of `fz` | reuse | 80–200 | 35–90 |
| W1b | a prime with `fz mod p` squarefree | new | 100–250 | 85–215 |
| W1c | the factorization mod `p` as `ModFac` data (`checkModFac`'s converse) | new bridge | 200–450 | 400–900 |
| W1d | Rabin witnesses (`rabinCheck_spec`'s converse) | bridge already built | 150–350 | 70–160 |
| W1e | multi-factor Hensel lifting mod `pᵏ` (existence) | new | 300–700 | 255–595 |
| W1f | `checkLift` passing (the bound, the exhaustion by irreducibility) | composition | 200–400 | 90–180 |
| W1g | assembly (`checkIrrZ`, `checkIrrQZ`, `n = 1`) | composition | 80–150 | 35–70 |
| **W1** | (SCOPE.md §4, tests moved to the row below) | | | **970–2,210** |
| W2a | the witness's data: primitive element, `μ`, `α`, `ys`, `z0`, `dinv` from a place | new bridge | 400–800 | 800–1,600 |
| W2b | `checkPlace` passes (the converse of C0-S3's approximation lemmas; `unif`, `resgen` in `B`) | bridge already built | 400–800 | 180–360 |
| W3a | the fibre's places and `Σ e·f = n` | reuse | 200–400 | 90–180 |
| W3b | separators (CRT, coordinates in `B`; the readings adopted from the review, v2) | new bridge | 150–400 | 300–800 |
| W3c | G-S3b (`e`, `deg μ` invariance and list bookkeeping; the transfer lemmas adopted, v2) | bookkeeping over witnessed supports | 50–150 | 100–300 |
| W4 | `inDisc` witnesses (`z = x_P`, the binomial series, `ℤ_(p)` integrality) | new bridge | 300–700 | 600–1,400 |
| W5 | the assembly into `WitnessExt` (old fibres replaced, new fibres, `checkSupp`) | bookkeeping over witnessed supports | 300–600 | 600–1,200 |
| C5-S1 | G-S6 (done in the draft) | composition | 10–20 | 5–10 |
| tests, statement check | | | 300–600 | 300–600 |
| **total** | | | | **3,945–8,660** (v1: 4,245–9,160; review L-5) |

Against amendment D's W row (2,800–6,200 raw, carried at 2× as 5,600–12,400): W1 is mostly new
infrastructure (SCOPE.md), and W2b, W3a reuse bridges already built, so the refined split replaces the
blanket 2×.

## Stop triggers (milestone W)

ADR 0038's T1–T10 and amendments C–F's triggers apply. W's own (amendment D, as proposed there, with
the scoping note's):
- **G-T1:** W1 over 3,000 lines (W1-T1: W1e, Hensel existence, over 1,000).
- **G-T2:** W2 needs ramified or branch places.
- **G-T3:** W needs Mathlib's factorization or Hensel theory beyond `Polynomial`, ADR 0029's `Hensel`,
  and the Mathlib names in §Reuse (W1-T2: the converse readings need changes to ADR 0025/0033's
  definitions, trust base).
- **G-T4:** a checker or certificate-language change (a place `checkPlace` cannot accept, or a fibre
  `checkFibre` cannot): the language would be incomplete, and the fix is the lead's.
- **G-T5:** the milestone exceeds 1.5× its upper figure (12,990; v2).
- **G-T6:** a new definition beyond none that a statement depends on.
- **G-T7 (v2, the scoping note's W1-T3):** irreducibility of `fz` from `m` needs more than the
  scaling's invertibility (expected cheap via Mathlib's `Polynomial.scaleRoots`).
- **G-T8 (v2, review nit):** W4 over 2,100 lines (1.5× its upper figure), or W4 needs a completion or
  Henselian structure on `ℤ_p[z]/(μ)` beyond Mathlib's `ℤ_p` and `PadicAlgCl`.

(v2, review L-2: G-T2 cannot fire, since every place W touches lies over a `π` coprime to `f`; it is
kept as a guard.)

## Open questions for the lead

All resolved (the lead, 2026-11-19):
1. **G-S3's form:** "any witnesses naming each place once", confirmed by the review, and without `N₀`
   (L-1).
2. **G-S2's free precision `N₀`:** kept, as drafted (harmless; no longer needed by G-S3, L-1).
3. **Order:** W1 and W2–W5 in parallel, W2–W5 against G-S1's signed statement.

## Milestone W built (2026-11-19, branch `g5w-witnesses`)

G-S1–G-S6 are proved in `Risch/`, each with its signed-off text (checked by
`Test/Adr38Statements.lean`; the extension is proposed for sign-off, below). `scripts/check_axioms.sh`
gives `propext`, `Classical.choice`, `Quot.sound` for each. **C5-S1 (G-S6, `rischG5_total_enum`) is
unconditional.** As the lead asked, W1 and W2–W5 were built in parallel against G-S1's statement:
W1 on `g5w-w1`, W2 and W4 on `g5w-w2` (with `checkIrrQZ`'s completeness as a hypothesis `hZ`), W3 and
W5 on `g5w-witnesses` (W5 with G-S2 and G-S4 as hypotheses); the branches were merged and the
hypotheses discharged in `Risch/G5/WFinal.lean`.

| piece | files | lines | v2 estimate |
|---|---|---|---|
| W1 (G-S1): scale, the pattern prime, Rabin witnesses, multi-factor Hensel lifting (177), `checkLift`'s converse | `Risch/NumField/HenselLift`, `ModFacComplete`, `Complete` | 740 | 970–2,210 |
| W2 (G-S2): the residue field as `ℚ[z]/(μ)`, a seed witness extended by milestone 1's `extW` | `PlaceWit`, `EOne` | 583 | 980–1,960 |
| W3 (G-S3, G-S3b): the review's separator readings, place invariants, one prime per witness | `SepRead`, `PlaceInv`, `WFibre`, `WFibre2` | 569 | 490–1,280 |
| W4 (G-S4): `κ(v) = ℚ(x̄)`, `nilP` from Lagrange interpolation at the roots of `π` and the truncated branch | `PlaceWitDisc` | 907 | 600–1,400 |
| W5 (G-S5) and the discharge (G-S2, G-S4, G-S5, G-S6) | `WAssembly`, `WFinal` | 505 | 605–1,210 |
| tests and statement check | `Test/Adr38GTests` (101), `Test/Adr38Statements` and its control script (+154) | 255 | 300–600 |
| **total** | | **3,559** | **3,945–8,660** |

- **Stop triggers.** None fired.
  - G-T1: W1 740 lines, W1e (Hensel existence) 177.
  - G-T2: cannot fire (review L-2); W2 sets `e = 1` directly.
  - G-T3: only `Polynomial`, `ZMod` and the §Reuse names (all `#check`ed); no change to ADR 0025/0033's
    definitions.
  - G-T4: `checkPlace`, `checkFibre` and `checkSupp` accept the constructed witnesses; no language
    change.
  - G-T5: 3,559 against 12,990.
  - G-T6: no statement depends on a new definition. Proof-internal helpers: `W1.coeffList`; `seedW`,
    `intSR`, `SmallP`, `lagC`, `rootsK` (W2, W4).
  - G-T7: irreducibility of `fz` needed only that scaling by `D⁻¹` undoes scaling by `D`.
  - G-T8: W4 907 lines; no completion or Henselian structure on `ℤ_p[z]/(μ)` (only `𝕂`'s norm,
    Lagrange interpolation, `intPS_branch`, `PowerSeries.exists_root_hensel`).
- **Calibration.** Every piece came in at or under its lower figure except W3 (inside) and W4 (inside):
  the place language's soundness lemmas and milestone 1's `extW` made W2's "new bridge" mostly reuse,
  and W1's Hensel existence was short (177 lines) once iterated over `ℤ[X]` with divisibility by `C p`.
- **Observations for the lead.**
  1. **Unused hypotheses (statements kept as signed):** G-S3b's `hf`, `hgw`; G-S4's `hgcd`; G-S5's
     `hgcd`, `hyA` (`pUnit p y_A` covers `y_A ≠ 0`). Droppable by a later amendment.
  2. G-S4 does not need `π` coprime to `f` (as the review noted, it is derivable): W4 shows `y(v) ≠ 0`
     from `‖η‖ = 1` at a root of `π`.
  3. A checked witness names exactly one prime (`placeIs_eq_of_check`): membership of `z_u` is read
     off the witness's own series (`sep_mem` and its converse), with every element of `OC C` having
     coordinates in `B`. The library had this only inside a checked fibre (`placeIs_unique`).
  4. `deg μ = deg π · f(P)` (`placeW_natDegree_mu`) is `placeW_inertiaDeg`'s proof with its tower
     identity exported; the library exported only the quotient.
  5. W5's `hS2`, `hS4` take `checkMax C B mc` as a premise: G-S2/G-S4 need it and G-S5 does not
     state it (the assembly has it from `checkSupp s`).
  6. Name clashes resolved on `g5w-w2` by renaming the new lemmas (`norm_sum_lt_one_K`,
     `toPoly_powMod_nilP`); three intermediate commits there do not build the full tree (fixed by
     `74a04932`; no force-push).
  7. Duplicated helpers (W1): `W1.map_toPolyZ_scaled`, `W1.monic_of_map_rat` restate steps inside
     ADR 0033's `exists_int_factor`; `W1.toPoly_list_prod`, `W1.monic_list_prod`, `W1.toPoly_ofIntList`
     have analogues elsewhere in other namespaces or settings.
- **Statement check (checklist item 14; trust base; signed off by the lead, 2026-11-19, commit
  `6548b0f3`: G-S1–G-S6 verbatim, seven negative controls, F-S2's lengthened pattern).** `Test/Adr38Statements.lean` gains G-S1–G-S6 at Appendix A's v2 text, with `type_of%`
  `rfl` and `#same_binders`. `scripts/test_adr38_statements.py` gains 7 negative controls (G-S1 without
  irreducibility; G-S2 without coprimality; G-S3 with `∃` for `∃!`; G-S3b with fresh separators;
  G-S4 without the disc hypothesis; G-S5 without `pUnit p y_A`; G-S6 without the Bézout pair), and
  **F-S2's Bézout control pattern is lengthened** to its `hWit` line, since G-S6's copy repeats its
  first lines. Run: 2 positive, 56 negative controls, exit 0.
- **Next:** `scripts/ci_local/gate_merge.sh g5w-witnesses` (the lead, 2026-11-19). G5c is
  then complete.

## Commands run (build, 2026-11-19)

All in `~/scratch/wt-g5w` (branch `g5w-witnesses`, after merging `g5w-w1`, `g5w-w2` and
`adr38-amendG`), nice 19, no lock.

| command | result |
|---|---|
| `lake build` | `Build completed successfully (4805 jobs)` |
| `scripts/check_axioms.sh` | `axiom audit passed (22858 declarations, 25 CompPoly bridge declarations)`; G-S1–G-S6: `[propext, Classical.choice, Quot.sound]` |
| `python3 scripts/check_imports.py` | `import check passed (847 files under Risch/, all imported)` |
| `python3 scripts/check_lemma_map.py` | `lemma-map check passed (279 proved rows, …, 596 signed-off statements checked (2 exempt), 0 warnings, …)` (row RISCH-0038-6) |
| `python3 scripts/test_adr38_statements.py` | `Adr38Statements negative control passed (2 positive, 56 negative controls)`, exit 0 (first run: exit 1, F-S2's pattern occurred twice; lengthened) |
| `lake env lean Test/Adr38GTests.lean` | exit 0; 2.3 s, 4,262,992 kB |
| `lake env lean Test/Adr38Statements.lean` | exit 0; 3.4 s, 4,281,096 kB |
| `scripts/ci_local/preflight.sh` | `preflight: passed` |

## Commands run (v2, 2026-11-19)

All in `~/scratch/wt-g5c-m4`, nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38g/chkT.lean` (Draft + Tests, v2) | 6 `sorry` warnings (G-S1–G-S5, G-S3b) and the adopted `den_visible`'s unused-section-variable lint, every `#guard` passes; 2.9 s, 4,284,340 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38g/mutants.json --root ~/scratch/wt-g5c-m4 --strict-listings` | 4 caught, 7 listed, exit 0 (§8) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38g/Draft.lean --root ~/scratch/wt-g5c-m4` | `failure-site check passed (10 rows, …)`, exit 0 |
| `diff` of the review note's copy with `~/scratch/review-adr38G/REPORT.md` | empty |

## Commands run (v1, 2026-11-19)

All in `~/scratch/wt-g5c-m4` (milestone 4's tree), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38g/chkT.lean` (Draft + Tests) | 6 `sorry` warnings (G-S1–G-S5, G-S3b), every `#guard` passes; 4.0 s, 4,252,440 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38g/mutants.json --root ~/scratch/wt-g5c-m4 --strict-listings` | first run: P1 a stale listing, exit 1; after removing it: 4 caught, 5 listed survivors, exit 0 (§8) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38g/Draft.lean --root ~/scratch/wt-g5c-m4` | `failure-site check passed (9 rows, …)`, exit 0 |
| `lake env lean` on `#check`s of the §Reuse Mathlib names | all exist; `Ideal.sum_ramification_inertia` is deprecated, so `Ideal.sum_ramification_inertia_eq_finrank` (used by `Fibre.lean`) is cited |

## Appendix A: the Lean draft (`~/scratch/adr38g/Draft.lean`, verbatim; v2)

```lean
import Risch.G5.CompFS2
import Risch.NumField.Irreducible
import Risch.NumField.Field
import Risch.GC.Div.Bridge
import Risch.G5.Unram
import Risch.G5.DiscRoots
import Risch.G5.OCEquiv

/-!
# ADR 0038 amendment G (milestone W: witnesses for the places of `E`), draft v2

No new definitions: W proves amendment F's signed-off `WitnessExt` (F-D3).

Statements for sign-off (every `sorry` is a proof to be written at milestone W):
* Part 1, **W1**: **G-S1** `checkIrrZ_complete`, ADR 0033's `ZCert` is complete for monic irreducible
  `m ∈ ℚ[z]` (multi-factor Hensel existence; `~/scratch/w1-scope/SCOPE.md`).
* Part 2, the witnesses:
  * **G-S2** `exists_placeW` (W2): every place over an irreducible `π` coprime to `f` has a checked,
    unramified witness, at any precision.
  * **G-S3** `exists_fibreW` (W3): checked witnesses naming each place over such a `π` once, at any
    precision, form a checked fibre with some separators; **G-S3b** `checkFibre_rep`: re-witnessing
    a checked fibre place by place, at any precision, keeps it checked with its old separators (v2,
    review L-1: the separator readings are place-intrinsic, `sepI_transfer`, `sepJ_transfer`).
  * **G-S4** `exists_placeW_disc` (W4): at a good prime, a place all of whose points reduce to `Ā`
    has a checked witness passing `inDisc`, rational at `(x_A, y_A)` when the place carries it.
  * **G-S5** `witnessExt_holds` (W5): `WitnessExt` holds at every good prime with `x_A` integral and
    `y_A` a unit.
  * **G-S6** `rischG5_total_enum`: amendment C's C5-S1, with the Bézout pair (amendment F), proved
    here from F-S2 and G-S5.
-/

/-! ## Adopted from the review (v2): `a/RevSep.lean` (L-1) and `a/RevE.lean` (L-2), verbatim up to
the `rev_` prefix. The separator readings of `checkFibre` are place-intrinsic, at any precision; a
checked witness over a `π` coprime to `f` has `e = 1`. -/

namespace Risch.GC
open CompPoly Polynomial

section RevConj

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : checkMaxAt C B mc = true) (hμm : (CPolynomial.toPoly w.μ).Monic)

include hmax hμm in
/-- Converse of `sep_mem`: an element of the place has numerator order above the denominator's,
read at any precision for which the denominator's order is visible (`o + 1 < #ys`). -/
lemma sepI_of_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (hm : zOC hmax u ∈ placeW hε) :
    sord w.μ T (w.elemSeries C B T u).1 > sord w.μ T (w.elemSeries C B T u).2 := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, -⟩ := sord_approx (T := T) hμm hd
  have hS0 : PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) = 0 := by
    rw [mem_placeIdeal_iff] at hm; exact hm
  have hzero : ∀ k ≤ o, PowerSeries.coeff k (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) = 0 := by
    intro k hk
    have key := constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := k)
      (fun j hj => hd0 j (by omega) (by omega))
    rw [← key, hS0, zero_mul]
  by_contra hcon
  push Not at hcon
  set s := sord w.μ T (w.elemSeries C B T u).1
  have hsT : s < T := by omega
  have hne := (sord_spec w.μ T (w.elemSeries C B T u).1).2 hsT
  apply hne
  rw [← ev_nred_eq_zero hμm, ev_nred hμm, hn s (by omega)]
  exact hzero s hcon

include hmax hμm in
/-- Converse of `sep_not_mem`: an element outside the place has numerator order equal to the
denominator's, read at any precision for which the denominator's order is visible. -/
lemma sepJ_of_not_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List PQ)
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (hm : zOC hmax u ∉ placeW hε) :
    sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2 := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hd
  have hS0 : PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) ≠ 0 := by
    rw [mem_placeIdeal_iff] at hm; exact hm
  have hcoef : ∀ k ≤ o, PowerSeries.coeff k (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) =
      PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) *
        PowerSeries.coeff k (rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))) := by
    intro k hk
    exact (constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := k)
      (fun j hj => hd0 j (by omega) (by omega))).symm
  have hoT : o < T := by omega
  have hDo := hdo hoT hoT
  set s := sord w.μ T (w.elemSeries C B T u).1
  obtain ⟨hs0, hs1⟩ := sord_spec w.μ T (w.elemSeries C B T u).1
  -- s ≥ o: the computed coefficients below o vanish
  have hge : o ≤ s := by
    by_contra hlt
    push Not at hlt
    apply hs1 (by omega)
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, hn s (by omega), hcoef s hlt.le,
      hd0 s hlt (by omega), mul_zero]
  -- s ≤ o: the coefficient at o does not vanish
  have hle : s ≤ o := by
    by_contra hlt
    push Not at hlt
    have h0 := hs0 o hlt
    have : ev w.μ (nred w.μ (lget (w.elemSeries C B T u).1 o)) = 0 := by rw [h0, map_zero]
    rw [ev_nred hμm, hn o (by omega), hcoef o le_rfl] at this
    exact (mul_ne_zero hS0 hDo) this
  omega

end RevConj


section RevTransfer

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

omit [Fact (Irreducible C.toPolyK)] in
/-- The denominator series does not depend on the element. -/
lemma elemSeries_snd (w : PlaceW) (T : ℕ) (u u' : List PQ) :
    (w.elemSeries C B T u).2 = (w.elemSeries C B T u').2 := rfl

/-- Every checked witness sees its common denominator's order: `o + 1 < #ys` for every element
(it is the uniformizer conjunct's first half). -/
lemma den_visible {π : PQ} {w : PlaceW} (h : checkPlace C B π w = true) (u : List PQ) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 < w.ys.length := by
  rw [elemSeries_snd w _ u w.unif]
  exact (placeCheck_of h).unif.1

/-- **Separator readings transfer between any two checked witnesses of the same place, at any
precisions** ("in `P`" half). G-S3b needs no precision hypothesis for its separators. -/
lemma sepI_transfer (hmax : checkMaxAt C B mc = true) {π π' : PQ} {w w' : PlaceW}
    (h : checkPlace C B π w = true) (h' : checkPlace C B π' w' = true) {R : Ideal (OC C)}
    (hw : ∃ ε : FF C →+* LaurentSeries (Kμ w.μ), IsExpansion C w (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R)
    (hw' : ∃ ε : FF C →+* LaurentSeries (Kμ w'.μ), IsExpansion C w' (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R) (u : List PQ)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 <
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1) :
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 + 1 < w'.ys.length ∧
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 <
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).1 := by
  have pc := placeCheck_of h
  have pc' := placeCheck_of h'
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly w'.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc'.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  obtain ⟨ε', hε', hv'⟩ := hw'
  have hmem : zOC hmax u ∈ placeW hε := by
    exact sep_mem hε hmax (monic_of_checkIrrQZ pc.μIrr) (by omega) u (den_visible h u) h2
  rw [← eq_placeW hmax pc hε hv, eq_placeW hmax pc' hε' hv'] at hmem
  exact ⟨den_visible h' u,
    sepI_of_mem hε' hmax (monic_of_checkIrrQZ pc'.μIrr) (by omega) u (den_visible h' u) hmem⟩

/-- The "a unit at `P`" half. -/
lemma sepJ_transfer (hmax : checkMaxAt C B mc = true) {π π' : PQ} {w w' : PlaceW}
    (h : checkPlace C B π w = true) (h' : checkPlace C B π' w' = true) {R : Ideal (OC C)}
    (hw : ∃ ε : FF C →+* LaurentSeries (Kμ w.μ), IsExpansion C w (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R)
    (hw' : ∃ ε : FF C →+* LaurentSeries (Kμ w'.μ), IsExpansion C w' (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R) (u : List PQ)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2) :
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 < w'.ys.length ∧
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).1 =
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
        (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 := by
  have pc := placeCheck_of h
  have pc' := placeCheck_of h'
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly w'.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc'.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  obtain ⟨ε', hε', hv'⟩ := hw'
  have hd := den_visible h u
  have hd' := den_visible h' u
  have hnm : zOC hmax u ∉ placeW hε :=
    sep_not_mem hε hmax (monic_of_checkIrrQZ pc.μIrr) (by omega) u (by omega) h2
  rw [← eq_placeW hmax pc hε hv, eq_placeW hmax pc' hε' hv'] at hnm
  exact ⟨by omega,
    sepJ_of_not_mem hε' hmax (monic_of_checkIrrQZ pc'.μIrr) (by omega) u (by omega) hnm⟩

end RevTransfer

end Risch.GC

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section AdoptedE
variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

theorem e_one_of_coprime (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : checkMaxAt C B mc = true)
    {π : PQ} {w : PlaceW} (h : checkPlace C B π w = true)
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) : w.e = 1 := by
  have pc := placeCheck_of h
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have : CharZero (Kμ w.μ) := algebraRat.charZero _
  obtain ⟨ε, hε⟩ := exists_expansion C B π w h
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  refine e_eq_one hε f hf gw hgw hmax pc hys (RingHom.id _) ?_
  intro h0
  simp only [RingHom.id_apply] at h0
  have hmaxl := placeW_isMaximal hε pc
  have hy : yOC C ∈ placeW hε := by rw [← ker_resW, RingHom.mem_ker, resW_yOC hε hys, h0]
  have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    have := yOC_root C
    rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
    exact this
  have hn : C.n ≠ 0 := by have := two_le_n_of_superF hf; omega
  have hfm : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) ∈ placeW hε :=
    hyn ▸ Ideal.pow_mem_of_mem _ hy _ (Nat.pos_of_ne_zero hn)
  have hπm : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) ∈ placeW hε := by
    rw [mem_placeIdeal_iff, sigma_algebraMap, constantCoeff_rhoW pc.e_pos,
      ev2_pi (monic_of_checkIrrQZ pc.μIrr) pc.α_root]
  obtain ⟨a, b, hab⟩ := hπf
  apply hmaxl.ne_top
  rw [Ideal.eq_top_iff_one]
  have := congrArg (algebraMap ℚ[X] (OC C)) hab
  rw [map_add, map_mul, map_mul, map_one] at this
  rw [← this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hπm) (Ideal.mul_mem_left _ _ hfm)

end AdoptedE

/-! ## Part 1: W1 -/

/-- **G-S1 (W1).** `checkIrrZ` (ADR 0033, D5) accepts some certificate for every monic irreducible
`m ∈ ℚ[z]`. -/
theorem checkIrrZ_complete (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) :
    ∃ c : Risch.NumField.ZCert, Risch.NumField.checkIrrZ m c = true := by
  sorry

/-- G-S1's consequence for ADR 0029's place language (`checkIrrQZ`). -/
lemma checkIrrQZ_complete (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) :
    ∃ (c : IrrCert) (z : Option Risch.NumField.ZCert), checkIrrQZ m c z = true := by
  obtain ⟨z, hz⟩ := checkIrrZ_complete m hm hirr
  exact ⟨default, some z, by simp [checkIrrQZ, hz]⟩

/-- **Control for G-S1's `hirr`:** without it G-S1 is false (`z²` would be certified irreducible,
against ADR 0033's S1). -/
lemma ctl_checkIrrZ_reducible :
    ¬ ∀ m : PQ, (CPolynomial.toPoly m).Monic → ∃ c, Risch.NumField.checkIrrZ m c = true := by
  intro h
  have hX : CPolynomial.toPoly (pX * pX) = X * X := by
    rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pX]
  obtain ⟨c, hc⟩ := h (pX * pX) (by rw [hX]; exact monic_X.mul monic_X)
  have := Risch.NumField.irreducible_of_checkIrrZ _ c hc
  rw [hX] at this
  exact (this.isUnit_or_isUnit rfl).elim Polynomial.not_isUnit_X Polynomial.not_isUnit_X

/-! ## Part 2: the witnesses -/

section Witnesses

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)

include hf gw hgw hB in
/-- **G-S2 (W2).** Every place over a monic irreducible `π` coprime to `f` has a checked unramified
witness, at any precision. -/
theorem exists_placeW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by
  sorry

include hf gw hgw hB in
/-- **G-S3 (W3).** Checked witnesses naming each place over `π` exactly once, at any precision,
form a checked fibre with some separators (v2, review L-1, L-2: no precision bound and no `e = 1`
hypothesis are needed). -/
theorem exists_fibreW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) (ws : List PlaceW)
    (hws : ∀ w ∈ ws, checkPlace C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :
    ∃ sep : List (List PQ), checkFibre C B ⟨π, ws, sep⟩ = true := by
  sorry

include hf gw hgw hB in
/-- **G-S3b (W3).** Re-witnessing a checked fibre place by place, at any precision, keeps it checked
with its old separators (v2, review L-1: no precision condition). -/
theorem checkFibre_rep (fw : FibreW) (hfw : checkFibre C B fw = true) (ws : List PlaceW)
    (hlen : ws.length = fw.places.length)
    (hws : ∀ (i : ℕ) (h : i < ws.length), checkPlace C B fw.π ws[i] = true ∧
      ∀ Q : Ideal (OC C), PlaceIs C (fw.places[i]'(by omega)) Q → PlaceIs C ws[i] Q) :
    checkFibre C B ⟨fw.π, ws, fw.sep⟩ = true := by
  sorry

section Disc

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

include hf hgw hB in
/-- **G-S4 (W4).** At a good prime, a place all of whose points reduce to `Ā` has a checked
unramified witness passing `inDisc`, at any precision; rational at `(x_A, y_A)` when the place
carries that point. -/
theorem exists_placeW_disc (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (xA yA : ℚ) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)
    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ inDisc p xA yA w = true ∧
      (OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
        w.μ.natDegree = 1 ∧ ratPt w = (xA, yA)) := by
  sorry

end Disc

include hf gw hgw in
/-- **G-S5 (W5).** W's statement holds at every good prime with `x_A` integral and `y_A` a unit
(amendment F's `hWit`, verbatim). -/
theorem witnessExt_holds (hgcd : Nat.gcd C.n f.natDegree = 1) (Bi : OrderBasis) (mci : MaxCert)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) C f B mc Bi mci xA yA := by
  sorry

end Witnesses

/-! ## G-S6: C5-S1 (amendment C's text, with amendment F's Bézout pair) -/

/-- **G-S6 = C5-S1.** C5-S1 (amendment C, v2's text, with the Bézout pair added by the lead,
2026-11-19): on a checked support, for a `D` of degree `0`, with a rational affine non-branch base
point that is not a Weierstrass point, some code bound `K` and prime bound make the run answer. -/
theorem rischG5_total_enum (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  have hgcd : Nat.gcd inp.C.n f.natDegree = 1 := by
    have h := hscope
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h.1.1
  exact rischG5_total_enum_of_W dec hdec inp f hf gw hgw hscope hs hone hD hdeg xA yA hyA hon hW
    (witnessExt_holds inp.C f hf gw hgw inp.B inp.mc hgcd inp.Bi inp.mci xA yA hyA hon)

end Risch.G5
```

## Appendix B: the tests (`~/scratch/adr38g/Tests.lean`, verbatim; v2)

```lean

/-! # ADR 0038 amendment G tests (v2): the one-prime shape W1 constructs

W1's construction (`~/scratch/w1-scope/SCOPE.md`, steps 3–7) produces certificates with one pattern
prime, lifted (`pats = [pc]`, `k ≥ 1`). ADR 0033's corpus certificates of that shape pass `checkIrrZ`
(honest-input controls for G-S1; the certificates are `Test/Adr33Checks.lean`'s, verbatim). -/

namespace Risch.G5.TestsG
open Risch.GC Risch.NumField

def m_z4p1 : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_z4p1 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
def m_sd2 : PQ := ofList [(1 : ℚ), (0 : ℚ), (-10 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_sd2 : ZCert := ⟨1, [⟨5, [[2, 0, 1], [3, 0, 1]], [[([0, 4], [3])], [([0, 1], [2])]]⟩], 3, [[27, 0, 1], [88, 0, 1]]⟩
def m_q35 : PQ := ofList [(4 : ℚ), (0 : ℚ), (-16 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_q35 : ZCert := ⟨1, [⟨7, [[1, 0, 1], [4, 0, 1]], [[([0, 4], [1])], [([0, 1], [2])]]⟩], 3, [[302, 0, 1], [25, 0, 1]]⟩

-- one pattern prime, lifted: the shape W1 constructs
#guard [c_z4p1, c_sd2, c_q35].all fun c => c.pats.length == 1 && 1 ≤ c.k && c.lifts.length == (c.pats.headD default).facs.length
#guard checkIrrZ m_z4p1 c_z4p1 && checkIrrZ m_sd2 c_sd2 && checkIrrZ m_q35 c_q35
-- a reducible polynomial gets no certificate of that shape (the lifted factors divide it)
#guard !checkIrrZ (ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]) ⟨1, [⟨3, [[2, 1], [1, 1]], [[], []]⟩], 1, [[2, 1], [1, 1]]⟩

-- v2 (review L-3, nits): the review's `a/TestsRev.lean` checks, verbatim (its `#eval` dropped). The
-- v1 guard "`checkIrrQ` cannot certify `z⁴ + 1` mod 2, 3, 5, 7" was vacuous (empty Rabin witnesses
-- fail for every quartic) and is replaced by `frobFix`: `X^{q²} ≡ X mod (z⁴ + 1)` defeats every
-- Rabin witness for q = 3, 5, 7.
open CompPoly

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- (1) the `checkIrrQ` test is vacuous: empty Rabin witnesses fail for every quartic,
-- e.g. z⁴ + z + 1, irreducible mod 2, which passes with its honest witness
def m_irr2 : PQ := ofList [(1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
#guard !checkIrrQ m_irr2 ⟨2, []⟩
#guard checkIrrQ m_irr2 ⟨2, [([1], [0])]⟩
-- (2) a non-vacuous replacement: X^{q²} ≡ X mod (z⁴ + 1) for q = 3, 5, 7 (all roots in F_{q²}),
-- so Rabin's Bézout equation s·0 + t·g = 1 has no solution for ANY witness; and q = 2 fails the
-- first conjunct (z⁴ + 1 ≡ (z + 1)⁴ mod 2)
def frobFix (q : ℕ) [Fact q.Prime] (m : PQ) (k : ℕ) : Bool :=
  frob q (redQ q m) k == CPolynomial.X % redQ q m
#guard frobFix 3 m_z4p1 2 && frobFix 5 m_z4p1 2 && frobFix 7 m_z4p1 2
#guard !frobFix 2 m_z4p1 4
-- the same probe is not trivially true: for z⁴ + z + 1 mod 2 it is false at k = 2
#guard !frobFix 2 m_irr2 2

-- (3) the reducible-quadratic forgery fails only at the exhaustion (near an honest certificate)
def fz2 : List ℤ := (scaled (ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]) 1).map (·.num)
def pc2 : ModFac := ⟨3, [[2, 1], [1, 1]], [[], []]⟩
#guard checkModFac fz2 pc2 == some [1, 1]
-- every conjunct of checkLift except the exhaustion holds
#guard (haveI : Fact (1 < 3) := ⟨by norm_num⟩;
  let ls := [[2, 1], [1, 1]].map (polyZ 3)
  ls.all (fun g => g.leadingCoeff == 1) && ls.prod == polyZ 3 fz2 &&
  4 * (Nat.choose 1 0) ^ 2 * ((fz2.map fun a => a.natAbs ^ 2).sum) < 3 ^ 2)
-- the candidate for S = [0] is z − 1, a divisor: remainder zero
#guard (haveI : Fact (1 < 3) := ⟨by norm_num⟩;
  remMonic fz2 (candidate 3 ([[2, 1], [1, 1]].map (polyZ 3)) [0])).all (· == 0)
#guard !checkLift fz2 2 [1] pc2 1 [[2, 1], [1, 1]]
-- (4) the scaling step (D > 1), untested by the corpus certificates (all D = 1): z² − 1/2, D = 2,
-- fz = z² − 2, one pattern prime 7 (2 = 3² mod 7), lifted at k = 1; and D = 1 is refused
def m_half : PQ := ofList [(-1/2 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_half : ZCert := ⟨2, [⟨7, [[4, 1], [3, 1]], [[], []]⟩], 1, [[4, 1], [3, 1]]⟩
#guard checkIrrZ m_half c_half
#guard !checkIrrZ m_half { c_half with D := 1 }

end Risch.G5.TestsG
```

## Note (2026-12-19): section hypotheses the proved statements leave out (`Risch.Lint.DroppedHyp`)

- `Risch.G5.witnessExt_holds` leaves out the section's `hB : checkMax C B mc = true` (G-S5): none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.

Lean leaves a section `variable` out of a theorem whose statement does not mention it. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, and each statement's elaborated binders were listed (a `run_cmd` over `forallTelescope`). Recorded at the lead's request (2026-12-19); the fix (`include … in` or `omit … in`) is deferred, and the entries are in the proposed linter's baseline (`Risch/Lint/DroppedHypBaseline.lean`, branch `lint-dropped-hyp`).
