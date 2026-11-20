# ADR 0038 amendment G: G5c's milestone W (witnesses for the places of `E`; C5-S1 unconditional)

**Status:** draft v1, for the lead's review brief. Nothing here is signed off.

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
  `Risch.NumField.Irreducible`. It is compiled in `~/scratch/wt-g5c-m4`.

## The lead's instruction (2026-11-19), verbatim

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
  - G-S3 (W3): past some precision, witnesses naming each place over `π` once form a checked fibre
    with some separators (CRT in `OC C`); G-S3b: re-witnessing a checked fibre place by place keeps
    its old separators (the replacement `r` of `WitnessExt`).
  - G-S4 (W4): at a good prime, a place all of whose points reduce to `Ā` has a checked witness
    passing `inDisc`, rational at `(x_A, y_A)` for `A`'s place.
  - G-S5 (W5): the assembly into `WitnessExt`.
- **No new definitions.** W proves F-D3, signed off; G-S1–G-S6 are statements over existing
  definitions.
- **Estimate:** 4,245–9,160 (§Estimate), on the refined calibration. Amendment D carried W at
  5,600–12,400 (the blanket 2×).

## Statements for sign-off (`~/scratch/adr38g/Draft.lean`, Appendix A)

| # | name | statement (informal) | part |
|---|---|---|---|
| G-S1 | `checkIrrZ_complete` | monic irreducible `m ∈ ℚ[z]` ⇒ `∃ c, checkIrrZ m c = true` | 1 (W1) |
| G-S2 | `exists_placeW` | `checkMax`; `π` monic irreducible, coprime to `f`; `v` over `π`; any `N₀` ⇒ a witness `w` with `checkPlace C B π w`, `PlaceIs C w v`, `e = 1`, `N₀ ≤ #ys` | 2 (W2) |
| G-S3 | `exists_fibreW` | `π` as in G-S2 ⇒ `∃ N₀`, any checked `e = 1` witnesses of precision `≥ N₀` naming each place over `π` exactly once have separators with `checkFibre` | 2 (W3) |
| G-S3b | `checkFibre_rep` | a checked fibre, re-witnessed position by position (checked, same place, no lower precision), with its old `π` and `sep`, is checked | 2 (W3) |
| G-S4 | `exists_placeW_disc` | `goodRed5`, `gcd = 1`, `A` on `C`, `x_A` integral, `y_A` a unit; every point over `v` reduces to `Ā`; `v` over `π` ⇒ a witness as in G-S2 that passes `inDisc`, and has `deg μ = 1`, `ratPt = (x_A, y_A)` when `v` carries `(x_A, y_A)` | 2 (W4) |
| G-S5 | `witnessExt_holds` | `hf`, the Bézout pair, `gcd = 1`, `A` on `C` with `y_A ≠ 0` ⇒ amendment F's `hWit`, verbatim | 2 (W5) |
| G-S6 | `rischG5_total_enum` | C5-S1 (amendment C's text with the Bézout pair) | proved in the draft from F-S2 and G-S5 |

**Proved in the draft:** `checkIrrQZ_complete` (G-S1 for ADR 0029's `checkIrrQZ`),
`ctl_checkIrrZ_reducible` (G-S1 is false without irreducibility: `z²` would be certified, against
ADR 0033's S1), and G-S6.

**Tests (Appendix B):** the one-prime, lifted shape W1 constructs passes `checkIrrZ` (ADR 0033's
corpus certificates `z⁴ + 1`, `x⁴ − 10x² + 1`, `x⁴ − 16x² + 4`, verbatim); `checkIrrQ` cannot certify
`z⁴ + 1` mod 2, 3, 5, 7; a reducible quadratic is refused.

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
  in `B`; `N₀` past their orders. **G-S3b:** each separator's orders are valuations at places (the
  checks of `checkFibre` read `sord` of `elemSeries`, equal to the order of the expansion within the
  truncation), unchanged by re-witnessing the same place at no lower precision.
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
| G-S2 | `π` coprime to `f` | at a place over a factor of `f` (a branch point) `e = n ≠ 1`: no witness has `e = 1`. Argued (G-T2's case) |
| G-S3 | each place named exactly once | a duplicate breaks `Σ e·f = n`; a missing place too. Argued |
| G-S3b | no lower precision | a separator's orders must be visible within the truncation (`oᵢ + 1 < #ys`). Argued |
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
| re-witnessing an old fibre breaks its separators | `checkFibre_rep` |
| a place of `E` has no witness passing `inDisc` | `exists_placeW_disc` |
| `A`'s place has no rational witness at `(x_A, y_A)` | `exists_placeW_disc` |
| W's statement fails at some good prime | `witnessExt_holds` |
| C5-S1 still conditional | `rischG5_total_enum` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38g/mutants.json` (copied to `notes/decisions/0038G-mutants.json`). Amendment G has
**no new computable definitions**, so there are no `#guard` mutants; its 9 mutants are statement-level
(proofs on). Command (in `~/scratch/wt-g5c-m4`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38g/mutants.json --root ~/scratch/wt-g5c-m4 --strict-listings`.
Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.1 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (3.0 s)
P1 G-S1 without irreducibility: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 G-S1 conclusion weakened to True: 0 #guard failures, 3 other errors -> caught (proofs on)
P3 G-S2 without coprimality to f: 0 #guard failures, 0 other errors -> survives (listed: false without it: at a place over a factor of f (a branch point, e = n) no witness has e = 1 (argued; G-T2's case))
P4 G-S2 without e = 1: 0 #guard failures, 0 other errors -> survives (listed: required by G-S3 and G-S4/G-S5: checkFibre's count Σ e·f = n and inDisc's e = 1 read it (argued))
P5 G-S3 each place named at least once (not exactly once): 0 #guard failures, 0 other errors -> survives (listed: false without uniqueness: a place listed twice breaks checkFibre's count Σ e·f = n (argued))
P6 G-S3b without the precision condition: 0 #guard failures, 0 other errors -> survives (listed: false without it: a separator's orders must be visible within the new witnesses' truncations (oi + 1 < ys.length), so a less precise re-witnessing can fail checkFibre (argued))
P7 G-S4 without the disc hypothesis: 0 #guard failures, 0 other errors -> survives (listed: false without it: a place on another sheet over x̄_A (the fibre-mate) has ys₀ ≡ ζʳy_A, so no witness passes inDisc (argued; the general-curves spike's N7))
P8 G-S5 without y_A a unit: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 G-S6 without the Bézout pair: 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 4 caught, 5 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **Caught by a proved consumer:** P2 (G-S1's conclusion) and P1 (G-S1 without `hirr`) break
  `checkIrrQZ_complete`; P8 (G-S5 without `pUnit p y_A`) and P9 (G-S6 without the Bézout pair) break
  G-S6's proof, which pins G-S5 to F-S2's `hWit` verbatim. **P1's catch is by arity only**; its
  meaningful control is `ctl_checkIrrZ_reducible` (G-S1 without `hirr` is false), proved. The first
  run listed P1 as a survivor and stopped on the stale listing (exit 1); the listing was removed.
- **Listed survivors (P3–P7):** hypotheses of statements nothing in the draft consumes yet; each is
  argued necessary (the reasons are in the spec and §Statement-level controls). The build pins them:
  G-S5's proof uses G-S2–G-S4 with these hypotheses.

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
| W3b | separators (CRT, coordinates in `B`, orders within the truncation) | new bridge | 200–500 | 400–1,000 |
| W3c | G-S3b (orders are valuations; re-witnessing keeps them) | bookkeeping over witnessed supports | 150–300 | 300–600 |
| W4 | `inDisc` witnesses (`z = x_P`, the binomial series, `ℤ_(p)` integrality) | new bridge | 300–700 | 600–1,400 |
| W5 | the assembly into `WitnessExt` (old fibres replaced, new fibres, `checkSupp`) | bookkeeping over witnessed supports | 300–600 | 600–1,200 |
| C5-S1 | G-S6 (done in the draft) | composition | 10–20 | 5–10 |
| tests, statement check | | | 300–600 | 300–600 |
| **total** | | | | **4,245–9,160** |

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
- **G-T5:** the milestone exceeds 1.5× its upper figure (13,740).
- **G-T6:** a new definition beyond none that a statement depends on.

## Open questions for the lead

1. **G-S3's form.** "Past some precision `N₀`, any witnesses naming each place once" (so G-S5 can mix
   G-S2's and G-S4's witnesses), rather than "some fibre exists". Acceptable?
2. **G-S2's precision `N₀`** is free (any `N₀`), which G-S3 and G-S3b need. The alternative is
   C0-S3 after the fact (`exists_rep`), which keeps `μ`, `α`, `e`, `ys₀` (milestone 4's
   `extRep_witness`). The free form is simpler to consume; the cost is in W2a either way.
3. **Order of the parts.** Part 1 (W1) first, as asked; Part 2 needs G-S1 only through `checkIrrQZ`
   for `π` and `μ`, so W2–W5 can be built against G-S1's statement in parallel if useful.

## Commands run (2026-11-19)

All in `~/scratch/wt-g5c-m4` (milestone 4's tree), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38g/chkT.lean` (Draft + Tests) | 6 `sorry` warnings (G-S1–G-S5, G-S3b), every `#guard` passes; 4.0 s, 4,252,440 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38g/mutants.json --root ~/scratch/wt-g5c-m4 --strict-listings` | first run: P1 a stale listing, exit 1; after removing it: 4 caught, 5 listed survivors, exit 0 (§8) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38g/Draft.lean --root ~/scratch/wt-g5c-m4` | `failure-site check passed (9 rows, …)`, exit 0 |
| `lake env lean` on `#check`s of the §Reuse Mathlib names | all exist; `Ideal.sum_ramification_inertia` is deprecated, so `Ideal.sum_ramification_inertia_eq_finrank` (used by `Fibre.lean`) is cited |

## Appendix A: the Lean draft (`~/scratch/adr38g/Draft.lean`, verbatim; v1)

```lean
import Risch.G5.CompFS2
import Risch.NumField.Irreducible
import Risch.NumField.Field

/-!
# ADR 0038 amendment G (milestone W: witnesses for the places of `E`), draft v1

No new definitions: W proves amendment F's signed-off `WitnessExt` (F-D3).

Statements for sign-off (every `sorry` is a proof to be written at milestone W):
* Part 1, **W1**: **G-S1** `checkIrrZ_complete`, ADR 0033's `ZCert` is complete for monic irreducible
  `m ∈ ℚ[z]` (multi-factor Hensel existence; `~/scratch/w1-scope/SCOPE.md`).
* Part 2, the witnesses:
  * **G-S2** `exists_placeW` (W2): every place over an irreducible `π` coprime to `f` has a checked,
    unramified witness, at any precision.
  * **G-S3** `exists_fibreW` (W3): past some precision, checked witnesses naming each place over such
    a `π` once form a checked fibre with some separators; **G-S3b** `checkFibre_rep`: re-witnessing
    a checked fibre place by place, at no lower precision, keeps it checked with its old separators.
  * **G-S4** `exists_placeW_disc` (W4): at a good prime, a place all of whose points reduce to `Ā`
    has a checked witness passing `inDisc`, rational at `(x_A, y_A)` when the place carries it.
  * **G-S5** `witnessExt_holds` (W5): `WitnessExt` holds at every good prime with `x_A` integral and
    `y_A` a unit.
  * **G-S6** `rischG5_total_enum`: amendment C's C5-S1, with the Bézout pair (amendment F), proved
    here from F-S2 and G-S5.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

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
/-- **G-S3 (W3).** Past some precision, checked witnesses naming each place over `π` exactly once
form a checked fibre with some separators. -/
theorem exists_fibreW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) :
    ∃ N₀ : ℕ, ∀ ws : List PlaceW,
      (∀ w ∈ ws, checkPlace C B π w = true ∧ w.e = 1 ∧ N₀ ≤ w.ys.length) →
      (∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) →
      ∃ sep : List (List PQ), checkFibre C B ⟨π, ws, sep⟩ = true := by
  sorry

include hf gw hgw hB in
/-- **G-S3b (W3).** Re-witnessing a checked fibre place by place, at no lower precision, keeps it
checked with its old separators. -/
theorem checkFibre_rep (fw : FibreW) (hfw : checkFibre C B fw = true) (ws : List PlaceW)
    (hlen : ws.length = fw.places.length)
    (hws : ∀ (i : ℕ) (h : i < ws.length), checkPlace C B fw.π ws[i] = true ∧
      (fw.places[i]'(by omega)).ys.length ≤ ws[i].ys.length ∧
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

## Appendix B: the tests (`~/scratch/adr38g/Tests.lean`, verbatim; v1)

```lean

/-! # ADR 0038 amendment G tests (v1): the one-prime shape W1 constructs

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
-- z⁴ + 1 is reducible mod every prime: Rabin mod one prime (`checkIrrQ`) cannot serve (SCOPE §1)
#guard (List.range 4).all fun q => !checkIrrQ m_z4p1 ⟨[2, 3, 5, 7].getD q 2, []⟩
-- a reducible polynomial gets no certificate of that shape (the lifted factors divide it)
#guard !checkIrrZ (ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]) ⟨1, [⟨3, [[2, 1], [1, 1]], [[], []]⟩], 1, [[2, 1], [1, 1]]⟩

end Risch.G5.TestsG
```
