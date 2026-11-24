# ADR 0033: general number fields `ℚ[z]/(m)` as constant fields (N1–N3)

**Status: signed off by the lead (2026-11-15) as draft v2.** The review's findings are resolved
(`notes/reviews/2026-11-15-adr33.md`; "Changes in v2"). Build: N1, N3, then N2. Branch `numfield-adr`
(`~/scratch/wt-numfield-adr`); the draft and tests are in `~/scratch/adr33/` (Appendices A and B
are verbatim copies). From the spike `spike/numfield` (`spike/numfield/REPORT.md`). Nothing is
built on `main` yet: every `sorry` in Appendix A is a proof to be written in N1–N3.

**Change to E2 (the lead, 2026-11-23; ADR 0057's decision (2), known debt 5):** `NF P`'s `BEq` and
`LawfulBEq` are no longer `inferInstanceAs` from `Ext P`. Both now come from `DecidableEq` (core's
`instBEqOfDecidableEq`), so `Risch.Poly`'s generic code and `NF`-level code use one instance.
Appendix A below keeps the text as signed off. The library (`Risch/NumField/FieldDefs.lean`)
differs in these two lines. No proof changed (ADR 0057 § "2. Known debt 5: `NF P`'s two `BEq`
instances (measured)").

## The lead's decisions this draft follows (2026-11-15)

1. N3 (general-curve places) before N4 (constants in towers). N4 and N5 are not in this ADR.
2. CompPoly's `Ext` versus a type of our own: decided by a one-hour build probe ("The field type:
   the build probe" below). **Result: reuse `Ext` behind a `def`.**
3. `checkIrrZ` **beside** `checkIrrQ`: `checkIrrQ` and ADR 0025's S2 are unchanged.
4. B2 (the Mignotte binomial factor) is listed as **required by** the soundness statement.
5. Non-vacuity where a meaning quantifies over realizations, and the full checklist.
6. The general-curves session (owner of ADRs 0029 and 0032) is told of the G2-E6 amendment
   ("Coordination").

## Sign-off (the lead, 2026-11-15)

The lead's brief on the review (2026-11-15): "If no statement changed beyond L-1's dropped
hypotheses and M-3's definitions, record ADR 0033 as signed off by the lead, merge it (docs-only,
under the lock), and build N1–N3, coordinating ADR 0025's amendment with the general-curves
session."

**The condition, checked** by `diff Draft.v1.lean Draft.lean` (`~/scratch/adr33/`):
- Docstrings only, apart from three changes:
  - **L-1:** `[Fact (Irreducible P.poly)]` is removed from S2b (`eq_inv_of_checkInv`) and S2f
    (`deriv_algebraMap_eq_zero`);
  - **M-3:** `NF.ofRat` and `NF.qsmul` are new, and E4's `ratCast`/`nnratCast`/`qsmul`/`nnqsmul`
    fields use them, with their `_def` obligations, and two `rfl` lemmas state them
    (`ratCast_eq_ofRat`, `qsmul_eq_NFqsmul`, cited by the failure-site table);
  - **L-3:** the new lemma `inv_eq_NFinv` (by `rfl`), which the lead's brief asked for.
- No other definition or statement text changed.

**So ADR 0033 is signed off as draft v2.** ADR 0025's Amendment 2 is signed off with it (the lead's
answer 1).

## The lead's answers to v1's open questions (2026-11-15)

1. **The place-check change is an amendment to ADR 0025**: Amendment 2, "`checkIrrQZ` in the place
   check", appended to `notes/decisions/0025-orders-places.md`. This ADR points to it.
   - It is coordinated with the general-curves session, which owns ADRs 0025 and 0029 ("Coordination").
   - The definitions P1 and G2-E6 below are that amendment's text; this ADR's N3 builds it.
2. **Producers emit `πZ`/`μZ` only where the single-prime certificate fails.**
   - ADR 0029's producer (`scripts/gc/prod.py` once `gc-producers` lands) tries `checkIrrQ`'s
     Rabin search first, and attaches a `ZCert` only when it finds no prime (as `py/quart29.py`
     does).
   - `py/quart_inf.py`, `py/gap_fibres.py` and `py/pic_fibre.py` attach one unconditionally. Their
     polynomials (`z⁴ + 1`, `z⁴ − 16z² + 4`, `x⁴ + 1`) have no Rabin prime (ADR 0025's reach
     section; the spike's search), so the output is the same.
3. **B2's "required by" debt is discharged at N1's build:** remove the binomial and confirm that
   S1's proof fails (stop trigger T3).
4. **`q := 0` is kept, documented.** No statement depends on it (checked, 2026-11-15).
   - In CompPoly (`9be21b0`) `ExtensionParams.q` is read only by `Ext.inv`/`Ext.inv_def`, the
     Fermat inverse that `NF` hides, and by the binomial front end `toExtensionParams`, which
     this ADR does not use.
   - `ExtensionParams.poly`, which S2a–S2g are stated with, reads only `d` and the lower
     coefficients.
   - E1's docstring says so at the build.

## Changes in v2 (the review of v1; the lead's brief, 2026-11-15)

The review: `notes/reviews/2026-11-15-adr33.md` (verbatim, with the resolutions and the provenance
check). v2 changes no statement except L-1's dropped hypotheses, and no definition except M-3's
`ratCast`/`qsmul`.

| finding | resolution |
|---|---|
| **H-1** the Rabin-witness count had no test and no mutant | The reviewer's forgery (`z⁴ + 4`, pattern `[4]` mod 3, empty Rabin list) is a permanent test: `#guard` (`TestsN1.lean`, `H33`, with a second, one-short list) and `= false` by `decide +kernel` (`TestsK.lean`). Mutant V1 is in the spec and caught |
| **M-1** conservativity covered honest witnesses only | `py/conserv.py` parses balanced arguments (`{ … with … }`, `⟨…⟩`, `(…)`), and guards over a grid keep their quantifier. That gives 50 equality guards, one per `checkPlace`/`checkFibre` occurrence (42 in `GCChecks`, 8 in `Adr29Checks`), forgeries included. Mutants H1–H4 (copied conjuncts) are in the spec. H4 is caught. H1–H3 are ADR 0025's signed-off equivalent mutants M29, M32 and M31 (the same conjuncts); they are listed as equivalent with ADR 0025's reasons |
| **M-2** two more bound conjuncts unlisted; B2's reason wrong | V4 (`<` → `≤`) and V5 (the `4` dropped) are listed as required by S1, with B2's build-stage debt (T3). B2's reason is replaced: a coefficient above `‖f‖₂` does occur, but every such `f` found also has a recoverable small divisor. The degree-8 example is B2's machine-checked control (`TestsN1.lean`, `B33`) |
| **M-3** `ratCast`/`qsmul` went through `normXgcd` | Both are coordinatewise (`NF.ofRat`, `NF.qsmul`), with `ratCast_def`/`qsmul_def` (and `NNRat`) as E4 obligations. Guards: `(q : NF P8) = NF.ofRat q` and `q • x = NF.qsmul q x` by `rfl`, `((1/3 : ℚ) : NF) * 3 == 1` (compiled and kernel) |
| **M-4** no negative kernel tests | `TestsK.lean`: 9 tests `= false` by `decide +kernel` (`red_g`, `red_p`, `red_c`, `red_q`, F1, F3, F12, F15, H-1's forgery); 11.4 s, 4.66 GB peak RSS for the file |
| **M-5** kernel cost | Memory figures are peak RSS of the whole `lean` process (`/usr/bin/time %M`), including about 4 GB of imports. `sd4` stays `#guard`-only. T2 covers degree 16 and the `2^r` subset count. The reach text no longer says "degree ≤ 8" for the corpus |
| **L-1** S2b/S2f's `Fact` | Dropped: stronger statements. The statement-level control rows are corrected. A test applies S2b on the reducible `z² − 1` |
| **L-2** `q` | E1's docstring: guarded by `[Finite F]` (and `Nat.card ℚ = 0` would not guard it alone) |
| **L-3** T4 row, leak tests | `inv_eq_NFinv` (by `rfl`) and two failure-site rows (T4; M-3). The reviewer's leak tests are permanent (`TestsN2.lean`, `T33N2v2`), with the `Fact`s from certificates rather than `sorry` |
| **L-4** non-vacuity derived from S2e | An explicit embedding `σ8`, `z ↦ (1 + i)/√2`, proved (`TestsNV.lean`) |
| **L-5** paths, scope | Appendix A's docstring says `Risch/NumField/`. Reach notes that G1-E2's curve irreducibility is unchanged. The "no gcd" claim is qualified. `ℚ_p` embeddings stay N5 |

## Summary

- **N1, the certificate** `checkIrrZ m c` (D1–D6) and its soundness `irreducible_of_checkIrrZ` (S1).
  - Degree patterns from several primes, each factorization mod `p` certified by ADR 0025's
    `rabinCheck`.
  - When some degree survives every pattern: Zassenhaus recombination at one lifted prime. Lifts
    mod `N = p^k`, the Mignotte bound `4·C(⌊n/2⌋, ⌊n/4⌋)²·Σ fᵢ² < N²`, and every subset of allowed
    degree `≤ n/2` excluded by a nonzero remainder.
  - Multiplication, subtraction and comparison only in the recombination; no polynomial gcd (the
    kernel still normalizes `ℚ` in `scaled` and runs `ZMod p` `%` inside `rabinCheck`, as `checkIrrQ`
    does on `main`; v2, review L-5). It closes the reach gap of ADR 0012's
    dated note and ADR 0025's "reach" section (`z⁴ + 1`, `ℚ(√3, √5)`).
  - The proof's core is proved (the spike's `HenselUnique.lean`, against Mathlib, standard
    axioms): Hensel uniqueness by coprimality, coprimality lifting along a nilpotent kernel, and
    Mignotte for monic integer factors, from Mathlib's
    `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure` and Landau's
    inequality `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`.
- **N2, the field** `NF P` (E1–E5): CompPoly's `Ext P` (a computable `CommRing` with a proved ring
  isomorphism to Mathlib's `AdjoinRoot`) behind a `def`.
  - The inverse is computable, by CompPoly's `normXgcd` (Bézout identity proved upstream).
  - The `Field` instance takes `Fact (Irreducible P.poly)`, which a `checkIrrZ` certificate
    supplies (S2a).
  - Kernel-side checks never invert: they carry inverse witnesses (`checkInv`, S2b).
  - Embeddings into `ℂ` correspond to the roots of `m` (S2c, S2d); there are exactly `d` (S2e,
    the non-vacuity of every "for every embedding" meaning).
  - `NF P` lands in the constants (S2f, ADR 0012's K0); coordinates give `ConstCoords` (S2g).
- **N3, places** (P1, the G2-E6 amendment): `checkIrrQZ g c z := checkIrrQ g c || z.any (checkIrrZ g)`.
  - `PlaceW` gains two optional certificates `πZ`, `μZ` (default `none`), and `checkPlace` uses
    `checkIrrQZ`. Every other conjunct is verbatim.
  - **Conservative**: with no `ZCert`, the amended checks are `main`'s (S3b, S3d), machine-checked
    by 50 equality guards, one per `checkPlace`/`checkFibre` occurrence in the guards of
    `Test/GCChecks.lean` and `Test/Adr29Checks.lean`, honest witnesses and forgeries alike (v2,
    review M-1; v1's 22 covered honest witnesses only).
  - **Measured by a trial refactor** (branch `numfield-trial`, not for merge): the amendment in
    place costs **66 changed proof lines in 11 GC files**, all mechanical renames at
    irreducibility/monicity sites. `lake build` is green, every GC test passes, and the ADR 0025/0029
    statement checks compile unchanged.
  - **The T8 gap closes end to end** (on the trial branch): `x⁴ + y⁴ = 1` passes G1 (`checkMax`),
    G2 (the place at infinity, residue field `ℚ(ζ₈)`, certified by the `ZCert`) and G3: `checkL`
    certifies `L(P∞)` with `ℓ = 3 = g` (`P∞` is the canonical class). ADR 0025's two other gap
    fibres (`y⁴ + xy + 1` and `y⁴ − 16y² + 4 + xy` over `x = 0`) and the Picard curve's fibre over
    `x⁴ + 1` (which ADR 0032 draft v1 records as refused) pass the amended fibre check, and `main`
    refuses all four.
- **Estimates:** N1 900–1,500 lines (4–7 days), N2 600–1,200 (4–7 days), N3 the trial's 66 lines
  plus S3a–S3d (1–2 days).

## Context

- **The reach gap.** ADR 0012 decision 2's dated note (2026-11-14) and ADR 0025 ("The
  irreducibility certificate's reach").
  - Single-prime certificates (`checkIrrQ`: Rabin at one prime) exist only when the Galois group
    has an `n`-cycle.
  - Multi-prime degree arguments fail when some proper degree fits every cycle type.
  - `z⁴ + 1` (`V₄`) defeats both. ADR 0029 met it on `x⁴ + y⁴ = 1` (T8) and switched its
    non-hyperelliptic example to the Picard curve.
- **The spike** (`spike/numfield/REPORT.md`, 2026-11-15) prototyped the certificate:
  - 15 cases;
  - 15 forgeries;
  - a mutation run;
  - kernel cost ≤ 6 s at degree ≤ 8, under the gate lock (peak RSS of the whole `lean` process,
    about 4 GB of which is the import baseline; the review measured up to 5.13 GB, unlocked; v2, M-5);
  - the proof core.
- **This ADR builds N1–N3 of the spike's plan.** N4 (constants in towers: the 26 trig entries) and
  N5 (`ℚ_p` embeddings for torsion) come later, on N2's type.

## Sources

- No paper is formalized here. The standard facts the design relies on are *unverified as cited*:
  - the Zassenhaus algorithm's completeness;
  - Rabin's test;
  - Chebotarev, for the reach estimates.

  The soundness proof uses none of them. It uses only the lemmas named in "Statements", whose
  Mathlib dependencies were `#check`ed on the pinned Mathlib (v4.35.0): `~/scratch/adr33/Names.lean`
  and the spike's `dbg/Names.lean`.
- **The lemma-map rows** (`notes/lemma-map.md`) are added at build time, as `proved` with audited
  declarations: Mignotte via Mahler measure, Hensel uniqueness, the embedding count.

## Scope

- **In:**
  - N1: `Risch/NumField/Defs.lean` (D1–D6) and `Risch/NumField/Irreducible.lean` (S1, S1a–S1g);
  - N2: `Risch/NumField/Field.lean` (E1–E5, S2a–S2g);
  - N3: P1 and the G2-E6 amendment in `Risch/GC/Places/Defs.lean`, `PlaceCheck`'s two fields in
    `Places/Ideal.lean`, the 66-line proof update, and S3a–S3d.
- **Tests:**
  - `Test/Adr33Checks.lean`: Appendix B;
  - `Test/Adr33Path.lean`: the G1–G3 path test on `x⁴ + y⁴ = 1`;
  - `Test/Adr33Statements.lean` with `scripts/test_adr33_statements.py`, on ADR 0025's pattern.
- **Out:**
  - constants in towers (`LvlK (NF P)`, N4);
  - `ℚ_p` embeddings (N5);
  - van Hoeij and tower certificates (spike §1.8);
  - root sums over `K`;
  - changing `checkIrrQ`, ADR 0025's S1/S2, or any signed-off statement text.

## Definitions for sign-off (Appendix A)

### N1: the certificate (D1–D6)

| name | what |
|---|---|
| D1 `polyZ`, `scaled`, `symRep`, `remMonic`, `subSums`, `allDistinct` | helpers: integer lists read mod `N`; `fᵢ = mᵢ·D^(n−i)`; the representative in `(−N/2, N/2]`; remainder by a monic integer polynomial; sub-sums of degrees; Boolean distinctness |
| D2 `ModFac`, `ZCert` | witnesses only (rule 9c): a prime, its factors and their Rabin witnesses; the scale `D`, the pattern primes, `k`, the lifts |
| D3 `checkModFac` | `p` prime; the factors are monic of degree ≥ 1, multiply to `f mod p`, are pairwise distinct, and pass `rabinCheck`; returns the degree pattern |
| D4 `candidate` | `G_S`: the representative of `Π_{j∈S} lⱼ mod N` |
| D5 `checkLift` | `N = p^k > 1`; one lift per factor, monic, `≡` its factor mod `p`; `Π lᵢ = f mod N`; the Mignotte bound; every sublist `S` of allowed degree `d`, `2d ≤ n`, leaves a nonzero remainder |
| D6 `checkIrrZ` | `m` monic of degree ≥ 1. If `n = 1`, accepted; otherwise `D ≥ 1`, `scaled m D` integral, every pattern checks, `allowed` (the `0 < d < n` that are sub-sums of every pattern) is empty or the lift checks |

**Conjunct notes (from the spike's mutation run).**
- Six conjuncts are argued redundant: S1, L2, L3, L4, E2, M1 ("Checklist item 8").
- **They are kept** because the soundness proof reads them directly: `D ≥ 1`, monic factors
  (`rabinCheck_spec` assumes it), monic `m`.
- The bound's binomial factor (B2) is not reachable by any test and is **required** by S1 (the
  lead's decision 4).

### N2: the field (E1–E5)

| name | what |
|---|---|
| E1 `nfParams m h` | CompPoly's `ExtensionParams ℚ` for a monic `m` of degree `d ≥ 2`: its lower coefficients (`q := 0`, unused over `ℚ`) |
| E2 `NF P := Ext P` | a `def`, so `Ext`'s instances are not found through it. The `CommRing`, `DecidableEq`, `BEq`/`LawfulBEq` and `Nontrivial` instances are `inferInstanceAs` from `Ext`. **`Ext`'s `Inv` (Fermat `x^(q^d − 2)`, for finite fields) is not exposed** (probe: over `ℚ` it computes `ζ⁻¹ = 1`) |
| E3 `NF.inv` | `s` from `normXgcd x m = (g, s, t)`, reduced mod `m`, when `g = 1`; `0` otherwise. Unconditional `Inv`/`Div` instances. Computable, used by compiled code only |
| E4 `NF.instField`, `NF.charZero`, `NF.ofRat`, `NF.qsmul` | `Field` under `Fact (Irreducible P.poly)`, with `inv := NF.inv`. **v2 (review M-3):** `ratCast := NF.ofRat` and `qsmul := NF.qsmul`, both coordinatewise (no division, so no `normXgcd` in the kernel), with `ratCast_def`, `qsmul_def` (and the `NNRat` ones) as proof obligations. `CharZero`, so `Algebra ℚ (NF P)` is Mathlib's `DivisionRing.toRatAlgebra`: one ℚ-algebra structure, `Ext.instAlgebra` not exposed, no diamond |
| E5 `checkInv x y` | `x * y == 1`: the kernel-side inverse witness |
| `inv_eq_NFinv` (v2, review L-3) | `x⁻¹ = NF.inv x`, by `rfl`: no `⁻¹` on `NF P` is `Ext`'s |

#### The field type: the build probe (the lead's decision 2), 2026-11-15

About 40 minutes, against the pinned CompPoly `9be21b0`.
- **Build cost.** CompPoly's `Fields/Extension/{Arithmetic, Defs, Bridge, Cardinality, Field}` were
  not built in the project. They compile in 1.8–3.1 s each (peak ≤ 1.4 GB), and `lake build
  CompPoly.Fields.Extension.Field` adds 5 `.olean`s to the package build.
- **What works over `ℚ`.** The computable `CommRing` (`ζ⁴ = −1`, `(ζ + ζ⁷)² = 2` by `#guard`).
  `Ext.ringEquivQuot : Ext P ≃+* AdjoinRoot P.poly` and `Ext.toQuot_bijective` hold over any field
  and depend only on `[propext, Classical.choice, Quot.sound]` (`#print axioms`). The kernel
  evaluates `Ext` arithmetic: `decide +kernel` proves `α⁸ + 4α⁴ + 32α² + 4 = 0` in the degree-8
  field of `√(1 + √2) + i`.
- **What does not.** `Ext`'s `Inv` is Fermat inversion, `x^(q^d − 2)`. Over `ℚ` (`q = 0`) it
  returns `1`. The `def` wrapper hides it (`#check_failure (inferInstance : Inv NF8)`).
- **Decision: reuse `Ext`.** Its ring structure and the isomorphism to `AdjoinRoot` are proved
  upstream. A type of our own would re-prove them (about 300–500 lines).

### N3: places (P1, the G2-E6 amendment; recorded as ADR 0025 Amendment 2, the lead's answer 1)

| name | what |
|---|---|
| P1 `checkIrrQZ g c z` | `checkIrrQ g c` (unchanged), or `checkIrrZ g z` when `z = some _` |
| G2-E6 `PlaceW` (amended) | two new fields `πZ μZ : Option ZCert := none`. Existing `{ … }` data is unchanged (every witness in `Test/` is built that way) |
| G2-E6 `checkPlace` (amended) | `checkIrrQZ π w.πIrr w.πZ && checkIrrQZ w.μ w.μIrr w.μZ` in place of the two `checkIrrQ` conjuncts; all others verbatim |
| G2-E7 `FibreW`, `checkFibre` | text unchanged (over the amended `PlaceW`) |
| `PlaceCheck` (`Places/Ideal.lean`, a proof-side `Prop` structure, not signed off) | fields `πIrr`, `μIrr` restated with `checkIrrQZ` |

- Appendix A shows the amended G2-E6/E7 in the namespace `Risch.GC.Draft33`, with `PlaceW.base`
  (the `main` witness underneath), because it compiles against `main`.
- On the trial branch the amendment is made in place (diff in "Feasibility").

## Statements for sign-off (Appendix A)

| | statement | for |
|---|---|---|
| **S1** | `irreducible_of_checkIrrZ (m : PQ) (c : ZCert) (h : checkIrrZ m c = true) : Irreducible (CPolynomial.toPoly m)` | N1's headline; the same conclusion as ADR 0025's S2 |
| S1a | `exists_int_factor`: a non-trivial factorization of `m` gives monic integer factors of `f` of positive degree | Gauss and scaling |
| S1b | `natDegree_mem_subSums`: a monic integer factor's degree is a sub-sum of every checked pattern | the degree argument |
| S1c | `hensel_unique` | proved (spike) |
| S1d | `isCoprime_of_map` | proved (spike) |
| S1e | `mignotte_int` | proved (spike) |
| S1f | `eq_candidate`: under `checkLift`, a monic integer factor `g` with `2·deg g ≤ n` **is** some `G_S`, `S` a sublist with `deg S = deg g` | Hensel uniqueness plus Mignotte |
| S1g | `remMonic_eq_zero_iff` | the exclusion |
| **S2a** | `fact_irreducible_of_checkIrrZ`: a passing certificate gives `Fact (Irreducible (nfParams m hd).poly)` | the field from a certificate |
| S2b | `eq_inv_of_checkInv`: `checkInv x y = true → y = x⁻¹`. **v2 (review L-1): without `Fact`**, a stronger statement | checked inverses |
| S2c | `isRoot_emb`: every `σ : NF P →+* ℂ` sends `z` to a root of `m` | embeddings |
| S2d | `existsUnique_emb`: every complex root `r` of `m` has exactly one `σ` with `σ z = r` | embeddings |
| S2e | `card_emb`: `Nat.card (NF P →+* ℂ) = P.d` | **non-vacuity** of S2c/S2d |
| S2f | `deriv_algebraMap_eq_zero`: `(φ a)′ = 0` for every `φ : NF P →+* L`, `L` a differential field of characteristic 0. **v2 (review L-1): without `Fact`**, a stronger statement | ADR 0012's K0 |
| S2g | `ConstCoords (NF P)`, `dim = d` | consumers (ADR 0021's run classes) |
| **S3a** | `irreducible_of_checkIrrQZ` | N3's irreducibility |
| S3b | `checkPlace_base`: with `πZ = μZ = none`, the amended check is `main`'s | conservativity |
| S3c | `checkPlace_irr`: the amended check gives `π` and `μ` irreducible | what `PlaceCheck`'s users read |
| S3d | `checkFibre_base` | conservativity of the fibre check |

- **ADR 0025's S6–S9 and ADR 0029's D-S statements keep their text.** On the trial branch,
  `Test/Adr25Statements.lean` and `Test/Adr29Statements.lean` compile unchanged against the amended
  definitions. They are re-proved by the 66-line update.
- **The new statement check** (at N1/N3 build) is `Test/Adr33Statements.lean`, on ADR 0025's
  pattern: verbatim restatements, `type_of%` `rfl`, `#same_binders`, with a perturbation script.

## Feasibility

### Proved in the spike (`spike/numfield/lean/HenselUnique.lean`, 116 lines, no `sorry`)

- `monic_eq_of_dvd`, `hensel_unique` (S1c): monic `A`, `A′` with `A·B = A′·B′`, `IsCoprime A′ B`
  and `IsCoprime A B′` are equal, in any commutative ring. No induction on `k`.
- `isCoprime_of_map` (S1d), `ker_nilpotent`: coprimality lifts from `𝔽_p[X]` to `(ZMod p^k)[X]`.
- `mignotte_int` (S1e).

### The trial refactor (branch `numfield-trial`, pushed; not for merge)

`Risch/NumField/Defs.lean` (D1–D6, 124 lines) and `Risch/NumField/Irreducible.lean` (S1 as
`sorry`, S3a, `monic_of_checkIrrQZ`; 45 lines). The amendment is made in place.

| file | lines (+/−) |
|---|---|
| `GC/Places/Defs.lean` (the definitions) | 11 / 1 |
| `GC/Places/Ideal.lean` (`PlaceCheck`'s 2 fields, 12 call sites) | 14 / 14 |
| `GC/Div/G3b.lean` | 18 / 18 |
| `GC/Places/Fibre.lean` | 9 / 9 |
| `GC/Div/G3a`, `G4a`, `G4b`, `G4c` | 4 / 4 each |
| `GC/Div/Bridge` | 3 / 3 |
| `GC/Places/Expansion` (1 import) | 3 / 2 |
| `GC/Div/FibreLocal`, `InfBand` | 2 / 2 each |
| **proofs** | **66 lines changed, 1 import** |

`~/scratch/adr33/trial_check.sh`:
- **`lake build`:** "Build completed successfully (3859 jobs)", with S1's `sorry` the only one.
- **`Test/GCChecks.lean`** 4.6 s, **`Test/Adr29Checks.lean`** 27.8 s,
  **`Test/Adr29ConstField.lean`** 2.5 s: no failure.
- **`Test/Adr25Statements.lean`** 2.4 s, **`Test/Adr29Statements.lean`** 2.5 s: compile unchanged.
- **`scripts/test_adr25_statements.py`:** "Adr25Statements negative control passed (2 positive, 29
  negative controls)".
- **`scripts/test_adr29_statements.py`:** "Adr29Statements negative control passed (2 positive, 34
  negative controls)".
- **`scripts/check_imports.py`:** "import check passed (549 files under Risch/, all imported)".

**The path test on the trial branch** (`~/scratch/adr33/trial/Quart29Path.lean`; the data is from
ADR 0029's producer, extended in `py/quart29.py`). On `x⁴ + y⁴ = 1`:
- `checkMax C_quart B_quart MC_quart`;
- `checkFibre C_quart.atInf Bi_quart FWi_quart` (one place, `ℚ(ζ₈)`, `μZ` set);
- `checkL … S_quart_nofib M_q_Pinf LCL_q_Pinf`, with `ellOf LCL_q_Pinf == 3`.

The controls are refused: the same fibre and `L(P∞)` without the `ZCert` (`main`'s behaviour,
T8), and `d₀ + 1`. Total: 4.2 s, 3.5 GB.

## Reach (checklist item 9: through the Lean entry points)

Measured with the amended `Draft33.checkFibre` (Appendix B, `TestsN3.lean`) and, on the trial
branch, ADR 0029's `checkL`:

| fibre | residue field | `main` | amended |
|---|---|---|---|
| `x⁴ + y⁴ = 1` at infinity (ADR 0029 T8) | `ℚ(ζ₈)` | refused | **passes**; `L(P∞)`: `ℓ = 3` (trial) |
| `y⁴ + xy + 1` over `x = 0` (ADR 0025 v2, M-2, first example) | `ℚ(ζ₈)` | refused | **passes** |
| `y⁴ − 16y² + 4 + xy` over `x = 0` (second example) | `ℚ(√3, √5)` | refused | **passes** |
| the Picard curve `y³ = x⁴ + 1` over `π = x⁴ + 1` (recorded refused in ADR 0032 draft v1; fact from the general-curves session, 2026-11-15) | `ℚ(ζ₈)`, `e = 3` | refused | **passes** (`πZ` and `μZ`); refused without `πZ` |

- **No corpus count is claimed.** The general-curves corpus is not routed through G2 yet (ADR 0032
  is drafting), so N3's reach is stated per fibre.
- **The limit:** `r`, the number of modular factors at the best prime. Fields seen so far have
  degree ≤ 8, so `r ≤ 4` (spike §1.8). The corpus also has `sd4` (degree 16, `r = 8`), which stays
  `#guard`-only: in the kernel it costs 41 s and 11.15 GB (review M-5), over the 6144 MB cap.
- **Curve irreducibility (G1-E2) is unchanged** (v2, review L-5). `checkIrr C a c` still uses
  `checkIrrQ` on a specialization `f(a, y)`. A curve none of whose specializations has an `n`-cycle
  Galois group stays refused at G1 after N3 (`x⁴ + y⁴ = 1` and the Picard curve are not such
  curves).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage / checker | input | kind |
|---|---|---|
| `checkIrrZ` | `m` | problem data (from the caller: a residue field `μ` or fibre `π` of a run-computed place, or a user's modulus) |
| | `D`, `pats` (primes, factors, Rabin pairs), `k`, `lifts` | witnesses |
| | `f`, `allowed`, the bound, every `G_S`, every remainder | computed by the checker from `m` and the witnesses |
| `checkInv` | `x` | problem data (the element to invert) |
| | `y` | witness |
| `NF.inv` | `x` | problem data. Output computed (not a checker) |
| `checkIrrQZ` | `g` | problem data (computed by `checkPlace` from the place: `π`, `μ`) |
| | `c`, `z` | witnesses |
| `checkPlace` (amended) | `C`, `B`, `π` | as on `main` |
| | `w`, including `πZ`, `μZ` | witnesses |

`checkIrrZ`'s `m` is never chosen by a witness. `checkPlace` passes `π` (the fibre, problem data)
and `w.μ` (a witness field, whose irreducibility is exactly what is certified), as `main` does with
`checkIrrQ`. **No sub-problem is supplied.**

### 2. Degenerate settings (machine-checked: Appendix B, `TestsN1.lean` "degenerate", `TestsN2.lean`)

| setting | result | test |
|---|---|---|
| `m = 0`, `m = 1`, `m = 5` | refused (not monic of degree ≥ 1) | 3 guards |
| `m` linear (integral and not) | accepted with no data (true: degree 1) | 2 guards |
| repeated factors `(z − 1)²`, `z²` | refused for every small shape, `k ∈ 0..5` | 2 guards |
| empty factor list; a zero factor; zero lifts; no Rabin witnesses; a constant factor `1` | refused | 5 guards |
| zero scale `D = 0`; non-integral `D` | refused | F6 (2 guards) |
| `k = 0` (`N = 1`); no prime | refused | F7 |
| `p = 2` (characteristic-2 residues) | accepted when `f mod 2` is squarefree (`z² + z + 1`) | 1 guard |
| `p ∣ disc f` (repeated factor mod `p`) | refused by distinctness | 1 guard, F3 |
| a large `D` (any `D` making `f` integral) | accepted | 1 guard |
| a reducible modulus in `NF` (`z² − 1`) | zero divisors exist, `NF.inv` returns 0 on them, so `Field` needs the `Fact` | 3 guards |
| `NF.inv 0` | `0` | 1 guard |
| `πZ` given for a linear `π` | accepted (degree 1 passes both) | 1 guard |
| `μZ := some default` (empty certificate) | refused | 1 guard |

- **Characteristic `p`** does not apply (`ℚ` only).
- **The zero derivation** appears only in S2f's non-vacuity example, which uses `X′ = 1`.
- **Inputs outside the call-site shape** (the `m` of a place is monic and a candidate residue
  field): `checkIrrZ` is stated for every `PQ`. Non-monic, constant and non-integral inputs are
  tested above.

### 3. Honest-input controls (every reject exit has an honest input that passes)

| exit | honest input that passes |
|---|---|
| bound, distinctness, reduction, products, monic, Rabin, scaling | the corpus (11 irreducible cases, `TestsN1.lean`); `z⁴ + 1` at `k = 2` and `k = 4`; F13's and F14's certificates for the polynomials they were built for |
| `allowed.isEmpty` (no lift) | `a4`, `z3c2`, `nest`, `half` |
| the exhaustion | `z4p1`, `sd2`, `q35`, `nest8`, `sd3`, `sd4`, `cyc12` |
| `checkInv` | `ζ·(−ζ³) = 1` |
| `checkIrrQZ`'s Rabin branch | every existing place and forgery (conservativity, 50 guards) |
| `checkIrrQZ`'s `ZCert` branch | the four gap fibres (`μZ`; the Picard fibre also `πZ`) |

### 4. No unstated signatures

- Every stage has a stated lemma: S1a–S1g for N1's stages (scaling, patterns, Hensel, coprimality,
  bound, candidate, remainder), S2a–S2g, S3a–S3d.
- `NF.inv`'s correctness is the `Field` instance's `mul_inv_cancel`, a proof obligation in E4.

### 5. Path coverage

- **N1's branches on irreducible inputs:**
  - `n = 1`;
  - `allowed = ∅` (patterns only);
  - lift and exhaustion.

  Each is exercised by the corpus. The lift branch with several patterns is `red_q`, and
  `cyc105` has three primes (spike).
- **N3's path, end to end on a real target:** `x⁴ + y⁴ = 1`. A `ZCert` for `μ = z⁴ + 1`; then
  `checkIrrQZ`; then `checkPlace` and `checkFibre` (G2); then `checkL` (G3), with `ℓ(P∞) = 3`. On
  the trial branch, every stage runs as it would on `main` after N3.
- **Fate table against the README:** the README claims nothing about number-field constants or
  `x⁴ + y⁴ = 1`. Its general-curves section names the Picard curve as the non-hyperelliptic
  example, which stays valid. To update at N3: add `x⁴ + y⁴ = 1`.

### 6. Stand-ins

- **One stand-in, recorded:** Appendix B's N3 tests run the amended checks in the namespace
  `Draft33`, and the G3 path test runs on the trial branch, not on `main`.
- At N3's build, both move to `Test/Adr33Checks.lean` and `Test/Adr33Path.lean` against the
  amended `main` definitions, and are re-run before N3's completeness is signed off.
- No stage output is hand-supplied: every witness comes from the producers, and every check is the
  checker's own.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a reducible `m` whose factor degrees survive every pattern | `natDegree_mem_subSums`, `irreducible_of_checkIrrZ` |
| a mod-`p` "factor" that is reducible, or a factorization of another polynomial | `natDegree_mem_subSums` |
| a repeated factor mod `p` (Hensel uniqueness fails; F3) | `eq_candidate`, `hensel_unique`, `isCoprime_of_map` |
| lifts that do not multiply to `f`, do not reduce to the factors, or are not monic (F12, F2, F15) | `eq_candidate` |
| a true factor not recovered at precision `N` (F1: coefficients beyond `N/2`) | `mignotte_int`, `eq_candidate` |
| a candidate skipped (the halving `2d ≤ n`, the allowed degrees) | `natDegree_mem_subSums`, `eq_candidate` |
| a candidate that divides `f` passed as a non-divisor | `remMonic_eq_zero_iff` |
| `D = 0`, a non-integral `D` (F14), a non-monic `m` | `exists_int_factor` |
| a field instance on a reducible modulus | `fact_irreducible_of_checkIrrZ` |
| a wrong inverse witness | `eq_inv_of_checkInv` |
| an embedding not at a root; a root with none, or two | `isRoot_emb`, `existsUnique_emb` |
| no realization exists (item 10): no embedding `NF P →+* ℂ`, so S2c/S2d hold vacuously | `card_emb` (and the explicit embedding σ8 of TestsNV.lean) |
| no realization exists (item 10): no differential field over `NF P` with a nonzero derivation, so S2f holds vacuously | `deriv_algebraMap_eq_zero` (applied in TestsNV.lean to (NF P8)(X), with X′ = 1 ≠ 0) |
| `Ext`'s Fermat inverse reached through `NF P` (T4) | `inv_eq_NFinv` |
| a rational constant or scalar computed through `NF.inv` in the kernel (M-3) | `ratCast_eq_ofRat`, `qsmul_eq_NFqsmul` |
| a constant of `NF P` with a nonzero derivative | `deriv_algebraMap_eq_zero` |
| a place passing with a reducible `π` or `μ` via a `ZCert` | `irreducible_of_checkIrrQZ`, `checkPlace_irr` |
| the amendment changing which `main` witnesses pass | `checkPlace_base`, `checkFibre_base` |

`python3 scripts/check_failure_sites.py notes/decisions/0033-number-fields.md --section "Failure-site table" --draft ~/scratch/adr33/Draft.lean` (exit 0):

```
ok   row a reducible `m` whose factor degrees survive every pattern: natDegree_mem_subSums, irreducible_of_checkIrrZ
ok   row a mod-`p` "factor" that is reducible, or a factorization of another polynomial: natDegree_mem_subSums
ok   row a repeated factor mod `p` (Hensel uniqueness fails; F3): eq_candidate, hensel_unique, isCoprime_of_map
ok   row lifts that do not multiply to `f`, do not reduce to the factors, or are not monic (F12, F2, F15): eq_candidate
ok   row a true factor not recovered at precision `N` (F1: coefficients beyond `N/2`): mignotte_int, eq_candidate
ok   row a candidate skipped (the halving `2d ≤ n`, the allowed degrees): natDegree_mem_subSums, eq_candidate
ok   row a candidate that divides `f` passed as a non-divisor: remMonic_eq_zero_iff
ok   row `D = 0`, a non-integral `D` (F14), a non-monic `m`: exists_int_factor
ok   row a field instance on a reducible modulus: fact_irreducible_of_checkIrrZ
ok   row a wrong inverse witness: eq_inv_of_checkInv
ok   row an embedding not at a root; a root with none, or two: isRoot_emb, existsUnique_emb
ok   row no realization exists (item 10): no embedding `NF P →+* ℂ`, so S2c/S2d hold vacuously: card_emb
ok   row no realization exists (item 10): no differential field over `NF P` with a nonzero derivation, so S2f holds vacuously: deriv_algebraMap_eq_zero
ok   row `Ext`'s Fermat inverse reached through `NF P` (T4): inv_eq_NFinv
ok   row a rational constant or scalar computed through `NF.inv` in the kernel (M-3): ratCast_eq_ofRat, qsmul_eq_NFqsmul
ok   row a constant of `NF P` with a nonzero derivative: deriv_algebraMap_eq_zero
ok   row a place passing with a reducible `π` or `μ` via a `ZCert`: irreducible_of_checkIrrQZ, checkPlace_irr
ok   row the amendment changing which `main` witnesses pass: checkPlace_base, checkFibre_base
failure-site check passed (18 rows, draft /home/claude/scratch/adr33/Draft.lean)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr33/mut/mutants.json` (v2; spec `notes/decisions/0033-mutants.json`). Draft: `mut/DraftM.lean`, which is Appendix A with two more imports for the tests. Tests: `TestsN1`, `TestsK`, `TestsN2`, `TestsN3`, `TestsN3a`, `TestsNV`, without their `import` lines. `TestsN3b` is run on its own, because concatenating it with `TestsN3a` would redefine the copied GC test data. The printed table, verbatim, exit code last:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
B1 drop Mignotte bound: 1 #guard failures, 1 other errors -> caught
B2 bound without binomial: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: the Mignotte bound C(deg g, i)·‖f‖₂ (mignotte_int, S1e) for a factor g with 2·deg g ≤ n: C(⌊n/2⌋, ⌊n/4⌋) bounds C(deg g, i). A factor coefficient above ‖f‖₂ does occur (review M-2: g = (z − 1)⁴ + 1 divides z(z + 1)(z² + z + 1)·g, coefficient 6 > √18; TestsN1.lean, B33), but every such f found also has a recoverable small divisor that the exhaustion refuses (the reviewer's searches: 1,410 candidates, 0 complete forgeries), so no test reaches B2. Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
D1 drop distinctness: 1 #guard failures, 1 other errors -> caught
R1 drop lift reduces to factor: 2 #guard failures, 0 other errors -> caught
P1 drop lifted product: 1 #guard failures, 1 other errors -> caught
P2 drop mod-p product: 4 #guard failures, 0 other errors -> caught
Q1 drop Rabin: 3 #guard failures, 0 other errors -> caught
S1 drop D >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: D = 0 gives f = zⁿ, and for n ≥ 2 no list of pairwise distinct irreducibles mod p multiplies to zⁿ (distinctness and the mod-p product refuse it); 0⁰ = 1 keeps f monic (spike, unchanged))
S2 drop integrality: 1 #guard failures, 0 other errors -> caught
S3 scaling exponent: 2 #guard failures, 0 other errors -> caught
L1 drop lifts monic: 1 #guard failures, 1 other errors -> caught
L2 drop mod-p monic: 0 #guard failures, 0 other errors -> survives (equivalent: Rabin's conditions are invariant under units, and the degree argument holds for any factorization into irreducibles; at the lifted prime, monic lifts reducing to the factors force them monic. Kept because rabinCheck_spec assumes monic (spike, unchanged))
L3 drop lift count: 0 #guard failures, 0 other errors -> survives (equivalent: with lᵢ ≡ ḡᵢ for the zipped pairs and Π lᵢ ≡ f ≡ Π ḡⱼ mod p, a missing lift leaves a product of certified factors (degree ≥ 1) equal to 1, and an extra monic lift reduces to 1, so has degree 0 (spike, unchanged))
L4 drop k >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: 1 < N = p^k already forces k ≥ 1)
E1 skip d = n/2: 4 #guard failures, 3 other errors -> caught
E2 no halving: 0 #guard failures, 0 other errors -> survives (equivalent: only adds checks (subsets of degree > n/2); a candidate dividing f there is a true factor)
E3 trust patterns: 13 #guard failures, 7 other errors -> caught
E4 allow d = 0: 25 #guard failures, 4 other errors -> caught
E5 nonneg reps: 4 #guard failures, 2 other errors -> caught
E6 empty pats ok: 1 #guard failures, 0 other errors -> caught
M1 drop m monic: 0 #guard failures, 0 other errors -> survives (equivalent: for n ≥ 2 a non-monic m gives lc(f) = lc(m) ≠ 1 and Π lᵢ = f mod N needs lc ≡ 1 mod N, so |lc| ≥ N − 1 and the bound fails; without lifting, scaling by a constant does not change irreducibility over ℚ. Kept for the soundness proof's monic f)
M2 degree-1 shortcut for all: 36 #guard failures, 7 other errors -> caught
X1 remainder ignored: 5 #guard failures, 4 other errors -> caught
F1 nfParams shifted coefficients: 13 #guard failures, 2 other errors -> caught
F2 inverse: t instead of s: 14 #guard failures, 3 other errors -> caught
F3 inverse: no gcd guard: 1 #guard failures, 0 other errors -> caught
F4 checkInv always: 2 #guard failures, 0 other errors -> caught
F5 checkInv by sum: 2 #guard failures, 0 other errors -> caught
F6 modulus without lower part: 13 #guard failures, 2 other errors -> caught
G1 checkIrrQZ: and: 19 #guard failures, 0 other errors -> caught
G2 checkIrrQZ: ignore ZCert: 6 #guard failures, 0 other errors -> caught
G3 checkIrrQZ: none passes: 7 #guard failures, 0 other errors -> caught
G4 checkPlace: skip π: 4 #guard failures, 0 other errors -> caught
G5 checkPlace: skip μ: 5 #guard failures, 0 other errors -> caught
G6 checkPlace: μ's ZCert used for π: 1 #guard failures, 0 other errors -> caught
G7 base drops ys: 19 #guard failures, 0 other errors -> caught
V1 drop Rabin witness count: 2 #guard failures, 1 other errors -> caught
V3 drop factor degree >= 1: 1 #guard failures, 0 other errors -> caught
V4 bound non-strict: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: (review M-2) the strict < : symRep's window is (−N/2, N/2], so the proof needs |gᵢ| < N/2 strictly (a coefficient −N/2 would be read as +N/2). Not reached by a complete forgery (the same obstacle as B2). Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
V5 bound without factor 4: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: (review M-2) the factor 4: N² > c²·Σfᵢ² gives only |gᵢ| < N, a factor-2 weakening of the same kind as B2. Not reached by a complete forgery (the same obstacle as B2). Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
V6 lift at any prime (pc from the tail): 0 #guard failures, 0 other errors -> survives (equivalent: (review, re-derived) every pattern prime is certified by checkModFac, so lifting at another listed prime is as sound as at the head: the proof's step 4 uses only that the lifted prime's factorization is checked)
V7 allowed from head pattern only: 2 #guard failures, 0 other errors -> caught
V8 symRep tie to negative: 0 #guard failures, 0 other errors -> survives (equivalent: (review, re-derived) the strict bound gives |gᵢ| < N/2, so no coefficient sits at the tie ±N/2: which side symRep sends N/2 to is never read for a true factor)
H1 Draft33 drop e >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M29 (the same conjunct, copied verbatim; signed-off equivalent): e = 0 makes x(t) = α + c constant, so the uniformizer conjunct fails. Reached by the 50 equality guards (the forgery { PW_cusp0 with e := 0 } is refused by both checks), but not by this conjunct alone)
H2 Draft33 drop N <= M: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M32 (signed-off equivalent): if M < N the t^M-coefficient h(Z) does not involve Z, so h′ = 0 and h′(z0)·dinv = 1 fails)
H3 Draft33 drop c unit: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M31 (signed-off equivalent): with μ certified irreducible ℚ(θ) is a field, so a non-invertible c is 0; then x(t) is constant and the uniformizer conjunct fails as for H1)
H4 Draft33 fibre: drop sep count: 1 #guard failures, 0 other errors -> caught
summary: 33 caught, 11 equivalent, 3 required by a statement, 0 unexplained survivors []
exit 0
```

**v2 changes:**

- **Added from the review:** V1, V3–V8 and H1–H4.
- **Required by S1 (T3's build-stage debt):** V4 and V5, with B2.

**T3 at N1's build, and the lead's ruling (2026-11-15).** B2, V4 and V5 are classified as **required
by S1's proof route**. The ruling: sufficient, recorded precisely.

- **What was run** (a detached worktree of `adr33-build` at `6f98a9d`, removed afterwards). Each
  change was applied to `checkLift`, and `lake build Risch.NumField.Irreducible` was run.
  - All three fail first at `Candidate.lean:141`, where `checkLift_spec`'s unpacked conjunct no
    longer matches.
  - With the change also restated in `checkLift_spec`'s and `coeff_bound`'s hypotheses, all three
    fail at `Candidate.lean:277` (`coeff_bound`'s `exact_mod_cast`).
  - Both are textual steps. **It is not shown** that the arithmetic fails when every statement is
    consistently restated.
- **B2's necessity is exemplified, not forged.** With the binomial removed, the intermediate
  `coeff_bound` is false. The degree-8 example (`Test/Adr33Checks.lean`, `B33`):
  `g = (z − 1)⁴ + 1` divides `f = z(z + 1)(z² + z + 1)·g`, and `4·1²·18 < 9²` while `2·6 ≥ 9`.
  No complete forgery of the checker exists among the review's searches: every such `f` has a
  recoverable small divisor.
- **V4 and V5's necessity is argued, not demonstrated.** `symRep`'s window `(−N/2, N/2]` needs
  `|gᵢ| < N/2` strictly. V4 allows the tie `2|gᵢ| = N`. V5 loses the factor 2 (only `|gᵢ| < N`
  follows).
- **Equivalent:** V6 and V8 (the review's reasons, re-derived), and H1–H3 (ADR 0025's signed-off M29, M32, M31: the same conjuncts).
- **v1's F5 survivor** was fixed in v1 by the `checkInv` controls.
- **Not in the spec:** the reviewer's V2 (it needs `sorry`; F5 covers primality).

### 10. Non-vacuity (CLAUDE.md item 10, on `main` since 2026-11-15)

- **The meanings that quantify over realizations:** S2c and S2d (all embeddings into `ℂ`) and S2f
  (all differential fields of characteristic 0).
- **Realizations exist:**
  - an explicit embedding `σ8` (`TestsNV.lean`, proved), and S2e's count;
  - `(NF P8)(X)` with `X′ = 1`.
- The failure-site table has the two "no realization exists" rows (item 7).
- N1 and N3 have no realization-quantified meaning: their conclusions are irreducibility and
  check equalities.

### 11. Routing conservativity (CLAUDE.md item 11)

Not applicable. N1–N3 change no router: no `Risch/Route/`, `Risch/Build/` or Expr routing; ADR
0014/0017. N3's change to the place check has its own conservativity guards (50 equality guards,
forgeries included; item 2, M-1).

### 12. Negative controls are non-vacuous (CLAUDE.md item 12)

Each refusal test either perturbs an honest certificate, or is a degenerate-setting test (item 2)
and is labelled as such.

| control | why it is non-vacuous |
|---|---|
| the four reducible corpus entries (and their kernel forms) | honest-shaped certificates from the same producer as the irreducible entries; refused only because a candidate divides `f` (E1, X1 caught) |
| F1 (precision 3¹) | the honest certificate at a lower `k`; refused only by the bound (B1 caught) |
| F2, F12, F15 (lifts) | each passes every check but one: reduction, product, monic (R1, P1, L1 caught) |
| F3 (repeated factor) | a complete, self-consistent lift with every other check passing (D1 caught) |
| F13 (another polynomial's genuine Rabin certificate), F14 (numerators as scaling) | genuine certificates for nearby polynomials (P2, S2 caught) |
| H-1 (empty Rabin list), and the one-short list | the honest pattern for `z⁴ + 1` mod 3 with witnesses removed (V1 caught) |
| `checkInv` controls: `y = 1 − z`, `y = z` | a nonzero, non-trivial `y` (F4, F5 caught) |
| the N3 forgeries: another polynomial's genuine certificate as `μZ`; the honest-shaped certificate for a reducible `μ` | near-honest (G2, G3 caught) |
| the Picard fibre without `πZ` | the honest witness minus one certificate (G4 caught) |
| **degenerate-setting tests (item 2), not forgeries:** `D = 0`; `p ∈ {0, 1, 9}`; no prime; `k = 0`; the empty factor list; zero lifts; `μZ := some default` | each is refused for every input by construction. They test degenerate handling, not the checks a forgery targets. `μZ := some default` (v1 listed it among the forgeries) is moved here |

### 9. Corpus reach

See "Reach". It is measured through the amended `checkFibre` and ADR 0029's `checkL`, not through
the producers.

## Statement-level controls

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| S1 | `checkIrrZ m c = true` | `z⁴ + 4 = (z² + 2z + 2)(z² − 2z + 2)`, with the honest-shaped certificate (refused: `TestsN1.lean`, `c_red_g`) |
| S2a | the certificate | `z² − 1`: `(z − 1)(z + 1) = 0` in `NF P1` with `z − 1 ≠ 0` (guards), so no field structure exists |
| S2b | (v2, review L-1) none: v1's `Fact` was not needed and is dropped | — (`TestsN2.lean`: on the reducible `z² − 1`, a checked inverse of `z + 2` equals `⁻¹`) |
| S2e | `Fact (Irreducible P.poly)` | **argued:** `m = z²` (`P.d = 2`) has one embedding (`z ↦ 0`), not 2. Separability is what is used |
| S2f | (v2, review L-1) none: v1's `Fact` is dropped | — |
| S1 | the bound's binomial (B2, required) | **v2 (review M-2), machine-checked** (`TestsN1.lean`, `B33`): `g = (z − 1)⁴ + 1` divides `f = z(z + 1)(z² + z + 1)·g` with coefficient `6 > ‖f‖₂ = √18`. Without the binomial the bound passes at `N = 9`, where `symRep 9 6 = −3` (not recovered); with it `N ≥ 51` (recovered). Not a complete forgery: `f`'s small divisors `z`, `z + 1` are recovered and refused |
| S1 | the strict `<` and the factor `4` (V4, V5, required) | **argued** (review M-2): `symRep`'s window `(−N/2, N/2]` needs `|gᵢ| < N/2` strictly; without the `4`, only `|gᵢ| < N` |
| S3a | `checkIrrQZ … = true` | as S1 |
| S3b, S3d | `πZ = μZ = none` | the `x⁴ + y⁴ = 1` witness: the amended check passes and `main`'s refuses (guard, `TestsN3.lean`) |

## Non-vacuity (meanings that quantify over realizations; the lead's decision 5)

| meaning | quantifies over | non-vacuity |
|---|---|---|
| S2c, S2d | embeddings `σ : NF P →+* ℂ` | **v2 (review L-4): one explicit embedding** `σ8 : NF P8 →+* ℂ`, `z ↦ (1 + i)/√2` (`AdjoinRoot.lift` through `NF.equivAdjoinRoot`; `TestsNV.lean`, proved, independent of S2e). And S2e: exactly `d ≥ 2` exist. `TestsNV.lean`: `Nat.card (NF P8 →+* ℂ) = 4` and `Nonempty (NF P8 →+* ℂ)` for `ℚ(ζ₈)` |
| S2f | differential fields `L ⊇ φ(NF P)` | `TestsNV.lean`: `L = (NF P8)(X)`, `X′ = 1 ≠ 0` (the project's scoped `RatFunc` derivation over a test-local zero derivation on `NF P8`), and S2f applied to `algebraMap` |
| N3's new acceptance | `ZCert`s | the four gap fibres pass, and `main` refuses each (`TestsN3.lean`); `L(P∞)` on `x⁴ + y⁴ = 1` (trial) |
| ADR 0025 S6–S9 (unchanged) | place valuations | unchanged meanings; their non-vacuity is ADR 0025's |

- **No realization (ADR 0012's `ρ`) appears in N1–N3.** The realizations arrive with N4 (towers
  over `NF P`).
- **There, S2e and S2f are what make ADR 0012's K0/K2 analogues non-vacuous.** K0 is S2f. K2 says
  "a realization for every embedding", and S2d gives it once a realization of `ℚ(x)` is fixed.

## Stages, timeboxes, stop triggers

| stage | content | estimate | stop triggers |
|---|---|---|---|
| **N1** | D1–D6, S1, S1a–S1g; `Test/Adr33Checks.lean` (N1 part); `Test/Adr33Statements.lean` with its script | 900–1,500 lines; 4–7 days | **T1:** the proof exceeds 2,000 lines or needs an axiom. **T2:** kernel cost above 60 s or 6 GB peak RSS (whole process) for a kernel-checked certificate. In scope: degree ≤ 8 and `r ≤ 4` (`2^r` subsets); degree 16 / `r = 8` (`sd4`: 41 s, 11.15 GB, review M-5) stays `#guard`-only, and a kernel test with `2^r > 16` subsets needs the lead's approval (v2, M-5). **T3:** the "required by" debts of B2, V4 and V5 (v2, review M-2): with the binomial, the strict `<` or the factor `4` removed, S1's proof still goes through (that would mean the bound is not where the proof uses it: stop and report) |
| **N2** | E1–E5, S2a–S2g, `inv_eq_NFinv`; the sanity, leak and non-vacuity tests (`TestsN2.lean`, `TestsNV.lean`) | 650–1,300 lines (v2: `ratCast_def`/`qsmul_def`, review M-3); 4–7 days | **T4:** `Ext`'s `Inv` or `Algebra` leaks through instance search (a diamond). **T5:** `NF P` is not usable as `LvlK`'s `K` (a missing instance, found by a smoke test; N4's question, but checked here) |
| **N3** | P1, the amendment, `PlaceCheck`, the 66-line update, S3a–S3d; the conservativity tests; `Test/Adr33Path.lean` (G1–G3 on `x⁴ + y⁴ = 1`) | 1–2 days after N1 | **T6:** a signed-off statement text must change. **T7:** the path test fails on `main` after the amendment |

- **Order:** N1, then N3, then N2 (N3 needs only N1; the lead's decision 1).
- **Merge at milestones** (rule 12): N1 + N3 together, then N2.

## Coordination (the general-curves session)

Facts sent to the session that owns ADRs 0029 and 0032 (rule 16: facts, no requests), 2026-11-15:
- ADR 0033 is reserved.
- At N3 it amends G2-E6: `PlaceW` gains `πZ`/`μZ` with default `none`, `checkPlace` uses
  `checkIrrQZ`, and `PlaceCheck`'s two fields change.
- The trial refactor touches 11 GC files (66 lines) and is green, with the statement checks
  unchanged.
- `x⁴ + y⁴ = 1`'s `L(P∞)` passes on the trial branch.

Any change to their plans goes through the lead.

**After the lead's answer 1 (2026-11-15):** the place-check change is drafted as ADR 0025's
"Amendment 2" (appended to `notes/decisions/0025-orders-places.md` on this branch; the text of
G2-E6 in ADR 0025's Appendix A is untouched). The owner was sent the section's location and
content as facts.

**After sign-off (2026-11-15), facts from that session:**
- Branch `gc-gi2` (`fe9f84e`, ADR 0032's GI2, not merged) edits no file under `Risch/GC/`.
- It adds 21 lines in `Risch/GCInt/{EmbedFib, AbsIrrQbar, GIS4, ResInf}.lean` that use the names
  N3 renames.
- That session adapts them when it merges `main` after N3 lands.
- GI1 (on `main` since `0b15436`) uses none of them.

**Facts received from that session (2026-11-15; information, checked where possible):**
1. ADR 0029's producer moves to `main` as `scripts/gc/prod.py` (branch `gc-producers`, gated at
   the time of writing).
2. It fixes `local_cert`'s Bézout pair for a non-monic associate of the gcd. Reproducer:
   `scripts/gc/test_bezout_pair.py`, `y³ = x⁴ + 2` at infinity. The fix changes no ADR 0029
   certificate.
   - **Checked here:** the `x⁴ + y⁴ = 1` path test's maximality certificates pass `checkMax` and
     `checkL` with this draft's copy.
   - **Decision:** N3's producer work builds on `scripts/gc/prod.py`, not on the copy in
     `py/prod29.py`.
3. ADR 0032 draft v1 records the Picard curve's fibre over `x⁴ + 1` as refused, and ADR 0032's
   `checkCurveG` reaches fibres only through `checkSupp` → `checkFibre`/`checkPlace`. So N3 applies
   to it without changes to ADR 0032's definitions.
   - **Checked here:** the fibre passes the amended check (`TestsN3.lean`, "Picard").

## Open questions for the lead

None open. v1's four were answered on 2026-11-15 ("The lead's answers to v1's open questions").

## Commands run (2026-11-15)

**v2 (2026-11-15, after the review).** Compiled from `~/scratch/wt-numfield-adr` (`origin/main`
at the branch point, with CompPoly's extension modules built) by `~/scratch/adr33/run.sh`.
Times are unlocked and indicative. Memory is peak RSS of the whole `lean` process
(`/usr/bin/time %M`), including about 4 GB of imports.

| file | guards / examples | time | peak RSS | result |
|---|---|---|---|---|
| `Draft.lean` | — | 3.7 s | 4.05 GB | no errors (warnings: `sorry` only) |
| `TestsN1.lean` | 71 / 0 | 4.2 s | 4.02 GB | no failure |
| `TestsK.lean` | 0 / 9 (`= false` by `decide +kernel`) | 13.6 s | 4.67 GB | all proved |
| `TestsN2.lean` | 32 / 10 | 7.6 s | 4.25 GB | no failure |
| `TestsN3.lean` | 16 / 0 | 3.2 s | 4.01 GB | no failure |
| `TestsN3a.lean` | 140 (98 copied + 42 equality) | 8.3 s | 4.06 GB | no failure |
| `TestsN3b.lean` | 143 / 4 (135 copied + 8 equality) | 34.4 s | 4.15 GB | no failure |
| `TestsNV.lean` | 0 / 6 (incl. the explicit embedding `σ8`) | 4.1 s | 4.26 GB | no errors |

- **`python3 scripts/check_failure_sites.py … --draft ~/scratch/adr33/Draft.lean`:** item 7.
- **`python3 scripts/mutate_common.py ~/scratch/adr33/mut/mutants.json`:** item 8.
- **The review note's provenance check:** `~/scratch/adr33/prov/prov33.py` and `contains_nows.py`
  (`notes/reviews/2026-11-15-adr33.md`).
- **Unchanged from v1, not re-run:** the trial branch (`numfield-trial`, `d1ba05c`; N3 is unchanged
  in v2) and the build probe. The review re-ran both independently and reproduced the numbers.
- **Not run:** the full local suite and local CI (documentation only), and timing under the gate
  lock.

**v1 (2026-11-15).** The draft and tests as in v1's Appendix B (no failures). `trial_check.sh` and
the trial path test: see "Feasibility".

## Build record: N1 + N3, branch `adr33-build` (2026-11-15)

### Amendment found during the build (T6): S3b/S3d in their in-place form (signed off by the lead, 2026-11-15)

- **The change.** S3b (`checkPlace_base`) and S3d (`checkFibre_base`) are replaced by
  `Risch.GC.checkIrrQZ_none (g : PQ) (c : IrrCert) : checkIrrQZ g c none = checkIrrQ g c`
  (`Risch/NumField/PlaceIrr.lean`).
- **The reason.** Appendix A stated S3b/S3d against a copy of `main`'s `checkPlace`/`checkFibre`
  in the draft namespace `Draft33` (with `PlaceW.base`). Once the amendment is made in place, that
  copy no longer exists, so the statements cannot be stated. What they asserted reduces to this
  equation: with `πZ = μZ = none`, the one changed pair of conjuncts is `main`'s, and every other
  conjunct of `checkPlace` (and all of `checkFibre`) is textually unchanged.
- **The evidence.** The existing GC suites, forgeries included, pass unchanged against the amended
  checks: `Test/GCChecks.lean` (4.6 s), `Test/Adr29Checks.lean` (28.1 s), `Test/Adr29ConstField.lean`,
  `Test/Adr25Statements.lean`, `Test/Adr29Statements.lean`. The draft's 50 equality guards (Appendix
  B, `TestsN3a`/`TestsN3b`) compared the draft copy with `main`, so they do not run in place.
- **Stop trigger T6 fired and was resolved** by this sign-off. No ADR 0025 or ADR 0029 statement
  text changed.

### What was built

| stage | content | files |
|---|---|---|
| N1 | D1–D6 (verbatim); S1 `irreducible_of_checkIrrZ`; S1a–S1g; helpers | `Risch/NumField/{Defs, Hensel, Bridges, SubSums, RemMonic, Subset, Scale, Patterns, Candidate, Irreducible}.lean` |
| N3 | ADR 0025 Amendment 2 in place: P1 `checkIrrQZ`, `PlaceW.πZ/μZ`, `checkPlace`; `PlaceCheck`'s two fields; 66 renamed proof lines in 11 GC files (the trial's diff, applied 3-way); S3a, S3b (in-place form), S3c | `Risch/GC/Places/{Defs, Ideal, Fibre, Expansion}.lean`, `Risch/GC/Div/*.lean`, `Risch/NumField/{PlaceIrr, PlaceCheck}.lean` |
| tests | Appendix B's N1 tests and kernel negatives; the G1–G3 path test and reach; the statement check | `Test/Adr33Checks.lean`, `Test/Adr33Path.lean`, `Test/Adr33Statements.lean`, `scripts/test_adr33_statements.py` (with its `fullsuite.sh` step; both signed off by the lead, 2026-11-15) |

- **Axioms.** `#print axioms` for S1, S1a–S1g, S3a, S3b, S3c gives `[propext, Classical.choice,
  Quot.sound]`.
- **How the proofs were written.** S1a, S1b, S1f, S1g, the bridges and the S1 assembly were written
  by sub-agents in scratch, then recompiled and axiom-checked independently by the build session
  before each commit.
- **Unused signed-off hypotheses**, kept as signed off: `hD` in S1a, `hh` in S1b, `hn` in S1f.
- **Checks run** (unlocked, indicative times; peak RSS of the whole `lean` process):

  | check | result |
  |---|---|
  | `lake build` | green (4,522 jobs) |
  | `Test/Adr33Checks.lean` | 71 guards and 9 kernel negatives, no failure; 13.3 s, 4.98 GB |
  | `Test/Adr33Path.lean` | 24 guards, no failure; 4.1 s, 4.30 GB |
  | `Test/Adr33Statements.lean` | no errors; 2.2 s, 4.29 GB |
  | `python3 scripts/test_adr33_statements.py` | passed (2 positive, 34 negative controls) |
  | the GC suites and statement checks above | pass unchanged |
  | `scripts/ci_local/preflight.sh` | passed |
- **Lemma map:** RISCH-182 (N1), RISCH-183 (N3) (renumbered at the gate: RISCH-181 was taken on
  `main` meanwhile).
- **T3:** see "Mutation table" (the lead's ruling).
- **Not in this build:** N2 (the field type). GitHub's `ci.yml` does not list
  `test_adr33_statements.py` (nor `test_adr32_statements.py`); only the `fullsuite.sh` step was
  signed off.

## Build record: N2, branch `adr33-n2` (2026-11-15)

| content | files |
|---|---|
| E1–E3, E5, `NF.ofRat`/`NF.qsmul`, `inv_eq_NFinv`, `NF.equivAdjoinRoot` (verbatim from Appendix A v2) | `Risch/NumField/FieldDefs.lean` |
| E4 `NF.instField` (`⁻¹` is `NF.inv`; `ratCast`/`qsmul` coordinatewise and gcd-free, review M-3) and `NF.charZero`; `ratCast_eq_ofRat`, `qsmul_eq_NFqsmul` (by `rfl`); S2a; S2b without `Fact` (v2 L-1); `NF.isAlgebraic`; S2g `NF.constCoords` | `Risch/NumField/Field.lean` |
| S2c, S2d, S2e (non-vacuity: exactly `d` embeddings), S2f without `Fact` (v2 L-1) | `Risch/NumField/Embed.lean` |
| tests: Appendix B's `TestsN2` and `TestsNV` (sanity, leak guards L-3, the gcd-free cast M-3, S2b on a reducible modulus, the explicit embedding L-4, `(NF P8)(X)` with `X′ = 1`), and the T5 smoke test | `Test/Adr33Field.lean` |

- **Axioms.** `#print axioms` for every N2 theorem and instance gives `[propext, Classical.choice,
  Quot.sound]`.
- **How the proofs were written.** By sub-agents in scratch, then recompiled and axiom-checked by the
  build session before each commit.
- **Proof route.** S2c–S2f go through `AdjoinRoot P.poly` (no field structure on `NF P` is
  needed). E4's obligations and S2b go through the `normXgcd` Bézout identity, transported by
  `NF.equivAdjoinRoot`.
- **Names.** The two instances that Appendix A left anonymous are named `NF.isAlgebraic` and
  `NF.constCoords`. Their types are unchanged.
- **Stop triggers.**
  - **T4** (`Ext`'s `Inv` or `Algebra` leaking) did not fire. `inv_eq_NFinv` and the field-path
    `rfl` examples hold, the leak guards pass, and `Ext`'s Fermat inverse is shown wrong on `Ext`
    itself (`= false` in the kernel).
  - **T5** (`NF P` unusable as `LvlK`'s `K`) did not fire. `LvlK (NF P8)` elaborates, and the base
    tower's derivation gives `x′ = 1`, `ζ′ = 0`, `(x·ζ)′ = ζ` and `x′ ≠ 0`.
- **Size.** 470 lines in `Risch/NumField/{FieldDefs, Field, Embed}.lean`, under the 650–1,300
  estimate.
- **Checks run** (unlocked, indicative):

  | check | result |
  |---|---|
  | `lake build` | green (4,531 jobs) |
  | `Test/Adr33Field.lean` | no failure; 8.6 s, 4.57 GB peak RSS |
  | `Test/Adr33Statements.lean` (now with `inv_eq_NFinv`, `ratCast_eq_ofRat`, `qsmul_eq_NFqsmul`, S2a–S2f and the four instance types) | no errors; 2.4 s, 4.30 GB |
  | `python3 scripts/test_adr33_statements.py` (24 new perturbation entries; no logic change) | passed (2 positive, 58 negative controls) |
- **Lemma map:** RISCH-184.

## Status and follow-ups (the lead, 2026-11-16)

**ADR 0033 is complete for its scope (N1–N3).**
- N1 + N3: merge `161f40b`, CI record `3a62fcd`.
- N2: merge `6f0c3dd`, CI record `9d6d2c6`.

The plan's later stages are held:

- **N4 (number-field constants inside towers: the 26 nested-radical trig entries over `NF P`) is
  held.** It becomes part of the generic integrator's stage S2 (constants), after S0's sign-off
  (ADR 0034) and S1. N2's type is ready for it: `LvlK (NF P)` elaborates, and the base tower's
  derivation behaves (the T5 smoke test, `Test/Adr33Field.lean`).
  **Answered today by `routeTrig3` (note, the lead, 2026-11-20).** All 26 entries are answered
  `integral` on `main` by ADR 0024's trig route, `routeTrig3`. Every integrand has only rational
  constants; the nested radicals occur only in Rubi's antiderivatives. The tan pullback (`toTrig`,
  `t = tan(qx/2)`) gives a rational function of `t` over `ℚ`, and `risch` integrates it at level
  0, with its checked certificate; the algebraic constants stay implicit in its root sums, so no
  field of degree 8 is needed. ADR 0021's count of 26 was measured against `integrateK`'s
  certificate path, before the trig route existed (ADR 0022, signed off 2026-11-12; ADR 0024 v2,
  2026-11-14). Record: `corpus/TRIG26_RESULTS.md` (`scripts/run_trig26.py`, compiled through `lake
  exe speccorpus FILE ID trig26`; 26 of 26 `integral`, 3 negative controls). The certificate path
  in Rubi's explicit constants (`integrateK` over `NF P`) remains open and costly: in the reach
  spike (`~/scratch/reach-n4/REPORT.md`, scratch) Rubi's constants needed fields of degree 8 to
  36, and `buildK (e + G)` did not finish within 900 s compiled on any degree-8 entry tried. N4 is
  therefore not a consumer of verdicts for S2b; what remains for it is that certificate path.
- **N5 (embeddings into `ℚ_p` at split primes, for torsion over `NF P`) is held.** It waits for a
  torsion consumer over general number fields: G5 on general curves, or ADR 0027 beyond quadratic
  fields. The design is in this ADR's spike (`spike/numfield/REPORT.md` §2): a simple root mod `p`,
  Hensel-lifted, closed by Mathlib's `hensels_lemma`.
- **Also open from the spike, not scheduled:** van Hoeij's knapsack certificate and tower (Kummer)
  certificates, if a field ever has more than about 16 modular factors at every prime (spike §1.8).

## Appendix A: the Lean draft (`~/scratch/adr33/Draft.lean`, verbatim)

Compiled against `main` (`0146ca1` + `origin/main` at the time of each run) with CompPoly's
`Fields/Extension` modules built (`lake build CompPoly.Fields.Extension.Field`).

```lean
import Risch.GC.Places.Fibre
import Risch.Const.Quadratic
import Risch.TowerK.Check
import CompPoly.Fields.Extension.Field
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable

/-!
# ADR 0033 draft: general number fields `ℚ[z]/(m)` (N1–N3)

* **N1** (`Risch/NumField/Defs.lean`, `Risch/NumField/Irreducible.lean`): the certificate `checkIrrZ` (D1–D6) and its soundness
  `irreducible_of_checkIrrZ` (S1), with the stage lemmas S1a–S1g its proof goes through.
* **N2** (`Risch/NumField/Field.lean`): the field `NF P` (E1–E5): CompPoly's `Ext P` behind a `def`, a
  computable inverse by `normXgcd`, the `Field` instance under `Fact (Irreducible P.poly)`; checked
  inverses (S2b), embeddings into `ℂ` (S2c–S2e), constants (S2f), coordinates (S2g).
* **N3** (`Risch/GC/`): `checkIrrQZ` (P1) beside `checkIrrQ`, and the amended G2-E6 (`PlaceW` with
  two optional `ZCert`s, `checkPlace` with `checkIrrQZ`), shown here in the namespace
  `Risch.GC.Draft33`; on `main` they replace the G2-E6 text in `Risch/GC/Places/Defs.lean`.

`sorry` marks a proof to be written at build time. Lemmas proved in the spike are proved here.
-/

open Polynomial

namespace Risch.NumField

open CompPoly Risch.GC

/-! ## N1: the certificate (D1–D6) -/

/-- **D1.** An integer list read as a polynomial over `ZMod N`. -/
def polyZ (N : ℕ) [Fact (1 < N)] (cs : List ℤ) : Poly (ZMod N) :=
  ((List.range cs.length).map fun i =>
    CPolynomial.C ((cs.getD i 0 : ℤ) : ZMod N) * CPolynomial.X ^ i).sum

/-- **D1.** `fᵢ = mᵢ·D^(n−i)`, `i ≤ n = deg m` (the coefficients of `scaleRoots m D`). -/
def scaled (m : PQ) (D : ℕ) : List ℚ :=
  (List.range (m.natDegree + 1)).map fun i => m.coeff i * (D : ℚ) ^ (m.natDegree - i)

/-- **D1.** The symmetric representative in `(−N/2, N/2]` of a residue mod `N`. -/
def symRep (N : ℕ) (a : ZMod N) : ℤ :=
  let v := a.val
  if 2 * v ≤ N then (v : ℤ) else (v : ℤ) - N

/-- **D1.** Remainder of `f` by a monic `g` (ascending integer lists, `g`'s last entry `1`). -/
def remMonic (f g : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let r := (List.range (f.length - dg)).foldl (fun r _ =>
      let d := r.length - 1
      let c := r.getD d 0
      let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
      (List.range d).map fun i => r.getD i 0 - sh.getD i 0) f
  (List.range dg).map fun i => r.getD i 0

/-- **D1.** Sub-sums of a list of degrees. -/
def subSums (ds : List ℕ) : List ℕ :=
  ds.foldl (fun s d => (s ++ s.map (· + d)).dedup) [0]

/-- **D1.** Pairwise distinctness (Boolean). -/
def allDistinct {α} [BEq α] (xs : List α) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j =>
    i == j || !(xs[i]? == xs[j]?)

/-- **D2.** A certified factorization of `f mod p` into monic irreducibles: the factors (integer
lists, read mod `p`) and, per factor, its Rabin witnesses (as in ADR 0025's `IrrCert.rabin`). -/
structure ModFac where
  p : ℕ
  facs : List (List ℤ)
  rabin : List (List (List ℤ × List ℤ))
deriving Inhabited, Repr

/-- **D2.** The certificate: a scale `D`, pattern primes (the head is lifted when lifting is
needed), a precision `k` and the lifts. All witnesses (rule 9c). -/
structure ZCert where
  D : ℕ
  pats : List ModFac
  k : ℕ
  lifts : List (List ℤ)
deriving Inhabited, Repr

/-- **D3.** The degree pattern of a checked factorization of `f mod p`, or `none`. -/
def checkModFac (fz : List ℤ) (c : ModFac) : Option (List ℕ) :=
  if h : Nat.Prime c.p then
    haveI : Fact c.p.Prime := ⟨h⟩
    haveI : Fact (1 < c.p) := ⟨h.one_lt⟩
    let gs := c.facs.map (polyZ c.p)
    if gs.all (fun g => g.leadingCoeff == 1 && 1 ≤ g.natDegree) &&
        gs.prod == polyZ c.p fz &&
        allDistinct gs &&
        gs.length == c.rabin.length &&
        (gs.zip c.rabin).all (fun (g, w) => rabinCheck c.p g g.natDegree w)
    then some (gs.map (·.natDegree)) else none
  else none

/-- **D4.** The candidate `G_S`: the symmetric representative of `Π_{j∈S} lⱼ mod N`. -/
def candidate (N : ℕ) [Fact (1 < N)] (lifts : List (Poly (ZMod N))) (S : List ℕ) : List ℤ :=
  let G := (S.map fun j => lifts.getD j 0).prod
  (List.range (G.natDegree + 1)).map fun i => symRep N (G.coeff i)

/-- **D5.** The recombination check at the lifted prime. -/
def checkLift (fz : List ℤ) (n : ℕ) (allowed : List ℕ) (pc : ModFac) (k : ℕ)
    (lifts : List (List ℤ)) : Bool :=
  let p := pc.p
  let N := p ^ k
  if hN : 1 < N ∧ 1 < p then
    haveI : Fact (1 < N) := ⟨hN.1⟩
    haveI : Fact (1 < p) := ⟨hN.2⟩
    let ls := lifts.map (polyZ N)
    let degs := ls.map (·.natDegree)
    let c := Nat.choose (n / 2) (n / 4)
    let normSq : ℕ := (fz.map fun a => a.natAbs ^ 2).sum
    1 ≤ k &&
    lifts.length == pc.facs.length &&
    ls.all (fun g => g.leadingCoeff == 1) &&
    (lifts.zip pc.facs).all (fun (l, g) => polyZ p l == polyZ p g) &&
    ls.prod == polyZ N fz &&
    4 * c ^ 2 * normSq < N ^ 2 &&
    ((List.range lifts.length).sublists.all fun S =>
      let d := (S.map fun j => degs.getD j 0).sum
      !(allowed.contains d && 2 * d ≤ n) ||
        (remMonic fz (candidate N ls S)).any (· != 0))
  else false

/-- **D6.** `m ∈ ℚ[z]` monic is certified irreducible. -/
def checkIrrZ (m : PQ) (c : ZCert) : Bool :=
  let n := m.natDegree
  m.leadingCoeff == 1 && 1 ≤ n &&
  (n == 1 ||
    (1 ≤ c.D && (scaled m c.D).all (·.den == 1) &&
      let fz := (scaled m c.D).map (·.num)
      match c.pats.mapM (checkModFac fz) with
      | none => false
      | some [] => false
      | some (d0 :: ds) =>
        let allowed := (List.range n).filter fun d =>
          0 < d && (d0 :: ds).all fun pat => (subSums pat).contains d
        allowed.isEmpty ||
          match c.pats with
          | pc :: _ => checkLift fz n allowed pc c.k c.lifts
          | [] => false))

/-! ## N1: statements -/

/-- The integer polynomial of an ascending list. -/
noncomputable def toPolyZ (cs : List ℤ) : ℤ[X] := ∑ i ∈ Finset.range cs.length, C (cs.getD i 0) * X ^ i

/-- **S1 (N1, headline).** A passing certificate proves `m` irreducible over `ℚ`. -/
theorem irreducible_of_checkIrrZ (m : PQ) (c : ZCert) (h : checkIrrZ m c = true) :
    Irreducible (CPolynomial.toPoly m) := by
  sorry

/-- **S1a (scaling).** With `D ≥ 1` and integral `scaled m D`, a factorization of `m` over `ℚ` gives
monic integer factors of `f` of the same degrees. -/
theorem exists_int_factor (m : PQ) (D : ℕ) (hm : (CPolynomial.toPoly m).Monic) (hD : 1 ≤ D)
    (hint : (scaled m D).all (·.den == 1) = true)
    (hred : ¬ Irreducible (CPolynomial.toPoly m)) (h1 : 1 ≤ m.natDegree) :
    ∃ g h : ℤ[X], g.Monic ∧ h.Monic ∧ g * h = toPolyZ ((scaled m D).map (·.num)) ∧
      0 < g.natDegree ∧ 0 < h.natDegree := by
  sorry

/-- **S1b (patterns).** A checked factorization mod `p`: every monic integer factor of `f` has a
degree that is a sub-sum of the pattern. -/
theorem natDegree_mem_subSums {fz : List ℤ} {c : ModFac} {ds : List ℕ}
    (h : checkModFac fz c = some ds) {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic)
    (hgh : g * h' = toPolyZ fz) : g.natDegree ∈ subSums ds := by
  sorry

/-- **S1c (Hensel uniqueness; proved in the spike).** -/
theorem hensel_unique {R : Type*} [CommRing R] {A A' B B' : R[X]} (hA : A.Monic) (hA' : A'.Monic)
    (hmul : A * B = A' * B') (hc1 : IsCoprime A' B) (hc2 : IsCoprime A B') : A = A' := by
  sorry -- proved: spike/numfield/lean/HenselUnique.lean (`hensel_unique`, `monic_eq_of_dvd`)

/-- **S1d (coprimality lifts; proved in the spike).** -/
theorem isCoprime_of_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hsurj : Function.Surjective φ) (hker : ∀ x, φ x = 0 → IsNilpotent x) {a b : R}
    (h : IsCoprime (φ a) (φ b)) : IsCoprime a b := by
  sorry -- proved: spike/numfield/lean/HenselUnique.lean

/-- **S1e (Mignotte over `ℤ`; proved in the spike).** -/
theorem mignotte_int {f g h : ℤ[X]} (hh : h.Monic) (hgh : g * h = f) (i : ℕ) :
    ((g.coeff i : ℝ)) ^ 2 ≤
      (g.natDegree.choose i : ℝ) ^ 2 * ∑ j ∈ f.support, ((f.coeff j : ℝ)) ^ 2 := by
  sorry -- proved: spike/numfield/lean/HenselUnique.lean

/-- **S1f (the lifted factor is a candidate).** Under `checkLift`'s products, reductions and bound,
a monic integer factor `g` of `f` with `2·deg g ≤ n` equals `G_S` for the `S` of its reduction. -/
theorem eq_candidate {fz : List ℤ} {n : ℕ} {allowed : List ℕ} {pc : ModFac} {k : ℕ}
    {lifts : List (List ℤ)} {ds : List ℕ} (hpc : checkModFac fz pc = some ds)
    (h : checkLift fz n allowed pc k lifts = true) (hn : n = (toPolyZ fz).natDegree)
    {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic) (hgh : g * h' = toPolyZ fz)
    (hdeg : 2 * g.natDegree ≤ n) :
    ∃ (S : List ℕ) (_ : S.Sublist (List.range lifts.length)) (_ : Fact (1 < pc.p ^ k)),
      toPolyZ (candidate (pc.p ^ k) (lifts.map (polyZ (pc.p ^ k))) S) = g ∧
      (S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum =
        g.natDegree := by
  sorry

/-- **S1g (`remMonic`).** For monic `g` (exact length, last entry `1`), a zero remainder iff `g ∣ f`. -/
theorem remMonic_eq_zero_iff (f g : List ℤ) (hg : g.getLast? = some 1) :
    (remMonic f g).all (· == 0) = true ↔ toPolyZ g ∣ toPolyZ f := by
  sorry

end Risch.NumField

/-! ## N2: the field `ℚ[z]/(m)` (E1–E5) -/

namespace Risch.NumField

open CompPoly CompPoly.Extension Risch.GC
open scoped Differential

/-- **E1.** The parameters of `ℚ[z]/(m)` for a monic `m` of degree `≥ 2`: its lower
coefficients (the leading `1` is implicit). `q := 0` is read by no statement here: in CompPoly
(`9be21b0`) it is read only by `Ext`'s Fermat `Inv`/`Div` (hidden by `NF`'s `def`) and by
`Cardinality.lean` and `Ext.instField`'s lemmas, all guarded by `[Finite F]`, which fails for `ℚ`
(v2, review L-2; note `Nat.card ℚ = 0`, so `Fact (Nat.card ℚ = q)` alone would not guard them). -/
def nfParams (m : PQ) (h : 2 ≤ m.natDegree) : ExtensionParams ℚ :=
  ⟨m.natDegree, h, Vector.ofFn fun i => m.coeff i, 0⟩

/-- **E2.** The field type: CompPoly's `Ext P` behind a `def`, so that `Ext`'s finite-field `Inv`
(Fermat) is not found. -/
def NF (P : ExtensionParams ℚ) : Type := Ext P

variable {P : ExtensionParams ℚ}

instance : CommRing (NF P) := inferInstanceAs (CommRing (Ext P))
instance : DecidableEq (NF P) := inferInstanceAs (DecidableEq (Ext P))
instance : BEq (NF P) := inferInstanceAs (BEq (Ext P))
instance : LawfulBEq (NF P) := inferInstanceAs (LawfulBEq (Ext P))
instance : Inhabited (NF P) := ⟨0⟩
instance : Nontrivial (NF P) := inferInstanceAs (Nontrivial (Ext P))

/-- The generator `z`. -/
def NF.gen : NF P := (Ext.gen : Ext P)
/-- Coordinates in the power basis. -/
def NF.coord (x : NF P) (i : Fin P.d) : ℚ := Ext.coeff (show Ext P from x) i
/-- The element with coordinates `c`. -/
def NF.ofCoord (c : Fin P.d → ℚ) : NF P := (Ext.ofFn c : Ext P)

/-- `x` as a polynomial of degree `< d`, and the modulus, as CompPoly polynomials. -/
def NF.toCPoly (x : NF P) : PQ := ((List.range P.d).map fun i =>
  pC (if h : i < P.d then x.coord ⟨i, h⟩ else 0) * pX ^ i).sum
def modulusC (P : ExtensionParams ℚ) : PQ :=
  pX ^ P.d + ((List.range P.d).map fun i => pC (P.lowerCoeffNat i) * pX ^ i).sum
def NF.ofCPoly (a : PQ) : NF P :=
  NF.ofCoord fun i => (a % modulusC P).coeff i

/-- **E3.** The inverse: `s` from the normalized extended gcd `s·x + t·m = g`, reduced mod `m`
(`0` when the gcd is not `1`, e.g. at `x = 0`). Computable; used by compiled code only (kernel-side
checks carry inverse witnesses, S2b). -/
def NF.inv (x : NF P) : NF P :=
  let r := CPolynomial.normXgcd x.toCPoly (modulusC P)
  if r.1 == 1 then NF.ofCPoly r.2.1 else 0

instance : Inv (NF P) := ⟨NF.inv⟩
instance : Div (NF P) := ⟨fun x y => x * NF.inv y⟩

/-- **E3 (v2, review L-3).** Every `⁻¹` on `NF P` is `NF.inv` (not `Ext`'s Fermat inverse). -/
theorem inv_eq_NFinv (x : NF P) : x⁻¹ = NF.inv x := rfl

/-- **E4 (v2, review M-3).** The rational cast and the rational action, coordinatewise: no
division in `NF P`, so no `normXgcd` (kernel-side checks compute no gcd). -/
def NF.ofRat (q : ℚ) : NF P := NF.ofCoord fun i => if (i : ℕ) = 0 then q else 0
def NF.qsmul (q : ℚ) (x : NF P) : NF P := NF.ofCoord fun i => q * x.coord i

/-- **E4.** The field structure, given `m` irreducible. -/
instance NF.instField [Fact (Irreducible P.poly)] : Field (NF P) where
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel _ h := sorry
  inv_zero := sorry
  ratCast := NF.ofRat
  ratCast_def q := sorry
  nnratCast q := NF.ofRat q
  nnratCast_def q := sorry
  qsmul := NF.qsmul
  qsmul_def q x := sorry
  nnqsmul q x := NF.qsmul q x
  nnqsmul_def q x := sorry

/-- **E4.** Characteristic 0, so `Algebra ℚ (NF P)` is Mathlib's `DivisionRing.toRatAlgebra` (not
`Ext`'s `instAlgebra`, which is not exposed: one ℚ-algebra structure, no diamond). -/
instance NF.charZero [Fact (Irreducible P.poly)] : CharZero (NF P) := by
  sorry

/-- **E4 (v2, review M-3).** The field's rational cast and action are M-3's coordinatewise
definitions (by `rfl`), so they never call `NF.inv`. -/
theorem ratCast_eq_ofRat [Fact (Irreducible P.poly)] (q : ℚ) : (q : NF P) = NF.ofRat q := rfl
theorem qsmul_eq_NFqsmul [Fact (Irreducible P.poly)] (q : ℚ) (x : NF P) : q • x = NF.qsmul q x := rfl

/-- **E5.** The checked-inverse witness: `y` is accepted as `x⁻¹` when `x·y = 1`. -/
def checkInv (x y : NF P) : Bool := x * y == 1

/-- **S2a (the field from a certificate).** -/
theorem fact_irreducible_of_checkIrrZ (m : PQ) (hd : 2 ≤ m.natDegree) (c : ZCert)
    (h : checkIrrZ m c = true) : Fact (Irreducible (nfParams m hd).poly) := by
  sorry

/-- **S2b (checked inverses).** v2 (review L-1): without `Fact (Irreducible P.poly)`, a stronger
statement: a checked `x·y = 1` makes `x` a unit, and `NF.inv` returns its inverse. -/
theorem eq_inv_of_checkInv {x y : NF P} (h : checkInv x y = true) :
    y = x⁻¹ := by
  sorry

/-- The bridge to Mathlib (CompPoly's `ringEquivQuot`). -/
noncomputable def NF.equivAdjoinRoot (P : ExtensionParams ℚ) : NF P ≃+* AdjoinRoot P.poly :=
  Ext.ringEquivQuot P

/-- **S2c (every embedding sends `z` to a root).** -/
theorem isRoot_emb (σ : NF P →+* ℂ) : (P.poly.map (algebraMap ℚ ℂ)).IsRoot (σ NF.gen) := by
  sorry

/-- **S2d (every root gives exactly one embedding).** -/
theorem existsUnique_emb {r : ℂ} (hr : (P.poly.map (algebraMap ℚ ℂ)).IsRoot r) :
    ∃! σ : NF P →+* ℂ, σ NF.gen = r := by
  sorry

/-- **S2e (non-vacuity of "every embedding": there are exactly `d ≥ 2`).** -/
theorem card_emb [Fact (Irreducible P.poly)] : Nat.card (NF P →+* ℂ) = P.d := by
  sorry

instance [Fact (Irreducible P.poly)] : Algebra.IsAlgebraic ℚ (NF P) := by
  sorry

/-- **S2f (constants; ADR 0012's K0 for `NF P`).** v2 (review L-1): without `Fact`, a stronger
statement (every element of `NF P` is algebraic over `ℚ` whether or not `m` is irreducible).
In any differential field of characteristic 0,
the image of `NF P` is constant. -/
theorem deriv_algebraMap_eq_zero {L : Type} [Field L] [CharZero L]
    [Differential L] (φ : NF P →+* L) (a : NF P) : (φ a)′ = 0 := by
  sorry

/-- **S2g (coordinates).** -/
instance [Fact (Irreducible P.poly)] : ConstCoords (NF P) where
  dim := P.d
  coords := NF.coord
  coords_add := sorry
  coords_ratMul := sorry
  coords_eq_zero := sorry

end Risch.NumField

/-! ## N3: places with `checkIrrZ` beside `checkIrrQ` -/

namespace Risch.GC

open CompPoly

/-- **P1.** Irreducibility by Rabin (`checkIrrQ`, unchanged) or, when given, by `checkIrrZ`. -/
def checkIrrQZ (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert) : Bool :=
  checkIrrQ g c || match z with
    | some z => Risch.NumField.checkIrrZ g z
    | none => false

/-- **S3a (N3).** The same conclusion as ADR 0025's S2. -/
theorem irreducible_of_checkIrrQZ (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert)
    (h : checkIrrQZ g c z = true) : Irreducible (CPolynomial.toPoly g) := by
  sorry

namespace Draft33

/-- **G2-E6 (amended).** As on `main`, with two new fields `πZ`, `μZ` (default `none`): optional
`checkIrrZ` certificates for `π` and `μ`. Existing `{ … }` data is unchanged. -/
structure PlaceW where
  πIrr : IrrCert
  μ : PQ
  μIrr : IrrCert
  α : PQ
  e : ℕ
  c : PQ
  cinv : PQ
  ys : List PQ
  M : ℕ
  z0 : PQ
  dinv : PQ
  unif : List PQ
  resgen : List PQ
  πZ : Option Risch.NumField.ZCert := none
  μZ : Option Risch.NumField.ZCert := none
deriving Inhabited

/-- The `main` witness underlying an amended one (all fields but `πZ`, `μZ`). -/
def PlaceW.base (w : PlaceW) : Risch.GC.PlaceW :=
  { πIrr := w.πIrr, μ := w.μ, μIrr := w.μIrr, α := w.α, e := w.e, c := w.c, cinv := w.cinv,
    ys := w.ys, M := w.M, z0 := w.z0, dinv := w.dinv, unif := w.unif, resgen := w.resgen }

/-- **G2-E6 (amended).** `main`'s `checkPlace` with `checkIrrQZ` for `π` and `μ`; every other
conjunct verbatim. -/
def checkPlace (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW) : Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  checkIrrQZ π w.πIrr w.πZ && checkIrrQZ w.μ w.μIrr w.μZ && 1 ≤ w.e &&
  nred w.μ (sevalQ w.μ 1 π [w.α]).head! == 0 &&
  nred w.μ (w.c * w.cinv) == 1 &&
  N ≤ w.M &&
  (let G := w.base.G C T
   G.all (fun s => (List.range w.M).all fun j => nred w.μ (lget s j) == 0) &&
   (let hZ : List PQ := G.map fun s => lget s w.M
    let hv := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + lget hZ i * w.z0 ^ i) 0
    let hd := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + pC (i : ℚ) * lget hZ i * w.z0 ^ (i - 1)) 0
    nred w.μ hv == 0 && nred w.μ (hd * w.dinv) == 1)) &&
  (let (nu, de) := w.base.elemSeries C B T w.unif
   let o := sord w.μ T de
   o + 1 < N && sord w.μ T nu == o + 1) &&
  (let (nu, de) := w.base.elemSeries C B T w.resgen
   let o := sord w.μ T de
   o < N && sord w.μ T nu ≥ o && nred w.μ (lget nu o - pX * lget de o) == 0)

/-- **S3b (N3: conservativity).** With no `ZCert`, the amended check is `main`'s. -/
theorem checkPlace_base (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW)
    (hπ : w.πZ = none) (hμ : w.μZ = none) :
    checkPlace C B π w = Risch.GC.checkPlace C B π w.base := by
  sorry

/-- **S3c (N3).** The amended check implies `main`'s with the irreducibility conjuncts replaced by
their conclusion (what every proof downstream of `PlaceCheck` uses). -/
theorem checkPlace_irr (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW)
    (h : checkPlace C B π w = true) :
    Irreducible (CPolynomial.toPoly π) ∧ Irreducible (CPolynomial.toPoly w.μ) := by
  sorry

/-- **G2-E7 (amended).** `checkFibre`, verbatim over the amended places. -/
structure FibreW where
  π : PQ
  places : List PlaceW
  sep : List (List PQ)
deriving Inhabited

def checkFibre (C : Curve) (B : OrderBasis) (fw : FibreW) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
  fw.places.all (fun w => checkPlace C B fw.π w && w.μ.natDegree % dπ == 0) &&
  (fw.places.map fun w => w.e * (w.μ.natDegree / dπ)).sum == C.n &&
  pairs.length == fw.sep.length &&
  (pairs.zip fw.sep).all fun ((i, j), u) =>
    let wi := fw.places.getD i default
    let wj := fw.places.getD j default
    let Ti := max (wi.M + 1) (wi.ys.length + 1)
    let Tj := max (wj.M + 1) (wj.ys.length + 1)
    let (ni, di) := wi.base.elemSeries C B Ti u
    let (nj, dj) := wj.base.elemSeries C B Tj u
    let oi := sord wi.μ Ti di
    let oj := sord wj.μ Tj dj
    oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi &&
    oj < wj.ys.length && sord wj.μ Tj nj == oj

/-- **S3d (N3: conservativity of the fibre check).** -/
theorem checkFibre_base (C : Curve) (B : OrderBasis) (fw : FibreW)
    (h : ∀ w ∈ fw.places, w.πZ = none ∧ w.μZ = none) :
    checkFibre C B fw = Risch.GC.checkFibre C B ⟨fw.π, fw.places.map PlaceW.base, fw.sep⟩ := by
  sorry

end Draft33

end Risch.GC
```

## Appendix B: the tests (`~/scratch/adr33/`, verbatim; each compiled against Appendix A)

### `TestsN1.lean`

```lean
import Draft

/-! ## N1: the corpus (15 certificates; generated by `py/zcert.py` via the spike's `gen_tests.py`) -/

namespace Risch.NumField.T33
open Risch.GC Risch.NumField

def m_z4p1 : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_z4p1 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
#guard checkIrrZ m_z4p1 c_z4p1

def m_a4 : PQ := ofList [(12 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_a4 : ZCert := ⟨1, [⟨5, [[1, 1], [2, 1, 4, 1]], [[], [([2, 0, 3], [3, 4])]]⟩, ⟨17, [[7, 4, 1], [9, 13, 1]], [[([6, 3], [6])], [([10, 12], [7])]]⟩], 0, []⟩
#guard checkIrrZ m_a4 c_a4

def m_sd2 : PQ := ofList [(1 : ℚ), (0 : ℚ), (-10 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_sd2 : ZCert := ⟨1, [⟨5, [[2, 0, 1], [3, 0, 1]], [[([0, 4], [3])], [([0, 1], [2])]]⟩], 3, [[27, 0, 1], [88, 0, 1]]⟩
#guard checkIrrZ m_sd2 c_sd2

def m_q35 : PQ := ofList [(4 : ℚ), (0 : ℚ), (-16 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_q35 : ZCert := ⟨1, [⟨7, [[1, 0, 1], [4, 0, 1]], [[([0, 4], [1])], [([0, 1], [2])]]⟩], 3, [[302, 0, 1], [25, 0, 1]]⟩
#guard checkIrrZ m_q35 c_q35

def m_nest : PQ := ofList [(-1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_nest : ZCert := ⟨1, [⟨3, [[2, 0, 1, 0, 1]], [[([0, 1, 0, 1], [2])]]⟩], 0, []⟩
#guard checkIrrZ m_nest c_nest

def m_z3c2 : PQ := ofList [(9 : ℚ), (9 : ℚ), (0 : ℚ), (3 : ℚ), (6 : ℚ), (3 : ℚ), (1 : ℚ)]
def c_z3c2 : ZCert := ⟨1, [⟨5, [[2, 0, 1], [1, 4, 1], [2, 4, 1]], [[([0, 4], [3])], [([3, 4], [3])], [([2, 1], [2])]]⟩, ⟨7, [[4, 5, 1, 1], [4, 6, 2, 1]], [[([3, 4, 6], [3])], [([5, 1, 6], [3])]]⟩], 0, []⟩
#guard checkIrrZ m_z3c2 c_z3c2

def m_nest8 : PQ := ofList [(4 : ℚ), (0 : ℚ), (32 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_nest8 : ZCert := ⟨1, [⟨3, [[2, 1, 0, 0, 1], [2, 2, 0, 0, 1]], [[([0, 1, 0, 1], [2, 2, 2])], [([0, 1, 0, 1], [2, 1, 2])]]⟩], 6, [[2, 574, 0, 0, 1], [2, 155, 0, 0, 1]]⟩
#guard checkIrrZ m_nest8 c_nest8

def m_sd3 : PQ := ofList [(576 : ℚ), (0 : ℚ), (-960 : ℚ), (0 : ℚ), (352 : ℚ), (0 : ℚ), (-40 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_sd3 : ZCert := ⟨1, [⟨7, [[3, 1, 1], [6, 1, 1], [3, 6, 1], [6, 6, 1]], [[([2, 4], [1])], [([4, 1], [2])], [([5, 4], [1])], [([3, 1], [2])]]⟩], 5, [[9908, 7673, 1], [6887, 7673, 1], [9908, 9134, 1], [6887, 9134, 1]]⟩
#guard checkIrrZ m_sd3 c_sd3

def m_sd4 : PQ := ofList [(46225 : ℚ), (0 : ℚ), (-5596840 : ℚ), (0 : ℚ), (13950764 : ℚ), (0 : ℚ), (-7453176 : ℚ), (0 : ℚ), (1513334 : ℚ), (0 : ℚ), (-141912 : ℚ), (0 : ℚ), (6476 : ℚ), (0 : ℚ), (-136 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_sd4 : ZCert := ⟨1, [⟨11, [[2, 2, 1], [4, 2, 1], [5, 4, 1], [7, 4, 1], [5, 7, 1], [7, 7, 1], [2, 9, 1], [4, 9, 1]], [[([6, 6], [1])], [([2, 2], [4])], [([1, 6], [1])], [([4, 2], [4])], [([10, 6], [1])], [([7, 2], [4])], [([5, 6], [1])], [([9, 2], [4])]]⟩], 10, [[19434906603, 7575233756, 1], [3137478733, 7575233756, 1], [22799945866, 23485035776, 1], [6502517996, 23485035776, 1], [22799945866, 2452388825, 1], [6502517996, 2452388825, 1], [19434906603, 18362190845, 1], [3137478733, 18362190845, 1]]⟩
#guard checkIrrZ m_sd4 c_sd4

def m_half : PQ := ofList [(-1/2 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_half : ZCert := ⟨2, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩
#guard checkIrrZ m_half c_half

def m_cyc12 : PQ := ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_cyc12 : ZCert := ⟨1, [⟨5, [[4, 2, 1], [4, 3, 1]], [[([1, 1], [2])], [([4, 1], [2])]]⟩], 2, [[24, 7, 1], [24, 18, 1]]⟩
#guard checkIrrZ m_cyc12 c_cyc12

def m_red_g : PQ := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_red_g : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 3, [[2, 25, 1], [2, 2, 1]]⟩
#guard !checkIrrZ m_red_g c_red_g

def m_red_p : PQ := ofList [(6 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_red_p : ZCert := ⟨1, [⟨5, [[2, 0, 1], [3, 0, 1]], [[([0, 4], [3])], [([0, 1], [2])]]⟩], 3, [[122, 0, 1], [123, 0, 1]]⟩
#guard !checkIrrZ m_red_p c_red_p

def m_red_c : PQ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_red_c : ZCert := ⟨1, [⟨3, [[1, 0, 1], [2, 1, 1], [2, 2, 1]], [[([0, 2], [1])], [([1, 2], [1])], [([2, 2], [1])]]⟩], 3, [[1, 0, 1], [26, 22, 1], [26, 5, 1]]⟩
#guard !checkIrrZ m_red_c c_red_c

def m_red_q : PQ := ofList [(6 : ℚ), (0 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_red_q : ZCert := ⟨1, [⟨7, [[4, 0, 0, 1], [5, 0, 0, 1]], [[([0, 0, 5], [2])], [([0, 0, 6], [3])]]⟩, ⟨5, [[2, 1], [3, 1], [4, 2, 1], [4, 3, 1]], [[], [], [([1, 1], [2])], [([4, 1], [2])]]⟩], 2, [[46, 0, 0, 1], [47, 0, 0, 1]]⟩
#guard !checkIrrZ m_red_q c_red_q

end Risch.NumField.T33

/-! ## N1: forgeries and honest controls (rules 9, 9b) -/


namespace Risch.NumField.F33
open Risch.GC Risch.NumField

instance : Fact (1 < 3) := ⟨by decide⟩
instance : Fact (1 < 27) := ⟨by decide⟩

/- `z⁴ + 4 = (z² + 2z + 2)(z² − 2z + 2)` (Sophie Germain): reducible, but reducible mod every
prime into `2 + 2` as well, so only the recombination can tell it from `z⁴ + 1`. -/
def g4 : PQ := ofList [4, 0, 0, 0, 1]
def F3 : ModFac := ⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩

/- The honest-shaped certificate (precision `3³`): refused because `G_S` divides `f`. -/
#guard !checkIrrZ g4 ⟨1, [F3], 3, [[2, 25, 1], [2, 2, 1]]⟩

/- **F1, precision below the bound.** `k = 1`: the lifts are the mod-3 factors, whose symmetric
representatives `z² + z − 1`, `z² − z − 1` do not divide `f`. Every other check passes; only the
Mignotte bound (`N² = 9 ≤ 4·2²·17`) refuses. -/
def F1 : ZCert := ⟨1, [F3], 1, [[2, 1, 1], [2, 2, 1]]⟩
#guard !checkIrrZ g4 F1
-- the exhaustion alone would have passed it:
#guard (remMonic [4, 0, 0, 0, 1] (candidate 3 ([[2, 1, 1], [2, 2, 1]].map (polyZ 3)) [0])).any (· != 0)
#guard (remMonic [4, 0, 0, 0, 1] (candidate 3 ([[2, 1, 1], [2, 2, 1]].map (polyZ 3)) [1])).any (· != 0)

/- **F2, lifts that do not reduce to the certified factors.** `[1, f]`: monic, product `f`, and
the degrees `0, 4` are not allowed, so the exhaustion is vacuous. Refused by `lᵢ ≡ ḡᵢ mod p`. -/
def F2 : ZCert := ⟨1, [F3], 5, [[1], [4, 0, 0, 0, 1]]⟩
#guard !checkIrrZ g4 F2

/- **F3, a repeated factor mod `p` (non-squarefree reduction).** `m = z(z − 3)`, `p = 3`:
`f ≡ z·z`. The lifts `z − 9`, `z − 21` multiply to `f mod 27`, reduce to `z`, and neither
symmetric representative (`z − 9`, `z + 6`) divides `f`; the bound holds (`27² > 4·10`). Only
`allDistinct` refuses: Hensel uniqueness fails for repeated factors. -/
def zz3 : PQ := ofList [0, -3, 1]
def F3c : ZCert := ⟨1, [⟨3, [[0, 1], [0, 1]], [[], []]⟩], 3, [[-9, 1], [-21, 1]]⟩
#guard !checkIrrZ zz3 F3c
#guard (remMonic [0, -3, 1] (candidate 27 ([[-9, 1], [-21, 1]].map (polyZ 27)) [0])).any (· != 0)
#guard (remMonic [0, -3, 1] (candidate 27 ([[-9, 1], [-21, 1]].map (polyZ 27)) [1])).any (· != 0)

/- **F4, a reducible factor claimed irreducible mod `p`.** `f = z⁴ + 4 ≡ z⁴ + 1 mod 3` is claimed
irreducible (pattern `[4]`, allowed degrees `∅`). Rabin's witnesses cannot exist; every Bézout pair
in a small search fails. -/
#guard (List.range 3).all fun a => (List.range 3).all fun b => (List.range 3).all fun c =>
  !checkIrrZ g4 ⟨1, [⟨3, [[1, 0, 0, 0, 1]], [[([a, b], [c])]]⟩], 0, []⟩
-- and with no witness at all
#guard !checkIrrZ g4 ⟨1, [⟨3, [[1, 0, 0, 0, 1]], [[]]⟩], 0, []⟩

/- **F5, `p` not prime** (`9`, `1`, `0`), with otherwise matching data. -/
#guard !checkIrrZ g4 ⟨1, [⟨9, [[1, 0, 0, 0, 4]], [[]]⟩], 0, []⟩
#guard !checkIrrZ g4 ⟨1, [⟨1, [[4, 0, 0, 0, 1]], [[]]⟩], 0, []⟩
#guard !checkIrrZ g4 ⟨1, [⟨0, [[4, 0, 0, 0, 1]], [[]]⟩], 0, []⟩

/- **F6, zero scale factor.** `D = 0` turns `m = z² − 1/4` into `f = z²`. -/
#guard !checkIrrZ (ofList [-1/4, 0, 1]) ⟨0, [⟨3, [[0, 1], [0, 1]], [[], []]⟩], 0, []⟩
/- A non-integral scaling is refused (`D = 1` for `z² − 1/2`). -/
#guard !checkIrrZ (ofList [-1/2, 0, 1]) ⟨1, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩

/- **F7, no prime at all**, and **precision zero** (`N = 1`). -/
#guard !checkIrrZ g4 ⟨1, [], 0, []⟩
#guard !checkIrrZ g4 ⟨1, [F3], 0, [[2, 1, 1], [2, 2, 1]]⟩

/- **F8, a factorization of a different polynomial** (the mod-3 factors of `z⁴ + 1` are the same
as those of `z⁴ + 4`; so use `p = 5`, where `z⁴ + 1` is `2 + 2` and `z⁴ + 4` splits into linears):
the pattern `[2, 2]` of `z⁴ + 1` mod 5 does not multiply to `z⁴ + 4`. -/
#guard !checkIrrZ g4 ⟨1, [⟨5, [[2, 0, 1], [3, 0, 1]], [[([0, 1], [0])], [([0, 1], [0])]]⟩], 0, []⟩

/- **F9, a non-monic "factor" and a trailing-zero encoding.** The trailing `3 ≡ 0` makes
`[2, 1, 1, 3]` the quadratic `z² + z + 2` mod 3 (harmless: same polynomial), but `[2, 1, 2]`
(leading 2) is refused. -/
#guard checkIrrZ (ofList [1, 0, 0, 0, 1])
  ⟨1, [⟨3, [[2, 1, 1, 3], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1])
  ⟨1, [⟨3, [[2, 1, 2], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩

/- **F10, a lift list of the wrong length**, and swapped lifts. -/
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [F3], 2, [[8, 4, 1]]⟩
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [F3], 2, [[8, 5, 1], [8, 4, 1]]⟩

/- **F11, a non-monic `m`** (the same field as `z⁴ + 1`, scaled by 2) is refused, not normalized. -/
#guard !checkIrrZ (ofList [2, 0, 0, 0, 2])
  ⟨1, [F3], 2, [[8, 4, 1], [8, 5, 1]]⟩


/- **F12, lifts that are not a factorization of `f`** (mutant P1). The mod-3 factors themselves,
shifted by `3z` in the second, read at precision `3⁵`: monic, reduce correctly, bound holds, and
neither `z² + z + 2` nor `z² + 5z + 2` divides `f` (the unshifted `z² + 2z + 2` would: it is a true
factor). Only `Π lᵢ = f mod N` refuses. -/
#guard !checkIrrZ g4 ⟨1, [F3], 5, [[2, 1, 1], [2, 5, 1]]⟩

/- **F13, a genuine Rabin certificate for another polynomial** (mutant P2). `z⁴ + z + 2` is
irreducible mod 3 with a valid witness, so the pattern `[4]` would make `allowed = ∅`. Only
`Π ḡⱼ = f mod p` refuses. -/
#guard !checkIrrZ g4 ⟨1, [⟨3, [[2, 1, 0, 0, 1]], [[([0, 1, 0, 1], [2, 2, 2])]]⟩], 0, []⟩
-- control: the same pattern certifies `z⁴ + z + 2` itself
#guard checkIrrZ (ofList [2, 1, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 0, 0, 1]], [[([0, 1, 0, 1], [2, 2, 2])]]⟩], 0, []⟩

/- **F14, numerators read as an integral scaling** (mutant S2). `m = (z − 1/2)(z − 1) =
z² − (3/2)z + 1/2` is reducible; with `D = 1` its numerators give `z² − 3z + 1`, irreducible
mod 3. Only the integrality of `mᵢ·D^(n−i)` refuses. -/
#guard !checkIrrZ (ofList [1/2, -3/2, 1]) ⟨1, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩
-- control: the same certificate is valid for `z² − 3z + 1` (the witness `2z·z + (z² + 1) = 1`)
#guard checkIrrZ (ofList [1, -3, 1]) ⟨1, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩
-- control: `D = 2` gives `f = z² − 3z + 2 = (z − 1)(z − 2)`, which no certificate passes
#guard !checkIrrZ (ofList [1/2, -3/2, 1]) ⟨2, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩

/- **F15, unit-twisted lifts** (mutant L1). Mod `27`, `A = (1 + 3z)(z² + 2z + 2)` and
`B = (1 − 3z + 9z²)(z² − 2z + 2)` multiply to `f` (`(1 + 3z)` is a unit), reduce to the mod-3
factors, but have degrees 3 and 4, so no subset has an allowed degree and the exhaustion is
vacuous. Only "lifts are monic" refuses. -/
#guard !checkIrrZ g4 ⟨1, [F3], 3, [[2, 19, 25, 6, 9], [2, 8, 7, 3]]⟩

/-! ## Honest controls (rule 9: the checks above do not reject honest data) -/

/- `z⁴ + 1` with its honest certificate, and with a larger precision. -/
#guard checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [F3], 2, [[8, 4, 1], [8, 5, 1]]⟩
#guard checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [F3], 4, [[80, 22, 1], [80, 59, 1]]⟩
/- degree 1 needs nothing -/
#guard checkIrrZ (ofList [7/3, 1]) default

end Risch.NumField.F33

/-! ## N1: degenerate settings (checklist item 2, machine-checked) -/

namespace Risch.NumField.D33
open Risch.GC Risch.NumField

-- zero and constant `m`: refused (not monic of degree ≥ 1); a linear `m` is accepted without data
#guard !checkIrrZ 0 default
#guard !checkIrrZ (ofList [1]) default
#guard !checkIrrZ (ofList [5]) default
#guard checkIrrZ (ofList [-3, 1]) default
#guard checkIrrZ (ofList [1/7, 1]) default
-- repeated factors: `(z − 1)²` and `z²` are refused for every small certificate shape
#guard (List.range 6).all fun k =>
  !checkIrrZ (ofList [1, -2, 1]) ⟨1, [⟨3, [[2, 1], [2, 1]], [[], []]⟩], k, [[2, 1], [2, 1]]⟩
#guard !checkIrrZ (ofList [0, 0, 1]) ⟨1, [⟨5, [[0, 1], [0, 1]], [[], []]⟩], 3, [[0, 1], [0, 1]]⟩
-- degenerate witnesses: empty factor list (product 1 ≠ f), zero factor, zero lifts, empty Rabin
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [⟨3, [], []⟩], 0, []⟩
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [⟨3, [[0]], [[]]⟩], 0, []⟩
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[0], [0]]⟩
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[], []]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
-- a constant "factor" `1` padding a pattern (degree 0 is refused: `1 ≤ natDegree`)
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1])
  ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1], [1]], [[([1, 2], [1])], [([2, 2], [1])], []]⟩], 2, [[8, 4, 1], [8, 5, 1], [1]]⟩
-- any D ≥ 1 making f integral is a witness: z² − 1/2 with D = 6 (f = z² − 18, irreducible mod 5)
#guard checkIrrZ (ofList [-1/2, 0, 1]) ⟨6, [⟨5, [[2, 0, 1]], [[([0, 4], [3])]]⟩], 0, []⟩
-- the prime 2 (char 2 residue field) works when f mod 2 is squarefree: z² + z + 1
#guard checkIrrZ (ofList [1, 1, 1]) ⟨1, [⟨2, [[1, 1, 1]], [[([1], [0])]]⟩], 0, []⟩
-- p dividing the discriminant (f mod 3 = (z + 2)² for z² + z + 1): refused by distinctness
#guard !checkIrrZ (ofList [1, 1, 1]) ⟨1, [⟨3, [[2, 1], [2, 1]], [[], []]⟩], 2, [[2, 1], [2, 1]]⟩

end Risch.NumField.D33

/-! ## v2 (review H-1): the Rabin-witness count. `z⁴ + 4 ≡ z⁴ + 1 mod 3` claimed irreducible with
NO Rabin witness list: `zip` with `[]` is empty, so `rabinCheck` never runs. Only
`gs.length == c.rabin.length` refuses it (mutant V1). The kernel form is in `TestsK.lean`. -/

namespace Risch.NumField.H33
open Risch.GC Risch.NumField
def V1forge : ZCert := ⟨1, [⟨3, [[1, 0, 0, 0, 1]], []⟩], 0, []⟩
#guard !checkIrrZ (ofList [4, 0, 0, 0, 1]) V1forge
-- and a short list for a two-factor pattern (one factor's Rabin test skipped)
#guard !checkIrrZ (ofList [1, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
end Risch.NumField.H33

/-! ## v2 (review M-2): B2's statement-level control. `g = (z − 1)⁴ + 1 = z⁴ − 4z³ + 6z² − 4z + 2`
is irreducible and divides `f = z(z + 1)(z² + z + 1)·g` (degree 8), with `‖f‖₂² = 18` and the
coefficient `6 > √18`. Without the binomial (B2's mutant: `4·1²·18 = 72 < N²`) the bound passes at
`N = 9`, where `g` is not recovered (`symRep 9 6 = −3`); with it, `4·C(4,2)²·18 = 2592 < N²` needs
`N ≥ 51`, where `6` is recovered. (Every such `f` found also has a recoverable small divisor, here
`z` and `z + 1`, which the exhaustion refuses: B2 is reached by no complete forgery; review M-2.) -/

namespace Risch.NumField.B33
open Risch.GC Risch.NumField CompPoly
def gB : List ℤ := [2, -4, 6, -4, 1]
def fB : List ℤ := [0, 2, 0, 2, 2, 1, 0, -2, 1]   -- z(z + 1)(z² + z + 1)(z⁴ − 4z³ + 6z² − 4z + 2)
#guard (remMonic fB gB).all (· == 0)                 -- g ∣ f
#guard (fB.map fun a => a.natAbs ^ 2).sum == 18
#guard 4 * 1 ^ 2 * 18 < 9 ^ 2                        -- B2's mutant bound passes at N = 9 …
#guard symRep 9 (6 : ZMod 9) == -3                    -- … where the coefficient 6 is not recovered
#guard !(4 * Nat.choose 4 2 ^ 2 * 18 < 12 ^ 2) && !(4 * Nat.choose 4 2 ^ 2 * 18 < 50 ^ 2)
#guard 4 * Nat.choose 4 2 ^ 2 * 18 < 51 ^ 2 && symRep 51 (6 : ZMod 51) == 6
end Risch.NumField.B33
```

### `TestsK.lean`

```lean
import TestsN1

/-! ## v2 (review M-4, H-1): negative kernel tests, stated `= false` (CLAUDE.md, on `main` since
2026-11-15). The four reducible corpus entries, the forgeries F1, F3, F12, F15 (the reviewer's
`K_*.lean`, verbatim), and H-1's V1 forgery. -/

namespace Risch.NumField.K33
open Risch.GC Risch.NumField Risch.NumField.T33

example : checkIrrZ m_red_g c_red_g = false := by decide +kernel
example : checkIrrZ m_red_p c_red_p = false := by decide +kernel
example : checkIrrZ m_red_c c_red_c = false := by decide +kernel
example : checkIrrZ m_red_q c_red_q = false := by decide +kernel
example : checkIrrZ (ofList [4, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 1, [[2, 1, 1], [2, 2, 1]]⟩ = false := by decide +kernel
example : checkIrrZ (ofList [0, -3, 1]) ⟨1, [⟨3, [[0, 1], [0, 1]], [[], []]⟩], 3, [[-9, 1], [-21, 1]]⟩ = false := by decide +kernel
example : checkIrrZ (ofList [4, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 5, [[2, 1, 1], [2, 5, 1]]⟩ = false := by decide +kernel
example : checkIrrZ (ofList [4, 0, 0, 0, 1]) ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 3, [[2, 19, 25, 6, 9], [2, 8, 7, 3]]⟩ = false := by decide +kernel
example : checkIrrZ (ofList [4, 0, 0, 0, 1]) ⟨1, [⟨3, [[1, 0, 0, 0, 1]], []⟩], 0, []⟩ = false := by decide +kernel

end Risch.NumField.K33
```

### `TestsN2.lean`

```lean
import Draft

/-! ## N2: sanity tests for the field type (CLAUDE.md "Definitions need human sign-off") -/

namespace Risch.NumField.T33N2
open Risch.GC Risch.NumField CompPoly

def m2 : PQ := ofList [-2, 0, 1]
def m8 : PQ := ofList [1, 0, 0, 0, 1]
def m1 : PQ := ofList [-1, 0, 1]          -- reducible: (z − 1)(z + 1)
def mn : PQ := ofList [4, 0, 32, 0, 4, 0, 0, 0, 1]  -- √(1 + √2) + i, degree 8
abbrev P2 := nfParams m2 (by decide +kernel)
abbrev P8 := nfParams m8 (by decide +kernel)
abbrev P1 := nfParams m1 (by decide +kernel)
abbrev Pn := nfParams mn (by decide +kernel)

-- `z² = 2`, and `z` is neither 0, 1 nor rational
#guard (NF.gen : NF P2) * NF.gen == 2
#guard (NF.gen : NF P2) != 0 && (NF.gen : NF P2) != 1
#guard (List.range 5).all fun k => (NF.gen : NF P2) != (k : NF P2)
#guard (NF.gen : NF P2).coord ⟨1, by decide +kernel⟩ == 1 && (NF.gen : NF P2).coord ⟨0, by decide +kernel⟩ == 0
-- the computed inverse: (1 + √2)⁻¹ = √2 − 1, and 0⁻¹ = 0
#guard NF.inv (1 + NF.gen : NF P2) == NF.gen - 1
#guard NF.inv (0 : NF P2) == 0
-- ζ₈: ζ⁴ = −1, ζ⁻¹ = −ζ³, (ζ + ζ⁷)² = 2
#guard (NF.gen : NF P8) ^ 4 == -1
#guard NF.inv (NF.gen : NF P8) == -(NF.gen ^ 3)
#guard ((NF.gen : NF P8) + NF.gen ^ 7) ^ 2 == 2
#guard checkInv (NF.gen : NF P8) (-(NF.gen ^ 3)) && !checkInv (NF.gen : NF P8) NF.gen
-- honest: 1⁻¹ = 1 and (−1)⁻¹ = −1; forged: an additive "inverse" (x + y = 1) and y = x
#guard checkInv (1 : NF P8) 1 && checkInv (-1 : NF P8) (-1)
#guard !checkInv (NF.gen : NF P8) (1 - NF.gen) && !checkInv (NF.gen : NF P8) 0
-- degree 8: a non-trivial element and its inverse
#guard let a : NF Pn := NF.gen ^ 3 + 2 * NF.gen - 1; a * NF.inv a == 1
#guard let a : NF Pn := NF.gen ^ 7 - 3 * NF.gen ^ 2 + 5; a * NF.inv a == 1
-- reducible modulus: a zero divisor has no inverse (inv returns 0), so `Field` needs the `Fact`
#guard ((NF.gen : NF P1) - 1) * (NF.gen + 1) == 0
#guard NF.inv ((NF.gen : NF P1) - 1) == 0
#guard NF.inv ((NF.gen : NF P1) + 2) * (NF.gen + 2) == 1

-- the `Field` instance from a certificate (S2a), and its `⁻¹` = `NF.inv`
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
#guard checkIrrZ m8 c8
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)
#guard (NF.gen : NF P8)⁻¹ == -(NF.gen ^ 3)
#guard ((NF.gen : NF P8) + 1) / (NF.gen + 1) == 1
#guard ConstCoords.dim (NF P8) == 4
#guard ConstCoords.coords (NF.gen : NF P8) ⟨1, by decide +kernel⟩ == 1

end Risch.NumField.T33N2

/-! ## v2 (review L-3, M-3, L-1): leak tests, the gcd-free rational cast, S2b without `Fact` -/

namespace Risch.NumField.T33N2v2
open Risch.GC Risch.NumField CompPoly CompPoly.Extension

def m8 : PQ := ofList [1, 0, 0, 0, 1]
def m2 : PQ := ofList [-2, 0, 1]
def m1 : PQ := ofList [-1, 0, 1]
def mn : PQ := ofList [4, 0, 32, 0, 4, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
abbrev P2 := nfParams m2 (by decide +kernel)
abbrev P1 := nfParams m1 (by decide +kernel)
abbrev Pn := nfParams mn (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
def c2 : ZCert := ⟨1, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 _ c2 (by decide +kernel)

-- the leak's demonstration on `Ext` itself (q = 0: Fermat gives x⁻¹ = x⁰ = 1)
#guard ((Ext.gen : Ext P8)⁻¹ == 1) && ((2 : Ext P2)⁻¹ == 1)
example : ((Ext.gen : Ext P8) * (Ext.gen : Ext P8)⁻¹ == 1) = false := by decide +kernel
-- every `⁻¹` and `/` on `NF` is `NF.inv` (L-3), through the field's paths too
example (x : NF P8) : x⁻¹ = NF.inv x := inv_eq_NFinv x
example (x : NF P8) : (Field.toDivisionRing (K := NF P8)).toInv.inv x = NF.inv x := rfl
example (x y : NF P8) : x / y = x * NF.inv y := rfl
-- leak tests (each fails under `Ext`'s inverse)
#guard (NF.gen : NF P8) * (NF.gen : NF P8)⁻¹ == 1 && (NF.gen : NF P8)⁻¹ != 1
#guard (2 : NF P2) * (2 : NF P2)⁻¹ == 1 && (2 : NF P2)⁻¹ != 1
#guard ((1 + NF.gen : NF P2))⁻¹ * (1 + NF.gen) == 1
#guard ((3 : NF P2) - NF.gen)⁻¹ * (3 - NF.gen) == 1
#guard (NF.gen : NF P2) ^ (-1 : ℤ) * NF.gen == 1
#guard ((1 : NF P2) / 2) * 2 == 1
example : ((2 : NF P2) * (2 : NF P2)⁻¹ == 1) = true := by decide +kernel
example : ((NF.gen : NF P8) * (NF.gen : NF P8)⁻¹ == 1) = true := by decide +kernel
-- the rational cast and action are coordinatewise (M-3): no `NF.inv` in their unfolding
example (q : ℚ) : (q : NF P8) = NF.ofRat q := rfl
example (q : ℚ) (x : NF P8) : q • x = NF.qsmul q x := rfl
#guard (((1/3 : ℚ) : NF P2)) * 3 == 1
#guard ((2/3 : ℚ) • (NF.gen : NF P2)) * 3 == 2 * NF.gen
example : ((((1/3 : ℚ) : NF P8)) * 3 == 1) = true := by decide +kernel
-- S2b without `Fact` (L-1): on the reducible z² − 1, `z + 2` is a unit and its checked inverse is `⁻¹`
#guard checkInv ((NF.gen : NF P1) + 2) (NF.inv ((NF.gen : NF P1) + 2))
example : NF.inv ((NF.gen : NF P1) + 2) = ((NF.gen : NF P1) + 2)⁻¹ :=
  eq_inv_of_checkInv (by decide +kernel)

end Risch.NumField.T33N2v2
```

### `TestsN3.lean`

```lean
import Draft

/-! ## N3: the path test (checklist item 5): the place of x⁴ + y⁴ = 1 at infinity

`C_quart` (as on `main`, `Test/GCChecks.lean`); its curve at infinity is `w⁴ + 1 − t⁴` (G1-E5).
Over `t = 0` there is one place, `e = 1`, residue field `ℚ(ζ₈) = ℚ[z]/(z⁴ + 1)`: ADR 0029's
"Reach" gap (T8). The witness is generated by `py/quart_inf.py` (ADR 0025's producer, with the
`ZCert` from `py/zcert.py`); `μIrr` is a dummy Rabin certificate (none exists). -/

namespace Risch.GC.T33N3
open Risch.GC Risch.GC.Draft33 CompPoly

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩
/-- the power basis of the curve at infinity (`w⁴ + 1 − t⁴` is smooth over `t = 0`) -/
def Bi_quart : OrderBasis := ⟨[[ofList [1], 0, 0, 0], [0, ofList [1], 0, 0], [0, 0, ofList [1], 0],
  [0, 0, 0, ofList [1]]], [ofList [1], ofList [1], ofList [1], ofList [1]]⟩

def PW_quartInf : Draft33.PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)]], M := 9, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_quart : Draft33.FibreW := ⟨pX, [PW_quartInf], []⟩

#guard C_quart.atInf.low == [ofList [1, 0, 0, 0, -1], 0, 0, 0]
-- the path test: the fibre at infinity passes the amended check (one place, e·f = 1·4 = n)
#guard Draft33.checkFibre C_quart.atInf Bi_quart FWi_quart
#guard Draft33.checkPlace C_quart.atInf Bi_quart pX PW_quartInf
-- control: main's check refuses it (the T8 gap, reproduced): no Rabin certificate for z⁴ + 1
#guard !Risch.GC.checkFibre C_quart.atInf Bi_quart ⟨pX, [PW_quartInf.base], []⟩
#guard !Draft33.checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := none }], []⟩
-- forgeries on the new field: a genuine certificate for another polynomial (z⁴ + z + 2), the
-- default (empty) certificate, and the honest-shaped certificate offered for a reducible μ
#guard !Draft33.checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := some ⟨1, [⟨3, [[2, 1, 0, 0, 1]], [[([0, 1, 0, 1], [2, 2, 2])]]⟩], 0, []⟩ }], []⟩
-- (a degenerate-setting test, item 2, not a forgery: the empty certificate is refused for every input)
#guard !Draft33.checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := some default }], []⟩
#guard !Draft33.checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μ := ofList [4, 0, 0, 0, 1], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 3, [[2, 25, 1], [2, 2, 1]]⟩ }], []⟩
-- the πZ field: π = t is linear (degree 1 passes both checks); a ZCert for π is accepted too
#guard Draft33.checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with πZ := some default }], []⟩

/-! ## Reach (checklist item 9): ADR 0025's two gap fibres, through the amended `checkFibre`

ADR 0025 ("The irreducibility certificate's reach", v2 review M-2): `y⁴ + xy + 1` over `x = 0` (one
place, residue field `ℚ(ζ₈)`) and `y⁴ − 16y² + 4 + xy` over `x = 0` (`ℚ(√3, √5)`; no Rabin prime
below 3000). Witnesses from `py/gap_fibres.py`. -/

def C_v4a : Curve := ⟨4, [ofList [1], ofList [0, 1], 0, 0]⟩
def C_v4b : Curve := ⟨4, [ofList [4], ofList [0, 1], ofList [-16], 0]⟩

def PW_v4a : Draft33.PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1/4 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/32 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-7/2048 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1/512 : ℚ)]], M := 6, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-39/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def PW_v4b : Draft33.PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(4 : ℚ), (0 : ℚ), (-16 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1/30 : ℚ), (0 : ℚ), (-1/240 : ℚ)], ofList [(0 : ℚ), (1/450 : ℚ), (0 : ℚ), (-17/115200 : ℚ)], ofList [(1/108000 : ℚ), (0 : ℚ), (-1/864000 : ℚ)], ofList [(0 : ℚ), (-1531/1327104000 : ℚ), (0 : ℚ), (23/331776000 : ℚ)], ofList [(97/12441600000 : ℚ), (0 : ℚ), (-97/99532800000 : ℚ)]], M := 6, z0 := ofList [(0 : ℚ), (60287/15925248000000 : ℚ), (0 : ℚ), (-62269/254803968000000 : ℚ)], dinv := ofList [(0 : ℚ), (-31/240 : ℚ), (0 : ℚ), (1/120 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨7, [[1, 0, 1], [4, 0, 1]], [[([0, 4], [1])], [([0, 1], [2])]]⟩], 3, [[302, 0, 1], [25, 0, 1]]⟩ }


#guard Draft33.checkFibre C_v4a Bi_quart ⟨pX, [PW_v4a], []⟩
#guard Draft33.checkFibre C_v4b Bi_quart ⟨pX, [PW_v4b], []⟩
-- main refuses both (the reach gap)
#guard !Risch.GC.checkFibre C_v4a Bi_quart ⟨pX, [PW_v4a.base], []⟩
#guard !Risch.GC.checkFibre C_v4b Bi_quart ⟨pX, [PW_v4b.base], []⟩

/-! ## Reach: the Picard curve y³ = x⁴ + 1 over π = x⁴ + 1 (ADR 0032 draft v1 records it refused:
`x⁴ + 1` has no single-prime certificate). One place, `e = 3`, residue field `ℚ(ζ₈)`; `πZ` and `μZ`
certify `x⁴ + 1` and `z⁴ + 1`. `C_pic`, `B_pic` copied from `Test/Adr29Checks.lean`; the witness from
`py/pic_fibre.py`. -/

def C_pic' : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def B_pic' : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def PW_picPi : Draft33.PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ)], M := 15, z0 := ofList [(1/18432 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

#guard Draft33.checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [PW_picPi], []⟩
-- main refuses it; and without πZ (μZ alone) the amended check refuses too
#guard !Risch.GC.checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [PW_picPi.base], []⟩
#guard !Draft33.checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [{ PW_picPi with πZ := none }], []⟩

end Risch.GC.T33N3
```

### `TestsNV.lean`

```lean
import Draft
import Risch.Rational.Derivation

/-! ## Non-vacuity of the meanings that quantify over realizations (lead, 2026-11-15)

* S2c ("every embedding `σ : NF P →+* ℂ` sends `z` to a root") and S2d quantify over embeddings:
  S2e says there are exactly `d ≥ 2` of them, so neither is vacuous. Instance: `ℚ(ζ₈)`, 4 embeddings.
* S2f ("in every differential field `L` of characteristic 0, `φ(a)′ = 0`") quantifies over `L`
  and `φ`: below, `L = (NF P8)(X)` with `X′ = 1` (the project's scoped `RatFunc` derivation over
  the zero derivation on `NF P8`, a test-local instance), where the derivation is not zero.
* N3's new acceptance is non-vacuous: `TestsN3.lean`'s path test (a fibre `main` refuses). -/

namespace Risch.NumField.TNV
open Risch.GC Risch.NumField CompPoly
open scoped Differential Risch

def m8 : PQ := ofList [1, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)

/-- S2c/S2d are not vacuous: `NF P8` has 4 embeddings into `ℂ`. -/
example : Nat.card (NF P8 →+* ℂ) = 4 := by
  rw [card_emb]; decide +kernel
example : Nonempty (NF P8 →+* ℂ) := by
  have h : Nat.card (NF P8 →+* ℂ) = 4 := by rw [card_emb]; decide +kernel
  exact Nat.card_pos_iff.mp (by omega) |>.1

/-! v2 (review L-4): one explicit embedding `z ↦ (1 + i)/√2`, independent of S2e. -/

section emb
open Polynomial CompPoly.Extension

lemma d8 : P8.d = 4 := by decide +kernel
lemma lc8 : P8.lowerCoeffNat 0 = 1 ∧ P8.lowerCoeffNat 1 = 0 ∧ P8.lowerCoeffNat 2 = 0 ∧
    P8.lowerCoeffNat 3 = 0 := by decide +kernel
lemma poly8 : P8.poly = X ^ 4 + 1 := by
  rw [ExtensionParams.poly]
  have h : ∀ i : Fin P8.d, P8.lowerCoeff i = P8.lowerCoeffNat i := fun i => by
    simp [ExtensionParams.lowerCoeffNat, ExtensionParams.lowerCoeff, i.2]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P8.lowerCoeffNat i) * X ^ i), d8]
  simp [Finset.sum_range_succ, lc8.1, lc8.2.1, lc8.2.2.1, lc8.2.2.2]
noncomputable def ζ8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
lemma ζ8_sq : ζ8 ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  rw [ζ8, div_pow, h2]; ring_nf; rw [Complex.I_sq]; ring
lemma ζ8_root : (P8.poly).eval₂ (algebraMap ℚ ℂ) ζ8 = 0 := by
  rw [poly8]; simp [eval₂_add, eval₂_X_pow]
  rw [show ζ8 ^ 4 = (ζ8 ^ 2) ^ 2 by ring, ζ8_sq, Complex.I_sq]; ring
/-- An explicit embedding `NF P8 →+* ℂ`, `z ↦ (1 + i)/√2` (independent of S2e). -/
noncomputable def σ8 : NF P8 →+* ℂ :=
  (AdjoinRoot.lift (algebraMap ℚ ℂ) ζ8 ζ8_root).comp (NF.equivAdjoinRoot P8).toRingHom
/-- v2 (review L-4): an embedding constructed directly, not derived from S2e. -/
example : Nonempty (NF P8 →+* ℂ) := ⟨σ8⟩

end emb

/-- S2f is not vacuous: a differential field over `NF P8` whose derivation is not zero. -/
local instance : Differential (NF P8) := ⟨0⟩
local instance : Fact (∀ c : NF P8, c′ = 0) := ⟨fun _ => rfl⟩

example : (RatFunc.X : RatFunc (NF P8))′ = 1 := Risch.deriv_X
example : (RatFunc.X : RatFunc (NF P8))′ ≠ 0 := by rw [Risch.deriv_X]; exact one_ne_zero
example : (algebraMap (NF P8) (RatFunc (NF P8)) NF.gen)′ = 0 :=
  deriv_algebraMap_eq_zero (algebraMap (NF P8) (RatFunc (NF P8))) NF.gen

end Risch.NumField.TNV
```

### `TestsN3a.lean`, `TestsN3b.lean` (generated)

`python3 -I py/conserv.py Test/GCChecks.lean TestsN3a.lean` and the same for
`Test/Adr29Checks.lean` → `TestsN3b.lean`: each copies the test file verbatim (its imports
replaced by `import Draft` and `import Risch.GC.Div.G4c`), then appends one equality guard per
`checkPlace`/`checkFibre` occurrence in its guards. The generator and the appended guards:

```python
"""ADR 0033 (test generator, v2 after review M-1): conservativity guards. Copies a GC test file verbatim
(imports replaced) and appends, for EVERY `checkPlace`/`checkFibre` occurrence in its `#guard`s
(arguments parsed as balanced terms: identifiers, `(…)`, `{ … with … }`, `⟨…⟩`, `[…]`), a guard that
the amended Draft33 check on `ofBase` equals main's. Occurrences whose arguments mention a variable
bound inside the guard (`fun`, `let`, `∀`) are listed as skipped, with the guard text."""
import os, re, sys
H = os.path.expanduser('~'); W = H + '/scratch/wt-numfield-adr/'
src, dst = sys.argv[1], sys.argv[2]
s = open(W + src).read()
s = re.sub(r"^import .*\n", "", s, flags=re.M)
OPEN, CLOSE = "({⟨[", ")}⟩]"
def term(t, i):
    while i < len(t) and t[i] in " \n": i += 1
    j = i
    if j < len(t) and t[j] in OPEN:
        depth = 0
        while j < len(t):
            if t[j] in OPEN: depth += 1
            elif t[j] in CLOSE:
                depth -= 1
                if depth == 0: return t[i:j + 1], j + 1
            j += 1
        return None, j
    m = re.match(r"[A-Za-z_][\w.'₀-₉]*", t[j:])
    return (m.group(0), j + m.end()) if m else (None, j)
# guards: a `#guard` line plus its indented continuation lines
guards, cur = [], None
for L in s.split("\n"):
    if L.startswith("#guard"):
        if cur: guards.append(cur)
        cur = L
    elif cur is not None and L.startswith((" ", "\t")) and L.strip():
        cur += "\n" + L
    else:
        if cur: guards.append(cur); cur = None
if cur: guards.append(cur)
extra, skipped = [], []
for g in guards:
    bound = set(re.findall(r"(?:fun|let|∀)\s+\(?([A-Za-z_]\w*)", g))
    for m in re.finditer(r"(?<![\w.])check(Place|Fibre) ", g):
        k = 4 if m.group(1) == "Place" else 3
        i, args = m.end() - 1, []
        for _ in range(k):
            a, i = term(g, i)
            if a is None: break
            args.append(a)
        if len(args) < k: skipped.append(("unparsed", g)); continue
        names = set(re.findall(r"[A-Za-z_]\w*", " ".join(args)))
        pre = "#guard "
        if names & bound:
            q = re.match(r"#guard (\S+)\.all fun (\w+) =>", g)
            if not (q and names & bound == {q.group(2)}):
                skipped.append(("bound variable", g)); continue
            pre = f"#guard {q.group(1)}.all fun {q.group(2)} => "   # the same quantifier as the source guard
        a = [x.replace("\n", " ") for x in args]
        if k == 4:
            e = f"{pre}Draft33.checkPlace {a[0]} {a[1]} {a[2]} (Draft33.PlaceW.ofBase ({a[3]})) == checkPlace {a[0]} {a[1]} {a[2]} ({a[3]})"
        else:
            e = f"{pre}Draft33.checkFibre {a[0]} {a[1]} (Draft33.FibreW.ofBase ({a[2]})) == checkFibre {a[0]} {a[1]} ({a[2]})"
        if e not in extra: extra.append(e)
head = ["import Draft", "import Risch.GC.Div.G4c", "",
        f"/-! ## N3 conservativity (S3b, S3d): `{src}` verbatim, then {len(extra)} equality guards, one per",
        f"distinct `checkPlace`/`checkFibre` occurrence in its guards, honest and forged (guards over a grid keep their",
        f"quantifier; {len(skipped)} skipped). -/", "",
        "namespace Risch.GC.Draft33", "open Risch.GC",
        "def PlaceW.ofBase (w : Risch.GC.PlaceW) : PlaceW :=",
        "  { πIrr := w.πIrr, μ := w.μ, μIrr := w.μIrr, α := w.α, e := w.e, c := w.c, cinv := w.cinv,",
        "    ys := w.ys, M := w.M, z0 := w.z0, dinv := w.dinv, unif := w.unif, resgen := w.resgen }",
        "def FibreW.ofBase (fw : Risch.GC.FibreW) : FibreW := ⟨fw.π, fw.places.map PlaceW.ofBase, fw.sep⟩",
        "end Risch.GC.Draft33", ""]
tail = ["", "namespace Risch.GC", "open CompPoly", "-- ADR 0033 conservativity guards"] + extra + ["end Risch.GC"]
open(H + '/scratch/adr33/' + dst, 'w').write("\n".join(head) + s + "\n".join(tail) + "\n")
print(dst, len(extra), "guards;", len(skipped), "skipped")
for why, g in skipped: print("  skipped (" + why + "):", g.replace("\n", " ")[:150])
```

```lean
-- TestsN3a.lean
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase (PW_cusp0)) == checkPlace C_cusp B_cusp (ofList [0, 1]) (PW_cusp0)
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-1, 1]) (Draft33.PlaceW.ofBase (PW_cusp1p)) == checkPlace C_cusp B_cusp (ofList [-1, 1]) (PW_cusp1p)
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-1, 1]) (Draft33.PlaceW.ofBase (PW_cusp1m)) == checkPlace C_cusp B_cusp (ofList [-1, 1]) (PW_cusp1m)
#guard Draft33.checkPlace C_tri B_tri (ofList [0, 1]) (Draft33.PlaceW.ofBase (PW_tri0)) == checkPlace C_tri B_tri (ofList [0, 1]) (PW_tri0)
#guard Draft33.checkPlace C_tri B_tri (ofList [-2, 1]) (Draft33.PlaceW.ofBase (PW_tri2)) == checkPlace C_tri B_tri (ofList [-2, 1]) (PW_tri2)
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase (FW_cusp0)) == checkFibre C_cusp B_cusp (FW_cusp0)
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase (FW_cusp1)) == checkFibre C_cusp B_cusp (FW_cusp1)
#guard Draft33.checkFibre C_tri B_tri (Draft33.FibreW.ofBase (FW_tri0)) == checkFibre C_tri B_tri (FW_tri0)
#guard Draft33.checkFibre C_tri B_tri (Draft33.FibreW.ofBase (FW_tri2)) == checkFibre C_tri B_tri (FW_tri2)
#guard Draft33.checkFibre C_cuspInf B_cuspInf (Draft33.FibreW.ofBase (FW_cuspInf)) == checkFibre C_cuspInf B_cuspInf (FW_cuspInf)
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with e := 1 })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with e := 1 })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with e := 0 })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with e := 0 })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with c := 0, cinv := 0 })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with c := 0, cinv := 0 })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with ys := [] })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with ys := [] })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with M := 2 })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with M := 2 })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with z0 := 1 })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with z0 := 1 })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-2, 1]) (Draft33.PlaceW.ofBase (PW_cusp1p)) == checkPlace C_cusp B_cusp (ofList [-2, 1]) (PW_cusp1p)
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with unif := [ofList [0, 1], 0] })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with unif := [ofList [0, 1], 0] })
#guard Draft33.checkPlace C_tri B_tri (ofList [-2, 1]) (Draft33.PlaceW.ofBase ({ PW_tri2 with resgen := [0, 0, 0] })) == checkPlace C_tri B_tri (ofList [-2, 1]) ({ PW_tri2 with resgen := [0, 0, 0] })
#guard Draft33.checkPlace C_tri B_tri (ofList [-2, 1]) (Draft33.PlaceW.ofBase ({ PW_tri2 with μ := ofList [-8, 0, 0, 1] })) == checkPlace C_tri B_tri (ofList [-2, 1]) ({ PW_tri2 with μ := ofList [-8, 0, 0, 1] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with places := [PW_cusp1p], sep := [] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with places := [PW_cusp1p], sep := [] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with sep := [[ofList [-1, 1], 0]] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with sep := [[ofList [-1, 1], 0]] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with π := ofList [-1, 0, 1] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with π := ofList [-1, 0, 1] })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-4, 1]) (Draft33.PlaceW.ofBase (PW_forgeMu)) == checkPlace C_cusp B_cusp (ofList [-4, 1]) (PW_forgeMu)
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase (⟨ofList [-4, 1], [PW_forgeMu], []⟩)) == checkFibre C_cusp B_cusp (⟨ofList [-4, 1], [PW_forgeMu], []⟩)
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] })) == checkPlace C_cusp B_cusp (ofList [0, 1]) ({ PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] })
#guard Draft33.checkPlace C_tac B_eq2 (ofList [0, 1]) (Draft33.PlaceW.ofBase ({ πIrr := default, μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,     z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] })) == checkPlace C_tac B_eq2 (ofList [0, 1]) ({ πIrr := default, μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,     z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] })
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] })) == checkFibre C_cusp B_cusp ({ FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] })
#guard Draft33.checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) (Draft33.PlaceW.ofBase (PW_tri2)) == checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) (PW_tri2)
#guard Draft33.checkPlace C_tri B_tri (ofList [-30, 31, -10, 1]) (Draft33.PlaceW.ofBase (PW_tri2)) == checkPlace C_tri B_tri (ofList [-30, 31, -10, 1]) (PW_tri2)
#guard Draft33.checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) (Draft33.PlaceW.ofBase ({ PW_tri2 with πIrr := ⟨5, [([1], [0])]⟩ })) == checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) ({ PW_tri2 with πIrr := ⟨5, [([1], [0])]⟩ })
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-2, 0, 1]) (Draft33.PlaceW.ofBase (PW_cusp2)) == checkPlace C_cusp B_cusp (ofList [-2, 0, 1]) (PW_cusp2)
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase (⟨ofList [-2, 0, 1], [PW_cusp2], []⟩)) == checkFibre C_cusp B_cusp (⟨ofList [-2, 0, 1], [PW_cusp2], []⟩)
#guard Draft33.checkFibre C_cub B_cub (Draft33.FibreW.ofBase (⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp],   [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩)) == checkFibre C_cub B_cub (⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp],   [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩)
#guard Draft33.checkFibre C_cub B_cub (Draft33.FibreW.ofBase (⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubm],   [[1, 1, 0], [0, 1, 0], [0, 1, 0]]⟩)) == checkFibre C_cub B_cub (⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubm],   [[1, 1, 0], [0, 1, 0], [0, 1, 0]]⟩)
-- TestsN3b.lean
#guard Draft33.checkFibre C_cusp.atInf Bi_cusp (Draft33.FibreW.ofBase (FWt1_cusp)) == checkFibre C_cusp.atInf Bi_cusp (FWt1_cusp)
#guard Draft33.checkPlace C_six B_six pX (Draft33.PlaceW.ofBase (PW_six_s01)) == checkPlace C_six B_six pX (PW_six_s01)
#guard Draft33.checkPlace C_six.atInf Bi_six pX (Draft33.PlaceW.ofBase (PW_six_s01)) == checkPlace C_six.atInf Bi_six pX (PW_six_s01)
#guard Draft33.checkFibre C_pic.atInf Bi_pic (Draft33.FibreW.ofBase (FWi_pic5)) == checkFibre C_pic.atInf Bi_pic (FWi_pic5)
#guard Draft33.checkPlace C6 (powB 2) pX (Draft33.PlaceW.ofBase (PW6)) == checkPlace C6 (powB 2) pX (PW6)
#guard Draft33.checkPlace C6.atInf (powB 2) pX (Draft33.PlaceW.ofBase (PW6)) == checkPlace C6.atInf (powB 2) pX (PW6)
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase (FW_cusp0)) == checkFibre C_cusp B_cusp (FW_cusp0)
#guard Draft33.checkFibre C_cusp.atInf Bi_cusp (Draft33.FibreW.ofBase (FWi_cusp)) == checkFibre C_cusp.atInf Bi_cusp (FWi_cusp)
```

## Appendix C: the trial path test (`Test/Adr33TrialPath.lean` on `numfield-trial`, verbatim)

Data from `py/quart29.py` (a copy of ADR 0029's producer, extended); run on the trial branch
where `PlaceW` carries `μZ`.

```lean
import Risch

/-! ADR 0033 trial: G1 → G2 → G3 on x⁴ + y⁴ = 1 (ADR 0029's T8 curve), D = P∞ (degree 4, ℚ(ζ₈)), the canonical class: ℓ = g = 3. Data: py/quart29.py (ADR 0029's producer + a ZCert). -/
namespace Risch.GC
open CompPoly

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩

def B_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_quart : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_quart : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-256 : ℚ)], al' := ofList [(1/256 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_quart_qinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_quart : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_quart_qinf], []⟩

def S_quart : WSupp := ⟨[], FWi_quart⟩

def S_quart_nofib : WSupp := ⟨[], FWi_quart⟩

def M_q_Pinf : Mults := ⟨[], [(1 : ℤ)]⟩
def LC_q_Pinf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [], hexp := [], gexp := [], L := [], Linf := [] }

-- ell = 3  d = [1, 0, -1, -2]
def LCL_q_Pinf : LCert := { LC_q_Pinf with L := [], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
-- (copied from Test/Adr29Checks.lean)
def ellOf (lc : LCert) : ℕ := (lc.d.map fun dj => (dj + 1).toNat).sum

-- G1: the maximal orders (finite, and at infinity)
#guard checkMax C_quart B_quart MC_quart
-- G2: the fibre at infinity (one place, residue field ℚ(ζ₈), certified by the ZCert)
#guard checkFibre C_quart.atInf Bi_quart FWi_quart
#guard (FWi_quart.places.head!).μZ.isSome
-- G3: L(P∞) has dimension 3 = g
#guard checkL C_quart B_quart MC_quart Bi_quart MCi_quart S_quart_nofib M_q_Pinf LCL_q_Pinf
#guard ellOf LCL_q_Pinf == 3
-- control: without the ZCert the place is refused, so is L(P∞) (main's behaviour, T8)
#guard !checkFibre C_quart.atInf Bi_quart ⟨FWi_quart.π, FWi_quart.places.map ({ · with μZ := none }), FWi_quart.sep⟩
#guard !checkL C_quart B_quart MC_quart Bi_quart MCi_quart
  ⟨[], ⟨FWi_quart.π, FWi_quart.places.map ({ · with μZ := none }), FWi_quart.sep⟩⟩ M_q_Pinf LCL_q_Pinf
-- control: the claimed dimension cannot be raised (d₀ + 1, as the "extra" forgery of ADR 0029)
#guard !checkL C_quart B_quart MC_quart Bi_quart MCi_quart S_quart_nofib M_q_Pinf
  { LCL_q_Pinf with d := LCL_q_Pinf.d.set 0 (LCL_q_Pinf.d.getD 0 0 + 1) }
end Risch.GC
```

## Mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0033-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr33/mut/DraftM.lean`), whose
`Draft33` namespace carried amended copies of `main`'s checkers. Since the merge, those amended
checkers are `main`'s own.

- **Draft:** 24 modules, in dependency order. They are the three files that hold patterns
  (`Risch/NumField/Defs`, `FieldDefs`, `Risch/GC/Places/Defs`), plus everything downstream of them
  that the tests or `Irreducible` import.
  - `Irreducible` declares `irreducible_of_checkIrrZ`, which B2, V4 and V5 are `required` by.
  - The list runs through `GC/Places/*`, `GC/Div/Defs`, `Complete`, `Embed` and `Field`.
- **Pattern uniqueness:**
  - L2 and V3 also match `Risch/GC/Defs.lean`, which is upstream and not a draft file.
  - S3 also matches proofs in `Scale` and `Complete`, which rule 12 sorries.
- **Tests:** `Test/GCChecks.lean`, `Adr33Checks.lean`, `Adr33Field.lean` and `Adr33Path.lean`.
  - With the `Draft33.` prefix stripped, they hold 211 of the scratch tests' 257 distinct guards.
  - The other 46 are all adapter guards: they compare the `Draft33` checkers with `main`'s
    pre-merge ones through `PlaceW.ofBase`/`.base`. That comparison is moot now that the two are
    the same function.
  - **Narrowed imports:** `GCChecks` now imports `Risch.GC.Places.Defs`, and `Adr33Path` imports
    `Risch.NumField.Complete` and `Risch.GC.Div.Defs`. The other two already had narrow imports.
  - **Equivalence checks:** each narrowed file shows the same messages and the same constants (68
    and 24) with the same hashes.
  - **Negative controls:** `C_cusp`'s cubic changed in `GCChecks`, and `C_quart`'s constant in
    `Adr33Path`: each reports the two versions not equivalent.
- **H2** is adapted to the merged `checkPlace`: `w.base.G` is now `w.G`. The mutation, dropping
  `N ≤ w.M &&`, is the same, and it is still equivalent (ADR 0025's M32).
- **G7 is removed (lead, 2026-11-20).** It mutated the draft's adapter `PlaceW.base`, which does not
  exist in the library, where `checkPlace` reads `w.ys` directly.
- **Rule 12** sorries 236 library proofs in the executable phase. It keeps 3 equation-style proofs
  and lists them.
- **Result:** this run used main's harness, at nice 19, in 26 min. It matches the table recorded at
  sign-off on all 46 remaining mutants: 32 caught, 11 equivalent, 3 required, exit 0, with no
  unexplained survivors, timeouts, or stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0033-mutants.json --strict-listings
proofs sorried (rule 12): 236; kept: ['mapM_some_mem (equations)', 'exists_forall₂ (equations)', 'eq_of_mem_zip_self (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (33.6 s)
B1 drop Mignotte bound: 1 #guard failures, 1 other errors -> caught
B2 bound without binomial: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: the Mignotte bound C(deg g, i)·‖f‖₂ (mignotte_int, S1e) for a factor g with 2·deg g ≤ n: C(⌊n/2⌋, ⌊n/4⌋) bounds C(deg g, i). A factor coefficient above ‖f‖₂ does occur (review M-2: g = (z − 1)⁴ + 1 divides z(z + 1)(z² + z + 1)·g, coefficient 6 > √18; TestsN1.lean, B33), but every such f found also has a recoverable small divisor that the exhaustion refuses (the reviewer's searches: 1,410 candidates, 0 complete forgeries), so no test reaches B2. Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
D1 drop distinctness: 1 #guard failures, 1 other errors -> caught
R1 drop lift reduces to factor: 2 #guard failures, 0 other errors -> caught
P1 drop lifted product: 1 #guard failures, 1 other errors -> caught
P2 drop mod-p product: 4 #guard failures, 0 other errors -> caught
Q1 drop Rabin: 3 #guard failures, 0 other errors -> caught
S1 drop D >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: D = 0 gives f = zⁿ, and for n ≥ 2 no list of pairwise distinct irreducibles mod p multiplies to zⁿ (distinctness and the mod-p product refuse it); 0⁰ = 1 keeps f monic (spike, unchanged))
S2 drop integrality: 1 #guard failures, 0 other errors -> caught
S3 scaling exponent: 2 #guard failures, 0 other errors -> caught
L1 drop lifts monic: 1 #guard failures, 1 other errors -> caught
L2 drop mod-p monic: 0 #guard failures, 0 other errors -> survives (equivalent: Rabin's conditions are invariant under units, and the degree argument holds for any factorization into irreducibles; at the lifted prime, monic lifts reducing to the factors force them monic. Kept because rabinCheck_spec assumes monic (spike, unchanged))
L3 drop lift count: 0 #guard failures, 0 other errors -> survives (equivalent: with lᵢ ≡ ḡᵢ for the zipped pairs and Π lᵢ ≡ f ≡ Π ḡⱼ mod p, a missing lift leaves a product of certified factors (degree ≥ 1) equal to 1, and an extra monic lift reduces to 1, so has degree 0 (spike, unchanged))
L4 drop k >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: 1 < N = p^k already forces k ≥ 1)
E1 skip d = n/2: 4 #guard failures, 3 other errors -> caught
E2 no halving: 0 #guard failures, 0 other errors -> survives (equivalent: only adds checks (subsets of degree > n/2); a candidate dividing f there is a true factor)
E3 trust patterns: 13 #guard failures, 7 other errors -> caught
E4 allow d = 0: 27 #guard failures, 5 other errors -> caught
E5 nonneg reps: 4 #guard failures, 2 other errors -> caught
E6 empty pats ok: 1 #guard failures, 0 other errors -> caught
M1 drop m monic: 0 #guard failures, 0 other errors -> survives (equivalent: for n ≥ 2 a non-monic m gives lc(f) = lc(m) ≠ 1 and Π lᵢ = f mod N needs lc ≡ 1 mod N, so |lc| ≥ N − 1 and the bound fails; without lifting, scaling by a constant does not change irreducibility over ℚ. Kept for the soundness proof's monic f)
M2 degree-1 shortcut for all: 36 #guard failures, 7 other errors -> caught
X1 remainder ignored: 5 #guard failures, 4 other errors -> caught
F1 nfParams shifted coefficients: 14 #guard failures, 2 other errors -> caught
F2 inverse: t instead of s: 15 #guard failures, 3 other errors -> caught
F3 inverse: no gcd guard: 1 #guard failures, 0 other errors -> caught
F4 checkInv always: 2 #guard failures, 0 other errors -> caught
F5 checkInv by sum: 2 #guard failures, 0 other errors -> caught
F6 modulus without lower part: 13 #guard failures, 2 other errors -> caught
G1 checkIrrQZ: and: 21 #guard failures, 0 other errors -> caught
G2 checkIrrQZ: ignore ZCert: 8 #guard failures, 0 other errors -> caught
G3 checkIrrQZ: none passes: 13 #guard failures, 0 other errors -> caught
G4 checkPlace: skip π: 4 #guard failures, 0 other errors -> caught
G5 checkPlace: skip μ: 10 #guard failures, 0 other errors -> caught
G6 checkPlace: μ's ZCert used for π: 1 #guard failures, 0 other errors -> caught
V1 drop Rabin witness count: 2 #guard failures, 1 other errors -> caught
V3 drop factor degree >= 1: 1 #guard failures, 0 other errors -> caught
V4 bound non-strict: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: (review M-2) the strict < : symRep's window is (−N/2, N/2], so the proof needs |gᵢ| < N/2 strictly (a coefficient −N/2 would be read as +N/2). Not reached by a complete forgery (the same obstacle as B2). Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
V5 bound without factor 4: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: (review M-2) the factor 4: N² > c²·Σfᵢ² gives only |gᵢ| < N, a factor-2 weakening of the same kind as B2. Not reached by a complete forgery (the same obstacle as B2). Debt (lead, 2026-11-15, as for B2): at N1's build, remove the change from the checker and confirm that S1's proof fails (T3).)
V6 lift at any prime (pc from the tail): 0 #guard failures, 0 other errors -> survives (equivalent: (review, re-derived) every pattern prime is certified by checkModFac, so lifting at another listed prime is as sound as at the head: the proof's step 4 uses only that the lifted prime's factorization is checked)
V7 allowed from head pattern only: 2 #guard failures, 0 other errors -> caught
V8 symRep tie to negative: 0 #guard failures, 0 other errors -> survives (equivalent: (review, re-derived) the strict bound gives |gᵢ| < N/2, so no coefficient sits at the tie ±N/2: which side symRep sends N/2 to is never read for a true factor)
H1 Draft33 drop e >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M29 (the same conjunct, copied verbatim; signed-off equivalent): e = 0 makes x(t) = α + c constant, so the uniformizer conjunct fails. Reached by the 50 equality guards (the forgery { PW_cusp0 with e := 0 } is refused by both checks), but not by this conjunct alone)
H2 Draft33 drop N <= M: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M32 (signed-off equivalent): if M < N the t^M-coefficient h(Z) does not involve Z, so h′ = 0 and h′(z0)·dinv = 1 fails)
H3 Draft33 drop c unit: 0 #guard failures, 0 other errors -> survives (equivalent: ADR 0025's M31 (signed-off equivalent): with μ certified irreducible ℚ(θ) is a field, so a non-invertible c is 0; then x(t) is constant and the uniformizer conjunct fails as for H1)
H4 Draft33 fibre: drop sep count: 1 #guard failures, 0 other errors -> caught
summary: 32 caught, 11 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
