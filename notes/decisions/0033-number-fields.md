# ADR 0033: general number fields `ℚ[z]/(m)` as constant fields (N1–N3)

**Status: draft v1 (2026-11-15), under review; the lead's answers to v1's questions recorded.** Branch `numfield-adr`
(`~/scratch/wt-numfield-adr`); the draft and tests are in `~/scratch/adr33/` (Appendices A and B
are verbatim copies). From the spike `spike/numfield` (`spike/numfield/REPORT.md`). Nothing is
built on `main` yet: every `sorry` in Appendix A is a proof to be written in N1–N3.

## The lead's decisions this draft follows (2026-11-15)

1. N3 (general-curve places) before N4 (constants in towers). N4 and N5 are not in this ADR.
2. CompPoly's `Ext` versus a type of our own: decided by a one-hour build probe ("The field type:
   the build probe" below). **Result: reuse `Ext` behind a `def`.**
3. `checkIrrZ` **beside** `checkIrrQ`: `checkIrrQ` and ADR 0025's S2 are unchanged.
4. B2 (the Mignotte binomial factor) is listed as **required by** the soundness statement.
5. Non-vacuity where a meaning quantifies over realizations, and the full checklist.
6. The general-curves session (owner of ADRs 0029 and 0032) is told of the G2-E6 amendment
   ("Coordination").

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

## Summary

- **N1, the certificate** `checkIrrZ m c` (D1–D6) and its soundness `irreducible_of_checkIrrZ` (S1).
  - Degree patterns from several primes, each factorization mod `p` certified by ADR 0025's
    `rabinCheck`.
  - When some degree survives every pattern: Zassenhaus recombination at one lifted prime. Lifts
    mod `N = p^k`, the Mignotte bound `4·C(⌊n/2⌋, ⌊n/4⌋)²·Σ fᵢ² < N²`, and every subset of allowed
    degree `≤ n/2` excluded by a nonzero remainder.
  - Multiplication, subtraction and comparison only; no gcd. It closes the reach gap of ADR 0012's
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
    on all 22 place and fibre guards of `Test/GCChecks.lean` and `Test/Adr29Checks.lean`.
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
  - kernel cost ≤ 6 s and 4.1 GB at degree ≤ 8, under the gate lock;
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
| E4 `NF.instField`, `NF.charZero` | `Field` under `Fact (Irreducible P.poly)`, with `inv := NF.inv` and the generic `qsmul`/`nnqsmul` (as CompPoly's own `instField`). `CharZero`, so `Algebra ℚ (NF P)` is Mathlib's `DivisionRing.toRatAlgebra`: one ℚ-algebra structure, `Ext.instAlgebra` not exposed, no diamond |
| E5 `checkInv x y` | `x * y == 1`: the kernel-side inverse witness |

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
| S2b | `eq_inv_of_checkInv`: `checkInv x y = true → y = x⁻¹` | checked inverses |
| S2c | `isRoot_emb`: every `σ : NF P →+* ℂ` sends `z` to a root of `m` | embeddings |
| S2d | `existsUnique_emb`: every complex root `r` of `m` has exactly one `σ` with `σ z = r` | embeddings |
| S2e | `card_emb`: `Nat.card (NF P →+* ℂ) = P.d` | **non-vacuity** of S2c/S2d |
| S2f | `deriv_algebraMap_eq_zero`: `(φ a)′ = 0` for every `φ : NF P →+* L`, `L` a differential field of characteristic 0 | ADR 0012's K0 |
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
  degree ≤ 8, so `r ≤ 4` (spike §1.8).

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
| `checkIrrQZ`'s Rabin branch | every existing place (conservativity, 22 guards) |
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
| "every embedding" vacuous | `card_emb` |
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
ok   row "every embedding" vacuous: card_emb
ok   row a constant of `NF P` with a nonzero derivative: deriv_algebraMap_eq_zero
ok   row a place passing with a reducible `π` or `μ` via a `ZCert`: irreducible_of_checkIrrQZ, checkPlace_irr
ok   row the amendment changing which `main` witnesses pass: checkPlace_base, checkFibre_base
failure-site check passed (15 rows, draft /home/claude/scratch/adr33/Draft.lean)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr33/mut/mutants.json` (spec: `mut/mutants.json`: draft `mut/DraftM.lean`, which is Appendix A with two more imports for the tests; tests `TestsN1`, `TestsN2`, `TestsN3`, `TestsN3a`, `TestsNV` without their `import` lines. `TestsN3b` is left out because concatenating it with `TestsN3a` would redefine the copied GC test data; it is run on its own). The printed table, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
B1 drop Mignotte bound: 1 #guard failures, 0 other errors -> caught
B2 bound without binomial: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrZ: the Mignotte bound C(deg g, i)·‖f‖₂ (mignotte_int, S1e) for a factor g with 2·deg g ≤ n: C(⌊n/2⌋, ⌊n/4⌋) bounds C(deg g, i). Unreachable by tests: a factor coefficient above ‖f‖₂ is needed (none with deg g ≤ 2, deg h ≤ 3, coefficients in [−3, 3]: spike/numfield/py/factor_norm_search.py). At the build (N1), remove the factor and confirm S1's proof fails)
D1 drop distinctness: 1 #guard failures, 0 other errors -> caught
R1 drop lift reduces to factor: 2 #guard failures, 0 other errors -> caught
P1 drop lifted product: 1 #guard failures, 0 other errors -> caught
P2 drop mod-p product: 4 #guard failures, 0 other errors -> caught
Q1 drop Rabin: 3 #guard failures, 0 other errors -> caught
S1 drop D >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: D = 0 gives f = zⁿ, and for n ≥ 2 no list of pairwise distinct irreducibles mod p multiplies to zⁿ (distinctness and the mod-p product refuse it); 0⁰ = 1 keeps f monic (spike, unchanged))
S2 drop integrality: 1 #guard failures, 0 other errors -> caught
S3 scaling exponent: 2 #guard failures, 0 other errors -> caught
L1 drop lifts monic: 1 #guard failures, 0 other errors -> caught
L2 drop mod-p monic: 0 #guard failures, 0 other errors -> survives (equivalent: Rabin's conditions are invariant under units, and the degree argument holds for any factorization into irreducibles; at the lifted prime, monic lifts reducing to the factors force them monic. Kept because rabinCheck_spec assumes monic (spike, unchanged))
L3 drop lift count: 0 #guard failures, 0 other errors -> survives (equivalent: with lᵢ ≡ ḡᵢ for the zipped pairs and Π lᵢ ≡ f ≡ Π ḡⱼ mod p, a missing lift leaves a product of certified factors (degree ≥ 1) equal to 1, and an extra monic lift reduces to 1, so has degree 0 (spike, unchanged))
L4 drop k >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: 1 < N = p^k already forces k ≥ 1)
E1 skip d = n/2: 4 #guard failures, 0 other errors -> caught
E2 no halving: 0 #guard failures, 0 other errors -> survives (equivalent: only adds checks (subsets of degree > n/2); a candidate dividing f there is a true factor)
E3 trust patterns: 13 #guard failures, 0 other errors -> caught
E4 allow d = 0: 25 #guard failures, 2 other errors -> caught
E5 nonneg reps: 3 #guard failures, 0 other errors -> caught
E6 empty pats ok: 1 #guard failures, 0 other errors -> caught
M1 drop m monic: 0 #guard failures, 0 other errors -> survives (equivalent: for n ≥ 2 a non-monic m gives lc(f) = lc(m) ≠ 1 and Π lᵢ = f mod N needs lc ≡ 1 mod N, so |lc| ≥ N − 1 and the bound fails; without lifting, scaling by a constant does not change irreducibility over ℚ. Kept for the soundness proof's monic f)
M2 degree-1 shortcut for all: 34 #guard failures, 0 other errors -> caught
X1 remainder ignored: 5 #guard failures, 0 other errors -> caught
F1 nfParams shifted coefficients: 10 #guard failures, 0 other errors -> caught
F2 inverse: t instead of s: 7 #guard failures, 0 other errors -> caught
F3 inverse: no gcd guard: 1 #guard failures, 0 other errors -> caught
F4 checkInv always: 2 #guard failures, 0 other errors -> caught
F5 checkInv by sum: 2 #guard failures, 0 other errors -> caught
F6 modulus without lower part: 8 #guard failures, 0 other errors -> caught
G1 checkIrrQZ: and: 17 #guard failures, 0 other errors -> caught
G2 checkIrrQZ: ignore ZCert: 6 #guard failures, 0 other errors -> caught
G3 checkIrrQZ: none passes: 5 #guard failures, 0 other errors -> caught
G4 checkPlace: skip π: 3 #guard failures, 0 other errors -> caught
G5 checkPlace: skip μ: 4 #guard failures, 0 other errors -> caught
G6 checkPlace: μ's ZCert used for π: 1 #guard failures, 0 other errors -> caught
G7 base drops ys: 17 #guard failures, 0 other errors -> caught
summary: 29 caught, 6 equivalent, 1 required by a statement, 0 unexplained survivors []
exit 0
```

Run 2 had two findings, both fixed before run 3:

- **F5** (`checkInv` mutated to accept `x + y = 1`) survived. Added: the honest `1⁻¹ = 1`, `(−1)⁻¹ = −1`, and the forgeries `y = 1 − z`, `y = 0`.
- **G3** was a harness error (its pattern occurred twice). It was made unique.

**B2** is required by S1 (the lead's decision 4). At N1's build: remove the binomial and confirm that S1's proof fails (T3).

### 9. Corpus reach

See "Reach". It is measured through the amended `checkFibre` and ADR 0029's `checkL`, not through
the producers.

## Statement-level controls

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| S1 | `checkIrrZ m c = true` | `z⁴ + 4 = (z² + 2z + 2)(z² − 2z + 2)`, with the honest-shaped certificate (refused: `TestsN1.lean`, `c_red_g`) |
| S1 | the bound's binomial (B2, required) | **argued:** Mignotte needs `C(deg g, i)`. Without it, a factor with a coefficient above `‖f‖₂` (known for cyclotomic factors of `zⁿ − 1` at high degree, *unverified*) could hide. None at low degree (spike search) |
| S2a | the certificate | `z² − 1`: `(z − 1)(z + 1) = 0` in `NF P1` with `z − 1 ≠ 0` (guards), so no field structure exists |
| S2b | `Fact (Irreducible P.poly)` | for typing (`⁻¹` is the field's); on `z² − 1`, `z − 1` has no inverse (guard: `NF.inv` returns 0) |
| S2e | `Fact (Irreducible P.poly)` | **argued:** `m = z²` (`P.d = 2`) has one embedding (`z ↦ 0`), not 2. Separability is what is used |
| S2f | `Fact` (for `Algebra ℚ (NF P)`) | for typing only: every element of `NF P` is algebraic over `ℚ` whether or not `m` is irreducible |
| S3a | `checkIrrQZ … = true` | as S1 |
| S3b, S3d | `πZ = μZ = none` | the `x⁴ + y⁴ = 1` witness: the amended check passes and `main`'s refuses (guard, `TestsN3.lean`) |

## Non-vacuity (meanings that quantify over realizations; the lead's decision 5)

| meaning | quantifies over | non-vacuity |
|---|---|---|
| S2c, S2d | embeddings `σ : NF P →+* ℂ` | S2e: exactly `d ≥ 2` exist. `TestsNV.lean`: `Nat.card (NF P8 →+* ℂ) = 4` and `Nonempty (NF P8 →+* ℂ)` for `ℚ(ζ₈)` |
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
| **N1** | D1–D6, S1, S1a–S1g; `Test/Adr33Checks.lean` (N1 part); `Test/Adr33Statements.lean` with its script | 900–1,500 lines; 4–7 days | **T1:** the proof exceeds 2,000 lines or needs an axiom. **T2:** kernel cost above 60 s or 6 GB at degree ≤ 8 (spike, locked: ≤ 6 s, ≤ 4.1 GB). **T3:** B2's "required by" debt: with the binomial removed, S1's proof still goes through (that would mean the bound is not where the proof uses it: stop and report) |
| **N2** | E1–E5, S2a–S2g; the sanity tests (`TestsN2.lean`), the non-vacuity tests | 600–1,200 lines; 4–7 days | **T4:** `Ext`'s `Inv` or `Algebra` leaks through instance search (a diamond). **T5:** `NF P` is not usable as `LvlK`'s `K` (a missing instance, found by a smoke test; N4's question, but checked here) |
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

All on 2026-11-15; draft and tests in `~/scratch/adr33/`, compiled from `~/scratch/wt-numfield-adr`
(`origin/main` `0146ca1`) by `~/scratch/adr33/run.sh` (`lake env lean`, with an overlay of
CompPoly's extension modules until `lake build CompPoly.Fields.Extension.Field` was run).

- **The build probe** (`~/scratch/numfield-probe/Probe.lean`, `Probe2.lean`): every `#guard`
  passed. `decide +kernel` proved the degree-8 relation. `#print axioms Ext.ringEquivQuot`,
  `Ext.instCommRing` and `Ext.toQuot_bijective` gave `[propext, Classical.choice, Quot.sound]`.
- **`run.sh Draft`:** no errors (warnings: `sorry` only); 2.9 s, 4.0 GB.
- **`run.sh TestsN1`:** 63 guards, no failure; 2.7 s, 4.0 GB.
- **`run.sh TestsN2`:** 22 guards, no failure; 3.7 s, 4.3 GB.
- **`run.sh TestsN3`:** 16 guards, no failure; 4.5 s, 4.0 GB.
- **`run.sh TestsNV`:** 5 examples; 3.7 s, 4.3 GB.
- **`run.sh TestsN3a TestsN3b`:** 113 and 142 guards (copied guards plus 15 and 7 equality guards), no failure;
  4.9 s and 28.8 s, 4.1 GB.
- **`~/scratch/adr33/trial_check.sh` on `numfield-trial`:** see "Feasibility".
- **`lake env lean Test/Adr33TrialPath.lean` on `numfield-trial`:** 8 guards, no failure; 4.2 s,
  3.5 GB.
- **`python3 scripts/check_failure_sites.py …`:** exit 0 (item 7).
- **`python3 scripts/mutate_common.py ~/scratch/adr33/mut/mutants.json`:** item 8.
- **Producers** (untrusted, `~/scratch/adr33/py/`): `quart_inf.py`, `gap_fibres.py`,
  `pic_fibre.py`, `quart29.py` (with a copy of ADR 0029's `prod.py`, and `zcert.py`, the spike's
  producer).
- **Not run:** the full local suite and local CI (nothing is merged: documentation only), and
  timing under the gate lock (all times above are indicative, unlocked).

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

* **N1** (`Risch/NF/Irreducible.lean`): the certificate `checkIrrZ` (D1–D6) and its soundness
  `irreducible_of_checkIrrZ` (S1), with the stage lemmas S1a–S1g its proof goes through.
* **N2** (`Risch/NF/Field.lean`): the field `NF P` (E1–E5): CompPoly's `Ext P` behind a `def`, a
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
coefficients (the leading `1` is implicit). -/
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

/-- **E4.** The field structure, given `m` irreducible. -/
instance NF.instField [Fact (Irreducible P.poly)] : Field (NF P) where
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel _ h := sorry
  inv_zero := sorry
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

/-- **E4.** Characteristic 0, so `Algebra ℚ (NF P)` is Mathlib's `DivisionRing.toRatAlgebra` (not
`Ext`'s `instAlgebra`, which is not exposed: one ℚ-algebra structure, no diamond). -/
instance NF.charZero [Fact (Irreducible P.poly)] : CharZero (NF P) := by
  sorry

/-- **E5.** The checked-inverse witness: `y` is accepted as `x⁻¹` when `x·y = 1`. -/
def checkInv (x y : NF P) : Bool := x * y == 1

/-- **S2a (the field from a certificate).** -/
theorem fact_irreducible_of_checkIrrZ (m : PQ) (hd : 2 ≤ m.natDegree) (c : ZCert)
    (h : checkIrrZ m c = true) : Fact (Irreducible (nfParams m hd).poly) := by
  sorry

/-- **S2b (checked inverses).** -/
theorem eq_inv_of_checkInv [Fact (Irreducible P.poly)] {x y : NF P} (h : checkInv x y = true) :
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

/-- **S2f (constants; ADR 0012's K0 for `NF P`).** In any differential field of characteristic 0,
the image of `NF P` is constant. -/
theorem deriv_algebraMap_eq_zero [Fact (Irreducible P.poly)] {L : Type} [Field L] [CharZero L]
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
"""ADR 0033 (test generator): conservativity guards. Copies a GC test file verbatim (imports replaced)
and, after it, for every `#guard [!]checkPlace C B π w` / `#guard [!]checkFibre C B fw` line, a guard
that the amended Draft33 check on `ofBase` equals main's."""
import os, re, sys
H = os.path.expanduser('~'); W = H + '/scratch/wt-numfield-adr/'
src, dst = sys.argv[1], sys.argv[2]
s = open(W + src).read()
s = re.sub(r"^import .*\n", "", s, flags=re.M)
extra = []
ARG = r"(\(ofList \[[^\]]*\]\)|\(powB \d+\)|[A-Za-z_][\w.]*)"
for L in s.split("\n"):
    if not L.startswith("#guard"): continue
    for m in re.finditer(r"checkPlace " + ARG + " " + ARG + " " + ARG + " " + ARG, L):
        C, B, pi, w = m.groups()
        g = f"#guard Draft33.checkPlace {C} {B} {pi} (Draft33.PlaceW.ofBase {w}) == checkPlace {C} {B} {pi} {w}"
        if g not in extra: extra.append(g)
    for m in re.finditer(r"checkFibre " + ARG + " " + ARG + " " + ARG + r"(?=\s|$|\))", L):
        C, B, fw = m.groups()
        g = f"#guard Draft33.checkFibre {C} {B} (Draft33.FibreW.ofBase {fw}) == checkFibre {C} {B} {fw}"
        if g not in extra: extra.append(g)
head = ["import Draft", "import Risch.GC.Div.G4c", "",
        f"/-! ## N3 conservativity (S3b, S3d): `{src}` verbatim, then {len(extra)} equality guards -/", "",
        "namespace Risch.GC.Draft33", "open Risch.GC",
        "def PlaceW.ofBase (w : Risch.GC.PlaceW) : PlaceW :=",
        "  { πIrr := w.πIrr, μ := w.μ, μIrr := w.μIrr, α := w.α, e := w.e, c := w.c, cinv := w.cinv,",
        "    ys := w.ys, M := w.M, z0 := w.z0, dinv := w.dinv, unif := w.unif, resgen := w.resgen }",
        "def FibreW.ofBase (fw : Risch.GC.FibreW) : FibreW := ⟨fw.π, fw.places.map PlaceW.ofBase, fw.sep⟩",
        "end Risch.GC.Draft33", ""]
tail = ["", "namespace Risch.GC", "open CompPoly", "-- ADR 0033 conservativity guards"] + extra + ["end Risch.GC"]
open(H + '/scratch/adr33/' + dst, 'w').write("\n".join(head) + s + "\n".join(tail) + "\n")
print(dst, len(extra), "guards")
```

```lean
-- TestsN3a.lean
#guard Draft33.checkPlace C_cusp B_cusp (ofList [0, 1]) (Draft33.PlaceW.ofBase PW_cusp0) == checkPlace C_cusp B_cusp (ofList [0, 1]) PW_cusp0
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-1, 1]) (Draft33.PlaceW.ofBase PW_cusp1p) == checkPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-1, 1]) (Draft33.PlaceW.ofBase PW_cusp1m) == checkPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1m
#guard Draft33.checkPlace C_tri B_tri (ofList [0, 1]) (Draft33.PlaceW.ofBase PW_tri0) == checkPlace C_tri B_tri (ofList [0, 1]) PW_tri0
#guard Draft33.checkPlace C_tri B_tri (ofList [-2, 1]) (Draft33.PlaceW.ofBase PW_tri2) == checkPlace C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase FW_cusp0) == checkFibre C_cusp B_cusp FW_cusp0
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase FW_cusp1) == checkFibre C_cusp B_cusp FW_cusp1
#guard Draft33.checkFibre C_tri B_tri (Draft33.FibreW.ofBase FW_tri0) == checkFibre C_tri B_tri FW_tri0
#guard Draft33.checkFibre C_tri B_tri (Draft33.FibreW.ofBase FW_tri2) == checkFibre C_tri B_tri FW_tri2
#guard Draft33.checkFibre C_cuspInf B_cuspInf (Draft33.FibreW.ofBase FW_cuspInf) == checkFibre C_cuspInf B_cuspInf FW_cuspInf
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-2, 1]) (Draft33.PlaceW.ofBase PW_cusp1p) == checkPlace C_cusp B_cusp (ofList [-2, 1]) PW_cusp1p
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-4, 1]) (Draft33.PlaceW.ofBase PW_forgeMu) == checkPlace C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard Draft33.checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) (Draft33.PlaceW.ofBase PW_tri2) == checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard Draft33.checkPlace C_tri B_tri (ofList [-30, 31, -10, 1]) (Draft33.PlaceW.ofBase PW_tri2) == checkPlace C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2
#guard Draft33.checkPlace C_cusp B_cusp (ofList [-2, 0, 1]) (Draft33.PlaceW.ofBase PW_cusp2) == checkPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
-- TestsN3b.lean
#guard Draft33.checkFibre C_cusp.atInf Bi_cusp (Draft33.FibreW.ofBase FWt1_cusp) == checkFibre C_cusp.atInf Bi_cusp FWt1_cusp
#guard Draft33.checkPlace C_six B_six pX (Draft33.PlaceW.ofBase PW_six_s01) == checkPlace C_six B_six pX PW_six_s01
#guard Draft33.checkPlace C_six.atInf Bi_six pX (Draft33.PlaceW.ofBase PW_six_s01) == checkPlace C_six.atInf Bi_six pX PW_six_s01
#guard Draft33.checkFibre C_pic.atInf Bi_pic (Draft33.FibreW.ofBase FWi_pic5) == checkFibre C_pic.atInf Bi_pic FWi_pic5
#guard Draft33.checkPlace C6 (powB 2) pX (Draft33.PlaceW.ofBase PW6) == checkPlace C6 (powB 2) pX PW6
#guard Draft33.checkPlace C6.atInf (powB 2) pX (Draft33.PlaceW.ofBase PW6) == checkPlace C6.atInf (powB 2) pX PW6
#guard Draft33.checkFibre C_cusp B_cusp (Draft33.FibreW.ofBase FW_cusp0) == checkFibre C_cusp B_cusp FW_cusp0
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
