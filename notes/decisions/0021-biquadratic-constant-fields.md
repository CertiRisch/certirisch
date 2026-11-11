# ADR 0021: biquadratic constant fields `ℚ(√a, √b)` (extending ADR 0012)

**Status:** **draft v1, under review** (2026-11-11; the lead answered the four questions as
proposed). Not signed off; no library code (T0).
- **Branch:** `adr21-biquadratic`.
- **Lean draft:** Appendix A (`~/scratch/adr21/Draft.lean`, verbatim). It compiles; its 10
  statements are `sorry`; its definitions and the `ConstCoords` instance are complete.
- **Tests:** Appendix B (`~/scratch/adr21/Tests.lean`, verbatim; compiled appended to Appendix A,
  with `import Risch.M2I.Run` first). All guards pass.
- **Requested by the lead (2026-11-11):** computable field arithmetic, the non-square and
  independence checks, embeddings into `C` and into `ℚ_p` at split primes, for two consumers:
  the trig entries that need such constants (M2-I, ADR 0018) and ADR 0020's milestone 2 (5 quartic
  problems over biquadratic fields).
- Numbered 0021: `notes/decisions/` on `main` ends at 0020, and no remote branch has a 0021 file
  (`git ls-tree` over `git branch -r`, 2026-11-11).

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

**What it adds.** A constant field `BQ a b = ℚ(√a)(√b)` for rationals `a`, `b` with `a`, `b`
and `a·b` non-squares, as Mathlib's computable `QuadraticAlgebra` over ADR 0012's `QF a`:
- **B1** the field, `√a`, `√b`, the basis `(1, √a, √b, √a√b)`;
- **B2** the checks: `checkBQ a b` decides that `a`, `b`, `a·b` are non-squares (numerator and
  denominator, as `QF.fact_not_isSquare`);
- **B3** `ConstCoords (BQ a b)`, four coordinates, so ADR 0018's M2-I (`integrateK`, K17) applies
  with `K = BQ a b` unchanged;
- **B4** `BQ.lift`, the embedding `√a ↦ ra`, `√b ↦ rb` into any field of characteristic 0;
- **B5** degree-1 primes: `checkSplit p a b sa sb` (`p` an odd prime, `a`, `b` units and squares
  mod `p`) and the reduction `redBQ` of elements with `p`-integral coordinates.

**Statements Q1–Q8.**
- **Q1–Q2:** the checks give exactly the field (`checkBQ` iff the three non-squares; `b` is a
  square in `ℚ(√a)` iff `b` or `a·b` is a square in `ℚ`).
- **Q3:** degree 4.
- **Q4–Q5:** the embeddings into fields with the roots, and into every algebraically closed field
  of characteristic 0.
- **Q6–Q7:** at a checked split prime, a ring hom `ι : BQ a b → ℚ_p` (two Hensel roots, ADR 0020's
  `sqrt_d` twice) under which `p`-integral elements have `‖ι z‖ ≤ 1`, with `‖ι z‖ < 1` exactly
  when the reduction is 0; the reduction is multiplicative.
- **Q8:** `Algebra.IsAlgebraic ℚ (BQ a b)` (by ADR 0018's instance; a test shows instance search
  finds it).

**The consumers, measured** (untrusted counts, `notes/research/rubi-trig-triage.md` and this
draft's analysis, "Consumers"):
- **M2-I:** of the **103** parameter-free Rubi trig entries that are elementary but have no
  certificate over `ℚ(i)`, **72** have antiderivatives whose constants are square roots of
  rationals generating a **biquadratic `ℚ(i, √d)`** (`d = 2`: 52; `3`: 11; `5`: 6; `7`, `55`,
  `195`: 1 each). **26** have nested or higher radicals (`√(1 + √2)`, `√(1 + i)`, `(−1)^{1/5}`,
  `2^{1/3}`), outside this ADR. **5** have no surd at all (`e^i`, `c^{trig}`, `π`), also outside.
  So the lead's "103" is **72 within this ADR**, not 103.
- **ADR 0020 milestone 2:** the 5 fields `ℚ(√−35, √−6)`, `ℚ(√−35, √−34)`, `ℚ(√−35, √11)`,
  `ℚ(√−6, √10)`, `ℚ(√6, √34)` pass `checkBQ`, and their certificate primes 29, 71, 79, 53, 5 pass
  `checkSplit` with the roots in Appendix B.

**Plan:** S1 (the library, Q1–Q8) 450–1,000 Lean lines, 2 days; S2 (M2-I on the 72) 150–400
Lean lines plus Python 200–400, 2 days. ADR 0020's milestone 2 uses S1 in its own S5.

## Context

- **ADR 0012 (M1)** made the tower type generic in the constant field (`LvlK K`) and gave
  quadratic fields `QF d = QuadraticAlgebra ℚ d 0`, a field under `Fact (¬ IsSquare d)`, decided
  by `QF.fact_not_isSquare`.
- **ADR 0018 (M2-I)** proved `integrateK`'s soundness (K17) for every constant field `K` with
  `[Field K] [DecidableEq K] [CharZero K] [ConstCoords K]`; its corpus used `K = ℚ(i)`.
- **ADR 0020 (stage 2b-3)** embeds `ℚ(√d)` into `ℚ_p` at a split odd prime (`Risch/Tor/Embed.lean`:
  `sqrt_d`, `iota`, `inE1_norm`). Its milestone 2 section names what biquadratic support needs:
  `QuadraticAlgebra (QF a) b 0`, decidable by norms, degree-1 primes `√a ↦ sa`, `√b ↦ sb`, the
  `E₁` test on the four coordinates, and the embedding from two Hensel roots.
- **The number-field scoping note** (`const-scope`, not on `main`) records that degree-4 fields are
  now needed (2026-11-11).

## Sources

| source | what | how read |
|---|---|---|
| Mathlib `Algebra/QuadraticAlgebra/{Defs,Basic}.lean` (pinned v4.35.0) | `QuadraticAlgebra R a b` (`deriving DecidableEq`; `CharZero` instance); `instField` under `Fact (∀ r, r² ≠ a + b·r)`, and the `b = 0` bridge from `Fact (¬ IsSquare a)`; `lift`; `re_mul`, `im_mul` | read in `.lake/packages/mathlib` |
| `Risch/Tor/Embed.lean` (ADR 0020, on `main`) | `toZp`, `sqrt_d` (Hensel for `t² = d`), `iota` (`QuadraticAlgebra.lift`), `inE1_norm` | read |
| The square criterion (Q2) | `(u + v√a)² = b` with `b ∈ ℚ` gives `2uv = 0`: `v = 0` (`b = u²`) or `u = 0` (`b = a·v²`, so `a·b = (a·v)²`) | *our reading*, elementary; S1 proves it |

## Scope

**In:** B1–B5 and Q1–Q8 (S1); M2-I's corpus over `ℚ(i, √d)` for the 72 entries (S2).

**Out:**
- fields of degree 8 and non-biquadratic quartic fields (the 26 nested-radical trig entries);
- transcendental constants (the 5);
- ADR 0020's milestone-2 model and certificate (its own S5; this ADR supplies only the field
  layer it names);
- a general multiquadratic `ℚ(√a₁, …, √a_k)` (Follow-up F1).

## Decisions proposed

1. **The tower representation** `QuadraticAlgebra (QF a) ⟨b, 0⟩ 0`, as ADR 0020's milestone-2
   section proposed. Mathlib then gives the field structure, `DecidableEq`, `CharZero` and `lift`.
   The alternative, a flat 4-coordinate structure with hand-written multiplication and inverse,
   would need its own field proof.
2. **The checks decide on rationals.** `checkBQ` checks `a`, `b`, `a·b` non-squares in `ℚ`; Q2
   proves that this is exactly the condition for `⟨b, 0⟩` to be a non-square in `ℚ(√a)`. No norm
   computation in `ℚ(√a)` is needed (ADR 0020 suggested norms; the rational criterion is simpler).
3. **Any rational `a`, `b`**, not only squarefree integers. A non-canonical encoding (`ℚ(√−4, √8)`)
   is the same field and passes; tests cover it.
4. **The split-prime check carries witnesses only:** `p`, `sa`, `sb`, checked (`p` odd prime, `a`,
   `b` units mod `p`, `sa² ≡ a`, `sb² ≡ b`). The embedding into `ℚ_p` is noncomputable and exists
   by Hensel (Q6); nothing about it is supplied (rule 9c).
5. **M2-I needs no new statement.** K17 is generic in `K`; S2 instantiates it at `BQ (−1) d`. The
   producer (untrusted) is extended to print constants of `ℚ(i, √d)`.
6. **`rouBound` is adequate.** ADR 0018's κ rule bounds root-of-unity orders by
   `2·dim² + 2 = 34` for `dim = 4`, which covers `ζ₈ ∈ ℚ(i, √2)` and `ζ₁₂ ∈ ℚ(i, √3)` (a test checks
   `ζ₈`). The run refuses every report anyway (ADR 0018 v2), so this affects report kinds only.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| B1 | `BQ`, `BQ.ωa`, `BQ.ωb`, `BQ.mk4`, `BQ.coords4` | `ℚ(√a)[ω]/(ω² − b)`; `√a`, `√b`; `u₀ + u₁√a + u₂√b + u₃√a√b`; its coordinates |
| B2 | `ratNonSquareB`, `checkBQ` | a rational non-square (numerator and denominator); `a`, `b`, `a·b` non-squares |
| B3 | `instance : ConstCoords (BQ a b)` | `dim = 4`, `coords = coords4` (proved fields) |
| B4 | `QF.liftF`, `BQ.lift` | `√a ↦ ra` on `ℚ(√a)`; `√a ↦ ra`, `√b ↦ rb` on `BQ a b`, into a field of characteristic 0 (two `QuadraticAlgebra.lift`s) |
| B5 | `pIntBQ`, `redBQ`, `checkSplit` | four `p`-integral coordinates (ADR 0020's `pInt`); `u₀ + u₁sa + u₂sb + u₃sa·sb mod p`; the split-prime check |

The `Fact` instances a user of `BQ a b` needs come from Q1 (`checkBQ_fact_a`, `checkBQ_fact_b`),
by `decide` on `checkBQ`.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| Q1 | `checkBQ_fact_a`, `checkBQ_fact_b` | `checkBQ a b` gives `Fact (¬ IsSquare a)` and `Fact (¬ IsSquare ⟨b, 0⟩)` in `ℚ(√a)` | S1 |
| Q2 | `checkBQ_iff`, `isSquare_cast_iff` | `checkBQ` iff the three non-squares; `⟨b, 0⟩` is a square in `ℚ(√a)` iff `b` or `a·b` is a square in `ℚ` | S1 |
| Q3 | `BQ.finrank` | `finrank ℚ (BQ a b) = 4` | S1 |
| Q4 | `BQ.lift_spec` | `BQ.lift` sends `√a ↦ ra`, `√b ↦ rb`, and is injective | S1 |
| Q5 | `BQ.exists_embed` | a ring hom into every algebraically closed field of characteristic 0 | S1 |
| Q6 | `checkSplit_spec` | a checked split prime gives `ι : BQ a b →+* ℚ_p` and `ta`, `tb ∈ ℤ_p` with `ι(√a) = ta ≡ sa`, `ι(√b) = tb ≡ sb`; for `p`-integral `z`, `‖ι z‖ ≤ 1` and (`‖ι z‖ < 1` iff `redBQ z = 0`) | S1 |
| Q7 | `redBQ_mul` | `p`-integral elements are closed under `*`, and `redBQ` is multiplicative on them | S1 |
| Q8 | `BQ.isAlgebraic` | `Algebra.IsAlgebraic ℚ (BQ a b)` | S1 |

**Proof sketches** (*our reading*):
- **Q1, Q2:** `ratNonSquareB` is `QF.fact_not_isSquare`'s test, so `Rat.isSquare_iff` gives the
  rational part. For `isSquare_cast_iff`: `(u + v√a)² = u² + a·v² + 2uv·√a`; equal to `b` forces
  `uv = 0`. Conversely `b = u²` or `a·b = w²` give `(u)²` or `(w/a·√a)²`.
- **Q3:** the basis `(1, √a, √b, √a√b)`; `coords4` is a `ℚ`-linear bijection to `ℚ⁴`, or
  `QuadraticAlgebra.basis` twice with the tower law.
- **Q4:** `lift` on each level; injective because a field hom is.
- **Q5:** `IsAlgClosed.lift` with Q8, or Q4 with the roots of `X² − a`, `X² − b` in `C`.
- **Q6:** `sqrt_d` twice gives `ta`, `tb`; `ι = BQ.lift ta tb`. For `z` with `p`-integral
  coordinates, `ι z = u₀ + u₁ta + u₂tb + u₃ta·tb ∈ ℤ_p`, and its image in `ℤ/p` is `redBQ z`
  (`toZMod_toZp`, as `inE1_norm`). Then `norm_lt_one_of_toZMod` and `norm_eq_one_of_toZMod`.
- **Q7:** `ι` is a ring hom and `toZMod` is one, and Q6 identifies `redBQ` with `toZMod ∘ ι` on
  `p`-integral elements; closure under `*` from the multiplication formula (products and sums of
  `p`-integral rationals, with `a`, `b` `p`-integral).
- **Q8:** ADR 0018's `constCoords_isAlgebraic` (instance).

## Consumers

### M2-I (ADR 0018) over `ℚ(i, √d)`

**The 103** (from the triage's "elementary, no certificate": 99 with constants outside `ℚ(i)` in
Rubi's antiderivative, 4 rejected by the producer for other reasons), re-classified by the
constants of the integrand and antiderivative (`~/scratch/rubitrig/fields2.py`: square roots of
rationals reduced to their squarefree parts, the degree of `ℚ(i, √d₁, …)` as `2^rank` over `𝔽₂`):

| constants | entries | field | in this ADR |
|---|---|---|---|
| `√2` | 52 | `ℚ(i, √2)` | yes |
| `√3` | 11 | `ℚ(i, √3)` | yes |
| `√5` | 6 | `ℚ(i, √5)` | yes |
| `√7`, `√55`, `√195` | 1 each | `ℚ(i, √d)` | yes |
| **biquadratic, total** | **72** | | **yes** |
| nested or higher radicals (`√(1 ± √2)`, `√(2 ± √2)`, `√(1 ± i)`, `(−1)^{k/5}`, `(−1)^{1/3}` with `√(1 + ·)`, `2^{1/3}`, …) | 26 | degree 8, or not biquadratic | no (F2) |
| no surd: `e^i`, `c^{trig x}`, `E` as a constant | 5 | transcendental constants | no |
| **total** | **103** | | |

S2 extends the producer (`scripts/trig_frontend.py`'s `number()` and `to_lean`) to constants
`u₀ + u₁i + u₂√d + u₃i√d`, prints `ExprK (BQ (−1) d)`, and runs the 72 through `integrateK` as
the 363 were (one per file, 300 s default, under the lock). Not yet known: how many of the 72 the
producer certifies (its exact check, its log-relation flag), and their running times.

### ADR 0020 milestone 2

| problem | `L` | `checkBQ` | certificate prime, `sa`, `sb` | `checkSplit` |
|---|---|---|---|---|
| A | `ℚ(√−35, √−6)` | true | 29, 9, 9 | true |
| B | `ℚ(√−35, √−34)` | true | 71, 6, 26 | true |
| C | `ℚ(√−35, √11)` | true | 79, 26, 13 | true |
| D | `ℚ(√−6, √10)` | true | 53, 10, 13 | true |
| E | `ℚ(√6, √34)` | true | 5, 1, 2 | true |

All ten are `#guard`s in Appendix B. ADR 0020's S5 then needs, beyond this ADR: T1's evaluations
over `L`, the quartic model and map, and `inE1` on four coordinates, which is Q6 applied to
`1/x(R)` (`‖ι(1/x)‖ < 1` gives `‖ι x‖ > 1`).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox |
|---|---|---|---|
| S0 | this draft; checklist; review; sign-off | 305 (draft 175, tests 130) | — |
| S1 | `Risch/Const/Biquadratic.lean` (B1–B5 verbatim); Q1–Q8; `Test/BQChecks.lean` (Appendix B); `Test/BQSignedOff.lean` | 450–1,000 | **2 days** |
| S2 | M2-I on the 72: the producer over `ℚ(i, √d)` (untrusted Python), the corpus record, `Test/M2IBQ*.lean` for entries under 300 s | 150–400 (+ Python 200–400) | **2 days** |

**Stop triggers:**
- **T0.** No library code before sign-off.
- **T1 (signed-off code).** Any edit to an existing file under `Risch/` other than `Risch.lean`'s
  imports: stop and report. (`Risch/Tor/Embed.lean`'s lemmas are reused, not edited.)
- **T2 (a false statement).** If any of Q1–Q8 is false as stated, stop and report the
  counterexample.
- **T3 (S2 corpus).** Any answer other than `integral` on one of the 72 the producer certifies
  stops the run (as for the 363). Entries over 300 s go to the record, as candidates for the
  compiled routed check.
- **T4 (memory, time).** Each new test file's time and peak memory under the lock before gating
  (6,144 MB; 300 s default).
- **T5 (scope).** Degree 8, non-biquadratic quartics, transcendental constants, ADR 0020's
  model: refuse, never extend this ADR.

## Questions for the lead (answered 2026-11-11: (1)–(4) as proposed)

**The lead's answers (2026-11-11):** all four as proposed: the tower representation; S2 in this
ADR; the 26 nested-radical and 5 transcendental-constant entries out of scope (F2); Q3 and Q5
kept.

1. **The representation (decision 1):** the tower `QuadraticAlgebra (QF a) ⟨b, 0⟩ 0`? Proposed:
   yes.
2. **S2 in this ADR, or M2-I's own extension?** Proposed: here, as it adds no statement (K17 is
   generic), only a producer and tests.
3. **The 26 nested-radical and 5 transcendental-constant entries:** recorded as out of scope
   (F2)? Proposed: yes.
4. **Q3 and Q5** are not needed by either consumer today (M2-I quantifies over every `σ`; ADR
   0020 needs Q6). Keep them as sanity statements, or drop them? Proposed: keep (cheap, and Q5 is
   what realization-existence statements use).

## Follow-ups

- **F1.** Multiquadratic fields `ℚ(√a₁, …, √a_k)` by iterating `QuadraticAlgebra`, with
  `checkBQ`'s criterion generalized (every nonempty product a non-square).
- **F2.** The 26 nested-radical trig entries: fields of degree 8 or non-Galois quartics.
- **F3.** Lemma-map rows for B1–B5 and Q1–Q8, with the existing lemma-map follow-up.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| stage or checker | input | kind |
|---|---|---|
| `checkBQ` | `a`, `b` | witnesses (the field a consumer chooses), checked |
| `BQ a b` field structure | `Fact`s | derived from `checkBQ` (Q1), never assumed by a consumer's statement without the check |
| `checkSplit` | `p`, `sa`, `sb` | witnesses, checked |
| `checkSplit` | `a`, `b` | the field's parameters (already checked by `checkBQ`) |
| `pIntBQ`, `redBQ` | `z` | data computed by the consumer's run (e.g. ADR 0020's `1/x(m·S)`) |
| `BQ.lift` | `ra`, `rb` and their proofs | the target's roots; a proof, not data the run trusts |
| M2-I over `BQ` | `e`, `G` | as ADR 0018 (`G` a witness) |

No problem data is supplied: the embedding `ι` into `ℚ_p` is not an input (Q6 proves it exists).

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `a` a square (`1`, `4/9`), `a = 0` | `checkBQ` false | `!checkBQ 1 2`, `!checkBQ (4/9) 2`, `!checkBQ 0 2` |
| `b` a square (`1/4`), `b = 0` | false | `!checkBQ (-1) (1/4)`, `!checkBQ (-1) 0` |
| dependent: `a·b` a square (`2, 8`; `−1, −4`; `3, 1/3`; `−1, −1`; `3/4, 3`) | false | five guards |
| non-canonical encodings of a valid field (`−4, 8`; `−9/4, 2/9`) | true (the same field) | `checkBQ (-4) 8 && checkBQ (-9/4) (2/9)` |
| a numerator square, denominator not (`4/3`) | non-square | `ratNonSquareB (4/3)` |
| the zero element: inverse | `0⁻¹ = 0` (Mathlib's junk value; no statement divides by it) | `(0 : L)⁻¹ == 0` |
| `p = 2` | `checkSplit` false | `!checkSplit 2 (-1) 3 1 1` |
| `p` not prime, with both roots valid mod `p` (`p = 9`) | false | `!checkSplit 9 (-35) 13 1 2` |
| `p ∣ a`; `p` in `a`'s denominator | false | `!checkSplit 5 (-35) (-6) 0 2`, `!checkSplit 5 (6/5) 34 1 2` |
| a wrong `sa`; a wrong `sb`; `b` a non-residue | false | three guards |
| `z` not `p`-integral | `pIntBQ` false | two guards |
| `z = 0`, `z = 1` | reduction `0`, `1` | guards |
| a forged root (`sa = 5` at 17) | `redBQ` not multiplicative | `redBQ 17 5 6 (i'*i') != …` |
| characteristic `p`, the zero derivation | not applicable: the constants are a subfield of characteristic-0 fields; constants have zero derivative by ADR 0012's K0 | — |

### 3. Honest-input controls (every reject exit)

- `checkBQ`: `ℚ(i, √2)`, `ℚ(i, √3)`, `ℚ(i, √5)`, `ℚ(i, √−2)`, ADR 0020's five fields, two
  rational ones, two non-canonical ones: all true.
- `checkSplit`: ADR 0020's five primes with both choices of roots where tested, and 17 for
  `ℚ(i, √2)`: true.
- `pIntBQ`: `w`, `(1/3, 0, 0, 2/5)` at 17: true.
- M2-I over `ℚ(i, √2)`: `∫ cos(√2 x) = sin(√2 x)/√2` answers `integral`; its two forgeries (no
  `1/√2`; `√2 ↦ −√2` in `G` only) are refused.

### 4. No unstated signatures

Every definition the consumers use has a statement: B2 by Q1–Q2, B3 by its proved fields and Q3,
B4 by Q4, B5 by Q6–Q7. M2-I's run over `BQ` is K17 (signed off, generic in `K`).

### 5. Path coverage

- **M2-I:** `integrateK` over `BQ (−1) 2` on `cos(√2 x)` with `G = sin(√2 x)/√2` runs the builder,
  the tower check over `ℚ(i, √2)` (4 coordinates) and the identity: `integral`. The README has no
  claim about biquadratic constants yet (S2 writes it).
- **ADR 0020:** its five fields and primes pass B2 and B5; its full path is milestone 2's.

### 6. Stand-ins

The M2-I path test's `G` is hand-written (the producer is extended in S2). S2 re-runs it with the
producer's output.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| `a` a square: `QF a` not a field (division junk) | any consumer's field arguments void | `checkBQ_fact_a`, `checkBQ_iff` |
| `b` a square in `ℚ(√a)` (`b` or `a·b` a rational square): `BQ a b` not a field | the same | `checkBQ_fact_b`, `isSquare_cast_iff` |
| the coordinates not injective or not `ℚ`-linear | M2-I's tower check over `K` unsound | `BQ.finrank` (and B3's proved fields) |
| the lift not a ring hom, or sending `√a`, `√b` elsewhere | a realization's constants wrong | `BQ.lift_spec` |
| no embedding into the realization's `C` | realization-existence statements void | `BQ.exists_embed` |
| `√a ↦ sa` or `√b ↦ sb` not a degree-1 prime (`p = 2`, `p ∣ a`, `sa² ≢ a`, `p` composite) | ADR 0020's `E₁` test meaningless | `checkSplit_spec` |
| the reduction not `toZMod ∘ ι` (wrong formula, a missing term) | `‖ι z‖ < 1` misjudged | `checkSplit_spec`, `redBQ_mul` |
| `z` with `p` in a denominator reduced anyway | the same | `checkSplit_spec` (hypothesis `pIntBQ`) |
| `BQ a b` not algebraic over `ℚ` | ADR 0018's K0 (constants have derivative 0) unavailable | `BQ.isAlgebraic` |

The check's output is under "Commands run".

### Mutation controls (Appendix B's guards against mutants of Appendix A)

`python3 ~/scratch/adr21/mutate.py`: each mutant of `Draft.lean`, compiled with `Tests.lean` in a
fresh file (`mut/` emptied first); "caught" means the file fails.

| mutant | change | result | errors | first error |
|---|---|---|---|---|
| M1 | ratNonSquareB: drop the denominator | caught | 1 | : Expression |
| M2 | checkBQ: drop the independence check a·b | caught | 1 | : Expression |
| M3 | checkBQ: drop the check on b | caught | 1 | : Expression |
| M4 | checkBQ: drop the check on a | caught | 1 | : Expression |
| M5 | checkSplit: drop p ≠ 2 | caught | 1 | : Expression |
| M6 | checkSplit: drop primality | caught | 1 | : Expression |
| M7 | checkSplit: drop pInt a, pInt b | NOT caught | 0 |  |
| M8 | checkSplit: drop a, b units mod p | caught | 1 | : Expression |
| M9 | checkSplit: drop sa² ≡ a | caught | 2 | : Expression |
| M10 | checkSplit: drop sb² ≡ b | caught | 1 | : Expression |
| M11 | redBQ: sa and sb swapped in one term | caught | 4 | : Expression |
| M12 | redBQ: drop the √a√b term | caught | 3 | : Expression |
| M13 | pIntBQ: drop im.im | caught | 1 | : Expression |
| M14 | coords4: two coordinates swapped | caught | 5 | : Application type mismatch: The argument |
| M15 | ωb := 1 | caught | 10 | : Expression |
| M16 | BQ with ω² = b + ω | caught | 21 | (lean.synthInstanceFailed): failed to synthesize instance of type class |
| M17 | mk4: u₂, u₃ swapped | caught | 5 | : Expression |

**M7 is equivalent** (*our reading*, and the guards agree): if `p` divides `a`'s denominator, then
`modP p a = num(a)·den(a)⁻¹ = num(a)·0 = 0` in `ZMod p`, so `modP p a ≠ 0` already rejects it. The
`pInt` checks stay for readability and for Q6's proof (which needs `p ∤ den`).

## Commands run (2026-11-11, draft v1)

- **Compile and tests:** `{ echo "import Risch.M2I.Run"; cat Draft.lean Tests.lean; } > Build.lean`;
  under `flock ~/scratch/ci-local/lock timeout 900 /usr/bin/time -f "%e s %M KB" lake env lean
  Build.lean` (worktree `~/scratch/wt-adr21` at `origin/main`): exit 0, no errors, 10
  `declaration uses 'sorry'` warnings (the 10 statements Q1–Q8), 54 `#guard`s and one `example`;
  **5.87 s, 3.48 GB**.
- **Mutation:** `python3 ~/scratch/adr21/mutate.py` (fresh `mut/` per run; the clean file first:
  exit 0, no errors): 16 of 17 caught, M7 equivalent (above).
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0021-biquadratic-constant-fields.md --section "7. Failure-site table" --draft
  ~/scratch/adr21/Draft.lean`: passed (9 rows), exit 0. Negative control (the last row's lemma
  renamed `BQ.isAlgebraicX`): exit 1.
- **The consumers' counts:** `~/venvs/risch/bin/python -I ~/scratch/rubitrig/fields2.py` on the
  triage's JSON (`notes/research/rubi-trig-triage.py --json`): 72 biquadratic, 26 nested or
  higher radicals, 5 without a surd. ADR 0020's square roots mod `p`: a 5-line search over
  `0 ≤ s < p`.
- **Mathlib checked** (pinned v4.35.0): `QuadraticAlgebra.instField` and its `b = 0` bridge,
  `deriving DecidableEq`, the `CharZero` instance, `QuadraticAlgebra.lift`, `re_mul`, `im_mul`
  (`.lake/packages/mathlib/Mathlib/Algebra/QuadraticAlgebra/`); every Mathlib name in Appendix A
  compiles.

## Appendix A: the Lean draft (`~/scratch/adr21/Draft.lean`, verbatim)

```lean
import Risch.Const.Quadratic
import Risch.TowerK.Algebraic
import Risch.Tor.Embed

/-!
# ADR 0021 draft: biquadratic constant fields `ℚ(√a, √b)` (extending ADR 0012)

Definitions B1–B5 and statements Q1–Q8 for sign-off. Statements are `sorry`.

* **B1** `BQ a b = ℚ(√a)(√b)`: Mathlib's computable `QuadraticAlgebra (QF a) b 0`, a field under
  `Fact (¬ IsSquare a)` and `Fact (¬ IsSquare (b : QF a))` (`QuadraticAlgebra.instField`).
* **B2** `ratNonSquareB`, `checkBQ`: `a`, `b` and `a·b` non-squares in `ℚ` (decided on numerator
  and denominator, as `QF.fact_not_isSquare`). `checkBQ` is the non-square check (`a`, `b`) and
  the independence check (`a·b`: `ℚ(√a) ≠ ℚ(√b)`).
* **B3** `ConstCoords (BQ a b)`: four `ℚ`-coordinates `(re.re, re.im, im.re, im.im)`.
* **B4** `BQ.lift`: the embedding `√a ↦ ra`, `√b ↦ rb` into any field of characteristic 0 with
  `ra² = a`, `rb² = b`.
* **B5** `pIntBQ`, `redBQ`, `checkSplit`: a degree-1 prime `𝔭 = (p, √a − sa, √b − sb)`: `p` an
  odd prime, `a`, `b` `p`-adic units, `sa² ≡ a`, `sb² ≡ b (mod p)`; the reduction of an element
  with `p`-integral coordinates, `u₀ + u₁sa + u₂sb + u₃sa·sb (mod p)`.
-/

namespace Risch

open Risch.Tor

/-! ## B1: the field -/

/-- **B1.** `ℚ(√a, √b)` as `ℚ(√a)[ω]/(ω² − b)`. -/
abbrev BQ (a b : ℚ) : Type := QuadraticAlgebra (QF a) ⟨b, 0⟩ 0

variable {a b : ℚ}

/-- `√a` and `√b` in `BQ a b`. -/
def BQ.ωa : BQ a b := ⟨QF.ω a, 0⟩
def BQ.ωb : BQ a b := ⟨0, 1⟩

/-- The element `u₀ + u₁√a + u₂√b + u₃√a√b`. -/
def BQ.mk4 (u₀ u₁ u₂ u₃ : ℚ) : BQ a b := ⟨⟨u₀, u₁⟩, ⟨u₂, u₃⟩⟩

/-- Its four rational coordinates in the basis `(1, √a, √b, √a√b)`. -/
def BQ.coords4 (z : BQ a b) : Fin 4 → ℚ := ![z.re.re, z.re.im, z.im.re, z.im.im]

/-! ## B2: the non-square and independence checks -/

/-- **B2.** `q` is not a square in `ℚ`, decided on numerator and denominator. -/
def ratNonSquareB (q : ℚ) : Bool := !(decide (IsSquare q.num) && decide (IsSquare (q.den : ℤ)))

/-- **B2.** `a`, `b`, `a·b` are non-squares: `ℚ(√a, √b)` has degree 4. -/
def checkBQ (a b : ℚ) : Bool := ratNonSquareB a && ratNonSquareB b && ratNonSquareB (a * b)

/-! ## B3: rational coordinates -/

/-- **B3.** Four coordinates (ADR 0018's Tc2 class). -/
instance [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] : ConstCoords (BQ a b) where
  dim := 4
  coords := BQ.coords4
  coords_add x y := by funext i; fin_cases i <;> simp [BQ.coords4]
  coords_ratMul q x := by
    have h1 : ((q : BQ a b)) = ⟨⟨q, 0⟩, 0⟩ := by ext <;> rfl
    have h2 : (q : BQ a b) * x = ⟨⟨q * x.re.re, q * x.re.im⟩, ⟨q * x.im.re, q * x.im.im⟩⟩ := by
      rw [h1]
      ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring_nf <;> simp
    funext i
    rw [h2]
    fin_cases i <;> rfl
  coords_eq_zero x h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [BQ.coords4] at h0 h1 h2 h3
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext h0 h1) (QuadraticAlgebra.ext h2 h3)

/-! ## B4: embeddings into fields with square roots of `a` and `b` -/

section Lift

variable {A : Type} [Field A] [CharZero A]

/-- `√a ↦ ra` on `ℚ(√a)`. -/
def QF.liftF (ra : A) (ha : ra * ra = (a : A)) : QF a →ₐ[ℚ] A :=
  QuadraticAlgebra.lift ⟨ra, by rw [ha, Rat.smul_def, Rat.smul_def, mul_one]; simp⟩

/-- **B4.** `√a ↦ ra`, `√b ↦ rb`. -/
def BQ.lift (ra rb : A) (ha : ra * ra = (a : A)) (hb : rb * rb = (b : A)) : BQ a b →+* A :=
  letI : Algebra (QF a) A := (QF.liftF ra ha).toRingHom.toAlgebra
  (QuadraticAlgebra.lift (R := QF a) (a := ⟨b, 0⟩) (b := 0) ⟨rb, by
    rw [hb, Algebra.smul_def, Algebra.smul_def, mul_one, map_zero, zero_mul, add_zero]
    show _ = QF.liftF ra ha ⟨b, 0⟩
    rw [show (⟨b, 0⟩ : QF a) = algebraMap ℚ (QF a) b from by ext <;> simp, AlgHom.commutes]
    simp⟩).toRingHom

end Lift

/-! ## B5: degree-1 primes and reduction -/

/-- **B5.** All four coordinates are `p`-integral (ADR 0020's `pInt`). -/
def pIntBQ (p : ℕ) (z : BQ a b) : Bool :=
  pInt p z.re.re && pInt p z.re.im && pInt p z.im.re && pInt p z.im.im

/-- **B5.** The reduction at `𝔭 = (p, √a − sa, √b − sb)`: `u₀ + u₁sa + u₂sb + u₃sa·sb (mod p)`. -/
def redBQ (p : ℕ) (sa sb : ℕ) (z : BQ a b) : ZMod p :=
  modP p z.re.re + modP p z.re.im * sa + modP p z.im.re * sb + modP p z.im.im * sa * sb

/-- **B5.** `𝔭` is a degree-1 prime of `BQ a b` above an odd prime `p` at which `a`, `b` are units
and squares: `sa² ≡ a`, `sb² ≡ b (mod p)`. -/
def checkSplit (p : ℕ) (a b : ℚ) (sa sb : ℕ) : Bool :=
  p != 2 && decide p.Prime && pInt p a && pInt p b && modP p a != 0 && modP p b != 0 &&
    decide ((sa : ZMod p) ^ 2 = modP p a) && decide ((sb : ZMod p) ^ 2 = modP p b)

/-! ## Statements for sign-off -/

/-- **Q1 (the checks give the fields).** -/
theorem checkBQ_fact_a (h : checkBQ a b = true) : Fact (¬ IsSquare a) := by
  sorry

/-- **Q1.** -/
theorem checkBQ_fact_b [Fact (¬ IsSquare a)] (h : checkBQ a b = true) :
    Fact (¬ IsSquare (⟨b, 0⟩ : QF a)) := by
  sorry

/-- **Q2 (the checks are exact).** `checkBQ` holds iff `a`, `b`, `a·b` are non-squares, and then
`b` is a non-square in `ℚ(√a)`: a rational `b` is a square in `ℚ(√a)` iff `b` or `a·b` is a
square in `ℚ`. -/
theorem checkBQ_iff : checkBQ a b = true ↔ ¬ IsSquare a ∧ ¬ IsSquare b ∧ ¬ IsSquare (a * b) := by
  sorry

theorem isSquare_cast_iff [Fact (¬ IsSquare a)] :
    IsSquare (⟨b, 0⟩ : QF a) ↔ IsSquare b ∨ IsSquare (a * b) := by
  sorry

/-- **Q3 (degree 4).** -/
theorem BQ.finrank [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Module.finrank ℚ (BQ a b) = 4 := by
  sorry

/-- **Q4 (the lift).** `BQ.lift` sends `√a ↦ ra`, `√b ↦ rb` and is injective. -/
theorem BQ.lift_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {A : Type} [Field A] [CharZero A] (ra rb : A) (ha : ra * ra = (a : A))
    (hb : rb * rb = (b : A)) :
    BQ.lift ra rb ha hb BQ.ωa = ra ∧ BQ.lift ra rb ha hb BQ.ωb = rb ∧
      Function.Injective (BQ.lift ra rb ha hb) := by
  sorry

/-- **Q5 (embeddings into `C`).** Every algebraically closed field of characteristic 0 receives
`BQ a b`. -/
theorem BQ.exists_embed [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) := by
  sorry

/-- **Q6 (embeddings into `ℚ_p` at a degree-1 prime).** A checked split prime gives a ring hom
`ι : ℚ(√a, √b) → ℚ_p` with `ι(√a) ≡ sa`, `ι(√b) ≡ sb`, under which an element with `p`-integral
coordinates has `‖ι z‖ ≤ 1`, and `‖ι z‖ < 1` exactly when its reduction is 0. -/
theorem checkSplit_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :
    ∃ ι : BQ a b →+* ℚ_[p], ∃ ta tb : ℤ_[p],
      ι BQ.ωa = ta ∧ ι BQ.ωb = tb ∧ PadicInt.toZMod ta = sa ∧ PadicInt.toZMod tb = sb ∧
      ∀ z : BQ a b, pIntBQ p z = true →
        ‖ι z‖ ≤ 1 ∧ (‖ι z‖ < 1 ↔ redBQ p sa sb z = 0) := by
  sorry

/-- **Q7 (reduction is a ring hom on `p`-integral elements).** -/
theorem redBQ_mul {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true)
    {y z : BQ a b} (hy : pIntBQ p y = true) (hz : pIntBQ p z = true) :
    pIntBQ p (y * z) = true ∧ redBQ p sa sb (y * z) = redBQ p sa sb y * redBQ p sa sb z := by
  sorry

/-- **Q8 (M2-I over `BQ`).** ADR 0018's `ConstCoords` gives `Algebra.IsAlgebraic ℚ (BQ a b)`
(its instance `constCoords_isAlgebraic`), so K17 applies with `K = BQ a b`. -/
theorem BQ.isAlgebraic [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Algebra.IsAlgebraic ℚ (BQ a b) := by
  sorry

end Risch
```

## Appendix B: the tests (`~/scratch/adr21/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0021 draft: tests (Appendix B; compiled appended to Appendix A) -/

namespace Risch.BQTests
open Risch Risch.Tor

/-! ## The checks (B2): non-squares and independence -/

-- honest: ℚ(i, √2), ℚ(i, √3), ℚ(i, √5) (the trig consumer), ℚ(i, √−2) (= ℚ(i, √2))
#guard checkBQ (-1) 2 && checkBQ (-1) 3 && checkBQ (-1) 5 && checkBQ (-1) (-2)
-- honest: ADR 0020's five milestone-2 fields (problems A–E)
#guard checkBQ (-35) (-6) && checkBQ (-35) (-34) && checkBQ (-35) 11 && checkBQ (-6) 10 &&
  checkBQ 6 34
-- rationals with square-free parts and denominators
#guard checkBQ (2/3) (5/7) && checkBQ (-1/2) (3/4)
-- negative: `a` a square (1, 4/9, 0)
#guard !checkBQ 1 2 && !checkBQ (4/9) 2 && !checkBQ 0 2
-- negative: `b` a square (1/4, 0)
#guard !checkBQ (-1) (1/4) && !checkBQ (-1) 0
-- negative: dependent, `a·b` a square: ℚ(√2) = ℚ(√8), ℚ(i) = ℚ(√−4), ℚ(√3) = ℚ(√(1/3)), b = 1/a
#guard !checkBQ 2 8 && !checkBQ (-1) (-4) && !checkBQ 3 (1/3) && !checkBQ (-1) (-1) &&
  !checkBQ (3/4) 3
-- non-canonical encodings: the same field written with a square factor passes
#guard checkBQ (-4) 8 && checkBQ (-9/4) (2/9)
#guard ratNonSquareB (-1) && ratNonSquareB 2 && !ratNonSquareB (9/4) && !ratNonSquareB 0 &&
  ratNonSquareB (2/9) && ratNonSquareB (8/9) && ratNonSquareB (4/3)

/-! ## The field (B1): sanity over `ℚ(i, √2)` -/

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance fb2 : Fact (¬ IsSquare (⟨2, 0⟩ : QF (-1))) := checkBQ_fact_b (by decide +kernel)

abbrev L := BQ (-1) 2
def i' : L := BQ.ωa
def r2 : L := BQ.ωb
#guard i' * i' == -1
#guard r2 * r2 == 2
#guard (i' * r2) * (i' * r2) == -2
#guard i' * r2 == BQ.mk4 0 0 0 1
#guard i' != r2 && i' * r2 != 0 && r2 != 1
/-- `ζ₈ = (1 + i)/√2`, a primitive 8th root of unity (in `ℚ(i, √2)`, not in `ℚ(i)`). -/
def ζ8 : L := (1 + i') / r2
#guard ζ8 ^ 2 == i'
#guard ζ8 ^ 4 == -1
#guard ζ8 ^ 8 == 1
#guard ζ8 != 1 && ζ8 ^ 2 != 1
-- inverses: a nonzero element with all four coordinates nonzero
def w : L := BQ.mk4 1 2 3 (-5)
#guard w * w⁻¹ == 1
#guard w⁻¹ * w == 1
#guard (0 : L)⁻¹ == 0
#guard (w + 1) * (w - 1) == w * w - 1
#guard BQ.coords4 w == ![1, 2, 3, -5]
#guard BQ.coords4 (w * w⁻¹) == ![1, 0, 0, 0]
#guard BQ.coords4 ((3/7 : ℚ) • w) == ![3/7, 6/7, 9/7, -15/7]
#guard ConstCoords.coords ((3/7 : ℚ) * w) == ![3/7, 6/7, 9/7, -15/7]
#guard ConstCoords.dim L == 4
-- `Algebra.IsAlgebraic ℚ (BQ a b)` by ADR 0018's instance (Q8 holds by instance search)
example : Algebra.IsAlgebraic ℚ L := inferInstance

/-! ## Degree-1 primes (B5): ADR 0020's certificate primes -/

#guard checkSplit 29 (-35) (-6) 9 9
#guard checkSplit 71 (-35) (-34) 6 26
#guard checkSplit 79 (-35) 11 26 13
#guard checkSplit 53 (-6) 10 10 13
#guard checkSplit 5 6 34 1 2
-- the other roots
#guard checkSplit 29 (-35) (-6) 20 20 && checkSplit 5 6 34 4 3
-- negative: p = 2; p not prime; p ∣ a; a wrong root; b a non-residue; p ∣ den
#guard !checkSplit 2 (-1) 3 1 1
#guard !checkSplit 9 (-35) (-6) 1 0
-- p = 9 with both roots valid mod 9 (−35 ≡ 1, 13 ≡ 4): only primality rejects it
#guard !checkSplit 9 (-35) 13 1 2
#guard !checkSplit 5 (-35) (-6) 0 2
#guard !checkSplit 29 (-35) (-6) 8 9
#guard !checkSplit 29 (-35) (-6) 9 8
#guard !checkSplit 7 (-1) 2 0 3
#guard !checkSplit 5 (6/5) 34 1 2
-- ℚ(i, √2): 17 splits completely (17 ≡ 1 mod 8); 3 does not (−1 a non-residue)
#guard checkSplit 17 (-1) 2 4 6
#guard !checkSplit 3 (-1) 2 1 1

/-! ## Reduction (B5) -/

#guard pIntBQ 17 w && redBQ 17 4 6 w == (1 + 2 * 4 + 3 * 6 - 5 * 4 * 6 : ZMod 17)
#guard redBQ 17 4 6 (i' - 4) == 0 && redBQ 17 4 6 (r2 - 6) == 0
#guard redBQ 17 4 6 (1 : L) == 1 && redBQ 17 4 6 (0 : L) == 0
-- `p` in a denominator: not `p`-integral (the reduction is then meaningless)
#guard !pIntBQ 17 (BQ.mk4 (1/17) 0 0 0 : L) && !pIntBQ 17 (BQ.mk4 0 0 0 (2/17) : L)
#guard pIntBQ 17 (BQ.mk4 (1/3) 0 0 (2/5) : L)
-- multiplicativity (Q7) on samples
def y : L := BQ.mk4 (2/3) (-1) 5 7
#guard redBQ 17 4 6 (y * w) == redBQ 17 4 6 y * redBQ 17 4 6 w
#guard redBQ 17 4 6 (ζ8 * w) == redBQ 17 4 6 ζ8 * redBQ 17 4 6 w
-- a forged root: with `sa = 5` (5² ≢ −1) multiplicativity fails on `i'·i'`
#guard redBQ 17 5 6 (i' * i') != redBQ 17 5 6 i' * redBQ 17 5 6 i'

/-! ## The M2-I consumer: `integrateK` over `ℚ(i, √2)` (path test; the producer's `G` a stand-in) -/


section M2I
open Risch.M2I
abbrev E := ExprK L
def X : E := .x
def I : E := .cst i'
def R2 : E := .cst r2
def q (r : ℚ) : E := .cst (r : L)
def dv (u v : E) : E := .mul u (.inv v)
def sub (u v : E) : E := .add u (.neg v)
/-- `θ = e^{i√2 x}`; `cos(√2 x) = (θ + θ⁻¹)/2`, `sin(√2 x) = (θ − θ⁻¹)/(2i)`. -/
def θ : E := .exp (.mul (.mul I R2) X)
def θi : E := .exp (.neg (.mul (.mul I R2) X))
def cosE : E := dv (.add θ θi) (q 2)
def sinE : E := dv (sub θ θi) (.mul (q 2) I)
def kind {e G : E} : IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {m}"
-- `∫ cos(√2 x) = sin(√2 x)/√2`
#guard kind (integrateK cosE (dv sinE R2)) == "integral"
-- forged: without the `1/√2`
#guard kind (integrateK cosE sinE) == "refused: the identity G′ = e fails"
-- forged: `√2 ↦ −√2` in `G` only (the conjugate over ℚ(i))
#guard kind (integrateK cosE (dv sinE (.neg R2))) == "refused: the identity G′ = e fails"
-- the κ rule over `L` (report kinds; the run refuses every report): `ζ₈` is a root of unity,
-- found by `rouBound L = 34`
#guard isRootOfUnityB (rouBound L) ζ8 && !isRootOfUnityB (rouBound L) (1 + r2)
end M2I

end Risch.BQTests
```
