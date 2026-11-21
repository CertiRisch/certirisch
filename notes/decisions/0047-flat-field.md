# ADR 0047: the flat multivariate field `FQ k` for `ℚ(c₀, …, c_k)`

**Status:** design draft v0.1 (2026-11-20): v0 plus the lead's decisions on v0 and the benchmarks run before the Lean draft (§ "Benchmarks before the Lean draft"). Nothing signed off. **v0.2: decision 4 (a) measured and failed trigger 3; stopped before switching to (b), with a measured estimate (§ "Decision 4 (a), measured").**
The Lean draft (Appendix A) and the full pre-sign-off checklist (`--strict-listings`) are the next
step, against this design. Reserved in `RESERVED.md` (`03dedfcb`).

**Requested by the lead (2026-11-20):** "the flat multivariate field for ℚ(c…) is the next ADR after
this one [ADR 0044], before S2b", with the evidence:
- ADR 0044's L-5 measurements;
- the second account's benchmark spike (`~/scratch/flatfield-spike/REPORT.md`; branch
  `spike/flatfield`, `410a35d6`, not for merge).

**The lead's design to adopt:**
- equality by cross-multiplication, so only ring operations are proved;
- the gcd an unchecked simplifier whose output is verified by multiplying back (rule 9c inside the
  arithmetic), so multivariate gcd correctness needs no proof.
- **Record the boundary:** 15 entries time out even with numeric parameters (the tower's cost),
  which caps the reach near 394 of 409; a better gcd might add up to 32.
- **State** that the same field serves S2b's exp towers.

## Summary

1. **The problem.** ADR 0044's front end answers 74 of the 484 written log-only parametric Rubi
   entries, and none of the 409 with three or more parameters, because `QT k` (ADR 0039 D4) is
   `k + 1` nested fraction fields.
   - **Per field operation it costs about 40× more per added parameter:** 7.5 µs at 1 parameter,
     295 µs at 2, 11.6 ms at 3 (the spike's counted runs).
   - **The run's operation counts barely change with `k`.**
   - **Projections:** ≈ 25 min per 3-parameter entry, ≈ 16 h at 4, ≈ 27 days at 5. 290 of the 409
     have 8–9 parameters.
2. **The flat field `FQ k`:** an element is `n / d` with `n, d ∈ ℤ[c₀, …, c_k]` (CompPoly's
   computable sparse `CPoly.CMvPolynomial (k+1) ℤ`, `d ≠ 0`).
   - **Equality is decided by cross-multiplication** (`n₁·d₂ = n₂·d₁`), so `FQ k` is a quotient of
     pairs, and its laws need only CompPoly's ring operations, which are proved
     (`CPoly.polyRingEquiv : CMvPolynomial n R ≃+* MvPolynomial (Fin n) R`).
   - **The gcd is an untrusted simplifier.** Its candidate `g` and cofactors are accepted only if
     `g·n' = n` and `g·d' = d` (multiplying back), so a wrong or weak gcd costs only speed.
3. **The spike's evidence** (the same run, `integrateP buildS`, with `K := FQ k`; compiled, 120 s,
   no lock, a saturated machine):
   - **Coverage:** 436 of 484 answered (163 `integral`, 273 `notElementary`); **362 of the 409**
     with 3+ parameters (nested: 0); 375 at 600 s.
   - **Agreement:** every one of 449 answers agrees with Rubi's kind; all 74 nested answers
     reproduced.
   - **Cost:** per operation ~0.5 µs at every `k`; median answer 0.17 s.
4. **The boundary, recorded:**
   - **Tower-bound:** 15 of the 409 time out even with every parameter replaced by a number. All are
     two-log towers, consistent with L-5's `log x · log(x + c)`. **No constant field reaches them,
     so the reach is capped near 394 of 409.**
   - **gcd-bound:** 32 answer numerically but time out flat at 120 s (24 at 600 s). They are
     9-parameter entries where the naive primitive-PRS gcd dominates. **A better gcd (Zippel's
     sparse interpolation, or a modular gcd) might add up to 32.** Under this design it stays
     untrusted, so it adds no proof.
5. **S2b.** The same field serves S2b's exp towers over `ℚ(c)`: the ~14,000 parametric exp entries
   would hit the same nested arithmetic over `QT 7`/`QT 8`. With `FQ k` in place, S2b's estimate
   and reach measurement should assume `FQ k`, not `QT k`.
6. **The one design point that needs care: `ConstSpan` over a quotient (decision 1).**
   - **Why it arises.** ADR 0039's `ConstSpan` (D1, signed off) gives each finite family `F` a width
     and a frame `K → Fin width → ℚ`, linear and injective on `F`'s span. Over a quotient these must
     be functions of the elements, not of the chosen representatives. The spike's frame cleared
     denominators of representatives, which was well defined there only because its forms were
     canonical (gcd-reduced, so the gcd was trusted).
   - **What is proposed** keeps "no gcd proof":
     - **a basis by independence tests:** a greedy maximal `ℚ`-independent subfamily `B` of `F`;
     - **coordinates relative to `B`:** computed on cleared numerators (multiplying by the other
       denominators: ring operations only, no division), with the existing exact solver
       `Linear.solveArr` over `ℚ` (sound and complete, as in `spanQS_spec`).
   - **Why it is well defined.** Coordinates relative to an independent family are unique, and
     independence is a property of the elements. So the width (`|B|`) and frame are independent of
     representatives, and they lift through the quotient.

## The lead's decisions on v0 (2026-11-20)

1. **`ConstSpan` via (a).** A `ℚ`-basis by independence tests, and unique coordinates on cleared
   numerators (ring operations and `Linear.solveArr` only). Independence of the representatives is
   proved from uniqueness.
2. **`FQ k` beside `QT k`,** with an `FQ` version of S7, so that ADR 0044's independent-values
   statement carries over.
3. **The gcd:** the spike's simple gcd now (untrusted, checked by multiplying back); a faster one
   later, as a proof-free change.

## Benchmarks before the Lean draft (2026-11-20; stop trigger 3)

**Setup.** A detached scratch worktree `~/scratch/wt-ffbench` at the spike's commit `410a35d6`
(never committed), with two variants in `Scripts/FlatSpike/FlatQ.lean`:
- **`FQX`:** the plain production design. Pair operations `(n₁d₂ + n₂d₁, d₁d₂)` and `(n₁n₂, d₁d₂)`,
  each followed by the untrusted gcd simplifier, accepted only if multiplying back reproduces `n`
  and `d`. Equality by cross-multiplication `n₁·d₂ = n₂·d₁`. No canonical form is relied on.
- **`FQXH`:** the same, with the spike's Henrici-style operations (gcds of the cross pairs), every
  division by an untrusted gcd checked by multiplying back, falling back to the plain operation.

Both use the spike's sparse recursive polynomials `RP`. The run is ADR 0044's `integrateP buildS` on
the 484 written entries, at 120 s per entry, under proclimit, nice 19, no lock. The machine was
shared, with load 10–21.

| field | answered (of 484) | 3+ parameters (of 409) | per entry against `FQ` | Rubi disagreements |
|---|---|---|---|---|
| the spike's `FQ` (canonical, structural equality; re-run beside `FQXH`) | 436 | 362 | — | 0 |
| **`FQXH`** (cross-multiplication, verified Henrici) | **429** | **355** | median 1.20×, p90 2.14× | 0 |
| `FQX` (cross-multiplication, plain operations) | 422 | 348 | median 1.12×, p90 2.81× | 0 |

- **Agreement:** every `FQXH` answer agrees with `FQ`'s kind, and no run failed.
- **What `FQXH` loses:** the 7 entries answered by `FQ` alone have 8–9 parameters.
- **Stop trigger 3** (at least 350 of the 409, at most 2× slower per entry): **met by `FQXH`**, 355
  and 1.20×. Plain operations (`FQX`, 348) miss it narrowly. **So the draft adopts Henrici-style
  operations;** they are compatible with the design, since every gcd division is verified.

**The polynomial ring: CompPoly's `CMvPolynomial` is too slow.** v0 assumed `CPoly.CMvPolynomial`,
because its ring operations are proved (`polyRingEquiv`). Microbenchmark: 5 products of `p^d·q^d` in
9 variables, compiled, in one process.

| `d` | `RP` (spike) | `CMvPolynomial` | `CMvPolynomial`, equality of two products |
|---|---|---|---|
| 1 | 0 ms | 1 ms | 0 ms |
| 2 | 3 ms | 187 ms | 76 ms |
| 3 | 46 ms (20,116 terms) | 14,032 ms | 5,501 ms |

That is 60–300× slower. Its representation is a `Std.ExtTreeMap` from monomial vectors.

**A proved alternative: nested univariate `CPolynomial`** (`ℤ[c₀][c₁]…[c_k]`, CompPoly's univariate
ring, used throughout `Risch` as `Poly`; ring operations proved through its equivalence with
Mathlib's `Polynomial`). This is a polynomial ring with one fraction at the top, unlike `QT k`, which
has fraction fields at every level. At 3 variables, 20 products:

| `d` | nested `CPolynomial` | `RP` |
|---|---|---|
| 2 | 1 ms | 0 ms |
| 4 | 8 ms | 4 ms |
| 6 | 38 ms | 15 ms |
| 8 | 171 ms | 71 ms |

- **Cost:** about 2–2.5× `RP`.
- **Not yet measured:** 9 variables, where the dense levels may cost more, and the run end to end.
- **An engineering point:** chained `abbrev` levels fail instance synthesis at depth 4 (`Semiring P4`),
  so the type needs a recursive definition with instances by induction on `k`.

## Decision 4 (a), measured (the lead, 2026-11-20: "first run the end-to-end FQXH benchmark over it … specifically measure the 8–9-parameter entries … If it fails, stop and report before switching to (b), with a measured estimate of the spike polynomials' correctness proofs")

**`FQN k`.** `FQXH`'s design over nested univariate `CPolynomial`:
- `NP 0 = ℤ`, `NP (j+1) = CPolynomial (NP j)`, by recursion on a bundle of the carrier and its
  instances. This avoids the depth-4 instance failure of chained `abbrev`s.
- The ring operations are CompPoly's.
- The gcd is the spike's, through conversions to `RP` and back, untrusted, every division checked by
  multiplying back in `NP`.

Same run, 484 entries, 120 s, 6 jobs, no lock (`0047-bench/flatn120.jsonl`):

| parameters | entries | `FQXH` | `FQN` |
|---|---|---|---|
| 1 | 56 | 56 | 56 |
| 2 | 19 | 18 | 18 |
| 3 | 47 | 46 | 46 |
| 4 | 40 | 31 | 30 |
| 5 | 14 | 13 | 13 |
| 6 | 9 | 6 | 6 |
| 7 | 9 | 9 | 9 |
| **8** | 141 | 140 | **124** |
| **9** | 149 | 110 | **82** |
| **all** | 484 | 429 | **384** |
| **3+ parameters** | 409 | 355 | **310** |

- **Agreement:** 0 Rubi disagreements, 0 kind mismatches against `FQXH`, 0 failed runs.
- **Per entry against `FQXH`:** median 38×, p90 105×; 71× at 8 parameters, 98× at 9.
- **Trigger 3 fails:** 310 < 350, and far more than 2× slower.

**Where the time goes** (counted runs on `P-3.3-18`, 3 parameters, the same operation counts;
`0047-bench/prof_n.out`, `prof_x.out`):

| | `FQXH` (`RP`) | `FQN` (nested `CPolynomial`) |
|---|---|---|
| `mul`, 57,298 calls | 14 ms | 1,216 ms |
| `eq` (cross-multiplication), 99,194 calls | 2 ms | 262 ms |
| `add`, 63,731 calls | 1 ms | 143 ms |
| gcd, with its conversions | 4 ms | 423 ms |
| conversions `NP ↔ RP` | — | 378 ms |

- **The conversions are about a quarter of the cost.** The rest is the nested ring's own
  per-operation cost on these small, many-variable polynomials: `eq`, a product and a comparison in
  `NP`, is 130× `RP`'s. The microbenchmark's 2–2.5× was for large products at 3 variables; the
  run's operands are small and spread over many levels.
- **A native `NP` gcd would remove only the conversions**, so (a) would still fail.

## Decision 4 (b): a measured estimate of the spike polynomials' correctness proofs

**The pilot** (`0047-bench/Pilot.lean`, 69 lines; compiled clean, no `sorry`, within a short time
box):
- `RP` as a total inductive (the spike's operations are `partial def`s, which cannot be reasoned
  about);
- its denotation into Mathlib's `MvPolynomial ℕ ℤ`;
- **`neg` proved correct**: `den (neg x) = -den x`, by mutual structural recursion;
- **the sorted-term merge at the heart of `add` proved correct** for any coefficient adder that is
  (`denT_addT`, well-founded on the lists' lengths).

Each went through on the first compile. So denotation-homomorphism proofs for this representation
are routine.

**What (b) needs in full, estimated from the pilot:**

| part | raw lines |
|---|---|
| total versions of `RP`'s operations (`lvl`, `terms`, `mkP`, `add`, `neg`, `scale`, `mul`, `npow`); `divExact` and `gcd` stay untrusted, since every result is checked by multiplying back | 150–250 |
| homomorphism proofs: `add` with different top variables, `mul` by distributing terms, `npow` | 200–400 |
| a well-formedness invariant (strictly decreasing exponents, nonzero coefficients, coefficients in lower variables), preserved by every operation | 250–500 |
| **zero-test completeness:** a well-formed `x` with `den x = 0` is `c 0` (by a degree or coefficient argument in the top variable). This is the hardest part; with it, `DecidableEq` by cross-multiplication is sound and complete | 150–400 |
| the bridge to `MvPolynomial (Fin (k+1)) ℤ` and to `FractionRing` (for `FQ k`'s `Field` and F-S5) | 50–150 |
| **total for (b)** | **800–1,700 → × 1.2: 950–2,050** |

**What (b) means for the ADR.**
- **The whole ADR:** about 2,700–5,300 raw. That is (b)'s 950–2,050 plus v0's other parts: the
  quotient, the field, `ConstSpan`, F-S5, the tests and the corpus record, 1,500–2,950 before the
  1.2 factor, now less the "proved ring" assumption.
- **Stop triggers:** stop trigger 1 (3,500) would need raising.
- **Not measured: whether total definitions keep the spike's speed.** Well-founded recursion compiles
  normally, and `@[implemented_by]` can keep the spike's `partial` code with a proved equation. A
  rerun of `FQXH` over the total versions belongs in the Lean draft (trigger 3 again).

## The lead's decision on v0.2 (2026-11-20)

- **Decision 4: (b).** The spike's polynomials with their own correctness proofs: total definitions,
  the `MvPolynomial` meaning, the well-formedness invariant, zero-test completeness, the bridge to
  `FractionRing`. The gcd and exact division stay untrusted, checked by multiplying back.
- **Stop trigger 1 raised from 3,500 to ~5,500 raw.** The reason: the polynomial ring's proofs are
  now this ADR's (950–2,050 lines, measured by the pilot). v0 assumed CompPoly's proved
  `CMvPolynomial`, which is 60–300× too slow, and nested `CPolynomial` failed trigger 3.
- **No `@[implemented_by]`** (unverified compiled code). If the total definitions are too slow, each
  gets a fast implementation through `@[csimp]`, with its equality to the total definition proved,
  and those proofs counted.
- **Order:** first re-run `FQXH` with the total versions under trigger 3; then the Lean draft and the
  full checklist (`--strict-listings`); stop for the review brief.

## Total definitions, measured (trigger 3, 2026-11-21)

`FQT` (`0047-bench/FlatT.lean`): `FQXH` with `add`, `neg`, `scale`, `mul` and equality as **total**
definitions (structural or well-founded recursion; no `partial`, no `implemented_by`). The gcd and
exact division are the spike's, untrusted, every result checked by multiplying back with the total
operations. Run beside `FQXH` under the same load: 3 jobs each, 120 s, no lock.

| parameters | entries | `FQXH` (spike's `partial` operations) | `FQT` (total) |
|---|---|---|---|
| 1 | 56 | 56 | 56 |
| 2 | 19 | 18 | 18 |
| 3 | 47 | 46 | 46 |
| 4 | 40 | 31 | 31 |
| 5 | 14 | 13 | 13 |
| 6 | 9 | 6 | 6 |
| 7 | 9 | 9 | 9 |
| 8 | 141 | 141 | 141 |
| 9 | 149 | 110 | 110 |
| **all** | 484 | 430 | **430** |
| **3+ parameters** | 409 | 356 | **356** |

- The same entries answered, with 0 kind mismatches, 0 Rubi disagreements and 0 failed runs.
- Per entry, `FQT` takes the same time as `FQXH`: median 1.00×, p90 1.25×.
- **Trigger 3 is met** (356 ≥ 350, about 1×). **No `@[csimp]` fast implementations are needed.**

## Decisions for the lead

1. **`ConstSpan` over the quotient:**
   - **(a) Recommended: basis by independence tests, with coordinates by the exact solver on cleared
     numerators.** Well-definedness from the uniqueness of coordinates; no gcd proof.
   - **(b) Canonical forms instead of a quotient.** Reduce by the untrusted gcd and certify
     coprimality per operation with a resultant-Bezout certificate: `A·n' + B·d' = r` with `r` free
     of one variable, recursively on contents. Then `=` is structural and the frame is the spike's.
     This needs a coprimality-certificate soundness proof (UFD arguments), and certificates may be
     large: their cost is unmeasured.
   - **(c) Change `ConstSpan`** (signed off, ADR 0039 D1) to allow a frame that depends on a chosen
     presentation. Not recommended: it reaches into S2's signed-off statements.
2. **Where `FQ k` replaces `QT k`.**
   - **(a) Recommended: beside it.** `FQ k` is a new `ConstSpan` field. ADR 0044's front end is
     generic in `K`, so it runs over `FQ k` unchanged. ADR 0044's P-S9 (independent values,
     through `evalQT_exists`) gets an `FQ` analogue, `evalFQ_exists`, via `FQ k ≃+* FractionRing
     (MvPolynomial (Fin (k+1)) ℚ)`. `QT k` and its proved results (S7, S11, F5's bridge) stay as
     they are.
   - **(b) Replace `QT k`.** This re-proves ADR 0039 M4's `QT`-specific results; not recommended.
3. **The gcd.** The spike's naive primitive PRS (untrusted, as decided), or a sparse/modular gcd
   now (+ up to 32 entries). Recommended: the PRS now, and a better gcd as a later, proof-free
   change, since it is untrusted.

4. **The polynomial ring (new, from the benchmark; it decides the Lean draft's core type).**
   - **(a) Recommended: nested univariate `CPolynomial` over `ℤ`** (proved ring operations; 2–2.5×
     `RP` at 3 variables). First, an end-to-end benchmark of `FQXH` over it on the 484 entries,
     with a recursive type `NP k` and instances by induction. Expect a reach between `FQXH`'s 355
     and the nested `QT`'s 0, probably near the former. Stop trigger 3 applies again.
   - **(b) The spike's `RP` with its own correctness proofs** (sparse recursive add, mul, neg
     against `MvPolynomial`). The fastest, but new proof work, likely 800–1,500 lines; the estimate
     grows accordingly.
   - **(c) CompPoly's `CMvPolynomial`.** Proved, but 60–300× slower than `RP`. Not viable.

## Definitions for sign-off (to be written as Lean in Appendix A)

| | name | what |
|---|---|---|
| F-D1 | `FQpair k` | `(n, d)` over the polynomial ring of decision 4 (v0: `CMvPolynomial (k+1) ℤ`, now ruled out), `d ≠ 0` |
| F-D2 | `FQ k` | the quotient of `FQpair k` by `n₁·d₂ = n₂·d₁`; `DecidableEq` from `Quotient.decidableEq` and `CMvPolynomial`'s `DecidableEq` |
| F-D3 | `FQ.add`, `mul`, `neg`, `inv`, `zero`, `one` | pair operations lifted to the quotient (`inv` of zero is zero, as in Mathlib) |
| F-D4 | `simp` (untrusted) | the gcd simplifier: candidate `g`, cofactors `n'`, `d'`; accepted iff `g·n' = n`, `g·d' = d` and `d' ≠ 0`, else the pair unchanged; applied after `add` and `mul` (it preserves the class by a ring identity) |
| F-D5 | `FQ.toFrac` | `FQ k → FractionRing (MvPolynomial (Fin (k+1)) ℤ)`, `n/d ↦ φ n / φ d` through `CPoly.polyRingEquiv`; noncomputable, for proofs only |
| F-D6 | the `Field (FQ k)` instance | by `Function.Injective.field` along `FQ.toFrac` (injective by cross-multiplication) |
| F-D7 | the `ConstSpan (FQ k)` instance | decision 1 (a): `width F = \|B\|` for the greedy independent subfamily `B`; `frame F a` = `a`'s coordinates relative to `B` when `a` is in `B`'s span, else `0` |
| F-D8 | `fvar k i` | the parameter `cᵢ` (`X i / 1`), as `cvar` for `QT k` |

**Sanity tests** (CLAUDE.md, definitions): `fvar k i ≠ fvar k j` for `i ≠ j`, `(c₀ + c₁)² ≠ c₀² + c₁²`,
`c₀/c₁ · c₁/c₀ = 1`, `(c₀² − c₁²)/(c₀ − c₁) = c₀ + c₁`, `2c₀/4c₁ = c₀/(2c₁)`, an element that is not a
rational number, the frame's injectivity on a dependent family (`{c₀, 2c₀}` has width 1), and the
spike's 6 unequal pairs as negative controls.

## Statements for sign-off (Appendix A)

| | statement |
|---|---|
| F-S1 | `FQ.toFrac` is injective and preserves the field operations (so F-D6 is lawful) |
| F-S2 | `simp` preserves the class, for **any** candidate the simplifier returns (rule 9c) |
| F-S3 | `ConstSpan`'s `frame_lin` and `frame_inj` for F-D7; the width and frame are independent of representatives |
| F-S4 | `CharZero (FQ k)` |
| F-S5 (`evalFQ_exists`) | for algebraically independent `γ : Fin (k+1) → C`, there is `κ : FQ k →+* C` with `κ (fvar k i) = γ i` (the `FQ` analogue of ADR 0039's S7, for ADR 0044's P-S9 over `FQ k`) |
| F-S6 | ADR 0044's P-S5–P-S9 at `K := FQ k`: instances of the generic statements, with P-S9 through F-S5 |

## Evidence

**The spike** (`~/scratch/flatfield-spike/REPORT.md`, branch `spike/flatfield` `410a35d6`; its field
laws are `sorry`, so it is a benchmark only):

| params | entries | nested `QT k` (120 s) | flat `FQ k` (120 s) | flat, more at 600 s | numerically tower-bound |
|---|---|---|---|---|---|
| 1 | 56 | 56 | 56 | 0 | 0 |
| 2 | 19 | 18 | 18 | 0 | 1 |
| 3–9 | 409 | 0 | **362** | 13 | **15** |
| **all** | **484** | **74** | **436** | **13** | 16 |

- **Per-operation cost:** nested 7.5 µs, 295 µs and 11.6 ms at 1, 2 and 3 parameters; flat
  ~0.5 µs at each.
- **One 3-parameter entry** (`Log[c(d + e x)]`): flat 83 ms; nested projected ≈ 25 min.

**ADR 0044's L-5** (compiled, nested `QT 0`):

| two-log integrand | answer, time |
|---|---|
| `log x / (x log(x + c))` | `notElementary` in 9 s |
| `log x + log(x + c)` | `integral` in 365 s |
| `log x · log(x + c)` | timeout at 1,500 s; the producer and checker took under 1 s each |

- **Two-log towers are tower-bound as well as field-bound.** That is consistent with the spike's
  15 numerically tower-bound entries, all two-log.
- **One parameter, nested:** the field's per-operation cost is low (7.5 µs), so what remains is the
  tower's operation count. A flat field will not make `log x · log(x + c)` fast.

**The reach this ADR would claim** (to be measured through Lean at the build, as ADR 0044's record):
- at least the spike's 436 of 484 at 120 s, if the cross-multiplication equality costs little;
- at most about 394 of the 409 three-or-more-parameter entries for any constant field.

**What cross-multiplication costs is unmeasured.** The spike's equality was structural (canonical
forms). Each `eq` becomes two multiplications (`eq` is ~1.7× `mul` in count), and unreduced
operands, where the simplifier fails, grow. **A benchmark of the quotient version on the spike's
corpus comes before the estimate is signed off** (stop trigger 3).

## Stages, estimate, stop triggers

Raw Lean lines, calibrated on S2 and ADR 0044 (ADR 0044 came in at 1,230 against 1,070–1,750):

| part | raw lines |
|---|---|
| F-D1–F-D4 (pairs, quotient, operations, the untrusted simplifier with its multiply-back check) | 250–450 |
| F-D5–F-D6, F-S1, F-S4 (`toFrac`, injectivity, preservation; the field by `Function.Injective.field`) | 300–600 |
| F-D7, F-S3 (`ConstSpan`: greedy basis, coordinates by `Linear.solveArr` on cleared numerators, uniqueness, well-definedness through the quotient) | 400–900 |
| F-S2 (the simplifier's class preservation) | 50–100 |
| F-S5 (`evalFQ_exists`) | 100–250 |
| tests, sanity tests, statement check | 300–500 |
| the corpus record over `FQ k` (`speccorpus` mode, driver) | 100–150 |
| **total** | **1,500–2,950 → × 1.2: 1,800–3,550** |

**Time:** 5–8 working days.

**Stop triggers:**
1. the running total passes 5,500 raw (raised from 3,500 by the lead, 2026-11-20: the polynomial ring's proofs are this ADR's, decision 4 (b));
2. F-S3 passes 1,200 lines;
3. the quotient version answers fewer than 350 of the 409 at 120 s, or more than 2× slower per
   entry than the spike (the measurement comes before the estimate is signed off);
4. any disagreement with Rubi's kind of answer (rule 14);
5. any signed-off body or statement edited (ADR 0039's `ConstSpan`, ADR 0044's definitions).

## Pre-sign-off checklist

To run on the Lean draft:
- the rule 9c table: the simplifier and the frame's solver are untrusted; everything is checked;
- degenerate settings: `k = 0`; zero numerators; `d` a constant; a simplifier returning a zero
  cofactor, a non-divisor, or `g = 0`;
- the mutation table from the shared harness with `--strict-listings`;
- failure sites, non-vacuity, and the statement check.

## Follow-ups (not in this ADR)

- **A better gcd** (sparse interpolation or modular; up to 32 entries; no proof, since it is
  untrusted).
- **S2b over `FQ k`** (its estimate and reach measured with `FQ k`).
- **The 15 tower-bound two-log entries:** the tower's own cost in `rischK₀` (the nested `Frac`
  levels of `LvlK`). This is not a constant-field question.
