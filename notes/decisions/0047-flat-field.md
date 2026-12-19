# ADR 0047: the flat multivariate field `FQ k` for `ℚ(c₀, …, c_k)`

**Status:** **signed off by the lead (2026-11-21), as draft v2; built on branch `adr47-build`
(every statement proved); trust base signed off (lead, 2026-11-21)** (§ "Build log"). Draft v1 (`852c6c75`) was
reviewed (`notes/reviews/2026-11-21-adr47.md`: no High, one Medium, four Low); v2 folds in the
findings (§ "Review resolutions"). The build is next. The history: v0 (design), v0.1 (benchmarks;
decision 4), v0.2 (decision 4 (a) measured, failed), (b) decided, total definitions measured, draft v1
(the Lean draft, the full checklist), v2. Reserved in `RESERVED.md` (`03dedfcb`).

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
2. **The flat field `FQ k`:** an element is `n / d` with `n, d ∈ ℤ[c₀, …, c_k]`, both this ADR's
   sparse recursive polynomials `SP` (decision 4 (b); P-D1), well-formed and in variables `≤ k`,
   `d ≠ 0`.
   - **Equality is decided by cross-multiplication** (`n₁·d₂ = n₂·d₁`, by `SP`'s zero test), so
     `FQ k` is a quotient of pairs. Its laws need only `SP`'s ring operations, which this ADR proves
     against `MvPolynomial ℕ ℤ` (P-S1–P-S4 proved in the draft; well-formedness and zero-test
     completeness, P-S5–P-S7, stated with plans).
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
     through `evalQT_exists`) gets an `FQ` analogue, `evalFQ_exists`, via an injective ring map
     `toFrac : FQ k → FractionRing (MvPolynomial (Fin (k+1)) ℤ)` (F-S1; v0 proposed an
     isomorphism with `FractionRing (MvPolynomial (Fin (k+1)) ℚ)`, which `evalFQ_exists` does not
     need: its plan uses only injectivity and `IsFractionRing.lift`). `QT k` and its proved results (S7, S11, F5's bridge) stay as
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

## Draft v2 (2026-11-21): the Lean draft

`~/scratch/adr47/Draft.lean`, 853 lines (v1: 821; v2 names the anonymous obligations, review L-2); tests `Tests.lean`, 122 lines. Copies are in
`notes/decisions/0047-draft/` and Appendices A and B. Compiled against `main` (`import Risch`): no
error.

### Definitions for sign-off (Appendix A)

| | name | what |
|---|---|---|
| P-D1 | `SP` | sparse recursive polynomials over `ℤ`: `c a`, or `p v ts` with `ts : List (ℕ × SP)` |
| P-D2 | `isZero`, `mkP` | the zero test; the normalizer (drops zero coefficients, collapses a lone constant term) |
| P-D3 | `neg`, `scale`, `add` (`add0`, `addT`), `mul` (`mulL`, `mulTT`, `mulTerm`) | the ring operations, **total** (structural or well-founded recursion; no `partial`, no `implemented_by`) |
| P-D5 | `den`, `den.denT` | the meaning in `MvPolynomial ℕ ℤ`: `p v ts ↦ Σ X_v^e·⟦a⟧` |
| P-D6, P-D7 | `varsBelow`, `WF`, `WFT` | the variable bound; well-formedness (strictly decreasing exponents, positive leading exponent, nonzero coefficients, coefficients in lower variables) |
| P-D8 | `lvl`, `terms`, `deg`, `lc`, `monoMul`, `sub`, `divExact`, `prem`, `content`, `gcd`, `prs`, `fuel` | the untrusted simplifier's arithmetic, **with fuel** (no `partial`); nothing about it is proved or needed |
| P-D9 | `bdB`, `wfB`, `wfTB` | the decidable checks on untrusted outputs |
| F-D0 | `denK` | the meaning in `MvPolynomial (Fin (k+1)) ℤ` |
| F-D1 | `PolyK k`, `FQpair k` | a well-formed polynomial in variables `≤ k` (proofs erased); a pair `n/d` with `d ≠ 0` |
| F-D2 | `FQpair.setoid`, `FQ k` | cross-multiplication; the quotient |
| F-D3 | `FQpair.mul`, `add` (Henrici's, falling back to `mulPlain`, `addPlain`), `neg`, `inv`, `zero`, `one`, `ofInt`, `ofRat`, `npow` | the pair operations |
| F-D4 | `accept`, `checkCandidate`, `checkedDiv`, `gcdK`, `mkPair`, `simp` | the untrusted simplifier and its checks: a candidate is used only if it passes `wfB`/`bdB` and multiplying back (`g·q − a` zero) |
| F-D5 | `relB`, `DecidableEq (FQ k)`, the operation instances | equality by the zero test of `n₁d₂ − n₂d₁`; the operations lifted with `Quotient.map`/`map₂` |
| F-D6 | `toFracR`, `toFrac`, `fieldAux`, `instField` | the map to `FractionRing (MvPolynomial (Fin (k+1)) ℤ)` (proofs only). **The `Field` instance is computable:** every data field is `FQ`'s own operation, and only the law fields come from `fieldAux` (`Function.Injective.field`), as proofs. A `#eval` confirmed it runs. Building it directly by `Function.Injective.field` made it noncomputable, which the run could not use |
| F-D7 | `cleared`, `coeffRows`, `solveLast`, `basisIdx`, `widthR`, `frameR`, `repsOf`, `widthQ`, `frameQ`, `frameF`, `instConstSpan` | decision 1 (a): representatives through `Quotient.finChoice`; each numerator times the other denominators; coefficient rows; a greedy basis by `Linear.solveArr`; coordinates relative to it. `widthQ`/`frameQ` lift `widthR`/`frameR` by F-S3a (with the proved helper `forall₂_ofFn`); the instance's fields are `widthQ`, `frameF`, `frame_lin'`, `frame_inj'`, with no anonymous obligation (review L-2) |
| F-D8 | `FQ.fvar` | the parameter `cᵢ` |

**Sanity tests** (Appendix B, all `#guard`s pass, 14.5 s with the draft):
- **Field identities:** `(c₀ + c₁)² = c₀² + 2c₀c₁ + c₁²`, `c₀/c₁ · c₁/c₀ = 1`, `(c₀² − c₁²)/(c₀ − c₁) = c₀ + c₁`,
  `2c₀/4c₁ = c₀/(2c₁)`, `(−c₀)/(−c₁)`, `c₀/(c₀ + c₁) + c₁/(c₀ + c₁) = 1`, `1/(1/(c₀c₁ + 1))`, a common factor,
  `0⁻¹ = 0`, `½ + ½ = 1`.
- **Not rational:** `c₀` differs from every small rational.
- **The spike's six unequal pairs**, as negative controls.
- **The polynomial operations:** a square expanded, and the zero test on `x − x`.
- **The checks on untrusted outputs:**
  - forged quotients rejected by multiplying back (`c₁`, `0`);
  - malformed candidates rejected by `wfB`/`bdB`: unsorted, a zero coefficient, leading exponent 0, a
    coefficient in the same variable, a variable beyond the bound;
  - honest controls accepted.
- **`ConstSpan`:**
  - widths: `{c₀, 2c₀}` 1, `{c₀, c₁}` 2, `{c₀, c₁, c₀ + c₁}` 2;
  - coordinates: `[3, 1]` for `3c₀ + c₁`; `[2, 1]` for `(2 + c₁)/c₀` against `{1/c₀, c₁/c₀}`, and the same
    for another representative `(2c₁ + c₁²)/(c₀c₁)`;
  - zero coordinates outside the span.
- **ADR 0044's front end over `FQ 0`:** the same answers as over `QT 0` (`x·log(cx)`, `1/log(cx)`,
  `log(x + c)/x`, `1/(x² + c)`, the exp refusal).

A deliberately false guard fails (checked), so the guards are live.

### Statements (Appendix A)

| | name | status |
|---|---|---|
| P-S1 | `den_mkP` (with `den_isZero`, `denT_filter`) | **proved** |
| P-S2 | `den_neg`, `den_scale` | **proved** |
| P-S3 | `den_add` (with `denT_add0`, `denT_addT`) | **proved** (mutual, well-founded) |
| P-S4 | `den_mul` (with `denT_mulL`, `denT_mulTT`, `denT_mulTerm`) | **proved** |
| P-S5 | `wf_add`, `wf_mul`, `wf_neg` | **proved** (build, 2026-11-21) |
| P-S6 | `den_eq_zero_iff` (zero-test completeness) | **proved** (build, 2026-11-21) |
| P-S7 | `bdB_sound`, `wfB_sound` | **proved** (`wfB_sound` at the build, 2026-11-21) |
| F-S0 | `setoid_iseqv`, `relB_iff` | **proved** (build, 2026-11-21) |
| F-S1a | `toFrac_wd` (`toFrac`'s lift obligation) | **proved** (build, 2026-11-21) |
| F-S1 | `toFrac_injective`, `toFrac_zero` … `toFrac_ratCast` (19), `add_resp`, `mul_resp`, `neg_resp`, `inv_resp` | **proved** (build, 2026-11-21) |
| F-S2 | `simp_equiv` | **proved** (build, 2026-11-21) |
| F-S3a | `widthR_resp`, `frameR_resp` (they discharge `widthQ`'s and `frameQ`'s lift obligations) | **proved** (build, 2026-11-21) |
| F-S3b, F-S3c | `frame_lin'`, `frame_inj'` (`ConstSpan`'s two laws for `widthQ`/`frameF`) | **proved** (build, 2026-11-21) |
| F-S4 | `charZero` | **proved** (build, 2026-11-21) |
| F-S5 | `evalFQ_exists` | **proved** (build, 2026-11-21) |

All proved statements use only `propext`, `Classical.choice` and `Quot.sound`.

**No anonymous obligations** (review L-2, v2): every `sorry` in the draft is the body of a named
statement in this table. `toFrac`, `widthQ`, `frameQ` and `instConstSpan` take their obligations
from `toFrac_wd`, `widthR_resp`, `frameR_resp`, `frame_lin'` and `frame_inj'`, so the build's
statement check (`Test/Adr47Statements.lean`, item 14) pins all of them.

### Reach through Lean (the draft's own `FQ k`, compiled)

ADR 0044's `integrateP buildS` over the draft's `FQ k`: a scratch `speccorpus` mode `paramff` in a
detached worktree at `main` (`~/scratch/wt-ffreach`, never committed), the 484 written entries,
120 s, 6 jobs, no lock.

| parameters | entries | nested `QT k` (ADR 0044) | `FQT` (spike, total) | **draft `FQ k`** |
|---|---|---|---|---|
| 1 | 56 | 56 | 56 | 56 |
| 2 | 19 | 18 | 18 | 18 |
| 3 | 47 | 0 | 46 | 46 |
| 4 | 40 | 0 | 31 | 31 |
| 5 | 14 | 0 | 13 | 13 |
| 6 | 9 | 0 | 6 | 6 |
| 7 | 9 | 0 | 9 | 9 |
| 8 | 141 | 0 | 141 | 141 |
| 9 | 149 | 0 | 110 | 118 |
| **all** | **484** | **74** | **430** | **438** |
| **3+ parameters** | **409** | **0** | **356** | **364** |

- **The draft answers 438:** 165 `integral`, 273 `notElementary`.
- **Agreement:** 0 Rubi disagreements, 0 kind mismatches against `FQT`, 0 failed runs.
- **Speed:** per entry 1.25× `FQT` (median), p90 2.50×; median answer 0.2 s.
- **Memory:** peak 975 MB, on `P-3.2.3-125` (4 parameters), which timed out. It is one of the spike's
  tower-bound two-log entries, so the memory is the tower's, not the field's. The next highest are
  439 and 386 MB, also timeouts. The median is 85 MB, the same as the spike's. All are well under
  the 6,144 MB cap.
- **Trigger 3 is met.**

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

**The reach, measured** (v0 left it to be measured; done before the estimate, stop trigger 3):
- **What cross-multiplication costs** was measured by the `FQXH`/`FQT` benchmarks (§ "Benchmarks
  before the Lean draft", § "Total definitions, measured"): 430 of 484, the same as the spike's
  structural equality, median 1.00×.
- **The draft's own `FQ k` through Lean** answers 438 of 484 and 364 of the 409 (§ "Reach through
  Lean"), 1.25× `FQT` per entry. The build's compiled corpus record re-measures it.
- **The ceiling** stays at about 394 of the 409 for any constant field (the 15 tower-bound
  entries).

## Stages, estimate, stop triggers

The draft (853 lines) holds every definition and statement. What remains is proofs, plus the
build's packaging:

| part | raw lines |
|---|---|
| the draft as written (definitions, statements, the proved polynomial homomorphisms) | 853 |
| P-S5 (well-formedness preservation) | 250–500 |
| P-S6 (zero-test completeness), P-S7 (`wfB_sound`) | 200–450 |
| F-S0–F-S2 (the setoid, the 23 `toFrac` and respect lemmas, the simplifier) | 300–600 |
| F-S3 (`ConstSpan`: coefficient extraction, the solver's specification, uniqueness) | 400–900 |
| F-S4, F-S5 | 100–250 |
| tests (split under 300 s), statement check, compiled corpus record | 400–650 |
| **total** | **2,502–4,202 → × 1.2: 3,000–5,040** |

This is inside stop trigger 1 as raised (5,500).

**Time:** 6–9 working days.

### For the build (review L-3, L-4)

- **P-S6 needs an auxiliary lemma** (L-3): `WF a ∧ varsBelow b a` ⇒ every monomial in `den a`'s
  support has exponent 0 at every variable `≥ b`. `varsBelow` bounds only the top variable, so it
  goes by induction through `WF`. It is inside P-S6's 200–450 lines.
- **P-S5's proofs need two things not stated as statements** (L-3):
  - `wf_mul` needs `scale`'s well-formedness for a nonzero factor (`mul` calls `scale`);
  - the list helpers (`addT`, `mulTT`, `mulTerm`, `add0`) need an invariant weaker than `WFT`:
    sorted, coefficients well-formed and bounded, **zeros allowed**, since only the final `mkP`
    removes zero coefficients.

  Neither changes a statement.
- **The gcd is untrusted for correctness but essential for cost** (L-4). A wrong gcd changes no
  class (the review's variants: only the simplification-quality guard fails). But a gcd that never
  divides, or fuel 0, leaves every pair unsimplified, and the tests then ran out of an 8 GB cap.
  So:
  - **the reach run is the regression test for any gcd change** (stop trigger 3 already measures it):
    a gcd change is merged only with a compiled reach run at least as good as the last record;
  - **the fuel (4096 per call) is a cost knob, not a correctness one:** exhaustion gives `none` or
    `1`, and the caller keeps the unsimplified pair, which is correct by F-S2 and the checks.

**Stop triggers:**
1. the running total passes 5,500 raw (raised from 3,500 by the lead, 2026-11-20: the polynomial
   ring's proofs are this ADR's, decision 4 (b));
2. F-S3 passes 1,200 lines;
3. the reach through Lean falls below 350 of the 409 at 120 s, or the run becomes more than 2×
   slower per entry than the spike (the draft: 364, 1.25×);
4. any disagreement with Rubi's kind of answer (rule 14);
5. any signed-off body or statement edited (ADR 0039's `ConstSpan`, ADR 0044's definitions).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage | input | witness or problem data |
|---|---|---|
| `FQpair.add`, `mul`, `simp` | the operands | data (the run's own values) |
| | the gcd candidate (`gcd`), the quotient (`divExact`) | **witnesses**, untrusted. Used only after `wfB`/`bdB` (`accept`) and multiplying back (`checkCandidate`); otherwise the plain operation |
| `relB` (`DecidableEq`) | the two pairs | data; decided by the zero test of `n₁d₂ − n₂d₁` (P-S6) |
| `instConstSpan` | the family, the element | data; the basis and coordinates are computed by `Linear.solveArr` and are unique (F-S3) |

Nothing cites a sub-problem.

### 2. Degenerate settings (machine-checked in Appendix B unless marked)

| setting | behaviour | where |
|---|---|---|
| `k = 0` (one parameter) | `FQ 0` | ADR 0044's front end over `FQ 0`, guarded |
| zero numerator, `0⁻¹` | `0`, `0⁻¹ = 0` | guarded |
| a constant denominator, rationals | `½ + ½ = 1` | guarded |
| a gcd candidate that is not a divisor, a zero quotient | rejected by multiplying back | forged-quotient guards |
| a malformed candidate (unsorted, a zero coefficient, leading exponent 0, a coefficient in its own variable, a variable beyond `k`) | rejected by `wfB`/`bdB` | guarded |
| exhausted fuel | `divExact` `none`, `gcd` `1`: no simplification | by construction |
| a dependent family in `ConstSpan` (`{c₀, 2c₀}`) | width 1 | guarded |
| another representative of the same element | the same coordinates | guarded (`(2c₁ + c₁²)/(c₀c₁)`) |
| an element outside the span | zero coordinates | guarded |

### 3. Honest-input controls

Each rejection has an honest control:
- the honest quotient `c₀·c₁ / c₁ = c₀` is accepted;
- a well-formed candidate is accepted;
- equal fractions compare equal (ten identities) alongside the six unequal pairs.

### 4. No unstated signatures

Every definition and statement is in Appendix A, and the unproved statements carry their plans.

### 5. Path coverage

- **The run over `FQ k`** is ADR 0044's `integrateP`, whose paths ADR 0044 covers; over `FQ 0` the
  tests reach `integral`, `notElementary` and the exp refusal.
- **Inside the field**, every branch of `mul`/`add` (Henrici accepted, fallback to plain, zero
  operands) is exercised by the corpus run (438 answers, `0047-bench`) and by the guards.

### 6. Stand-ins

None.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| an operation's result does not mean the operation of the meanings | `den_add`, `den_mul`, `den_neg`, `den_scale`, `den_mkP` |
| the zero test misses a zero (equality incomplete) | `den_eq_zero_iff`, `wf_add`, `wf_mul`, `wf_neg` |
| an untrusted gcd or quotient changes the element | `simp_equiv`, `wfB_sound`, `bdB_sound` |
| the field's operations disagree with the fraction field's | `toFrac_injective`, `toFrac_add`, `toFrac_mul`, `toFrac_inv` |
| cross-multiplication is not an equivalence | `setoid_iseqv` |
| an operation depends on the representative | `add_resp`, `mul_resp`, `neg_resp`, `inv_resp` |
| `ConstSpan`'s width or frame depends on the representative | `widthR_resp`, `frameR_resp` |
| `ConstSpan`'s frame is not linear, or not injective, on the family's span | `frame_lin'`, `frame_inj'` |
| `toFrac` depends on the representative | `toFrac_wd` |
| the parameters cannot be read at independent values (ADR 0044's P-S9 over `FQ k`) | `evalFQ_exists` |
| the field has positive characteristic | `charZero` |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

**Two earlier runs were lost to a runaway mutant (2026-11-21).**
- **What happened.** Both runs reached M10 and were then ended by the machine's global OOM killer,
  with the session itself, at 01:14 and 08:24. A `lean` process grew to ~118 GB (the lead, from
  `journalctl -k`).
- **The cause is M11** (`inv` without the swap). Each run's output file was last written at exactly
  those times, with M10's line, and M11 is the next mutant.
- **Rerun alone under a cap** (`systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0`,
  `timeout 900`): killed after 85 s, with **6 `#guard` failures** already printed (the field and
  `ConstSpan` guards it breaks). The runaway follows them, in the front-end guards: with a wrong
  inverse, `rischK₀`'s polynomial gcds over `FQ` do not terminate and their operands grow.
- **So M11 is caught by `#guard`s;** the cap only stops the runaway afterwards.
- **What changed:** every Lean compile in this ADR now runs under that cap, the harness included
  (the whole run in one capped scope). The scope needs `-p OOMPolicy=continue`: with systemd's
  default policy, one member hitting the cap stops the whole scope, harness and all. That happened
  once (exit 143 after M10). The two partial outputs are kept in
  `~/scratch/adr47/mutants_partial.out` and `mutants_run2_partial.out`.

**v1's run** (main's harness at `66ba4048`, inside an external 16 GB scope): exit 0, with M11 counted
as caught by the one `#guard` failure printed before the scope killed it. **The review (M-1) found
that this does not reproduce under `main`'s harness at `479d6305`** (rule 13, signed off 2026-11-21):
it caps every compile itself and ignores a stopped compile's partial output, so M11 is MEMORY, and
unlisted it makes the run exit 1.

**v2's run (the lead's choice (a), 2026-11-21).** `main`'s harness (`479d6305`, copied from
`origin/main` to `~/scratch/adr47/h/`), `--strict-listings`, `--memory-max 14336` inside a 16 GB
scope (as the review ran it). The spec (`notes/decisions/0047-draft/mutants.json`) is v1's plus:
- **M11 listed under `memory`,** with its reason: `inv` without the swap; the field-level guards
  fail first, then the front-end tests over `FQ 0` run `rischK₀` over a wrong inverse, whose
  polynomial gcds grow without bound.
- **The guards that fail first** (as for M7): `0047-draft/M11_capped_120s.out`, a capped compile of
  the mutant alone (`systemd-run … -p MemoryMax=16G -p MemorySwapMax=0 -- timeout 120 lake env lean
  M11.lean`), killed by the cap at 82 s. Before the kill it printed **6 `#guard` failures, all in
  the field's sanity section**: `c₀/c₁ · c₁/c₀ = 1`, `(c₀² − c₁²)/(c₀ − c₁) = c₀ + c₁`,
  `2c₀/(4c₁) = c₀/(2c₁)`, `c₀/(c₀ + c₁) + c₁/(c₀ + c₁) = 1`, `(c₁c₀ − c₀c₀)/(c₁ − c₀) = c₀`,
  `c₀/c₁ ≠ c₁/c₀`; a 7th, in `ConstSpan` (`fr [1/c₀, c₁/c₀] ((2c₁ + c₁²)/(c₀c₁)) = [2, 1]`), was cut
  off mid-message by the kill.
- **The proved helper `forall₂_ofFn`** (v2, review L-2) added to the helpers (16).

Command, from `~/scratch/adr47`:
`systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- nice -n 19
python3 -u h/mutate_common.py mutants.json --root ~/scratch/wt-adr44 --strict-listings
--memory-max 14336`. **Exit 0**, about 60 min (`~/scratch/adr47/mutants_main.out`, copied to
`0047-draft/mutants.out`):

```
memory cap (rule 13): 14336 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (13.0 s, peak 5323 MB)
M1 relB compares n1*n2 with d1*d2: 15 #guard failures, 0 other errors -> caught
M2 checkCandidate accepts every candidate: 2 #guard failures, 0 other errors -> caught
M3 wfB without the sortedness check: 1 #guard failures, 0 other errors -> caught
M4 bdB accepts every variable: 2 #guard failures, 0 other errors -> caught
M5 mkP keeps zero coefficients: 21 #guard failures, 0 other errors -> caught
M6 add0 drops y: 1 #guard failures, 1 other errors -> caught
M7 mulTerm multiplies exponents: timed out after 1801 s -> caught (timeout: the draft alone finished in 6.1 s; BASE 13.0 s)
M8 basisIdx keeps every index: 2 #guard failures, 0 other errors -> caught
M9 frameR reads the wrong coordinates (all zero): 7 #guard failures, 0 other errors -> caught
M10 Henrici mul with the wrong denominator: 10 #guard failures, 0 other errors -> caught
M11 inv without the swap: -> memory (hit the 14336 MB cap after 68 s; peak 14353 MB) (listed: inv without the swap: the field-level guards fail first (M11_capped_120s.out: 6 #guard failures in the field sanity section, `c0 / c1 * (c1 / c0) = 1` first, and a 7th in ConstSpan cut off by the kill), then the front-end tests over FQ 0 run rischK0 over a wrong inverse, whose polynomial gcds grow without bound: runaway evaluation, stopped by the rule-13 cap (lead, 2026-11-21))
M12 simp keeps the old denominator: 2 #guard failures, 0 other errors -> caught
summary: 11 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 1 caught by a timeout ['M7'], 0 listed inconclusive [], 0 unlisted inconclusive [], 1 listed memory ['M11'], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (12.9 s, peak 5343 MB)
P1 den reads a constant shifted by 1: 0 #guard failures, 8 other errors -> caught (proofs on)
P2 denT drops the power of the variable: 0 #guard failures, 2 other errors -> caught (proofs on)
P3 WF without nonzero coefficients: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 3 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
WARNING: 1 mutants caught only by a timeout ['M7']: add a value-level #guard that reaches each (as ADR 0039's XM20 fix did); exit status unchanged
exit 0
```

- **11 of 12 executable mutants are caught by `#guard`s, M7 by a timeout, and M11 is a listed
  memory result;** 3 of 3 meaning mutants are caught (proofs on). There are no survivors, no stale
  listings and no unlisted timeouts or memory results.
- **Every row other than M11 matches v1's,** including the `#guard` counts (the review's run gave
  the same).
- **BASE's peak is 5,323 MB,** a third of the cap.
- **What the runs found, and the tests added for it** (v1):
  - **M3** (`wfB` without its sortedness check) survived the first run: the only unsorted forgery
    also had leading exponent 0. A forgery that is unsorted with a positive leading exponent was
    added.
  - **M12** (`simp` keeping the old denominator) survived: no test exercised `simp` directly. Two
    guards were added: `simp` keeps the class of `c₀c₁/c₁`, and reduces it to `c₀/1`.
  - **P3's listing** (a `prop_survivor`) was stale: P3 is caught. It was removed.
- **M7 (`mulTerm` multiplying exponents) is caught by value-level `#guard`s,** though the harness
  counts it as "caught by a timeout".
  - The polynomial tests come first, with `c₀ · c₀ = c₀²`.
  - Under M7, that guard and the square-expansion guard fail within seconds
    (`0047-draft/M7_capped_120s.out`: a capped 120 s compile of the mutant, 2 `#guard` failures).
    The field guards after them then run away.
  - The harness does not credit `#guard` failures printed before a timeout or a memory stop, so the
    table says "caught by a timeout"; the guards themselves are value-level and early.
- **M11 (`inv` without the swap) is likewise caught by early `#guard`s before its runaway,** and is
  listed under `memory` (above).

### 9. Corpus reach

§ "Reach through Lean": the draft's own `FQ k` through ADR 0044's entry point, compiled.

### 10. Non-vacuity

`FQ k` is nonempty, and the meaning (ADR 0044's P-S5 at `K := FQ k`) is non-vacuous by ADR 0044's
P-S7, which is generic in `K`.

### 11. Routing conservativity

Not a routing change. ADR 0044's answers over `FQ 0` agree with those over `QT 0` on its test
integrands (guarded).

### 12. Negative controls are non-vacuous

The forged quotients are near honest ones: the divisor itself, and `0`. Each malformed candidate
differs from a well-formed one in exactly one condition.

### 13. Implementations of a level's questions

None.

### 14. Statement check in ci.yml

At the build: `Test/Adr47Statements.lean` with its negative control, in `fullsuite.sh` and
`ci.yml` in the same merge.

## Build log (2026-11-21; branch `adr47-build`)

**State: built; the trust base signed off by the lead (2026-11-21); merging through the gate.**

**Signed off by the lead (2026-11-21):** `Test/Adr47Statements.lean` (54 statements, the definition
pins), `scripts/test_adr47_statements.py`, the `fullsuite.sh` and `ci.yml` lines, lemma-map row
RISCH-0047-1.

| commit | content |
|---|---|
| `05f09d95` | `Risch/FF/Poly.lean` (part P), `Field.lean` (part F, F-S5, F-S2), `Span.lean` (F-D7, F-S3), imported from `Risch.lean`. Draft v2's definitions with their bodies unchanged (pinned by the statement check); **every statement proved**, no `sorry`; every declaration uses only `propext`, `Classical.choice`, `Quot.sound` (`check_axioms.sh`: passed, 24,333 declarations) |
| `f204608c` | `Test/Adr47.lean`: Appendix B, with narrow imports (`Risch.FF.Span`, `Risch.ParamFront.Run`) |
| `7c7d14f5` | **trust base:** `Test/Adr47Statements.lean` and its negative control `scripts/test_adr47_statements.py` |
| `24515638` | **trust base (proposal):** the statement check in `fullsuite.sh` and `ci.yml`'s trust-base step (checklist item 14) |
| `ff80a70b` | **trust base:** the lemma map's RISCH-0047-1 (`proved`), naming the 54 statements |
| `6126f2ee` | `speccorpus` mode `paramff` (ADR 0044's `integrateP buildS` over `FQ k`; the reach spike's scratch mode, now committed) and `run_paramcorpus.py --field ff` |
| `ea02bc29` | merge of `origin/main` (with this ADR, `3634658d`) |

**How the proofs went** (the plans held; review L-3's notes were what the proofs needed):
- **P-S5:** the list helpers keep `SL v` (sorted, coefficients well-formed and below `v`, zeros
  allowed; L-3), `mkP` turns an `SL` list into a well-formed polynomial (`wf_mkP`), and `scale`'s
  well-formedness for every factor (`wf_scale`, L-3) serves `mul`'s constant cases. Mutual
  well-founded induction mirrors `den_add`/`den_mul`.
- **P-S6:** review L-3's auxiliary lemma `den_vars` (a well-formed polynomial below `i` has no
  monomial using `i`), then the plan: the coefficient at `m₀ + single v e₀` is the leading
  coefficient's at `m₀` (`den_ne_zero`).
- **F-S0–F-S2:** one value map, `FQpair.value x = ι n / ι d` in the fraction field (`ι` the
  algebra map of `denK`). The relation is `value x = value y` (`r_iff`), and each operation's value
  is computed for **any** candidate the checks accept (`checkedDiv_spec`: `ι g · ι q = ι a`), so the
  respect lemmas, `toFrac_*` and `simp_equiv` follow. `denK` loses nothing on polynomials in
  variables `≤ k` (`rename_denK`, from `den_vars`).
- **F-S3:** `monos` reads `den`'s coefficients (`coeff_eq_lk`: keys canonical and distinct, by
  `WF`); the rows' kernel is the ℚ-relations among the images (`rows_iff`, clearing denominators);
  `solveLast`'s answers by `solve_spec`. `cleared rs`'s images are `Dof rs · Vof rs` (a common
  nonzero factor times the values), so `basisIdx (cleared rs)` is `basisW (Vof rs)`, a greedy basis
  of the values (independent and spanning), and the frame is the unique coordinate list
  (`coord_unique`). The representatives enter only through `Vof`, which equivalent lists share.
- **F-S5:** `IsFractionRing.lift` of `aeval γ` (injective over ℤ by mapping to ℚ), composed with
  `toFrac` as a ring map.
- **Proof-only helper definitions** (no executable code uses them; not signed off): `SL`, `toF`,
  `Canon`, `lk`, `msOf`, `OK`, `ιs`, `ent`, `InSpanP`, `InSpanW`, `basisW`, `Wof`, `Dof`, `Vof`,
  `Coord`, `FQpair.Fk`, `FQpair.ι`, `FQpair.value`, `FQ.toFracHom`.

**Lines** (raw): library 2,614 (`Poly` 828, `Field` 646, `Span` 1,140), tests 133, statement check
876 and its negative control 226, `SpecCorpus` +89, `run_paramcorpus.py` +24, `Risch.lean` 3:
**3,965**, inside the estimate (3,000–5,040) and stop trigger 1 (5,500). F-S3's proofs are about
1,030 lines of `Span.lean` (stop trigger 2: 1,200).

**Tests** (`lake env lean`, under the cap, a loaded machine): `Test/Adr47.lean` 8.6 s, 4.1 GB;
`Test/Adr47Statements.lean` 3.2 s, 3.3 GB; exit 0. Both are far under the 300 s default and the
6,144 MB parallel cap, so `run_tests.py` needs no row.

**The statement check** (trust base, **pending the lead's sign-off**):
- `Test/Adr47Statements.lean`: the 54 signed-off statements (P-S1–P-S7 with their helpers, F-S0–F-S5
  with review L-2's named obligations) verbatim from Appendix A, each proved by the repository
  theorem of the same name, with `type_of%` `rfl` and `#same_binders` (`evalFQ_exists` at a
  universe `u`). Definitions: the non-recursive ones (43) by body copies equal by `rfl`; the
  recursive ones (`neg`, `scale`, `add`, `mul` and their list helpers, `den`, `WF`, `wfB`, `npow`,
  `monos`) by their defining equations; `SP`'s, `PolyK`'s and `FQpair`'s constructors by their
  types; the operation instances by their values. P-D8 (the untrusted arithmetic) is not pinned.
- `scripts/test_adr47_statements.py` (ADR 0044's harness, unchanged): **2 positive, 33 negative
  controls, passed (42 s, 3 at a time)**. The perturbations: weaker statements, dropped hypotheses,
  a binder kind, true statements that differ from the text (`simp_equiv` swapped, `frame_inj'`'s
  converse), and one change to each kind of definition pin (including the mutants M1–M4, M7–M9,
  M11 as pin changes).
- **Its `fullsuite.sh` step and `ci.yml` line** (item 14), and **RISCH-0047-1**.
- **CI self-tests after the `ci.yml` change** (rule 12): `test_docs_only.sh`, `test_preflight.sh`,
  `test_gate_merge.sh`: all cases ok; `test_ci_local.sh` (after the long runs, load 1.5): all cases ok.
- **Checks:** `preflight.sh` passed; `check_lemma_map.py --audit` passed (313 proved rows, 811
  signed-off statements checked).

**The mutation spec re-targeted at the library** (harness rule 10; checklist item 8):
`notes/decisions/0047-mutants.json` (the draft list `Risch/FF/{Poly,Field,Span}.lean`, the test
`Test/Adr47.lean`; v2's mutants and listings unchanged), `main`'s harness (`scripts/mutate_common.py`),
from `notes/decisions`: `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p
OOMPolicy=continue -- nice -n 19 python3 -u ../../scripts/mutate_common.py 0047-mutants.json --root
~/scratch/wt-adr47b --strict-listings --memory-max 14336`. **Exit 0**, the same verdicts as the
draft's run (§8):

```
proofs sorried (rule 12): 127; kept: ['denT_filter (equations)', 'den_neg (equations)', 'denT_negT (equations)', 'den_scale (equations)', 'denT_scaleT (equations)', 'den_add (equations)', 'denT_add0 (equations)', 'denT_addT (equations)', 'den_mul (equations)', 'denT_mulL (equations)', 'denT_mulTT (equations)', 'denT_mulTerm (equations)', 'varsBelow_mono (equations)', 'WFT.sl (equations)', 'sl_filter (equations)', 'wft_of_sl (equations)', 'isZero_neg (equations)', 'varsBelow_neg (equations)', "wf_neg' (equations)", 'wfT_negT (equations)', 'mem_negT (equations)', 'isZero_scale (equations)', 'varsBelow_scale (equations)', "wf_scale' (equations)", 'wfT_scaleT (equations)', 'mem_scaleT (equations)', 'fst_add0 (equations)', 'fst_addT (equations)', "wf_add' (equations)", 'sl_add0 (equations)', 'sl_addT (equations)', 'fst_mulL (equations)', 'fst_mulTerm (equations)', "wf_mul' (equations)", 'sl_mulL (equations)', 'sl_mulTT (equations)', 'sl_mulTerm (equations)', "wfB_sound' (equations)", 'wfTB_sound (equations)', 'den_vars (equations)', 'denT_vars (equations)', 'denT_coeff_eq_zero (equations)', 'den_ne_zero (equations)', 'toF_apply_of_lt (equations)', 'toF_inj (equations)', 'den_monos (equations)', 'denT_monos (equations)', 'monos_canon (equations)', 'monosT_canon (equations)', 'monosT_v (equations)', 'monos_nodup (equations)', 'monosT_nodup (equations)', 'basisW_lt (equations)', 'basisW_indep (equations)', 'basisW_span (equations)', 'clearedFold_OK (equations)', 'clearedFold_ιs (equations)', 'prod_range_list (equations)']
memory cap (rule 13): 14336 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (18.5 s, peak 4961 MB)
M1 relB compares n1*n2 with d1*d2: 15 #guard failures, 0 other errors -> caught
M2 checkCandidate accepts every candidate: 2 #guard failures, 0 other errors -> caught
M3 wfB without the sortedness check: 1 #guard failures, 1 other errors -> caught
M4 bdB accepts every variable: 2 #guard failures, 0 other errors -> caught
M5 mkP keeps zero coefficients: 21 #guard failures, 0 other errors -> caught
M6 add0 drops y: 1 #guard failures, 3 other errors -> caught
M7 mulTerm multiplies exponents: timed out after 1800 s -> caught (timeout: the draft alone finished in 8.4 s; BASE 18.5 s)
M8 basisIdx keeps every index: 2 #guard failures, 0 other errors -> caught
M9 frameR reads the wrong coordinates (all zero): 7 #guard failures, 0 other errors -> caught
M10 Henrici mul with the wrong denominator: 10 #guard failures, 0 other errors -> caught
M11 inv without the swap: -> memory (hit the 14336 MB cap after 71 s; peak 14353 MB) (listed: inv without the swap: the field-level guards fail first (M11_capped_120s.out: 6 #guard failures in the field sanity section, `c0 / c1 * (c1 / c0) = 1` first, and a 7th in ConstSpan cut off by the kill), then the front-end tests over FQ 0 run rischK0 over a wrong inverse, whose polynomial gcds grow without bound: runaway evaluation, stopped by the rule-13 cap (lead, 2026-11-21))
M12 simp keeps the old denominator: 2 #guard failures, 0 other errors -> caught
summary: 11 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 1 caught by a timeout ['M7'], 0 listed inconclusive [], 0 unlisted inconclusive [], 1 listed memory ['M11'], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (15.2 s, peak 5053 MB)
P1 den reads a constant shifted by 1: 0 #guard failures, 13 other errors -> caught (proofs on)
P2 denT drops the power of the variable: 0 #guard failures, 8 other errors -> caught (proofs on)
P3 WF without nonzero coefficients: 0 #guard failures, 22 other errors -> caught (proofs on)
proofs-on summary: 3 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
WARNING: 1 mutants caught only by a timeout ['M7']: add a value-level #guard that reaches each (as ADR 0039's XM20 fix did); exit status unchanged
exit 0
```

**The corpus record** (`scripts/run_paramcorpus.py --run --field ff --par 6 --secs 120`, no lock,
nice 19, per-entry cap 6,144 MB): printed "438 of 484 answered (165 integral, 273 notElementary);
46 timeouts; problems 0", exit 0. **The same as the draft's reach measurement** (§ "Reach through
Lean"): 438 of 484, **364 of the 409** with three or more parameters, every answer agreeing with
Rubi's kind. Peak memory 1054 MB on `P-3.2.3-125` (timeout); median
86 MB. Records: `corpus/param_ff_results.json`, `corpus/PARAM_FF_RESULTS.md`:

| parameters | entries | `integral` | `notElementary` | timeout | answers agreeing with Rubi's kind |
|---|---|---|---|---|---|
| 1 | 56 | 25 | 31 | 0 | 56 of 56 |
| 2 | 19 | 7 | 11 | 1 | 18 of 18 |
| 3 | 47 | 12 | 34 | 1 | 46 of 46 |
| 4 | 40 | 0 | 31 | 9 | 31 of 31 |
| 5 | 14 | 1 | 12 | 1 | 13 of 13 |
| 6 | 9 | 3 | 3 | 3 | 6 of 6 |
| 7 | 9 | 3 | 6 | 0 | 9 of 9 |
| 8 | 141 | 60 | 81 | 0 | 141 of 141 |
| 9 | 149 | 54 | 64 | 31 | 118 of 118 |

## Commands run (2026-11-21)

All Lean compiles from 2026-11-21 09:00 under
`systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 [-p OOMPolicy=continue]`.
- **The draft:** `lake env lean Draft.lean` in `~/scratch/wt-adr44` (`main` plus ADR 0044): no
  error; warnings only for the statements stated with plans (`sorry`).
- **The draft plus tests** (`cat Draft.lean Tests.lean`): exit 0, every `#guard` passes. A
  deliberately false guard fails (checked).
- **Computability:** `#eval!` of five field identities over `FQ 1` gave `[true, false, true, true,
  false]`, as expected.
- **Reach:** `run_ff.py 120 6` (scratch `speccorpus` mode `paramff`): § "Reach through Lean".
- **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0047-flat-field.md
  --section "7. Failure-site table" --draft ~/scratch/adr47/Draft.lean --root ~/scratch/wt-adr44`
  passed: 9 rows `ok`, exit 0 (v1). **v2** (`origin/main`'s script): "failure-site check passed (11
  rows, …)", exit 0.
- **v2's draft plus tests** (`cat Draft.lean Tests.lean`, under the cap, in `~/scratch/wt-adr44`):
  exit 0, 0 errors, every `#guard` passes; 38 `declaration uses 'sorry'` warnings, each at a named
  statement of the table; 13.2 s, 4.6 GB peak.
- **Mutation:** §8.

## Review resolutions (v2, 2026-11-21)

The review of draft v1 (`notes/reviews/2026-11-21-adr47.md`) had no High finding.

| finding | resolution |
|---|---|
| M-1: the mutation table does not reproduce under `main`'s harness (M11 an unlisted MEMORY result, exit 1) | (a), as the lead chose: re-run with `main`'s harness (`479d6305`, rule 13); M11 listed under `memory` with its reason; the guards that fail first recorded (`0047-draft/M11_capped_120s.out`); the real output in §8 |
| L-1: stale text | Summary item 2 describes `SP`; the status lines and § "Evidence" updated; decision 2 (a) states the injective `toFrac` into `FractionRing (MvPolynomial (Fin (k+1)) ℤ)` |
| L-2: anonymous obligations | named: `toFrac_wd` (with `toFracR`), `frame_lin'`, `frame_inj'`; `widthQ`/`frameQ` lifted by `widthR_resp`/`frameR_resp` (helper `forall₂_ofFn`, proved); in the statements table, the failure-site table (two rows added) and the build's statement check |
| L-3: what P-S5/P-S6 need | recorded for the build (§ "For the build") |
| L-4: the gcd is essential for cost | recorded for the build: the reach run is the regression test for any gcd change; the fuel is a cost knob |

## Follow-ups (not in this ADR)

- **A better gcd** (sparse interpolation or modular; up to 32 entries; no proof, since it is
  untrusted).
- **S2b over `FQ k`** (its estimate and reach measured with `FQ k`).
- **The 15 tower-bound two-log entries:** the tower's own cost in `rischK₀` (the nested `Frac`
  levels of `LvlK`). This is not a constant-field question.

## Corpus record refresh after known debt 53 (2026-12-19)

Known debt 53 (closed by merge `3910303`; `notes/known-debt.md` §53) made P9's divide/SPDE loop
(`Risch.Run.stepsWit`, `Risch.P11b.stepsWitB`) store each level's coefficients in arrays in compiled code
(proved `@[csimp]` lemmas; no definition, statement or proof changed). The record was re-run on `main` after that
merge (`scripts/run_paramcorpus.py --run --par 8`, `--field ff`, 120 s, no lock, nice 19; the lead asked for the
refresh, 2026-12-19). It printed "469 of 484 answered (176 integral, 293 notElementary); 15 timeouts; problems 0",
exit 0 (was 438 of 484: 165, 273; 46 timeouts).

**Rule 14.** 453 entries are unchanged. The 31 that change were all timeouts and now answer; **no entry changes
between `integral` and `notElementary`**, and every new answer agrees with Rubi's kind (31 of 31):

| entry | parameters | before | after | Rubi's kind |
|---|---|---|---|---|
| `P-3.3-817` | 2 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-183` | 3 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-126` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-127` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-129` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-147` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-148` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-151` | 4 | timeout | integral (n = 2) | elementary |
| `P-3.2.3-152` | 4 | timeout | integral (n = 2) | elementary |
| `P-3.3-839` | 4 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-206` | 5 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-186` | 6 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-212` | 6 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.3-221` | 6 | timeout | notElementary (n = 2) | not elementary |
| `P-3.2.1-456` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.1-467` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-468` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-469` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-470` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-510` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.1-521` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-522` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-523` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.1-524` | 9 | timeout | notElementary (n = 1) | not elementary |
| `P-3.2.2-117` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-128` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-129` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-163` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-39` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-51` | 9 | timeout | integral (n = 1) | elementary |
| `P-3.2.2-52` | 9 | timeout | integral (n = 1) | elementary |

Per number of parameters (replaces the table above for the current record):

| parameters | entries | `integral` | `notElementary` | timeout | answers agreeing with Rubi's kind |
|---|---|---|---|---|---|
| 1 | 56 | 25 | 31 | 0 | 56 of 56 |
| 2 | 19 | 7 | 12 | 0 | 19 of 19 |
| 3 | 47 | 12 | 35 | 0 | 47 of 47 |
| 4 | 40 | 2 | 37 | 1 | 39 of 39 |
| 5 | 14 | 1 | 13 | 0 | 14 of 14 |
| 6 | 9 | 3 | 6 | 0 | 9 of 9 |
| 7 | 9 | 3 | 6 | 0 | 9 of 9 |
| 8 | 141 | 60 | 81 | 0 | 141 of 141 |
| 9 | 149 | 63 | 72 | 14 | 135 of 135 |

Records: `corpus/param_ff_results.json`, `corpus/PARAM_FF_RESULTS.md`. The `QT k` record
(`corpus/param_results.json`) was not re-run.

## Appendix A: the Lean draft v2 (`~/scratch/adr47/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0047 draft, part P: sparse recursive polynomials over `ℤ` with their meaning

`SP` is the spike's representation, total: an integer, or a polynomial `Σ cᵥ^e · aₑ` in a variable
`v` whose coefficients use only lower variables. P-D1–P-D4: the type, the normalizer `mkP`, the
operations (`neg`, `scale`, `add`, `mul`; structural or well-founded recursion, no `partial`, no
`implemented_by`), the zero test. P-D5: the meaning `den` in `MvPolynomial ℕ ℤ`. P-S1–P-S4: every
operation is a homomorphism for `den`.
-/

set_option autoImplicit false

namespace Risch.FF

/-- **P-D1.** Sparse recursive polynomials over `ℤ`. -/
inductive SP where
  | c : ℤ → SP
  | p : ℕ → List (ℕ × SP) → SP

namespace SP

/-- **P-D2.** The zero test (complete on well-formed polynomials: P-S6). -/
def isZero : SP → Bool
  | c 0 => true
  | _ => false

/-- **P-D2.** Normalize a term list in variable `v`: drop zero coefficients; a lone constant term is
its coefficient; no term is `0`. -/
def mkP (v : ℕ) (ts : List (ℕ × SP)) : SP :=
  match ts.filter (fun t => !t.2.isZero) with
  | [] => c 0
  | [(0, a)] => a
  | ts => p v ts

mutual
/-- **P-D3.** -/
def neg : SP → SP
  | c a => c (-a)
  | p v ts => p v (negT ts)
def negT : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, neg a) :: negT ts
end

mutual
/-- **P-D3.** -/
def scale (k : ℤ) : SP → SP
  | c a => c (k * a)
  | p v ts => if k == 0 then c 0 else p v (scaleT k ts)
def scaleT (k : ℤ) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, scale k a) :: scaleT k ts
end

mutual
/-- **P-D3.** `x + y`, by the top variables. -/
def add : SP → SP → SP
  | c a, c b => c (a + b)
  | p v ts, c b => mkP v (add0 ts (c b))
  | c a, p w us => mkP w (add0 us (c a))
  | p v ts, p w us =>
    if v = w then mkP v (addT ts us)
    else if w < v then mkP v (add0 ts (p w us))
    else mkP w (add0 us (p v ts))
termination_by x y => sizeOf x + sizeOf y
/-- Add `y` into the exponent-0 coefficient of a term list. -/
def add0 : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], y => [(0, y)]
  | (d, a) :: ts, y => if d = 0 then (0, add a y) :: ts else (d, a) :: add0 ts y
termination_by ts y => sizeOf ts + sizeOf y
/-- Merge two term lists of the same variable (sorted by decreasing exponent). -/
def addT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], us => us
  | ts, [] => ts
  | (d, a) :: ts, (e, b) :: us =>
    if d > e then (d, a) :: addT ts ((e, b) :: us)
    else if d < e then (e, b) :: addT ((d, a) :: ts) us
    else (d, add a b) :: addT ts us
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-D3.** -/
def mul : SP → SP → SP
  | c a, y => scale a y
  | x, c b => scale b x
  | p v ts, p w us =>
    if w < v then mkP v (mulL ts (p w us))
    else if v < w then mkP w (mulL us (p v ts))
    else mkP v (mulTT ts us)
termination_by x y => sizeOf x + sizeOf y
def mulL : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, y => (d, mul a y) :: mulL ts y
termination_by ts y => sizeOf ts + sizeOf y
def mulTT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, us => addT (mulTerm d a us) (mulTT ts us)
termination_by ts us => sizeOf ts + sizeOf us
def mulTerm (d : ℕ) (a : SP) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, b) :: us => (d + e, mul a b) :: mulTerm d a us
termination_by us => sizeOf a + sizeOf us
end

open MvPolynomial

/-- **P-D5. The meaning:** `c a ↦ a`, `p v ts ↦ Σ X_v^e · ⟦a⟧`. -/
noncomputable def den : SP → MvPolynomial ℕ ℤ
  | c a => C a
  | p v ts => denT v ts
where denT (v : ℕ) : List (ℕ × SP) → MvPolynomial ℕ ℤ
  | [] => 0
  | (e, a) :: ts => X v ^ e * den a + denT v ts

theorem den_isZero {x : SP} (h : x.isZero = true) : den x = 0 := by
  match x, h with
  | c 0, _ => simp [den]

theorem denT_filter (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (ts.filter fun t => !t.2.isZero) = den.denT v ts
  | [] => rfl
  | (e, a) :: ts => by
    by_cases h : a.isZero = true
    · simp [List.filter, h, den.denT, den_isZero h, denT_filter v ts]
    · simp [List.filter, h, den.denT, denT_filter v ts]

/-- **P-S1.** `mkP` keeps the meaning. -/
theorem den_mkP (v : ℕ) (ts : List (ℕ × SP)) : den (mkP v ts) = den.denT v ts := by
  rw [← denT_filter v ts]
  unfold mkP
  split
  · rename_i h; rw [h]; simp [den, den.denT]
  · rename_i a h; rw [h]; simp [den.denT]
  · rename_i l _ _; simp [den]

mutual
/-- **P-S2.** -/
theorem den_neg : ∀ x : SP, den (neg x) = - den x
  | c a => by simp [neg, den]
  | p v ts => by simp only [neg, den]; exact denT_negT v ts
theorem denT_negT (v : ℕ) : ∀ ts : List (ℕ × SP), den.denT v (negT ts) = - den.denT v ts
  | [] => by simp [negT, den.denT]
  | (e, a) :: ts => by simp only [negT, den.denT, den_neg a, denT_negT v ts]; ring
end

mutual
/-- **P-S2.** -/
theorem den_scale (k : ℤ) : ∀ x : SP, den (scale k x) = C k * den x
  | c a => by simp [scale, den]
  | p v ts => by
    by_cases hk : k = 0
    · subst hk; simp [scale, den]
    · simp only [scale, den, beq_iff_eq, hk, ite_false]; exact denT_scaleT k v ts
theorem denT_scaleT (k : ℤ) (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (scaleT k ts) = C k * den.denT v ts
  | [] => by simp [scaleT, den.denT]
  | (e, a) :: ts => by simp only [scaleT, den.denT, den_scale k a, denT_scaleT k v ts]; ring
end

mutual
/-- **P-S3.** -/
theorem den_add : ∀ x y : SP, den (add x y) = den x + den y
  | c a, c b => by simp [add, den]
  | p v ts, c b => by
    rw [add, den_mkP, denT_add0]; simp [den]
  | c a, p w us => by
    rw [add, den_mkP, denT_add0]; simp [den]; ring
  | p v ts, p w us => by
    unfold add
    split_ifs with h1 h2
    · subst h1; rw [den_mkP, denT_addT]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]; ring
termination_by x y => sizeOf x + sizeOf y
theorem denT_add0 (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (add0 ts y) = den.denT v ts + den y
  | [], y => by simp [add0, den.denT]
  | (d, a) :: ts, y => by
    unfold add0
    split_ifs with h
    · subst h; simp only [den.denT, den_add a y, pow_zero, one_mul]; ring
    · simp only [den.denT, denT_add0 v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_addT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (addT ts us) = den.denT v ts + den.denT v us
  | [], us => by simp [addT, den.denT]
  | (d, a) :: ts, [] => by simp [addT, den.denT]
  | (d, a) :: ts, (e, b) :: us => by
    unfold addT
    split_ifs with h1 h2
    · simp only [den.denT, denT_addT v ts ((e, b) :: us)]; ring
    · simp only [den.denT, denT_addT v ((d, a) :: ts) us]; ring
    · have : d = e := by omega
      subst this
      simp only [den.denT, den_add a b, denT_addT v ts us]; ring
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-S4.** -/
theorem den_mul : ∀ x y : SP, den (mul x y) = den x * den y
  | c a, y => by rw [mul, den_scale]; simp [den]
  | p v ts, c b => by simp only [mul, den_scale]; simp [den]; ring
  | p v ts, p w us => by
    unfold mul
    split_ifs with h1 h2
    · rw [den_mkP, denT_mulL]; simp [den]
    · rw [den_mkP, denT_mulL]; simp [den]; ring
    · have : v = w := by omega
      subst this
      rw [den_mkP, denT_mulTT]; simp [den]
termination_by x y => sizeOf x + sizeOf y
theorem denT_mulL (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (mulL ts y) = den.denT v ts * den y
  | [], y => by simp [mulL, den.denT]
  | (d, a) :: ts, y => by
    simp only [mulL, den.denT, den_mul a y, denT_mulL v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_mulTT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (mulTT ts us) = den.denT v ts * den.denT v us
  | [], us => by simp [mulTT, den.denT]
  | (d, a) :: ts, us => by
    simp only [mulTT, denT_addT, denT_mulTerm v d a us, denT_mulTT v ts us, den.denT]; ring
termination_by ts us => sizeOf ts + sizeOf us
theorem denT_mulTerm (v d : ℕ) (a : SP) : ∀ us : List (ℕ × SP),
    den.denT v (mulTerm d a us) = X v ^ d * den a * den.denT v us
  | [] => by simp [mulTerm, den.denT]
  | (e, b) :: us => by
    simp only [mulTerm, den.denT, den_mul a b, denT_mulTerm v d a us, pow_add]; ring
termination_by us => sizeOf a + sizeOf us
end


/-! ## P-D6–P-D7: well-formedness, and the variables a polynomial uses -/

/-- **P-D6.** `x` uses only variables `< b`. -/
def varsBelow (b : ℕ) : SP → Prop
  | c _ => True
  | p v _ => v < b

mutual
/-- **P-D7. Well-formed:** in `p v ts`, the exponents strictly decrease, the leading one is
positive, every coefficient is nonzero, well-formed and uses only variables `< v`. -/
def WF : SP → Prop
  | c _ => True
  | p v ts => WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts' ∧ 0 < e
def WFT (v : ℕ) : List (ℕ × SP) → Prop
  | [] => True
  | (e, a) :: ts => a.isZero = false ∧ WF a ∧ varsBelow v a ∧ (∀ t ∈ ts, t.1 < e) ∧ WFT v ts
end

/-! ## P-D9: the decidable well-formedness check (for the untrusted simplifier's outputs) -/

/-- **P-D9.** `x` uses only variables `< b`, decided. -/
def bdB (b : ℕ) : SP → Bool
  | c _ => true
  | p v _ => decide (v < b)

mutual
/-- **P-D9.** Well-formedness, decided. -/
def wfB : SP → Bool
  | c _ => true
  | p v ts => wfTB v ts && (match ts with | (e, _) :: _ => decide (0 < e) | [] => false)
def wfTB (v : ℕ) : List (ℕ × SP) → Bool
  | [] => true
  | (e, a) :: ts => !a.isZero && wfB a && bdB v a && ts.all (fun t => decide (t.1 < e)) && wfTB v ts
end

/-! ## Statements of part P -/

/-- **P-S5 (stated; plan: induction along each operation's recursion, `mkP` restoring the leading
exponent and dropping zero coefficients, `addT` and `mulTerm` keeping the exponents sorted).** The
operations keep well-formedness and the variable bound. -/
theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (add x y) ∧ varsBelow b (add x y) := by
  sorry

theorem wf_mul {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (mul x y) ∧ varsBelow b (mul x y) := by
  sorry

theorem wf_neg {b : ℕ} {x : SP} (hx : WF x) (bx : varsBelow b x) : WF (neg x) ∧ varsBelow b (neg x) := by
  sorry

/-- **P-S7 (stated; plan: structural induction along `wfB`/`wfTB`).** The checks are sound. -/
theorem bdB_sound {b : ℕ} {x : SP} (h : bdB b x = true) : varsBelow b x := by
  cases x <;> simp_all [bdB, varsBelow]

theorem wfB_sound {x : SP} (h : wfB x = true) : WF x := by
  sorry

/-- **P-S6. Zero-test completeness** (the hardest part; plan: a well-formed `p v ts` has a
nonzero coefficient at `m₀ + single v e₀`, where `e₀ > 0` is the leading exponent and `m₀` is in the
support of the leading coefficient's meaning; the other terms contribute nothing there, since their
coefficients use only variables `< v` (`coeff_X_pow_mul'`) and their exponents are `< e₀`). -/
theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 ↔ x.isZero = true := by
  sorry

/-! ## P-D8: the untrusted simplifier's arithmetic (outputs checked by multiplying back)

Exact division and the gcd, with fuel (no `partial`): an exhausted run returns `none` or `1`, which
the checks turn into "no simplification". Nothing about them is proved or needed. -/

def lvl : SP → ℤ
  | c _ => -1
  | p v _ => v
def terms (v : ℕ) (x : SP) : List (ℕ × SP) :=
  match x with
  | p w ts => if w = v then ts else if x.isZero then [] else [(0, x)]
  | _ => if x.isZero then [] else [(0, x)]
def deg (v : ℕ) (x : SP) : ℕ := match terms v x with | [] => 0 | (d, _) :: _ => d
def lc (v : ℕ) (x : SP) : SP := match terms v x with | [] => c 0 | (_, a) :: _ => a
def monoMul (v d : ℕ) (a : SP) : SP :=
  if d = 0 then a else mkP v ((terms v a).map fun (e, b) => (e + d, b))
def sub (x y : SP) : SP := add x (neg y)
def one : SP := c 1
def isOne : SP → Bool
  | c 1 => true
  | _ => false
def lint : SP → ℤ
  | c a => a
  | p _ [] => 0
  | p _ ((_, a) :: _) => lint a
def normSign (x : SP) : SP := if lint x < 0 then neg x else x

def divExact : ℕ → SP → SP → Option SP
  | 0, _, _ => none
  | f + 1, x, y =>
    if y.isZero then none
    else if x.isZero then some (c 0)
    else match x, y with
    | c a, c b => if a % b = 0 then some (c (a / b)) else none
    | x, y =>
      if x.lvl < y.lvl then none
      else if y.lvl < x.lvl then do
        let v := x.lvl.toNat
        let qs ← (terms v x).mapM fun (d, a) => do pure (d, ← divExact f a y)
        pure (mkP v qs)
      else
        let v := x.lvl.toNat
        let dy := deg v y
        let ly := lc v y
        let rec go : ℕ → SP → List (ℕ × SP) → Option SP
          | 0, _, _ => none
          | g + 1, r, q =>
            if r.isZero then some (mkP v q.reverse)
            else if r.lvl < (v : ℤ) then none
            else
              let dr := deg v r
              if dr < dy then none
              else do
                let qc ← divExact f (lc v r) ly
                let t := monoMul v (dr - dy) qc
                go g (sub r (mul t y)) ((dr - dy, qc) :: q)
        go (deg v x + 2) x []

def prem (v : ℕ) (a b : SP) : SP :=
  let db := deg v b
  let lb := lc v b
  let rec go : ℕ → SP → SP
    | 0, r => r
    | g + 1, r =>
      if r.isZero || r.lvl < (v : ℤ) then r
      else
        let dr := deg v r
        if dr < db then r
        else go g (sub (mul lb r) (mul (monoMul v (dr - db) (lc v r)) b))
  go (deg v a + 2) a

mutual
def content : ℕ → SP → SP
  | 0, _ => one
  | _ + 1, c a => c a.natAbs
  | f + 1, p _ ts => ts.foldl (fun g t => if g.isOne then g else gcd f g t.2) (c 0)
def gcd : ℕ → SP → SP → SP
  | 0, _, _ => one
  | f + 1, x, y =>
    if x.isZero then normSign y
    else if y.isZero then normSign x
    else match x, y with
    | c a, c b => c (Int.gcd a b)
    | c a, y => if a.natAbs = 1 then one else gcd f (c a) (content f y)
    | x, c b => if b.natAbs = 1 then one else gcd f (content f x) (c b)
    | x, y =>
      if x.lvl < y.lvl then gcd f x (content f y)
      else if y.lvl < x.lvl then gcd f (content f x) y
      else
        let v := x.lvl.toNat
        let cx := content f x
        let cy := content f y
        let g0 := gcd f cx cy
        let px := (divExact (f + 64) x cx).getD x
        let py := (divExact (f + 64) y cy).getD y
        mul g0 (prs f v px py)
def prs : ℕ → ℕ → SP → SP → SP
  | 0, _, _, _ => one
  | f + 1, v, a, b =>
    let (a, b) := if deg v a < deg v b then (b, a) else (a, b)
    let r := prem v a b
    if r.isZero then normSign b
    else if r.lvl < (v : ℤ) || deg v r = 0 then one
    else prs f v b ((divExact (f + 64) r (content f r)).getD r)
end

/-- The fuel for one gcd. -/
def fuel : ℕ := 4096

end SP

/-! ## Part F: the field `FQ k` -/

open SP MvPolynomial

/-- **F-D0.** The meaning in `k + 1` variables (variables `> k` read as `0`; P-S6 and the bound make
this the meaning on `FQ k`'s polynomials). -/
noncomputable def denK (k : ℕ) (x : SP) : MvPolynomial (Fin (k + 1)) ℤ :=
  aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0) (den x)

/-- A well-formed polynomial in variables `≤ k`. -/
structure PolyK (k : ℕ) where
  val : SP
  wf : WF val
  bd : varsBelow (k + 1) val

/-- **F-D1.** A pair `n / d` with `d ≠ 0`. -/
structure FQpair (k : ℕ) where
  n : PolyK k
  d : PolyK k
  hd : d.val.isZero = false

/-- **F-S0 (stated; plan: reflexivity and symmetry are immediate; transitivity cancels `denK k d₂`,
nonzero by P-S6 and the bound).** Cross-multiplication is an equivalence. -/
theorem FQpair.setoid_iseqv (k : ℕ) :
    Equivalence (fun x y : FQpair k =>
      denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val) := by
  sorry

/-- **F-D2.** Equal fractions: `n₁ · d₂ = n₂ · d₁` in meaning. -/
def FQpair.setoid (k : ℕ) : Setoid (FQpair k) where
  r x y := denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val
  iseqv := FQpair.setoid_iseqv k

/-- **F-D2.** The field: fractions up to cross-multiplication. -/
def FQ (k : ℕ) : Type := Quotient (FQpair.setoid k)

namespace FQpair
variable {k : ℕ}

def mkK (x : SP) (hx : WF x) (bx : varsBelow (k + 1) x) : PolyK k := ⟨x, hx, bx⟩

/-- **F-D3.** Products and sums of well-formed polynomials stay well-formed (P-S5). -/
def pmul (a b : PolyK k) : PolyK k :=
  ⟨mul a.val b.val, (wf_mul a.wf b.wf a.bd b.bd).1, (wf_mul a.wf b.wf a.bd b.bd).2⟩
def padd (a b : PolyK k) : PolyK k :=
  ⟨add a.val b.val, (wf_add a.wf b.wf a.bd b.bd).1, (wf_add a.wf b.wf a.bd b.bd).2⟩
def pneg (a : PolyK k) : PolyK k :=
  ⟨neg a.val, (wf_neg a.wf a.bd).1, (wf_neg a.wf a.bd).2⟩
def pone : PolyK k := ⟨c 1, trivial, trivial⟩
def pzero : PolyK k := ⟨c 0, trivial, trivial⟩

/-- **F-D4.** Accept an untrusted polynomial as an element of `PolyK k`, if it passes the
decidable checks. -/
def accept (q : SP) : Option (PolyK k) :=
  if h : wfB q = true ∧ bdB (k + 1) q = true then some ⟨q, wfB_sound h.1, bdB_sound h.2⟩ else none

/-- **F-D4. Multiplying back:** `g · q − a` is zero. -/
def checkCandidate (a g q : PolyK k) : Bool := (sub (mul g.val q.val) a.val).isZero

/-- **F-D4. The checked division:** the untrusted quotient of `a` by `g` (`divExact`), accepted only
if it passes the checks and `g · q − a` is zero (multiplying back). -/
def checkedDiv (a g : PolyK k) : Option (PolyK k) := do
  let q ← divExact fuel a.val g.val
  let q ← accept q
  if checkCandidate a g q then some q else none

/-- **F-D4.** The untrusted gcd, accepted as a polynomial if it passes the checks (whether it
divides is checked by `checkedDiv` where it is used). -/
def gcdK (a b : PolyK k) : Option (PolyK k) := accept (gcd fuel a.val b.val)

/-- A pair from a numerator and a denominator, if the denominator is nonzero (decided). -/
def mkPair (n d : PolyK k) : Option (FQpair k) :=
  if h : d.val.isZero = false then some ⟨n, d, h⟩ else none

def zero : FQpair k := ⟨pzero, pone, rfl⟩
def one : FQpair k := ⟨pone, pone, rfl⟩

/-- **F-D4. The untrusted simplifier:** divide numerator and denominator by a checked gcd; any
failed check leaves the pair unchanged. -/
def simp (x : FQpair k) : FQpair k :=
  (do
    let g ← gcdK x.n x.d
    let n' ← checkedDiv x.n g
    let d' ← checkedDiv x.d g
    mkPair n' d').getD x

/-- **F-D3.** The plain product, then the simplifier (its denominator `d₁·d₂` is nonzero, decided;
the `zero` branch is unreachable by P-S4 and P-S6). -/
def mulPlain (x y : FQpair k) : FQpair k :=
  match mkPair (pmul x.n y.n) (pmul x.d y.d) with
  | some z => simp z
  | none => zero

/-- **F-D3.** Henrici's product: cancel `gcd(n₁, d₂)` and `gcd(n₂, d₁)` first (checked); any
failed check falls back to `mulPlain`. -/
def mul (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero || y.n.val.isZero then zero else
  (do
    let g1 ← gcdK x.n y.d
    let g2 ← gcdK y.n x.d
    let a ← checkedDiv x.n g1
    let b ← checkedDiv y.d g1
    let c ← checkedDiv y.n g2
    let d ← checkedDiv x.d g2
    mkPair (pmul a c) (pmul d b)).getD (mulPlain x y)

/-- **F-D3.** The plain sum, then the simplifier. -/
def addPlain (x y : FQpair k) : FQpair k :=
  match mkPair (padd (pmul x.n y.d) (pmul y.n x.d)) (pmul x.d y.d) with
  | some z => simp z
  | none => zero

/-- **F-D3.** Henrici's sum: with `g = gcd(d₁, d₂)` (checked), `n = n₁·(d₂/g) + n₂·(d₁/g)`, then
cancel `gcd(n, g)` (checked); any failed check falls back to `addPlain`. -/
def add (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero then y else if y.n.val.isZero then x else
  (do
    let g ← gcdK x.d y.d
    let xd ← checkedDiv x.d g
    let yd ← checkedDiv y.d g
    let n := padd (pmul x.n yd) (pmul y.n xd)
    let g2 ← gcdK n g
    let n' ← checkedDiv n g2
    let xd' ← checkedDiv x.d g2
    mkPair n' (pmul xd' yd)).getD (addPlain x y)

def neg (x : FQpair k) : FQpair k := ⟨pneg x.n, x.d, x.hd⟩
def inv (x : FQpair k) : FQpair k :=
  if h : x.n.val.isZero = false then ⟨x.d, x.n, h⟩ else zero

end FQpair

/-! ## F-D5: the quotient's operations -/

namespace FQpair
variable {k : ℕ}

/-- The cross-multiplication relation, decided by the zero test (complete by P-S6). -/
def relB (x y : FQpair k) : Bool :=
  (sub (SP.mul x.n.val y.d.val) (SP.mul y.n.val x.d.val)).isZero

/-- **F-S0′ (stated; plan: P-S3, P-S4, P-S2 for the meaning of `n₁d₂ − n₂d₁`, P-S5 for its
well-formedness, then P-S6 and the injectivity of `denK` on polynomials in variables `≤ k`).** -/
theorem relB_iff (x y : FQpair k) : relB x y = true ↔ (FQpair.setoid k).r x y := by
  sorry

def ofInt (z : ℤ) : FQpair k := ⟨⟨c z, trivial, trivial⟩, pone, rfl⟩
def ofRat (q : ℚ) : FQpair k :=
  ⟨⟨c q.num, trivial, trivial⟩, ⟨c q.den, trivial, trivial⟩, by
    have h : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    show SP.isZero (c (q.den : ℤ)) = false
    unfold SP.isZero; split
    · rename_i h'; injection h' with h''; exact absurd h'' h
    · rfl⟩
def npow : ℕ → FQpair k → FQpair k
  | 0, _ => one
  | m + 1, x => mul x (npow m x)

/-- **F-S1a (stated; plan: P-S2–P-S4 and F-S2, then cross-multiplication).** Each operation
respects the relation. -/
theorem add_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y') := by
  sorry
theorem mul_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (mul x y) (mul x' y') := by
  sorry
theorem neg_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (neg x) (neg x') := by
  sorry
theorem inv_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (inv x) (inv x') := by
  sorry

end FQpair

namespace FQ
variable {k : ℕ}

instance : DecidableEq (FQ k) :=
  @Quotient.decidableEq _ (FQpair.setoid k)
    (fun x y => decidable_of_iff _ (FQpair.relB_iff x y))

def mk (x : FQpair k) : FQ k := Quotient.mk (FQpair.setoid k) x

instance : Zero (FQ k) := ⟨mk FQpair.zero⟩
instance : One (FQ k) := ⟨mk FQpair.one⟩
instance : Add (FQ k) :=
  ⟨Quotient.map₂ FQpair.add (fun _ _ hx _ _ hy => FQpair.add_resp hx hy)⟩
instance : Mul (FQ k) :=
  ⟨Quotient.map₂ FQpair.mul (fun _ _ hx _ _ hy => FQpair.mul_resp hx hy)⟩
instance : Neg (FQ k) := ⟨Quotient.map FQpair.neg (fun _ _ hx => FQpair.neg_resp hx)⟩
instance : Inv (FQ k) := ⟨Quotient.map FQpair.inv (fun _ _ hx => FQpair.inv_resp hx)⟩
instance : Sub (FQ k) := ⟨fun x y => x + -y⟩
instance : Div (FQ k) := ⟨fun x y => x * y⁻¹⟩
instance : NatCast (FQ k) := ⟨fun n => mk (FQpair.ofInt n)⟩
instance : IntCast (FQ k) := ⟨fun z => mk (FQpair.ofInt z)⟩
instance : RatCast (FQ k) := ⟨fun q => mk (FQpair.ofRat q)⟩
instance : NNRatCast (FQ k) := ⟨fun q => mk (FQpair.ofRat q)⟩
instance : SMul ℕ (FQ k) := ⟨fun n x => (n : FQ k) * x⟩
instance : SMul ℤ (FQ k) := ⟨fun z x => (z : FQ k) * x⟩
instance : SMul ℚ (FQ k) := ⟨fun q x => (q : FQ k) * x⟩
instance : SMul ℚ≥0 (FQ k) := ⟨fun q x => (q : FQ k) * x⟩
instance : Pow (FQ k) ℕ :=
  ⟨fun x m => Quotient.map (FQpair.npow m) (fun a b h => by
    induction m with
    | zero => exact (FQpair.setoid k).iseqv.refl _
    | succ m ih => exact FQpair.mul_resp h ih) x⟩
instance : Pow (FQ k) ℤ := ⟨fun x z => if 0 ≤ z then x ^ z.toNat else (x ^ z.natAbs)⁻¹⟩

/-- **F-D6. The map to the fraction field** (proofs only), on representatives. -/
noncomputable def toFracR (x : FQpair k) : FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.n.val) /
    algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.d.val)

/-- **F-S1a (stated; plan: `relB_iff` gives `denK n₁ · denK d₂ = denK n₂ · denK d₁`, and both
denominators map to nonzero elements (`mkPair`'s zero test, P-S6, `denK` injective on `PolyK k`),
so `div_eq_div_iff`).** `toFrac` is well defined. -/
theorem toFrac_wd (x y : FQpair k) (h : (FQpair.setoid k).r x y) : toFracR x = toFracR y := by
  sorry

/-- **F-D6.** -/
noncomputable def toFrac : FQ k → FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  Quotient.lift toFracR toFrac_wd

/-- **F-S1 (stated; plan: injectivity from cross-multiplication and `IsFractionRing`; each
equation from P-S2–P-S4 and F-S2, the casts from `den (c z) = C z`).** -/
theorem toFrac_injective : Function.Injective (toFrac (k := k)) := by sorry
theorem toFrac_zero : toFrac (0 : FQ k) = 0 := by sorry
theorem toFrac_one : toFrac (1 : FQ k) = 1 := by sorry
theorem toFrac_add (x y : FQ k) : toFrac (x + y) = toFrac x + toFrac y := by sorry
theorem toFrac_mul (x y : FQ k) : toFrac (x * y) = toFrac x * toFrac y := by sorry
theorem toFrac_neg (x : FQ k) : toFrac (-x) = -toFrac x := by sorry
theorem toFrac_sub (x y : FQ k) : toFrac (x - y) = toFrac x - toFrac y := by sorry
theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = (toFrac x)⁻¹ := by sorry
theorem toFrac_div (x y : FQ k) : toFrac (x / y) = toFrac x / toFrac y := by sorry
theorem toFrac_nsmul (n : ℕ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by sorry
theorem toFrac_zsmul (n : ℤ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by sorry
theorem toFrac_nnqsmul (q : ℚ≥0) (x : FQ k) : toFrac (q • x) = q • toFrac x := by sorry
theorem toFrac_qsmul (q : ℚ) (x : FQ k) : toFrac (q • x) = q • toFrac x := by sorry
theorem toFrac_npow (x : FQ k) (n : ℕ) : toFrac (x ^ n) = toFrac x ^ n := by sorry
theorem toFrac_zpow (x : FQ k) (n : ℤ) : toFrac (x ^ n) = toFrac x ^ n := by sorry
theorem toFrac_natCast (n : ℕ) : toFrac (n : FQ k) = n := by sorry
theorem toFrac_intCast (n : ℤ) : toFrac (n : FQ k) = n := by sorry
theorem toFrac_nnratCast (q : ℚ≥0) : toFrac (q : FQ k) = q := by sorry
theorem toFrac_ratCast (q : ℚ) : toFrac (q : FQ k) = q := by sorry

/-- The field laws, transported along `toFrac` (`Function.Injective.field`; noncomputable, used only
for the laws below). -/
@[instance_reducible] noncomputable def fieldAux : Field (FQ k) :=
  toFrac_injective.field _ toFrac_zero toFrac_one toFrac_add toFrac_mul toFrac_neg toFrac_sub
    toFrac_inv toFrac_div toFrac_nsmul toFrac_zsmul toFrac_nnqsmul toFrac_qsmul toFrac_npow
    toFrac_zpow toFrac_natCast toFrac_intCast toFrac_nnratCast toFrac_ratCast

/-- **F-D6. The field:** every operation is `FQ`'s own, computable one; only the laws come from
`fieldAux` (proofs, erased by the compiler). -/
instance instField : Field (FQ k) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  sub := Sub.sub
  inv := Inv.inv
  div := (· / ·)
  nsmul := fun n x => n • x
  zsmul := fun n x => n • x
  nnqsmul := fun q x => q • x
  qsmul := fun q x => q • x
  npow := fun n x => x ^ n
  zpow := fun n x => x ^ n
  natCast := fun n => (n : FQ k)
  intCast := fun n => (n : FQ k)
  nnratCast := fun q => (q : FQ k)
  ratCast := fun q => (q : FQ k)
  add_assoc := (fieldAux (k := k)).add_assoc
  add_comm := (fieldAux (k := k)).add_comm
  add_zero := (fieldAux (k := k)).add_zero
  exists_pair_ne := (fieldAux (k := k)).exists_pair_ne
  inv_zero := (fieldAux (k := k)).inv_zero
  left_distrib := (fieldAux (k := k)).left_distrib
  mul_assoc := (fieldAux (k := k)).mul_assoc
  mul_comm := (fieldAux (k := k)).mul_comm
  mul_inv_cancel := (fieldAux (k := k)).mul_inv_cancel
  mul_one := (fieldAux (k := k)).mul_one
  mul_zero := (fieldAux (k := k)).mul_zero
  natCast_succ := (fieldAux (k := k)).natCast_succ
  neg_add_cancel := (fieldAux (k := k)).neg_add_cancel
  nnratCast_def := (fieldAux (k := k)).nnratCast_def
  npow_succ := (fieldAux (k := k)).npow_succ
  npow_zero := (fieldAux (k := k)).npow_zero
  nsmul_succ := (fieldAux (k := k)).nsmul_succ
  nsmul_zero := (fieldAux (k := k)).nsmul_zero
  one_mul := (fieldAux (k := k)).one_mul
  ratCast_def := (fieldAux (k := k)).ratCast_def
  right_distrib := (fieldAux (k := k)).right_distrib
  zero_add := (fieldAux (k := k)).zero_add
  zero_mul := (fieldAux (k := k)).zero_mul
  zpow_succ' := (fieldAux (k := k)).zpow_succ'
  zpow_zero' := (fieldAux (k := k)).zpow_zero'
  zsmul_neg' := (fieldAux (k := k)).zsmul_neg'
  zsmul_succ' := (fieldAux (k := k)).zsmul_succ'
  zsmul_zero' := (fieldAux (k := k)).zsmul_zero'

/-- **F-S4 (stated; plan: `toFrac` is an injective ring map into a field of characteristic 0).** -/
theorem charZero : CharZero (FQ k) := by sorry
instance : CharZero (FQ k) := charZero

/-- **F-D8.** The parameter `cᵢ`. -/
def fvar (k : ℕ) (i : Fin (k + 1)) : FQ k :=
  mk ⟨⟨p i [(1, c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩, ⟨1, c 1, [], rfl, by omega⟩⟩, i.isLt⟩,
    FQpair.pone, rfl⟩

end FQ

/-! ## F-D7: `ConstSpan (FQ k)` (decision 1 (a): a basis by independence tests, coordinates on
cleared numerators by `Linear.solveArr`) -/

namespace SP

mutual
/-- The monomials of `x` (variable–exponent lists, outermost first) with their coefficients. -/
def monos : SP → List (List (ℕ × ℕ) × ℤ)
  | c a => if a = 0 then [] else [([], a)]
  | p v ts => monosT v ts
def monosT (v : ℕ) : List (ℕ × SP) → List (List (ℕ × ℕ) × ℤ)
  | [] => []
  | (d, a) :: ts => (monos a).map (fun mk => (if d = 0 then mk.1 else (v, d) :: mk.1, mk.2)) ++ monosT v ts
end

end SP

namespace FQ
variable {k : ℕ}

/-- Each numerator times the product of the other denominators (ring operations only). -/
def cleared (rs : List (FQpair k)) : List SP :=
  (List.range rs.length).map fun i =>
    (List.range rs.length).foldl (fun acc j =>
      if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) ((rs.getD i FQpair.one).n.val)

/-- The coefficient rows of a list of polynomials, over the union of their monomials. -/
def coeffRows (ps : List SP) : Array (Array ℚ) :=
  let ms := ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
    if acc.contains mk.1 then acc else acc.push mk.1) acc) (#[] : Array (List (ℕ × ℕ)))
  ms.map fun m => (ps.map fun q =>
    (((((SP.monos q).find? (fun (mk : List (ℕ × ℕ) × ℤ) => mk.1 == m)).map (·.2)).getD 0 : ℤ) : ℚ)).toArray

/-- Is the last column in the span of the first `n` columns? (`Linear.solveArr`) -/
def solveLast (A : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) :=
  let rows := A.size
  let M := A.map fun row => (row.extract 0 n)
  let b := A.map fun row => row.getD n 0
  match Risch.Linear.solveArr rows n M b with
  | .inl x => some x
  | .inr _ => none

/-- The greedy basis: indices `i` (in order) whose cleared numerator is not in the span of the
previous basis members. -/
def basisIdx (ps : List SP) : List ℕ :=
  (List.range ps.length).foldl (fun B i =>
    let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD i (c 0)])
    match solveLast A B.length with
    | some _ => B
    | none => B ++ [i]) []

/-- **F-D7.** On representatives: the family `rs` (last entry: `a`), the width and the frame. -/
def widthR (rs : List (FQpair k)) : ℕ := (basisIdx (cleared rs)).length
def frameR (rs : List (FQpair k)) (a : FQpair k) : List ℚ :=
  let ps := cleared (rs ++ [a])
  let B := basisIdx (cleared rs)
  let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)])
  match solveLast A B.length with
  | some x => x.toList.take B.length
  | none => List.replicate B.length 0

/-- **F-S3a (stated; plan: the basis is decided by independence over `ℚ`, which depends only on
the classes; coordinates relative to an independent family are unique).** The width and frame do
not depend on the representatives. -/
theorem widthR_resp (rs rs' : List (FQpair k)) (h : List.Forall₂ (FQpair.setoid k).r rs rs') :
    widthR rs = widthR rs' := by sorry
theorem frameR_resp (rs rs' : List (FQpair k)) (a a' : FQpair k)
    (h : List.Forall₂ (FQpair.setoid k).r rs rs') (ha : (FQpair.setoid k).r a a') :
    frameR rs a = frameR rs' a' := by sorry

/-- Representatives of a list of classes (`Quotient.finChoice`), as a class of lists. -/
def repsOf (F : List (FQ k)) : Quotient (@piSetoid (Fin F.length) (fun _ => FQpair k)
    (fun _ => FQpair.setoid k)) :=
  Quotient.finChoice (fun i => F.get i)

/-- Pointwise-related representatives give related lists (proved). -/
theorem forall₂_ofFn {n : ℕ} (f g : Fin n → FQpair k) (h : ∀ i, (FQpair.setoid k).r (f i) (g i)) :
    List.Forall₂ (FQpair.setoid k).r (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **F-D7 on classes.** The width and the frame, lifted by F-S3a. -/
def widthQ (F : List (FQ k)) : ℕ :=
  Quotient.lift (fun f : (i : Fin F.length) → FQpair k => widthR (List.ofFn f))
    (fun a b h => widthR_resp _ _ (forall₂_ofFn a b h)) (repsOf F)
def frameQ (F : List (FQ k)) (a : FQ k) : List ℚ :=
  Quotient.lift₂ (fun (f : (i : Fin F.length) → FQpair k) (x : FQpair k) => frameR (List.ofFn f) x)
    (fun a₁ _ a₂ _ h1 h2 => frameR_resp _ _ _ _ (forall₂_ofFn a₁ a₂ h1) h2) (repsOf F) a
def frameF (F : List (FQ k)) (a : FQ k) : Fin (widthQ F) → ℚ := fun i => (frameQ F a).getD i.val 0

/-- **F-S3b (stated; plan: P-S coefficient extraction (`monos` is `den`'s coefficients), the solver's
specification (`solveArr_eq`), uniqueness).** `ConstSpan`'s `frame_lin` for `widthQ`/`frameF`. -/
theorem frame_lin' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, c i • frameF F (F.get i) := by
  sorry
/-- **F-S3c (stated; plan: as F-S3b, with the basis spanning `F` over `ℚ`).** `ConstSpan`'s
`frame_inj` for `widthQ`/`frameF`. -/
theorem frame_inj' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = 0 → ∑ i, (c i : FQ k) * F.get i = 0 := by
  sorry

instance instConstSpan : Risch.S2.ConstSpan (FQ k) where
  width := widthQ
  frame := frameF
  frame_lin := frame_lin'
  frame_inj := frame_inj'

end FQ

/-! ## F-S5: the `FQ` version of ADR 0039's S7 -/

/-- **F-S5 (stated; plan: `MvPolynomial.aeval γ` is injective (algebraic independence over `ℚ`,
hence over `ℤ`), so `IsFractionRing.lift` gives a field map out of `FractionRing`, composed with
`toFrac` (a ring map by F-S1)).** -/
theorem evalFQ_exists (k : ℕ) {C : Type*} [Field C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by
  sorry

/-- **F-S2.** The simplifier preserves the class, for any candidate it accepts. -/
theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (FQpair.simp x) x := by
  sorry

end Risch.FF
```

## Appendix B: the tests (`~/scratch/adr47/Tests.lean`, verbatim; appended to the draft)

```lean
/-! ## Appendix B: the tests (appended to the draft) -/

namespace Risch.FF.Tests
open Risch Risch.FF Risch.FF.SP Risch.M2I Risch.S2 Risch.PF

abbrev F1 := FQ 1
def c0 : F1 := FQ.fvar 1 0
def c1 : F1 := FQ.fvar 1 1
def q (r : ℚ) : F1 := (r : F1)

/-! ### The polynomial operations and the zero test -/

def x0 : SP := p 0 [(1, c 1)]
def x1 : SP := p 1 [(1, c 1)]
#guard (add x0 (neg x0)).isZero
-- a product in one variable adds exponents (`c₀ · c₀ = c₀²`; mutant M7)
#guard (sub (mul x0 x0) (p 0 [(2, c 1)])).isZero
#guard !(add x0 x1).isZero
#guard (sub (mul (add x0 x1) (add x0 x1)) (add (add (mul x0 x0) (scale 2 (mul x0 x1))) (mul x1 x1))).isZero
#guard wfB (mul (add x0 x1) (add x0 (neg x1)))

/-! ### Sanity tests of the field (CLAUDE.md, definitions) -/

#guard c0 ≠ c1
#guard c0 * c1 = c1 * c0
#guard (c0 + c1) ^ 2 = c0 ^ 2 + 2 * c0 * c1 + c1 ^ 2
#guard c0 / c1 * (c1 / c0) = 1
#guard (c0 ^ 2 - c1 ^ 2) / (c0 - c1) = c0 + c1
#guard 2 * c0 / (4 * c1) = c0 / (2 * c1)
#guard (-c0) / (-c1) = c0 / c1
#guard c0 / (c0 + c1) + c1 / (c0 + c1) = 1
#guard 1 / (1 / (c0 * c1 + 1)) = c0 * c1 + 1
#guard (c1 * c0 - c0 * c0) / (c1 - c0) = c0
#guard (0 : F1)⁻¹ = 0
#guard q (1/2) + q (1/2) = 1
-- not a rational number
#guard (List.range 7).all fun i => c0 ≠ q (i : ℚ)
-- negative controls: unequal pairs must compare unequal (the spike's six)
#guard (c0 + c1) ^ 2 ≠ c0 ^ 2 + c1 ^ 2
#guard c0 / c1 ≠ c1 / c0
#guard c0 / c1 ≠ -c0 / c1
#guard c0 ≠ c0 + 1 / (c1 * c1)
#guard 2 * c0 / (4 * c1) ≠ c0 / c1
#guard c0 - c0 + c1 ≠ 0

/-! ### The checks on the untrusted simplifier's outputs (rule 9b) -/

def pk (x : SP) : Option (PolyK 1) := FQpair.accept x
-- honest: c0·c1 divided by c1 is c0
#guard match pk (mul x0 x1), pk x1, pk x0 with
  | some a, some g, some qq => FQpair.checkCandidate a g qq
  | _, _, _ => false
-- forged quotient: c0·c1 divided by c1 claimed to be c1
#guard match pk (mul x0 x1), pk x1 with
  | some a, some g => !FQpair.checkCandidate a g g
  | _, _ => false
-- forged quotient: zero
#guard match pk (mul x0 x1), pk x1, pk (c 0) with
  | some a, some g, some z => !FQpair.checkCandidate a g z
  | _, _, _ => false
-- malformed candidates are refused by the checks
#guard (pk (p 0 [(0, c 1), (1, c 1)])).isNone            -- exponents not decreasing
#guard (pk (p 0 [(1, c 1), (2, c 1)])).isNone            -- exponents increasing, leading exponent positive (only the sortedness check)
#guard (pk (p 0 [(1, c 0)])).isNone                      -- a zero coefficient
#guard (pk (p 0 [(0, c 5)])).isNone                      -- leading exponent 0
#guard (pk (p 0 [(1, p 0 [(1, c 1)])])).isNone          -- a coefficient in the same variable
#guard (pk (p 2 [(1, c 1)])).isNone                      -- a variable beyond the bound (`FQ 1`: c₀, c₁)
#guard (pk (p 1 [(2, x0), (1, c 3)])).isSome             -- honest

/-! ### The simplifier itself (review of the mutation table: M12) -/

def pr01 : Option (FQpair 1) := do
  let a ← pk (mul x0 x1)
  let b ← pk x1
  FQpair.mkPair a b
-- `c₀c₁ / c₁`: the simplifier keeps the class …
#guard match pr01 with
  | some x => FQpair.relB (FQpair.simp x) x
  | none => false
-- … and reduces it to `c₀ / 1`
#guard match pr01 with
  | some x => (sub (FQpair.simp x).n.val x0).isZero && (sub (FQpair.simp x).d.val (c 1)).isZero
  | none => false

/-! ### `ConstSpan` (decision 1 (a)): the basis and the coordinates -/

def fr (F : List F1) (a : F1) : List ℚ :=
  (List.range (ConstSpan.width F)).map fun i =>
    if h : i < ConstSpan.width F then ConstSpan.frame F a ⟨i, h⟩ else 0
#guard ConstSpan.width [c0, 2 * c0] = 1
#guard ConstSpan.width [c0, c1] = 2
#guard ConstSpan.width [c0, c1, c0 + c1] = 2
#guard fr [c0, c1] (3 * c0 + c1) = [3, 1]
#guard ConstSpan.width [1 / c0, c1 / c0] = 2
#guard fr [1 / c0, c1 / c0] ((2 + c1) / c0) = [2, 1]
-- the same element by another computation (another representative): the same coordinates
#guard fr [1 / c0, c1 / c0] ((2 * c1 + c1 * c1) / (c0 * c1)) = [2, 1]
-- an element outside the span: zero coordinates (frame_inj needs the span)
#guard fr [c0] c1 = [0]

/-! ### ADR 0044's front end over `FQ 0` (the same answers as over `QT 0`) -/

abbrev E := ExprK (FQ 0)
def cc : E := .cst (FQ.fvar 0 0)
def X : E := .x
def kind {e : E} : ParamResult e → String
  | .ran _ _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"
def run (e : E) : String := kind (integrateP buildS e)
#guard run (.mul X (.log (.mul cc X))) == "integral"
#guard run (.inv (.log (.mul cc X))) == "notElementary"
#guard run (.mul (.log (.add X cc)) (.inv X)) == "notElementary"
#guard run (.inv (.add (.zpow X 2) cc)) == "integral"
#guard run (.exp (.mul cc X)) == "refused: an exp step (S2b)"

end Risch.FF.Tests
```
