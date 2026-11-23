# ADR 0056: F2, factorization over a number field `ℚ(α)` by Trager's norm method

- **Status: signed off by the lead, 2026-11-22, as v2** (v1, `db628cc3`, with the review's fixes
  folded in; §Sign-off). Nothing is built. The Lean text (Appendix A) compiles against `main`. Its
  definitions are computable and are the signed-off bodies; the stage statements are `sorry` until
  built. The tests (Appendix B) run the definitions, and the deliverable through the interface.
- **Review:** `notes/reviews/2026-11-22-adr56.md` (REPORT.md verbatim, the resolutions, the
  provenance check).
- **Built (branch `f2-build`, 2026-11-22):** F2-S1–S5 proved, axioms `propext`, `Classical.choice`,
  `Quot.sound` (§Build). Trust base signed off by the lead (2026-11-22): `Test/Adr56Statements.lean`,
  `scripts/test_adr56_statements.py`, their `ci.yml` and `fullsuite.sh` lines, lemma-map row
  `RISCH-0056-1` (§Build, sign-off).
- **Next:** the gate merge of `f2-build`; then M1c (ADR 0054).
- **Depends on:**
  - ADR 0052, signed off: B-D2 `FactorSystem`, B-D3 `FactorDeliverable` (F2's obligation), B-S3
    (the irreducibility half from a factorization system), decision 5 (the interface principle), F1's
    `factorQ` with completeness (F-S5 `factorQ_spec`).
  - ADR 0033, signed off: the field `NF P` (E2, E4 `NF.instField`), `card_emb`.
  - ADR 0054, signed off: M1-D1 `sqfreeQ` (reused as the squarefreeness test), and its
    `natDegree_resultant_le` and interpolation route (`toPoly_rPoly`) as templates.
- **Consumer:** milestone 1's stage M1c (ADR 0054: fibres over `π` coprime to `T` factor `Yⁿ − T(α)`
  over `ℚ(α) = ℚ[x]/(π)`), and the curve stack over `NF P` (ADR 0052's `K`-generic stack).

## Sign-off (lead, 2026-11-22), verbatim

> ADR 0056 review: copy ~/scratch/review-adr56/REPORT.md into
> notes/reviews/ with the provenance check (replay the reviewer's
> writes). Signed off, with the fixes folded in: L-1 restate the
> bad-shift count (at most d(d−1)·N(N−1) + 1, counting s = 0) in
> shiftBound's docstring, the Summary and F2-S2's plan, with the
> z − 1 over ℚ(3^{1/4}) counterexample as a guard; L-2 #guards through
> factorSystemNF and irrCertNF over the three fields (irreducible and
> reducible inputs), a mutant on the deliverable, normQ 0 == 0 and a
> constant's norm; correct checklist item 5; L-3 name the
> generalization of yun_monic and the assembly to characteristic-0
> fields in F2e and the estimate; L-4 cite normXgcd_fst_toPoly for stop
> trigger 3 and M11's equivalence; L-5 make findShift a structural
> fuel-recursive search (still a plain computable def); L-6 fix F2a's
> rounding, the timing figures, and update ADR 0054's milestone totals
> with F2's new estimate. Record the sign-off, merge the ADR docs-only
> under the lock, and build F2 under its stop triggers, stopping for
> trust-base sign-off before the gate.

**Changes in v2** (the review's findings; details in the review note's resolutions):
- **L-1:** the bad-shift count is `d(d − 1)·N(N − 1) + 1` (`s = 0` counted) in F2-D3's docstring,
  the Summary and F2-S2's plan; guard `!goodShift (z − 1) 0 && goodShift (z − 1) 1` over `ℚ(3^{1/4})`.
- **L-2:** `#guard`s through `factorSystemNF` and `irrCertNF` over the three fields, with
  irreducible and reducible inputs; mutants M16 (the deliverable's `factor`) and M17 (`irrCertNF`'s
  check); `normQ 0 == 0` and two constants' norms; item 5 corrected.
- **L-3:** F2e names the generalization of `yun_monic` and of `factorQ_spec`'s assembly to
  characteristic-0 fields, and the estimate counts them.
- **L-4:** stop trigger 3 and M11's equivalence cite `CompPoly.CPolynomial.normXgcd_fst_toPoly`.
- **L-5:** `findShift` is a structural fuel recursion (`findShiftFrom`, `goodShift`), a plain
  computable `def`; no candidate list is built. F2-S2/S2b are unchanged.
- **L-6:** F2a is 425–1,020; the timings are re-measured (7.9 s); ADR 0054's totals are updated.
- The thesis now has an OCR text layer on `main` (`962d8bb8`); this ADR read it from page images.

## Build (2026-11-22)

`Risch/AlgC/F2/`, 1,163 lines in 10 modules; every statement proved, axioms `propext`,
`Classical.choice`, `Quot.sound`; no stop trigger fired (all stages came in under their calibrated
lower figures).

| stage | modules | lines | calibrated | statements |
|---|---|---|---|---|
| F2a | `Defs` (F2-D1–D6 verbatim), `Norm` | 176 | 425–1,020 | F2-S1 `toPoly_normQ` |
| F2b | `Embed` (the embeddings `φ θ`, the product formula `normQ_map_eq_prod`), `Basic` (lift and shift under `φ θ`; `Norm(bc) = Norm b · Norm c`; `Norm(p) = pᵈ`) | 171 | 1,600–4,000 | (lemmas) |
| F2c | `Shift` | 151 | 1,200–3,000 | F2-S2 `exists_good_shift`, F2-S2b `findShift_spec` |
| F2d | `Lift` (`dvd_normQ`; Theorem 8.16, squarefree case), `Trager` (Theorem 8.17, `trager_step`), `Sqf` | 416 | 2,000–5,000 | F2-S3 `factorSqfNF_spec` |
| F2e | `Factor` (`yun_monic_gen`, the assembly), `Deliver` (F2-D7, D8 verbatim) | 249 | 595–1,360 | F2-S4 `factorNF_spec`, F2-S5 |

**Proof routes that differ from the plan:**
- **Theorem 8.18 (F2c)** is counted over an algebraic closure `E` of `L` directly on
  `Norm(a(z − sα)) = Π_θ a^{ψ θ}(z − s·θ)`: its roots `β + s·θ` are distinct within one `θ` (`a`
  squarefree), and a collision between `θ ≠ θ'` forces `(s : E) = (β' − β)/(θ − θ')`, so at most
  `d(d − 1)·n² ≤ shiftBound a` values are bad (no radical of the norm needed). `sqfreeQ_iff`
  (`sqfreeQ T = true ↔ Squarefree T`) comes from `normXgcd_fst_toPoly`.
- **Theorem 8.16 (F2d)** is proved only where it is used, for a squarefree norm, and by coprimality
  with the cofactor: if `Norm f = w·w'` with `w, w'` coprime and `f ∣ w`, each conjugate `f^{φ θ}`
  divides `w`, so is coprime to `w'`, so `Norm f` is coprime to `w'`, which makes `w'` a unit.
  GCL's proof (p. 380) concludes `Π σᵢ(a) ∣ b` from `σᵢ(a) ∣ b` for each `i`, which needs the
  conjugates pairwise coprime; the argument here does not.
- **Theorem 8.17 (F2d)** matches `normalizedFactors b` with `factorQ`'s factors of the norm by unique
  factorization (`factors_unique`) and shows each normalized `gcd(b, q)` is exactly the factor with
  norm `q`, by squarefreeness of `b`.
- **Two `BEq` instances on `NF P` (F2e).** ADR 0033's `BEq (NF P)` (coefficient vectors) and the one
  `Risch.Poly.yun` derives from `DecidableEq` are not definitionally equal, so polynomial operations
  inside `yun` and in `factorSqfNF` use different instances. The proofs stay at the `toPoly` level
  (Mathlib polynomials, no `BEq`): `yun_monic_gen` is F1's `yun_monic` over any characteristic-0
  field (review L-3), and `tpl_prod` replaces `Risch.Poly.toPoly_list_prod`. No definition changed.

**The lead's sign-off of the build (2026-11-22), verbatim:**

> Signed off: Test/Adr56Statements.lean, scripts/
> test_adr56_statements.py, the ci.yml and fullsuite.sh lines, lemma-map
> row RISCH-0056-1. Record in ADR 0056 the GCL Theorem 8.16 erratum (the
> coprimality step) and the build's actual size as calibration evidence;
> record the two BEq instances on NF P as known debt to resolve at K0.
> Run gate_merge.sh f2-build. […]

**Erratum: GCL Theorem 8.16 (p. 380).** GCL's proof writes `Norm(a) = b·c` with `b, c` coprime and
`a ∣ b`, notes that every conjugate `σᵢ(a)` divides `b`, and concludes `Norm(a) = Π σᵢ(a) ∣ b`.
Divisibility of a product by each factor separately needs the factors pairwise coprime, which the
proof does not establish (and conjugates of an irreducible factor over `F(α)` need not be coprime
in general). The conclusion holds by coprimality with the cofactor instead: each `σᵢ(a)` divides
`b`, so is coprime to `c`; hence `Π σᵢ(a) = b·c` is coprime to `c`, so `c` is a unit
(`isUnit_of_normQ_eq_mul`, `irreducible_normQ`, `Risch/AlgC/F2/Lift.lean`). The build proves the
theorem only where it is used (a squarefree norm), which is all Algorithm 8.10 needs.

**Calibration evidence.** The build is 1,163 lines against 5,820–14,380 calibrated (raw
3,600–8,800): about 0.13–0.32× the raw figures, and under every stage's lower calibrated figure
(F2a 176/425, F2b 171/1,600, F2c 151/1,200, F2d 416/2,000, F2e 249/595). The 2× factor for "a new
completeness proof with no template" over-estimated this piece: Mathlib supplied the resultant's
product formula (`resultant_eq_prod_eval`), unique factorization (`factors_unique`,
`normalizedFactors`) and splitting fields, and F1's assembly carried over almost verbatim.

**Known debt (resolve at K0): two `BEq` instances on `NF P`.** ADR 0033's `instance : BEq (NF P)`
(coefficient vectors, through `Ext P`) and the `instBEqOfDecidableEq` that `Risch.Poly`'s generic
code (`yun`, `gcdU`, `toPoly_list_prod`, …) derives from `DecidableEq` are not definitionally equal,
so a polynomial operation over `NF P` elaborates differently inside generic code and in `NF`-level
code. F2 works around it at the `toPoly` level; a `K`-generic stack (ADR 0052's K0) should settle on
one instance (e.g. derive `NF`'s `BEq` from `DecidableEq`, or state the generic lemmas for any
`LawfulBEq`).

**Tests:** `Test/Adr56.lean` (Appendix B against the library: 42 guards, 8.1 s, 4.3 GB) and
`Test/Adr56Quick.lean` (its first section, the value-level guards for M7 and M14, split out as the
review suggested). **Statement check:** `Test/Adr56Statements.lean` (3.8 s, 4.3 GB; F2-S1–S5
verbatim; F2-D1–D8 by `rfl` copies, `findShiftFrom` by its two equations; R2 guards through
`factorSystemNF` and `irrCertNF` over three fields) and `scripts/test_adr56_statements.py` (15
perturbations fail, 2 honest copies pass).

**Mutation, retargeted to the library (harness rule 10):** `notes/decisions/0056-mutants-build.json` (draft: the 10
library modules in dependency order, 64 proofs `sorry`'d by the harness; tests `Test/Adr56.lean`):
16 caught, M11 equivalent (as in §8, now citing `normXgcd_fst_toPoly`), M7 and M14 caught by a
timeout, `--strict-listings`, exit 0 (BASE 9.3 s, 5,042 MB). M12's and M15's patterns were lengthened
to stay unique in the combined text (the library's statements quote them), with the same
replacements. `notes/decisions/0056-mutants-build-quick.json` (tests `Test/Adr56Quick.lean`): M7
and M14 caught by `#guard`, exit 0.

## The lead's direction (2026-11-22), verbatim

> Next: (1) the hermOf fix: compute hermOf once per run (resZero and
> gcertOf share it), profile it, add a second-curve guard for the run
> (e.g. y² = x⁵ + 1) once it fits 300 s; fix infN's docstring in the
> same change; through the gate with the trust-base items listed for
> sign-off if any. (2) Then draft F2's ADR: factorization over ℚ(α) by
> Trager's norm method (reducing to F1's factorQ), delivering ADR
> 0052's FactorDeliverable ((P : ExtensionParams ℚ) →
> [Fact (Irreducible P.poly)] → FactorSystem (NF P)) computably, with
> completeness proved, through the interface (decision 5); read
> Trager's thesis on the norm method first (~/sources-local/); full
> checklist; stop for my review brief.

> Note: Trager's norm method for factoring over ℚ(α) is in his 1976
> SYMSAC paper ("Algebraic factoring and rational function
> integration"), not mainly the 1984 thesis. Geddes–Czapor–Labahn
> (~/sources-local/geddes-czapor-labahn-algorithms-for-computer-algebra.pdf,
> which has a text layer and which F1 already cites) presents Trager's
> algorithm in its factorization chapter: use that as the primary
> source, with page citations, and check the thesis only for whatever
> it adds.

## Summary

`factorNF P g` factors a nonzero `g ∈ ℚ(α)[z]`, where `ℚ(α) = NF P = ℚ[x]/(m)`:
1. **Squarefree parts.** Yun's algorithm over `ℚ(α)` (the generic `Risch.Poly.yun`, as in F1's
   `factorQ`) gives the parts and their multiplicities.
2. **Trager's step** (GCL Algorithm 8.10), on each squarefree part `a`:
   - shift `a(z) ↦ a(z − sα)` for the least `s = 0, 1, 2, …` whose norm `Norm(a(z − sα)) ∈ ℚ[z]` is
     squarefree;
   - factor that norm by F1's `factorQ`;
   - take the gcd over `ℚ(α)` of the shifted `a` with each irreducible factor of the norm;
   - shift back.

The norm is computed as `res_x(m(x), a(x, z))` by interpolating `d·deg a + 1` univariate resultants
over `ℚ`.

**What makes it complete.** Three facts from GCL §8.8 give the factorization's correctness and its
completeness (every factor irreducible):
- Theorem 8.18 bounds the search: at most `d(d − 1)·N(N − 1) + 1` shifts are bad (counting
  `s = 0`), with `N = d·deg a`;
- Theorem 8.16: the norm of an irreducible factor is a power of an irreducible;
- Theorem 8.17: with a squarefree norm, the gcds are exactly the irreducible factors.

There is no certificate and no checker: soundness and completeness are both theorems about the
computable `factorNF`. `factorSystemNF : FactorDeliverable` packages it through ADR 0052's
interface. The irreducibility service follows by B-S3.

The prototype factors GCL's Example 8.21 into exactly the book's two quadratics. It also handles:
- a case that needs a shift (`z² − 3` over `ℚ(3^{1/4})`, `s = 1`);
- `ℚ(i)` and `ℚ(√2)` examples;
- irreducible inputs;
- repeated factors.

Appendix B (42 guards) runs in 7.9 s.

## Sources read (printed page numbers)

- **Geddes, Czapor, Labahn, *Algorithms for Computer Algebra* (Kluwer 1992), §8.8 "Factoring
  polynomials over algebraic number fields", pp. 378–384** (read from the text layer, with the
  formulas checked against the page images of pp. 383–384):
  - **p. 378:** Trager's algorithm is chosen, a variation of Kronecker's; `F(α) = F[x]/⟨m(x)⟩`.
  - **p. 379:** Theorem 8.15 (symmetric functions). `Norm(β)` is the product of conjugates, and
    `Norm(p) = res_x(p(x, z), m(x))` for `p ∈ F(α)[z]`, viewed as bivariate in `α` and `z`.
  - **p. 380:**
    - `Norm(b·c) = Norm(b)·Norm(c)`;
    - **Theorem 8.16:** if `a` is irreducible over `F(α)`, then `Norm(a)` is a power of an
      irreducible polynomial over `F`;
    - with a squarefree norm, factors of `a` and factors of `Norm(a)` correspond one to one.
  - **p. 381:** **Theorem 8.17:** if `Norm(a)` is squarefree with complete factorization
    `p₁ ⋯ p_k` over `F`, then `a = Π gcd(a, pᵢ)` is a complete factorization over `F(α)`.
  - **p. 382:** the shift `a(z + sα)` to get a squarefree norm, and **Theorem 8.18:** for squarefree
    `a`, `Norm(a(z − sα))` is squarefree except for finitely many `s`. In the proof, the bad `s` are
    the values `(βᵥ − βᵢ)/(αⱼ − αᵤ)`, where the `β` are the roots of the squarefree part of
    `Norm(a)` and the `α` are the conjugates.
  - **p. 383:** **Algorithm 8.10** (`while` the norm is not squarefree, shift by one more `α`;
    factor; gcd; shift back).
  - **pp. 383–384:** **Example 8.21:**
    - `α = 3^{1/4}`, `m = x⁴ − 3`;
    - `f_α = z⁴ + z³ + (2 + α − α²)z² + (1 + α² − 2α³)z − 2`;
    - its norm has degree 16, is squarefree, and splits as two octics `g·h`;
    - `f_α = (z² + (1 − α)z + (1 − α²))(z² + αz + (1 + α²))`.
  - **p. 384:** the method's drawback is growth in degree and coefficient size.
- **Trager, *Integration of Algebraic Functions* (thesis, MIT 1984), read from the page images**
  (it had no text layer then; `main` has since added an OCR layer, `962d8bb8`): it does not
  present the norm method.
  - Chapter 3 (pp. 32–39) uses algebraic factoring as a black box: the absolutely irreducible
    factor of `f(x, y)` is found by factoring over `K[w]/(f₁(w))`, p. 37, step 4.
  - The method is cited as [49], Trager, "Algebraic Factoring and Rational Function Integration",
    Proc. 1976 ACM SYMSAC, pp. 219–226 (p. 83).
  - **What the thesis adds for F2:** that use (absolute irreducibility, M1's scope does not need it)
    and the binomial case `yⁿ − g(x)` (§3.3, p. 38, citing Lang p. 221). Neither changes F2.
- **Trager 1976 itself is not among the local sources; not cited as verified.**

## What exists, what is new

| piece | exists | new here |
|---|---|---|
| the field `ℚ(α)` | ADR 0033's `NF P` with `NF.instField` (computable inverse), `DecidableEq`/`BEq`/`LawfulBEq` | — |
| polynomials over it | `Risch.Poly (NF P)` = `CPolynomial (NF P)`; `CPolynomial.normXgcd` (gcd, normalized) | `liftQ`, `monicNF`, `shiftNF` (F2-D2, D4) |
| squarefree decomposition | `Risch.Poly.yun`, generic over a field with `CharZero`; its completeness `squarefreeFactor_eq_some` | used over `NF P` |
| resultants over `ℚ` | `Risch.Poly.resultant`, `toPoly_resultant` | the norm `normQ` by interpolation (F2-D1, as ADR 0054's `rPoly`) |
| factorization over `ℚ` | F1's `factorQ`, `factorQ_spec` (F-S5) | consumed |
| squarefreeness test | M1-D1 `sqfreeQ` (`normXgcd(N, N′) = 1`) | consumed |
| the search | — | `shiftBound`, `findShift` (F2-D3) |
| Trager's step | — | `factorSqfNF` (F2-D5) |
| factorization over `ℚ(α)` | — | `factorNF` (F2-D6), `factorSystemNF : FactorDeliverable` (F2-D7), `irrCertNF` (F2-D8) |

## Decisions proposed

1. **Trager's method as GCL presents it** (Algorithm 8.10), on Yun's squarefree parts.
   - The alternative, Lenstra-style lattice factoring over number fields, needs much more theory.
   - Trager's method reduces to F1, which is built and complete.
2. **The norm by interpolation.** `Norm(b)(c) = res_x(m, b(x, c))` at `c = 0, …, d·deg b`, by
   `Risch.Poly.resultant` over `ℚ` and `CLagrange.interpolate`. This is ADR 0054's `rPoly` route, and
   it avoids resultants over `ℚ[z]`. The meaning (F2-S1) is Mathlib's `Polynomial.resultant` over
   `ℚ[z]` of `m(x)` and `bivar b`.
3. **A bounded search with a proved bound.**
   - `findShift a (shiftBound a)` takes the least `s ≤ d²·(d·deg a)²` whose shifted norm passes
     `sqfreeQ`, by structural recursion on the fuel (`findShiftFrom`; review L-5: no list of all
     candidates is built, which at M1c's sizes would be up to 1.3·10⁷ cells).
   - Theorem 8.18's count (F2-S2) shows one exists. So the `getD 0` fallback is never reached on the
     statement's inputs, and no `partial def` or well-founded loop is needed (rule R2: a plain
     computable `def`).
   - In practice the first good `s` is small: `0` for Example 8.21, `1` for `z² − 3`.
4. **No checker, no certificate.** F2's soundness (`Π qᵉ = g`) and completeness (each `q`
   irreducible) are both theorems about `factorNF` (F2-S4).
   - A certificate for irreducibility over `ℚ(α)` would itself need F2's theory.
   - The trust base is the statement check (item 14). The product half is also `#guard`ed
     executably (`specOK`).
5. **The irreducibility half by B-S3.** `irrCertNF := (factorSystemNF P).toIrrCert`. Checked
   accelerators can be added later behind the same interface.
6. **Scope:** any monic irreducible `P.poly` of degree `≥ 2` (the `ExtensionParams` invariant
   `two_le`), and any `g`.
   - Degree-1 fields are `ℚ` itself (F1).
   - Towers of extensions are out of scope: a tower is first made primitive, and the consumer M1c
     needs only `ℚ[x]/(π)`.

## Definitions for sign-off (Lean text in Appendix A)

| id | name | what |
|---|---|---|
| F2-D1 | `atZ`, `normAt`, `normQ` (and the meaning `bivar`) | the norm `res_x(m(x), b(x, z)) ∈ ℚ[z]`, interpolated at `d·deg b + 1` points |
| F2-D2 | `shiftNF` | `b(z − s·α)` |
| F2-D3 | `shiftBound`, `findShift` | the bound `d²·(d·deg a)²`; the least `s ≤ fuel` with a squarefree shifted norm |
| F2-D4 | `liftQ`, `monicNF` | `ℚ[z] → ℚ(α)[z]`; `g/lc(g)` |
| F2-D5 | `factorSqfNF` | Trager's step on a monic squarefree `a` (Algorithm 8.10) |
| F2-D6 | `factorNF` | Yun over `NF P`, then `factorSqfNF` per part, with multiplicities; `[]` at `0` |
| F2-D7 | `factorSystemNF` | `FactorDeliverable`: `⟨factorNF, factorNF_spec⟩` |
| F2-D8 | `irrCertNF` | `IrrCertDeliverable`: B-S3's `toIrrCert` |

## Statements for sign-off (Appendix A)

| id | name | statement | source |
|---|---|---|---|
| F2-S1 | `toPoly_normQ` | `tp (normQ b) = resultant (m.map C) (bivar b)` | GCL p. 379 |
| F2-S2 | `exists_good_shift` | monic squarefree `a` ⇒ `∃ s ≤ shiftBound a`, `sqfreeQ (normQ (shiftNF s a))` | GCL Thm 8.18, p. 382 |
| F2-S2b | `findShift_spec` | the search's `s` is good | from F2-S2 |
| F2-S3 | `factorSqfNF_spec` | monic squarefree `a`, `deg a ≥ 1` ⇒ the factors multiply to `a`, are distinct, monic, irreducible | GCL Thms 8.16–8.17, pp. 380–381 |
| F2-S4 | `factorNF_spec` | ADR 0052 B-D2's `spec` for `factorNF` | F2-S3 + Yun + F-S5 |
| F2-S5 | `factorSystemNF_factor` | `(factorSystemNF P).factor = factorNF` (by `rfl`) | — |

**Proof plan.**
- **F2-S1.** Evaluation at `z = c` commutes with the resultant in `x` because `m` is monic in `x`
  and its degree does not drop, giving `normAt b c = (resultant …).eval c` through
  `Risch.Poly.toPoly_resultant`. The degree bound `≤ d·deg b` comes from
  `Risch.AlgC.M1.natDegree_resultant_le`. Then interpolation as in ADR 0054's `toPoly_rPoly`
  (`Lagrange.eq_interpolate_of_eval_eq`).
- **The embeddings.** Over a splitting field, or over `ℂ` through the `d` embeddings `σ : NF P →+* ℂ`
  (`card_emb`), `Polynomial.resultant_eq_prod_eval` gives `Norm(b) = Π_σ b^σ`. This product formula
  is the common tool for F2-S2 and F2-S3.
- **F2-S2.** As GCL's proof:
  - the squarefree part `p` of `Norm(a)` is in `ℚ[z]`, and `a ∣ p` over `ℚ(α)` (`a` is squarefree
    and divides its norm);
  - so `Norm(a(z − sα)) ∣ Norm(p(z − sα)) = Π_{j,i} (z − (s·αⱼ + βᵢ))`, which is squarefree unless
    `s` is one of at most `d(d − 1)·N(N − 1) + 1` values, `N = deg p ≤ d·deg a`: the solutions of
    `s(αⱼ − αᵤ) = βᵥ − βᵢ` with `j ≠ u`, where `v = i` gives `s = 0` (always bad for `d ≥ 2`, since
    `Norm(p(z)) = p(z)^d`; review L-1, guarded on `z − 1` over `ℚ(3^{1/4})`);
  - `shiftBound a + 1 = d²N² + 1` candidates exceed that count;
  - `sqfreeQ N = true ↔ Squarefree (tp N)` holds over `ℚ` (`normXgcd`'s gcd with the derivative,
    perfect field).
- **F2-S3.**
  - **Theorem 8.16 (GCL p. 380):** the norm of an irreducible factor `aⱼ` of `b` is a power of an
    irreducible. Proof: `aⱼ` divides one coprime factor of a splitting of its norm, and so do all
    its conjugates.
  - **Theorem 8.17 (p. 381):** with `Norm(b)` squarefree, each `Norm(aⱼ)` is irreducible and they
    are distinct, so `gcd(b, pᵢ)` is exactly one `aⱼ`. `normXgcd`'s gcd is the normalized gcd
    (`CompPoly.CPolynomial.normXgcd_fst_toPoly`), and `monicNF` makes it monic in any case.
  - The shift is a ring automorphism of `ℚ(α)[z]`, so it preserves irreducibility, distinctness and
    products.
  - `factorQ_spec` (F-S5) gives the factors of the norm.
- **F2-S4.**
  - **Yun:** `Risch.Poly.squarefreeFactor_eq_some` over `NF P` (`CharZero`) gives squarefree,
    pairwise coprime parts with `lc · Π aᵢⁱ = g`. It does not give monicity (review L-3):
    F1's `yun_monic` is stated for `PQ` only, so F2e generalizes it to a characteristic-0 field
    (its proof uses the generic `exists_good`), and likewise `factorQ_spec`'s assembly.
  - **Each part:** F2-S3.
  - **Distinct factors across parts:** the parts are coprime.
  - **Constant parts** (`deg = 0`, so `= 1` for monic parts) are dropped.
  - This is F1's `factorQ_spec` argument with `factorSqf` replaced by `factorSqfNF`.

## Pre-sign-off checklist

### 1. Rule 9c table

| stage / checker | input | witness or problem data |
|---|---|---|
| `factorNF` | `P` (the field: the caller's `μ`, with `Fact (Irreducible P.poly)` from a passing `checkIrrZ`) | problem data, from the caller |
| `factorNF` | `g` | problem data, from the caller |
| `factorNF` → Yun | the parts | computed from `g` |
| `factorSqfNF` | `a` (one Yun part) | computed |
| `findShift` | `s` | computed (search) from `a` |
| `normQ` | the norm | computed from the shifted `a` |
| `factorQ` (F1) | the norm's factors | computed (F1, complete) |
| the lift | `gcd(b, liftQ p)` | computed |

There are no witnesses at all: nothing is supplied but `P` and `g`, and every sub-problem is computed
from them.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| characteristic `p`, zero derivation | not applicable (`ℚ(α)` has characteristic 0; no derivation) | — |
| `g = 0` | `factorNF 0 = []` (B-D2's `spec` is only for `g ≠ 0`) | `factorNF 0 == []` |
| `g` a nonzero constant | `[]`, and `C (lc g) · 1 = g` | `factorNF (cz 5) == []`, `specOK` |
| `g` linear | `[(g, 1)]` | `factorNF (Z + α)` |
| `g` not monic | `lc` taken out; the factors are monic | `2z² − 6` over `ℚ(3^{1/4})` |
| a repeated factor | Yun's multiplicities | `(z − α)²(z + 1)` gives `[(1,1), (1,2)]` |
| a repeated factor that splits further | Yun, then Trager | `(z² − 3)³` gives `[(1,3), (1,3)]` |
| `0` a root | `z²` gives `[(z, 2)]` | `shape (Z ^ 2)` |
| a rational `g` that splits over `ℚ(α)` (norm a perfect power at `s = 0`) | a shift is needed | `z² − 3` over `ℚ(3^{1/4})`: `sqfreeQ` fails at `s = 0`; `findShift = 1` |
| `g` the modulus itself | splits off `(z − α)` | `z⁴ − 3 = (z − α)(z + α)(z² + α²)` |
| `d = 2` fields | — | `ℚ(i)`: `z² + 1`, `z⁴ + 1`; `ℚ(√2)`: `z⁴ + 1` |
| the pieces at trivial data | `Norm(1) = 1`, `Norm(z − 1) = (z − 1)⁴`, shift by `0` is the identity, shift by `−1` undoes `1`, `liftQ` of `z² − 3` | Appendix B |
| **F2-S3 outside its call-site shape** (item 2's last paragraph) | its hypotheses are needed: on a non-squarefree input no shift helps (`(z − α)²` comes back whole, and is not irreducible); on a non-monic input the monic factors do not multiply to `a` | `factorSqfNF ((Z − α)²) == [(Z − α)²]`; `(factorSqfNF (2z² − 6)).prod != 2z² − 6` |
| degenerate witnesses | none: F2 takes no witnesses | — |

### 3. Honest-input controls

`factorSqfNF` has two "do not split" exits: `deg ≤ 1`, and a norm with at most one irreducible
factor. The tests show that irreducible inputs take them, and that reducible inputs do not:

| input | field | outcome |
|---|---|---|
| `z² + 3` | `ℚ(3^{1/4})` (real) | one factor |
| `z² − 2` | `ℚ(i)` | one factor |
| `z² − 3` | `ℚ(√2)` | one factor |
| `z³ − 2` | `ℚ(√2)` | one factor |
| `f_α` (Example 8.21), `z² − 3`, `z⁴ − 3` | `ℚ(3^{1/4})` | split |
| `z² + 1`, `z⁴ + 1` | `ℚ(i)` | split |
| `z⁴ + 1` | `ℚ(√2)` | split |

### 4. No unstated signatures

Every definition has a stated lemma:
- `normQ`: F2-S1;
- `findShift`: F2-S2b;
- `factorSqfNF`: F2-S3;
- `factorNF`: F2-S4;
- `factorSystemNF`: F2-S5;
- `irrCertNF`: B-S3.

The helpers `atZ`, `normAt`, `shiftNF`, `liftQ` and `monicNF` are covered through these.

### 5. Path coverage

`factorNF g` has these branches:
- `g = 0`;
- the Yun parts, each either constant (dropped) or passed to `factorSqfNF`;
- in `factorSqfNF`: `deg ≤ 1`, `ps.length ≤ 1`, or the split, with `s = 0` or `s > 0`.

Each branch lands in F2-S4 or F2-S3. End-to-end tests through every stage on real inputs:
- **Example 8.21:** Yun → one part → `s = 0` → `factorQ` into two octics → two gcds → shift back by
  `0`;
- **`z² − 3`:** `s = 1`;
- **`(z² − 3)³`:** Yun's third part, then a shift.

**The consumer's path.** M1c calls `factorNF` through `FactorDeliverable` on `Yⁿ − T(α)` over
`ℚ[x]/(π)`. That is in stage M1c (ADR 0054), not here.

**Against ADR 0052's claims.** B-D3 asks for a computable `FactorDeliverable`, `#guard`ed through
the interface on real inputs. `factorSystemNF` is a plain `def`.

- **Guarded now** (corrected in v2, review L-2): `#guard` evaluates through `factorSystemNF` even
  while its proof field is a `sorry` (only `#eval` refuses such a term). Appendix B guards
  `(factorSystemNF P).factor` and `(irrCertNF P).check` over `ℚ(3^{1/4})`, `ℚ(i)` and `ℚ(√2)`, on
  irreducible and reducible inputs, and the mutation table includes mutants on both (M16, M17).
- **At the build,** the statement check (item 14) keeps these guards.

### 6. Stand-ins

None. No test hand-supplies a stage's output.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the computed norm is not the norm (interpolation degree, evaluation) | wrong factor count, a false irreducible | `toPoly_normQ` |
| no shift with a squarefree norm within the bound | the fallback `s = 0` with a non-squarefree norm: a reducible factor returned as irreducible | `exists_good_shift`, `findShift_spec` |
| the gcd lifts are not the irreducible factors (Theorem 8.17) | a reducible "factor", or a product `≠ a` | `factorSqfNF_spec` (its irreducibility and product conjuncts) |
| the shift back is wrong | factors of the shifted polynomial returned | `factorSqfNF_spec` (the product conjunct) |
| a factor of the norm lifts to `1` or repeats | `Nodup` fails, or a constant "factor" | `factorSqfNF_spec` (distinctness; irreducibility excludes units) |
| Yun's parts wrong over `NF P` | wrong multiplicities | `factorNF_spec` (the product conjunct) |
| constant Yun parts kept | factors `(1, k)` | `factorNF_spec` (irreducibility excludes 1) |
| two parts share a factor | `Nodup` fails | `factorNF_spec` (distinctness) |
| the deliverable is not `factorNF` | the interface hides another function | `factorSystemNF_factor` |

`python3 scripts/check_failure_sites.py notes/decisions/0056-f2-norm-factor.md --section "7. Failure-site table" --draft ~/scratch/adr56/Draft.lean --root .`:

```
failure-site check passed (9 rows, draft /home/claude/scratch/adr56/Draft.lean)
exit 0
```

Negative control (`factorSystemNF_factor` → `factorSystemNF_factor_typo`, `~/scratch/adr56/Neg1.md`):

```
FAIL row the deliverable is not `factorNF`: names no theorem/lemma of the draft; undeclared: factorSystemNF_factor_typo
exit 1
```

### 8. Mutation table (`scripts/mutate_common.py --strict-listings`; spec `notes/decisions/0056-mutants.json`)

Command: `nice -n 19 systemd-run --user --scope -q -p MemoryMax=20G -p MemorySwapMax=0 -p OOMPolicy=continue python3 scripts/mutate_common.py ~/scratch/adr56/mutants.json --root . --strict-listings --timeout 600` (spec copied as `notes/decisions/0056-mutants.json`). Exit code **0**. BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (8.1 s, peak 5284 MB)

| mutant | result |
|---|---|
| M1 findShift: always s = 0 | caught |
| M2 shiftBound: 0 | caught |
| M3 factorSqfNF: no shift back | caught |
| M4 factorSqfNF: shifted back the wrong way | caught |
| M5 normQ: one interpolation point short | caught |
| M6 normAt: evaluated at c + 1 | caught |
| M7 factorNF: Yun skipped | caught (timeout: the draft alone finished in 2.6 s; BASE 8.1 s) |
| M8 factorSqfNF: never splits | caught |
| M9 factorSqfNF: quadratics taken as irreducible | caught |
| M10 liftQ: coefficients shifted | caught |
| M11 monicNF: no normalization | survives (equivalent: CompPoly's normXgcd returns the normalized gcd: CompPoly.CPolynomial.normXgcd_fst_toPoly gives (normXgcd p q).1.toPoly = normalize (EuclideanDomain.gcd p.toPoly q.toPoly), monic when nonzero over a field (review L-4); so monicNF is a no-op on its output. It is kept so that F2-S3's monicity is local) |
| M12 factorNF: multiplicities off by one | caught |
| M13 factorNF: constant Yun parts kept | caught |
| M14 findShift: squarefreeness test inverted | caught (timeout: the draft alone finished in 2.6 s; BASE 8.1 s) |
| M15 factorSqfNF: gcd with the unshifted a | caught |
| M16 factorSystemNF: another factor function | caught |
| M17 irrCertNF: check weakened to g ≠ 0 | caught |

```
summary: 16 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 2 caught by a timeout ['M7', 'M14'], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
WARNING: 2 mutants caught only by a timeout ['M7', 'M14']: add a value-level #guard that reaches each (as ADR 0039's XM20 fix did); exit status unchanged
```

M16 also breaks F2-S5's `rfl` (its 2 other errors), so the statement catches it as well as the
interface guards.

**M7 and M14 caught by value-level guards.** Under these two mutants the bounded search runs to its
bound on the degree-4 test inputs, so the full compile times out, and the harness ignores partial
output by design (its rule 11). Appendix B's first section has quick guards that reach both (a
repeated factor over `ℚ(i)`, bound 64; `findShift` with fuel 3). A second run of the same harness on
`notes/decisions/0056-mutants-quick.json` (M7 and M14; the tests are Appendix B up to that section,
`~/scratch/adr56/QuickTests.lean`) catches both by `#guard`, exit code **0** (the review found this
arrangement acceptable; at the build, keep both specs or move the quick guards to their own `Test/`
file):

| mutant | result |
|---|---|
| M7 factorNF: Yun skipped | 1 #guard failures, 0 other errors → caught |
| M14 findShift: squarefreeness test inverted | 2 #guard failures, 0 other errors → caught |

```
summary: 2 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
```

### 9–14.

- **9 (corpus reach):** no corpus claim. Performance: Appendix B (8 fields and polynomials, up to a
  degree-16 norm; 42 guards) runs in 7.9 s (4.6 GB peak). The cost is dominated by the norm's
  `d·deg a + 1` resultants and by F1 on a norm of degree `d·deg a`. GCL p. 384 notes the method's
  growth. M1c's inputs (`Yⁿ − T(α)`, `n ≤ 9`, `d = deg π`) are measured at M1c.
- **10 (non-vacuity):** the tests run on real fields, from F1's `zcertOf` checked by
  `checkIrrZ`/`fact_irreducible_of_checkIrrZ`, and include split and irreducible outcomes.
- **11 (routing):** no routing change.
- **12 (non-vacuous negative controls):**
  - the hypotheses of F2-S3 are shown needed (item 2's last row);
  - a non-squarefree norm at `s = 0` is shown on a real input (`z² − 3`), so the search is
    exercised.
- **13 (`ImplSound`/`ImplDecides`):** not applicable.
- **14 (statement check):** `Test/Adr56Statements.lean`, with its negative-control script, created
  at the build (trust base: sign-off then).
  - It pins F2-D1–D8 by `rfl` copies and F2-S1–S5 verbatim with `type_of%` and `#same_binders`.
  - Under R2 it `#guard`s `(factorSystemNF P).factor` and `irrCertNF` through the interface on
    `ℚ(3^{1/4})`, `ℚ(i)` and `ℚ(√2)`.
  - `native_decide` is used only for the test fields' `Fact` instances, through F1's `zcertOf`.

## Stages, timeboxes, stop triggers

Calibration as in ADR 0054: raw author figures, then a factor of 0.85 for a direct paper algorithm
on existing pieces, 2× for a new completeness proof.

| stage | content | statements | raw | factor | calibrated |
|---|---|---|---|---|---|
| F2a | the norm: computation, degree bound, interpolation, the resultant meaning | S1 | 500–1,200 | 0.85 | 425–1,020 |
| F2b | the product formula over the embeddings; the norm's multiplicativity and behaviour under the shift | (lemmas for S2, S3) | 800–2,000 | 2× | 1,600–4,000 |
| F2c | Theorem 8.18 with the counted bound | S2, S2b | 600–1,500 | 2× | 1,200–3,000 |
| F2d | Theorems 8.16–8.17; the gcd lift; the shift back | S3 | 1,000–2,500 | 2× | 2,000–5,000 |
| F2e | Yun over `NF P` (`yun_monic` and `factorQ_spec`'s assembly generalized from `PQ` to a characteristic-0 field; review L-3), the deliverable, the statement check | S4, S5 | 700–1,600 | 0.85 | 595–1,360 |
| **total** | | | | | **5,820–14,380** |

ADR 0054's estimate for F2 was 2,600–6,800 calibrated, with completeness; its milestone totals are
updated with this one (+3,220–7,580: 28,510–74,680 with TD-S fallback (d), 32,510–83,680 with route
(a); recorded in ADR 0054's §Stages). This one is higher because
Theorems 8.16–8.18 have no template in the repository. The norm's product formula over the
embeddings is new (ADR 0033's `card_emb` gives the embeddings, not the formula).

**Order:** F2a → F2b → F2c ∥ F2d → F2e. Merge at milestones: F2a–F2b, then F2c–F2e.

**Stop triggers** (stop and report to the lead):
1. A stage exceeds twice its calibrated upper figure.
2. A statement is false on its scope (as ADR 0054's trigger 7): report the counterexample.
3. `normXgcd`'s gcd over `NF P` turns out not to be normalized or not provably the gcd (the lift
   needs both). Already settled by `CompPoly.CPolynomial.normXgcd_fst_toPoly` (review L-4); kept
   as a trigger for the lift's proof.
4. The performance on M1c's inputs is above the test limits (300 s per test file).
5. A definition must change after sign-off.

## Commands run (2026-11-22)

All Lean compiles ran under
`nice -n 19 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0`, in
`~/scratch/wt-hermof` (`main` at `3db26468` plus the M1⁰ speed-ups, which do not touch `Risch/Fac`,
`Risch/NumField` or `Risch/Rational`).

| command | result |
|---|---|
| `pdftoppm` pages 4–5, 32–39, 81–83 of `~/sources-local/trager1984-thesis.pdf` (no text layer); read | contents; Ch. 3; references (above) |
| `pdftotext -layout` GCL; §8.8 read (printed pp. 378–384); `pdftoppm` PDF pages 393–394 (printed 383–384) | as in §Sources read |
| `lake env lean ~/scratch/f2/Proto.lean` (the prototype) | Example 8.21 → two quadratics, one GCL's `g1`; `z² − 3` → two linear factors (`s = 1`); `z² + 3` irreducible; `(z − α)²(z + 1)` → multiplicities 2, 1 |
| `lake env lean ~/scratch/f2/Chk.lean`, `Chk2.lean` (`#check` of every cited name) | all found except `Fintype (NF P →+* ℂ)` (not synthesized: the meaning uses `Polynomial.resultant` instead) and `Polynomial.resultant_map` (does not exist; not cited) |
| `cat Draft.lean TestsBody.lean > Compiled.lean; lake env lean Compiled.lean` (v1) | no errors; 5 `sorry` warnings (the statements); 6.3 s, 4.6 GB |
| the same (v2: 42 guards) | no errors; 5 `sorry` warnings; 7.9 s, 4.6 GB |
| `python3 scripts/check_failure_sites.py …` (§7) | passed (9 rows), exit 0; typo control exit 1 |
| `mutate_common.py mutants.json …` (§8; v1) | 14 caught (2 by a timeout), 1 equivalent (M11), exit 0 |
| the same (v2: M1/M14 retargeted to `findShift`/`goodShift`, M16, M17 added) | 16 caught (2 by a timeout), 1 equivalent (M11), exit 0 |
| `mutate_common.py mutants_quick.json …` (§8; v1 and v2) | M7, M14 caught by `#guard`, exit 0 |
| `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr56/reserve_merge.sh` | the reservation row on `main` (`fcea84a5`; docs-only) |

## Appendix A: the Lean draft (`~/scratch/adr56/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0056 (v2, signed off): F2, factorization over a number field `ℚ(α)` by Trager's norm method

The definitions are computable and are the proposed bodies; the stage statements are `sorry`
until built. Source: Geddes–Czapor–Labahn, *Algorithms for Computer Algebra*, §8.8, pp. 378–384
(Theorems 8.15–8.18, Algorithm 8.10), presenting Trager (SYMSAC 1976).
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-! ## The norm (GCL p. 379: `Norm(b) = res_x(b(x, z), m(x))`) -/

/-- `B(x, c) = Σₖ cᵏ·bₖ(x)`: the coefficients' representatives of degree `< d` in `x`, at `z = c`. -/
def atZ (b : Poly (NF P)) (c : ℚ) : PQ :=
  ((List.range (b.natDegree + 1)).map fun k => pC (c ^ k) * (b.coeff k).toCPoly).sum

/-- `Norm(b)(c) = res_x(m(x), B(x, c))` (`Risch.Poly.resultant`, over `ℚ`). -/
def normAt (b : Poly (NF P)) (c : ℚ) : ℚ := Risch.Poly.resultant (modulusC P) (atZ b c)

/-- **F2-D1. The norm** `Norm(b) ∈ ℚ[z]`, interpolated at the `d·deg b + 1` points `0, 1, …`. -/
def normQ (b : Poly (NF P)) : PQ :=
  CPolynomial.CLagrange.interpolate (Finset.range (P.d * b.natDegree + 1)) (fun j : ℕ => (j : ℚ))
    fun j => normAt b j

/-- The norm's meaning: `b` as a polynomial in `x` (outer) over `ℚ[z]` (inner), through the power
basis of `NF P`. -/
noncomputable def bivar (b : Poly (NF P)) : ℚ[X][X] :=
  ∑ k ∈ Finset.range (b.natDegree + 1), ∑ i : Fin P.d,
    Polynomial.C (Polynomial.C ((b.coeff k).coord i) * Polynomial.X ^ k) * Polynomial.X ^ (i : ℕ)

/-! ## The shift (GCL pp. 382–383) -/

/-- **F2-D2. The shift** `b(z − s·α)`. -/
def shiftNF (s : ℚ) (b : Poly (NF P)) : Poly (NF P) :=
  ((List.range (b.natDegree + 1)).map fun k =>
    CPolynomial.C (b.coeff k) * (CPolynomial.X - CPolynomial.C (NF.ofRat s * NF.gen)) ^ k).sum

/-- **F2-D3. The search bound** (Theorem 8.18's finite exceptional set, counted): at most
`d(d − 1)·N(N − 1) + 1` values `s` are bad (the `+ 1` is `s = 0`, always bad on the proof's route
when `d ≥ 2`, since `Norm(p(z)) = p(z)^d`), `N = d·deg a`, so `0, …, d²·N²` contains a good one. -/
def shiftBound (a : Poly (NF P)) : ℕ := P.d ^ 2 * (P.d * a.natDegree) ^ 2

/-- Is the shift `s` good: `Norm(a(z − sα))` squarefree (`sqfreeQ`, M1-D1)? -/
def goodShift (a : Poly (NF P)) (s : ℕ) : Bool := M1.sqfreeQ (normQ (shiftNF (s : ℚ) a))

/-- The search from `s` on, `fuel` more steps (structural recursion on `fuel`; review L-5: no list
of all candidates is built). -/
def findShiftFrom (a : Poly (NF P)) : ℕ → ℕ → Option ℕ
  | 0, s => if goodShift a s then some s else none
  | fuel + 1, s => if goodShift a s then some s else findShiftFrom a fuel (s + 1)

/-- **F2-D3. The shift search** (Algorithm 8.10's `while` loop, bounded): the least `s ≤ fuel` with
`Norm(a(z − sα))` squarefree, else `0`. -/
def findShift (a : Poly (NF P)) (fuel : ℕ) : ℕ := (findShiftFrom a fuel 0).getD 0

/-! ## Lifting the factors of the norm (GCL Theorem 8.17, p. 381) -/

/-- **F2-D4.** A polynomial over `ℚ` as one over `NF P`. -/
def liftQ (p : PQ) : Poly (NF P) :=
  ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i)) * CPolynomial.X ^ i).sum

/-- **F2-D4.** `g / lc(g)`. -/
def monicNF (g : Poly (NF P)) : Poly (NF P) := CPolynomial.C g.leadingCoeff⁻¹ * g

/-- **F2-D5. Trager's factorization of a monic squarefree `a`** (Algorithm 8.10): shift until the
norm is squarefree, factor the norm over `ℚ` (F1's `factorQ`), take each factor's gcd with the
shifted `a` over `NF P`, shift back. -/
def factorSqfNF (a : Poly (NF P)) : List (Poly (NF P)) :=
  if a.natDegree ≤ 1 then [a] else
  let s := findShift a (shiftBound a)
  let b := shiftNF (s : ℚ) a
  let ps := factorQ (normQ b)
  if ps.length ≤ 1 then [a] else
  ps.map fun pe => shiftNF (-(s : ℚ)) (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)

/-- **F2-D6. Factorization over `NF P`:** `g ≠ 0` ↦ the monic irreducible factors with their
multiplicities (Yun over `NF P`, then `factorSqfNF` on each squarefree part, as F1's `factorQ`);
`[]` for `g = 0`. -/
def factorNF (g : Poly (NF P)) : List (Poly (NF P) × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqfNF ae.1).map fun q => (q, ae.2)

/-! ## Statements -/

/-- **F2-S1 (the norm is computed; GCL p. 379).** `normQ b` is the resultant in `x` of `m(x)` and
`b(x, z)`. -/
theorem toPoly_normQ (b : Poly (NF P)) :
    tp (normQ b) = Polynomial.resultant (P.poly.map Polynomial.C) (bivar b) := by
  sorry

/-- **F2-S2 (a good shift exists below the bound; GCL Theorem 8.18, p. 382).** -/
theorem exists_good_shift (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    ∃ s ≤ shiftBound a, M1.sqfreeQ (normQ (shiftNF (s : ℚ) a)) = true := by
  sorry

/-- **F2-S2b (the search finds one).** -/
theorem findShift_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    M1.sqfreeQ (normQ (shiftNF (findShift a (shiftBound a) : ℚ) a)) = true := by
  sorry

/-- **F2-S3 (Trager's step is a complete factorization; GCL Theorems 8.16–8.17, pp. 380–381).** -/
theorem factorSqfNF_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a))
    (hd : 1 ≤ a.natDegree) :
    (factorSqfNF a).prod = a ∧ (factorSqfNF a).Nodup ∧
      ∀ q ∈ factorSqfNF a, q.leadingCoeff = 1 ∧ Irreducible (tp q) := by
  sorry

/-- **F2-S4 (factorization over `NF P`; ADR 0052 B-D2's `spec`).** -/
theorem factorNF_spec (g : Poly (NF P)) (hg : g ≠ 0) :
    CPolynomial.C g.leadingCoeff * ((factorNF g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factorNF g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorNF g, qe.1.leadingCoeff = 1 ∧ Irreducible (tp qe.1) ∧ 1 ≤ qe.2 := by
  sorry

/-- **F2-D7. F2's deliverable** (ADR 0052 B-D3): a factorization system over every number field
it is handed, computable. -/
def factorSystemNF : FactorDeliverable := fun _ _ => ⟨factorNF, factorNF_spec⟩

/-- **F2-S5 (the deliverable is `factorNF`).** -/
theorem factorSystemNF_factor (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] :
    (factorSystemNF P).factor = factorNF := rfl

/-- **F2-D8. The irreducibility half** (ADR 0052 B-S3: `FactorSystem.toIrrCert`). -/
def irrCertNF : IrrCertDeliverable (fun _ => Unit) := fun P _ => (factorSystemNF P).toIrrCert

end Risch.AlgC.F2
```

## Appendix B: the tests (`~/scratch/adr56/TestsBody.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0056 v2: tests (appended to the draft) -/

namespace Risch.AlgC.F2.T56
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs

/-! ### The fields: `ℚ(3^{1/4})` (GCL Example 8.21), `ℚ(i)`, `ℚ(√2)`. `Fact` from F1's `ZCert`
producer, checked by `native_decide` (tests only; CompPoly's arithmetic is well-founded recursion). -/
def m4 : PQ := q [-3, 0, 0, 0, 1]
theorem m4d : 2 ≤ m4.natDegree := by native_decide
abbrev P4 : CompPoly.Extension.ExtensionParams ℚ := nfParams m4 m4d
instance : Fact (Irreducible P4.poly) := fact_irreducible_of_checkIrrZ m4 m4d (zcertOf m4) (by native_decide)
def mi : PQ := q [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by native_decide)
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)

section
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
def Z : Poly (NF P) := CPolynomial.X
def cz (c : NF P) : Poly (NF P) := CPolynomial.C c
/-- The parts of B-D2's `spec` that are executable: `lc · Π qᵉ = g`, the factors distinct and
monic, every `e ≥ 1`. (Irreducibility is not executable; the counts and shapes below pin it.) -/
def specOK (g : Poly (NF P)) : Bool :=
  CPolynomial.C g.leadingCoeff * ((factorNF g).map fun qe => qe.1 ^ qe.2).prod == g &&
  ((factorNF g).map (·.1)).Nodup && (factorNF g).all fun qe => qe.1.leadingCoeff == 1 && 1 ≤ qe.2
/-- The sorted `(degree, multiplicity)` profile. -/
def shape (g : Poly (NF P)) : List (ℕ × ℕ) :=
  ((factorNF g).map fun qe => (qe.1.natDegree, qe.2)).mergeSort fun a b => a ≤ b
end

def α4 : NF P4 := NF.gen
def i : NF Pi := NF.gen
def r2 : NF P2 := NF.gen

/-! ### Quick value-level guards (first, so that they are reached even where a mutant makes the
bounded search run to its bound) -/
-- the search with a small explicit fuel: `s = 0` is bad for `z² − 3` over `ℚ(3^{1/4})`, `s = 1` good
#guard findShift (Z ^ 2 - cz 3 : Poly (NF P4)) 3 == 1
-- a repeated factor over `ℚ(i)` (bound 64): Yun's multiplicity
#guard shape ((Z + 1) ^ 2 : Poly (NF Pi)) == [(1, 2)]
-- `normXgcd`'s gcd is already monic on these inputs (so `monicNF` is a no-op there; M11)
#guard (CPolynomial.normXgcd (Z ^ 2 + 1 : Poly (NF Pi)) (CPolynomial.C (2 : NF Pi) * (Z - cz i))).1.leadingCoeff == 1
-- F2-S3's hypotheses are needed (item 2, outside the call-site shape): a non-squarefree input comes
-- back whole (no shift makes its norm squarefree), and is not irreducible; a non-monic input's monic
-- factors do not multiply to it
#guard factorSqfNF ((Z - cz i) ^ 2 : Poly (NF Pi)) == [((Z - cz i) ^ 2 : Poly (NF Pi))]
#guard (factorSqfNF (cz 2 * Z ^ 2 + cz 2 : Poly (NF Pi))).prod != (cz 2 * Z ^ 2 + cz 2 : Poly (NF Pi))

/-! ### GCL Example 8.21 (p. 383–384), verbatim: `f_α = (z² + (1 − α)z + (1 − α²))(z² + αz + (1 + α²))` -/
def fα : Poly (NF P4) := Z ^ 4 + Z ^ 3 + cz (2 + α4 - α4 ^ 2) * Z ^ 2 + cz (1 + α4 ^ 2 - 2 * α4 ^ 3) * Z - cz 2
def g1 : Poly (NF P4) := Z ^ 2 + cz (1 - α4) * Z + cz (1 - α4 ^ 2)
def h1 : Poly (NF P4) := Z ^ 2 + cz α4 * Z + cz (1 + α4 ^ 2)
#guard specOK fα && shape fα == [(2, 1), (2, 1)]
#guard (factorNF fα).any (·.1 == g1) && (factorNF fα).any (·.1 == h1)
-- its norm is squarefree at s = 0 (GCL p. 384), of degree 16, and factors in two octics over ℚ
#guard M1.sqfreeQ (normQ fα) && (normQ fα).natDegree == 16 && findShift fα (shiftBound fα) == 0
#guard (factorQ (normQ fα)).map (·.1.natDegree) == [8, 8]

/-! ### A shift is needed: `z² − 3 = (z − α²)(z + α²)` over `ℚ(3^{1/4})`; its norm `(z² − 3)⁴` is not
squarefree at `s = 0` -/
#guard !M1.sqfreeQ (normQ (Z ^ 2 - cz 3 : Poly (NF P4)))
#guard findShift (Z ^ 2 - cz 3 : Poly (NF P4)) (shiftBound (Z ^ 2 - cz 3 : Poly (NF P4))) == 1
#guard specOK (Z ^ 2 - cz 3 : Poly (NF P4)) && shape (Z ^ 2 - cz 3 : Poly (NF P4)) == [(1, 1), (1, 1)]
#guard (factorNF (Z ^ 2 - cz 3 : Poly (NF P4))).any (·.1 == Z - cz (α4 ^ 2))
-- the modulus over its own field: z⁴ − 3 = (z − α)(z + α)(z² + α²)
#guard specOK (Z ^ 4 - cz 3 : Poly (NF P4)) && shape (Z ^ 4 - cz 3 : Poly (NF P4)) == [(1, 1), (1, 1), (2, 1)]
-- ℚ(i): z² + 1 = (z − i)(z + i); z⁴ + 1 = (z² − i)(z² + i)
#guard specOK (Z ^ 2 + 1 : Poly (NF Pi)) && shape (Z ^ 2 + 1 : Poly (NF Pi)) == [(1, 1), (1, 1)]
#guard specOK (Z ^ 4 + 1 : Poly (NF Pi)) && shape (Z ^ 4 + 1 : Poly (NF Pi)) == [(2, 1), (2, 1)]
-- ℚ(√2): z⁴ + 1 = (z² − √2 z + 1)(z² + √2 z + 1)
#guard specOK (Z ^ 4 + 1 : Poly (NF P2)) && shape (Z ^ 4 + 1 : Poly (NF P2)) == [(2, 1), (2, 1)]

/-! ### Through the interface (rule R2; review L-2): `#guard` evaluates through the deliverable even
while its proof field is a `sorry` (only `#eval` refuses it) -/
#guard ((factorSystemNF P4).factor fα).length == 2 && ((factorSystemNF P4).factor fα).any (·.1 == g1)
#guard ((factorSystemNF Pi).factor (Z ^ 2 + 1)).length == 2 && ((factorSystemNF Pi).factor (Z ^ 2 - cz 2)).length == 1
#guard ((factorSystemNF P2).factor (Z ^ 4 + 1)).length == 2 && ((factorSystemNF P2).factor (Z ^ 2 - cz 3)).length == 1
#guard (irrCertNF P4).check h1 () && !(irrCertNF P4).check fα ()
#guard (irrCertNF Pi).check (Z ^ 2 - cz 2) () && !(irrCertNF Pi).check (Z ^ 2 + 1) ()
#guard (irrCertNF P2).check (Z ^ 2 - cz 3) () && !(irrCertNF P2).check (Z ^ 4 + 1) ()

/-! ### Honest controls: irreducible inputs stay whole -/
#guard shape (Z ^ 2 + cz 3 : Poly (NF P4)) == [(2, 1)]        -- ℚ(3^{1/4}) is real
#guard shape (Z ^ 2 - cz 2 : Poly (NF Pi)) == [(2, 1)]        -- √2 ∉ ℚ(i)
#guard shape (Z ^ 2 - cz 3 : Poly (NF P2)) == [(2, 1)]        -- √3 ∉ ℚ(√2)
#guard shape (Z ^ 3 - cz 2 : Poly (NF P2)) == [(3, 1)]        -- 2^{1/3} has degree 3

/-! ### Degenerate inputs (checklist item 2) -/
#guard factorNF (0 : Poly (NF P4)) == []                      -- g = 0
#guard factorNF (cz 5 : Poly (NF P4)) == [] && specOK (cz 5 : Poly (NF P4))   -- a nonzero constant
#guard factorNF (Z + cz α4) == [(Z + cz α4, 1)]               -- linear
#guard specOK (cz 2 * Z ^ 2 - cz 6 : Poly (NF P4)) && shape (cz 2 * Z ^ 2 - cz 6 : Poly (NF P4)) == [(1, 1), (1, 1)]
                                                             -- not monic
#guard specOK ((Z - cz α4) ^ 2 * (Z + 1)) && shape ((Z - cz α4) ^ 2 * (Z + 1)) == [(1, 1), (1, 2)]
                                                             -- a repeated factor
#guard specOK ((Z ^ 2 - cz 3) ^ 3 : Poly (NF P4)) && shape ((Z ^ 2 - cz 3) ^ 3 : Poly (NF P4)) == [(1, 3), (1, 3)]
                                                             -- a repeated factor that splits
#guard specOK (Z ^ 2 : Poly (NF P4)) && shape (Z ^ 2 : Poly (NF P4)) == [(1, 2)]   -- z² (0 a root)
-- the pieces on degenerate data: the norm of 1 is 1, of z − c (c ∈ ℚ) is (z − c)^d; the shift by 0
#guard normQ (1 : Poly (NF P4)) == 1
#guard normQ (0 : Poly (NF P4)) == 0                          -- F2-S1 at b = 0 (review L-2)
#guard normQ (cz α4) == pC (-3) && normQ (cz 2 : Poly (NF Pi)) == pC 4   -- constants: N(3^{1/4}), N(2)
-- review L-1: `s = 0` is a bad shift (`Norm(z − 1) = (z − 1)⁴`), counted in `shiftBound`'s docstring
#guard !goodShift (Z - 1 : Poly (NF P4)) 0 && goodShift (Z - 1 : Poly (NF P4)) 1
#guard normQ (Z - 1 : Poly (NF P4)) == q [-1, 1] ^ 4
#guard shiftNF 0 fα == fα && shiftNF (-1) (shiftNF 1 fα) == fα
#guard liftQ (q [-3, 0, 1]) == (Z ^ 2 - cz 3 : Poly (NF P4))
#guard shiftBound (Z + 1 : Poly (NF P4)) == 256

end Risch.AlgC.F2.T56
```
