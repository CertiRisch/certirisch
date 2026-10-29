# ADR 0003: Phase 1 design (rational integration)

**Date:** 2026-10-29
**Status:** proposed, awaiting review. No Lean code has been written for it.
**Deciders:** project lead

Builds on ADR 0001 (first milestone: rational integrator, rational residues
only) and ADR 0002 (theorems over `C(x)`, `C` algebraically closed; execution
over `ℚ`).

All Mathlib names below were checked with `#check` on v4.35.0 on 2026-10-29.
Names introduced here (`Risch.*`) are proposals. Bronstein page numbers are
printed pages of *Symbolic Integration I*, 2nd ed. (2005).

---

## 1. Hermite reduction: statement

**Source.**

- Bronstein Ch. 2 works over "a field of characteristic 0", with `′ = d/dx`
  on `K(x)` (p.35).
- `HermiteReduce`, §2.2, is given in three versions: original (pp.39–40),
  quadratic (p.41) and Mack's linear version (p.44). The specification is the
  same for all three: "Given a field K and A, D ∈ K[x] with D nonzero and
  coprime with A, return g, h ∈ K(x) such that A/D = Dg + h and h has a
  squarefree denominator."
- Chapter 2 does not prove correctness; it defers to the transcendental
  chapters (p.35). The general form is Thm 5.3.1 (p.138), for a monomial `t`
  (here `t = x`). It finds `g, h, r` with `h` simple, `r` reduced, and
  `f = Dg + h + r`. The denominators of `g`, `h`, `r` divide the denominator
  of `f`.
- Sanity example: Example 2.2.1 (p.40).

**Proposed statements.** The setting is
`K` with `[Field K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)]`
and the scoped `Differential (RatFunc K)`.

```lean
/-- Hermite reduction, existence form (Bronstein §2.2, p.40; Thm 5.3.1, p.138). -/
theorem exists_hermite (f : RatFunc K) :
    ∃ g h : RatFunc K, f = g′ + h ∧ Squarefree h.denom ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom

/-- The executable version (§2) agrees with it. -/
theorem hermiteReduce_spec (f : Risch.RatFn K) :
    let (g, h) := hermiteReduce f
    f.toRatFunc = g.toRatFunc′ + h.toRatFunc ∧ Squarefree h.toRatFunc.denom
```

- `Squarefree` is Mathlib's predicate on `K[X]`.
- `RatFunc.denom` is the normalized (monic) denominator.
- `exists_hermite` elaborates with a `sorry` proof (scratch check,
  2026-10-29). `hermiteReduce_spec` depends on the proposed types and has
  not been checked.
- Following Bronstein's original version, `h` keeps the polynomial part.
- The divisibility clauses come from Thm 5.3.1. They keep `g` from
  introducing spurious poles, and they cost little to prove.

**Sanity tests** (in `Test/`, proved, never against the zero derivation):

- `1/x²` gives `g = −1/x`, `h = 0`;
- `1/x` gives `g = 0`, `h = 1/x`, and `1/x` is not a derivative (needs the
  Phase 1 rational Liouville lemma);
- Bronstein Example 2.2.1 (p.40), checked against the printed `g` and `h`.

**Proof plan.** The abstract theorem is proved in `K[X]` with Mathlib's
`Polynomial.derivative`, `Polynomial.derivative_mul` and the extended
Euclidean algorithm (`EuclideanDomain.gcdA`, `EuclideanDomain.gcdB`). It
uses Bronstein's reduction step (p.39): if `V` is squarefree, then
`gcd(V, V′) = 1` (`Polynomial.separable_def`,
`PerfectField.separable_iff_squarefree`), which lowers the power of `V` by
one. The partial-fraction lemmas
(`Polynomial.div_prod_eq_quo_add_sum_rem_div`,
`Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow`) cover the decomposition
step. The executable version is proved against the abstract one through the
correspondence in §2, not separately.

---

## 2. Executable representation

**The problem.** Mathlib's `Polynomial` is noncomputable. Checked
2026-10-29: `#eval ((X + 1 : ℚ[X]) * X).natDegree` and
`#eval (C 2 + C 3 : ℚ[X]).coeff 0` both fail with "failed to compile
definition … depends on 'instMul' / 'instAdd', which is 'noncomputable'".
(`Polynomial.ofFn` happens to evaluate, but arithmetic does not.) `RatFunc`
inherits this.

**Options.**

| Option | Pros | Cons |
|---|---|---|
| (a) Mathlib `Polynomial` / `RatFunc` | the specification language already used | not executable; kernel reduction (`decide`) on `Finsupp` is impractical |
| (b) CompPoly (Verified-zkEVM; [Reservoir](https://reservoir.lean-lang.org/@Verified-zkEVM/CompPoly)) | its documentation describes computable univariate polynomials with a ring equivalence to Mathlib's `Polynomial` | new dependency: adding it changes `lake-manifest.json` (needs explicit approval); compatibility with Mathlib v4.35.0 is unknown; a 2026 third-party report says some bridge lemmas are stated but unproved (not checked here); still needs division, gcd, extended gcd and squarefree factorization on top; axiom footprint unaudited |
| (c) Own dense coefficient type with a proved correspondence | no new dependency; small and auditable; we control the axioms; only the operations Phase 1 needs | we write and prove the arithmetic ourselves (estimate: a few hundred lines) |
| (d) External producer (SymPy) and a checker only | no executable algorithm to verify | the checker still needs computable polynomial arithmetic, i.e. (b) or (c); and it gives no `integrateRational` |

**Recommendation: (c),** generic over `[Field K] [DecidableEq K]`, with a
narrow interface so that (b) can replace it later if CompPoly stabilizes.

```lean
/-- Dense polynomial, coefficients from degree 0 up, no trailing zeros. -/
structure Risch.Poly (K : Type*) [Field K] [DecidableEq K] where
  coeffs : Array K
  normalized : coeffs.back? ≠ some 0

noncomputable def Risch.Poly.toPoly : Risch.Poly K → K[X]
-- proved: toPoly_add, toPoly_mul, toPoly_neg, toPoly_derivative,
-- toPoly_divMod, toPoly_gcd / xgcd (Bézout), toPoly_injective

/-- `num / den` with `den` monic and `gcd num den = 1`. -/
structure Risch.RatFn (K : Type*) [Field K] [DecidableEq K] where
  num : Risch.Poly K
  den : Risch.Poly K
  -- invariants: den monic, coprime

noncomputable def Risch.RatFn.toRatFunc : Risch.RatFn K → RatFunc K
-- proved: toRatFunc_add, toRatFunc_mul, toRatFunc_deriv
-- (via Risch.ratDeriv_mk), toRatFunc_injective
```

- **Execution** is by `#eval` or a compiled executable.
- **Proofs** are general theorems about the functions. No proof uses
  `native_decide`, per the axiom policy.
- **Risk.** A per-example theorem such as "`∫ 2x/(x² − 2) = log(x² − 2)`"
  only needs the derivative check, which is symbolic and proved by
  `toRatFunc_deriv`. Kernel evaluation of `Array ℚ` arithmetic (`decide`)
  may be slow; if so, examples are proved by `ring`/`field_simp` on the
  `RatFunc` side instead.
- **Transport to `C(x)`** (ADR 0002) goes through `RatFunc.map` along
  `ℚ → C`. The lemma target is that `RatFunc.map` commutes with `d/dx`.

---

## 3. Rational vs algebraic residues

**Source.** Rothstein–Trager, Bronstein Thm 2.4.1 (p.47). Suppose
`deg A < deg D`, `D` is squarefree and `gcd(A, D) = 1`. Let
`R(z) = res_x(D, A − z·D′)`. Then:

- (i) the roots of `R` are the residues;
- (ii) `G_a = gcd(D, A − a·D′)` collects the poles with residue `a`;
- (iii) any field containing an integral of the form (2.4) contains all
  roots of `R`.

Then `∫ A/D = Σ_{R(a)=0} a · log G_a` (2.8, p.47).

**Algorithm** (over `ℚ`, after Hermite reduction):

1. Compute `R ∈ ℚ[z]`. It has degree at most `deg D`. One way: evaluate
   resultants at `deg D + 1` rational points and interpolate. This avoids
   bivariate arithmetic.
2. Find the rational roots of `R` (rational root theorem; computable).
3. If `R` splits over `ℚ`, return `integral` with
   `v + Σ_a a · log G_a` and every `G_a ∈ ℚ[x]`.
4. Otherwise return `needsAlgebraicExtension p`, where `p` is `R` divided by
   its rational linear factors: a polynomial whose roots are exactly the
   non-rational residues. A partial integral over the rational residues can
   be returned alongside.

**What is proved, and when.**

- **`integral` branch.** Soundness is the derivative check alone:
  `(toRatFunc F)′ = toRatFunc f`, with the logarithms represented as pairs
  `(c, G)` meaning `c · G′/G`. It does **not** depend on the correctness of
  `R` or the root finder. That code is an untrusted producer
  (PLAN §3, principle 2).
- **`needsAlgebraicExtension` branch, Phase 1 minimum.** `p` is
  nonconstant, has no rational root, and divides `R`, where `R` is proved
  equal to Mathlib's `Polynomial.resultant` of the same inputs. This is a
  computational fact, not yet a non-integrability claim.
- **Phase 1 stretch / Phase 2.** Prove `¬ HasElementaryIntegral (RatFunc ℚ) f`
  in this branch, under the Rosenlicht-form definition (formal-spec §3.4).
  This needs Thm 2.4.1(iii) and the rational Liouville lemma (PLAN Phase 1,
  last task). Over `C(x)`, the same `f` *does* have an elementary integral,
  because every rational function does. The result type says "outside the
  rational-residue class", never "not elementary".
- **Later, not Phase 1.** The Lazard–Rioboo–Trager variant (§2.5, p.49)
  avoids splitting `R`. Computing in `ℚ(α)` turns `needsAlgebraicExtension`
  into `integral` over a number field.

---

## 4. Avoiding the `Algebra ℚ (RatFunc ℚ)` diamond in tests

**Facts** (`notes/mathlib-diamond.md`, plus a scratch check on 2026-10-29):

- Instance search finds `DivisionRing.toRatAlgebra`, not `RatFunc`'s own
  instance.
- Explicit use works:
  `(Risch.differentialAlgebra_ratFunc (K := ℚ)).deriv_algebraMap c`
  elaborates, and `Risch.deriv_C c` proves `(RatFunc.C c)′ = 0` at `ℚ`.
- `simp` is a trap. It rewrites `RatFunc.C c` to the coercion `↑c`. For the
  goal `(RatFunc.C c)′ = RatFunc.C (c′)` it leaves `(↑c)′ = ↑c′` unsolved.

**Proposal.**

1. **State every theorem over a generic `K`** (`[Field K] [CharZero K]`,
   plus `[DecidableEq K]` for executable code). `ℚ` appears only by
   specialization. Inside the generic proofs the instance is the right one.
2. **Executable tests compare `Risch.Poly` / `Risch.RatFn` data.** These
   have no `RatFunc` instances, so `#eval` and `decide` tests never touch
   the diamond. The link to `RatFunc ℚ` is the generic `toRatFunc` lemmas,
   specialized.
3. **Lean tests at `ℚ` on the `RatFunc` side** use `Risch.deriv_C`,
   `Risch.deriv_X` and `RatFunc.C` explicitly, and avoid `simp` on
   constants. `Test/Diamond.lean` gets a regression test that pins the
   `simp` behaviour above. If it starts passing after a Mathlib bump, the
   advice can be relaxed.
4. **Not proposed now:** a scoped high-priority `Algebra ℚ (RatFunc ℚ)`
   instance like `Risch.ratFuncIntAlgebra`. It is an instance, so it needs
   sign-off. It is only worth adding if (1)–(3) prove too awkward in
   practice.

---

## 5. Ordered task list for Phase 1

Every task ends with: `lake build` green, `scripts/check_axioms.sh` passing,
no `sorry`, tests in `Test/` compiled, and a `notes/lemma-map.md` row.

| # | Task | Exit criterion |
|---|---|---|
| 1 | `Risch.Poly`: add, neg, sub, mul, `derivative`, `divMod`, monic normalization | `toPoly_*` lemmas for each operation; `#eval` tests; sanity test that the derivative of `x²` is `2x` on both sides |
| 2 | `gcd` and extended gcd on `Risch.Poly` | Bézout identity proved through `toPoly`; gcd agrees with `EuclideanDomain.gcd` up to normalization |
| 3 | `Risch.RatFn` with invariants; `toRatFunc` | `toRatFunc_add`, `toRatFunc_mul`, `toRatFunc_deriv` (via `Risch.ratDeriv_mk`) |
| 4 | Squarefree factorization: Yun's algorithm (Bronstein §1.7, p.32) | product equals the input; factors pairwise coprime and squarefree (`Squarefree`, `IsCoprime`) |
| 5 | Abstract `exists_hermite` over `RatFunc K` | statement as in §1 (**needs sign-off**); sanity tests from §1 |
| 6 | Executable `hermiteReduce` and `hermiteReduce_spec` | spec proved; Bronstein Example 2.2.1 reproduced by `#eval` |
| 7 | Positive certificate and checker: `checkIntegral f (v, logs) : Bool` | `checkIntegral_sound`: `true → (antiderivative)′ = f` in `RatFunc K` |
| 8 | Resultant `R`, rational roots, `integrateRational` | returns `integral` or `needsAlgebraicExtension`; `integral` branch sound via task 7 |
| 9 | `integrateRational_sound` (headline statement, **needs sign-off**) | `integral` → derivative identity; `needsAlgebraicExtension p` → `p` nonconstant, no rational root, `p ∣ R` |
| 10 | Transport to `C(x)` along `RatFunc.map` | lemma: `map` commutes with `d/dx`; corollary statement over `AlgebraicClosure ℚ` |
| 11 | Corpus: 50 rational integrands with a SymPy cross-check script | all positive answers verified by the checker; disagreements triaged in a notes file |
| 12 | Rational Liouville lemma and `¬ HasElementaryIntegral (RatFunc ℚ) f` for the `needsAlgebraicExtension` branch | stretch goal for Phase 1, otherwise first task of Phase 2 |

**Phase 1 exit** (refines `PLAN.md`): tasks 1–11 done.

- `integrateRational` is executable and proved sound on all inputs, and
  complete (returns `integral`) on inputs with rational residues.
- The SymPy cross-check passes.
- The checker verifies every positive answer.
- Task 12 is not required for the exit, but its statement is agreed.

## Decisions requested

1. Representation: approve (c), an in-house `Risch.Poly`/`Risch.RatFn`,
   over (b), CompPoly.
2. Approve the `exists_hermite` and `hermiteReduce_spec` statements (§1).
3. Approve the `needsAlgebraicExtension` soundness content for Phase 1 (§3:
   computational facts only, non-integrability over `ℚ(x)` deferred).
4. Approve test policy (1)–(3) for the `ℚ` diamond (§4), without a new
   instance.
