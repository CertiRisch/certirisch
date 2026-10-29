# ADR 0003: Phase 1 design (rational integration)

**Date:** 2026-10-29
**Status:** accepted (2026-10-29), including §6 (per-example verification).
**Deciders:** project lead

Builds on ADR 0001 (first milestone: rational integrator, rational residues
only) and ADR 0002 (theorems over `C(x)`, `C` algebraically closed; execution
over `ℚ`).

All Mathlib and CompPoly names below were checked with `#check` on the
pinned versions on 2026-10-29. `Risch.*` names other than `Risch.Poly` are
planned, not yet written. Bronstein page numbers are printed pages of
*Symbolic Integration I*, 2nd ed. (2005).

---

## 1. Hermite reduction: statements

**Source.**

- Bronstein Ch. 2 works over "a field of characteristic 0", with `′ = d/dx`
  on `K(x)` (p.35).
- `HermiteReduce`, §2.2, is given in three versions: original (pp.39–40),
  quadratic (p.41) and Mack's linear version (p.44). The specification is the
  same for all three: "Given a field K and A, D ∈ K[x] with D nonzero and
  coprime with A, return g, h ∈ K(x) such that A/D = Dg + h and h has a
  squarefree denominator."
- Chapter 2 defers the correctness proof (p.35). The general form is
  Thm 5.3.1 (p.138), for a monomial `t` (here `t = x`): the denominators of
  `g` and `h` divide the denominator of `f`.

**Approved statements.** The setting is
`K` with `[Field K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)]`
and the scoped `Differential (RatFunc K)`.

```lean
/-- Hermite reduction, existence form (Bronstein §2.2, p.40; Thm 5.3.1, p.138). -/
theorem exists_hermite (f : RatFunc K) :
    ∃ g h : RatFunc K, f = g′ + h ∧ Squarefree h.denom ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom

/-- The executable version agrees with it, including the divisibility clauses. -/
theorem hermiteReduce_spec [DecidableEq K] (f : Risch.RatFn K) :
    let (g, h) := hermiteReduce f
    f.toRatFunc = g.toRatFunc′ + h.toRatFunc ∧
      Squarefree h.toRatFunc.denom ∧
      g.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      h.toRatFunc.denom ∣ f.toRatFunc.denom
```

- `exists_hermite` elaborates with a `sorry` proof (scratch check,
  2026-10-29). `hermiteReduce_spec` depends on `Risch.RatFn` (§2) and has not
  been checked.
- Following Bronstein's original version, `h` keeps the polynomial part.
  Task 8 splits it off (§3).

**"`1/x` is not a derivative": its own lemma, proved directly.**

```lean
/-- The residue at `a` of the derivative of any `g ∈ K(x)` is zero. -/
theorem residue_deriv_eq_zero (g : RatFunc K) (a : K) : residue (g′) a = 0

theorem not_exists_deriv_eq_inv_X : ¬ ∃ g : RatFunc K, g′ = RatFunc.X⁻¹
```

- `residue f a` is the coefficient of `(x − a)⁻¹` in the expansion of `f` at
  `a` (`Risch.residue`, definition approved 2026-10-29).
- `not_exists_deriv_eq_inv_X` is proved directly, by order of vanishing at
  `0` (task 5): with `g = P/(xᵏQ)` and `x ∤ Q`, `g′ = 1/x` forces `x ∣ Q`
  (`k = 0`) or `x ∣ P` (`k ≥ 1`). The originally planned route via
  `residue X⁻¹ 0 = 1 ≠ 0` needs `residue_deriv_eq_zero`, which is deferred to
  task 6a: Mathlib's Laurent-series derivative has no Leibniz rule and no
  compatibility with the `K(x) → K((x))` embedding.
- `residue_deriv_eq_zero` is the same mechanism as Bronstein's residue
  criterion. It is also the first instance of the rational Liouville argument
  (task 12).

**Sanity tests** (in `Test/`, proved, never against the zero derivation):

- `1/x²` gives `g = −1/x`, `h = 0`;
- `1/x` gives `g = 0`, `h = 1/x`, together with `not_exists_deriv_eq_inv_X`;
- Bronstein Example 2.2.1 (p.40), checked against the printed `g` and `h`.

**Proof plan.** The abstract theorem is proved in `K[X]` with
`Polynomial.derivative`, `Polynomial.derivative_mul` and the extended
Euclidean algorithm (`EuclideanDomain.gcdA`, `EuclideanDomain.gcdB`), using
Bronstein's reduction step (p.39): if `V` is squarefree, then
`gcd(V, V′) = 1` (`Polynomial.separable_def`,
`PerfectField.separable_iff_squarefree`). The partial-fraction lemmas
(`Polynomial.div_prod_eq_quo_add_sum_rem_div`,
`Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow`) cover the decomposition. The
executable version is proved against the abstract one through `toPoly` (§2).

---

## 2. Executable representation

**Decision: CompPoly**, behind a narrow interface.

- Mathlib's `Polynomial` is noncomputable: `#eval` fails on `+` and `*`
  ("depends on 'instAdd' / 'instMul', which is 'noncomputable'").
- CompPoly (Verified-zkEVM, Apache 2.0) provides `CompPoly.CPolynomial`,
  with a proved ring equivalence to Mathlib's `Polynomial`.

**Audit** (2026-10-29, commit `9be21b026e43`):

- Its Lean toolchain and every dependency revision, Mathlib included, match
  ours exactly.
- The univariate bridge modules build cleanly.
- All 839 declarations in the 20 loaded modules depend only on `propext`,
  `Classical.choice` and `Quot.sound`. Upstream's own axiom baseline is
  empty, and the source has no `implemented_by`, `extern` or `unsafe`.
- `#eval` over `ℚ` gives correct products, derivatives, division and
  Bézout coefficients.
- Not covered: the full CompPoly library (finite fields, NTT and so on) was
  not built or audited. We do not use it.

**Done** (commits `caaa7a5`, `ba4aa4b`):

- CompPoly is a dependency, pinned to `9be21b0` in `lakefile.toml`. The
  manifest only gains the CompPoly entry; the Mathlib pin is unchanged.
- `Risch/Rational/Poly.lean` defines `abbrev Risch.Poly K :=
  CompPoly.CPolynomial K` and names the bridge lemmas the project relies on.
- `scripts/check_axioms.sh` audits those lemmas (`Test/Axioms.lean`,
  `compPolyBridge`) with the same allow-list:
  - `ringEquiv`, `toPoly_injective`, `toPoly_add`, `toPoly_mul`;
  - `derivative_toPoly`;
  - `div_toPoly_eq_div`, `mod_toPoly_eq_smul_mod`;
  - `xgcd_toPoly_eq_xgcd`, `gcdMonic_toPoly_eq_normalize_gcd`.

  Each name is resolved at compile time, so a renamed lemma fails the audit.
  Other code should go through `Risch.Poly` and these lemmas. Only
  `Poly.lean` and the list should change if CompPoly is ever replaced.

**Not in CompPoly.** We write these ourselves:

- squarefree factorization over `ℚ` (CompPoly's squarefree code is root
  finding over finite fields);
- resultant computation (CompPoly only imports Mathlib's
  `Polynomial.resultant`);
- rational-root finding.

**Rational functions.** The invariants live in two places:

```lean
structure Risch.RatFn (K : Type*) [Field K] [DecidableEq K] where
  num : Risch.Poly K
  den : Risch.Poly K
  den_ne_zero : den ≠ 0          -- proof field: toRatFunc needs it

/-- Reduced form: monic denominator, coprime numerator and denominator. -/
def Risch.RatFn.IsReduced (f : Risch.RatFn K) : Prop  -- decidable predicate

noncomputable def Risch.RatFn.toRatFunc (f : Risch.RatFn K) : RatFunc K
-- proved: toRatFunc_add, toRatFunc_mul, toRatFunc_deriv (via Risch.ratDeriv_mk)
```

- `den ≠ 0` is a proof field, because it is the only invariant needed for
  `toRatFunc` and for the soundness of a derivative check (§6).
- Reducedness is a decidable predicate. Untrusted producer code may skip
  normalizing, and the lemmas that need canonical denominators
  (`hermiteReduce_spec`, equality tests) take `IsReduced` as a hypothesis.

**Transport to `C(x)`** (ADR 0002) goes through `RatFunc.map` along
`ℚ → C`. The lemma target is that `RatFunc.map` commutes with `d/dx`.

**Known risk: Mathlib-bump coupling.**

- CompPoly pins Mathlib itself. Bumping our Mathlib therefore needs a
  CompPoly commit built for the same Mathlib version, and we audit that
  commit again (build, sorry grep, `check_axioms.sh`).
- Track record: CompPoly moved to v4.33, v4.34 and v4.35 within about four
  weeks of each Mathlib release (2026-08-11, 2026-09-17, 2026-10-14).
- If it falls behind, either we wait, or we fork the univariate modules
  (about 20 files, Apache 2.0), or we replace `Risch.Poly`.

Also recorded in `PLAN.md` §8 and `CLAUDE.md`.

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

**Algorithm** (over `ℚ`, after Hermite reduction, `h = P + A/D`):

0. **Split off the polynomial part.** Divide the numerator of `h` by `D` to
   get `P ∈ ℚ[x]` and `A` with `deg A < deg D`. `P` is integrated termwise
   (characteristic 0). This step is required: Thm 2.4.1 assumes
   `deg A < deg D`.
1. Compute `R ∈ ℚ[z]` (degree at most `deg D`). The chosen method is
   evaluation at `deg D + 1` rational points followed by Lagrange
   interpolation; that avoids bivariate arithmetic. **Budget:** proving that
   the interpolant equals `Polynomial.resultant` needs:
   - the evaluation lemma, `R(zⱼ) = res(D, A − zⱼD′)`;
   - the degree bound `deg R ≤ deg D`;
   - uniqueness of the interpolating polynomial.

   Estimate: 2–3 weeks. CompPoly already provides the interpolation and its
   Mathlib correspondence:
   `CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate` says
   `(interpolate s x y).toPoly = Lagrange.interpolate s x y`. Checked
   2026-10-29; axioms `[propext, Classical.choice, Quot.sound]`. Once used, it
   joins `compPolyBridge`, and the estimate covers only the resultant side.
2. Find the rational roots of `R` (rational root theorem).
3. If `R` splits over `ℚ`, return `integral` with
   `∫P + v + Σ_a a · log G_a`, every `G_a ∈ ℚ[x]`.
4. Otherwise return `needsAlgebraicExtension p`, where `p` is `R` divided by
   its rational linear factors. A partial integral over the rational
   residues can be returned alongside.

**What is proved.**

- **`integral` branch: a Liouville-form identity in `K(x)`.** The guarantee
  is `f = v′ + Σ cᵢ · Differential.logDeriv uᵢ` in `RatFunc K`, with
  `cᵢ ∈ K`. It is checked by the derivative check alone, so it does not
  depend on the correctness of `R` or the root finder.

  It is **not** `HasElementaryIntegral (RatFunc K) f`. Turning the identity
  into an elementary extension that contains `Σ cᵢ log uᵢ` needs the
  Phase 2 construction of logarithmic extensions (formal-spec §3.3,
  "Converse"). The docstring of `integrateRational_sound` must say this.
- **`needsAlgebraicExtension` branch.** `p` is nonconstant, has no rational
  root, and divides `R`, where `R` is proved equal to Mathlib's
  `Polynomial.resultant` (step 1). This is a computational fact, not a
  non-integrability claim.
- **Phase 1 stretch / Phase 2.** Prove `¬ HasElementaryIntegral (RatFunc ℚ) f`
  in that branch. This needs Thm 2.4.1(iii) and the rational Liouville lemma
  (task 12). Over `C(x)`, the same `f` does have an elementary integral. The
  result type says "outside the rational-residue class", never "not
  elementary".
- **Later, not Phase 1:** Lazard–Rioboo–Trager (§2.5, p.49); computing in
  `ℚ(α)`.

---

## 4. Avoiding the `Algebra ℚ (RatFunc ℚ)` diamond in tests

*Accepted as written.*

**Facts** (`notes/mathlib-diamond.md`, plus a scratch check on 2026-10-29):

- Instance search finds `DivisionRing.toRatAlgebra`.
- Explicit use works: `(Risch.differentialAlgebra_ratFunc (K := ℚ)).deriv_algebraMap c`,
  `Risch.deriv_C c`.
- `simp` rewrites `RatFunc.C c` to `↑c`. For the goal
  `(RatFunc.C c)′ = RatFunc.C (c′)` it leaves `(↑c)′ = ↑c′` unsolved.

**Policy.**

1. State every theorem over a generic `K`. `ℚ` appears only by
   specialization.
2. Executable tests compare `Risch.Poly` / `Risch.RatFn` data, which has no
   `RatFunc` instances.
3. Lean tests at `ℚ` on the `RatFunc` side use `Risch.deriv_C`,
   `Risch.deriv_X` and `RatFunc.C` explicitly, and avoid `simp` on
   constants. `Test/Diamond.lean` gets a regression test pinning the `simp`
   behaviour.
4. No new `Algebra ℚ (RatFunc ℚ)` instance.

---

## 5. Ordered task list for Phase 1

Every task ends with:
- `lake build` green;
- `scripts/check_axioms.sh` passing, with new CompPoly lemmas added to
  `compPolyBridge`;
- no `sorry`;
- tests in `Test/`;
- a `notes/lemma-map.md` row.

Estimates are focused working time for one person with AI assistance. They
assume Mathlib and CompPoly need no upstream changes.

| # | Task | Exit criterion | Estimate |
|---|---|---|---|
| 1 | ~~`Risch.Poly` arithmetic and gcd~~ — replaced by CompPoly. Remaining: `ℚ` convenience lemmas (`toPoly` of `C`/`X` expressions, `toPoly_ne_zero`) | done: dependency, `Risch.Poly`, bridge audit (`caaa7a5`, `ba4aa4b`); remaining lemmas used by task 7 | 2–3 days |
| 2 | ~~extended gcd~~ — merged into 1 (CompPoly `xgcd_toPoly_eq_xgcd`, `gcdMonic_toPoly_eq_normalize_gcd`) | — | — |
| 3 | `Risch.RatFn`: `den_ne_zero` field, `IsReduced` predicate, normalization, `toRatFunc` | `toRatFunc_add`, `toRatFunc_mul`, `toRatFunc_deriv`; normalization produces `IsReduced` | 1–2 weeks |
| 4 | Squarefree factorization (Yun, Bronstein §1.7, p.32) on `Risch.Poly` | product equals the input; factors squarefree and pairwise coprime | 2–3 weeks |
| 4a | Completeness of Yun (lemma-map RAT-1a): `squarefreeFactor A ≠ none` for `A ≠ 0` (Bronstein Lemmas 1.7.1–1.7.2, pp.28–31). Scheduled no later than task 9 (added 2026-10-29). *Corrected after the independent review (2026-10-29):* the original note said completeness of `integrateRational` depends on it; it does not, since `hermiteReduce` does not call `squarefreeFactor` and neither `integrateRational_ne_internalError` nor `integrateRational_complete` uses this result. A standalone result | proved, no `sorry` | 1–2 weeks (estimate, unreviewed) |
| 4b | `integrateRational` never returns `internalError` on rational-residue inputs (needs Bronstein SI-I Thm 2.4.1(ii), p.47). Required before Phase 1 exit. Schedule alongside 4a, no later than task 9 (added 2026-10-29) | proved, no `sorry` | unestimated |
| 5 | Abstract `exists_hermite` over `RatFunc K` | as approved in §1; sanity tests | 2–4 weeks |
| 6 | Executable `hermiteReduce` and `hermiteReduce_spec`, with the divisibility clauses | spec proved; Example 2.2.1 by `#eval` | 2–3 weeks |
| 6a | `residue_deriv_eq_zero`. The `residue` definition (approved 2026-10-29), its sanity tests and `not_exists_deriv_eq_inv_X` moved to task 5 | lemma proved | 1–2 weeks |
| 7 | Positive certificate and checker (§6 pattern) | `checkIntegral_sound`: `true →` Liouville-form identity in `RatFunc K` | 1 week |
| 8 | Split off the polynomial part; resultant `R` by interpolation, with proof; rational roots; `integrateRational` | `integral` / `needsAlgebraicExtension`; `R = Polynomial.resultant` proved | 5–8 weeks |
| 8b | *Conditional:* only if task 11's corpus hits the rational-root limit on realistic integrands. Replace divisor enumeration in `Poly.rationalRoots` by Hensel lifting with rational reconstruction (polynomial in the bit size), keeping the completeness lemma (added 2026-10-29) | same soundness and completeness lemmas as now | unestimated |
| 9 | `integrateRational_sound` (Liouville form, docstring per §3) | both branches as in §3 | 1–2 weeks |
| 10 | Transport to `C(x)` along `RatFunc.map` | `map` commutes with `d/dx`; corollary over `AlgebraicClosure ℚ` | 1–2 weeks |
| 11 | Corpus: 50 rational integrands, SymPy cross-check | every positive answer checked by the task-7 checker (§6) | 1–2 weeks |
| 12 | Rational Liouville lemma; `¬ HasElementaryIntegral (RatFunc ℚ) f` in the `needsAlgebraicExtension` branch; the roots of `logResultant f` are the residues of `f` (Bronstein Thm 2.4.1(i), p.47, needs residues at algebraic points; moved here from the Phase 1 exit criterion, 2026-10-29) | stretch goal; otherwise first task of Phase 2 | 3–5 weeks |

**Total for tasks 1–11: about 18–30 weeks (4–7 months).** That is above the
2–4 months that ADR 0001 and `PLAN.md` give for Phase 1. Adopting CompPoly
saved roughly 3–5 weeks of the in-house plan (tasks 1–2). Most of the
remaining time is in Hermite (tasks 5–6) and the resultant (task 8). `PLAN.md`
now uses this estimate (18–30 weeks).

**Phase 1 exit:** tasks 1–11, 4a and 4b done.

- `integrateRational` is executable and proved sound on all inputs, and
  complete in the provable form: if the resultant of the logarithmic part
  of `f` (`logResultant`, canonical by uniqueness of the logarithmic part)
  splits over `ℚ`, it returns `integral` (`integrateRational_complete`).
  With soundness: it returns `integral` exactly when that resultant splits
  (`integrateRational_integral_iff`). *Revised 2026-10-29 after the
  independent review;* the original wording, "on inputs with rational
  residues", needs Thm 2.4.1(i) (the roots of the resultant are the
  residues), which moves to Phase 2 with task 12.
- The SymPy cross-check passes.
- The checker verifies every positive answer.

---

## 6. Per-example verification (accepted 2026-10-29)

**Question.** How does a concrete certificate check, for example
"`∫ 2x/(x² − 2) = log(x² − 2)`", become a theorem without `native_decide`?

**Experiments** (scratch files, 2026-10-29; Lean 4.35.0, Mathlib v4.35.0,
CompPoly `9be21b0`):

| Approach | Result |
|---|---|
| plain `decide` | **fails**, over `ℚ` (even `(1:ℚ)/2 + 1/2 = 1`), over `ℤ`, and on `CPolynomial` equality. The elaborator's reduction gets stuck on the `Rat` / `Int` / `Array` / `Subtype` decidability instances |
| `decide +kernel` over `ℚ` | **works**: `ℚ` arithmetic, `CPolynomial ℚ` coefficients and `CPolynomial ℚ` equality. Axioms: `[propext, Classical.choice, Quot.sound]`, with no `Lean.ofReduceBool` |
| `decide +kernel`, `ℤ` coefficients with a common denominator | works, but **slower**. Product of two degree-20 polynomials: `ℤ` 26.8 s vs `ℚ` 11.7 s wall time, about 5 s of each being import. Single runs, not averaged |
| `field_simp` / `ring` on the `RatFunc` side | **works** for the toy: compute `(x² − 2)′ = 2x` with `Derivation.leibniz_pow`, `Risch.deriv_X` and `Derivation.map_natCast`, then unfold `logDeriv`. But each example needs its own proof, and scaling was not measured |

**Recommendation.**

- **Verified answers from the algorithm.** Each certificate is checked by a
  `Bool` checker on `Risch.Poly` data. The checker's soundness lemma is
  proved once for all inputs. Each instance is closed by `decide +kernel` on
  `ℚ` data.
- **Restating the result.** Small `toPoly` lemmas (`simp` with
  `C_toPoly`, `X_toPoly`, `toPoly_mul`, `toPoly_sub`, `toPoly_pow`) restate
  the result in `RatFunc` notation.
- **Do not scale to `ℤ`:** it is slower, and it adds a lemma.
- **Use `field_simp`/`ring` only for hand-written gallery examples**, where
  readability matters more than automation.

**Working toy example** (scratch only, not committed; it becomes the model
for task 7's checker and its tests). Every declaration depends only on
`[propext, Classical.choice, Quot.sound]`. The whole file checks in about
5 s.

```lean
import Risch
open scoped Differential Risch
open CompPoly CPolynomial

local instance : Differential ℚ := ⟨0⟩
local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩
local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-- `A / D = c · G′ / G` with `D, G ≠ 0`, checked by cross-multiplication. -/
def checkLog (A D G : Risch.Poly ℚ) (c : ℚ) : Bool :=
  decide (D ≠ 0 ∧ G ≠ 0 ∧ A * G = C c * derivative G * D)

theorem deriv_ι (p : Polynomial ℚ) : (ι p)′ = ι (Polynomial.derivative p) :=
  Risch.ratDeriv_algebraMap p

theorem toPoly_ne_zero {p : Risch.Poly ℚ} (h : p ≠ 0) : p.toPoly ≠ 0 := fun h0 =>
  h (toPoly_injective (h0.trans toPoly_zero.symm))

/-- Soundness of `checkLog`, proved once for all inputs. -/
theorem checkLog_sound {A D G : Risch.Poly ℚ} {c : ℚ} (h : checkLog A D G c = true) :
    ι A.toPoly / ι D.toPoly = RatFunc.C c * Differential.logDeriv (ι G.toPoly) := by
  obtain ⟨hD, hG, h'⟩ := of_decide_eq_true h
  have h' := congrArg CPolynomial.toPoly h'
  simp only [toPoly_mul, C_toPoly, derivative_toPoly] at h'
  have hD' := RatFunc.algebraMap_ne_zero (toPoly_ne_zero hD)
  have hG' := RatFunc.algebraMap_ne_zero (toPoly_ne_zero hG)
  rw [Differential.logDeriv, deriv_ι, div_eq_iff hD', ← RatFunc.algebraMap_C]
  field_simp
  have := congrArg ι h'
  simp only [map_mul] at this
  linear_combination this

def A : Risch.Poly ℚ := C 2 * X          -- 2x
def D : Risch.Poly ℚ := X ^ 2 - C 2      -- x² − 2

/-- The concrete check, reduced by the kernel: no `native_decide`. -/
theorem toy_check : checkLog A D D 1 = true := by decide +kernel

theorem ι_A : ι A.toPoly = 2 * RatFunc.X := by
  simp [A, toPoly_mul, X_toPoly, RatFunc.algebraMap_X]
theorem ι_D : ι D.toPoly = RatFunc.X ^ 2 - 2 := by
  simp [D, toPoly_sub, toPoly_pow, X_toPoly, RatFunc.algebraMap_X]

/-- `∫ 2x/(x² − 2) = log(x² − 2)`, as a Liouville-form identity in `ℚ(x)`. -/
theorem toy_certificate :
    (2 * RatFunc.X / (RatFunc.X ^ 2 - 2) : RatFunc ℚ) =
      Differential.logDeriv (RatFunc.X ^ 2 - 2 : RatFunc ℚ) := by
  have := checkLog_sound toy_check
  rw [ι_A, ι_D, map_one, one_mul] at this
  exact this
```

**Corroboration.** This is the pattern CompPoly itself uses. Its agent
guide (`CLAUDE.md` in the package) forbids `native_decide`. It recommends
kernel-efficient checkers whose equivalence to the clean definition is proved
once, and batching checks into one conjunction when `decide` is slow.

**Rule: kernel-side checks do not compute gcds** (added 2026-10-29).
Certificates carry the evidence, so the kernel only multiplies and compares:

- `gcd(a, b) = 1` is checked as `u·a + v·b = 1` for given `u, v`
  (`Risch.Poly.gcdMonic_eq_one_of_bezout`);
- squarefreeness of `D` is checked as `u·D + v·D′ = 1`;
- similar evidence for any other gcd-based condition.

Task 7's checker is designed this way.

Measurements (`Test/RatFn.lean`, plus a scratch file for the `ℤ` row; kernel
time per proof, single runs):

| Check | gcd (`IsReduced`) | Bézout certificate over `ℚ` | same certificate cleared to `ℤ` |
|---|---|---|---|
| `(x + 1)/(x² + 1)` | 0.59 s | 0.41 s | — |
| `(x⁵ + 3x² − 7)/(x⁶ + x + 1)` (coefficient denominators 237051) | 1.81 s | 1.93 s | 0.59 s |

With fractional coefficients the certificate is not automatically faster: in
the kernel, every `ℚ` operation normalizes its result with a `Nat.gcd`. The
gain appears once the certificate's coefficients are cleared to integers
(`U·a + V·b = c` with `c ∈ ℤ`, `c ≠ 0`). This is the opposite of the
degree-20 product measurement above, where the `ℤ` version had very large
common denominators.

So task 7 should store certificates with integer coefficients and one common
denominator where the denominators are large, and measure both forms on the
corpus. Avoiding gcds in the kernel is the fixed rule; the coefficient
representation is decided by measurement.

**Measurement on a realistic certificate** (task 7, 2026-10-29; decision:
**`ℚ` coefficients**). The task-7 checker identity
`A·Vd²·L = D·((Vn′Vd − VnVd′)·L + Vd²·S)` for
`v = (x³ + 2x − 5)/(3x⁴ − x + 7)`, `3/7·log(x³ − 2x + 11/3)`,
`−2/5·log(x⁴ + x² − 5/2)`: `f` has a degree-15 denominator, the identity has
degree 29, coefficient denominators up to 945 (integer coefficients up to
183385 once cleared). Each form was timed against a baseline file with the
same definitions and no theorem, 5 runs each; the difference is the kernel
check:

| Form | kernel check (mean ± sd, 5 runs) | per run (s) |
|---|---|---|
| `ℚ`, fractional coefficients | 7.81 ± 0.05 s | 7.8, 7.8, 7.8, 7.8, 7.9 |
| `ℤ`, denominators cleared | 7.15 ± 0.04 s | 7.2, 7.1, 7.1, 7.2, 7.2 |
| `ℚ` holding the cleared integers | 7.65 ± 0.07 s | 7.7, 7.6, 7.6, 7.6, 7.7 |

`ℤ` is about 8% faster here, which does not justify a separate checker and a
`ℤ → ℚ` transfer lemma. The certificate (`Test/Checker.lean`, `real_check`)
is part of the test suite.

**Why the earlier single-run results were misleading.** They pointed in
opposite directions (`ℤ` 2.3× *slower* on a degree-20 product, `ℤ` 3× *faster*
on a Bézout check) because:

- they were single runs, with no estimate of variance;
- the product timings were whole-file wall times including about 5 s of
  import, so the ratio of totals overstated the ratio of kernel times;
- they measured different operations on different data: a bare product
  whose `ℤ` form carried very large common denominators, and a Bézout
  identity with coefficient denominators 237051, where `Rat` normalization
  (a `Nat.gcd` per operation) dominates. Neither is the checker's identity
  on a typical certificate.

**Open points** (to settle in task 11).

- **Trust base.** `decide +kernel` trusts the kernel's reduction, like
  `rfl`. It is not `native_decide` and adds no axiom. It does bypass the
  elaborator's check, so a failure appears as a kernel error.
- **Limits at scale.** Kernel time and recursion depth on large certificates
  are unmeasured beyond degree 20. Task 11 (corpus) should record timings.
- **Degree growth.** The task-7 checker (`Risch.checkIntegral`) generalizes
  `checkLog` to a rational part `v` and several `(cᵢ, Gᵢ)`. The
  cross-multiplied identity contains `L = ∏ Gᵢ`, so its degree grows with the
  number of logarithms; task 11 should record timings against that number.

**Task 11 results (2026-10-29).** Recorded in `corpus/results.csv`; per-run
kernel times are file wall time minus the median of three import-only runs
(3.37 s), single runs, so differences under about 0.3 s are noise.

- *Limits at scale.* All 28 `integral` certificates of the corpus pass
  `decide +kernel`; 27 take at most 2.8 s, and the largest (H-deg29:
  denominator of degree 15, `deg v.den = 4`, two logarithms with
  `deg L = 7`) takes 7.3 s. No recursion-depth failure occurred. All 28 fit
  the CI budget (at most 10 s each, 22.3 s in total; the file compiles in
  28.8 s at 2.4 GB peak).
- *Degree growth.* The corpus reaches only 3 logarithms (`deg L ≤ 7`), so
  the dependence on their number is barely exercised; at this size kernel time
  follows the degree of `v.den` more than the number of logarithms (G-11.4,
  no logarithms, 2.26 s; H-signs, three logarithms, 0.26 s). Still open for
  integrands with many logarithms.

**Many-logarithm family (2026-10-29, closes "Degree growth").**
`scripts/many_logs.py`, results in `corpus/many_logs.csv`: for
`f = 1/((x−1)(x−2)⋯(x−n))` the certificate has `v = 0` and one logarithm
`log(x − i)` per pole (the producer merges equal residues, so at `n = 5` it
emits 3 logarithms). Kernel time, single runs, import baseline 3.38 s:

| n | logarithms | `deg L` | certificate from | kernel s | negative control |
|---|---|---|---|---|---|
| 5 | 3 | 5 | producer | 0.39 | rejected (0.40 s) |
| 10 | 10 | 10 | closed form | 2.46 | rejected (1.60 s) |
| 15 | 15 | 15 | closed form | 6.84 | rejected (3.97 s) |
| 20 | 20 | 20 | closed form | 15.45 | rejected (8.64 s) |

Kernel time grows roughly like `n^2.5`–`n^3` (here the number of logarithms and
`deg L` coincide, so the two are not separated). Twenty logarithms exceed the
10 s per-certificate CI budget. The negative control (first log coefficient's
sign flipped) is rejected in every case.

The **producer timed out (60 s) for n = 10, 15, 20**, so those rows use the
closed-form certificate `cᵢ = (−1)^(n−i)/((i−1)!(n−i)!)`. This is the
rational-root limit (task 8b) on a realistic integrand, which is 8b's trigger
condition; decision pending.

**Task 8b, cheap version (2026-10-29).** `Poly.fastRationalRoots`
(`Risch/Rational/FastRoots.lean`): roots mod a small prime, Newton/Hensel
lifting, rational reconstruction; unverified search, but every listed root is
checked by exact evaluation, and only "is a root" and "no duplicates" are
proved. `integrateRational` deflates `R` over these roots first and runs the
proved-complete divisor search only on a nonconstant leftover factor. The
statements of `integrateRational_sound` and `integrateRational_ne_internalError`
are unchanged (their proofs gained the leftover step). Producer times, compiled:

- many-logarithm family, `n = 5, 10, 15, 20`: 0.10, 0.15, 0.30, 1.71 s, all
  `integral` (before: `n ≥ 10` timed out at 60 s);
- the 50-integrand corpus: all answered, at most 0.35 s each (H-big2, the
  `10^9` stress case, is now `integral`; before: timeout);
- the 75-input synthetic family of `Test/HermiteReduce` (irrational residues):
  22 answered (median 0.25 s, max 18.1 s), **53 exceed 20 s**, all in the
  complete search on the leftover factor. This meets the trigger for the
  original task 8b. A cheaper alternative (no root mod a small prime `q ∤ lc`
  certifies "no rational root") is proposed in the Phase 1 exit report; a
  prototype certifies all 75 leftovers with a prime among the first 20.

**Idle-machine rerun (2026-10-29, after the proclimit fix).** The previous
corpus rerun ran alongside two orphaned `lean` processes and its kernel times
were inflated (baseline 4.8 s instead of 3.3 s); those numbers were discarded.
Rerun sequentially under `scripts/proclimit.py`: corpus producer times median
0.082 s, max 0.188 s, peak 74 MB; 29 `integral`, 21
`needsAlgebraicExtension`, no timeout; 29 certificates in CI (25.4 s of
kernel time; the largest, H-deg29, 7.47 s). Many-logarithm family: producer
0.09 / 0.14 / 0.28 / 1.73 s and kernel 0.47 / 2.53 / 4.75 / 15.36 s for
`n = 5, 10, 15, 20`. Memory figures are now the resident memory of the whole
process session; the earlier "kernel RSS" column (about 0.8 GB) measured
`lake` alone and missed its `lean` child (3.7–5.7 GB).

**"No rational root" certificate mod a prime (2026-10-29, approved).**
`Poly.noRootPrime` (`Risch/Rational/NoRootMod.lean`) searches the first 20
primes for `q ∤ lc` at which the leftover factor `p₁` has no root;
`noRootPrime_spec` (via `eval_ne_zero_of_noRoot_zmod`, rational root theorem)
turns a hit into "no rational root", and the integrator then returns
`needsAlgebraicExtension p₁` without the divisor search. The statements of
`integrateRational_sound` and `integrateRational_ne_internalError` are
unchanged. Rerun on an idle machine, compiled, 20 s limit per input:

- the 75-input family: 74 answered (median 0.10 s, p90 0.22 s, slowest 6.3 s),
  1 over the limit (input 74: 35 s, of which 35.1 s is the Hermite reduction
  `decompose` and 0.15 s the root steps — not a root-search limit);
- the corpus: unchanged outcomes (29 / 21 / 0), producer median 0.082 s,
  max 0.184 s; 29 certificates in CI (25.2 s). SymPy cross-check: only
  G-11.13 (triaged).

The original task 8b (completeness of Hensel lifting) stays conditional: no
input in the corpus, the many-logarithm family or the 75-input family now
reaches the divisor search.
