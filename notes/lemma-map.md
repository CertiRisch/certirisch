# Lemma map: paper → Lean

**Status:** template, 2026-10-29
**Purpose:** every mathematical ingredient in `PLAN.md` gets one row. The map
is the contract between the informal literature and the Lean development: if a
lemma is not here, it is either infrastructure or it is missing.

**Status vocabulary**

| Code | Meaning |
|---|---|
| `todo` | identified, not started |
| `wip` | Lean statement exists, proof incomplete |
| `proved` | compiles with no `sorry`, axiom-audited |
| `mathlib` | already available in Mathlib (record the exact name) |
| `blocked` | needs a design decision or upstream change |
| `drop` | decided not to formalize (record why) |

**Rules**

1. The *Lean name* column is authoritative once a declaration exists. Before
   that it is the planned name and may change.
2. Do not fill in a Mathlib name from memory. Check it with `#check` or
   `loogle` and paste the real signature.
3. A source locator is a section or theorem label, not a page number, unless
   the numbering has been confirmed against the PDF.
4. New rows are added when a proof needs a lemma that is not already listed;
   rows are never silently deleted.

---

## 0. Infrastructure and Mathlib prerequisites

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| INF-1 | `Derivation R A M` is additive, Leibniz, and `R`-linear | Mathlib | `Derivation` | `mathlib` |
| INF-2 | A derivation kills the base ring | Mathlib | `Derivation.map_algebraMap`, `Derivation.map_intCast` | `mathlib` |
| INF-3 | Product rule for `n` factors | Mathlib | `Derivation.leibniz_pow` | `mathlib` |
| INF-4a | A self-derivation over `ℤ`, with `x′` notation | Mathlib | `Differential`, `Differential.deriv` | `mathlib` |
| INF-4b | Compatibility of derivations in a field extension | Mathlib | `DifferentialAlgebra`, `DifferentialAlgebra.deriv_algebraMap` | `mathlib` |
| INF-4c | Logarithmic derivative and its product/power rules | Mathlib | `Differential.logDeriv`, `logDeriv_mul`, `logDeriv_pow` | `mathlib` |
| INF-4 | Chain rule / derivation of a polynomial evaluation | Mathlib | `Derivation.comp` / `Polynomial.derivative` bridge | `todo` |
| INF-5 | `K[X]` is a UFD; squarefree factorization | Mathlib | `UniqueFactorizationMonoid`, `Polynomial.squarefree` | `mathlib` |
| INF-6 | Partial fractions over a field | Mathlib | `Polynomial.partialFractions` (confirm) | `todo` |
| INF-7 | Fraction field universal property | Mathlib | `FractionRing.lift` | `mathlib` |
| INF-8 | `IntermediateField` and `Algebra` towers | Mathlib | `IntermediateField`, `Algebra` | `mathlib` |
| INF-9 | Resultants and subresultants | Mathlib | `Polynomial.resultant` | `mathlib` |

---

## 1. Differential algebra (`Risch/DifferentialAlgebra/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| DA-1 | `D(x⁻¹) = -x⁻² D(x)` | elementary | `Derivation.leibniz_inv` | `mathlib` |
| DA-2 | `D(xⁿ) = n xⁿ⁻¹ D(x)` | elementary | `Derivation.leibniz_pow` | `mathlib` |
| DA-3 | The constants `ker D` form a subfield | elementary | `Risch.Constants` | `proved` |
| DA-4 | `D` is `C`-linear on constants | elementary | `Risch.Constants.deriv_eq_zero` + `map_smul` | `proved` |
| DA-8 | The derivation kills integers and naturals | elementary | `Risch.deriv_intCast`, `Risch.deriv_natCast` | `proved` |
| DA-5 | Constants of `K(x)` with `D x = 1` are `C` | Rosenlicht §2; Bronstein §2 | `Risch.constants_rational` | `todo` |
| DA-6 | A primitive monomial with `D t = 0` is constant | Bronstein §3.4 | `Risch.primitive_const` | `todo` |
| DA-7 | A hyperexponential monomial with `D t / t = D u / u` is `c·u` | Bronstein §3.4 | `Risch.hyperexp_coboundary` | `todo` |

---

## 2. Monomials and towers (`Risch/DifferentialAlgebra/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| MON-1 | Definition: primitive monomial (`D t ∈ K`) | Bronstein §3.1 | `Risch.IsPrimitive` | `todo` |
| MON-2 | Definition: hyperexponential monomial (`D t / t ∈ K`) | Bronstein §3.1 | `Risch.IsHyperexponential` | `todo` |
| MON-3 | Definition: logarithmic / exponential monomial | Risch 1969 §1 | `Risch.IsLogarithmic`, `Risch.IsExponential` | `todo` |
| MON-4 | Regularity: `Constants(K(t)) = Constants(K)` | Risch 1969 §1; Bronstein §3.4 | `Risch.IsRegular` | `todo` |
| MON-5 | A regular monomial is transcendental over `K` | Bronstein §3.4 | `Risch.IsRegular.transcendental` | `todo` |
| TOW-1 | Definition: elementary tower (alg/log/exp steps) | Risch 1969 §1 | `Risch.ElementaryTower` | `todo` |
| TOW-2 | Definition: transcendental elementary tower | Risch 1969 §1 | `Risch.TranscendentalTower` | `todo` |
| TOW-3 | Constants of a regular tower equal constants of the base | Rosenlicht §2 | `Risch.Tower.constants_eq` | `todo` |
| TOW-4 | Every element of a tower is a rational function in the top generator | field theory | `Risch.Tower.top_surjective` | `todo` |

---

## 3. Liouville's theorem (`Risch/DifferentialAlgebra/Liouville.lean`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| LIO-1 | Logarithmic derivative identity: `D(uv) / uv = D u / u + D v / v` | elementary | `Differential.logDeriv_mul` | `mathlib` |
| LIO-2 | `D(uⁿ)/uⁿ = n · D u / u` | elementary | `Differential.logDeriv_pow` | `mathlib` |
| LIO-3a | **Liouville, algebraic case:** every finite-dimensional extension is Liouville | Mathlib | `isLiouville_of_finiteDimensional` | `mathlib` |
| LIO-3b | **Liouville, transcendental case:** exp/log towers satisfy `IsLiouville` | Rosenlicht 1972; Risch 1969 | `Risch.isLiouville_transcendental` | `todo` |
| LIO-3c | Assembled Liouville theorem for elementary towers | Rosenlicht 1972 | `Risch.liouville` | `todo` |
| LIO-4 | Converse: any Liouville form is elementary | elementary | `Risch.liouville_converse` | `todo` |
| LIO-5 | Corollary: `f ∈ K` is elementary iff it has a Liouville form in `K` | Rosenlicht 1972 | `Risch.elementary_iff_liouville_form` | `todo` |
| LIO-6 | Corollary: a nonzero residue forces a logarithm | Rosenlicht 1972 §4 | `Risch.residue_forces_log` | `todo` |
| LIO-7 | No new constants in a regular tower (needed by LIO-3) | Rosenlicht 1972 §2 | `Risch.Tower.constants_eq` (shared with TOW-3) | `todo` |

**Notes.** LIO-3 is the load-bearing theorem of the whole project. Rosenlicht's
proof is the model: reduce to a simple tower, use the fact that a derivation on
a purely transcendental extension is determined by its value on the generator,
and compare principal parts. The algebraic-closedness hypothesis on `C` is not
cosmetic; see `notes/formal-spec.md` §3.3.

---

## 4. Rational integration (`Risch/Rational/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| RAT-1 | Squarefree factorization of a polynomial | Bronstein §4.2 | `Risch.squarefreeFactor` | `todo` |
| RAT-2 | Partial fraction decomposition with respect to a squarefree denominator | Bronstein §4.3 | `Risch.partialFraction` | `todo` |
| RAT-3 | **Hermite reduction:** `f = D g + h` with `h` having a squarefree denominator | Bronstein §4.4; Hermite 1872 | `Risch.hermiteReduce` | `todo` |
| RAT-4 | Hermite reduction preserves the integral (soundness) | Bronstein §4.4 | `Risch.hermiteReduce_sound` | `todo` |
| RAT-5 | Residue of `a/b` at a root of `b` is `a(α)/b'(α)` | Bronstein §4.5 | `Risch.residue` | `todo` |
| RAT-6 | **Rothstein–Trager:** logarithmic part is `Σ cᵢ log(gcd(a - cᵢ b', b))` | Rothstein 1977; Trager 1976; Bronstein §4.6 | `Risch.rothsteinTrager` | `todo` |
| RAT-7 | Rational residue criterion: `∫ a/b` elementary iff all residues are constants | Liouville; Bronstein §4.6 | `Risch.rational_criterion` | `todo` |
| RAT-8 | Decision procedure for `∫ p/q` over `ℚ(x)` | composition of RAT-3..7 | `Risch.integrateRational` | `todo` |
| RAT-9 | Correctness of RAT-8 (both directions) | composition | `Risch.integrateRational_sound` | `todo` |

---

## 5. Transcendental Risch (`Risch/Risch/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| RISCH-1 | Polynomial part, primitive case: degree bound and ansatz | Bronstein §5.2; Risch 1969 §3 | `Risch.polynomialPartPrimitive` | `todo` |
| RISCH-2 | Polynomial part, exponential case: integration by parts reduces degree | Bronstein §5.3; Risch 1969 §4 | `Risch.polynomialPartExponential` | `todo` |
| RISCH-3 | Residue criterion in a monomial extension | Bronstein §5.6; Risch 1969 §5 | `Risch.residueCriterion` | `todo` |
| RISCH-4 | Logarithmic part in a monomial extension (Rothstein–Trager variant) | Bronstein §5.7 | `Risch.logarithmicPart` | `todo` |
| RISCH-5 | **Risch differential equation** `D y + a y = b` in `K`, exponential case | Bronstein §6.1; Risch 1969 §6 | `Risch.solveRDE` | `todo` |
| RISCH-6 | RDE solvability criterion (no solution certificate) | Bronstein §6.1 | `Risch.solveRDE_spec` | `todo` |
| RISCH-7 | Limited integration: bounded-degree search in the primitive case | Bronstein §6.2 | `Risch.limitedIntegrate` | `todo` |
| RISCH-8 | Top-level procedure over a tower | Bronstein Ch. 5–6 | `Risch.risch` | `todo` |
| RISCH-9 | Termination (well-founded measure on tower height × degree) | Bronstein Ch. 5–6 | `Risch.risch_terminates` | `todo` |
| RISCH-10 | Soundness: `integral` case differentiates back; `notElementary` case is a proof | composition | `Risch.risch_sound` | `todo` |
| RISCH-11 | Totality on the advertised class: `unknown` is impossible | composition + LIO | `Risch.risch_total` | `todo` |

**Dependency order.** RISCH-5 is the recursion point: solving the RDE in `K`
may itself require integration in `K`, so the termination proof must be
structured by tower height, not by a naive recursive call. This is the main
proof-engineering risk in Phase 3.

---

## 6. Certificates (`Risch/Certificate/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| CERT-1 | Positive certificate: `F` with `D F = f` | design | `Risch.IntegralCertificate` | `todo` |
| CERT-2 | Negative certificate language (degree violation, residue obstruction, RDE obstruction) | design | `Risch.NonElementaryCertificate` | `todo` |
| CERT-3 | Checker is total and decidable | design | `Risch.check` | `todo` |
| CERT-4 | **Soundness:** `check c = true →` the corresponding mathematical statement | design | `Risch.check_sound` | `todo` |
| CERT-5 | Checker size and axiom audit documented | design | — | `todo` |

---

## 7. Headline examples (`Risch/Examples/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| EX-1 | `∫ exp(-x²) dx` is not elementary | Rosenlicht 1972 §5; Conrad | `Risch.gaussian_not_elementary` | `todo` |
| EX-2 | `∫ exp(x)/x dx` is not elementary | Risch 1969; Bronstein | `Risch.exp_div_x_not_elementary` | `todo` |
| EX-3 | `∫ sin(x)/x dx` is not elementary | standard, via `exp(ix)` | `Risch.sin_div_x_not_elementary` | `todo` |
| EX-4 | `∫ 1/log(x) dx` is not elementary (`li(x)`) | standard | `Risch.inv_log_not_elementary` | `todo` |
| EX-5 | `∫ x exp(x) dx = (x-1) exp(x)` | elementary | `Risch.example_poly_exp` | `todo` |
| EX-6 | `∫ dx/(x²-2)` needs `√2` (algebraic residue) | `notes/formal-spec.md` §3.3 | `Risch.example_algebraic_residue` | `todo` |

---

## 8. Open mapping questions

These are not lemmas yet; they are places where the literature and the Lean
development may not line up.

1. **Risch 1969 numbering.** The theorem numbers in the 1969 paper are being
   used from memory in this template. Confirm each locator against the PDF
   before marking a row `proved`.
2. **Rosenlicht's regularity.** Rosenlicht works with a slightly different
   notion of elementary extension than Bronstein. The two must be proved
   equivalent, or the project must pick one and state the other as a theorem.
3. **Algebraic-closed constants.** LIO-3 assumes `C` algebraically closed.
   The executable algorithm over `ℚ` does not. The bridge is a separate
   lemma: residues algebraic over `ℚ` can be adjoined in a finite extension.
4. **Tower representation.** `IntermediateField` towers are mathematically
   clean but awkward to recurse on. If TOW-4 and RISCH-8 fight the
   representation, switch to a bundled structure and record the change here.
5. **The "unknown" case.** RISCH-11 is a theorem about the advertised class,
   not about all inputs. The exact class must be written down before the
   theorem can be stated.
