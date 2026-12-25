<p align="center">
  <img src="assets/certirisch-logo.png" alt="CertiRisch logo: Standing on the shoulders of giants" width="320">
</p>

# CertiRisch

**A verified Risch integration algorithm in Lean 4 and Mathlib.**

**Try it in your browser** (preview, runs locally via WebAssembly, nothing to install):
<https://certirisch.github.io/>, or the REPL-style page <https://certirisch.github.io/repl/>.

**In plain words.** Given a function such as `1/(2 + cos x)` or `e^{x²}`, the integrator either finds an
antiderivative written with the usual functions (`exp`, `log`, `sin`, `cos`, `tan` and their inverses, roots and
the arithmetic operations), or
proves that no such antiderivative exists. `1/(2 + cos x)` has one. `e^{x²}` has none: that is a
theorem, not a failure to find one. Every answer of the library's runs is covered by a theorem proved in
Lean (some under explicitly stated hypotheses). The `certirisch` command-line tool prints those answers. The
printed formula is itself proved wherever one of the library's formula checkers covers it; where none does, the tool
says so. The tool's
translation of what you type into the library's input is its own code, tested but not yet proved (ADR 0070 §29);
the "Read as" line shows how the input was read. Where
the problem is beyond the integrator's proved classes, it says so instead of guessing.

Given an integrand in one of the classes below, CertiRisch answers in one of three ways:

- `integral`: it returns an elementary antiderivative, with a proof that it is one;
- `notElementary`: it returns a proof that no elementary antiderivative exists;
- refused or not answered, with the reason stated; where a refusal makes a mathematical claim, it is proved.

The procedures are ordinary computable Lean functions. The theorems are stated about those
functions, so any answer computed by running them is covered.

Untrusted producers (heuristics, Python prototypes, search) supply only witnesses. Checkers inside
the procedures verify every witness, and each soundness theorem holds for any witness that passes.

Zero-testing is undecidable for rich enough classes of expressions (Richardson). So every result
below states its class of inputs, and some answers hold only under stated hypotheses (see
[Conditional answers](#conditional-answers)).

## Try it

**In your browser (the quickest way in):** <https://certirisch.github.io/> is a preview of the same tool, compiled to
WebAssembly. It runs entirely in your browser: nothing to install, and nothing you type is sent anywhere. A REPL-style
page, with the commands of the interactive prompt below, is at <https://certirisch.github.io/repl/>. Before each
publication, its answers are checked to be identical to the command-line tool's on the textbook benchmark, the
tutorial and further examples (`web/parity/`). A run in the browser stops after 60 seconds. arcsin and arccos as input
don't work in Chrome yet; they work in Firefox and in the command-line tool.

Try **Chebyshev's integral** there: ∫ x/√(x⁴ + 10x² − 96x − 71) dx is elementary (a single logarithm), and
∫ (x + 1)/√(x⁴ + 10x² − 96x − 71) dx is proved not to be. Change −71 to −70, and ∫ x/√(x⁴ + 10x² − 96x − 70) dx is
proved to have no elementary integral.

Roots: `sqrt(u)` (printed √u) and `u^(1/3)`, `u^(1/4)`, … mean the principal root, real only where u > 0; for
negative u they are undefined here. `∛u` (or `cbrt(u)`) is the real cube root, as in calculus: ∛(−8) = −2, and
"Read as" says so. `∜u` is the fourth root, for u ≥ 0.

**From source:** the command-line tool `certirisch` (a pip package is planned).

**Prerequisites:** git and [elan](https://github.com/leanprover/elan), the Lean version manager. elan installs the
Lean version this repository pins in `lean-toolchain` by itself, and Lean brings its own C compiler.
The first build compiles the library: about an hour on a 32-core machine, longer with fewer cores. It needs about
19 GB of disk (7.5 GB for the prebuilt Mathlib that `lake exe cache get` downloads on the first run, 9.2 GB for the
build) and 16 GB of memory is enough.

```bash
git clone https://github.com/CertiRisch/certirisch.git
cd certirisch
lake exe cache get          # download prebuilt Mathlib
lake build certirisch       # build the tool (and the parts of the library it runs)
```

**Run it:**

```bash
.lake/build/bin/certirisch 'x*exp(x)'          # an antiderivative (--details names the theorem that covers it)
.lake/build/bin/certirisch 'exp(x^2)'          # proved: no elementary antiderivative (exit code 1)
.lake/build/bin/certirisch '1/sqrt(1 - x^4)'   # the lemniscate integral: proved not elementary
.lake/build/bin/certirisch '1/(2 + cos(x))'
.lake/build/bin/certirisch 'sqrt(1 - x^2)'     # a square root: (1/2)x·√(1 − x²) + (1/2)·arcsin(x)
.lake/build/bin/certirisch --json '1/(x^2 - 1)'   # everything, as JSON
.lake/build/bin/certirisch --help
```

Or run it with no arguments for the interactive prompt `∫`, with `:help`, `:tutorial` and `:about`. The tutorial is
[docs/tutorial.md](docs/tutorial.md).

## Status (December 2026)

**Proved, with no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`** (checked by
`scripts/check_axioms.sh` in local CI on every code merge). Details, scopes and exact statements are in
[What is proved](#what-is-proved) and [Analytic readings](#analytic-readings).
- Rational functions, and exp/log expressions in `x` over `ℚ`: every answer holds (`integrateExpr_sound`), and every
  input gets an answer or a proved reason for not answering (`integrateExpr_ne_failed`); on towers, `risch` is
  correct on regular towers (`risch_correct`) and never answers `unknown` (`risch_ne_unknown`).
- Exp/log towers over parametric constants `ℚ(c₀, …, c_k)` (S2b): complete on the stated scope, for generic values of
  the constants (`integrateE_completeOn`, `integrateE_completeOn_repCanon`); for radical constants only under the extra
  hypothesis R2 (`integrateE_completeOn_N1_of_R2`; the signed theorem without R2 is open, [Known debt](#known-debt)).
- Algebraic functions on superelliptic curves and smooth plane curves of genus ≥ 1 over `ℚ` (milestones 1–4,
  `completeOn_M1` … `completeOn_M4`).
- Plane curves (class C: every absolutely irreducible plane curve monic in `y`, of degree ≥ 2 in `y`, singular ones
  included; ADR 0065), **decided at every genus.** The run `integrateMC` (milestone 3, then milestone 4, then class C's
  field-generic run `integrateMCcQ`) is complete on
  class C, with no extra hypotheses (`completeOn_MC : CompleteOn2 SC integrateMC`, *pinned*, C6c-7): every answer
  holds in every realization, every input in scope is decided, and its refusals mean what they say. The field-generic run
  is complete on class C over every constant field it takes, ℚ and every number field included (`completeOn_MCcK`,
  `completeOn_MCcQ`, `completeOn_MCcNF`), and on milestones 3's and 4's scopes too (`completeOn_S3_MC`, `completeOn_S4_MC`);
  at genus ≥ 1 it decides through the torsion criterion by reduction modulo primes, over `ℚ` and over every number
  field, at a prime of degree one (`torsion_iff_red_C`, `torsion_iff_red_C_K`), and the places and residue divisors
  over number fields (`suppFacts_bcSupp`, `resDivCK_spec`). The `certirisch` tool runs `integrateMC` itself (C7a's
  run `runC7a` is `integrateMC` by definition, ADR 0065 §29.15), so it decides class C at every genus too.
- **Typed algebraic input** (ADR 0065, C7a). One radical such as `x^2/(x^3+1)^(2/3)`, an integrand on a curve you give
  (`y/x where y^2 = x^3 - x`), or `RootOf(…)` goes to `integrateMC` (milestones 3 and 4, then class C's
  general run `integrateMCcQ`). An integral on a curve you give is printed in `x` and `y`, for example
  `∫ y dx = (5/6)x·y − (1/3)y² + C, where y⁵ + y = x`; this printed formula is proved for every
  continuous real `y(x)` on the curve, on each interval where `5y⁴ + 1 ≠ 0` and both the integrand and the formula are
  defined. Others, such as the one for `exp(y) where y^2 = x`, are only checked numerically so far.
  An integral that needs a sum over the roots of a polynomial of degree 3 or more is printed with
  `Σ`, after a numeric check over the polynomial's complex roots (on a curve you give, along each real branch;
  ADR 0065 §29.17); for `RootOf`, it is proved but not printed yet. Each answer is read
  back as a claim about the expression read from the typed formula (the transfer theorem `runC7a_reads`,
  with `monic_reads` and `toXY_g0_root`), as germs (`runC7a_germ`), and, where the library's
  run finds them, on real intervals with the user's own root (ADR 0068 AC-4: `real_reading_form3`,
  `notElementary_form3`, `real_reading_form12`,
  `notElementary_form12`). Several radicals are combined into one curve when they merge into one radical (C7b; each
  answer read back by
  `integrateMC_readsM`); nested radicals are not yet (known debt 46).
  With `exp` or `log` in the integrand, a typed curve `yⁿ = a(x)` of genus 0 is taken, such as `log(x)*y where y^2 = x`
  (ADR 0009's run, `rischG0_sound`; ADR 0070 §28.27).
- Rational functions of `sin x` and `cos x` (the trig route, ADR 0022, run as `routeTrig3`, ADR 0024): every answer
  holds (`routeTrig3_sound`). The substitution `t = tan(qx/2)` takes `q` as the gcd of the multiples (ADR 0022
  amendment T2-gcd, `chooseQ_spec`), so products such as `sin(2x)·cos(3x)` are answered. On rational functions of
  `sin`, `cos`, `tan`, `cot`, `sec` and `csc` of nonzero rational multiples of `x`, with no radicals, it always
  answers (ADR 0075 T0, `routeTrig3_complete_T0`, *pinned*; the tool's reading of such inputs is checked against the
  theorem's by a round-trip test); some inputs can take longer than the time limit.
- Trigonometric functions mixed with `exp` and `log`, of any argument built from `x`, such as `eˣ·sin x`, `x·sin x` and
  `cos(log x)` (ADR 0076: `sin x` written with `e^{ix}`, over `ℚ(i)`; the run `runQ`): `integral` and `notElementary`
  answers proved. An `integral` answer is read on intervals where the theorem's conditions hold
  (`runQ_real_on`) and near each point (`runQ_integral_germ`);
  a `notElementary` answer on every interval containing a point where the integrand is defined, if the input is
  admissible (`runQ_notElementary_on`), and near each point otherwise (`runQ_notElementary_germ`) (all *pinned*).
- Inverse trigonometric functions, on the same run: `arctan`, as in `x·arctan x` (ADR 0076 §13); `arcsin` or `arccos` of
  one `αx + β`, where `|αx + β| < 1` (§16: `affine_printed_on`, `affine_notElementary_on`, *pinned*). `arctanh` is read
  as its logarithms, for arguments between −1 and 1.
- Radical integrands routed to genus-0 parametrizations and to the curves' log certificates (`routeExpr6`,
  sound by `routeExpr6_sound`): an answer only where a checked certificate is found; otherwise it goes on to C7a's
  runs, or is refused, which claims nothing.
- Readings of answers as real functions: as germs at a point, on intervals, across excluded points, and exact
  definite integrals for the classes named in [Analytic readings](#analytic-readings); verified real root isolation
  (`isolate_spec`).

**Conditional.** Some answers over parametric constants hold under the algebraic independence of constants such as
`log 2` and `e^{√2}` (the hypothesis `ResultE.Hyp`; [Conditional answers](#conditional-answers)).

**Answers as real functions.** A formula can differentiate correctly as algebra and still be wrong as a real
function: `log` forms, and the `tan(x/2)` substitution behind trigonometric answers, can jump where the integrand is
continuous. The library proves its answers as real functions too. For example, `∫ 1/(x² + 1) dx = arctan x` is
proved to be an antiderivative on the whole real line (`integrateExpr_lineQ`, through a whole-line certificate that
the run checks), so every definite integral `∫ₐᵇ` is `arctan b − arctan a`. In general, on an open interval where
the integrand's conditions hold (for roots: along a branch of the root continued on the interval), an answer is
proved to agree with one true antiderivative up to constant jumps at isolated points, of sizes computed from the
answer, and exact definite integrals are read off (`realForm_cross_unconditional`, `integrateExpr_definite`;
`integral_rioboo` for an integral over all of `ℝ`; `trig_floor_checked` for the trigonometric route, for example
`1/(2 + cos x)` on all of `ℝ`). Covered: rational functions; exp/log expressions; single roots of rational functions
routed to genus-0 parametrizations (`g0_cross_of_hyps`); two or more square roots (`sq_e_formRe`);
genus-0 answers over `ℚ(√d)`, for
`d > 0` with one antiderivative and no jumps at all (`g0k_e_real_pos`), for `d < 0` with its jumps
(`g0k_e_formRe_neg`); and square roots of polynomials of degree ≥ 3 (`hyp_along`, `hypB_e_formRe`,
`hypK_e_formRe`, and their `_base` forms). These theorems are about the certificate's own real form; the formula the
tool prints is proved or checked separately (next).

**Printed formulas are proved.** With few exceptions, listed below, the formula you see is itself proved: its derivative
is the integrand wherever both are defined. That holds for about 98% of the integral answers on our own
test set of roughly 1,700 inputs.

This needs its own proof because the `certirisch` tool often rewrites a certified answer for readability
(for example, the trigonometric route's back-substitution, or the textbook forms of routed radical answers
such as `(1/2)x·√(1 − x²) + (1/2)·arcsin(x)`). What a printed formula, including a sum over roots, means as a real
function on an interval is defined in the library (`Risch/Printed/Semantics.lean`, ADR 0072), with the existence of
continuous readings (`DForm.exists_readsOn`).
- **Proved.** After every route, the tool reads the integrand and the formula back from the text it shows and runs the
  library's checkers on them (ADR 0078). If `checkA` accepts, the derivative of the printed formula is the integrand at
  every point where both are defined, for all values of any symbolic constants (`checkA_sound`, *pinned*). For a formula
  with `⌊·⌋`, as for `1/(2 + cos x)`, `checkFloor` proves it on the whole real line, with the formula's limit at the
  isolated points where it is undefined (`checkFloor_sound`, *pinned*). For `arcsin` and `arccos`, `checkArcIv` can prove
  it at every point of an interval such as `−1 < x < 1` (`checkArcIv_sound`). For some formulas on a curve you give,
  `checkC` proves them along every continuous real branch, on each interval where the
  curve's derivative in `y` is nonzero and both sides are defined (`byC_sound`), and a rational point on the curve shows
  that there is such a branch (`byC_branch`, *pinned*).
- **Not proved yet (known gaps).** Printed formulas with a real cube root (`∛`), some on a curve you give (as for
  `exp(y) where y^2 = x`), some with other roots or with parameters (as for `1/(x² + a)`), and a few others (as for
  `arctan(x + 1)`). The tool then says that the formula is not proved, and that it was checked numerically at sample
  points. For some sums over the roots of a polynomial, such as for `1/(x³ + x + 1)`, it says only that an elementary antiderivative is proved to exist.

Where no printed form passes the checks, the tool says that an elementary antiderivative is proved to exist but is not
printed.

**In progress.** Printing C7a answers for `RootOf(…)` input (proved, not printed yet; ADR 0065 §29.17); the tool's
stages (ADR 0070): printing routed trigonometric answers (such as `∫ √(sin x)·cos x dx`), and producers for the routed
run's general-curve routes (G0-F and GC: the library checks their certificates, but the tool cannot produce them yet,
so those inputs go on to C7a's runs or are refused). Planned: one theorem for everything the tool
claims about an input as read (ADR 0077, part C).

## At a glance

What is covered, class by class (the theorems are under [Status](#status-december-2026)):

<!-- coverage:begin (generated by `certirisch --coverage-markdown` from coverage.json; do not edit) -->
| Class | The library | The `certirisch` tool | Conditions |
|---|---|---|---|
| rational functions | decides | decides |  |
| exp/log expressions | decides | decides | a few inputs are not answered, with the reason stated: constants such as log 2 or e^2, and exponentials that need a common root, such as e^(x/2) + e^(x/3) (roots inside exp or log: the last class) |
| trigonometric functions, with exp and log | answers many inputs, not yet as a decision | answers many inputs, not yet as a decision | rational functions of sin, cos, tan, cot, sec, csc of nonzero rational multiples of x, with no radicals: always answered (routeTrig3_complete_T0, the trig route; the tool's lowering is checked by a round-trip test); some inputs can take longer than the time limit; with exp and log (the ℚ(i) route, ADR 0076): an interval reading where the input is admissible, else a reading near each point; arctan, and arcsin or arccos of one αx + β, may occur; other inverse trigonometric functions not yet. Not yet either: answers that need a new constant (e^c, log c), exponentials that need a common root, such as e^(x/2) + e^(x/3), and trigonometric functions together with roots outside them, arctan inside sin, cos, … or of a number (arctan 1 = π/4), |…| or symbolic constants |
| exp/log with symbolic constants | decides, under the conditions below | answers many inputs, not yet as a decision | integral answers: for every value of the constants off the listed exclusions (ADR 0073), else for generic values; notElementary answers: for generic values; some answers assume constants such as log 2 and e algebraically independent (the Schanuel boundary) |
| roots on curves yⁿ = T(x) and smooth plane curves | decides | decides | within the time limit, for one radical, a typed curve (r(x, y) where F(x, y) = 0) or RootOf, when the curve is a single curve over the complex numbers (some proved integrals are not printed yet); several radicals that combine into one radical, likewise (C7b), printed in the input's own radicals; not nested radicals, nor radicals that depend on each other; other inputs with roots are answered where a route certifies them; principal branches of roots (the usual real value of each root) |
| plane curves (class C, singular ones included) | decides | decides | within the time limit; a printed formula is proved where one of the library's checkers covers it, else checked numerically (on a typed curve, along each of its real branches); a sum over the roots of a polynomial of degree 3 or more is printed with Σ, after a numeric check over its complex roots (on a typed curve, along each real branch); some proved integrals are not printed yet (RootOf inputs) |
| roots inside exp/log | answers many inputs, not yet as a decision | answers many inputs, not yet as a decision | one radical that a change of variables removes (genus 0), or a typed curve r(x, y) where yⁿ = a(x) of genus 0 with exp or log in r; not at genus 1 or more, where integrals usually aren't elementary (e.g. exp(x)*sqrt(x^3+1)), nor with several radicals |
<!-- coverage:end -->

The table is generated from `coverage.json`, the same manifest as the tool's `:about` (checked by
`Test/Adr70Coverage.lean`).

### Not covered

- Several radicals in one integrand are decided when they combine into one radical (C7b, a first cut). Most of
  these answers are proofs that no elementary antiderivative exists, such as `∫ √(x² + 1)/√(1 − x²) dx`; integrals are
  printed in the input's own radicals, such as `∫ ∛x·√x dx = (6/11)x·(√x·∛x) + C`. Not yet:
  nested radicals, such as `√(x + √x)`, and radicals that depend on each other, such as `√(2x² + 2)·√(x² + 1)`
  (refused: simplify first) (known debt 46).
- Mixed algebraic–transcendental towers are covered when the only radical's curve has genus 0 (through its rational
  parametrization); not at genus ≥ 1 (e.g. eˣ·√(x³+1)), nor with several radicals.
  With `exp` or `log`, a typed curve must have the form `yⁿ = a(x)`.
- Powers with a numeric base other than e, such as `2^x` and `2^(−x)` (they bring in the logarithm of a number), and
  exponentials that need a common root, such as `e^(x/2) + e^(x/3)`: not answered yet.
- Trigonometric functions mixed with `exp`/`log` where a new constant is needed (`log 2`, as in `2ˣ·sin x`) or where an
  exponential inside another needs a common root (`sin(e^(x/2))·e^(x/3)`); trigonometric functions together with roots
  outside them, `|…|` or symbolic constants; `arctan` inside `sin`, `cos`, …, of a number or of a root; `arcsin` and
  `arccos` of anything but one `αx + β`, or both together.
- Radical constants beyond the proved part of N1: the signed completeness theorem for them is
  proved only under one extra hypothesis (R2; [Known debt](#known-debt)).
- Real-interval readings beyond those listed under [Analytic readings](#analytic-readings).
- An analytic reading of every parametric answer (S2b). ADR 0068's AC-3 gives germ readings of the unit-scale
  answers (`integrateE_notElementary_germ`, `integrateE_integral_germ`), and ADR 0073's localization route reads its
  `integral` answers on intervals for every parameter value off a checked exclusion list (`loc_real`); not yet: the
  rescaled answers, `ranRel`'s `integral` answers, and interval readings of answers outside the localization route.

## What is proved

Every theorem named below is proved on `main`:

- there is no `sorry` in `Risch/` or `Test/`;
- every declaration in `Risch/` depends only on the axioms `propext`, `Classical.choice` and
  `Quot.sound` (`scripts/check_axioms.sh`, run on every merge).

The statements marked *pinned* are restated verbatim in `Test/*Statements.lean`. Those files check
each statement against the library's own (`rfl` on the type, plus a binder check). Negative-control
scripts show that a weakened statement is rejected.

### How answers are read

An `integral` or `notElementary` answer is a claim about a **realization** of the input: a
differential field `L` over an algebraically closed constant field `C` of characteristic 0, in
which the input is interpreted.

- `integral` means `HasElementaryIntegral L f`; for algebraic functions and routed radicals, it is stated as the
  explicit identity `f = v′ + Σ cᵢ·uᵢ′/uᵢ` behind it.
- `notElementary` means `¬ HasElementaryIntegralAnyConstants L f`: no elementary antiderivative
  exists, even after adjoining new constants.

Unless a section says otherwise, the claim holds in **every** realization. For the answers listed
under [Analytic readings](#analytic-readings), corollaries transfer them to germs of meromorphic
functions and to real intervals.

### The transcendental side

**Rational functions.** `integrateRational_sound` (*pinned*) applies to every `f ∈ ℚ(x)`:
- an `integral` answer is a checked Liouville-form identity in `ℚ(x)`;
- otherwise the run reports that an algebraic extension is needed, giving a polynomial with no
  rational root that divides the log resultant;
- this is the stand-alone rational run's soundness theorem, not a decision procedure; rational functions are decided
  by the expression run `integrateExpr` (below: `integrateExpr_sound`, `integrateExpr_ne_failed`), which also handles
  algebraic residues.

**Exp/log towers over `ℚ(x)`** (tags `v1.0`–`v2.0`; ADR 0005, ADR 0006).

- **Input.** `f` in a tower of log steps (`t′ = u′/u`) and exp steps (`t′ = b′·t`), constants
  `ℚ`, no algebraic steps.
- `risch_sound` (*pinned*): every answer of `risch T f` holds in every realization `ρ`. A
  realization is a differential ring map into `L` whose constants are `C` and which generates `L`
  over `C`.
- `risch_ne_unknown` and `risch_ne_internal` (*pinned*): `risch` never answers `unknown`. So it is
  a decision procedure: it answers `integral` (with a checked certificate), `notElementary`, or
  `invalidTower`.
- `rischW_invalidTower_iff` (*pinned*): the answer is `invalidTower` exactly when the tower is irregular, that
  is, when it has a new constant.
- `risch_correct` (*pinned*): on a regular tower, realizations exist and every answer holds in each
  one.
- **Analytic reading.** `risch_notElementary_germ`: after a `notElementary` answer, no elementary
  germ is an antiderivative, for any differential ring map into the field of meromorphic germs at
  any point.

**From expressions** (ADR 0008).

- `integrateExpr_sound` and `integrateExpr_ne_failed` (*pinned*) apply to every exp/log expression
  in `x` with rational constants.
- The tower is built from the expression and checked.
- Otherwise the run gives a checked report: the expression is undefined, or it has a relation the
  builder does not handle.
- The claim is made in every exp/log structure in which the expression is defined.
- **Analytic reading.** `integrateExpr_notElementary_real`: at every real point where the
  expression is defined, no elementary germ there is an antiderivative.

**Exp towers over parametric constants: S2b** (ADR 0051, 0063, 0064).

The input is an exp/log expression over `FQ k = ℚ(c₀, …, c_k)`, run by `runE`. Every claim below is
about generic values of the parameters (algebraically independent over `ℚ`); only the localization route (`loc_real`)
and the check of the printed formula (`checkA_sound`) speak about named values. Its tower is built
and checked by the tower builder (ADR 0055: `buildFQ_complete` and `buildFQ_refused_meaning`, both
*pinned*).

- `integrateE_completeOn` (*pinned*): `runE` is complete on `S2bInW₂ rep` for every lawful
  representative `rep`. The structure `ExpCompleteOn` has three parts:
  - every answer is sound;
  - every valid input in the scope is decided;
  - every refusal means what it says: a builder refusal `undefined` means the input is defined at no real point;
    every other refusal means only that the input is outside the scope (or, for the builder's `outOfScope`, nothing).
- `integrateE_completeOn_repCanon` (*pinned*): the same, with no hypotheses, for the canonical
  representative.
- **The scope `S2bInW₂`** is the union of these:
  - the decidable shape class `sfIn` without logs inside exp arguments (it excludes nested forms such as `exp(exp x)`
    and `log(log x)`);
  - inputs whose builder run has an empty ledger (a condition on the run, not on the input alone);
  - inputs whose builder run pushes no witness generator and whose ledger constants are algebraically independent
    (`InTransClassI`; see [Conditional answers](#conditional-answers)).

  Every member is also required to be defined, with a transcendental chain in the order its subterms are written
  (`e^{x/2} + eˣ` is in, `eˣ + e^{x/2}` is not), at some real point `r`
  and real parameter values (`InTransClass`).
- **Radical constants (N1) are not covered by a proved headline.** The signed statement
  `integrateE_completeOn_N1` (scope `S2bInW₂ ∨ S2bInN1`) is **known debt** (below). Proved instead
  is `integrateE_completeOn_N1_of_R2` (*pinned*): the same statement, plus one hypothesis (R2).

### The algebraic side

Each milestone is a `CompleteOn` theorem with the same three parts: sound on every input, total on
its scope, and refusals that mean what they say. The answers hold in every realization of the curve
(`AlgReal`: a differential field generated over an algebraically closed `C` by `x` and `y` with
`x′ = 1` on the curve). There are no conditional hypotheses on this side.

The algebraic integrator's realization-based claims (milestones 1–4: every answer holds in every
realization of the curve, `CompleteOn`/`CompleteOn2`) are proved, and they are not vacuous: concrete
realizations (`ℂ(z, Y)` with `Y` a branch of `y`) exist for all inputs in milestones 1–3's scopes and the S3 part of
milestone 4's, and for milestone 4's class-P curves at every point with a separable fibre (`realization_of_separable`,
A8-B′, ADR 0067). Every class C input has one too (`exists_algReal_C`).

In every milestone the integrand is `(Σ numᵢ(x)·yⁱ)/den(x)` with `den ≠ 0`, on a curve over `ℚ`.
The curve is superelliptic in milestones 1–3; milestone 4 adds smooth plane curves.

The input is an `AlgInput`: the curve and the integrand's coefficients in `y`. Since ADR 0065's C7a, typed input
reaches `integrateMC`, milestones 3 and 4 and then class C's general run `integrateMCcQ` (one radical,
`r(x, y) where F(x, y) = 0`, or `RootOf(F)`), and
each answer reads as a claim about the expression read from the typed formula (`runC7a_reads` for one radical,
`monic_reads` for the other two, *pinned*); that reading
is the tool's code, not proved yet.

| Milestone | Headline | Curves |
|---|---|---|
| 1 (ADR 0054) | `completeOn_M1` (*pinned*) | `yⁿ = T(x)`, `T` squarefree, `gcd(n, deg T) = 1`, genus ≥ 1; every residue rational; a rational base point found at `x` = 0, ±1 or ±2 |
| 2 (ADR 0058) | `completeOn_M2` (*pinned*) | the same curves; residues algebraic over `ℚ`; with or without a rational base point |
| 3 (ADR 0060) | `completeOn_M3` (*pinned*) | Kummer curves `yⁿ = T(x)`, `T = S·Qⁿ` with `S` squarefree, any `n` and `deg T` (several places at infinity), genus ≥ 1 |
| 4 (ADR 0062) | `completeOn_M4` (*pinned*) | milestone 3's curves, or a plane curve `F(x, y) = 0` of class P (below) |
| C (ADR 0065) | `completeOn_MC` (*pinned*) | every absolutely irreducible plane curve monic in `y`, of degree ≥ 2 in `y`, singular ones included, at every genus; others through a monic model, with answers proved (`monic_reads`) but not that the model is always in scope (`integrateMC`: milestone 3, then 4, then class C's general run `integrateMCcQ`) |

**Milestone 4's plane curves** (`ClassP`):
- `F` is monic of degree `n ≥ 3` in `y`, and of total degree `n`;
- its top-degree form is squarefree;
- its projective closure is smooth over `ℚ̄`.

Such a curve has genus `(n − 1)(n − 2)/2 ≥ 1`.

## Conditional answers

Some answers on the transcendental side over parametric constants hold only under stated
hypotheses. The hypotheses are part of the theorems.

- **Algebraic independence of constants (the Schanuel boundary).**
  - Answers produced through a ledger of new constants (`ranGen`, `ranAbs`, and the radical route
    `ranRel`) assert their claim given `ResultE.Hyp`.
  - `ResultE.Hyp` asks for a reading of the ledger's constants that is consistent with exp and log:
    `LedgerConsistent` and `CertInA` for `ranGen` and `ranAbs`, `HypRad` for `ranRel`.
  - The scopes `InTransClassI` and `InTransClassN1` require the ledger's constants (such as `log 2`
    and `e^{√2}`) to be algebraically independent over the input's constants, at a real point.
  - These hypotheses are discharged only at the analytic readings below (`hyp_real`,
    `hyp_real_indep`). Answers that bypass the ledger (`viaP`) are unconditional.
  - Schanuel's conjecture would supply much of this independence (for example for `log 2` and `e`, at almost every
    parameter value). Schanuel's conjecture is never assumed: it is the proposition
    `Risch.Transcendence.SchanuelConj`, and no theorem in `Risch/` takes it as a hypothesis. A Lean proof
    published in December 2026 has been reported as passing independent machine checks; it is not imported here,
    and no theorem in this repository depends on it.
- **Lawful representatives.** The parametric runs read constants through a representative
  `rep : FQ k → FQpair k`. The theorems assume it is lawful. `repCanon` is proved lawful, and
  `integrateE_completeOn_repCanon` has no hypothesis.

## Analytic readings

### Germs at a point (the parametric side)

On the parametric side, completeness and the discharge of `Hyp` are stated at **analytic
readings**:

- `X r` is the identity germ at a real point `r`;
- `M (r : ℂ)` is the field of meromorphic germs at `r`;
- `cS r` is the exp/log structure of `M (r : ℂ)`;
- the parameters `c₀, …, c_k` take real values (`RealK κ`) that are algebraically independent over `ℚ` (generic
  values: `κ` is a homomorphism of the field `ℚ(c₀, …, c_k)`, so it is injective).

An input is in scope only if it is defined, with a transcendental chain, at some such reading.

What is proved at such a reading is the discharge of the answers' hypotheses (`hyp_real`,
`hyp_real_indep`) and, for the unit-scale answers, their transfer to germs (ADR 0068's AC-3):
`integrateE_notElementary_germ` (under the answer's `Hyp`) and `integrateE_integral_germ`. On intervals (ADR 0073,
the localization route): an `integral` answer whose certificate comes with a checked exclusion list `D` has, at every
real parameter value off `D`'s zeros and along every open interval where the tower is realized, one antiderivative of
the real integrand on the whole interval, equal to the answer's real form up to locally constant jumps (`loc_real`,
*pinned*, with its non-vacuity `loc_real_nonvacuous`). Not yet: the rescaled answers, `ranRel`'s `integral` answers,
and interval readings of answers outside the localization route.

### Elementary on an interval (ADR 0068, AC-1 and AC-2)

`ElementaryOn J F` (D-EO): the complex function `F` is analytic at every point of the real set `J`,
with an elementary germ there.

- **`notElementary` on any interval** (AC-1). After a `notElementary` answer, no function elementary
  on a real set `J` is an antiderivative of the integrand near every point of `J`, as soon as `J`
  contains one point where the integrand is defined. All come from `not_elementaryOn_of_germ`
  (*pinned*: one point of nonexistence is enough):
  - `integrateExpr_notElementary_on` (*pinned*): exp/log expressions;
  - `risch_notElementary_on` (*pinned*): `risch` on towers, through a differential map of the tower
    into the germs at a point of `J`;
  - `algC_notElementary_on` (*pinned*): the algebraic milestones 1–4 (with `germ_M1` … `germ_M4`), at a branch of
    `y` at a point of `J`. For milestone 4's class-P curves, branches exist at every point where the curve's fibre is
    separable (`realization_of_separable`, `branch_along`, *pinned*; A8-B′);
  - `routeExpr6_notElementary_on` (*pinned*): routed algebraic expressions;
  - `routeTrig3_notElementary_on` (*pinned*): the trig route.
- **Controls on `ElementaryOn`.** It is neither vacuous nor too strict:
  - `elementaryOn_inv`, `elementaryOn_arctan`, `elementaryOn_sqrt` (*pinned*): `log` on `(0, 1)`,
    `log((1 + iz)/(1 − iz))/(2i)` on `ℝ`, and `√(1 + z²)` on `ℝ` are elementary antiderivatives of
    `1/z`, `1/(1 + z²)` and `z/√(1 + z²)`;
  - `gaussian_not_elementaryOn` (*pinned*): no function elementary on `ℝ` is an antiderivative of
    `e^{−z²}`. Its hypothesis, `risch`'s answer, is discharged by the kernel-proved `gaussian_risch`
    (`Test/Kernel/ExitExamples.lean`).
- **`integral` answers as germs** (AC-1): `integrateRational_germ`, `risch_integral_germ` and, on
  `ℚ(i)` with chosen branches, `integrateK_germ` (*pinned*).
- **Rational functions on whole intervals** (AC-2c). `integrateRational_real_all` (*pinned*): on an
  open interval where `f` has no pole, the log arguments have no zero, and
  `v + Σ aᵢ·log|Gᵢ|` is one antiderivative of `f` on the whole interval.
- **The algebraic milestones on intervals** (AC-2a). `interval_M1`, `interval_M2`, `interval_M3`
  and `interval_M4_S3` (*pinned*), through `algAnti_interval`: along the branch of `y` continued on
  an open interval `J` with no real zero of `T` or of the denominator, an `integral` answer gives one
  antiderivative on all of `J`, up to locally constant jumps (in a lattice computed from the
  answer) across an excluded set that is closed and discrete in `J`. This covers milestones 1–3 and
  the superelliptic (S3) part of milestone 4. For milestone 4's whole scope, class P included (AC-2a-P):
  `interval_M4_along` along any branch continued along `J`, and `interval_M4_sep` on intervals of separable fibres
  (*pinned*).
- **Class C's runs and C7a's typed forms on computed intervals** (AC-4, ADR 0068 §17; *pinned*). The intervals are
  computed (Sturm cells of a separability witness and the denominator; if no witness is found, there is no interval
  reading). On each, through each root of the fibre,
  `interval_gap` (for `integrateMC`: `interval_gap_MC`) gives one antiderivative along the branch, and
  `real_interval_gap_MC` its real form (`log` and `arctan` parts) along a real branch; `notElementary_gap_MC` rules out
  an elementary antiderivative there. Read back to the user's own root (P3): `real_reading_form3` for one radical
  `p(x)^(k/n)` where `p > 0` (P3-3), `notElementary_form3` for its `notElementary` answers (P3-3N), and
  `real_reading_form12` for `r(x, y) where F(x, y) = 0` and `RootOf`, along a real branch of `F` where its leading
  coefficient in `y` has no zero (P3-12), and
  `notElementary_form12` for their `notElementary` answers, on the same condition (P3-12N).
- **Routed algebraic `integral` answers as germs** (AC-2b). `g0_germ6`, `sub_germ6`, `g0f_germ6`,
  `g0k_germ6`, `sq_germ6`, `g0x_germ6`, `gc_germ6` and `gc5a_germ6` (*pinned*): at any point where
  the expression is defined, a realization of the routed problem exists in a differential field
  inside the germs there, **it sends the routed integrand to the expression's own germ**, and the
  answer's antiderivative germ (with any local logarithms of its log arguments) has that germ as
  its derivative. Likewise for square roots of polynomials of degree ≥ 3: `hyp_germ6`, `hypB_germ6`, `hypK_germ6` and
  their `_base` forms.

### Real intervals

These results concern the **conditions** of an expression (`Expr.conditions`): every inverse has a
nonzero argument, and every `log` has an argument in its domain (at a real point: positive).

- **Candidates with transcendental constants** (ADR 0026, ADR 0049). `integrateC e G x₀` checks a
  candidate antiderivative `G` whose constants may be transcendental, such as `π` or `log 2`.
  - `integrateC_hasDerivAt_all` (*pinned*): after an `integral` answer, the real reading of `G` has
    the derivative `e` at every real point where the conditions of `e` and `G` hold.
  - `integrateC_sample` (*pinned*): these conditions hold on a whole interval around the sample
    point `x₀`, so the claim is not vacuous.
- **The real form of the certificate** (ADR 0050). The real form of an `integral` answer of
  `integrateExpr` is
  `G_ℝ = Re v + Σ cᵢ·log|uᵢ| + root-sum terms`. A root-sum term uses `log|·|` at a real root and a
  continuous argument at a non-real one.
  - `realForm_hasDerivAt` (*pinned*): `G_ℝ` is an antiderivative of the real integrand on every
    open set where the conditions hold and no log argument or root-sum term vanishes.
- **Crossing excluded points** (ADR 0066, stage A6c). This is for an `integral` answer of
  `integrateExpr`, on any open interval `J` where the conditions hold.
  - `realForm_cross_unconditional` (*pinned*):
    - The points of `J` where a log argument or root-sum term has no local logarithm form a closed,
      discrete subset `Z`.
    - With suitable representatives and continuous arguments, `G_ℝ` restricted to `J \ Z` is the
      restriction of **one** antiderivative of the real integrand on all of `J`.
    - Its only hypotheses are the conditions on `J` and a family of the run's own maps.
      `run_maps_exist` (*pinned*) proves that such a family exists. So the result holds
      unconditionally for the run's own answers.
  - `realForm_cross` (*pinned*): for any representatives, that antiderivative minus `G_ℝ` is
    locally constant on `J \ Z`. Its jumps lie in a lattice computed from the certificate
    (`jumpLattice`).
  - `realForm_cross_integral` (*pinned*): `∫ₐᵇ f = G_ℝ(b) − G_ℝ(a)` for `a, b ∈ J \ Z`.
  - `antideriv_unique` (*pinned*): two antiderivatives on an open interval differ by a constant.
- **The trig route on whole intervals** (ADR 0066, stage A6d-1a). This is for a `direct` `integral`
  answer of the trig route whose tower is `ℚ(x)`. That covers every `direct` answer on a rational
  function of `sin x` and `cos x`. The run substitutes `t = tan(qx/2)`.
  - `trig_cross_of_hyps` (*pinned*): on an open interval `J` where the input's conditions hold, the
    excluded set is closed and discrete. There is one antiderivative `F` of the real integrand on all
    of `J`, equal to `G_ℝ` off the excluded set. The points where `tan(qx/2)` has a pole are not
    excluded as such: on `1/(2 + cos x)`, `J` is all of `ℝ`.
  - `trig_pullback` (*pinned*): off those poles, the integrand equals `e_t(t)·(q/2)·(1 + t²)` at
    `t = tan(qx/2)`.
  - `trig_real` (*pinned*): there, its value is real.

- **Exact definite integrals and whole lines** (ADR 0069, R1, R2, I; *pinned*). From a checked Rioboo certificate
  (real arguments `−Σ arctan P`): `integrateExpr_definite` (`∫ₐᵇ` in closed form), `integrateExpr_lineQ` and
  `integrateExpr_lineK` (the real form is an antiderivative on all of `ℝ`, for example `arctan x` for `1/(x² + 1)`),
  `integrateExpr_halfQ` (half-lines), `integral_rioboo` (the improper integral over `ℝ`), and for the trig route
  `trig_floor` and `trig_floor_checked` (the floor-and-period formula, an antiderivative on all of `ℝ`, and every
  period integral).
- **Routed algebraic answers on intervals** (ADR 0069, A6e, sq, g0k; *pinned*). Along branches of the roots
  continued on an open interval `J` where the integrand's conditions hold (so its radicands are positive) and the routed
  radicand is nonzero, one antiderivative on all of `J`, equal to the
  certificate's real log form up to constant jumps (in a lattice computed from the answer) across a closed discrete
  set (`logForm_along`): `g0_cross_of_hyps` (one root of a rational function, genus 0), `sq_e_formRe`
  (two or more square roots),
  `hyp_along`, `hyp_e_formRe`, `hypB_e_formRe`, `hypK_e_formRe` and their `_base` forms (square roots of
  polynomials of degree ≥ 3),
  `g0k_e_real_pos` (genus 0 over `ℚ(√d)`, `d > 0`: no jumps) and `g0k_e_formRe_neg` (`d < 0`). The trig-routed
  versions (`trig_hyp_formB`, `trig_g0_cross`) also assume `hbr`: the input's logarithms are real on the interval.

**What has no continuity result:**
- **The interval:** it must be open, and the conditions must hold at every point of it.
- **Points where a condition fails:** these are not crossed, even where the function is continuous
  there or extends continuously. Examples: `exp(log x)` for `x < 0`, and `x·x⁻¹` at `0`. At a
  genuine singularity, such as `1/x` at `0`, no antiderivative exists across it.
- **The trig route** beyond the checked whole-line certificates: there, `trig_floor` and `trig_floor_checked`
  (*pinned*, A6d-1b) give the explicit floor-and-period formula across the poles of `tan(qx/2)` (below); elsewhere
  A6d-1a gives the antiderivative's existence and its jumps.
- **Answers with no real-interval reading** (of the certificate; a printed formula that `checkA` accepts is proved
  wherever it and the integrand are defined):
  - routed radicals with `exp` or `log` under the root, such as `√(1 + eˣ)`, and the G0-F and general-curve routes:
    read as germs only;
  - the trig route's answers on towers above `ℚ(x)` (trig mixed with `exp`/`log` of `x`; the `ℚ(i)` route
    has its own reading, `runQ_real_on`): A6d-1a
    needs the realizations at different points to agree, and A5b's do not give that;
  - the trigonometric answers of `integrateK`: an `integral` answer is read as germs at a point
    (`integrateK_germ`), not on an interval;
  - S2b's parametric answers on intervals, except the localization route's (`loc_real`, above); their unit-scale
    answers are read as germs.

## Known debt

The repository records its known debt in `notes/known-debt.md`. Most entries are about cost or
duplicated code, not correctness. The items that affect what is claimed:

- **N1-S4 (entry 43).** For radical constants such as `√2` and `e^{√2}·e^{x²+√2}`, the signed
  completeness theorem `integrateE_completeOn_N1` is not proved.
  - `integrateE_completeOn_N1_of_R2` proves it given **R2**: the free entries of the run's ledger
    pass the run's freeness certificate (`freeE`).
  - Radical constants are paused.

## Trust model

What must be trusted:

- the Lean 4 kernel and the pinned toolchain (`lean-toolchain`: Lean 4.35.0);
- Mathlib `v4.35.0` and CompPoly, pinned in `lake-manifest.json`;
- **the definitions and theorem statements.** The compiler checks proofs, not whether a definition
  means what it should;
- **compiled execution.** The theorems are about the library's functions; the answers the `certirisch` tool prints are
  computed by those functions compiled to native code, so the Lean compiler, its runtime and GMP (for big integers)
  are trusted for them, as for any compiled Lean program. The web page runs the same code compiled to WebAssembly
  (Lasm, with its Emscripten and Lean runtime), so that toolchain is trusted for the page's answers; before each
  publication, parity checks them against the native tool's. Compiled code differs from the definitions only through
  `@[csimp]` replacements, each a proved equality of two functions.
- **the tool's own code that reads what you type and prints the answer.** It is tested, not proved. The "Read as" line
  shows how the input was read, and before "proved" is printed, the finished text on the screen is read back and
  compared with what the theorem is about.

What is not trusted:

- No `implemented_by` or `extern` occurs in `Risch/`.
- No `native_decide` is used in a proof the headlines depend on (the axiom audit would show its
  auxiliary axiom).
- Untrusted producers, heuristics and the Python prototypes in `scripts/` only supply witnesses,
  which the procedures check.

How the definitions and statements were reviewed:

- **Sign-off.** Every definition that a headline depends on, and every headline statement, was
  signed off by the project lead. Each followed a design record (`notes/decisions/`, the ADRs),
  with design review by a separate Claude session.
- **Independent review of key stages.** Separate review sessions also checked key stages. Their
  reports are copied verbatim into `notes/reviews/`, with how each finding was resolved. They
  include:
  - Phase 3, `risch` on exp/log towers (ADR 0005);
  - the structure theorems and the tower check (ADR 0006);
  - integration from expressions (ADR 0008);
  - transcendental constants on intervals (ADR 0026);
  - the real form (ADR 0050);
  - S2b (ADR 0051);
  - the tower builder (ADR 0055);
  - the algebraic milestones 1–3 (ADRs 0054, 0058, 0060);
  - milestone 4's §2 and its top-level statements (ADR 0062);
  - C0, the paper argument for singular plane curves (ADR 0065);
  - A6c and A6d-1a (ADR 0066).
- **Pinning.** The signed statements are pinned by the statement checks.

The code and proofs were written by Claude Code sessions (Anthropic's Claude) under the lead's
direction. The lead's review went to the definitions and statements.

## Continuous integration

- Every merge to `main` passes **local CI** (`scripts/ci_local.sh`, in a Podman container). It
  runs: the full build, the `sorry` scan, the import check, the axiom audit, the lemma map, the
  trust-base self-tests and statement checks, every test file, mutation self-tests and the
  kernel-checked examples.
- Each run's record is in `notes/ci-runs/<commit>.md`, naming the tree it covers.
- GitHub Actions (`ci.yml`) runs only by hand. GitHub's hosted runner cannot build the project
  within its limits, so the local records are the merge gate.
- The array-timing check is deferred to a dedicated machine.

## A note on `notes/` and `CLAUDE.md`

`notes/` and `CLAUDE.md` are a **candid working log, not documentation**.

- `CLAUDE.md` holds the working rules the sessions follow, many written after something went
  wrong.
- `notes/` holds design drafts, reviews (findings included), measurements and incident notes, as
  they were written.

They are published unedited because they show how the results were reached. For what is proved,
read the theorem statements, the ADRs' headline sections and this README.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`), with Mathlib and CompPoly pinned in `lakefile.toml` and `lake-manifest.json`. The
kernel-checked examples need about 13 GB of memory. `scripts/capped.sh` caps a single compile, and
local CI runs every compile under a 16 GB cap.

```bash
lake exe cache get                  # prebuilt Mathlib
lake build                          # the whole library
scripts/check_axioms.sh             # every declaration in Risch/ depends only on
                                    # propext, Classical.choice, Quot.sound
python3 scripts/check_imports.py    # every Risch/*.lean is imported from Risch.lean
python3 scripts/run_tests.py        # the Test/*.lean files
```

`scripts/ci_local.sh <commit>` runs the full local CI.

The Lake package is `CertiRisch`; its library is `Risch` (`import Risch`), and the Lean namespace is
`Risch`.

## The `certirisch` tool

`certirisch` (`lake build certirisch`, then `.lake/build/bin/certirisch`) reads integrands in ordinary notation
and prints the answer in plain words, with `--details` for the covering theorems and `--json` for everything.
With no argument it starts an interactive prompt `∫` (`:help`, `:tutorial`, `:about`). It is untrusted code outside
the trust base (ADR 0070): the verdict is the library's run, and the tool only prints it. The theorems are about the
library's form of the integrand. The translation from the "Read as" line to that form is not proved yet; it is
tested (round-trip tests, e.g. `Test/Adr75Lower.lean`). It is being built in
stages, so it reaches less than the library decides: the table under [At a glance](#at-a-glance) compares the two.
The tutorial is `docs/tutorial.md`.

## History

This repository's history was rewritten before publication. The only change was to remove 16
copyrighted papers once committed under `sources/`.

- Commit ids cited in the notes and CI records are the pre-rewrite ones.
  `notes/history-rewrite-map.txt` maps each to its new id.
- Copyrighted sources are cited bibliographically in `sources/SOURCES.md` and are not
  redistributed.
- Release tags: `v0.1`–`v2.0` (rational functions, then exp/log towers). Public previews of the coming `v3.0` (also
  the algebraic milestones 1–4, class C, the tower builder, S2b, the analytic readings and the `certirisch` tool):
  `3.0.0-preview.1` and `3.0.0-preview.2` (2026-12-19), `3.0.0-preview.3` (built 2026-12-21, published 2026-12-22) and `3.0.0-preview.4` (2026-12-25), one public push each, untagged; [CHANGELOG.md](CHANGELOG.md)
  lists what each adds.

## License

CertiRisch is licensed under the Apache License 2.0 (`LICENSE`, `NOTICE`), as Mathlib is. Third-party material
keeps its own license (`THIRD_PARTY_NOTICES` has every text):

- Rubi's integration test suite: MIT (`sources/rubi-*/LICENSE`,
  `corpus/LICENSE-rubi-testsuite.txt`).
- SymPy test integrands: 3-clause BSD (`sources/sympy-1.14.0-LICENSE.txt`,
  `corpus/LICENSE-sympy-test_risch.txt`).
- Three arXiv papers, CC BY 4.0: `sources/SOURCES.md` links to them (the public repository carries no PDF).
- The `certirisch` binary statically links GMP 6.3.0 (LGPL-3.0; `THIRD_PARTY_NOTICES` says how to relink it with a
  modified GMP), the Lean 4 runtime and the Lean libraries it uses (Apache-2.0), lean4-cli, libuv and mimalloc
  (MIT), and LLVM's C++ runtime (Apache-2.0 with LLVM exceptions).

**The logo and avatar** (`assets/certirisch-logo.png`, `assets/certirisch-logo-1024.png`,
`assets/certirisch-avatar.png`) are AI-generated with Google Gemini (Nano Banana), then cropped. They are not
covered by the Apache License or by any other license: under current US law, purely AI-generated images are not
eligible for copyright. The CertiRisch name and logo identify this project; please don't use them in ways that
suggest endorsement.
