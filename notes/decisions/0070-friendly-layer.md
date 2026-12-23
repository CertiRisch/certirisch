# ADR 0070: the friendly layer (a command-line tool, `#integrate`, the SymPy bridge): staged plan

Status: **plan signed off** (the lead, 2026-12-15; §7): stages U1–U9 for the release, merging at the four
milestones; U10 after the release. U1 in progress on branch `adr70-u1`.

From the usability audit (`notes/findings/2026-12-usability-audit.md`) and the lead's decisions recorded there (§5):

1. The tool lives in this repository, as its own Lake library and executable target, outside the trust base.
2. Routed algebraic answers are required at release. Estimate (a) the Python producers emitting JSON, called by the
   tool, against (b) porting the needed producers to Lean as untrusted code; prefer (b) unless it is much larger.
3. The JSON lists all readings. The text shows the main covering theorem with its conditions, plus a short "also
   proved" line. Trig answers print the continuous Rioboo/A6d-1b form, not the raw root sum.

## 1. The producers estimate: (a) JSON from Python, or (b) a Lean port

### 1.1 What routed answers need

`routeExpr6` and `routeTrig3` take four producer arguments (`Producers`, `Producers2`, `ProducerF`, `ProducerGC`).
Their Python implementations, and what each answers on the recorded corpora (separate corpora, overlaps not
removed):

| Producer (route) | Python modules (lines) | Recorded answers |
|---|---|---|
| `g0` (G0-Q, conics and `n ≥ 3` with two branch points) | `g0q_frontend.py` 664 | 22 (ROUTE) + 5 (trig) |
| `sub` | `g0q_sub_frontend.py` 285 | 3 |
| `hyp`, `hypB`, `hypK` (Hyp, `y² = P`, `deg P ≥ 3`) | `hyp_frontend.py` 327, `hyp_log_producer.py` 383, `hyp_k_producer.py` 456 | 73 + 74 + 45; trig route 30 + 11 + 37 (+8 `notElementary`) |
| `g0k` (conics over `ℚ(√d)`) | `g0k_frontend.py` 627 | 122 |
| `sq` (products of square roots) | `sq_frontend.py` 473 | 552 |
| `prF` (G0-F) | `g0f_producer.py` 535 | 51 routed of 71 (18 over 1,200 s) |
| `prG` (GC, stage P / GI5a) | `gc/prodP.py` 1,311, `maxcert.py` 570, `rr.py` 649, `prod.py` 480, `zcert.py` 114 | part of GC's 415 (91 `integral`, 324 `notElementary`) |
| `prG` with root terms (GI5b) | `gc/prod5b.py` 526, `rt_front.py` 416, `rt_roots.py` 258 | the rest of GC's 415 |
| glue | `route_producers.py` 356 | |

About 6,700 lines in all, apart from GI5b.

**GI5b cannot serve user inputs in either option.** Its root-term producer reads **Rubi's antiderivative** (its log
terms) and uses PARI/GP (`gc/prod5b.py`'s docstring; `rt_roots.py` calls `gp`). A user's integrand has no Rubi
answer. So the tool gives these inputs GC stage P's answer (GI5a) or the run's own report, and says that the
root-term producer is not available. A producer for root terms that does not need a reference answer is a separate
item, outside this ADR.

SymPy features the other producers use: `cancel`, `Poly`, `factor_list`, `gcdex`, `sqf_part`, small `solve`
systems, `roots(filter="Q")`, `Matrix.nullspace`, `series` (places), `CRootOf`/`nroots`, `galoistools` and
Hensel lifting (`zcert.py`), and mpmath. Lean already has most of the exact ones:
- `Poly ℚ`/`Frac` arithmetic with gcds, and `factorQ` (`Risch/Fac/Defs.lean`);
- `factorNF` over `NF P` (`Risch/AlgC/F2/Defs.lean`) and `QF d` arithmetic;
- `rationalRoots` (`Risch/Rational/RationalRoots.lean`);
- `rref`/`nullspace` modulo `p` (`Risch/Fac/Defs.lean`);
- M4's and C2's place producers (`fibreP`, `fibreC2`), and C1's integral bases.

It lacks numerical complex roots, `ℚ` linear algebra as a producer convenience, and the heuristics (`nsimplify`,
`simplify`, `radsimp`) that some producers lean on.

### 1.2 The two estimates

| | (a) JSON from Python | (b) port to Lean (untrusted) |
|---|---|---|
| Python | JSON emitters beside each `lean_*` text emitter, and one entry script reading `toXY`'s problem (`expcorpus xy`'s JSON) and writing offers: **400–800** | none |
| Lean | offer readers for `G0Stored`/`ParamCert`, `SubKind`, `HypStored`/`HypCert`/`HypLogCert`, `G0KOffer` and `HypKOffer` (with `Fact (¬ IsSquare d)` built at run time from Mathlib's `DecidablePred IsSquare` on `ℚ`), `SqStored`/`SqCert`, G0-F's and GC's certificates (GC's Lean-side finishing exists as Lean text that the generated files include, `scripts/gc/PHelpers.lean`, to move into `Tool/`); reuses `ExpCorpus`'s `Lvl`/tower JSON readers: **700–1,200** | g0 500–900, sub 250–400, hyp/hypB/hypK 1,000–1,700, g0k 600–900, sq 450–700, G0-F 600–1,000, GC stage P 1,500–3,000 (with reuse of C1/C2/M4 producers), glue 250–400: **5,150–9,000** |
| Orchestration | the tool spawns `python -I`, with a time and memory cap per producer: **150–250** | none |
| Parity test | the JSON path against today's Lean-text path on the route corpora (same routed answers): **200–300** | Lean producers against the Python ones on the same corpora: **300–500** |
| **Total** | **≈ 1,450–2,550** | **≈ 5,450–9,500** |
| Runtime dependency | Python 3 with SymPy 1.14 and mpmath (the project's venv) | none |
| Risk | low: the producers are exercised by today's corpus runs | high: hypB/hypK search (up to 240–300 s in Python), G0-F's resultants, GC's Riemann–Roch; speed and parity unknown until built |

**(b) is about 3.5–4× (a).** By the lead's criterion that counts as much larger. **Recommendation: (a) for the
release.** Port to Lean afterwards, producer by producer, in reach order: `sq` (552), Hyp's three (192 + 78 on the
trig route), `g0k` (122), then `g0`/`sub`, G0-F and GC. Each port replaces its JSON path with no change to the
tool's interface (the offer type is the same). Variant (a′), if the lead wants the commonest genus-0 case free of
Python at release: port `g0` and `sub` only (+750–1,300; `√(1−x²)/x` is `g0`).

## 2. The target and the trust split

- **Lake targets** (`lakefile.toml`, which changes only with the lead's explicit approval, CLAUDE.md "Commands"):
  `[[lean_lib]] CertiRischTool` (root `Tool`, globs `Tool.+`), and `[[lean_exe]] certirisch` (root `Tool.Main`).
  `Risch` does not import `Tool`. The default build target includes both, so the gate builds and tests them.
- **Trusted:** the signed-off runs and their theorems, unchanged. **Untrusted, all in `Tool/`:**
  - the parser, the trig rewrite, the parameter lifting and the dispatcher;
  - the printers (back-substitution, Rioboo display, floor form);
  - the theorem table, JSON, the offer readers, the Python producers and the bridge.
- **Nothing in `Tool/` is a definition that a statement depends on.** So no sign-off is needed under "Definitions
  need human sign-off". Changes to it are ordinary code, reviewed at each stage's merge.

## 3. Output

The **text** gives:
- the input and "read as" (printed from the expression the run received);
- the route, the verdict and the answer, in `x`;
- conditions (positivity obligations, excluded points with jumps);
- **the main covering theorem** with its hypotheses, and one "also proved:" line naming the other readings;
- for parameters, "for symbolic n".

The **JSON** (`"schema": 1`) has `input`, `parsed`, `parsed_tree`, `obligations`, `route`, `verdict`, and
`antiderivative` with `text`, `certificate_form` and `checked` (`"integrateC"`, `"rioboo"` or `"display"`). It also
has `conditions`, `hypotheses`, `caveats` and `version`, and `readings`: a list of `{reading, theorem, file,
hypotheses, applies}`, all of them. `applies` is computed from the answer: `realization`, `germ`, `interval`,
`continuous-on-ℝ`, `definite`.

The main theorem per route and verdict, with the "also proved" set:

| Route, verdict | Main | Also proved |
|---|---|---|
| `integrateExpr` `integral` | `integrateExpr_sound` | `realForm_cross_unconditional` (one antiderivative on each interval where the conditions hold), `realForm_cross_integral`, `integrateExpr_definite` (when certified) |
| `integrateExpr` `notElementary` | `integrateExpr_sound` | `integrateExpr_notElementary_on`, `integrateExpr_notElementary_real` |
| `routeTrig3` direct `integral` | `routeTrig3_sound` | `trig_cross_of_hyps`, `trig_floor` (the continuous form on `ℝ`), `trig_period_rioboo` |
| `routeTrig3` `notElementary` | `routeTrig3_sound` | `routeTrig3_notElementary_on`, `routeTrig3_notElementary_germ` |
| `routeExpr6` `integral` (by route) | `routeExpr6_sound` | the route's `*_germ6` (`g0_germ6`, `sub_germ6`, `g0f_germ6`, `g0k_germ6`, `sq_germ6`, `g0x_germ6`, `gc_germ6`, `gc5a_germ6`) |
| `routeExpr6` `notElementary` | `routeExpr6_sound` | `routeExpr6_notElementary_on`, `routeExpr6_notElementary_germ` |
| `runE` (any) | `integrateE_completeOn_repCanon` | `viaP`: none beyond it; `ranGen`/`ranAbs`/`ranRel`: hypotheses `ResultE.Hyp` printed; the real-parameter reading is AC-3's (in progress), so the README's line is printed instead |

A self-test checks every name in the table against the library (`#check`, with a forged name as negative control).

## 4. Stages

Sizes are Lean lines unless marked, tests included. Every stage has negative controls (rule 9) as listed.

| Stage | Content | Size | Controls |
|---|---|---|---|
| **U1** core on `integrateExpr` | `Tool/Parse` (Pratt parser → `Sugar`, extended with trig names and a `param` node; fail closed), dispatch to `integrateExpr`, printer (tower variables → their subterms via `o.vals`; root sums raw until U3), JSON and text, `main`, the theorem table and its name check, the round-trip test `parse (print e) = e` on the corpus expressions, the `integrateC` closure check of printed `Expr` antiderivatives | 1,150–1,600 | malformed and unknown-function inputs refused (no verdict); a forged printed antiderivative is caught by `integrateC`; a forged theorem name fails the name check |
| **U2** readings | the table of §3 as data, `applies` from the answer, the conditions and excluded points (`Expr.conditions`, log-argument zeros), the "also proved" line | 150–250 | an answer whose reading does not apply (e.g. a `notElementary` with no defined point) gets no interval reading |
| **U3** root sums as arctangents | LogToAtan chains (Bronstein §2.8) over `ℚ` and `ℚ(√d)`, `R` factored by `factorQ`; non-real pairs `a ± bi` printed as arctangents; other `R` printed as `RootSum`. For roots in `ℚ(i)`, `checkRioboo` is run and the form is marked checked; otherwise display, with a numerical self-check of the printed form's derivative | 250–450 | a wrong chain is refused by `checkChain`; a displayed form with a sign error fails the numerical self-check |
| **U4** trig | the rewrite to `ExprK QI` (from `trig_frontend.py`'s integrand part), dispatch to `routeTrig3` with empty producers, back-substitution `t = tan(qx/2)`, the floor-and-period form `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋` with `P` from the chains (`trig_period_rioboo`), and the jump text | 350–550 | `1/(2 + cos x)` prints the A6d-1b form with `P = 2π/√3`; a mixed trig–exp input gets the route's own refusal |
| **U5** parameters | lifting to `ExprK (FQ k)` (named parameters → `c_i`), dispatch to `runE`, printing over `ℚ(params)`, "for symbolic n", the hypotheses of ledger answers, refusals with their meanings | 250–400 | `xⁿ` prints `x^(n+1)/(n+1)` with the genericity caveat; a `ranGen` answer prints its hypothesis; `exp(½·log x)` over `FQ` prints the `rootOverLog` refusal |
| **U6** routed algebraic (option (a)) | offer readers, the Python entry script and JSON emitters, the subprocess with caps, a printer per route (coordinate `t` → `(x, y)`, `y` the principal root, `ℚ(√d)` constants), the GI5b exclusion text, the trig route with producers | Lean 1,000–1,700 + Python 400–800 + parity 200–300 | one forged offer per producer kind rejected by the signed-off checks (`checkParam`, `checkSrc`, …) with no verdict change; a producer timeout gives the run's report, not a failure; parity with the Lean-text path on the route corpora |
| **U7** definite integrals | `--from a --to b`: a Lean Rioboo-certificate producer (chains from U3, roots in `ℚ(i)`, a subdivision search over `N = 16, 64, 256, 1024`, precision), `checkRioboo`, the value `G(b) − G(a)` printed in closed form (`integrateExpr_definite`); trig answers through `trig_floor` (every `a`, `b`); otherwise "antiderivative given; definite value not certified" | 300–500 | Bronstein 2.8.1 on `[1, 2]` certified; an interval containing a pole refused; no value printed from a formula across an excluded point |
| **U8** `#integrate` | an elaborator command over the core (`#integrate "…"`, `(params := …)`, `from a to b`), logging the text | 100–180 | the same inputs as the CLI tests give the same text |
| **U9** docs | the tutorial (the audit's §4, eleven worked examples, each run through the tool), a README section "Using CertiRisch", the JSON schema | docs | each example's printed output is pinned by a test |
| **Release total** | | **≈ 3,950–6,630** Lean + 400–800 Python | |
| **U10** SymPy bridge (soon after) | `certirisch` Python package: node-by-node translation with no simplification (`parse_expr(…, evaluate=False)` for strings), the echo, the numerical input check (seeded real and complex points, relative 1e-15, refusal on mismatch), the CLI as a subprocess | Python 300–500 | a mistranslated node (e.g. `sqrt(x**2) → x`) is refused by the numerical check; an evaluated SymPy object triggers the warning |

**Merge points** (rule 12, milestones): M-A after U1–U2; M-B after U3–U5; M-C after U6; M-D after U7–U9. Each stage
keeps its own commits.

**Order and dependencies:**
- U1 first. U3 before U4 (the floor form needs the chains) and before U7.
- U6 needs U1's printer and is otherwise independent: it can run beside U3–U5.
- U8 after U1, U9 last, U10 after the release.

## 5. Branch care (enforced in `Tool/`, stated in the output)

As in the audit's §2.4:
- principal branches exactly as written, and never `(x²)^{1/2} = x`, `√a·√b = √(ab)` or `(u^p)^{1/d} = u^{p/d}`
  (known debt 48's caveat);
- positivity obligations printed;
- excluded points listed, with continuity across them as proved (A6c, A6d-1a) and the trig jump;
- the routed `y` is the principal root, read as germs ("near every point of …");
- parameters are generic: special values such as `n = −1` are not covered, and real parameter values are AC-3's;
- ledger answers print their hypothesis;
- `notElementary` prints its strongest proved reading;
- definite values only when certified.

## 6. Questions put for sign-off (v1; answered in §7)

1. **(a) for U6**, with (b) afterwards producer by producer (§1.2). Or (a′): also port `g0`/`sub` at release.
2. **`lakefile.toml`**: add `[[lean_lib]] CertiRischTool` and `[[lean_exe]] certirisch` (§2); CLAUDE.md requires
   the lead's explicit approval to change it.
3. **The continuous trig form and arctangents are display-only** unless their chains are checked. `checkRioboo`
   (ADR 0069 R2) checks roots in `ℚ(i)` only, and `1/(2 + cos x)` has `α = ±i/√3`. So its form is printed as
   display, with a numerical self-check, and `trig_floor`/`trig_period_rioboo` are named as the theorems whose
   formula it instantiates. Should extending `checkRioboo` to roots in `ℚ(i, √d)` (trust-base work) be put to the
   analytic-model session, so that these forms become checked?
4. **GI5b is excluded** (it needs Rubi's answer). Its inputs get GI5a's answer or the run's report.
5. The tool's `Test/` files run under `run_tests.py` like any test. Should the corpus round trip (U1) and the
   route parity (U6) be gate steps, or tests run before each merge?

## 7. The lead's decisions (2026-12-15)

The plan is approved: U1–U9, merging at M-A to M-D, with U10 after the release.

1. **Producers: (a) only for the release.** They are ported later in reach order, `sq` first. When Python or a
   producer is missing, the tool says so explicitly: the answer is the run's own report, labelled as such.
2. **`lakefile.toml`: approved.** Add `[[lean_lib]] CertiRischTool` and `[[lean_exe]] certirisch`.
3. **The checker for roots in `ℚ(i, √d)` (R2-Q) is approved.** The lead is asking the analytic-model session to do it
   after A6e-1. Until then, U4 prints the trig form labelled as display, with a numerical check.
4. **The GI5b exclusion is accepted**, with the explanation printed.
5. **Gating:** the parser round-trip test is a gate step. The routed parity test runs before each U6 merge.

## 8. Amendment 1: U5's provisos for parametric answers (the lead, 2026-12-15)

**The lead's addition:**
- **Parametric `integral` answers** get provisos:
  - factor the answer's denominators in the parameters and print "valid for n ≠ …": rational roots for one
    parameter, the polynomial condition otherwise;
  - where the exceptional values are rational, re-run the integrator at each one and print the special answer
    (e.g. "at n = −1: log x").
- **Parametric `notElementary` answers** print "for generic parameters; special values may differ".

**Design.**

1. **The exceptional set** is computed from the certificate of a `runE` `integral` answer (`v`, the log
   coefficients and arguments, the root sums), read through `repCanon` (numerator and denominator as polynomials in
   `c₀, …, c_k`). It contains:
   - the zeros of every denominator of every `FQ k` coefficient in the certificate and in the tower's step
     arguments;
   - the values where a log argument vanishes identically (the common zeros of its coefficients' numerators);
   - the values where the integrand's own constants are undefined. These are reported as "the integrand is
     undefined at n = …".
2. **One parameter:** the rational roots of each polynomial (`rationalRoots` on `ℚ[c₀]`), printed exactly. Each
   polynomial with no rational root (or with a factor of degree ≥ 2 left after removing them) is printed as a
   condition, "and n not a root of n² − 2".
   **Several parameters:** each polynomial is printed as "p(n, m) ≠ 0", with content and repeated factors removed
   and no multivariate factorization. If a polynomial involves one parameter only, the one-parameter rule applies to
   it.
3. **Special answers:** at each rational exceptional value `a` of a parameter `cᵢ`, the input is specialized
   (`cᵢ := a` in its `FQ` constants; a constant whose denominator vanishes there makes the integrand undefined, and
   that is reported) and run again:
   - `integrateExpr` (U1's path) when no parameter remains, or `runE` over `FQ (k − 1)` otherwise;
   - the special answer is printed with its own covering theorem and provisos;
   - nesting is capped at two levels, with a note when the cap is hit.
4. **Where the provisos come from.** "Valid for n ≠ …" is the specialization of the generic certificate's identity
   `f = Dv + Σ cᵢ·Duᵢ/uᵢ + …` at values where every coefficient is defined. That is mathematically sound, but it is
   **not yet a Lean theorem**: it is the generic-to-special transfer (reserved ADR 0061) and AC-3's real-parameter
   reading. So:
   - the text adds "(by specializing the generic answer; not yet a Lean theorem: ADR 0061, AC-3)";
   - the JSON reading `specialization` has `theorem: null` and `status: "unproved"`;
   - the special answers at rational exceptional values are covered by their own theorems (`integrateExpr_sound`,
     unconditional);
   - values outside the exceptional set where the generic tower degenerates (an exp argument becoming `0`, or a
     rational exponent turning a generator algebraic, as `x^n` at `n = 1/2`) are not exceptional for the specialized
     formula. Its identity still holds as functions wherever its coefficients and log arguments are defined. The text
     makes no further claim there.
5. **`notElementary` over parameters** prints "for generic parameters; special values may differ" (e.g.
   `∫ x^n·e^x` is not elementary for generic `n`, but it is for `n ∈ ℕ`). No special values are searched for.

**Controls:**
- `xⁿ`: "valid for n ≠ −1"; "at n = −1: log(x)".
- `e^{n x}`: "valid for n ≠ 0"; "at n = 0: x".
- `1/(x² − n)`: the root sum's condition; `n = 0`'s special answer `−1/x`.
- A two-parameter input prints a polynomial condition.
- **Negative controls:**
  - a value outside the exceptional set is not re-run;
  - a forged exceptional value (added by hand) gives a special answer that agrees with the generic answer
    specialized there, checked numerically, so the proviso list is not padded silently;
  - the integrand's own undefined value is reported, not re-run.

**U5 re-estimated:** 250–400 → **780–1,260**. The base is 250–400. On top of that:

| Piece | Lines |
|---|---|
| Collecting the coefficients and their denominators | 100–150 |
| One-parameter roots and conditions | 70–110 |
| Specialization and re-runs | 150–250 |
| Text and JSON | 60–100 |
| Tests and controls | 150–250 |

The release total becomes **≈ 4,480–7,490** Lean lines plus 400–800 Python.

### 8.1 Special values of a parametric `notElementary` (the lead, 2026-12-16; for U5)

For a parametric `notElementary` verdict (not elementary for generic values of the constants), U5 may also try a
few small values of each constant, and report the ones where the integral **is** elementary, with their
antiderivatives. Example: ∫ xⁿ·eˣ dx is not elementary for generic n, but it is elementary for n = 0, 1, 2, …
(n = 1 gives (x − 1)·eˣ).
- **Which values:** small integers and simple fractions (e.g. −3…5 and ±1/2), each a separate run of the
  non-parametric path on the substituted integrand (as amendment 1's special values are), under a short time
  limit.
- **Marked as checked special cases, not a characterization.** For example: "Checked special cases: for n = 0,
  1, 2, 3, 4, 5 the integral is elementary (n = 1: (x − 1)·eˣ + C). These are the values tried, not a list of
  all the exceptions." Each listed value carries its own verdict and theorem under `--details` and in the
  JSON (`special_cases`). Values where the substituted run is also `notElementary` are not listed in the
  default output (they are in the JSON).
- **Optional:** on by default in the REPL and the one-shot text output, off with `--no-special-cases`. The
  time spent is bounded, and the line says if the limit cut the list short.
- **Tutorial:** ∫ xⁿ·eˣ dx becomes a tutorial example (U9, once U5 lands): the generic verdict, then the
  checked special cases.
- **Size:** +60–120 Lean lines in U5.

### 8.2 U5 design v1 (2026-12-17; signed off with the restrictions below)

**The lead's decisions for U5** (2026-12-17):
1. **Arctan forms when the roots lie in ℚ(params)(i).** No sign split is needed then: ∫1/(x² + a²) prints
   `(1/a)·arctan(x/a)` with "a ≠ 0", plus the special value at a = 0.
2. **When the explicit form depends on a parameter's sign** (1/(x² + a)), print the sum-over-roots form with a plain
   one-line note saying why. The sign split comes later as **U5b**.
3. **Avoid freeness hypotheses where normalization removes them** (e^(ax)·e^(bx) → e^((a+b)x)). Phrase the remaining
   ones in plain words, with an example.
4. **A time limit** for parametric runs, giving "not answered (time limit)" rather than hanging.

Also: entries whose answer depends on a sign get a second, negative sample in the benchmark.

#### The probe: `runE` on 32 textbook-style parametric integrands (2026-12-17)

**Harness.**
- `Scripts/U5Probe.lean` (`lake exe u5probe FILE ID`), compiled, untrusted.
- It runs `runE (towerBuilderFQ k) repCanon true`, as `Test/S2bRunE.lean` does.
- The driver `u5_probe.py` runs each input in its own process, under `MemoryMax=16G` and a 120 s limit.
- Both are committed with U5.

**Result: all 32 are decided, all through `viaP`** (ADR 0044's producer path, whose reading carries no hypothesis
beyond the genericity built into κ). 27 are `integral` and 5 `notElementary`:
- `x^n·e^x` and `x^n·e^(bx)` (incomplete gamma);
- `e^(ax²)` (erf/erfi);
- `e^(ax)/x` (Ei);
- `log x/(x + a)` (dilogarithm).

Every verdict is the mathematically right one for generic parameters.

| inputs | answer shape |
|---|---|
| `x^n`, `x^n·log x`, `x^n(1+x)`, `(ax+b)^n`, `e^(ax)`, `x·e^(ax)`, `x²e^(ax)`, `x·e^(ax²)`, `e^(ax)e^(bx)`, `log(ax)`, `x·log(ax)`, `log(ax)/x`, `1/(x+a)²` | `v` only (rational in the tower) |
| `1/(x² + a²)`, `1/(x² + a)`, `1/(x² − a²)`, `x/(x² + a)`, `1/(x(x+a))`, `a/(x² + 1)`, `1/(ax + b)`, `(ax+b)/(x² + c)`, `1/(ax² + bx + c)`, `e^(ax)/(1 + e^(ax))`, `e^x/(e^x + a)`, `1/(x·log(ax))` | one root sum, no `v` |
| `log(x + a)`, `x²·log(ax + b)` | `v` and one root sum |

**Times.**
- Wall time per process (startup included): min 0.12 s, median 0.13 s, max 0.53 s.
- Run time inside the process: median 3 ms, max 418 ms (`x^n·e^x`, `x^n·e^(bx)`).
- **None is near 10 s**, so FQ performance is not user-facing for textbook inputs. The optimization session's
  priorities need not change for U5. Timeouts are known from corpus-scale inputs (4 and 9 parameters, ADR 0047's
  corpus), which is what the time limit is for.

**Consequence for the design.** No input reached `ranGen`, `ranAbs` or `ranRel`, so the freeness hypotheses (item 3)
are a robustness path, not a common one.

**e^(ax)·e^(bx).**
- Answered through `viaP` with two exp generators: `e^(ax)·e^(bx)/(a + b)`.
- Its denominator makes `a + b ≠ 0` a proviso, with the special answer `x` at `b = −a` (amendment 1).
- `a = b` is not exceptional for the formula, which holds there too.
- Normalizing to `e^((a+b)x)` therefore changes the display, not the claim. U5 normalizes at lowering anyway: one
  generator gives a shorter answer, and no freeness question can arise.

#### Design

**D1. Lowering** (`Tool/Param.lean`, after `Tool/Trig.lean`'s `lowerK`).
- The input's parameters, in order of first appearance, become `c₀, …, c_k` in `FQ k` (`FQ k` has k + 1 parameters),
  via `.cst (FQ.fvar k i)`.
- A symbolic power `u^b` lowers to `exp(b·log u)`, with U1's positivity obligation `u > 0`.
- **Normalization before the run:**
  - `exp(u)·exp(v)` becomes `exp(u + v)`;
  - `exp(u)^k` becomes `exp(k·u)`;
  - `(u^b)·(u^c)` becomes `u^(b+c)`.
  - Each is an identity of functions wherever both sides are defined; positivity obligations are kept.
- Trig input with parameters stays refused (the trig route works over ℚ(i), not `FQ k`), with today's sentence.

**D2. The run, under a time limit.**
- The tool runs `runE (towerBuilderFQ k) repCanon true` in a **child process of itself**
  (`certirisch --internal-param`, the input on stdin, the answer back as JSON).
- The parent kills it after the limit: default 10 s, `--time-limit S` to change it.
- On a time limit, the verdict is `notAnswered`, with the plain sentence "Not answered (time limit: 10 s). Symbolic
  constants make some integrals slow; try `--time-limit 60`, or give the constants values." The exit code is
  §19's for not answered.
- A pure Lean computation can't be interrupted, so the child process is the robust choice. It costs about 50 ms of
  startup, measured on the probe.

**D3. Printing over ℚ(params)** (`Tool/ParamPrint.lean`).
- An `FQ k` element (`repCanon`: n/d over `SP`) prints with the parameters' names, in conventional order: `1/a`,
  `(a + b)`, `1/(n + 1)`.
- Tower elements print through a `toExprK` (U1's `toExpr` over `FQ k`).
- The exact form (JSON, `--details`) uses the parser's syntax, so the round-trip check (§24.3, the stage after U5)
  covers it.

**D4. Root sums** (`R ∈ FQ k[z]`), per factor:
- **Degree 1:** roots found by `rootsFQ`. Each root `α` gives `α·log|S(α)|`.
- **Degree 2:** with `Δ = b²/4 − c ∈ FQ k`, the candidates `√Δ` and `√−Δ` are found by `rootsFQ` on `w² − Δ` and
  `w² + Δ`. Its candidates are checked, so a wrong one is refused.
  - `Δ = β²`: two real roots `p ± β`, printed as a log pair (as `RootSums.expand` does over ℚ).
  - `−Δ = β²`: roots `p ± iβ` in `FQ k(i)`. With `S(p + iβ) = P + iQ` and `Q` a nonzero constant in x (as over ℚ),
    the pair is `p·log(P² + Q²) + 2β·sign(Q)·arctan(P/|Q|)`. **The sign of `β` or `Q` is a parameter's sign, so
    arctan's oddness is used instead: `2β·arctan(P/Q)`, with no absolute value.** Example: ∫1/(x² + a²) =
    `(1/a)·arctan(x/a)`. This is continuous in x wherever `Q ≠ 0`, which holds for generic parameters.
  - **Neither is a square** (1/(x² + a)): the sum-over-roots form `Σ_{α² = −1/(4a)} α·log(x + 2aα)`, with the note:
    "The explicit form depends on the sign of a: an arctangent when a > 0, logarithms when a < 0. This version
    writes it as a sum over the roots." (U5b: the sign split.)
- **Degree 3 and more:** sum-over-roots form, as over ℚ today.

**D5. Provisos and special values** (amendment 1, §8; §8.1).
- **The exceptional set:**
  - the factors of every denominator in the certificate (`v`, the log coefficients and arguments, root-sum
    coefficients after D4) and in the tower's steps;
  - the values where a log argument vanishes identically;
  - the integrand's own undefined values.
- **One parameter:** its rational roots, by `rootsFQ` on ℚ[c]. **Several parameters:** each factor printed as a
  condition (`a + b ≠ 0`).
- **Special answers:** at each rational exceptional value, the input is substituted and run again.
  - The substitution `cᵢ := q` is done on the input's text, then parsed and lowered again; no `FQ` specialization is
    needed.
  - With no parameter left, the run is U1's `integrateExpr`; otherwise it is `runE` on k − 1 parameters.
  - Nesting stops at depth 2.
- **`notElementary`:** "for generic values of n; special values may differ", then §8.1's tried values (−3…5, ±1/2),
  each a separate run under the same time limit.

**D6. What is claimed** (status line; Theorems pins).
- The reading is `integrateE_sound` (C-S9 `ExpSound`): for every κ : ℚ(c) → ℂ, which makes the parameter values
  algebraically independent over ℚ.
- In words, "Proved in Lean for generic values of a" (`--details`: the theorem and the reading).
- The provisos say what holds at excluded and special values:
  - the specialization of the generic answer is "by specializing the generic answer; not yet a Lean theorem"
    (amendment 1, ADR 0061, AC-3);
  - the special answers carry their own theorems.
- **Hypotheses of the rarer shapes**, in plain words with an example:
  - `ranGen`: "assuming no unexpected algebraic relation between the constants it introduces (such as log 2 or e^a)
    and a; true except for special values of a".
  - `ranRel`: "assuming the roots it introduces (such as √2) are independent of the other constants".
  - `ranAbs`: no hypothesis beyond the constants' usual values.
  - A refusal (`notFree`, `outOfScope`, `rootOverLog`, `undefined`) uses its meaning's plain sentence, as U1's
    refusals do.

**D7. Numerical checks.**
- Every printed parametric answer is checked like U3c's self-check, at two sample values of each parameter: the
  benchmark's (a = 7/5, b = 3/2, c = 5/2, n = 5/3) and a second, negative one (a = −3/4, b = −2/3, c = −5/3,
  n = −1/3).
- Each parameter is skipped where its conditions fail, as when n = −1/3 makes `x^n` need x > 0.
- An answer that fails either check is not shown ("not shown" wording).
- For the sum-over-roots form, the check evaluates the sum numerically over the roots, including at a < 0, so the
  note's claim is tested.

#### Pins and controls (Test/Adr70U5.lean; benchmark; corpus)

**Pins (display, provisos, special values):**

| input | display | provisos and special values |
|---|---|---|
| `x^n` | `x^(n+1)/(n+1)` | "valid for n ≠ −1"; "at n = −1: log(x)" |
| `e^(a*x)` | `e^(a·x)/a` | "a ≠ 0"; "at a = 0: x" |
| `1/(x^2+a^2)` | `(1/a)·arctan(x/a)` | "a ≠ 0"; "at a = 0: −1/x" |
| `1/(x^2-a^2)` | `(1/(2a))·log|(x − a)/(x + a)|` | "a ≠ 0" |
| `1/(x^2+a)` | the sum-over-roots form | the sign note; "at a = 0: −1/x" |
| `e^(a*x)*e^(b*x)` | `e^((a + b)·x)/(a + b)` | "a + b ≠ 0"; "at b = −a: x" (normalized) |
| `1/(a*x+b)` | `(1/a)·log|a·x + b|` | "a ≠ 0" |
| `x^n*e^x` | not elementary for generic n | special cases n = 0…5 listed (n = 1: `(x − 1)·eˣ`) |

**Negative controls:**
- **A forged exceptional value** (added by hand) gives a special answer equal to the generic one specialized there,
  numerically, so a padded proviso list is caught.
- **The integrand's own undefined value** is reported ("the integrand is undefined at a = 0"), not re-run:
  `1/(a*x)` and `log(a*x)` at a = 0.
- **A value outside the exceptional set** is not re-run.
- **Wrong displays are caught:**
  - `(1/a)·arctan(x·a)` for `1/(x² + a²)`;
  - an arctan form for `1/(x² + a)`, which fails at the negative sample (this tests the note's honesty);
  - a sign slip in `e^((a − b)·x)`.
- **Time limit:**
  - an input made slow on purpose (9 parameters, from ADR 0047's corpus timeouts) gives "not answered (time limit)"
    within limit + 1 s;
  - an honest input under the limit is answered;
  - the child's death (killed by the cap) gives the internal-error wording, not a crash.
- **Normalization:**
  - `e^(a*x)*e^(b*x)` and `e^((a+b)*x)` give the same answer;
  - `x^n*x^m` lowers to one power;
  - a control where merging would be wrong is not merged: `sqrt(x)^2` keeps its obligation.
- **Conservativity** (checklist 11): every input without parameters takes U1's path unchanged. The whole CLI corpus
  must show no verdict change.

**Benchmark:**
- U5 should move the parametric row: 18 refused → about 17 answered and 1 not elementary.
- The sign-dependent entries (T-p08 `1/(x² + a)`, T-p14 `(ax+b)/(x² + c)`) gain a negative sample, as the lead asked.

#### Estimate (revised after the probe)

| Piece | Lean lines |
|---|---|
| D1 lowering and normalization | 100–160 |
| D2 child process and time limit | 60–100 |
| D3 printing over `FQ k` | 120–200 |
| D4 root sums (degree 1, degree 2 with arctan; compact with the sign note) | 250–400 |
| D5 provisos and special values (with §8.1) | 400–650 |
| D6 statuses, readings, plain hypotheses | 60–100 |
| D7 numerical checks at two samples | 60–100 |
| Tests and controls | 250–400 |
| **Total** | **1,300–2,110** |

That is unchanged from the estimate sent earlier. The probe removes the performance risk but not any of the pieces.

**Order of build:**
1. D1 + D2 + D3 with `v`-only answers (`x^n`, `e^(ax)`, logs): the first visible gain;
2. D4;
3. D5;
4. D6 and D7 throughout.

Each is a separate commit, with one gate at the end, or two if D5 runs long.

#### Sign-off (the lead, 2026-12-17)

- **Decisions 1, 2, 4 and 6:** signed off as written.
- **Decision 3, restricted:**
  - Use `2β·arctan(P/Q)` only when `Q` is constant in x (the quadratic-factor case, argument `(x − α)/β`), so the
    printed form has no jumps.
  - Otherwise, the sum-over-roots form with the note.
  - New control: an arctan form whose denominator depends on x must not be printed.
- **Decision 5, reworded:**
  - **Integral answers:** if the library proves that the answer specializes to every parameter value where its
    denominators are nonzero (or that is cheap to add), print "Proved in Lean for every value of a except a = 0",
    then the special answers. If not, report what it would take.
  - **Not-elementary answers:** "Proved in Lean for a treated as a symbol; particular values can differ", then §8.1's
    small values.
- **Order:** report the specialization finding before building piece 3 (provisos). Pieces 1 and 2 can start after
  U4c's gate.

#### The specialization finding (2026-12-17)

**Not proved today, and not cheap.**
- Every parametric reading quantifies over ring homomorphisms `κ : FQ k →+* ℂ`: `integrateE_sound` (`ExpSound`) and
  AC-3's `runE_notElementary_germ` and `runE_integral_germ` with `RealK κ` (`Risch/TB/Interface.lean`: real values).
- A ring homomorphism out of the field `ℚ(c₀, …, c_k)` is injective. So `κ` can send `a` to π or e (any tuple
  algebraically independent over ℚ) but never to `2` or `√2`, where `a − 2` would have to map to `0`.
- The theorems are therefore **exactly "for a treated as a symbol"** (every algebraically independent value), not
  "every value except the denominators' zeros".
- ADR 0061 (reserved: the generic-to-special transfer) covers a different gap, `ranGen`'s ledger symbols, not
  parameter values.

**What "every value of a except a = 0" would take** (a stage in the analytic session's track):
1. **AC-3c's `runE` corollary** (ADR 0068 §13.3, decision 2; deferred, +400–800): `runE`'s `integral` answers read
   as real antiderivatives on intervals, at real `κ`.
2. **A density transfer**, about 700–1,400 lines. For fixed x, both sides (the printed form's derivative and the
   integrand) are continuous in the parameters on the open set where the denominators and the formula's conditions
   hold, and they agree at algebraically independent real parameter values. Those are dense: their complement is a
   countable union of zero sets of nonzero polynomials (Baire, or a measure-zero argument; Mathlib's countability of
   algebraic numbers covers one parameter, name to be checked, rule 1). So they agree everywhere on that set.
   - It needs joint continuity of `realFormK` in the parameters off the exceptional set, including the log branches
     and `|…|`.
   - The derivative identity passes to the limit through the explicit derivative formula, not through `HasDerivAt`
     limits.
3. **The tool's side** (150–300): the exceptional set it prints (the denominators' zeros) must imply step 2's
   hypotheses (definedness and continuity), as a stated lemma.

**Total:** about 1,250–2,500 lines, mostly analytic.

**A cheaper partial alternative** (600–1,000): an algebraic specialization theorem for **rational** values only
(evaluate the certificate where every coefficient's denominator is nonzero, and show that the evaluated certificate
passes the ℚ checker). It would cover "a = 2", but not "a = √2". So it can't justify "every value except a = 0"
either.

**Proposed wording until then** (decision 5 for `integral` answers):
- "Proved in Lean for a treated as a symbol; checked numerically at sample values of a (including a negative one).
  Excluded: a = 0." Then the special answers, each with its own theorem.
- That is, the `notElementary` wording's first half, applied to `integral` answers, plus the numerical check of D7.

**Piece 3 waits for the lead's choice:** this wording, or one of the two routes above first.

#### Decision 5 for `integral` answers (the lead, 2026-12-17)

Ship the proposed wording now: "Proved in Lean for a treated as a symbol; checked numerically at sample values of a
(including a negative one). Excluded: a = 0." Then the special answers. Piece 3 is built with it.

#### Assessment: specializing through the localized ring `ℚ[a, 1/D]` (the lead's question, 2026-12-17; no build)

**The idea.**
- Let `R = ℚ[c][1/D] ⊂ FQ k`, with `D` the product of every denominator the answer's data divides by.
- A ring homomorphism `ψ_{a₀} : R → ℂ` exists for **every** `a₀` with `D(a₀) ≠ 0`, rational or not, so the formal
  identity specializes without continuity arguments.

**It doesn't need `integrateE_sound` restated.** The specialization is a theorem about any certificate the checker
accepts (`checkTowerIntegralK T f c = true`) whose data lie in `R`. That covers the tower's step data, `v`, the log
coefficients and arguments, the root sums' `R(z)` and `S`, and the integrand's constants. The run and its κ-readings
are not involved. With rule 9c, the certificate is a witness, the tool computes `D` from it, and the theorem holds for
any `D` with the data in `R`.

**What `D` must contain** (wider than the printed denominators):
- the coefficient denominators;
- a unit coefficient (for example the leading one) of every log argument `uᵢ` and of every tower-level denominator,
  so that `Du/u` stays defined after specializing;
- the discriminant of each root-sum polynomial, so that its roots don't collide;
- the integrand's own denominators.

For `1/(x² + a²)` this is still `a ≠ 0`. In general the printed "Excluded" list is `D`'s zeros, and it can be longer
than a textbook's.

**What it gives, in two layers:**
1. **The formal identity at each `a₀`** (`D(a₀) ≠ 0`). The certificate's identity `f = Dv + Σ cᵢ·Duᵢ/uᵢ + …`, cleared
   of denominators to a polynomial identity over `R[x][t₁, …]`, maps to `ℂ[x][t₁, …]`. Polynomial rings need no
   transcendence for a ring homomorphism, and the derivation commutes because the tower's rules (`t′ = b′t`,
   `t′ = u′/u`) have their data in `R`.
   - Cost: `R` as a subring of `FQ k` (membership decided by dividing by `D^m` on canonical representatives; a
     definition, needs sign-off), `ψ_{a₀}`, and mapping the cleared identity through the nested `LvlK` levels.
   - About **800–1,500**, mostly the clearing through the levels.
2. **The real-interval meaning.** Realize the specialized polynomial tower as functions (`t ↦ e^{a₀x}`, `log`), which
   needs only a polynomial ring homomorphism, so no transcendence is needed even where a generator degenerates (for
   example `e^{0·x} = 1`). Then divide by the realized cleared denominator where it is nonzero. That gives "G is an
   antiderivative of f at every x where that denominator is nonzero and the logs are defined", with A6c's `log|…|`
   real form, and the root sums' real forms at `a₀` (the discriminant is in `D`).
   - Cost: A6's realization machinery generalized from ℚ to ℂ coefficients, and the real forms at `a₀`.
   - About **700–1,400**.

**Total ≈ 1,500–2,900**, against the density route's 1,250–2,500.

**Compared with the density route:**
- **Covers:** every `a₀` with `D(a₀) ≠ 0`, complex included. Density covers real `a₀` only.
- **Simpler in kind:** algebra and polynomial realization; no Baire or measure-zero argument, and no joint continuity of
  `realFormK` in the parameters (the density route's riskiest step: log branches and `|…|` across parameter values).
- **Doesn't depend on AC-3c's deferred `runE` corollary**, so the analytic session's order is not changed.
- **A side benefit:** a `ranGen` answer's ledger symbols (`σ = log 2`) can be specialized too (`σ ↦ log 2` through
  `R[σ]`, a polynomial ring), which narrows ADR 0061's gap for those answers.
- **Costs:** a new definition (`R`, membership by `D`) for sign-off, and an exceptional set wider than the printed
  denominators (the tool prints `D`'s zeros).

**What neither route gives:**
- `notElementary` at particular values (it doesn't specialize: `x^n·e^x` is elementary at n ∈ ℕ);
- coverage at `D`'s zeros, which the special answers handle for rational zeros and leave uncovered otherwise
  (`a² = 2`).

**Recommendation:** the localization route, when "for every value" is wanted. It is the same order of size, avoids
the continuity layer, and doesn't wait for AC-3c. A natural owner is the analytic session (layer 2 reuses A6) or a
small ADR of its own. U5 ships with the symbol wording either way.

#### Planned follow-up: "every value" by localization (the lead, 2026-12-17)

**The localization route is adopted as the plan for "every value".** It is not part of U5, which ships with the
symbol wording.
- **Owner:** the analytic session, or a small ADR of its own.
- **Estimate:** 1,500–2,900 lines. That is the formal identity at each `a₀` (800–1,500, with one new definition for
  sign-off: the subring `ℚ[c][1/D]` and its membership test) and the real-interval meaning (700–1,400).

| | Localization (adopted) | Density |
|---|---|---|
| values covered | every `a₀` with `D(a₀) ≠ 0`, complex included | real `a₀` only |
| arguments | algebra and polynomial realization | Baire or measure-zero argument; joint continuity of `realFormK` in the parameters |
| depends on AC-3c's `runE` corollary | no | yes |
| exceptional set | `D`'s zeros (wider than the printed denominators) | the printed denominators |
| size | 1,500–2,900 | 1,250–2,500 |
| side benefit | ledger symbols (`σ = log 2`) specialize too (part of ADR 0061's gap) | — |

**The tool's exclusion line when it lands.** It separates technical exclusions from real failures and never implies
the answer is wrong at an excluded value. Example: "Proved for every a except a = 0; values where a² = 2 are not
covered by the proof". `a = 0` is a real failure, where the answer's denominator vanishes, and has its special answer.
`a² = 2` is a zero of `D` only: the formula may well hold there.

## 9. Amendment 2: the design principle (the lead, 2026-12-15)

**Principle, recorded and applied throughout.** The **default output is for someone who has never thought about these
issues**:
- plain-language verdicts (`notElementary`: "has no antiderivative in terms of elementary functions; this is
  proved, not a failure to find one");
- familiar real forms (`log|x|`, `arctan`), continuous trig forms, and "+ C";
- conditions in words ("valid for n ≠ −1; at n = −1 the answer is log|x|");
- forgiving input syntax (implicit multiplication `2x`, `ln`, `e^x`, `**`, `√`, an optional `∫ … dx`, function
  application without parentheses for a simple argument) with a "Read as:" echo;
- helpful errors with working examples, and never a stack trace.

**Expert detail** sits behind `--details` (text) and `--json`: covering theorems and their hypotheses, all
readings, the route, the certificate and the closure check.

**How it changes the stages.**

| Stage | Change |
|---|---|
| U1 | The two output levels; the forgiving parser (the round trip is unchanged: the echo is printed in the canonical form, which the parser reads back exactly); `log|u|` for the certificate's logarithms in the default text. The checked form (`log u`, as `integrateC` reads it) is shown under `--details`, with `realForm_cross_unconditional` as the theorem that gives the `log|u|` form. "+ C"; plain refusals with examples. |
| U2 | Conditions and excluded points in words. |
| U3–U5 | Their outputs in the same two levels. |
| U9 | The tutorial is written for the default output. |

**New stage UT (usability test), after U2.** A fresh session is given only the tutorial (the draft for the U1–U2
scope) and the tool. It tries a dozen integrals chosen by the lead or the tester, not by the builder, and reports
every confusion: wording, errors, conditions, anything it had to guess. Each report item is either fixed or
recorded with a reason. The report is copied into `notes/reviews/` as rule 10 describes. UT repeats after U4–U5
and before the release (M-D).

**Size:**

| Item | Lines |
|---|---|
| Forgiving parser | +60–120 |
| The two output levels and the wording | +150–300 |
| UT | sessions, not lines |

The release total becomes **≈ 4,690–7,910** Lean lines plus 400–800 Python.

**§9.1 Every output explains itself (the lead, 2026-12-15).**

Anything non-obvious in an answer gets a **one-line plain-language explanation inline** in the default output, so
that the user never needs the docs or the source to understand why the answer looks as it does. Examples:
- `log|x|` against `log x`;
- floor and period terms;
- "not elementary";
- sums over the roots of a polynomial that cannot be solved in radicals;
- parameter exceptions;
- excluded points;
- out-of-scope verdicts.

**Jargon** (towers, certificates, root sums, realizations, routes, readings) appears **only** behind `--details` and
`--json`.

The tool keeps one table of these explanations (`Tool/Explain.lean`): one entry per kind of non-obvious feature.
Each entry has a test that a run showing the feature prints the line.

**Technical terms are glossed** (the lead, 2026-12-15): a technical term in the default output always comes with
a few plain words:
- "an elliptic curve (y³ = 1 − x³), where integrals usually aren't elementary";
- "symbolic constants (letters standing for unknown numbers)";
- "the principal branch (the usual real value)".

A test lists the technical terms the default output may use (`elliptic`, `genus`, `branch`, `symbolic`,
`elementary`, `residue`, …) and checks that every `Explain` line that uses one also glosses it, by a pinned
phrase per term.

**UT's pass criterion:** the newcomer reports no "why does it say that?" moments. Each such moment found is a
missing or unclear explanation line, and it is fixed before the stage passes.

## 10. Amendment 3: a REPL, stage U2r (the lead, 2026-12-15)

**Stage U2r**, after U1–U2 and before UT, about **150–300 lines**. With no argument, `certirisch` starts an
interactive loop:

- **Prompt and input.** The prompt is `∫ `; the integrand is read with an optional `dx`, and the default
  (friendly) output is printed for each line.
- **ASCII fallback.** The prompt becomes `int> ` when the locale is not UTF-8 (`LC_ALL`/`LC_CTYPE`/`LANG`) or with
  `--ascii`.
- **Commands:**

  | Command | Effect |
  |---|---|
  | `:help` | the syntax, the commands and the working examples |
  | `:details` | toggles the expert view (`--details`) |
  | `:json` | toggles JSON output |
  | `:quit` (also `:q`, end of input) | leaves the loop |

- **History.** `:history` lists the session's inputs, and `!n` re-runs input `n` (`!!` the last one).
  Arrow-key history comes from linenoise (the lead, 2026-12-15). It is **persisted** to `~/.certirisch_history`:
  - the path can be changed with `--history-file PATH` or `CERTIRISCH_HISTORY`;
  - it is off with `--no-history`;
  - it is capped at 1,000 entries, and only inputs are saved, never outputs;
  - the file is created with mode `0600`.
- **Tab completion** of the known function names (`exp`, `log`, `ln`, `sqrt`, the hyperbolic ones, and the trig
  ones from U4) and of the REPL commands (`:help`, `:details`, …), through linenoise's completion callback.
- **Line editing** (the lead, 2026-12-15): **linenoise** (BSD 2-clause, one C file), vendored under
  `Tool/c/linenoise/` with its licence notice kept verbatim. It is compiled through a Lake `extern_lib` and called
  through Lean's FFI (a small C shim plus `@[extern]` declarations). It gives arrow-key recall, editing and an
  in-session history.
  - **Not GNU Readline:** it is GPL v3, and would force the tool's licence.
  - The README's licence section lists linenoise beside the other third-party material.
  - The docs mention `rlwrap certirisch` as an alternative.
  - When standard input is not a terminal (scripted sessions, tests), the loop reads plain lines, with no
    linenoise.
- **Unicode prompt check.** Upstream linenoise measures the prompt's width in bytes, so `∫ ` (3 + 1 bytes, 2
  columns) may misplace the cursor when a line is redrawn. U2r checks this in a terminal (`script`/`tmux`),
  editing a line longer than the terminal width and moving the cursor. If it is wrong, U2r either uses a
  UTF-8-aware BSD-licensed variant (recorded with its licence) or falls back to the ASCII prompt `int> ` under
  linenoise. The result goes in the build log.
- **Banner** (the lead, 2026-12-15, two messages): the CertiRisch logo, in its simplified avatar version
  (`assets/certirisch-avatar.png`), shown at REPL start.
  - **Where it is shown:** only in the REPL, only when standard output is a terminal, never with `--no-banner`.
  - **Inline image** where the terminal supports it. Detection is from the environment only, with no terminal
    query:
    - kitty's graphics protocol (`TERM=xterm-kitty` or `KITTY_WINDOW_ID`);
    - iTerm2's inline images (`TERM_PROGRAM=iTerm.app`, also WezTerm);
    - sixel for terminals known to support it (e.g. foot, mlterm), or when `CERTIRISCH_SIXEL=1`.
    The image data is generated once from the PNG and stored as text assets in `Tool/assets/`:
    - a small PNG (about 160 px square, for about 20 text rows), base64-encoded, for kitty and iTerm2, which take
      PNG data as is;
    - a pre-rendered sixel stream for sixel terminals.
  - **Otherwise, a 24-bit-colour half-block version**, about 20 lines (`▀` with foreground and background
    colours), also generated once and stored as a text asset. It is used when `COLORTERM` is `truecolor` or
    `24bit`.
  - **Fallback:** the one line `∫ CertiRisch vX.Y` when colour isn't available (`NO_COLOR` set, `TERM=dumb`, or no
    24-bit colour), or `int CertiRisch vX.Y` under the ASCII fallback.
  - **No image library at run time.** The generator script (`scripts/make_banner.py`, Pillow, run by hand when
    the avatar changes) writes the assets, and the tool only prints stored text.
  - A test checks that the stored assets match the generator's output for the committed avatar (its sha256 is
    recorded in the assets' header).
  - **Size:** +100–200 lines in U2r (detection, the three outputs, the generator, the test).
- **Version line and coverage summary** (the lead, 2026-12-15). At REPL start (after the banner) and for
  `certirisch --version`:

  ```
  ∫ CertiRisch 3.1.0 (a1b2c3d, 2026-12-20) · Lean 4.35.0 · Mathlib v4.35.0
    Decides elementary integrability, with proofs, for:
      rational functions · exp/log expressions · rational functions of sin, cos
    Answers many integrals with one root (not yet a decision); not yet: singular curves, roots inside exp/log
    :help for commands · :about for full coverage
  ```

  - **Build stamp.** `Tool/BuildInfo.lean` holds the version, the commit, the build date and the Mathlib and
    CompPoly revisions.
    - The committed file has development values: version `<last tag>+dev`, commit and date `unstamped`. The line
      then says "development build".
    - The release scripts (UP) regenerate the file from `git describe`, `git rev-parse --short HEAD`, the UTC
      date and `lake-manifest.json` before `lake build certirisch`.
    - The Lean version is `Lean.versionString`, fixed when the file is compiled.
    - **The version number** follows the repository's release tags (`v3.0` → `3.0.0`). The lead can choose
      another scheme.
  - **One coverage manifest:** `coverage.json` at the repository root. It is the only source of the coverage
    text, so the banner, `:about` and the README cannot drift. Per class it gives:
    - an id;
    - a short name (for the summary);
    - **what the library decides** and **what the tool reaches** (separate fields);
    - `status`: `decides`, `decides-conditional`, `answers-some` or `not-yet` (with `in-progress` and its ADR);
    - one plain sentence;
    - the conditions (e.g. "for generic parameters", "under LedgerIndep");
    - the covering theorems;
    - where to read more (README section, ADR).

    **Why both fields:** the algebraic milestones decide integrability on superelliptic and smooth plane curves
    (`completeOn_M1` … `completeOn_M4`), but only for an `AlgInput`. No expression reaches them until ADR 0065's
    C7 (known debt 46 and 48). Until then the tool's algebraic answers come through the routed path (U6), whose
    answers depend on the producers. So the banner (about the tool) says "answers many", the README says what the
    library decides and what the tool reaches, and the line changes when C7 lands, in the manifest only.
  - **Renderers**, all in `Tool/Coverage.lean`, from the manifest embedded at build time:
    - the 3–4 line summary;
    - `:about` (below);
    - the README block, between `<!-- coverage:begin -->` and `<!-- coverage:end -->`, printed by
      `certirisch --coverage-markdown` and pasted into the README.
  - **Test (`Test/Adr70Coverage.lean`):**
    - the README's block equals the renderer's output on `coverage.json`;
    - the embedded manifest equals the file, so a stale build fails;
    - every theorem the manifest names exists (the U1 name check).

    Negative controls: an edited README line, and a manifest naming a forged theorem, each fail.
  - **`:about`**: the full coverage, from the manifest:
    - every class, with what the library decides and what the tool reaches;
    - what "decides" means: for every input in the class, either an antiderivative or a proof that none is
      elementary, never "don't know", each answer checked by a Lean theorem;
    - the refusals, which say what they mean;
    - the conditional cases: answers for symbolic parameters hold for generic values, special values printed
      separately (amendment 1); some parametric answers assume constants such as `log 2` and `e` algebraically
      independent (the Schanuel boundary);
    - where to read more (README sections, ADRs).

    The REPL also accepts `:version` (the version line again).
  - **Size:** +270–470 lines in U2r. It breaks down as the build stamp and its release step 60–120, the manifest
    and renderers 150–250, and the test 60–100.
- **The tutorial pointer and `:tutorial`** (the lead, 2026-12-15).
  - **Banner line** (last line of the REPL's start, after the coverage summary): `New here? Try :tutorial, or read
    <url>`. The URL is built from `coverage.json`'s `project.repository` and the release tag stamped into
    `Tool/BuildInfo.lean` at release: `<repository>/blob/<tag>/docs/tutorial.md`. It is **the tutorial at the
    release tag, not `main`**. A development build prints the path `docs/tutorial.md` instead of a URL.
  - **The tutorial's one source** is `docs/tutorial.md` (U9). It sits outside `notes/` and the root's `*.md`, so a
    change to it goes through the gate, since the tool embeds it. Each worked example is a marked block: a short
    plain explanation, the input, and the expected default output. The tutorial's first few examples are marked
    for `:tutorial`.
  - **`:tutorial`** (offline) walks through the marked examples in the REPL. For each one it prints the
    explanation and the input, runs the input live, and waits for Enter (or `:quit`) before the next. The
    examples come from the copy of `docs/tutorial.md` embedded at build time; nothing is fetched.
  - **No drift.** `Test/Adr70Tutorial.lean` checks:
    - that the embedded copy equals the file;
    - that each example's expected output equals the tool's live output (U9's pinned outputs);
    - that `:tutorial` shows exactly the marked examples, in order.

    Negative control: an edited expected output fails.
  - **Size:** +100–180 lines in U2r, with the tutorial file's markup in U9.
- **Output formats** (the lead, 2026-12-15).
  - **Default display:** Unicode (`x⁶`, `·`, `−`, `√`, `π`), with an ASCII fallback when the terminal can't show
    it (locale not UTF-8, `TERM=dumb`, or `--ascii`). `--details` keeps the exact ASCII form.
  - **REPL commands that re-print the last answer.**
    - **`:as ascii`**: parser-readable, and it round-trips. It is the **checked form**: `log(u)` where the
      display has `log|u|` (the parser has no `abs`), with one note line: "log(u) is the form the checker reads;
      on the real line it means log|u|". The test re-reads it and compares it with the run's own `Expr`. An
      answer whose display has expanded root sums (`arctan`, nested radicals) or a compact `Σ` has no
      parser-readable form. Its ASCII is printed with "(not readable back: …)".
    - **`:as sympy`**: Python/SymPy syntax. `log(Abs(u))`, `atan`, `Rational(p, q)`, `**`, `sqrt`, `E`, `I`,
      `pi`; a compact sum as `RootSum(Poly(R, a), Lambda(a, a*log(S)))`.
    - **`:as mathematica`**: `Log[Abs[u]]`, `ArcTan[…]`, `Exp[…]`, `Sqrt[…]`; a compact sum as
      `RootSum[R &, # Log[S] &]`.
    - **`:as latex`**: `\ln\lvert u\rvert`, `\arctan`, `\frac{}{}`, `\sqrt{}`, `\sum_{R(a)=0}`, with `+ C`.
    - Each export uses the user's variable name and keeps the reserved constants' meanings. The conditions line
      ("Holds for …") is repeated after it in plain text (in LaTeX as a `\text{}` remark).
  - **`:copy`**: copies the last answer, in the last chosen format (the default display otherwise), to the
    clipboard through OSC 52 (`ESC ] 52 ; c ; <base64> BEL`).
    - It is sent only when standard output is a terminal and the terminal is known to accept it (kitty, iTerm2,
      WezTerm, foot, Windows Terminal, or tmux with `set-clipboard on`, from the environment). The tool then says
      "Copied".
    - Otherwise it prints the text with "your terminal may not support copying from here; select the line
      above". No other clipboard mechanism (no `xclip`, no `pbcopy`).
  - **One-shot CLI.** `--ascii` (ASCII display) and `--format=ascii|sympy|mathematica|latex` print **only the
    antiderivative** in that format on standard output, one line with no `+ C`, for scripts. The plain
    explanation and the conditions go to standard error. A `notElementary` or a refusal prints nothing on
    standard output, exits 1, and gives its plain message on standard error. `--json` is unchanged.
  - **Tests (`Test/Adr70Formats.lean`):**
    - `:as ascii` re-reads to the run's `Expr` on every answered corpus entry;
    - pinned strings per format for the tutorial examples;
    - the OSC 52 sequence's bytes for a fixed text, and its fallback when the terminal is not known.

    Negative controls: an export with `log|u|` in `:as ascii` fails the re-read, and a wrong base64 fails.
  - **An optional cross-check, not a gate step** (`scripts/check_exports.py`, run before UT and at UP): SymPy
    parses `:as sympy` and the derivative of the result is compared numerically with the integrand. Mathematica
    and LaTeX exports are checked by their pinned strings only (no Mathematica or TeX on the gate).
  - **Size:** +500–880 lines in U2r: the four exporters 300–500, `:as`, `:copy` and the flags 100–180, the tests
    100–200.
- **Errors.** A malformed line prints the friendly error and the loop continues. No input ends the loop except
  `:quit` or end of input.
- **Startup.** One process serves every query, so the executable's startup is paid once. Measured at U2r: the
  time of `certirisch 'x'` against a loop of N queries in one process. The measurement and the per-query time
  go in this ADR's build log.

**Tests:** scripted sessions fed on standard input: each command, `!n`, a malformed line followed by a good one, the
ASCII prompt, and end of input.

**Size:** U2r is 150–300 Lean lines, plus the banner (+100–200), the version line and coverage manifest (+270–470),
the tutorial pointer and `:tutorial` (+100–180), the output formats (+500–880), plus the linenoise glue (C shim, `@[extern]` declarations, the `extern_lib`
target: +80–150). The release total becomes **≈ 5,390–9,210** Lean lines, plus 400–800 Python and the vendored
linenoise. The `extern_lib` entry is a `lakefile.toml` change, made as the lead directed (2026-12-15).

**A possible later option, not planned** (the lead, 2026-12-15): a REPL written with `prompt_toolkit` in the pip
package (syntax highlighting, richer completion, multi-line editing), talking to the binary in a `serve` mode (one
long-lived process reading requests and writing JSON answers on standard input and output). The linenoise REPL stays
as planned, and it remains the REPL of a binary installed without Python. The option would add the `serve`
protocol (small: the JSON output already exists) and a Python front end. It is to be decided after UT.

## 11. Amendment 4: packaging, stage UP (the lead, 2026-12-15)

**Stage UP**, after U9, from the estimate of 2026-12-15. The measurements are those of U1's executable on Linux
x86-64:

| | |
|---|---|
| Size, stripped | 94.5 MB |
| Inside a wheel (deflate) | 34.3 MB |
| Upper bound (an executable importing all of `Risch`) | 97.4 MB stripped, 35.1 MB in a wheel |
| Dynamic links | glibc only, ≤ GLIBC_2.17 |
| Statically linked | GMP and libuv |
| Startup | ≈ 27 ms |

PyPI's 100 MB limit applies to each wheel file (about 35 MB). The unpacked binary is near 100 MB, so it is
re-measured at each milestone.

**The wheels.**
- **Tags:** `py3-none-manylinux2014_x86_64`, `py3-none-manylinux2014_aarch64` (added by the lead, 2026-12-16;
  §11.0) and `py3-none-macosx_11_0_arm64` at launch; others later (macOS x86-64, then Windows, §11.1).
- **Contents:**
  - the stripped binary;
  - the `certirisch` Python package: a `console_scripts` launcher that `exec`s the binary and passes it the
    interpreter for the producers, and the U6 producers (`certirisch.producers`);
  - the licence notices.
- **Dependencies:** `sympy`, `mpmath`.
- `pipx install certirisch && certirisch` lands at the `∫` prompt (U2r).

**Linux x86-64: a self-hosted runner on this machine** (the lead's decision).
- **Trigger.** A release workflow (`.github/workflows/release.yml`) runs on the runner **only on a maintainer's
  release tag**: `on: push: tags: ['v*']`, guarded by `if: startsWith(github.ref, 'refs/tags/v')` and by the actor
  being a maintainer. It is **never** triggered by `pull_request`, `pull_request_target`, `workflow_run` or forks,
  and no other workflow may name the runner's label.
- **Protection.** Tag creation for `v*` is restricted by a repository ruleset to maintainers. Publishing to PyPI
  goes through an environment with a required reviewer (the lead), using trusted publishing (OIDC): no stored PyPI
  token on the machine.
- **The job on this machine.**
  - It runs as a heavy job (CLAUDE.md rule 12): it waits until the gate lock is free (`scripts/heavy_pause.sh`),
    and builds through `scripts/heavy_run.sh` and `scripts/capped.sh`.
  - The runner runs as an unprivileged account with no access to `~/sources-local`, `~/scratch` or the sessions'
    files. It works in its own directory, cleaned after each job.
- **Documentation.** `notes/release-pipeline.md` (written at UP) records this: the trigger, the protections, why
  pull requests never reach the runner, and how to remove the runner.
- **Approval.** Adding a workflow file touches what `ci.yml`'s neighbours see. It is proposed for the lead's
  sign-off with UP, as a CI-reachable change (CLAUDE.md "Definitions need human sign-off": CI scripts).

**macOS arm64 at launch: built by hand** (the lead, on a Mac or an EC2 Mac instance), reproducibly:
- **`scripts/release/build_macos.sh`.** It checks the pinned toolchain (`elan`, `lean-toolchain`), checks out the
  tag, runs `lake exe cache get` and `lake build certirisch`, then strips the binary. Stripping invalidates the
  linker's ad hoc signature, so the script re-signs it ad hoc (`codesign -s - -f`). It checks `otool -L` (system
  libraries only) and builds the wheel with the `macosx_11_0_arm64` tag. It prints each artefact's sha256.
- **`notes/release/macos-checklist.md`:** the steps, the expected outputs, and where to upload.
- **Smoke test (`scripts/release/smoke_pipx.sh`, the same on both platforms):**
  - a fresh `pipx install ./certirisch-*.whl`;
  - the tutorial's examples run, their output compared with the pinned text;
  - a scripted REPL session at the `∫` prompt.
- **Gatekeeper checks on macOS** (no prompts):
  - the installed binary has no `com.apple.quarantine` attribute (pip-extracted files are not quarantined),
    including when the wheel file itself was downloaded by a browser;
  - `codesign -v` passes (ad hoc);
  - the binary runs non-interactively to completion. A prompt would block it, which the test detects with a
    timeout.

**Licences.**
- **Bundled notices** (`THIRD_PARTY_NOTICES.txt` in the wheel; generated by a script that copies each licence
  verbatim with its sha256):
  - CertiRisch (Apache-2.0);
  - the Lean 4 runtime and Batteries (Apache-2.0);
  - Mathlib (Apache-2.0);
  - CompPoly (its licence, checked at UP);
  - GMP (LGPL-3.0, with the GPL-3.0 text it refers to);
  - libuv (MIT);
  - linenoise (BSD-2-Clause);
  - SymPy and mpmath (BSD-3-Clause).
- **The logo and avatar** (the lead, 2026-12-15): `THIRD_PARTY_NOTICES.txt` states their provenance
  (AI-generated with Google Gemini (Nano Banana), then cropped; not licensed under Apache-2.0 or CC, since purely
  AI-generated images are not copyrightable under current US law) and the usage note "The CertiRisch name and
  logo identify this project; please don't use them in ways that suggest endorsement." The REPL banner (U2r), made
  from the avatar, carries no separate notice.
- **GMP stays statically linked** (the lead). The notice states that the complete source of CertiRisch at the
  release tag and its build instructions (`lake build certirisch` with the pinned toolchain, and how to link a
  modified GMP) are public. That allows relinking with a modified GMP (LGPL-3.0 §4). The item is on the
  pre-release legal checklist (`notes/pre-release-plan.md` §3).
- **The PyPI name** is checked by the lead.

**Size of UP:**

| Item | Lines |
|---|---|
| Packaging (pyproject, launcher, producer package, notices generator) | 150–300 |
| Release workflow and `notes/release-pipeline.md` | 100–200 |
| macOS script and checklist | 100–200 |
| Smoke test | 100–200 |
| **Total** | **≈ 450–900** |

No build-time spike is needed now (Linux runs on this machine; macOS by hand).

### 11.0 Linux arm64 at launch (the lead, 2026-12-16)

A third launch wheel: **`py3-none-manylinux2014_aarch64`**. Agents increasingly run in ARM Linux containers, on
Apple Silicon and on ARM cloud machines.
- **Build:** reuse the Linux build script unchanged (Lean ships an aarch64 Linux toolchain). Build it on an
  hourly-rented ARM Linux machine (e.g. an AWS Graviton instance), or on a GitHub ARM runner if the build fits
  its limits. The x86-64 build stays on the self-hosted runner (maintainer tags only).
- **Checks:** the same as x86-64:
  - `auditwheel show` reports manylinux2014 (glibc ≤ 2.17);
  - the size is within PyPI's limit (the x86-64 wheel was 34.3 MB);
  - the pipx and `uvx`/`pipx run` smoke tests (§21): the prompt appears, an answer prints, the exit codes hold,
    and the terminal is left as it was;
  - the pseudo-terminal test (`scripts/check_repl_tty.py`) on the built binary.
- **Size:** the build script gains an architecture parameter (scripts +20–50 lines); the rented machine's time is
  a few hours per release.

### 11.1 Windows (the lead, 2026-12-16)

**Not at launch.** The launch documentation (README install section, tutorial, the package's PyPI description)
says that on Windows `certirisch` runs under WSL (Windows Subsystem for Linux), with the Linux wheel: install WSL,
then `pipx install certirisch` inside it.

**Post-launch: stage UW, a native Windows wheel.** To be estimated when it is scoped. What it needs:
- **Input:** plain line input. Windows' console has its own line editing and history (arrow keys, F7), so the
  `stty`-based editor (`Tool/LineEdit.lean`) is not used there. Detection: the platform at build time
  (`System.Platform.isWindows`), not the environment.
- **Console setup:** UTF-8 output (code page 65001, `SetConsoleOutputCP`, through a small FFI call or `chcp` at
  start), with the ASCII fallback when it cannot be set. The emoji banner only on Windows Terminal (`WT_SESSION`),
  ASCII on the legacy console; the colour blocks where virtual-terminal processing is on.
- **Paths:** the history file under `%USERPROFILE%` (`USERPROFILE`, not `HOME`), and `CERTIRISCH_HISTORY` as on
  other platforms.
- **Build:** Lean's Windows toolchain (MSVC-free; it ships its own clang), static as on Linux where possible. Built
  on a borrowed or cloud Windows machine, or on larger GitHub runners. A smoke test like macOS's, run by hand: the
  wheel installs with pipx, the prompt appears, an answer prints, and the terminal is left as it was.
- **Tests:** the pseudo-terminal test does not apply. A scripted session through a pipe, and a manual checklist on
  Windows Terminal and the legacy console.

## 12. Amendment 5: the variable of integration and symbolic constants (the lead, 2026-12-15; U1/U2)

**The rule.**
1. **A trailing `dVAR` token names the variable of integration**: `t^2 dt`, `∫ a*x^2 dx`. Only one token, last in
   the input, spelled `d` followed directly by the variable's name, is a differential. `d*x`, `d x` and a `d`
   elsewhere are not: there `d` is a symbolic constant, and "Read as" shows `d*x`. A non-trailing `dx` is an
   ordinary name.
2. **Without a differential:** the variable is `x` if `x` occurs, otherwise the single free letter if there is
   exactly one (`t^2` is in `t`). If there are several free letters and no `x`, the tool **asks which variable**
   and does not guess:
   - on the command line, it gives a plain error with a working example ("Several letters (a, t) and no dx: which
     is the variable? Add it at the end, e.g. 'a*t^2 dt'");
   - in the REPL, it asks the question and reads the answer.

   An integrand with no letter at all (`5`) is in `x`.
3. **All other letters are symbolic constants** (parameters), stated in the "Read as:" line: `Read as: a*x^2 (a
   is a constant; integrating with respect to x)`. A name is one identifier (`ab` is one constant, not `a*b`). The
   echo makes this visible.
4. **Reserved constants:** `e` (`exp(1)`; `e^u` is `exp(u)`), `i` (the imaginary unit) and `pi`/`π`. They are never
   variables or parameters, and `dpi`, `de` and `di` are refused as differentials with a plain message. The
   function names are reserved too.

**The reserved constants, explained** (the lead, 2026-12-15):
- **In context.** When an input uses `e`, `i` or `pi`, the "Read as:" line explains it there, one short clause
  each, only for those used: "(e is Euler's number, 2.718…)", "(i is the imaginary unit, i² = −1)", "(pi is
  π = 3.14159…)".
- **As the variable.** Using one as the variable of integration (`x^2 de`, `pi^2 dpi`, or `e` as the only letter
  with `e^2` and no other letter) gives a friendly message, not a parse error. For example: "e is Euler's number
  (2.718…), a constant, so it can't be the variable of integration. Use another letter, e.g. 'x^2 dx'." An input
  whose only letters are reserved is in `x` (rule 2), so `e^2` is the constant `e²` integrated in `x`.
- **Listed in `:help` and in the tutorial** (U9's syntax section), with their meanings. Not in the banner.
- **Tests** (in `Test/Adr70Variable.lean`): each constant's clause appears in "Read as" exactly when it is used,
  and the "as the variable" message for each of the three.

**Two follow-ups** (the lead, 2026-12-15; built in U1):
- **`name(…)` with `name` not a known function is refused, never read as a product.** This replaces amendment 2's
  forgiving `x(x+1)`. The message suggests the closest known function, if one is within 1 edit for names of up to
  4 letters or 2 edits for longer ones (adjacent swaps count as one edit; ties go to a prefix of the name): `sinn`
  gives `sin`, `lgo` gives `log`, `foo` gives none. It adds "If you meant multiplication, write name*(…)". A
  number or a parenthesis before `(` is still a product: `2(x+1)`, `(x+1)(x-1)`.
- **The variable hint.** When the rule chose the variable (no differential) and the input has other letters, a
  line after "Read as" says: "integrating in x; for another variable, add da at the end". The example
  differentials are the input's own other letters (at most two).

**Stages.**
- **U1:** the variable rule, the renaming (the library's `Expr` has one variable; the tool maps the chosen name to
  it and prints answers back with that name: `∫ t^2 dt = (1/3)*t^3 + C`), the reserved names, and the "ask"
  error.
- **U5:** symbolic constants, which U1 recognizes, states in "Read as" and refuses until then, with a plain message
  ("symbolic constants such as a arrive in a later version").
- **Later:** `i` and `pi` (U4's `ℚ(i)` for `i` inside trig; `pi` stays unsupported until a route takes it).

**Tests** (`Test/Adr70Variable.lean`), one per case:
- `x^2 dx`, `t^2 dt` (answer printed in `t`), `∫ a*x^2 dx` (`a` a constant);
- `a*x^2` (`x` chosen, `a` a constant);
- `t^2` (single letter `t`);
- `a*t^2` (asks; no verdict);
- `a*t^2 dt`;
- `d*x` (`d` a constant, `x` the variable);
- `d x` (not a differential);
- `x*dx + 1` (a non-trailing `dx` is a name);
- `e^t dt`, `i*x`, `pi*x` (reserved constants);
- `x^2 de` (refused differential);
- `5` (in `x`).

Negative controls: a guessed variable for `a*t^2` would make the guard fail, and a mis-scoped `d*x` read as a
differential fails its guard.

**Size:** +80–150 lines in U1/U2.

## 13. Planned test and tutorial cases

### 13.1 `∫ x⁶/((1−x³)^(2/3)·(1+x³)) dx` (the lead, 2026-12-15)

**The case.**
- **Curve:** genus 1, with `y = (1 − x³)^(1/3)`, so `y³ = 1 − x³` (`n = 3`, `deg T = 3`).
- **Integrand:** `x⁶·y/((1 − x³)(1 + x³))`.
- **Residues:** algebraic, from `108z³ = 1` (the lead's data, to be confirmed by the run when the test is built).
- **Class:** milestone 3's Kummer curves. `gcd(n, deg T) = 3`, so it is outside milestones 1–2. The library decides
  it (`completeOn_M3`) on the `AlgInput`, but no typed input reaches that run before ADR 0065's C7 (known debt 46
  and 48).

**Today (from U6, when the tool reads the routed problem).**
- **The refusal, in plain words.** The library decides this integral (on the curve y³ = 1 − x³, milestone 3), but
  typed input can't reach that part of the integrator yet; it arrives with the front end C7.
- **How the tool knows.** It does not run the milestone. `toXY` gives the single radical `y³ = 1 − x³` and the
  integrand in `x, y`. The tool forms the `AlgInput` (untrusted, used only for this message) and runs milestone
  3's computable scope check on it. If the input is in scope, the message says the library decides it;
  otherwise it falls back to the generic radical refusal.
- **Until U6**, U1's generic radical refusal stands.
- **Test:** in U6's test file:
  - the verdict is `refused`, with the milestone-3 message;
  - a negative control: an input with the same shape on a genus-0 curve does not claim milestone 3;
  - an honest control: an in-scope input whose curve fails the scope check gets the generic message.

**The target text for today's refusal** (the lead, 2026-12-15):

```
∫ x^6/((1-x^3)^(2/3)*(1+x^3)) dx
  Read as: ∫ x⁶ / ((1 − x³)^(2/3) · (1 + x³)) dx
  Not available from typed input yet. This integral involves the cube root
  of a cubic, which leads to an elliptic curve (y³ = 1 − x³), where
  integrals usually aren't elementary. CertiRisch's library decides such
  integrals (milestone 3), but the tool can't reach that part from a typed
  formula until the planned front end (C7) is built.
```

(Revised by the lead, 2026-12-15: the jargon is glossed, per §9.1's rule on technical terms.)

U6's test pins this text, with the curve and the milestone filled in from the scope check.

Decided (the lead, 2026-12-15):
- **Unicode "Read as" is approved** for the default output, as part of U2r's terminal handling. It has an ASCII
  fallback (locale or `--ascii`, as for the REPL prompt). The exact form under `--details` stays ASCII, since it
  is what the parser reads back.
- **The wording glosses the jargon** (above), under the rule added to §9.1.

**After C7** (when typed input reaches the milestone runs).
- **The answer is printed with `y` named:** "where y = (1 − x³)^(1/3)".
- **The root sum expanded** into explicit real `log` and `arctan` terms with radicals (from the roots of
  `108z³ = 1`: one real, one complex pair).
- **"Holds for x < 1, x ≠ −1".** This is the lead's "holds for x < 1" (principal branch: `1 − x³ > 0`), plus U2's
  excluded point `x = −1`, where `1 + x³ = 0`. **Confirmed by the lead (2026-12-16):** "Holds for x < 1, x ≠ −1",
  with the note that the constant C may differ on each interval (U2's `pieces` line).
- **A note on the real-cube-root reading:** the answer uses the principal cube root, which is real only where
  `1 − x³ > 0`. Reading `(1 − x³)^(1/3)` as the real cube root for `x > 1` gives a different function there, which
  this answer does not cover.
- **The same input is a tutorial example** (U9): what "decides" means, branches and real readings, and expanded
  root sums. Its pinned output changes at C7 (the tutorial's drift test catches the change).

## 14. Amendment 6: printing root sums (the lead, 2026-12-15; U3)

**The rule.**
- **When the residue polynomial's roots are expressible by radicals, and the result is not unwieldy**, the
  answer is the expanded real form:
  - `c·log|S(α, x)|` for each real root;
  - for each conjugate pair `a ± bi`: `a·log(A² + B²)` plus the arctangent terms of Rioboo's form (the chain from
    `S(a + bi, x) = A + iB`), continuous on the intervals where the integrand is defined (A6c, ADR 0069 R1).

  It is followed by one line: "these terms come from the roots of <poly>; compact form: Σ_{<poly>(a)=0}
  a·log(S(a, x))".
- **Otherwise** the compact sum is the answer, with a plain explanation (§9.1): what the sum means, and that the
  polynomial's roots cannot be written with radicals (or only unwieldily).
- **`--details` always shows the compact form** (the certificate's), and says whether the expanded form was
  checked.

**Which polynomials are expanded.**
- `R` is factored over ℚ (`factorQ`).
- **Degree 1 and 2 factors** always: rational roots, or `a ± √d` with `d < 0` giving pairs.
- **Degree 3 and 4 factors** by Cardano and Ferrari, when the printed result passes a size limit. The limit is a
  constant of the printer, tuned at U3 on the corpus's answers: a sum of at most about 8 terms, each with radicals
  nested at most twice and of at most about 60 characters.
- **Irreducible factors of degree 5 or more**, and anything over the limit, stay compact. Degree 5 or more could
  later go by radicals when the Galois group is solvable; not planned.

**What is checked.**
- The expanded form is display text derived from the certificate.
- Where the roots lie in `ℚ(i)`, `checkRioboo` (ADR 0069 R2) checks the chains, and the form is labelled checked.
- Where they lie in `ℚ(i, √d)`, R2-Q (the analytic-model session, after A6e-1) will check them.
- Everything else (the cubic and quartic cases, e.g. §13.1's `108z³ = 1`, with roots in a degree-6 field) is
  display with a numerical check: the derivative of the printed form against the integrand at seeded points. On
  failure the tool falls back to the compact form.

**The chains.** LogToAtan (Bronstein §2.8) needs `A` and `B` over the field of the roots' real and imaginary
parts:
- ℚ for rational roots;
- `ℚ(√d)` for quadratics;
- for cubics and quartics, a number field of degree up to 6–8 (`NF P` through a primitive element; F2's
  `factorNF` provides the gcds).

**U3 re-estimated:** 250–450 → **600–1,100** lines:

| Piece | Lines |
|---|---|
| Radicals for degrees 3–4 and the size limit | 150–250 |
| Real and imaginary parts and chains over `NF P` | 200–350 |
| The numerical check and its fallback | 60–120 |
| The two-line layout and tests | 80–150 |

The release total becomes **≈ 6,240–10,740** Lean lines plus 400–800 Python (with amendment 3's output formats,
2026-12-15).

### 14.1 A U3 target example (the lead, 2026-12-16)

∫ (1 − x² + x³)/(1 + x + x² + x³) dx: today the tool prints `x`, a `log|x + 1|` term and a compact sum over the two
complex roots of a quadratic (correct). The U3 target is
x − ½·log|x + 1| − ¾·log(x² + 1) + ½·arctan x + C, with the line "Proved in Lean" once U3's display rewrites are
checked. A second target (the lead, 2026-12-16): x/(x² + 2x + 5) → ½·log(x² + 2x + 5) − ½·arctan((x + 1)/2) + C. (On
`adr70-u2r` after UT-1 the tool already prints `(1/2)·log(x² + 2x + 5) − (1/2)·arctan((1/2)·(x + 1))`, a display
rewrite not yet checked; U3 makes it checked and prints the argument as `(x + 1)/2`.) A third (the lead, 2026-12-16): expand root sums whose polynomial splits into quadratics over a real quadratic field
ℚ(√d), which R2-Q (ADR 0069) now supports: ∫ 1/(x⁴ + 1) dx → (√2/8)·log((x² + √2x + 1)/(x² − √2x + 1)) +
(√2/4)·(arctan(√2x + 1) + arctan(√2x − 1)) + C. The Σ form stays only when that fails. Radicals are displayed in
conventional form: coefficients as `(√2/8)` or `1/√3`, arctangent arguments with integer coefficients over `√d`
(`1/(x³ + 1)` → `(1/√3)·arctan((2x − 1)/√3)`; done on `adr70-u2r`). All three go in U3's tests and in
the tutorial. Until U3, an answer printed in a rewritten form says "Proved in
Lean in the exact form shown by --details; the display here is an algebraic rewriting of it." (the lead's wording).

### 14.2 U3b: quartics split over a real quadratic field (built 2026-12-16)

`Tool/QuarticSplit.lean` (untrusted). A compact `Σ` over an irreducible quartic `F` is written out when:
- Ferrari's resolvent cubic of the depressed quartic has a positive rational root `m`, so that `F` splits into two
  quadratics over `ℚ(√d)`, with `d` the squarefree part of `2m`;
- each factor's roots are `p ± iq` with `p, q ∈ ℚ(√d)`.

With `S(p + iq) = A + iB`, the pair is `p·log(A² + B²) + 2q·Σ arctan Pₖ`, where the `Pₖ` are LogToAtan's chain over
`ℚ(√d)[x]` (U3a's `Rioboo.logToAtan`). `A² + B²` is positive by construction, so it takes no `|…|` and no gap
points. The display passes U3c's numerical self-check before it is shown (otherwise the compact form is shown). Its
note reads "Proved in Lean in the form shown by --details; this display rewrites it algebraically." (the lead,
2026-12-16: shortened from "…in the exact form shown by --details; the display here is an algebraic rewriting of
it.", which wrapped with an orphan word at 100 columns). It will become "Proved in Lean" when the analytic session's biquadratic certificate is added to
`Rioboo.certify`'s certifier list.

**Certified as a side effect:** a quartic `R` that factors over `ℚ` into quadratics whose roots lie in one `ℚ(√−d)`
(e.g. `x⁴ + 4`, `x⁴ + x² + 1`) is now certified by R2-Q, because the producer finds the roots factor by factor
(`rootsBy`).

**Order:** certified terms are printed as in textbooks: logarithms before arctangents, positive coefficients first.

**Results:**
- `1/(x⁴ + 1)` → `(√2/8)·log(x² + √2·x + 1) − (√2/8)·log(x² − √2·x + 1) + (√2/4)·arctan(√2·x + 1) +
  (√2/4)·arctan(√2·x − 1)`.
- `x²/(x⁴ + 1)` and `(x³ + 1)/(x⁴ + 1)` are written out the same way.
- `1/(x⁴ + 2)` stays a `Σ`: its resolvent cubic has no positive rational root.
- **For later (the lead, 2026-12-16):** the quartic factor of `1/(x⁵ + 1)` splits over `ℚ(√5)`, but its roots'
  imaginary parts need nested radicals (`√(10 ± 2√5)`), so the arctangents are not over `ℚ(√5)`. Keeping the `Σ` is
  correct for now.
- Textbook benchmark: 48 of 55 answers are now in textbook shape (45 before U3b); 49 of 49 answers re-verified.
- Tests: `Test/Adr70U3b.lean`, which includes a control: a display with one arctangent's sign flipped fails the
  self-check.
- Tutorial: the second and third targets (`x/(x² + 2x + 5)`, `1/(x⁴ + 1)`) are now tutorial examples.

**The check scripts read wrapped text:** `cli_corpus_check.unwrap` rejoins a wrapped answer and its "Holds" line.
Its controls: a wrapped sample is rejoined, and two separate notes are not.

### 14.3 U4: trigonometric input (2026-12-16; built on `adr70-u4`; the lead's decisions below)

**Input.** `sin`, `cos`, `tan`, `cot`, `sec` and `csc` of a rational multiple of `x`, combined with + − × ÷ and
integer powers. They are written over `ℚ(i)` with `sin a = (e^{ia} − e^{−ia})/(2i)` and
`cos a = (e^{ia} + e^{−ia})/2`; the others are quotients of these. The result goes to the library's trig route,
`routeTrig3` with no producers (Tool/Trig.lean). Other inputs with trig functions (`x·sin x`, `exp(sin x)`, symbolic
constants) are refused, with the scope sentence.

**Answers printed today.** The answer is printed when the route's answer is the direct one on a rational `e_t`
(`o.n = 0`, `q > 0`) whose real form holds on all of `ℝ`. That means one of:
- an accepted whole-line Rioboo certificate;
- no root sums, and the answer holds for every real `t`.

It is printed as `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`. `P/π` is read off the certified form's arctangents: each
`c·arctan(P_k)` contributes `c·oddSign(P_k)`.

**Display rewrites.**
- `c·arctan(tan(qx/2)) + c·π·⌊…⌋` is written `c·qx/2`. This is exact:
  `arctan(tan y) + π·⌊(2y + π)/(2π)⌋ = y` where `cos y ≠ 0`.
- A rational part `N(t)/(c·(1 + t²)^k)` with `deg N ≤ 2k` is written back as a combination of `cos(r·qx)` and
  `sin(r·qx)` (Tool/TrigBack.lean). The rewrite is exact, and it is checked numerically at six points before it is
  used.

**Results:**
- `1/(2 + cos x)` → `(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋` (the lead's target);
- `sin²x` → `x/2 − (1/4)·sin(2x)`;
- `cos⁴x` → `3x/8 + (1/4)·sin(2x) + (1/32)·sin(4x)`;
- `cos x` → `sin(x)`.

**Citation.** The build cites `Risch.Analytic.A6r.trig_floor`. It should cite
`Risch.Analytic.A6r.trig_floor_checked` (ADR 0069 R2Q-T, signed off 2026-12-16). That theorem composes `trig_floor`
with the accepted certificate, so its `H` is exactly the printed real form, and it states `P`'s formula. To change
after the `adr70-u3` gate. For answers with no root sums (no certificate), `trig_floor` with the rational `H` is the
reading.

**Not printed yet: integrands with real singularities** (`tan x`, `sec x`, `1/(1 + sin x)`). The route proves an
elementary antiderivative exists, and the tool says so ("not printed in this version"). The interval readings on
`main` are:
- `Risch.Analytic.A6d.trig_cross_of_hyps` (A6d-C): on any open interval, some antiderivative agrees with the real
  form off the excluded points. This is an existence form; it says nothing about the printed formula's arguments.
- `trig_pullback` (A6d-P): the pointwise identity.

Printing `H(tan(qx/2))` with "Holds on each interval between …" needs either an interval-wise checked certificate
(the analytic session's planned half-line and interval extensions) or the lead's decision to print with the
existence reading.

**Decided (the lead, 2026-12-16):**
1. Cite `trig_floor_checked` for whole-line answers, as planned.
2. Integrands with real singularities: print `H(tan(qx/2))` in the nicest real form (the same rewrites as above,
   checked), with:
   - "Holds on each interval where … (C may differ on each)";
   - the status line "An antiderivative is proved to exist on each interval; this formula is checked numerically."

   The check is U3c's numerical self-check. The status is **never** "Proved in Lean" for such a formula.
3. **It upgrades automatically:** once a certified interval version exists (the analytic session's interval and
   half-line certificates), it is added as a certifier, and these answers then show "Proved in Lean" with no other
   change. This is the same mechanism as U3a's certifier list.

**Built (`cc43e963`, 2026-12-16).**
- Whole-line answers cite `trig_floor_checked` when the certificate has root sums, and `trig_floor` when it has none.
- Interval answers, as decided:
  - `tan x` → `log(tan(x/2)² + 1) − log|tan(x/2)² − 1|`;
  - `sec²x` → `−2·tan(x/2)/(tan(x/2)² − 1)`;
  - `1/(1 + sin x)` → `−2/(tan(x/2) + 1)`;
  - `1/sin x` → `log|tan(x/2)|`.

  Each comes with the interval Holds line and the status line (`Explain.existsChecked`), `checked = false`, and main
  theorem `trig_cross_of_hyps`. The answer path counts the status line as the proof-status line, so no "Proved in
  Lean" line is appended (pinned in `Test/Adr70U4.lean`).
- **The check.** U3c's self-check evaluates the answer expression. Here the printed formula is itself a rewrite
  (back-substitution, collapse), so `Tool/DispCheck.lean` parses the **printed text** and compares its central
  difference with the integrand at U3c's sample points (relative 1e-5, at least 3 usable points). A formula that
  fails is not shown: the answer says it exists and could not be checked.
  Its controls are in `Test/Adr70U4.lean`: a wrong sign, a factor 2, an added `sin(x)/1000`, a formula defined
  nowhere, an unparseable text, and the right formula against another integrand.
- The ⌊…⌋ note appears only when the formula has a ⌊…⌋ term (it had appeared under `sin²x`).
- **Changed expectations (rule 14).** None of these flips between `integral` and `notElementary`.
  - `tan x`: `notAnswered` ("whole real line") → `integral`, interval form.
  - `1/(2 + cos x)`'s main theorem: `trig_floor` → `trig_floor_checked`.
  - `Test/Adr70U1.lean` and `Test/Adr70Variable.lean` used `cos(x)` and `sin(x)` as trig refusals. Since U4 they are
    answered (`sin(x)` → `−cos(x)`), and `x*sin(x)` now stands for the refusal.

**Open.**
- A rational part whose denominator is not a power of `1 + t²` (e.g. `1/(2 + cos x)²`) stays in `tan(qx/2)`.
- Nicer interval forms: `tan x` as `−log|cos x|`, `sec²x` as `tan x`. These would be the same back-substitution idea
  for logs and for denominators `1 − t²`. They are not built; the check would cover them unchanged.
- `Explain.trig` ("coming to the tool soon") is still the text of a fallback branch; reword it when U4 lands.
- Tutorial example.
- Rerun the corpus check and the textbook benchmark (the trig rows were "not reachable").
- `coverage.json`'s "Coming soon: trig" line, once U4 lands.

### 14.4 Plan: routing in the tool (U6, then C7), and where it slots (2026-12-16; for the lead)

**The gap** (the analytic session's note, 2026-12-16). On `main` the tool calls only `integrateExpr` (and
`Risch.Const.integrateC`). No answer goes through the routed entry points (`routeExpr4`'s `.g0`, `.g0k`, `.g0f`,
`.sq`, `.hyp`, `.g0x`, …), so their readings and the analytic session's interval certificates cannot reach users.
U4 (`adr70-u4`, not yet merged) adds one routed entry point, `routeTrig3`, with no producers.

**What U6 routes, and in what order.** Each input goes to the first path that accepts its class:
1. **Rational and exp/log input: `integrateExpr`**, as now. It decides, and U6 never sends one of its answers
   elsewhere. Conservativity guard (checklist item 11): an input `integrateExpr` answers, including through a
   producer, gets the same answer with routing on.
2. **Trig input (U4's scope): `routeTrig3`.** U6 adds the producers (`pr`, `pr2`), so routes that need them
   (§3's table: "the trig route with producers") answer instead of returning `unknown`.
3. **Radical and algebraic input** (`sqrt`, fractional powers; refused today): `routeExpr4 pr pr2`, with the producers
   run as a capped subprocess (option (a), §3).
   - Every offer goes through the signed-off checks (`checkParam`, `checkSrc`, …). A forged offer is rejected with
     no change of verdict, and a producer timeout gives the run's report, not a failure.
   - The route's internal dispatch order is the library's; the tool doesn't reorder it.
4. **Otherwise: refused**, with the class's plain sentence, as now.

**How certificates attach to answers.** This uses U3a's certifier list (`Tool/Theorems.lean`):
- Each answer kind has its readings: the main theorem plus "also", in `--details` and JSON.
  - For a routed answer, the reading for its route constructor: AC-2's germ readings (e.g. AC-2b-g0x in
    `Risch/Analytic/Coverage2b.lean`, `routeExpr4_notElementary_germ` in `Coverage.lean`).
  - The trig readings of §14.3.
- An interval certificate from the analytic session joins the list as a **certifier**. The tool runs its
  computable checker on the route's answer.
  - If the checker accepts, the answer says "Proved in Lean" on the certified domain, and cites the certificate's
    reading theorem.
  - Otherwise the answer keeps the U4 wording: "An antiderivative is proved to exist on each interval; this
    formula is checked numerically."
  - This is the automatic upgrade of §14.3, decision 3: a new certificate changes the status line and nothing else.
- What the tool needs from each certificate:
  - (i) a computable checker on the route's answer, with the witnesses computed by a producer (rule 9c);
  - (ii) a reading theorem from `checker = true` to the real statement on the stated intervals;
  - (iii) the printed real form it certifies.

  If the tool prints a different form (U4b's back-substitution, for instance), the answer says "Proved in Lean in
  the form shown by --details; this display rewrites it algebraically", and DispCheck checks the printed form.
  `Test/Adr70Theorems.lean` pins every cited name.

**C7** (ADR 0065's front end; known debts 46 and 48). Once typed algebraic input reaches the milestone runs
(`completeOn_M3`), algebraic input goes to C7's decided path first, where it decides. The routed path (U6) stays as
the fallback for what C7 doesn't cover. The order becomes: `integrateExpr`, then C7, then routed, then refused.
`coverage.json` changes the algebraic class's tool status at that point (manifest only, §13).

**Measuring the gain.** `scripts/textbook_benchmark.py` will report each run by class (rational, exp/log, trig,
radical, mixed; classified from the input's syntax) and by outcome:
- proved;
- answered, checked numerically;
- not elementary;
- refused (unsupported input);
- not shown (exists, not printed).

The trig and radical rows then show what U4, U4b, U6 and C7 each move from "refused" to "answered". This is built
in U4b, together with the trig textbook cases the lead asked for. Until then each run's report names its outcomes.

**Where it slots** (§14.4 approved by the lead, 2026-12-16, with U6 moved before U5 unless parametric answers
on `main` print without their provisos).

**Checked, 2026-12-16**, on `adr70-u4`'s build (`main` plus U4, which doesn't change parameter handling). Every
input with a symbolic constant is refused, so none prints without its conditions, and no special value is
misstated. U5a (proviso display first) is therefore not needed. The inputs:
- the lead's four, `x^n`, `e^(a*x)`, `1/(x^2+a)`, `x^n*e^x`;
- also `exp(a*x)`, `x^n*exp(x)`, `c*x`, `x^2+k`, `log(a*x)`, `sin(a*x)`.

Each gives `notAnswered` (exit code 2) with the symbolic-constant sentence ("… arrive in a later version"); the
trig one gives "Symbolic constants with trigonometric functions are not in this version".

**Order:**
1. The `adr70-u4` gate (U4), with `preflight-disk` and the gate-log progress lines.
2. **U4b**: the sin/cos back-substitution, the benchmark's trig cases and per-class outcome counts.
3. **U6**: routing.
4. **U5**: parameters, with its proviso display.
5. C7's integration, when ADR 0065 C7 lands.

### 14.5 U4b additions: the not-elementary wording and special-function notes (the lead, 2026-12-16)

**Checked against the theorems.**
- `integrateExpr_sound`'s not-elementary verdict is `¬ HasElementaryIntegralAnyConstants`. Its steps
  (`IsElementaryOver`, Bronstein Def. 5.1.3) allow **any algebraic element**, not only roots. Its constants are any
  algebraically closed field of characteristic 0 (ℂ included), and new constants are allowed.
- The interval reading (`AC1.integrateExpr_notElementary_on`) uses germs over `ℂ(z)`.
- So sin, cos, tan and their inverses (exp and log with complex constants) are elementary in both readings. The
  library proves `elementaryOn_arctan` and `elementaryOn_sqrt` as positive controls, but none for sin, cos or arcsin.

**Decided: wording.** A claim and a definition:
- "No elementary formula has this derivative: proved, not a failed search."
- "(Elementary: built from x, constants (complex too), + − × ÷, powers, roots and other algebraic functions, exp,
  log, sin, cos, tan and their inverses.)"

The trig part lands only with `Test/Adr70ElemExamples.lean`, which proves sin, cos and arcsin elementary in the germ
sense. `--details`' theorem gloss changes the same way.

**Decided: special-function note**, the name only, no formula. Each shape gets a numerical check of the underlying
formula and a wrong-formula control:
- `x^m·e^(a·xⁿ)` with n ≥ 2: the incomplete gamma function (erf or erfi when n = 2). Checked 2026-12-16 with
  mpmath: `−x·Γ(1/3, −x³)/(3·(−x³)^{1/3})` has derivative `e^{x³}` at 0.7, −1.3 and 2.1, error ≤ 1e-26; the
  sign-flipped formula fails.
- `e^(a·x)/(x + b)`: the exponential integral Ei.
- `1/log(x)`: the logarithmic integral li.
- `e^(e^x)`: Ei(e^x).

**Later**, once trig integrands can get not-elementary verdicts: `sin(x)/x` → Si, `cos(x)/x` → Ci,
`sin(x²)` and `cos(x²)` → Fresnel S and C, with the same tests.

**Built (2026-12-17, `adr70-u4b`): the wording and its basis.**
- `Test/Adr70ElemExamples.lean` (48e6a991): `elementaryOn_sin` and `elementaryOn_cos` on ℝ, `elementaryOn_tan` on
  (−π/2, π/2) (each germ lies in `ℂ(z)(e^{iz})`, one exp step), and `elementaryOn_arcsin` on (−1, 1)
  (`−i·log(iz + √(1 − z²))`: an algebraic step, then a log step; derivative `1/√(1 − z²)`, value 0 at 0). With the
  library's `AC1.elementaryOn_arctan`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `Explain.notElemShort` is the claim, and the new `Explain.elemDef` is the definition. Both not-elementary paths in
  `Tool/Run.lean` print [claim, definition, proof line]. The same definition replaces the old one in
  `Explain.notElementary`, in the coverage page's "decides" sentence (`Tool/Coverage.lean`), in the `--details`
  gloss (`Tool/Theorems.lean`) and in the tutorial's tour text.
- Changed expectations (rule 14; wording only, no verdict changes):
  - `docs/tutorial.md`'s `exp(x^2)` output: old "No formula built from x, numbers, + − × ÷, powers, roots, exp
    and log has this derivative: proved, not a failed search."; new: the claim line, then the definition line.
  - `Test/Adr70Gloss.lean`: the gloss for "elementary" was "no formula built from"; it is now "built from x".
    The claim and the definition are checked as one unit, because they are always printed together. A new
    negative control shows the claim alone is still caught.
  - `Test/Adr70U1.lean` adds pins for the order (claim, definition, proof line), the complex-constants and
    trig phrases, and the absence of the old phrase.

**Built (2026-12-17): special-function names.**
- `Tool/Special.lean` matches the integrand on `integrateExpr`'s not-elementary path. Only that path: the trig
  path has no not-elementary special shapes yet.
- One note is added after the proof line: "Its antiderivative is usually written with {name}, a named special
  function." It gives the name only.
- The shapes and their names:
  - `c·xᵐ·e^(a·xⁿ)` with m ≥ 0 and n ≥ 2: erf (n = 2, a < 0), erfi (n = 2, a > 0), otherwise the incomplete gamma
    function;
  - `c·e^(a·x+b)/(linear)`: Ei;
  - `c/log(x)`: li;
  - `e^(e^x)`: Ei, at e^x.
- `scripts/check_special_names.py` (mpmath, 40 digits; by hand, not a CI step) checks each formula's derivative
  against the integrand at three points, and a wrong formula per case (a sign flip or the neighbouring function)
  must fail. Run 2026-12-17: all 10 formulas ok, all 10 wrong formulas caught.
- `Test/Adr70U4b.lean` pins each name, the note's position, and these controls:
  - not elementary but outside the shapes, so no note: `exp(x^2)/x`, `exp(x)/(x^2+1)`, `1/log(x+1)`,
    `exp(x)*log(x)`, `exp(x)/x^2`;
  - elementary, so no note: `x*exp(x^2)`.
- Changed expectation: `docs/tutorial.md`'s `exp(x^2)` output gains the erfi line.

**Built (2026-12-17): back in sin and cos** (`Tool/TrigSinCos.lean`, untrusted). For a trig answer with no root
sums, H(t) = R(t) + Σ aᵢ·log|uᵢ(t)| with t = tan y and y = qx/2.
- **Logs.** Each polynomial is homogenized in (sin y, cos y). An even-degree piece becomes a trig polynomial in
  qx (`TrigBack.back`); an odd-degree one is squared and halved.
- **The log|cos y| and log|tan y| terms** become ½·log(1 ± cos qx), or log|sin qx| when they pair up. A lone
  log|tan y| stays.
- **The arguments** are scaled to coprime integer coefficients, and the |…| is dropped when the argument is
  always positive.
- **The rational part** is multiplied, top and bottom, by the conjugate D_h(−s, c). The denominators A·cos qx and
  k·(1 ± cos 2qx) then split into tan, sec, tan², cot, csc, cot² and tan·sec / cot·csc terms; any other
  denominator gives a quotient.
- **When it is shown.** Only if the result is no longer than the tan form and `DispCheck` accepts it; otherwise
  the tan form stays.
  - On interval answers the status is unchanged: existence proved, formula checked numerically.
  - On whole-line answers it applies only with no ⌊…⌋ term. The proved tan form moves to the new
    `provedForm` field: "proved form" under `--details`, `checked_form` in JSON. The proof line becomes
    `Explain.provedCompact` ("Proved in Lean in the form shown by --details; this display rewrites it
    algebraically.").
- **Results:**
  - the lead's targets: tan x → −log|cos x|, sec² x → tan x, 1/sin x → log|tan(x/2)| (unchanged),
    1/(1 + sin x) → tan x − sec x;
  - also: cot x → log|sin x|, csc² x → −cot x, cos x/sin² x → −csc x, sin x/cos² x → sec x,
    sin x/cos³ x → ½·tan² x;
  - whole line: sin x/(1 + cos x) → −log(1 + cos x), cos x/(2 + sin x) → log(2 + sin x);
  - unchanged: 1/(1 + cos x) stays tan(x/2) (the length rule), and 1/(2 + cos x) (arctan and ⌊…⌋).
- **Changed expectations (rule 14; display only, no verdict changes):**
  - `tan(x)`'s display and JSON text: old "log(tan(x/2)^2 + 1) - log|tan(x/2)^2 - 1|", new "−log|cos(x)|".
  - The interval holds line names tan(x/2) only when the display contains it. tan x's line is now "Holds on each
    interval where the integrand and the formula are defined (C may differ on each)."; 1/sin x keeps the
    tan(x/2) clause.
  - `docs/tutorial.md`'s tan x example.
- **Tests.** `Test/Adr70U4b.lean` pins the targets and the whole-line provenance. Its controls are near-miss
  rewrites that DispCheck must reject: the wrong sign of sec, cot for −cot, a half-angle slip, log|sin| for tan,
  a wrong coefficient, and tan² without the ½.

**Built (2026-12-17): the benchmark's trig cases and per-class counts** (§14.4's measure).
- `corpus/textbook.json` gains 16 entries:
  - T-t04–T-t17: the lead's four targets; cot x, csc² x, sec x and tan² x; sin³ x, cos² x and sin x·cos² x;
    1/(1 + cos x), sin x/(1 + cos x) and cos x/(2 + sin x);
  - T-m01 and T-m02, mixed inputs refused today: x·sin x and eˣ·sin x.
- `scripts/textbook_benchmark.py` counts each run by class (from the input's syntax; trig with x outside the
  trig functions counts as mixed) and by outcome (proved, checked numerically, not elementary, not shown,
  refused), with a classifier self-test.
- `scripts/cli_corpus_check.py` reads the interval holds lines ("on each interval where [tan(y), ]the integrand and
  the formula are defined") and skips undefined points. Its new controls: honest tan and 1/sin answers pass,
  a wrong sign fails, and an unreadable clause is refused.
- **Run 2026-12-17** (`adr70-u4b` d7b43d09 + these changes), 71 integrals:
  - textbook forms: 70 ok, 1 piecewise;
  - verdicts: 66 integral, 5 notAnswered;
  - all 66 answers re-verified;
  - 64 in textbook shape.

  | class | proved | checked numerically | not elementary | not shown | refused | total |
  |---|---|---|---|---|---|---|
  | rational | 26 | 0 | 0 | 0 | 0 | 26 |
  | exp/log | 23 | 0 | 0 | 0 | 0 | 23 |
  | trig | 9 | 8 | 0 | 0 | 0 | 17 |
  | radical | 0 | 0 | 0 | 0 | 3 | 3 |
  | mixed | 0 | 0 | 0 | 0 | 2 | 2 |

  The radical and mixed rows are what U6 (routing) and C7 should move.
- **Open:**
  - tan² x keeps its arctan(tan(x/2)) form (root sums are not rewritten; 2·arctan(tan(x/2)) = x on each interval
    would collapse it);
  - sec x keeps log|tan(x/2) + 1| − log|tan(x/2) − 1| (the sin/cos form is longer).
- **CLI corpus check, 2026-12-17** (`adr70-u4b` cd37a934; `scripts/cli_corpus_check.py --jobs 4`; 320 inputs):
  - controls all caught;
  - verdicts: 168 integral, 50 notElementary, 2 timeout, 100 notAnswered (the same counts as U4's run);
  - numerical re-verification: 161 ok, 7 skipped;
  - lints: none; inputs with failures: 0;
  - per input, no verdict changed against U4's run (309 ids compared), so no integral↔notElementary flip (rule 14).


### 14.6 U4c: tan²x and sec x in textbook form; formulas that jump (the lead, 2026-12-17)

**The lead's request.** ∫tan²x prints `tan x − x` (no `arctan(tan(x/2))` term); ∫sec x prints `log|sec x + tan x|`.
And wherever a printed trig answer keeps a `tan(x/2)`-type term, check whether the formula jumps inside an interval
where the integrand is continuous (`arctan(tan(x/2))` jumps at `x = π`): if so, print a continuous form or say where
the formula jumps. DispCheck on the printed form, the corpus check for verdict flips, then the gate.

**What jumps, in general.** A formula in `t = tan(qx/2)` can only fail to be continuous at `x₀ = (2k + 1)π/q`, where
`t → ±∞`. A rational function of `t` has the same limit on both sides (finite, or infinite where the integrand is
singular too); so does a sum `Σ cᵢ·log|pᵢ(t)|` (it behaves as `(Σ cᵢ·deg pᵢ)·log|t|`, finite only when that sum is
`0`, and then both sides agree). Only arctan terms can jump: `arctan(a·t + b)` changes by `π·sign(a)` across `x₀`.
Found on U4b's outputs (the benchmark's trig cases):
- `1/(2 + cos x)`: whole line, with the `⌊…⌋` term: continuous;
- `1/sin x → log|tan(x/2)|`, `1/(1 + cos x) → tan(x/2)`: `tan(x/2)` is undefined only where the integrand is singular;
- `sec x`'s t-form `log|tan(x/2) + 1| − log|tan(x/2) − 1|`: undefined at `x = π`, equal limits (a removable gap, not
  a jump);
- `tan²x`'s `−2·tan(x/2)/(tan(x/2)² − 1) − 2·arctan(tan(x/2))`: **jumps by 2π at x = π**, where tan²x is
  continuous. The holds line excluded the point ("each interval where tan(x/2) … is defined"), so nothing false was
  printed, but the formula was not an antiderivative across it.

**Built (2026-12-17; branch `adr70-u4c`).**
- **The exact identity** (the lead, 2026-12-17, replacing a first version that read the linear coefficient off
  numerically): when every root term is `c·arctan(t)` (read from `RootSums.expand`: its `atans` with argument `t`
  and rational coefficient, no log terms or compact sums), `arctan(tan θ) = θ − π·⌊θ/π + 1/2⌋` with `θ = qx/2`
  makes the root part `cq·θ − cq·π·⌊(qx + π)/(2π)⌋`, `cq` the sum of the coefficients. The rest (rational part and
  logs) goes through U4b's sin/cos rewrite. Two candidates: without the floor term, and with it (exactly the proved
  form's value). The first that DispCheck accepts **and** that has no jump is shown.
- **sec x:** in `TrigSinCos.rewrite`, `c·log|t + 1| − c·log|t − 1|` becomes `c·log|sec qx + tan qx|`
  (`(1 + t)/(1 − t) = sec qx + tan qx`).
- **The jump check** `DispCheck.jumps`: at `x₀ = (2k + 1)π/q`, `|k| ≤ 3`, where the integrand is finite on both
  sides and the formula's one-sided values (at `x₀ ± 10⁻⁷(1 + |x₀|)`) differ. On an interval answer that jumps, the
  tool adds the `⌊…⌋` term (`Rioboo.periodOverPi`'s period, as on the whole line) if that removes every jump and
  DispCheck accepts it; otherwise it adds the note "This formula jumps where cos(qx/2) = 0, although the integrand is
  continuous there: it is an antiderivative only between those points (C changes across each)."
- DispCheck now evaluates `⌊…⌋` (printed `floor(…)`, a `call` to the input parser).
- **Status lines unchanged:** interval answers stay "checked numerically" (`Explain.existsChecked`); a rewritten
  whole-line answer says "Proved in Lean in the form shown by --details" (U4b's `provedCompact`) only where the
  certificate covers the proved form.
- Tests: `Test/Adr70U4c.lean` (the two cases, `sec(2x)` and `tan²(2x)`, U4b's answers unchanged; the jump check on
  the old tan² display (jumps at every `k`), on sec's removable gap (none), on `1/sin x` (none: the integrand is
  singular) and on `1/(2 + cos x)` with and without the floor term; the floor variant of `tan x − x`, which DispCheck
  accepts but which jumps, is not shown; near-miss controls: `tan x + x`, `tan x − 2x`, `log|sec x − tan x|`,
  `−log|sec x + tan x|`, `sec(2x)`'s with `sec x`'s formula).

**Checks, 2026-12-17** (`adr70-u4c` 55c452fe + docs):
- textbook benchmark: 66 answered, all re-verified, 65 in textbook shape (64 before: tan²x);
- CLI corpus check: 320 inputs; verdicts 168 integral, 50 notElementary, 2 timeout, 100 notAnswered (as U4b's); 161 ok
  and 7 skipped on re-verification; 0 failures; controls all caught. Per input (309 ids), no verdict changed against
  U4b's run, so no integral↔notElementary flip.

**Changed expectations** (rule 14; no verdict changes):
- `tan(x)^2`: `−2·tan(x/2)/(tan(x/2)² − 1) − 2·arctan(tan(x/2))` → `tan(x) − x`;
- `sec(x)`: `log|tan(x/2) + 1| − log|tan(x/2) − 1|` → `log|sec(x) + tan(x)|`.


### 14.5 U6 design v1 (2026-12-18; for sign-off)

Built on §1 (signed off: option (a), Python producers emitting JSON, Lean offer readers, a capped `python -I`
subprocess) and §14.4 (approved: routing order, forged offers rejected with no verdict change, certificates as
certifiers). The facts below were gathered from the source at `77ebb951` (file and declaration names checked by grep).

**Decisions to sign off.**
1. **Entry point: `routeExpr6`**, not `routeExpr4`. §14.4 named `routeExpr4`, but §1.1, §3's theorem table and every
   reading (`routeExpr6_sound`, the `*_germ6` and `routeExpr6_notElementary_*` theorems, the interval theorems in
   `G0Cross`, `HypAlong`, `SqAlong`, `G0KAlong`) are stated on `routeExpr6`'s answer. Calling it also avoids
   `routeExpr4`'s double evaluation of `routeExpr3`.
2. **Producers at launch: `g0`, `sub`, `hyp`, `hypB`, `hypK`, `g0k`, `sq`. `prF` (G0-F) and `prG` (GC) answer `none`
   at launch**, with the tool's report in plain words, and come in a follow-up (U6b). Why: G0-F's producer runs
   929–1,199 s on 18 of its 71 entries and needs a `phis` input the problem doesn't give; GC's stage P is about
   3,100 lines of Python and GI5b needs PARI/GP and Rubi's antiderivative, which a `pipx` install doesn't have.
3. **Three passes per routed input** (all inside the child process of §27.7, under the one time limit):
   1. Lean computes the producer problems the route will ask about: `toXY e` (for `g0`, `sub`, `hyp`, `hypB`,
      `g0k`, `hypK`), `normXY`'s normalized problem (for `hyp`, `hypB`, `hypK` through `routeExpr3`), `toXYk e` (for
      `sq`), printed as JSON (the format `expcorpus xy` uses today);
   2. one `python -I` subprocess (the project's venv, or the package's bundled interpreter at UP) runs the producers
      on them, each with a time cap (a share of what is left of the limit) and a memory cap, and prints the offers
      as JSON;
   3. Lean reads the offers (`Tool/Offer.lean`) into `Producers`, `Producers2` (each answers `some offer` only for
      the problem it was produced for, compared by equality, else `none`) and runs `routeExpr6` with them. Every
      offer goes through the signed-off checks; a forged or wrong offer is rejected and the answer is the run's report.
   - Proof fields are decided at run time: `u ≠ 0` for a tower's log steps (as `ExpCorpus.build` does) and
     `Fact (¬ IsSquare d)` through `QF.fact_not_isSquare` with Mathlib's decidable `IsSquare` on `ℚ` (as `checkK` in
     `Risch/JacK/Defs.lean`). An offer whose proof field fails is dropped (`none`), never trusted.
   - `ExpCorpus`'s JSON readers are copied into `Tool/` (no `lakefile.toml` change: `Scripts.ExpCorpus` is in no
     library the tool can import).
4. **No Python, or a producer failing or timing out:** the route gets `none` for that producer, so the answer is the
   run's own report ("needs a producer…"), worded plainly; never a failure and never a different verdict.
5. **Status lines, at U6:** a routed `integral` answer cites its route's germ reading (`*_germ6`) and is **checked
   numerically** (DispCheck and the round trip on the printed real form): "An antiderivative is proved to exist near
   each point where the integrand is defined; this formula is checked numerically." A `notElementary` answer cites
   `routeExpr6_notElementary_on` and says "Proved in Lean", as U1's do.
   - **Interval certificates** (g0's A6e-2-R, Sq-E′/Sq-RE/Sq-Re, the Hyp family's `*_e_formB`/`*_e_formRe`, G0K-R⁺
     and G0K-R⁻) are theorems with hypotheses on an interval `J` (the radicands analytic and nonzero, the conditions
     real on `J`), not computable checkers. Using them needs the intervals: the radicands' real roots, which ADR 0071
     F3's `isolate`/`isolateIcc` now give. **Proposed: a follow-up, U6c, with the conditions-line switch to F3
     (§27.9)**: the answer then says "Proved in Lean on each interval …" (or G0K-R⁻'s jumps) where the hypotheses are
     established, and keeps U6's wording elsewhere.
6. **Printing per route:** the answer in the coordinate `t` written back in `x` and `y` (`y` the principal root,
   `√…` or `(…)^(p/q)`), `ℚ(√d)` constants as `√d`; the round trip and DispCheck check every printed form; a form
   that fails either is not shown ("not shown" wording).
7. **§13.1's refusal** for genus ≥ 1 typed input: the scope check is `kumIn` (`Risch/AlgC/M3/Scope.lean`, the
   computable one; `S3` is its Prop). The text is the lead's (§13.1), with the curve and milestone filled in.
8. **GI5b and G0-F's absence**, plain words (draft): "This integral needs a part of CertiRisch's library (the general
   curves' root terms) that this version of the tool doesn't run yet; it is not a statement about the integral."
9. **Trig with producers:** `routeTrig3` gets the same producers; routed trig answers (today `notShown`) print through
   the same per-route printer, in `x` after U4's back-substitution, or stay `notShown` where that printer has no form.

**Pins** (`Test/Adr70U6.lean`; the textbook benchmark's radical row, T-q01–T-q14):
- `sqrt(1-x^2)`, `1/sqrt(1-x^2)`, `1/sqrt(x^2+1)`, `x/sqrt(x^2+1)`, `x*sqrt(x+1)`, `sqrt(x)/(1+x)`, `1/(1+sqrt(x))`:
  `integral`, the printed form checked; the expected class of each (g0, sub, sq) pinned;
- an elliptic integrand (`1/sqrt(x^3+1)`): `notElementary`, "Proved in Lean";
- §13.1's example `x^6/((1-x^3)^(2/3)*(1+x^3))`: the refusal text.

**Negative controls:**
- one forged offer per producer kind (a perturbed `ParamCert`, `HypCert`, `G0KOffer`, `SqCert`): rejected by the
  signed-off check, the verdict unchanged (the run's report);
- a producer timeout and a missing interpreter: the run's report, not a failure;
- an offer for the wrong problem: never used (`none` by the equality test);
- §13.1: a genus-0 control does not claim milestone 3; a curve that fails `kumIn` gets the generic message;
- **conservativity** (checklist 11): every input `integrateExpr` answers keeps its answer (the whole CLI corpus,
  verdicts identical); a trig input answered today keeps its answer.

**Parity** (§1's): the JSON path against today's Lean-text path on the route corpora (`route_results`,
`route_hyp_results`, `route2_*`, `route_norm_results`): the same routed answers, before every U6 merge.

**Estimate.**

| Piece | Lines |
|---|---|
| problem emitters (Lean, JSON) | 100–200 |
| offer readers, incl. run-time proof fields (Lean, with `ExpCorpus`'s readers copied) | 700–1,200 |
| Python entry script and JSON emitters | 400–800 |
| orchestration (three passes, caps, the time limit's share) | 150–250 |
| printers per route, `t` → `x`, `y` | 400–700 |
| status lines, readings, §13.1, GI5b and absent-producer texts | 150–250 |
| tests, controls, parity | 400–700 |
| **Total** | **≈ 2,300–4,100** (Lean ≈ 1,900–3,300, Python 400–800) |

Above §3's 1,000–1,700 + 400–800: the printers and the three-pass orchestration were not in it. **Stop rule:** report
before going past 4,100. **Revised (§14.6, the middle way): ≈ 3,450–5,850, stop rule 5,850.**

**Signed off** (the lead, 2026-12-18): the design as written: `routeExpr6` as the entry; the producers `g0`, `sub`,
`hyp`/`hypB`/`hypK`, `g0k` and `sq` at launch; G0-F and GC to U6b; the interval certificates and F3's Sturm sequences to
U6c; the three-pass orchestration, the plain-word fallbacks, the pins, controls and parity; the estimate 2,300–4,100
with stop-and-report. **To settle before building:** the producers can't run in UW's browser build (Python); their
dependencies, size and a Lean port's estimate are reported (§14.6) for the lead's choice between Python now with a port
later, and a port now.


### 14.6 The producers and the browser: dependencies, size, a Lean port (2026-12-18; for the lead's choice)

**Why it matters.** UW's browser build (§26.4: Lasm, a Web Worker) runs Lean only: no Python, no subprocess. With
the Python producers, the radical routes work in the terminal and the notebook but not on the web page (recorded in
§26.5).

**(1) Dependencies: SymPy and mpmath, not the standard library.** Every launch producer imports SymPy; four also use
mpmath for numerical searches (counted by grep):
- polynomial arithmetic and normal forms: `Poly`, `expand`, `cancel`, `together`, `fraction`, `rem`, `quo`, `gcd`,
  `gcdex`, `invert`, `diff`, `degree`;
- factorization: `factor_list`, `factorint`; `resultant`, `roots`;
- linear systems: `solve`, `Matrix`, `DomainMatrix`;
- series at infinity (`series`) and the continued fraction of `√P` (the Pell path, `hyp_log_producer.py`);
- exact values recovered from numbers: `nsimplify`, `radsimp` (`hyp_k_producer`, `hyp_frontend`, `hyp_log_producer`);
- mpmath: `mpf`, `mpc`, `log`, `exp`, `sqrt`, `power`, `diff` (`g0q_frontend`, `g0q_sub_frontend`, `g0k_frontend`,
  `sq_frontend`: numerical cross-checks and searches, e.g. a rational point on a conic).

**(2) Size** (lines; non-blank, non-comment in parentheses):

| Producer | File | Lines |
|---|---|---|
| `g0` | `g0q_frontend.py` | 664 (555) |
| `sub` | `g0q_sub_frontend.py` | 285 (239) |
| `hyp` | `hyp_frontend.py` | 327 (257) |
| `hypB` | `hyp_log_producer.py` | 383 (327) |
| `hypK` | `hyp_k_producer.py` | 456 (376) |
| `g0k` | `g0k_frontend.py` | 627 (499) |
| `sq` | `sq_frontend.py` | 473 (386) |
| glue | `route_producers.py` | 356 (313) |
| **Total** | | **3,571 (2,952)** |

**(3) A Lean port** (untrusted producers, their offers checked by the same signed-off checkers, as today). What Lean
already has, computable: factorization over `ℚ` (`Risch/Fac/Defs.lean`), resultants (`rtResultant`), Bézout and gcds
(`bezout`, `gcdMonic`), row reduction (`Risch/Fac/RRef.lean`, `Risch/Linear/ConstantSystem.lean`), root finding over
number fields (`RiobooProduceK`). What it lacks: series of `√P` at infinity and the polynomial continued fraction (the
Pell path), and exact replacements for the numerical steps (mpmath searches, `nsimplify`, `radsimp`).

| Piece | Lean lines (untrusted) |
|---|---|
| `g0` (conic parametrization, rational point search by height) | 500–900 |
| `sub` | 250–400 |
| `hyp`, `hypB`, `hypK` (incl. series at infinity and the Pell path, the `d` search) | 1,000–1,700 |
| `g0k` | 600–900 |
| `sq` | 450–700 |
| glue (calling the producers on the route's problems, in Lean) | 150–250 |
| exact replacements for the numerical steps | 250–450 |
| parity test, Lean producers against the Python ones on the route corpora | 300–500 |
| **Total** | **≈ 3,500–5,800** |

(§1.1's per-producer figures, plus the glue, the exact replacements and the parity test.)

**U6, the two ways.**
- **Python now (U6 as signed off):** ≈ 2,300–4,100. The terminal and the notebook get the radical routes; the web page
  does not. A port later (§1's recommendation, "(a) for U6, with (b) afterwards producer by producer") replaces the
  offer readers, the Python emitters and the orchestration (≈ 1,250–2,250 of U6's lines) as each producer is ported.
- **Port now:** U6 without the Python pieces (no problem emitters, offer readers, emitters or orchestration) is
  ≈ 1,050–1,850 (printers, status lines, texts, tests), plus the port ≈ 3,500–5,800: **≈ 4,550–7,650**, about 2,250–3,550
  more than Python now. It also removes the Python dependency from the `pipx` package.
- **Risk of porting now** (as §1 recorded): the Hyp family's searches take up to 240–300 s in Python, and the numerical
  steps need exact replacements whose behaviour is unknown until built; parity is unknown until the parity test runs.
- **A middle way** (close to §1's option (a′), "also port `g0`/`sub` at release"): port `g0`, `sub` and `sq` now
  (≈ 1,450–2,250 with glue and their part of the parity test), keep the Hyp family and `g0k` in Python. The textbook
  benchmark's radical row (T-q01–T-q14: square roots of linear and quadratic polynomials, and two roots) is **expected**
  to be `g0`, `sub` and `sq` problems (from the integrands' shapes; not yet measured through the routes), so the page
  would answer the textbook radicals; the Hyp family (genus ≥ 1, `y² = P`, `deg P ≥ 3`) and conics over `ℚ(√d)`
  would stay terminal-only until ported.

**Decision (the lead, 2026-12-18): the middle way.**
- **`g0`, `sub` and `sq` are ported to Lean now**, as untrusted producers whose offers go through the same signed-off
  checks (`checkParam`/`checkSrc`, `checkParamS`/`checkSrcS`, `checkSrcQ`/`checkIndep`/`checkAllComps`/`checkRefute`).
- **The Hyp family (`hyp`, `hypB`, `hypK`) and `g0k` stay in Python for now** (§14.5's three passes, for them only),
  and are **ported later, producer by producer** (planned follow-ups: `g0k`, then `hyp`, `hypB`, `hypK`), each with
  its parity test against the Python producer.
- **Before building:** the textbook radical row (T-q01–T-q14) is run through the routes to confirm it is all `g0`,
  `sub` and `sq`; any that go elsewhere are reported first. **Result (2026-12-18): confirmed.** Each input's problem
  was computed in Lean (`toXY`, `toXYk`, through the tool's parser), the Python producers that apply were run on it, and
  a generated Lean file evaluated `routeExpr2 pr pr2 e` with their offers (the signed-off checks): all 14 `integral`,
  **13 through `g0`** (T-q01–T-q05, T-q07–T-q14) **and 1 through `sq`** (T-q06, `sqrt(x)/sqrt(1-x)`); no input needed
  `sub`, `g0k` or the Hyp family; 2.6–2.8 s each. Driver, problem printer and results:
  `notes/research/adr70/u6-rowq/`.
- **The pip package depends on SymPy and mpmath** (for the Python producers: `sympy==1.14.0`, `mpmath==1.3.0`, as
  `requirements.txt`), until the last Python producer is ported.
- **U6's estimate, revised:** §14.5's 2,300–4,100, plus the port of `g0`, `sub` and `sq` with its glue and parity
  (1,450–2,250), minus the offer readers and Python emitters those three no longer need (≈ 300–500):
  **≈ 3,450–5,850. Stop rule: report before going past 5,850.**



**Built (2026-12-18): the three ports.** `Tool/Prod/G0.lean` (`g0`, `sub`; the parametrization for `n = 1`, `n = 2`,
`n ≥ 3`, and the stored part by the library's `toT`/`toTS`) and `Tool/Prod/Sq.lean` (`sq`; components by `toMQ`, Bézout
witnesses, rational and `g0` components; `deg R_S ≥ 3` left to the Hyp family), ≈ 340 lines, each with its test and a
forged-offer control (`Test/Adr70U6G0.lean`, `Test/Adr70U6Sub.lean`, `Test/Adr70U6Sq.lean`).

**Parity** against the recorded Python-produced answers (`route_results.json`'s `g0`/`sub`, `route2_sq_results.json`;
1,191 entries, the Lean producers through `routeExpr2`; driver `~/scratch/adr70/u6/parity/drive.py`):
- **587 match** (585 at first, and R-exp-1183/1184 once `n = 1`, the `expPair` route's trivial parametrization, was added);
- **602 expected gaps, all needing the Hyp family** (Python for now): 587 `sq` refutations (`notElementary`) and 15 `sq`
  answers whose one nonzero component has degree 3 or 6 (checked);
- **2 stale records:** R-exp-1047 and R-exp-1185 are recorded `sub integral`, but the Python offer itself now gives
  `invalidTower` (the stored step `exp(−½·log(t² − 1))` is algebraic, and the tower check, added since the record, rejects
  it); the Lean producer agrees with today's library.
- **No mismatch** otherwise: no Lean offer was rejected where a Python one was accepted, or the other way round.

### 14.7 Design: porting the Hyp family and `g0k` to Lean (2026-12-18; design only, for the lead's sign-off)

Not to be built before sign-off (the lead). Same rule as §14.6's ports: **untrusted** producers whose offers go through
the same signed-off checks (`checkCurve`, `checkSrcH`, `checkInf`, `checkLin`; `checkLog`, `checkRem`; `checkLogK`;
`checkParamK`, `checkSrcK`, `checkIntegral` over `ℚ(√d)`), so a port can only fail to make an offer, never change a
verdict.

**What the Python producers do** (grep of `scripts/`):
- `hyp` (`hyp_frontend.py`, stage 2a on `y² = P`, `deg P ≥ 3`): Hermite reduction to simple poles, a linear system for
  the algebraic part (`sp.solve` on coefficient equations), and the behaviour at infinity from the series of
  `(1 + e)^(−1/2)` (`sp.series`, then `nsimplify` on the sum).
- `hypB` (`hyp_log_producer.py`, log terms): residues only at infinity ⇒ **the Pell path**: the series of `√P` at
  infinity (`sp.series(sqrt(u^d·P(1/u)))`), the polynomial continued fraction of `√P` (up to 300 steps) for a unit
  `a + b·y`; otherwise Hermite reduction to simple finite poles, `sqrt_mod` and a search for `u` (`find_u`).
- `hypK` (`hyp_k_producer.py`, log terms over `ℚ(√d)`, `d ∈ {−1, 2, 3, 5, −2}`): the same series over `K = ℚ(√d)`,
  `DomainMatrix` nullspaces over `K`, `radsimp`/`nsimplify` to bring values back into `a + b√d` form.
- `g0k` (`g0k_frontend.py`, conics with no rational point but one over `ℚ(√d)`): candidate points (infinity, small
  rational `x₀`, rational poles), `d` the squarefree part of `r(x₀)`, the parametrization over `K`, Hermite reduction
  and a rational integration over `K` (residues in `K`); mpmath only for its own numerical cross-check.

**What replaces each non-exact step, exactly:**
- **`series` + `nsimplify` (√P at infinity):** an exact truncated power-series square root over `ℚ` or `K`, by Newton's
  iteration (`S ← (S + Q/S)/2` on truncated polynomials in `u = 1/x`, doubling the precision each step). The series
  of `√(u^d·P(1/u))` has coefficients in `ℚ` when `P`'s leading coefficient is a square (the case the Pell path uses),
  else in `ℚ(√lc)`. No floating point, so `nsimplify` (which only re-recognises those exact values) disappears.
- **`radsimp`:** rationalising denominators in `a + b√d`: the library's field `QF d` does this by construction
  (its inverse is the conjugate over the norm). Every value stays in `QF d`.
- **`sp.solve`, `DomainMatrix` (linear systems):** `Risch/Linear/ConstantSystem.lean`'s elimination, generic over a
  field (over `ℚ` and over `QF d`), or a small tool-side row reduction over a `Field` with `DecidableEq` (≈ 80 lines)
  if its `Differential` requirement gets in the way.
- **mpmath (`g0k`'s cross-check):** dropped: the route's own checks (`checkParamK`, `checkIntegral` over `K`) replace
  it, and the tool's printed form is checked by DispCheck and the round trip.
- **Roots in `K`** (`g0k`'s residues, degree ≤ 2 factors): `RiobooProduceK.rootsK` for rational polynomials; a
  quadratic over `K` by a square root in `K` (a norm equation `(a + b√d)² = Δ`, solved over `ℚ`).
- **The Pell path's continued fraction:** polynomial arithmetic only (floor = the polynomial part of the series), so
  it ports as is; the 300-step cap stays, and each step's coefficient size is bounded by the time limit.

**Risks.**
- **Speed:** `hypB`/`hypK` run up to 240–300 s in Python on corpus entries (the `d` search, the Pell loop, `find_u`).
  Compiled Lean polynomial arithmetic over `ℚ` is usually faster than SymPy, but over `QF d` (CompPoly over a
  quotient field) it is unmeasured; the time limit (§27.7) bounds it either way.
- **Parity:** unknown until the parity test runs (route corpora: 73 + 74 + 45 Hyp answers, 30 + 11 + 37 on the trig
  route, 122 `g0k`). A gap is an input the Lean producer fails to answer (never a wrong one: the checks).
- **Coefficient growth** in the continued fraction and in Hermite reduction over `K`.

**Estimate** (lines, Lean, untrusted):

| Piece | Lines |
|---|---|
| exact series of `√P` at infinity over `ℚ` and `K` (Newton) | 120–200 |
| `hyp` (stage 2a: Hermite, the linear system, infinity) | 300–500 |
| `hypB` (the Pell path; the general path with `sqrt_mod`, `find_u`) | 400–650 |
| `hypK` (the `d` search, linear algebra over `K`) | 300–550 |
| `g0k` (points, `d`, the parametrization and integration over `K`, roots in `K`) | 500–800 |
| linear algebra over a field (if `ConstantSystem` does not fit) | 0–80 |
| glue and the parity test (against the Python producers on the route corpora) | 300–500 |
| **Total** | **≈ 1,900–3,300** |

(§14.6's figure for these, 2,150–3,550 with its share of the exact replacements, minus what this design finds already
in the library: the row reduction, `rootsK`, `QF d`.) **Proposed order:** `g0k` first (most answers, 122; the closest
to the `g0` port), then `hyp`, `hypB`, `hypK`, each producer merged with its parity test, the Python producer kept as
the fallback until its Lean port reaches parity. **Stop rule:** report before going past 3,300.


### 14.8 U6 build log: radical input in the tool (2026-12-18)

**Wired.** `integrateExpr`'s routable report (`rootOverLog`, `expPair`) now goes to `routeExpr6` with the Lean producers
`g0`, `sub`, `sq` (§14.6); the Hyp family, `g0k` (Python, the three passes of §14.5) and G0-F/GC (U6b) give no offer
yet. `Tool/Run.lean`, `radicalOutcome`; `Tool/Routed.lean`, the printer.
- **Printing** (§14.5, item 6): the certificate in `t` by U1's machinery (the root sums written out by
  `RootSums.expand`; a compact one is "not printed yet"), then `t ↦ Σ coordᵢ·yⁱ` with `y` the principal root (for Sq, a
  component's `y_S` is the product of the principal `√Pᵢ`, not `√R_S`, which differs in sign where a factor is
  negative). The printed form is shown only if DispCheck (the derivative against the input) and the round trip
  (§24.3) accept it, at a denser set of points than the shared one (radicals often live on short intervals: `(0, 1)`
  gave only two of the shared points, and `sqrt(x)/sqrt(1-x)` was withheld until the points were added).
- **Status** (§14.5, item 5): "An antiderivative is proved in Lean to exist near each point where the integrand is
  defined (--details for the theorem); this formula is checked numerically." Readings `g0_germ6`, `sub_germ6`,
  `sq_germ6` (`Risch.Analytic.AC2`), `routeExpr6_notElementary_on` (`Risch.Analytic.AC1`), pinned in
  `Test/Adr70Theorems.lean` (which also gains U5's `integrateE_sound` readings, missing there until now).
- **Not yet in U6:** the Hyp family and `g0k` through Python; readable displays (the raw substitution of `t` is correct
  but long: `sqrt(1-x^2)` prints as a rational function of `(√(1 − x²) − 1)/x` plus an arctangent; the per-route
  printers of §14.5's estimate); §13.1's refusal; the GI5b text; producers on the trig route.

**Results.**
- **Textbook benchmark:** the radical row from 14 refused to **14 answered, checked numerically**; all rows: 97
  `integral`, 1 `notElementary`, 2 not answered (the mixed class); 94 re-verified by the benchmark.
- **CLI corpus (320):** 216 `integral` (was 170), 52 `notElementary` (was 50), 52 not answered (was 100). Every change
  is a refusal becoming an answer (46 `integral`, 2 `notElementary`: R-log-225, R-log-524); **no
  `integral`↔`notElementary` flip**, and every input answered before keeps its verdict (conservativity).
- **One checker flake, not a tool error:** the corpus run reported R-log-575 (`log(√((x+1)/x) + 1)`) `FAIL: F′ =
  −1.96·10⁵⁷` at `x ≈ −5.026`; the printed formula's derivative there is `0.6392205878` against `f = 0.6392206288`
  (direct evaluation, and the checker's own functions), and the checker passes it in isolation, also with the full run's
  seed (256). Likely mpmath's global precision shared by the checker's threads; to look at in the checker
  (`scripts/cli_corpus_check.py`, not the trust base).
- **Rule 14:** `Test/Adr70U1.lean` pinned `sqrt(1-x^2)/x` and `sqrt(x)` as refused; both are answered now. The refusal
  pins use `1/sqrt(x^3+1)` (refused until the Hyp family's producers are wired; then `notElementary`).
- **Tests:** `Test/Adr70U6.lean` (the radical row with status and readings, a `sub` answer, a routed `notElementary`,
  the elliptic refusal, conservativity), and the producers' own tests (`Test/Adr70U6G0.lean`, `…Sub.lean`, `…Sq.lean`).

### 14.9 The lead's decisions on §14.7 and on displays (2026-12-18)

1. **§14.7 approved.** Port the Hyp family and `g0k` to Lean now, `g0k` first, estimate 1,900–3,300 lines with the
   stop rule (report before going past 3,300). Their Python path (§14.5's three passes) is **not built**. Each Lean
   producer's time is measured on its corpus against the Python producer's; if one is badly slower, report it, and the
   lead decides on a Python fallback for that producer.
2. **Displays before launch.** Routed radical answers are brought to textbook shape, as U4c did for trig. Target: all 14
   inputs of the textbook radical row in recognizable textbook form (e.g. `∫√(1−x²) dx` as `(x·√(1−x²) + arcsin x)/2`).
   **General display rules, not per-shape cases:** back-substitution to `√(…)` forms, recognition of `arcsin`/`arccos`
   (and `arsinh`/`arcosh` or their log forms), combining logs. Every rewrite passes DispCheck and the round trip; the
   rules are listed for U12 to prove later.
3. **Then** the remaining U6 items (§13.1's refusal, the GI5b text, producers on the trig route) and U6's gate.
4. **The R-log-575 checker flake** (§14.8) is fixed so it cannot fail a gate, or recorded as known debt if not fixed now.

### 14.10 Build log: the `g0k` port, textbook displays, the checker flake (2026-12-18)

**The R-log-575 flake (§14.9, item 4): fixed.** Cause confirmed: mpmath's working precision is one global per process,
and `mp.diff` raises and restores it around each derivative, so the checker's threads raced. `scripts/cli_corpus_check.py`
now runs its checks in processes (`ProcessPoolExecutor`). Reproducer `~/scratch/adr70/u6/flake/repro.py`: the same
320 numerical checks in 8 threads crashed (`ValueError` from a corrupted precision) and then ran past a 30-minute limit;
in 8 processes, **0 failures of 320**. The full CLI corpus with processes: 216/52/52, **no failures**, every verdict as
in §14.8's run.

**`g0k`, ported** (§14.7, approved §14.9): `Tool/Prod/G0K.lean`, about 210 lines; untrusted, every offer checked by
`rischG0K` inside the route. Integration over `ℚ(√d)` uses the library's generic Hermite reduction and Rothstein–Trager
resultant; the residues in `ℚ(√d)` come from the norm `R·R̄ ∈ ℚ[z]` factored by `Risch.AlgC.factorQ` (linear factors,
and quadratic ones whose discriminant is `d` times a square), each kept only if `R` vanishes there exactly. `split2`
(the radicand's split, shared with `g0`) moved into `Tool/Prod/G0.lean`.
- **Parity:** **122 of 122** `g0k` corpus answers (`corpus/route2_g0k_results.json`) routed `g0k integral` with the
  Lean producer (`~/scratch/adr70/u6/g0k/parity.json`). A first run had 14 gaps, all of one family
  (`(5 − x)/((2x + 3)ᵏ·(3x² + 2)^m)`): the pole collector skipped `y`-free factors inside an inverse that also holds `y`.
- **Timing against the Python producer** (§14.9, item 1; indicative: sequential, `nice -n 19`, not under the gate lock,
  which was kept free for the lead's gate work): the Python producer (`produce_g0k`'s body, the source already
  translated): median 0.18 s, maximum 3.14 s, total 47.7 s over the 122. The compiled tool (`certirisch`, the whole
  run including start-up and the routes before `g0k`), first version: median 0.09 s, but `(5 − x)·(3x² + 2)^(5/2)/
  (2x + 3)ᵏ` took 29 s (`k = 9`), 156 s (`k = 10`) and hit the 300 s limit (`k = 11`), against 1.9–3.1 s in Python.
  Cause: candidate fields that fail are slow in Lean (each keeps the pole's multiplicity `k` in `t`: Hermite reduction
  and the resultant over `ℚ(√d)`), and the working field, through the pole's own point, came last (as in Python, whose
  failing fields are cheap). **Fix:** the integrand's rational poles are tried first (any field that passes the checks is
  valid; the order is the producer's). After it: **median 0.09 s, maximum 0.54 s, total 11.5 s; no entry slower than the
  Python producer** beyond start-up. So no Python fallback is proposed for `g0k`.

**Textbook displays** (§14.9, item 2): `Tool/RadDisplay.lean`, about 600 lines; untrusted. Every routed answer
(G0, G0.Sub, Sq's components, G0K) is rewritten in the function field `ℚ(u)(√d, y)` and printed from there; the whole
formula is shown only if it passes DispCheck and the round trip, else the plain substitution of §14.8 is printed (and
that too only if it passes). **The textbook radical row: 14 of 14 in textbook form:**

| Input | Printed |
|---|---|
| `sqrt(1-x^2)` | `(1/2)·x·√(1 − x²) + (1/2)·arcsin(x)` |
| `1/sqrt(x^2+1)` | `log|x + √(x² + 1)|` |
| `x*sqrt(x+1)` | `(2/5)·√(x + 1)⁵ − (2/3)·√(x + 1)³` |
| `1/sqrt(1-x^2)` | `arcsin(x)` |
| `x/sqrt(x^2+1)` | `√(x² + 1)` |
| `sqrt(x)/sqrt(1-x)` | `−√x·√(1 − x) + arcsin(√x)` |
| `1/(x*sqrt(x^2-1))` | `arctan(√(x² − 1))` |
| `sqrt(x^2+1)` | `(1/2)·x·√(x² + 1) + (1/2)·log|x + √(x² + 1)|` |
| `1/sqrt(x^2-1)` | `log|x + √(x² − 1)|` |
| `x*sqrt(1-x^2)` | `−(1/3)·√(1 − x²)³` |
| `1/(x^2*sqrt(1+x^2))` | `−√(x² + 1)/x` |
| `sqrt(x)/(1+x)` | `2·√x − 2·arctan(√x)` |
| `x^2/sqrt(1-x^2)` | `−(1/2)·x·√(1 − x²) + (1/2)·arcsin(x)` |
| `1/(1+sqrt(x))` | `2·√x − 2·log(1 + √x)` |

Beyond the row: `1/sqrt(7-3*x^2)` → `(1/√3)·arcsin(3x/√21)`; `1/sqrt(3*x^2+7)` (G0K, `d = 3`) →
`(1/√3)·log|√(3x² + 7) + √3·x|`; G0K over `ℚ(i)` in real form. An integrand that is nowhere real
(`sqrt(-4*x^2-9)`) is answered by the route but not shown (DispCheck finds no point), as before.

**The display rules, for U12 to prove** (each an identity up to a constant on each interval; the module's header
states them):
- **RD1** the algebraic part in the function field: `v(t)`, `t = Σ coordᵢ·yⁱ`, evaluated in `ℚ(u)[ω, y]/(ω² − d, y² − a)`
  and printed as `A + B·y` (`+ √d·(…)` for `d > 0`). **RD1b** `B·y` as `(B·a)/y`, or, for a polynomial radicand `ℓ`
  and `B` with constant `ℓ`-adic digits, as `Σ bₖ·√ℓ^(2k+1)`, whichever is shortest (length plus 4 per term).
  **RD1c** a constant algebraic part dropped.
- **RD2** logarithms: denominators split off (`log(N/D) = log N − log D`), the common polynomial factor of `A` and `B`
  split off, constant factors and the sign dropped, a negative coefficient moved to the conjugate when the norm
  `A² − B²·a` is constant (`−c·log|A + By| = c·log|A − By| + const`); over `ℚ(√d)`, `d > 0`, the same with the
  `√d`-conjugate and norm `W₀² − d·W₁²`. Equal arguments combined.
- **RD3** arctangents: reciprocal (`arctan z = −arctan(1/z) + const`), double angle (`c·arctan z = (c/2)·arctan(2z/(1 −
  z²)) + const`), oddness; the shortest form within three steps.
- **RD4** `arctan z = arcsin L + const` when `L² = z²/(1 + z²)` is `κ·R²` in `ℚ(u)` (`L = ±√κ·R`, the sign of `z`) or a
  polynomial (`L = ±√(L²)`). **RD4b** (completing the square) `y² = (s/q)²·r`, `r = αx² + βx + γ`, `α < 0`, `Δ > 0`:
  a term whose derivative is a constant times `1/√r` is `K·arcsin((−2αx − β)/√Δ)`, `K` exact; also checked
  numerically term by term (`sameDeriv`, for the sign of `√r`).
- **RD5** `ℚ(√d)`, `d < 0`: the real part, `c·log w ↦ (c₀/2)·log|W₀² − d·W₁²| − c₁√|d|·arctan(√|d|·W₁/W₀)`.
- **RD6** denominators printed as products of powers of primitive integer polynomials (`(2x + 3)⁷`).
- `arcsin`/`arctan` odd: a leading minus of the argument goes to the coefficient.

**Later polish (the lead, 2026-12-18; not blocking U6):** an odd power of a square root prints as `√(x + 1)⁵`, which
reads ambiguously; print `(x + 1)^(5/2)` or `(x + 1)²·√(x + 1)` instead (RD1b's output form).

**A printer bug found and fixed** (`Tool/Syntax.lean`, `pr`, display only): `k·√d` printed without parentheses as a
denominator (`(−6x)/(2√21)` as `-6*x/2*sqrt(21)`, a different value). DispCheck rejected that display, so no wrong
formula was ever shown; the exact form was always right.

**Wiring and readings:** `routedProducers` gains `Prod.g0k`; `radicalOutcome` handles the G0K answer, with the reading
`rRouteG0K` (`Risch.Analytic.AC2.g0k_germ6`; "the printed formula is its real part"), pinned by
`Test/Adr70Theorems.lean` (17 names). `DispCheck.evalSrc` reads `arcsin`/`arccos`. Tests: `Test/Adr70U6G0K.lean` (corpus
inputs, the `k = 11` case, conservativity on a conic with a rational point, forged `X` and a forged certificate
`v + t` rejected; `v + 1` would not be a forgery, `v′` unchanged). All 34 `Test/Adr70*.lean` pass; `lake build` green.

### 14.11 Build log: the Hyp family ported, its readings on `routeExpr6`, wired into the tool (2026-12-18)

**Ported** (§14.7 approved; untrusted; every offer checked by the signed-off runs inside the route):
`Tool/Prod/Hyp.lean` (stage 2a, 129 lines), `Tool/Prod/HypB.lean` (292), `Tool/Prod/HypK.lean` (269). With `g0k`
(212), the port is about 900 lines against §14.7's 1,900–3,300.
- **Replacements, as designed:** one exact row reduction over `ℚ` that tracks its row operations (a solution, or the
  inconsistency vector `checkLin` reads) replaces `sp.solve` and `nullspace`; the Pell path's series of `√P` is the
  library's `sqrtSeries` with `√lc(P)` rational; Hensel lifting and inverses modulo a polynomial use the library's
  Bézout coefficients; linear algebra over `ℚ(√d)` is the same row reduction, generic over a field.
- **Not ported:** factoring over `ℚ(√d)` (Python's `places_K`). A factor of the denominator, irreducible over `ℚ`,
  whose places carry different residues gets no `hypK` offer.
- **Parity** against the recorded Python answers (`~/scratch/adr70/u6/{hyp,hypb,hypk}/parity.json`): **`hyp` 483/483**
  (410 `notElementary`, 73 `integral`), **`hypB` 76/76** (74 `integralLog`, 2 `notElementaryLog`), **`hypK` 44/45**.
  The gap, `x²/(√(x⁴ − 1)·(x⁴ + 1))`, is the unported case (`x⁴ + 1` splits over `ℚ(√2)`).
- **A porting detail fixed on the way:** `find_u`'s conditions at a place at infinity reach the exponents
  `A, A − 1, …, A − K + 1`, negative when `K > A + 1` (Python's integers); a first port used a natural number, which
  saturated at `0` and repeated the `x⁰` condition. With integers (and the series of `√P` long enough for them),
  `hypK`'s gaps fell from 5 to 1.
- **Timing (interpreted `#eval`, so an upper bound):** `hyp` median 19 ms, maximum 216 ms; `hypB` median 47 ms,
  maximum 4.3 s; `hypK` median 201 ms, maximum 6.1 s. The compiled measurement against the Python producers (240–300 s
  limits there) comes with the regression run.

**Readings** (`Risch/Analytic/HypGerm6.lean`): the routes' germ readings on `routeExpr6`, which §14.5 item 5 assumed,
did not exist for the Hyp family. They are the A7 headlines (`hyp_germ3`, `hypB_germ3`, `hypK_germ3` on the normalized
problem, `…_germ3_base` on `toXY`'s), lifted through `GCRoute.routeExpr6_base_eq` and `routeExpr5_base_base_eq`:
`hyp_germ6`, `hyp_germ6_base`, `hypB_germ6`, `hypB_germ6_base`, `hypK_germ6`, `hypK_germ6_base`. **No new
mathematics**; their conclusions are the headlines' (`HypGermReads`, …) verbatim, under the headlines' own hypothesis
`KHyps` (the input's logarithms, the square root's branch included, analytic at the point, and its conditions there).
The tool's reading text says so. Pinned by `Test/Adr70Theorems.lean` with the rest.

**Rule 14 (changed expectations):** `1/sqrt(x^3+1)`, pinned as refused in `Test/Adr70U1.lean` and `Test/Adr70U6.lean`
since §14.8, is answered `notElementary` now (stage 2a's inconsistency vector; the reading
`routeExpr6_notElementary_on`), as §14.5's pins planned. Refused → `notElementary`, not an `integral`↔`notElementary`
flip. The refusal pins use `exp(x)*sqrt(x^3+1)` instead (a radical with an exponential: no routed producer answers it).

**In the tool:** `routedProducers` is now all seven Lean producers (`g0`, `sub`, `hyp`; `g0k`, `hypB`, `hypK`, `sq`).
`radicalOutcome` prints a Hyp-family `integral` answer from its complete certificate (`fullCert`: the even part's
integral, `w·y`, and `c·(log(a + b·y) − log(a − b·y))`; over `ℚ(√d)` for `hypK`, in real form, RD5) through
`RadDisplay`, and a `notElementary` one with `routeExpr6_notElementary_on`. Examples: `x^2/sqrt(x^3+1)` →
`(2/3)·√(x³ + 1)`; `x*sqrt(2*x^4+3)` → `(1/4)·x²·√(2x⁴ + 3) + (√2/8)·log(16x⁶ + 18x² + √2·(8x⁴ + 3)·√(2x⁴ + 3))`;
`1/sqrt(x^3+1)` → not elementary. **Display fix:** `c·log u − c·log σu` over `ℚ(√d)` printed one term twice once the
`√d`-conjugate rule had applied; equal `√d`-logarithms and equal inverse-trigonometric terms (after the RD3–RD4
rewrites, by their printed argument) are now combined.

### 14.12 Build log: §14.5's items 7–9 (2026-12-18)

**Item 7, §13.1's refusal.** When the routes give no answer to a purely algebraic integrand in one radical
`yⁿ = a` (`toXY`'s problem, no `exp`/`log` beside the radical), the tool forms the curve `y'ⁿ = p·qⁿ⁻¹` (`a = p/q`,
`y' = q·y`) and runs milestone 3's computable scope check `kumIn` (ADR 0060's M3-D3d; untrusted use, for the message
only). In scope, the refusal is the lead's text (§13.1) with the root, the radicand's kind, the curve's kind (from
`kumGenus` on the normalized curve: "an elliptic curve" for genus 1, else "a curve of genus g") and the curve filled in.
`x^6/((1-x^3)^(2/3)*(1+x^3))` prints the lead's text word for word (pinned); `1/(x^5+1)^(1/3)`: "the cube root of a
quintic, which leads to a curve of genus 4 (y³ = x⁵ + 1)". Controls (pinned): the same shape on a genus-0 curve
(`x^6/((1-x)^(2/3)*(1+x))`) keeps the generic message; a genus ≥ 1 curve outside the scope (`T₁·T₂²`, class K2:
`1/((x^3+1)*(x^2+1)^2)^(1/3)`) does not claim milestone 3; a radical with an exponential never does.

**Item 8, the absent routes.** For such an integrand that is not in milestone 3's scope, when `routeExpr6`'s GC trigger
holds (`gcTrigger` on `routeExpr5`'s answer: the integral goes on to G0-F and GC, whose producers this version lacks,
U6b), the refusal says: "This integral would go on to a part of CertiRisch's library (the routes for general algebraic
curves) that this version of the tool doesn't run yet; it is not a statement about the integral." **Changed from the
design's draft** ("needs a part … (the general curves' root terms)"): the trigger shows only that the input goes on to
those routes, which may still refuse it, and `toG0F` reads the shape, not the genus, so the text claims neither.
Order: milestone 3's text, then this, then the generic refusal.

**Item 9, trig with producers.** `routeTrig3` now gets the seven Lean producers (its readings `routeTrig3_notElementary`
and `routeTrig3_integral` hold for any producers), and the trig lowering reads a fractional power of a trigonometric
expression as `exp(c·log u)` (refused before: "… is not in this tool yet"). New answers, no flip (all were
`unsupported`): `sqrt(sin(x))` and `1/sqrt(1+sin(x)^2)` are `notElementary` (elliptic); `sqrt(1+cos(x))`,
`cos(x)*sqrt(sin(x))`, `sin(x)/sqrt(1+cos(x)^2)` are proved elementary but **not printed** ("cannot print it yet"): the
per-route printers in `x` after U4's back-substitution are not built; the design allows `notShown` there (§14.5 item 9).
**Open:** printing routed trig answers (the radical display composed with `tan(qx/2)`'s back-substitution, and the
`trig_*_germ` readings).

### 14.13 U6's regression run, and what it changed in the display (2026-12-18)

**Answers the route found but the tool did not show.** On the routed corpora through the compiled tool, the routes
answered every entry (parity, §14.10–14.11), but the display showed fewer: `g0k` 95 of 122, `hyp` 72 of 73, `hypB` 70
of 74, `hypK` 35 of 44 at first. Causes and fixes:
- **No real value to print** (26 of the 27 `g0k` entries: a negative-definite quadratic radicand, `x^5*sqrt(-4*x^2-9)`):
  correct not to print; but the outcome fell through to the refusal texts ("roots need the algebraic integrator").
- **Display checks failing on correct formulas:** `sqrt(x^8+1)/x`'s `log|1 − √(x⁸+1)|` loses all precision near `0`
  in the numerical check; `x^11/sqrt(-x^3-1)` is real only for `x < −1`, where only two sample points stayed under the
  check's size cap.
- **Two displays that did not finish within 300 s** (`hypK`, `ℚ(i)` and `ℚ(√3)`).

**Changes (each passing every `Test/Adr70*.lean`; displays still checked by DispCheck and the round trip):**
- **Honest outcomes.** When `routeExpr6` answers `integral` (`verdict = some true`) and no printed form passes the
  checks, the tool says "This integral has an elementary antiderivative (proved in Lean), but this version cannot print
  it yet." (`Explain.routedNotShown`), or, when the integrand has no real value at any sample point, that there is no
  real formula to print (`Explain.routedNotReal`), citing `routeExpr6_sound` (reading `rRoute6`, pinned). These come
  before §13.1's milestone-3 text and §14.5 item 8's text, which would otherwise wrongly suggest the input is out of
  reach.
- **RD2, the canonical conjugate** (generalizes RD2's constant-norm flip): with the norm `N = A² − B²·a`,
  `log|A + By| = log|N| − log|A − By|`, so every argument is written with the leading coefficients of `A` and `B` of
  the same sign, and `log|N|` is split off. `sqrt(x^8+1)/x` now prints
  `(1/4)·√(x⁸ + 1) − (1/4)·log(1 + √(x⁸ + 1)) + log|x|`; `1/(x*sqrt(x^4+1))` prints `log|x| − (1/2)·log(1 + √(x⁴ + 1))`.
  **RD2b:** a rational log argument of degree ≤ 12 is factored over `ℚ` (`log|x|`, not `(1/8)·log|x⁸|`).
- **More sample points** for routed checks in `1 < |x| < 2`.
- **RD3's search bounded** (`bestTrig`: candidates of degree above about twice the original's are not expanded; the
  arcsine tests only up to degree 16): `(1 - x)/((x + 2)*sqrt(x^3 - 1))` went from over 300 s to 2 s, printing
  `−(1/3)·arcsin((x³ − 12x² − 6x − 10)/(x + 2)³)`. RD6 factors denominators only up to degree 12.
- **A size budget for the display step** (the lead, 2026-12-18): above degree 20 in any piece the rewriting is not
  attempted and the honest outcome is given. `(3*x^2 + 2)*sqrt(x^4 + 5*x^2 + 3)/x^7` (`hypK`, `ℚ(√3)`, arguments of
  degree 24–26): from over 300 s to 4.8 s, "proved, not printed". The slow step was not localized within the time box:
  known debt `2026-12-18-raddisplay-budget`.
- **Test changes (rule 14):** `Test/Adr70U6.lean`'s genus-0 control `x^6/((1-x)^(2/3)*(1+x))` moved from the generic
  refusal to `Explain.routedNotShown` (the route proves it; a cube root has no textbook display yet); its purpose,
  never claiming milestone 3, holds. New pins: `Explain.routedNotReal` with `rRoute6`, and RD2's display of
  `1/(x*sqrt(x^4+1))`.

**Results on the final binary** (compiled `certirisch`, `--time-limit 300`; times are indicative, not lock-held):
- **Textbook benchmark:** 97 `integral`, 1 `notElementary`, 2 not answered (the mixed class); 94 answers in textbook
  shape; the radical row 14 of 14 (§14.10).
- **CLI corpus (320):** 218 `integral`, 52 `notElementary`, 50 not answered; **0 inputs with failures**; against U6's
  first run (§14.8) the only changes are two refusals now answered (R-exp-1096, R-exp-1223); **no
  `integral`↔`notElementary` flip**.
- **Routed corpora through the tool, and time against the Python producers** (§14.9 item 1):

| producer | entries | shown | proved, not printed | Lean max | Python max |
|---|---|---|---|---|---|
| `g0k` | 122 | 95 | 27 (26 with no real value) | 0.56 s | 3.14 s |
| `hyp` | 483 | 482 (410 `notElementary`) | 1 | 0.13 s | 0.52 s |
| `hypB` | 76 | 75 (2 `notElementary`) | 1 | 2.62 s | 1.12 s |
| `hypK` | 45 | 37 | 8 (incl. the budget's) | 5.05 s | 5.24 s |

  No producer is badly slower than its Python version, so no Python fallback is proposed. ("Shown" counts the printed
  answers and the `notElementary` ones; the Lean times include the whole tool run.)

## 15. Amendment 7: inverse trigonometric functions and `abs` as input, stage U11 (the lead, 2026-12-15)

**A later stage, U11** (after the release unless the lead moves it). The parser reads `arctan`, `arcsin` and
`arccos` (also `atan`, `asin`, `acos`), and `abs` / `|…|` where meaningful. Each is translated to complex
logarithms and radicals with explicit branch care, so that answers containing them round-trip and inputs like
`∫ arctan(x) dx` work.

**The translations** (each checked against the principal real value on its stated domain, by a numerical test and,
where the library has one, a proved identity):

| Input | Translation | Holds |
|---|---|---|
| `arctan(u)` | `(1/(2i))·log((1 + iu)/(1 − iu))` | every real `u` |
| `arcsin(u)` | `−i·log(iu + √(1 − u²))` | `−1 ≤ u ≤ 1` (the obligation `1 − u² > 0` for the open interval) |
| `arccos(u)` | `−i·log(u + i·√(1 − u²))` | the same domain |
| `abs(u)`, `|u|` | `√(u²)` (principal) | every real `u`, with `u ≠ 0` where a log or inverse needs it |

- `log|u|` is read as `(1/2)·log(u²)`.
- `abs` elsewhere is read only where the result stays in the integrator's classes. Otherwise it is refused with
  the reason (e.g. `∫ |x| dx` needs a piecewise answer, which the integrator does not give).

**What it needs.** Constants in `ℚ(i)`: the trig route's `ExprK QI` (U4) or `integrateK`. The answers are printed
back in real form (`arctan`, `log|…|`). The closure check re-reads them through the same translation. Each input
states its translation and domain in "Read as", with a short plain gloss (§9.1).

**Until U11:** the friendly refusal (built in U1). `arctan`, `arcsin`, `arccos`, `atan`, `asin`, `acos` and `abs`
are recognized names, never read as products or as unknown functions. The message says they are not supported as
input yet and that answers may still contain them. `|…|` gets the same message from the lexer.

**Size:** 300–600 lines (the translations, the domains and obligations, the printer's read-back, tests with branch
controls at `u = ±1` and across `u = 0` for `arctan`).

## 16. Launch-critical and post-launch (the lead's suggestion, 2026-12-15; for confirmation)

Sizes are Lean lines unless marked, from the estimates above. **Built so far** (U1, U2, amendment 2's parser and
output levels, amendment 5, the gloss test; branch `adr70-u1`, not yet merged): 1,213 lines in `Tool/` and 470 in
`Test/Adr70*.lean`, 1,683 in all, against an estimate of 1,590–2,420 for those items.

| Item | Tag | Size |
|---|---|---|
| U1 (core on `integrateExpr`) | launch | 1,150–1,600 (built) |
| U2 (conditions, readings) | launch | 150–250 (built) |
| Amendment 2: forgiving parser, two output levels, §9.1 explanations | launch | 210–420 (built) |
| Amendment 5: variable of integration, reserved constants, `name(…)` refusal | launch | 80–150 (built) |
| U3: root sums, expanded real form (amendment 6) | launch | 600–1,100 |
| U4: trig, continuous form | launch | 350–550 |
| U5: parameters, with provisos (amendment 1) | launch | 780–1,260 |
| U6: routed algebraic answers, option (a), with parity test and §13.1's refusal | launch | 1,200–2,000 (+ Python 400–800) |
| U7: definite integrals | launch | 300–500 |
| U8: `#integrate` | launch | 100–180 |
| U9: tutorial and README section | launch | docs |
| UT: usability tests (after U2, after U4–U5, before release) | launch | sessions |
| U2r basic REPL: prompt `∫ `, loop, `:help`, `:about`, `:details`, `:json`, `:quit`, `:history`, `!n` | launch | 150–300 |
| linenoise: arrow-key history, persisted to `~/.certirisch_history` | launch | 50–120 |
| Banner: logo, version line, coverage summary, tutorial line (`coverage.json`, build stamp) | launch | 370–670 |
| `:tutorial` (offline walk-through) | launch (confirmed by the lead, 2026-12-15) | 100–180 |
| Unicode display with ASCII fallback, `--ascii`, `:as ascii` | launch | 170–330 |
| `--json` | launch | (built) |
| UP: wheels and pipx (Linux runner, macOS by hand, notices) | launch (confirmed by the lead, 2026-12-15: launch means `pipx install certirisch` lands at the `∫` prompt) | 450–900 (scripts, YAML, Python) |
| `:as sympy`, `:as mathematica`, `:as latex`, `--format=…` | post-launch | 250–420 |
| `:copy` (OSC 52) | post-launch | 80–130 |
| UW: native Windows wheel (§11.1); at launch WSL with the Linux wheel, documented | post-launch | to be estimated |
| Tab completion | post-launch | 30–60 |
| U10 minimal SymPy bridge: `certirisch.integrate(expr, var)` (§18) | launch (the lead, 2026-12-16) | Python 250–450, Lean 40–80 |
| UL: LaTeX reader (§23; step 1, detection with the plain equivalent, done) | launch (the lead, 2026-12-16) | Lean 250–450 |
| UA: agent interface: one-liners, `--help` manual, stable versioned `--json`, Python API, `AGENTS.md`/`llms.txt`, agent usability test (§21) | launch (the lead, 2026-12-16) | Lean 140–270 + docs |
| MCP server | post-launch, only if demanded (§21) | unsized |
| WebAssembly spike (time-boxed 1–2 days); a JupyterLite/Pyodide demo only if it works (§22) | post-launch | time box |
| U10 later: inside SymPy's `integrate()`, and certifying SymPy's `NonElementaryIntegral` results (§18) | post-launch | Python 150–300 |
| U11: inverse trig and `abs` as input | post-launch | 300–600 |
| The waiting animation (§16.1) | tabled, post-launch | unsized |
| The prompt_toolkit REPL over a `serve` mode | post-launch option, not planned | not sized |
| R2-Q (`checkRioboo` for roots in `ℚ(i, √d)`) | not this ADR's: the analytic-model session (U4 prints display-labelled forms until then) | — |

**The launch-critical total:**

| | Lean lines | of which built | still to build |
|---|---|---|---|
| Launch total (with `:tutorial`) | **≈ 5,760–9,610** | 1,683 | ≈ 4,100–7,900 |
| Launch total with U10's minimal bridge (the lead, 2026-12-16) | **≈ 5,800–9,690** | ≈ 3,060 (U1, U2, U2r) | ≈ 2,800–6,700 |

On top of the Lean lines, launch also needs 400–800 lines of Python for the producers, 250–450 for U10's minimal
bridge (§18), UP's 450–900 lines
(scripts, YAML, Python), the tutorial, and the UT sessions. **Confirmed by the lead (2026-12-15):** `:tutorial`
and UP are launch-critical. Launch means `pipx install certirisch` lands at the `∫` prompt. **Post-launch total:**
≈ 660–1,210 Lean lines plus Python 150–300 (U10's later part), plus the waiting animation and the prompt_toolkit option, unsized.

### 16.1 The waiting animation (tabled, post-launch, unsized; the lead, 2026-12-15)

**When it appears.**
- Only when a computation takes longer than about 0.5 s, and only when standard error is a terminal.
- It is drawn on standard error, so standard output stays clean for `--format` and pipes.
- Never with `--json`. Off with `--no-anim`.
- It is erased when the answer arrives. The answer is printed as if it had never been there.

**What it shows.**
- **A stage line with the elapsed time**, e.g. `computing places… 12 s`. The stage names are plain, glossed where
  technical (§9.1), and come from the run's own phases (building the tower, Hermite reduction, the log part,
  places, the producers' subprocess).
- **A small playful animation beside it**, one of:
  - Riemann-sum bars under a curve, refining, captioned as a joke (e.g. "not how we do it");
  - the logo's animals stacking beside `∫`.

  It is ASCII under the ASCII fallback (§9, U2r), and does nothing on a terminal without cursor control.

**What it needs.**
- The run's stage names. The library's runs are pure functions, so the tool would time them from outside, through
  its own dispatch steps, or run them on a worker thread and report the stage the dispatcher is in.
- The frame timing and the erase sequence.

To be sized when it is taken up.

## 17. U2r build log (2026-12-16; branch `adr70-u2r`)

**Built (the launch items of §16):** the basic REPL, line editing with a persisted history, the banner with the
version line, coverage summary and tutorial line, `:tutorial`, the Unicode display with its ASCII fallback,
`--ascii` and `:as ascii`. Also built, because each was a few lines: Tab completion (post-launch in §16) and
`--format=ascii` (the one-shot form of `:as ascii`). `:as sympy|mathematica|latex` and the other `--format` values
say they come in a later version. Commits `bc0c120a` (code) and `f63fb44f` (tests).

**The lead's decision (2026-12-16): a Lean line editor instead of linenoise.** linenoise could not be built.
- The repository's `lakefile.toml` has no `extern_lib`. The TOML route is to pass the C file to the final link
  (an `input_file` in `moreLinkObjs`). There, Lean's bundled clang runs with the toolchain as its sysroot and finds
  no libc headers (`termios.h`, `stddef.h`). The CI image (`scripts/ci_local/Containerfile`, ubuntu 24.04
  without `libc6-dev`) has none either.
- The options put to the lead: a Lean editor; linenoise plus `libc6-dev` in the CI image (a trust-base change) and
  host include paths in `moreLinkArgs`; or no editor for now. The lead chose the Lean editor.
- `Tool/LineEdit.lean` (214 lines) puts the terminal in raw mode with `stty` only while a line is read, and
  restores it before the line runs, so Ctrl-C still interrupts a long computation. Keys: arrows, Home/End,
  Ctrl-A/E/B/F/K/U/W/L/P/N/D/C, Backspace, Delete, Tab; long lines scroll horizontally.
- **Consequences:** no C, no FFI, and no third-party licence. §10's linenoise bullets and §11's notice list lose
  linenoise. Nothing about linenoise had reached the README or `THIRD_PARTY_NOTICES`. `rlwrap` is no longer
  needed.

**Unicode prompt check** (§10). The editor computes columns itself, one per character, so the prompt `∫ ` counts
as two columns whatever its bytes. It was checked in tmux at 60 columns:
- the cursor was at column 45 for position 43 of a 53-character line;
- at the end of a 93-character line, scrolled, it was at column 59;
- after Home it was at column 2;
- after typing `é√x` and pressing ← it was at column 4;
- recalling `x*exp(x)` with ↑, editing it at both ends and pressing Enter ran `x*x*exp(x)`;
- Ctrl-C abandoned the line, and Ctrl-D on an empty line left the loop.

Limitation: wide (CJK) and combining characters are counted as one column.

**The persisted history.** `--history-file`, else `CERTIRISCH_HISTORY`, else `~/.certirisch_history`, and off
with `--no-history`. It is used only when standard input is a terminal. It is created with mode 0600, checked as
`-rw-------` in the tmux run. It keeps the last 1,000 lines typed, commands included, and never outputs.
`:history` lists only the session's integrands, which `!n` runs again.

**Where the start text appears.** The banner picture, the version line, the coverage summary and the tutorial line
appear only when standard output is a terminal. Scripted sessions (standard input or output not a terminal) get
the answers only, with no prompt.

**The one-line banner.** Where no picture is shown, the version line (`∫ CertiRisch 2.0.0+dev … · Lean … ·
Mathlib …`) is the one-line banner. A separate `∫ CertiRisch vX.Y` line above it would repeat it. Image
protocols are off inside tmux, which does not pass them through by default; the half-block picture is used there
with 24-bit colour.

**Embedded files are Lake inputs.** Lake does not track files read by `include_str`. With a control (the same
project without `needs`), a changed file left the old text in the executable. `lakefile.toml` therefore lists
`coverage.json`, `docs/tutorial.md` and the three banner assets as `input_file` targets in `CertiRischTool`'s
`needs`. This is a tool-only lakefile change, under the lead's approval of 2026-12-15. The tests' "embedded copy
equals the file" checks remain the backstop.

**`coverage.json` today.**
- The tool decides rational functions and exp/log expressions.
- Trig (U4), symbolic constants (U5) and the algebraic curves (U6) are listed as "coming to this tool".
- Singular curves and roots inside exp/log are "not yet".

The algebraic class's tool status changes to `answers-some` at U6. The plain sentences and notes are glossed
(§9.1): `:about` and `:help` are in the gloss test. The banner's line "Decides elementary integrability, with
proofs, for:" is the lead's text of 2026-12-15 and is left out of the gloss test; `:about` glosses "decides" and
"elementary".

**The tutorial.** `docs/tutorial.md` has four examples, all in the tour: `x*exp(x)`, `1/(x^2 - 1)`,
`exp(x^2)` and `t^2 dt`. U9 extends it.

**Changed test expectations** (rule 14; no verdict changes). Pins moved to the Unicode display:
- `Test/Adr70U1.lean`: `= (x - 1)*exp(x) + C` → `= (x − 1)·exp(x) + C`;
- `Test/Adr70U2.lean`: `Holds for x ≠ -1, 1.` → `Holds for x ≠ −1, 1.`;
- `Test/Adr70Variable.lean`: `∫ t^2 dt = (1/3)*t^3 + C` → `∫ t² dt = (1/3)t³ + C`, and `pi is π = 3.14159` →
  `pi is the number π = 3.14159` (reworded, so the ASCII fallback no longer reads "pi is pi").

**Tests** (all pass, as light jobs): `Test/Adr70Display.lean`, `Test/Adr70Repl.lean`, `Test/Adr70Coverage.lean`,
`Test/Adr70CoverageNames.lean`, `Test/Adr70Tutorial.lean`, `Test/Adr70Banner.lean`, and the six U1/U2 files.
Each new file has negative controls (its header lists them). `Test/Adr70CoverageNames.lean` imports the modules of
the cited theorems (the algebraic milestones included) and peaks at 5.39 GB, under `run_tests.py`'s 6,144 MB cap.
The others peak at 0.8–3.6 GB.

**Sizes.** The U2r launch items were estimated at 840–1,600 Lean lines (§16). Built: 1,000 lines in the new
`Tool/` modules plus about 40 in `Run.lean` and `Explain.lean`, and 339 lines of tests, about 1,380 in all; plus
`scripts/make_banner.py`, 135 lines of Python.

**Startup:** see below (measured under the gate lock).

**The lead's decisions (2026-12-16):** UT runs now from this branch (a fresh session given only the tutorial and
the tool); its fixes fold into U2r, which then gates alone or with M-B, whichever is ready first. §13.1's
"x ≠ −1" is confirmed.

## 18. Amendment 8: a minimal SymPy bridge at launch (the lead, 2026-12-16)

U10 is split. Its **minimal part moves to launch**, in the same pip package as the binary (UP). The rest stays
post-launch.

**At launch: `certirisch.integrate(expr, var)`**, a Python function. It returns an object with:
- **the answer as a SymPy expression**, or `None` when there is none;
- **the verdict**: `integral`, `notElementary`, or not answered with its reason;
- **the conditions**: the "Holds for" sentence, and the conditions as data;
- **the readings**: the theorems and their claims, as in the JSON.

How it works:
- **Exact, node-by-node translation both ways, with no simplification.**
  - SymPy to the tool: `Add`, `Mul`, `Pow`, `exp`, `log`, `Rational`/`Integer`, `Symbol` and the hyperbolic
    functions map one node to one node into the tool's syntax. Any other node is refused by name, before the
    binary runs.
  - The tool to SymPy: the binary's JSON gains an expression tree for the parsed input and for the answer
    (Lean 40–80 lines). Python builds the SymPy nodes from the tree with `evaluate=False`. No strings are parsed
    and nothing is simplified.
- **The echo.** The parsed input comes back as a SymPy expression next to the answer, so the caller sees what
  was integrated.
- **The numerical check, with refusal on disagreement.** At seeded real points where the conditions hold:
  - the echoed input must agree with the caller's `expr`;
  - the derivative of the returned SymPy answer (SymPy's `diff`, evaluated numerically, not simplified) must
    agree with `expr`.

  Both use relative 1e-12 with an absolute floor. On any disagreement the function refuses: no answer, and a
  reason naming the failed check. This guards the translation, not the mathematics, which the Lean theorems
  cover.
- **Tests:**
  - round trips on the tutorial's examples and on the corpus;
  - negative controls: a deliberately mistranslated node (`sqrt(x**2)` read as `x`) and a corrupted answer
    tree, each refused by the numerical check;
  - an evaluated SymPy input is accepted only through its tree, never through `str()`.
- **Size:** Python 250–450 lines (translation 120–200, the API and result object 60–100, the numerical check
  50–80, plus tests), and Lean 40–80 (the JSON trees).

**Post-launch:**
- integration with SymPy's own `integrate()`, e.g. as an optional backend or a cross-check;
- certifying SymPy's `NonElementaryIntegral` results: when SymPy's risch module says "not elementary", run the
  tool and attach the Lean-checked verdict, or report disagreement.

Python 150–300 lines, to be sized when taken up.


### 18.1 Post-launch, after the minimal bridge: `certirisch.certify` and a SymPy cross-check run (the lead, 2026-12-16; scoping only)

**`certirisch.certify(sympy_result)`.** It takes the result of SymPy's `integrate(f, x)` (and `f`, `x`, read from
it or passed alongside), and returns one of `confirmed`, `disagrees` (with evidence) or `outside` (not in
CertiRisch's classes: nothing is claimed).
- **A `NonElementaryIntegral`** (SymPy's risch module says "not elementary"): `f` goes through the minimal
  bridge's translation, and the tool runs.
  - `notElementary` → `confirmed`, with the theorem and its claim ("proved not elementary");
  - `integral` → `disagrees`, with the evidence: CertiRisch's antiderivative, the re-check of `F′ = f`, and a
    numerical check of the derivative at seeded points;
  - `notAnswered` → `outside`, with the reason.
- **An antiderivative `F`** within CertiRisch's classes (`F` and `f` both translate exactly into the tool's
  syntax): **check `F′ = f` exactly**, by the library's closure check (`Risch.Const.integrateC f F x₀`, the same
  as the tool's re-check of its own answers: a symbolic identity in the tower plus a witness point for the
  conditions).
  - accepted → `confirmed` (with where it holds: the conditions of `F` and `f`);
  - refused → `disagrees` only if a numerical check of `F′ − f` at seeded points also fails (the evidence: the
    points and values); otherwise `outside` ("could not be checked exactly"), since `integrateC`'s refusal is
    not a disproof.
  - Also run the tool on `f` itself. When CertiRisch says `notElementary` and SymPy returned an `F`, that is a
    disagreement whatever the check says, reported with both sides.
- **Evidence** is always machine-readable: the inputs as translated, the tool's JSON, and the numerical points.
  Nothing is simplified on either side.
- Needs: the minimal bridge's translation in both directions, and a JSON mode of the closure check on a
  user-supplied `F` (a `--check-antiderivative F` flag on the binary, Lean 40–80 lines). Python 150–250 lines.
- Negative controls: a deliberately wrong `F` (off by a term) is reported `disagrees`; a `NonElementaryIntegral`
  wrapped around an elementary integrand (constructed by hand) is reported `disagrees`; an input outside the
  classes (trig mixed with exp) is `outside`, never `confirmed`.

**A SymPy cross-check run on the corpus**, like the FriCAS comparison
(`notes/findings/2026-12-fricas-algebraic-crosscheck.md`). An untrusted side check, documentation only.
- **Corpora:** the exp/log corpus (`corpus/EXPLOG_EXPR.md`'s entries), the rational and constant corpora, and the
  SymPy test integrands already in `corpus/` (3-clause BSD, cited). Later, when the tool reaches them: trig (U4)
  and the algebraic suite.
- **Per entry:** SymPy's `integrate` (pinned version, `risch=True` and the default, each under a time limit),
  classified as an elementary closed form, a `NonElementaryIntegral`, an unevaluated `Integral`, or a timeout or
  error; then `certify` on the result.
- **Measured:** agreement on elementary versus non-elementary where both answer; how often SymPy gives up where
  CertiRisch decides; and, for SymPy's closed forms, how many pass the exact `F′ = f` check.
- **Candidate SymPy bugs:** every `disagrees`, with its evidence, goes in the findings note's table. A candidate
  is reported upstream only after a hand check (the lead decides what is filed; the earlier SymPy report draft
  is the lead's).
- **Runs** as a correctness run (no gate lock, `heavy_run.sh`, nice 19, at most 8 jobs, time limits), and its
  output is a findings note plus a TSV, as for FriCAS.
- **Size:** Python 200–350 lines (runner, classification, table), on top of `certify`; the run itself a few hours
  of machine time.

Order: after the minimal bridge (§18) and with or after `certify`, since the run uses it. Not scheduled; to be
sized and signed off when taken up.

## 19. Exit codes (the lead, 2026-12-16)

The same in every mode (default text, `--json`, `--format=…`), and documented in `--help`:
- **0** an antiderivative;
- **1** proved not elementary. This is a definite result, not a failure; `--help` says so for `set -e` users
  (`certirisch EXPR || [ $? -eq 1 ]`);
- **2** not answered: input not read or not supported, a case the run does not answer, or an answer the chosen
  `--format` cannot express (e.g. arctan under `--format=ascii`);
- **64** a usage error (an unknown option, several integrands, an unknown `--format`).

This replaces the earlier scheme: 0 for both verdicts, 2 for refusals, and under `--format=ascii`, 1 for anything
but an answer. It comes from UT-2 item 3 and the Sonnet read's B4
(`notes/findings/2026-12-16-ut2-usability.md`). The corpus harness checks it.


## 20. Display benchmarks and reads (the lead, 2026-12-16)

- **The corpus harness** (`scripts/cli_corpus_check.py`) is rerun after every U-stage. It re-verifies every
  displayed antiderivative numerically inside its "Holds" domain and lints the output
  (`notes/findings/2026-12-16-cli-corpus-check.md`).
- **The textbook benchmark** (`scripts/textbook_benchmark.py`, data `corpus/textbook.json`): 55 classic
  integrals with their conventional textbook forms.
  - Each textbook form is itself checked numerically first.
  - The report gives the tool's display beside the textbook form, with shape flags: `sigma`, `radical`,
    `nested`, `exp-form`, `long`, `not reachable`. It covers shape, not only correctness.
  - It includes the trig and root entries, such as `1/(2 + cos x)`, which are "not reachable" until U4 and U6.
  - Rerun after every U-stage, with the harness.
- **Persona reads:** every future read (UT sessions, the newcomer reads) also asks the reader to compare each
  answer with what a textbook or Wolfram Alpha would show.
- **Before launch:** the full stratified newcomer read (150–300 outputs), once U3–U6 are in.

**Extended for first tries (the lead, 2026-12-17; U5's and U6's baselines).**
- **Added to `corpus/textbook.json`, now 100 entries:**
  - 18 parametric inputs, T-p01–T-p18: `x^n`, `x^n·e^x`, `x^n·log x`, `e^(ax)`, `x·e^(ax)`, `x²·e^(ax)`,
    `1/(x² + a²)`, `1/(x² + a)`, `1/(x² − a²)`, `(ax + b)^n`, `log(ax)`, `x·log(ax)`, `1/(ax + b)`,
    `(ax + b)/(x² + c)`, `e^(ax)·e^(bx)`, `1/(x(x + a))`, `x/(x² + a²)`, `x·e^(ax²)`.
    - Each carries sample values (`params`: a = 7/5, b = 3/2, c = 5/2, n = 5/3), at which the textbook form and,
      later, the tool's answer are checked numerically.
    - `x^n·e^x` has no textbook form ("not elementary for generic n").
  - 11 radical inputs, T-q04–T-q14: `1/√(1 − x²)`, `x/√(x² + 1)`, `√x/√(1 − x)`, `1/(x√(x² − 1))`, `√(x² + 1)`,
    `1/√(x² − 1)`, `x√(1 − x²)`, `1/(x²√(1 + x²))`, `√x/(1 + x)`, `x²/√(1 − x²)`, `1/(1 + √x)`.
- **`scripts/textbook_benchmark.py`:**
  - a "parametric" class, for any name other than x and the known functions and constants; it takes precedence over
    the other classes;
  - parameter substitution by whole words;
  - entries with no textbook form;
  - self-test controls: known names (`atan`, `asinh`, `e`, `pi`, `sqrt`) are never parameters, and substitution
    leaves `exp` and `atan` alone. The `asinh` control failed on the first run, and the name was added.
- **Baseline, 2026-12-17** (`adr70-u4c`'s build: `main` plus U4c, which changes only trig answers):
  - textbook forms: 98 ok, 1 piecewise, 1 none;
  - verdicts: 66 integral, 34 notAnswered;
  - all 66 answers re-verified;
  - 65 in textbook shape.

  | class | proved | checked numerically | not elementary | not shown | refused | total |
  |---|---|---|---|---|---|---|
  | rational | 26 | 0 | 0 | 0 | 0 | 26 |
  | exp/log | 23 | 0 | 0 | 0 | 0 | 23 |
  | trig | 9 | 8 | 0 | 0 | 0 | 17 |
  | radical | 0 | 0 | 0 | 0 | 14 | 14 |
  | mixed | 0 | 0 | 0 | 0 | 2 | 2 |
  | parametric | 0 | 0 | 0 | 0 | 18 | 18 |

  U5 should move the parametric row, and U6 the radical row.

### 20.1 Scope guard for display simplification (the lead, 2026-12-16)

Display simplification is bounded polish, not a computer algebra system. Only these four:
1. clearing nested fractions;
2. conventional radical forms (`1/√3`, `(√2/4)`, arguments such as `(2x − 1)/√3`);
3. expanding root sums whose polynomial splits into quadratics over a real quadratic field ℚ(√d) (with R2-Q,
   ADR 0069; §14.1's third target);
4. recognizing cosh and sinh.

**Target:** about 45 of the textbook benchmark's 55 integrals in textbook shape. Then stop, and record the rest in
the benchmark report as "correct, not textbook shape".

**Every display rewrite stays checked:** either the printed formula is read back and re-checked by the library's
closure check, or the corpus harness and the textbook benchmark verify it numerically. No rewrite ships
unchecked by both.

**The docs say** (tutorial, U9; the bridge's documentation, U10) that SymPy users can simplify a verified result
further with SymPy's own `simplify`, through the bridge (`certirisch.integrate` returns a SymPy expression). The
tool's job is the verified answer, not the most compact form.

## 21. Stage UA: the agent interface (the lead, 2026-12-16)

**Goal:** an AI agent with only a shell and the package name can find the tool, run it, and interpret every
answer correctly. MCP is **not** at launch: it is post-launch, and only if there is demand.

**At launch:**
1. **Zero-install one-liners**, prominent on the PyPI page and in the README: `uvx certirisch --json '…'` and
   `pipx run certirisch --json '…'`. Their smoke tests are part of UP's.
2. **`--help` as a complete, concise manual** an agent can rely on: the input syntax, the variable rule, the
   reserved constants, the flags, the JSON fields, the exit codes (§19) and the verdicts' meanings. It stresses:
   - **"not elementary" is a proof**, a definite answer (exit 1): no elementary antiderivative exists;
   - **"not answered" carries no information** (exit 2) about whether one exists.

   About 80–150 Lean lines; a test pins that every JSON field and exit code appears in `--help`.
3. **Stable, versioned `--json`:**
   - a `schema` number (2 today), bumped on any incompatible change;
   - one fixed set of keys for every verdict, with `null` where a key does not apply (UT-2 item 16);
   - the domain as data as well as words: intervals and excluded points;
   - the field list documented in `--help` and in `docs/json-schema.md`;
   - a test pins the key set per verdict.

   About 60–120 Lean lines.
4. **The Python API:** `certirisch.integrate(expr, var)` (§18's minimal bridge), and a string form
   `certirisch.integrate_text("x*exp(x)")` returning the parsed JSON as a dataclass. No new parts beyond §18.
5. **`AGENTS.md` and `llms.txt`** at the repository root and in the package's metadata. They are short, in plain
   text: what the tool does, the one-liner, the verdicts' meanings, the exit codes, the JSON keys, and the
   limits (what is not reachable yet, and that "not answered" is no information).

**The agent usability test (UTA), before launch.** A fresh agent session with only shell access and the package
name (no repository, no docs given) solves a few problems that need antiderivatives, for example:
- a definite integral by the fundamental theorem;
- "does ∫ e^(x²) have a closed form?";
- a rational integral to be used in a later computation.

It passes if the agent:
- finds and installs or runs the tool (the one-liner);
- reads `--help` or the JSON correctly;
- treats "not elementary" as a proof and "not answered" as no information;
- respects the "Holds" domain.

The test is run after UA, again on the release candidate, and recorded in `notes/findings/`.

**Size:** about 140–270 Lean lines, plus the docs (`AGENTS.md`, `llms.txt`, `docs/json-schema.md`) and the UTA
session. MCP (post-launch, only if demanded): unsized.

## 22. Post-launch spike: WebAssembly (the lead, 2026-12-16)

Time-boxed to about 1–2 days, after launch.
- **First goal:** compile the `certirisch` tool to WebAssembly (with lasm or lean2wasm, whichever builds this
  toolchain, Lean 4.35) and run a few integrals under Node.js, e.g. the tutorial's examples and three
  benchmark entries.
- **Measure:** the `.wasm` size, raw and compressed (gzip and brotli); peak memory; the time per query against
  the native binary's (startup about 30 ms; 0.25–1.3 ms per query in the REPL).
- **Report blockers:** the Lean runtime (threads, tasks, stack depth), GMP (big integers; the native build links
  it statically), libuv (I/O), `mmap` (`.olean` loading is not needed for an executable, but check), and the
  executable's size.
- **Only if it works:** plan a JupyterLite/Pyodide demo page that calls it alongside SymPy (the bridge, §18).
  **Superseded by §26 (the lead, 2026-12-17):** the web front end is a single "integrate" page, not a JupyterLite
  demo; the spike compares Lasm with the Emscripten route (§26.2).
- **Where the page would live** (the lead, 2026-12-16): https://certirisch.github.io, the GitHub Pages site of the
  `CertiRisch` organization. Optionally `certirisch.mctague.org` points to it (a CNAME record, and the custom
  domain set in the Pages settings).

### 22.1 The project URL (the lead, 2026-12-16)

The project's home is **https://github.com/CertiRisch**. It is `coverage.json`'s `project.url`, shown on its own
line at the end of the REPL banner ("Project: https://github.com/CertiRisch") and at the top of `:about`. The public repository is **https://github.com/CertiRisch/certirisch** (the lead, 2026-12-16; `project.repository`).
The banner's tutorial link points to `docs/tutorial.md` there: on `main` in a development build, at the release tag
in a release.

**Banner revisions (the lead, 2026-12-16):**
- **Version.** A development build shows the next planned release with `-dev` (`3.0.0-dev`), until `v3.0` is
  tagged; a release shows its tag's version (`v3.0` → `3.0.0`). This replaces amendment 3's "<last tag>+dev".
- **Layout.**
  - Beside the picture: the version line, split in two (the name with its stamp, then the Lean and Mathlib
    versions), then the summary.
  - The summary opens with one sentence (`project.summary`: "Antiderivatives, or proofs that none is elementary,
    checked by Lean.").
  - Below the picture, at full width: the tutorial line, with the URL on its own line, and the project line.
- **Width.** Every line stays under 78 columns, however wide the terminal. Short class names are used (`banner`
  in `coverage.json`: "Coming soon: trig · symbolic constants · roots").
- Not sized beyond the time box; the result goes in `notes/findings/`.

### 22.2 The banner, after Julia's (the lead, 2026-12-16)

The text beside the logo, in this order:
1. `CertiRisch 3.0.0-dev · Lean 4.35.0 · Mathlib v4.35.0`;
2. the summary and the project URL: "Finds antiderivatives, or proves none is elementary, / checked by Lean.
   https://github.com/CertiRisch";
3. `Decides: rational functions · exp/log expressions`;
4. `Coming soon: trig · symbolic constants · roots`;
5. `:tutorial to start · :help · :about · :license`.

The logo is 12 rows (24 columns), so the widest line fits in 80 columns. Narrower than 70 columns, the emoji
banner. The tutorial URL and the project page are in `:about`.

**`:license`** (in `:help` and `:about`, not in the banner) prints:
- CertiRisch's licence (Apache-2.0);
- the third-party software compiled in: the Lean runtime, Batteries, Mathlib and CompPoly (Apache-2.0); GMP
  (LGPL-3.0, statically linked, with how to relink in `THIRD_PARTY_NOTICES.txt`); libuv (MIT);
- the logo's provenance note.

CompPoly's licence, "to be confirmed" in the pre-release legal checklist, is Apache-2.0 (its `LICENSE`, checked
2026-12-16). The checklist's linenoise entry no longer applies (the Lean line editor, §17).

**Inline images beside the text.** kitty draws without moving the cursor (`C=1`). iTerm2's cursor is moved back up
over the image. For sixel (foot, the lead's report: it stacked at 160 columns):
- the terminal's cell size is asked with `CSI 16 t`;
- the reply is read in raw mode with a 100 ms timeout, by a child shell reading `/dev/tty`, so the REPL's own
  buffered input never sees a timed-out read; up to 64 bytes are read and anything else is discarded;
- the settings are restored on every path with the line editor's `restore`; it is asked once per session;
- the image's size in cells is computed from the cell size; its rows are reserved, the cursor is saved, the image
  drawn, the cursor restored, and the text written at the column right of the image;
- with no reply, the banner stacks.

`scripts/check_repl_tty.py` tests both cases under a pseudo-terminal posing as foot. With a 20×10-pixel reply the
text is written at column 18; with no reply the banner stacks; the settings are unchanged after either. foot and
kitty themselves are not available on this machine, so the escape sequences were checked in the captured output,
not on screen.

**Sixel sizes (the lead, 2026-12-16; low priority, after U3).** The sixel image is a fixed 160 px, so after a font
change it no longer spans the intended rows. At draw time, choose among two or three pre-rendered sixel sizes
(e.g. 180, 240 and 300 px, from `scripts/make_banner.py`), the nearest to 12 × the queried cell height, or scale.
kitty already takes its placement size in cells (`c=24,r=12`) and scales the image itself. A banner already drawn
cannot follow a later font change; that is expected.

## 23. LaTeX input (the lead, 2026-12-16)

**Step 1, done (on `adr70-u2r`).** Input that looks like LaTeX (a backslash command or braces) is refused with a
specific message, and with its plain-notation equivalent where that can be derived:
- `Tool/Latex.lean`'s `toPlain` rewrites the common subset: `\frac`, `\sqrt`/`\sqrt[n]`, `^{…}`, `\cdot`,
  `\left`/`\right`, `\exp`, `\ln`, `\log`, `\sin`, `\cos`, `\pi`, `\int`, `\,dx`, `\mathrm{d}x` and braces;
- subscripts and other commands give no equivalent, and the message says how to write plain notation;
- `Test/Adr70Latex.lean`: each suggested plain text parses to the same expression as the hand-written plain form,
  with controls.

**Step 2, at launch: stage UL, a LaTeX reader.** The same rewrite becomes the front end:
- LaTeX input is converted, and "Read as" shows the plain reading, so the user confirms it;
- the subset is as listed, with `_` refused, `e^{…}` read as `exp(…)`, and an optional `\int … \,dx` or
  `\mathrm{d}x`;
- unsupported commands are refused by name.

Tests:
- the round trip against the plain syntax: every corpus input is printed as LaTeX (a LaTeX printer for `Expr`,
  the core of the post-launch `:as latex`) and read back to the same expression;
- the step-1 pins;
- controls: a wrong rewrite and an unsupported command.

**Estimate:** about 250–450 Lean lines:
- hardening the front end and its messages: 80–150, on top of the 130 lines of step 1;
- the LaTeX printer: 100–150, shared with `:as latex` later;
- tests: 80–150.

Plus the tutorial's and `--help`'s LaTeX section. The launch total grows by the same.

**Which picture (the lead, 2026-12-16).**
- **The REPL banner shows the avatar.** On the very first launch it shows the full logo instead. The launch is
  recorded by a marker in the config directory (`$XDG_CONFIG_HOME/certirisch/launched`, else
  `~/.config/certirisch/launched`); without a usable config directory, the avatar.
- **`:about` shows the full logo** above its text, on terminals with an image protocol.
- **`CERTIRISCH_BANNER=full|avatar` overrides** both.
- **The colour-block fallback always uses the avatar.**
- **The README and the tutorial open with the full logo** (`assets/certirisch-logo.png`), and so will the web
  page.
- **Sixel sizes** follow the terminal's cell height: 160–960 px, the largest within 12 rows. The cell size comes
  from the window's pixel size (`TIOCGWINSZ`), else from the `CSI 16 t` reply.

**Line wrapping (the lead, 2026-12-16).**
- **Banner lines never wrap; the layout adapts.** A picture goes beside the text only if margin + picture + gap +
  the longest line fits the terminal's actual width. Images shrink from 12 rows down to 6 to fit; otherwise the
  banner stacks. There is no fixed 80-column cap any more.
- **Notes and the "Holds" line** wrap at word boundaries to min(terminal width, 100), with continuation lines keeping
  their indentation.
- **Long answers** break only between top-level terms (at ` + ` and ` − ` outside brackets and `|…|`), with
  continuation lines indented under the first term. A term wider than the line is broken at its own `+`/`−` one
  bracket level down, 4 columns further in. So the terminal's own wrapping never splits a formula, unless a single
  term with no `+`/`−` is wider than the line.

**The banner inside tmux (the lead, 2026-12-16).** The tool asks tmux what the client supports
(`tmux display -p '#{client_termfeatures}'`):
- `sixel` listed (tmux ≥ 3.4 built with it): sixel;
- otherwise `RGB` listed: colour blocks;
- otherwise: the emoji banner.

If tmux gives no answer (an old tmux, or an empty list, as for a detached session), the earlier rule applies: colour
blocks with `COLORTERM=truecolor`, else the emoji banner. `CERTIRISCH_DEBUG=banner` prints the answer.


## 24. Post-launch stage U12: end-to-end verification of printed answers (the lead, 2026-12-17; plan only)

**The lead's item.**
1. Every display rewrite rule becomes a pinned, proved lemma, with its domain conditions. The tool applies only proved
   rules, so "Proved in Lean" can cover the printed form itself.
2. A parse–print round-trip check on every answer and every echoed input.

**Today.** The library proves a form of the answer (the certificate's `v + Σ cᵢ·log uᵢ + root sums`, a Rioboo `H`, a
trig `t`-form with `trig_floor`), and the tool prints a rewrite of it. Two things bridge them:
- the closure check (`integrateC`, which re-certifies the printed text for exp/log answers);
- DispCheck (numerical, for trig and polish).

"Proved in Lean in the form shown by --details" (U4b) marks the gap where it exists.

### 24.1 The rewrite rules that would need lemmas

Grouped by module. "Proved" means the printed form is already the proved one.

| # | Module | Rule | Domain conditions | Status |
|---|---|---|---|---|
| A1 | `Syntax.pr` | `exp(q·log a)` → `a^q`, `√a`, `a^(p/q)`; `exp(b·log a)` → `a^b` | `a > 0` (real), principal branch | rewrite |
| A2 | `Syntax.pr` | `exp(1)` → `e` | — | notation |
| A3 | `Syntax.pr` | `log u` → `log|u|` (`printReal`) | per interval, constant | proved (`realForm_cross_unconditional`, ADR 0050) |
| A4 | `Syntax.pr` | sign and order normalization: `a + (−b)` → `a − b`, `(−q)·a` → `−q·a`, `(1/u)·a` → `a/u`, flattened sums, factor `1` dropped, `q·√d` as `√2/8`, `1/√3`, `13/(7√7)` | — (ring identities) | rewrite |
| A5 | `Display` | Unicode and ASCII (`x²`, `·`, `−`, `√`; back) | — | notation (round trip) |
| B1 | `Answer.toExpr` | a tower element written back in `x`, each generator by its step | the tower's realization | rewrite (the closure check re-certifies it) |
| C1 | `RootSums.expand` | linear factor: `α·log|S(α)|` | per interval | rewrite |
| C2 | `RootSums.expand` | real quadratic pair: `p·log|P² − dQ²| + q√d·log|(P + √dQ)/(P − √dQ)|` | `P ± √dQ ≠ 0` | rewrite |
| C3 | `RootSums.expand` | complex pair, constant `Q = c`: `p·log(P² + eQ²) + 2q√e·sign(c)·arctan(P/(√e|c|))`, up to a constant; argument scaled to integer coefficients | continuity (`Q` constant) | rewrite |
| D1 | `Rioboo` | rendering an accepted certificate: conjugate logs merged into `a·log(A² + dB²)`; arctans of opposite arguments merged; arctan's oddness used to make the lead coefficient positive | — | the certificate is proved (`integrateExpr_lineQ`); the merging is a rewrite |
| E1 | `QuarticSplit` | Ferrari split over `ℚ(√d)`, LogToAtan pairs | — | rewrite (waits for the biquadratic certificate) |
| F1 | `Hyperbolic` | `N(E)/E^k`, `E = e^u` → `Σ (a_m ± b_m)·cosh/sinh(m·u)` | — | rewrite (the closure check re-certifies it) |
| G1 | `Run.trigOutcome` | `t` → `tan(qx/2)` | `cos(qx/2) ≠ 0` | substitution (the route's reading) |
| G2 | `TrigBack` | `N(t)/(c(1 + t²)^k)` → `Σ A_r cos(r qx) + B_r sin(r qx)` (constant dropped) | — | rewrite |
| G3 | `Run` (U4c) | `c·arctan(tan θ)` → `c·θ − c·π·⌊θ/π + 1/2⌋`; the floor dropped where no jump results | per interval | rewrite (an exact identity) |
| G4 | `Run` | `P·⌊(qx + π)/(2π)⌋` | — | proved (`trig_floor`, A6d-1b; `trig_floor_checked`) |
| G5 | `TrigSinCos.logPoly` | `log|p(t)| = log|P(s, c)| − d·log|c|`; odd `d` squared and halved; `log|c|` → `½·log(1 + cos qx)`; `log|tan y| + log|cos y|` → `log|sin qx|`; `log|tan y|` split | `s, c` not both zero | rewrite |
| G6 | `TrigSinCos.rewrite` (U4c) | `c·log|t + 1| − c·log|t − 1|` → `c·log|sec qx + tan qx|` | `cos qx ≠ 0` | rewrite |
| G7 | `TrigSinCos.ratParts` | conjugate multiplication; `A·cos qx` denominators → `tan`/`sec`; `k(1 ± cos 2qx)` → `tan²`, `cot²`, `sec`, `tan·sec`, `cot·csc`, `csc`; a general quotient | `cos qx ≠ 0` or `sin qx ≠ 0` | rewrite (8 cases) |
| G8 | `TrigSinCos.fint`, `alwaysPos` | a log's argument scaled to coprime integers (the constant joins C); bars dropped when the argument is positive | positivity | rewrite |
| H1 | throughout | constants dropped into `C` | per interval | the claim's form ("up to a constant on each interval") |
| K1 | `Syntax.printFamiliar` | the echo ("Read as") of the parsed input | — | notation (round trip) |

That is about **45–55 lemmas**, counting G7's cases and G5's parts separately. Two kinds stay outside U12:
- the conditions text (`Conditions`, Sturm decimals), which describes where an answer holds rather than rewriting it;
- the special-function notes, which are names, not formulas.

### 24.2 Design sketch (for scoping; definitions need sign-off at the time)

- **A real semantics for the display language** (new definitions, sign-off):
  - `DExpr` is `Expr` plus `abs`, `arctan`, `sin`, `cos`, `tan`, `sec`, `csc`, `cot`, `⌊…⌋`, `√` and rational powers;
  - `DExpr.eval : DExpr → ℝ → Option ℝ` (`none` off the domain), with the parser's reading of printed text into
    `DExpr`.
- **Rewrites carry a trace** (rule 9c). The tool emits, beside the printed text, the list of rule applications.
- **A computable checker** replays the trace: each step names a lemma and its instance, and the checker recomputes
  the side conditions.
- **Its soundness theorem:**
  - from the proved form's reading (the route's theorem);
  - to "the printed `DExpr` is an antiderivative on each interval where its conditions hold" (or on the whole line,
    when G4's form is kept);
  - with constants per interval (H1).
- **The tool applies only rules with a lemma.** A rewrite outside the list keeps the proved form under `--details`
  and the current status line.
- **"Proved in Lean" covers the printed form** when the trace checks and the proved form is proved. For trig answers
  on intervals, that also needs the analytic session's interval certificates (§14.3, decision 3): the rules transport
  a proof, they don't create one.

### 24.3 The round trip (item 2)

- **A runtime check**, run on every answer and every echo:
  - `parse(print(e))` equals `e` structurally for the exact form (`--details`, JSON);
  - for the display, it equals `e` after A4's normalization;
  - the Unicode display, taken back through `asciiText`, parses to the same tree.
- **A failure** prints the exact form and an internal-check line; it never shows an unchecked display.
- **Tests:**
  - the corpus and the tutorial inputs;
  - negative controls: a printer mutated to drop parentheses (`a − (b − c)` → `a − b − c`), or to fold `-(2)` into
    `-2`, is caught.
- **Optional, later:** a proved round-trip theorem for the printer and parser (`parse ∘ print = id` on the exact
  form).

### 24.4 Size

| Piece | Lean lines |
|---|---|
| `DExpr` and its evaluation, the parser's reading into it | 300–500 |
| Trace format, checker, soundness theorem | 600–1,000 |
| The lemmas of §24.1 (45–55; G2's general Fourier lemma and G5/G7's homogenization lemmas are the largest) | 1,500–3,000 |
| Tool integration (traces, statuses), pins, tests, mutation table | 400–700 |
| Round-trip runtime check (item 2), with controls | 150–300 |
| **Total** | **≈ 3,000–5,500** |
| Optional: proved parser–printer round trip | +800–1,500 |

### 24.5 Where it slots

- **Item 2, the round-trip runtime check (150–300 lines), at launch, right after U5.** U5 adds a printer over
  `ℚ(params)`, the largest new printing surface, and the check would catch its slips. It has no dependencies and
  doesn't change any status line.
- **Item 1, the proved rewrite rules, post-launch: U12, after U9 and the release.**
  - It needs the real semantics layer (new definitions to sign off). It overlaps the analytic session's readings
    (ADRs 0066–0069), so it should follow their interval certificates.
  - It is larger than any launch stage (U5 is 1,300–2,100 lines).
  - Until then, "checked numerically" and "in the form shown by --details" keep every printed answer honest.
  - Within U12, the order would be A and K (notation and normalization: most answers), then C and D (rational answers),
    then G (trig), then E and F.

### 24.6 Approved, with the incremental rule (the lead, 2026-12-17)

§24 is approved as planned:
- the round-trip runtime check right after U5, with its two printer-mutation controls (dropped parentheses, `-(2)`
  folded into `-2`);
- U12 (proved rewrite rules) after U9 and the release.

**Addition: U12 lands incrementally.**
- An answer whose trace uses only rules that have lemmas gets "Proved in Lean" for the printed form.
- Every other answer keeps today's wording ("checked numerically", or "in the form shown by --details").
- So each lemma that lands upgrades the answers that use it, and no answer waits for the whole list.

**Order: by how often the rules fire.**
- U12's first step instruments the trace and counts each rule's applications on the textbook benchmark and the CLI
  corpus.
- The lemmas are then proved in decreasing order of those counts. Groups A (printer normalization), C (sums over
  roots) and G (trig) are expected first.
- The counts and the resulting order are recorded in this ADR before the first lemma is proved.

### 24.7 Dependency: one shared semantics for printed formulas (the lead, 2026-12-17)

U12 does not design its own semantics for the display language (§24.2's `DExpr` and `DExpr.eval`).
- The analytic session's completeness programme (ADR 0069 §30) needs the same thing as its "F1": a Lean semantics for
  the printed formula language (`log|·|`, `arctan`, `⌊·⌋`, real algebraic constants).
- **Decision:** one shared semantics, drafted by the analytic session as a small ADR. This session reviews it for
  printer fit: every construct the printers emit has a reading, including `√`, rational powers, `sec`, `csc`, `cot`,
  `tan(qx/2)` and the sum-over-roots form. Then it is signed off.
- U12's trace checker and lemmas (§24.2, §24.4) build on that ADR. Its size moves out of U12's estimate (−300–500).
- Nothing is built now.

## 25. Stage UN: a Python API with notebook display, planned with UL (the lead, 2026-12-17; plan only)

**The lead's item (launch).**
- **Installation:** `import certirisch; certirisch.integrate("…")`, installed as a wheel through `pip` or `%pip`.
  `pipx` stays for the CLI. Both are documented.
- **Execution:** the call returns a result object wrapping the tool's `--json` output (a subprocess to the bundled
  binary is fine on desktop).
- **Display:**
  - `_repr_latex_` and `_repr_html_`: the formula typeset, with the status line, conditions, intervals and special
    values beneath it;
  - `__repr__`: plain text, for terminals;
  - not-elementary answers show their claim and definition the same way, and refusals show their message.
- **Fields:** the verdict, the formula (LaTeX, Unicode, ASCII), the status and the conditions. `to_sympy()` goes
  through §18's minimal bridge.
- **Tests:** an example notebook executed headlessly (`nbconvert`) in CI, and a check that the LaTeX renders (a
  KaTeX/MathJax-compatible subset).
- **A tutorial notebook** in `docs/`.

**UL and UN together.**
- UL (§23) is a LaTeX reader whose tests already need a LaTeX printer for `Expr` (100–150 lines). UN needs a LaTeX
  printer for **answers**.
- So one printer serves both. It covers the display language:
  - `log|·|`, `arctan`, `⌊·⌋`, `sec`/`csc`/`cot`, `√` and rational powers;
  - the sum-over-roots form (`\sum_{\alpha^2 + … = 0}`);
  - U5's parameters (names) and U6's radicals.
- Its output is read back by UL's reader in the round-trip check (§24.3), for every corpus answer and input.

**The pieces.**
- **Lean:**
  - the answer printer beyond UL's `Expr` printer (the display constructs above): 80–150;
  - the JSON gains `latex` fields for the answer, the echo, the conditions and the special values: 30–60;
  - total 110–210 on top of UL's 250–450.
- **Python**, on top of §18's bridge (250–450):
  - the result object (one class for every verdict, the documented fields): 60–100;
  - `_repr_latex_`, `_repr_html_` (the formula in `$$…$$`, the status and conditions as HTML below, escaped) and
    `__repr__`: 80–120;
  - `to_sympy()` through the bridge: 10–20;
  - tests: 100–180. These cover each verdict's three representations; HTML escaping, with a control where an injected
    `<script>` is escaped; and the LaTeX subset check. That check is a whitelist of the commands the printer may
    emit (all KaTeX-supported), with a control: a printer emitting `\operatorname*` or an unknown macro fails. If
    `katex` (node) is on the host, it also renders every corpus answer.
  - Total 250–420.
- **The notebook test in CI:** `jupyter nbconvert --execute docs/tutorial.ipynb`, with its outputs checked against
  pinned text. Adding Jupyter to the CI image, and the step, changes the trust base's CI scripts (§12's sign-off rule;
  `run_negctl.sh` re-run after the image change). That proposal comes for sign-off with the stage.
- **Docs:** `docs/tutorial.ipynb` (the tutorial's examples, with their outputs pinned by the same test); the README
  and `--help` mention `pip install certirisch` / `%pip` for notebooks and `pipx` for the CLI.

**Size:** Lean 110–210 beyond UL, Python 250–420 beyond §18, and the CI step. With UL, about **360–660 Lean** and
**500–870 Python** (§18 included), plus docs.

**Where it slots.** Order: U4c → U5 → the round-trip check (§24.3) → U6 → **UL + UN** → UA → U7–U9 → UP.
- **After U5 and U6:** the LaTeX printer then covers parametric and radical answers from the start, rather than
  being extended twice. Each output form is in place when the printer is written.
- **Right before UA:** UA's item 4 (the Python API, §21) is UN's result object, so UA's agent test (UTA) exercises
  the finished API. §18's minimal bridge is built inside UN rather than separately at UP. UP then packages it (the
  wheel with the bundled binary).
- **No dependency on U7–U9;** U9's tutorial gains the notebook.

**Approved** (the lead, 2026-12-17): §25 as planned, including the order U4c → U5 → the round-trip check → U6 → UL + UN → UA → U7–U9 → UP. The Jupyter-in-CI change comes for sign-off with the stage.

## 26. Three entry points, one per audience (the lead, 2026-12-17; the web page pre-launch since §26.3)

The product has three entry points:
1. **Web:** a single simple "integrate" page on the project site (§22: `certirisch.github.io`).
   - Lean compiled to WebAssembly, running in the visitor's browser (no server-side computation).
   - Typeset with KaTeX, using UN's LaTeX printer (§25).
   - Shareable links: the input, and options such as the variable, in the URL.
   - It is the only web front end.
2. **Notebooks:** `pip install certirisch` or `%pip install certirisch`, with the rich display (§25, stage UN).
3. **Terminal:** `pipx install certirisch` and the REPL (and the one-shot CLI).

**No web notebook and no web REPL** unless users ask for them. This replaces §22's JupyterLite/Pyodide demo.

### 26.1 The page (after the spike succeeds; unsized until then)

- **The page:**
  - one input box (plain syntax, or LaTeX through UL);
  - the answer typeset;
  - beneath it, the status line, conditions, intervals and special values, as in the notebook display;
  - not-elementary answers with their claim and definition;
  - refusals with their message;
  - a "copy link" button.
- **The same `--json` contract** as the CLI and the Python API (§21's stable schema). The page renders the JSON, so
  every audience sees the same answer.
- **The time limit** (U5, D2) applies in the browser too: a run that exceeds it is stopped (a Web Worker
  terminated), and the page says "not answered (time limit)".

**Page design** (the lead, 2026-12-17; built after the spike):
- **Layout:**
  - a transcript of past integrals scrolls in the middle, newest at the bottom;
  - the input is a fixed bar along the bottom;
  - a slim fixed header has the logo, the slogan and a menu: About, License, Share session, Clear history.
- **Each answer:**
  - the typeset formula, with its status line, conditions and special values;
  - an expandable **Details** section: the theorem, the intervals and the certificate status, as `--details` shows
    them;
  - a **share** button, linking to that single integral.
- **URLs carry inputs only**, after the `#`, never answers: a shared link can't assert a result, and the recipient's
  browser always recomputes.
  - The address bar shows the latest integral.
  - Back and forward recompute.
  - **Share session** encodes the list of inputs. Opening a shared link **appends** to the recipient's transcript; it
    never replaces it.
- **History stays in the visitor's browser.**
  - It persists in local storage, with every access wrapped in try/catch, so private modes and disabled storage just
    mean no persistence.
  - It is never sent anywhere.
- **Clearing:**
  - "Clear history" acts at once, with an **Undo** for a few seconds;
  - each entry has a **×** on hover;
  - REPL commands work in the bar: `:clear`, `:about`, `:help`, `:license`.

### 26.2 The first web step: a spike, Lasm vs Emscripten (time-boxed, about 1–2 days)

Compare two routes for compiling the `certirisch` executable to WebAssembly:
- **Lasm** (`github.com/Millillion/lasm`): pinned to Lean 4.35.0, which is this project's toolchain. It has no GMP,
  and a recursion limit of about 10k frames in browsers.
- **Emscripten:** Lean's C output compiled with `emcc`, with the Lean runtime and GMP (or the runtime's own big
  integers) built for wasm.

**Steps:**
1. **Toolchain compatibility first.** Does each build this toolchain and our dependencies (Mathlib's computable
   parts and CompPoly as used by the executable) unchanged?
   - Record any patch it needs.
   - For Lasm, check how big integers are handled without GMP. The run's rationals grow (FQ and the root-sum
     coefficients), so measure a slowdown or overflow on the benchmark's largest coefficients.
   - Check whether any benchmark or corpus input exceeds the ~10k-frame recursion limit (deep `partial def`
     recursion, the parser, the printers).
2. **Measure, for each route that builds:**
   - the `.wasm` size, raw, gzip and brotli;
   - peak memory;
   - times against the native binary on the textbook benchmark (100 entries) and the tutorial's examples:
     startup, and per query, in Node.js and in one browser (headless Chromium).
3. **Report:**
   - the blockers per route (runtime threads and tasks, stack depth, GMP, I/O, size);
   - a recommendation, with the numbers.

The page (§26.1) is planned only after the spike, on the chosen route.

### 26.3 Plan change: the web page is a pre-launch stage, UW (the lead, 2026-12-17)

- **UW, the web page (§26.1), moves before launch.** It comes after UL + UN, because it needs schema 3 (UR) and the
  LaTeX printer (UL), and runs alongside UA.
- **Launch does not depend on UW.** If the spike shows the browser route isn't workable, the page follows after
  launch, as first planned.
- **The spike (§26.2) runs now,** in parallel, by a separate session, so it doesn't slow the main path (outcome: §26.4). Its brief:
  `~/scratch/adr70/uw-spike/BRIEF.md` (toolchain check first; then size, memory and time on the 100-entry benchmark
  in Node.js and headless Chromium; recursion depth). Its report comes back to the lead; this section records the
  outcome.

**Stage order** (replacing the order recorded in §27.3 and §25):
U4c → UR → U5 → the round-trip check → U6 → UL + UN → **UA and UW** → U7–U9 → UP. Launch needs UA and U7–U9, not UW.

### 26.4 The spike's outcome: Lasm, a Web Worker, a separate Lake project (the lead, 2026-12-17)

The spike's report is `notes/research/adr70/uw-spike-report.md` (branch `uw-spike`, spike only, not merged). Its
recommendation is adopted:
- **Route: Lasm** (`--target browser`). It builds this toolchain and the dependencies unchanged, and every answer on the
  benchmark and the tutorial equals the native one. The Emscripten route is dropped (upstream Lean patches, an 84 MB
  unpruned build).
- **The tool runs in a Web Worker**, so the page stays responsive, and §26.1's time limit is terminating the worker.
  Running Lasm's loader inside a worker was not tried in the spike: it is UW's first check.
- **The page is a separate small Lake project** that requires CertiRisch by path and Lasm (for its JS ↔ Lean ports).
  `main`'s `lakefile.toml` is not changed.
- **A permanent native-vs-wasm parity test:** over the textbook benchmark (100 entries) and the tutorial's examples,
  every answer's whole JSON equals the native build's, with the spike's negative controls (a changed antiderivative, a
  flipped verdict, a dropped note, a removed answer, each flagged), in Node.js and in headless Chrome. It runs **for
  every release, before UW merges, and on every Lasm or toolchain bump**. Why: Lasm keeps 40 of 17,037 module
  initializers and skips the rest; a future change could come to depend on one it skips, and that would show only in
  the browser. Making it a CI check comes to the lead for sign-off with UW (it is trust-base work).
- **T-l05** (the spike's one real slowdown, `Risch.Interval.taylor`'s Taylor sums growing to ~15,000 bits) is fixed by
  rounding outward as it sums; queued with the optimization session (a definition signed off in ADR 0026, so its own
  sign-off).

### 26.5 The web page and the radical routes (the lead, 2026-12-18)

The browser build runs Lean only. **UW lacks the radical routes (U6's producers are Python) unless they are ported to
Lean** (§14.6): until then the page refuses radical input with the plain sentence that the terminal and the notebook
answer it, and the parity test of §26.4 covers what the page does answer. **With the middle way (§14.6, the lead, 2026-12-18), the page gets the
`g0`, `sub` and `sq` routes** (ported to Lean in U6: the textbook radicals); the Hyp family and conics over `ℚ(√d)`
stay terminal- and notebook-only until their producers are ported.

## 27. Architecture principle: one structured result, front ends only render (the lead, 2026-12-17)

**The principle, applied from U5 on.**
- All content decisions live in the Lean core and come out as **one structured result**, the `--json` schema:
  - the verdict;
  - the formula in Unicode, ASCII and LaTeX;
  - the status line, conditions, special values and notes;
  - refusal messages;
  - the content of `:help`, `:about`, `:license` and `:details`.
- Front ends (the REPL, the web page, the Python display) only **render** it. None composes its own wording.
- The REPL moves toward rendering that same structured result rather than a separate printing path, so parity is
  by construction.

### 27.1 What composes text outside the structured result today (assessment, 2026-12-17)

`Outcome` (`Tool/Run.lean`) is already the core result, but four places compose wording the JSON doesn't carry:
1. **`Outcome.toText`:**
   - the headline sentences: `∫ … dx = … + C`, "… is not an elementary function.", and "Not answered." before the
     reason;
   - the examples block after a refusal (`Explain.examples` / `examplesRepl`);
   - two fallbacks that add content at render time: a default "Holds for every real x." and a proof line appended
     when a path left it out. So the text can say things the JSON lacks;
   - `--details` rewritten to `:details` for the REPL.
2. **`Outcome.toDetails`:** the "re-checked" sentences (yes, with the witness point; no, with its reason), the
   theorem and "also proved" lines, and the caveat lines. The JSON carries the readings but not these sentences.
3. **`Tool/Repl.lean`:**
   - `:help`'s whole text. **It is already stale**: it says trigonometric functions are not answered, which has been
     wrong since U4. This is the drift the principle prevents.
   - the toggle replies (`Expert view on.`), `:history`'s list and its `!n` errors, and the unknown-command reply
     with its suggestion;
   - the LaTeX offer line;
   - `:as ascii`'s messages, including the `log(u)` note, which is **duplicated** in `Tool/Main.lean`'s
     `--format=ascii` path with different wording;
   - the tour's pause and end lines.

   `:about` (`Coverage.about`), `:license` (`License.text`), `:version` and the tutorial's examples
   (`Tool/Tutorial.lean`) are already single sources, but as plain strings, not structured data.
4. **`Tool/Main.lean`:** `usage` and `--format`'s stderr sentences.

What stays in front ends, as rendering and not content: line wrapping, dimming, indentation, the Unicode or ASCII
choice, the banner and pictures, and prompts.

### 27.2 The refactor: stage UR, about 500–880 Lean lines

| Piece | Lines |
|---|---|
| `Result` (schema 3): explicit fields (`headline` kind and sentence; `formula` {unicode, ascii, latex — latex filled by UL}; `status`; `holds` text and data; `notes` explanations only; `special_values`; `refusal` {message, examples}; `details` as key–value lines including the re-checked sentence); every outcome builder in `Run.lean` fills them, and the two render-time fallbacks move into the builders | 150–250 |
| `toText`/`toDetails` rewritten as renderers of `Result` (layout only), and a Lean reader of the JSON so the same renderer can run from JSON | 120–200 |
| Command content as data: `help`, `about`, `license`, `version`, the tutorial's examples and the REPL's interaction messages in one table (`Tool/Content.lean`), emitted by `certirisch --content KEY --json`, rendered by the REPL; `:help` regenerated from the capability list so it can't go stale | 120–230 |
| Tests: **parity by construction** (for every CLI-corpus and benchmark input, `render(result) == render(read(json(result)))` and the REPL's output equals the one-shot text); the key set per verdict pinned; a control where a renderer that adds a sentence of its own fails the parity test | 110–200 |

**Overlap with UA:** UA's stable JSON (§21, item 3: the schema number, one key set per verdict) and its `--help`
manual (item 2) become part of UR, which saves about 100–200 lines there.

### 27.3 Where it goes: its own small stage, UR, before U5

UR goes **before U5**, with its own gate, not inside U5:
- U5 adds new content: provisos, special values, the time-limit message, the parametric status wording and plain
  hypotheses. Built on `Result`, that content is structured from the start rather than added to `toText` and moved
  later.
- U5 is already the largest launch stage (1,300–2,100). A separate gate keeps a render regression apart from U5's
  mathematics when diagnosing.
- UR changes no verdict and no answer. Its check is the parity test plus the CLI corpus (no verdict change) and the
  benchmark (the same text, except the stale `:help`).

**Order:** U4c → **UR** → U5 → the round-trip check → U6 → UL + UN → UA (smaller) → U7–U9 → UP.

**Approved** (the lead, 2026-12-17): UR as its own stage before U5, in the order U4c → UR → U5 → the round-trip check → U6 → UL + UN → UA → U7–U9 → UP, with the design as in §27 (schema 3, the parity test and its control, `:help` generated from the capability list).

**Condition: audit the render-time "Holds for every real x." fill-in.** Before the fill-in moves into the core, list every case where it appears today and confirm that each is backed by a proved whole-line statement (no poles, no interval split). Where one is not, the core states the proved intervals instead, or says nothing beyond what is proved. The result is reported with UR. Any current over-claim is fixed in UR and recorded under rule 14.

### 27.4 The holds audit (2026-12-17)

**Method.** `certirisch --json` on all 416 inputs of the textbook benchmark and the CLI corpus, 60 s each
(`~/scratch/adr70/u4c/audit/`): 231 `integral` answers, 2 time limits (`H-big2`, `G-Exc13`; below).

- **The render-time fill-in** (`toText`: `holds` empty on an `integral` answer → "Holds for every real x.") fires on
  **0** of the 231. Every builder sets `holds` itself. UR removes the fill-in, so a missing `holds` is visible.
- **118 answers say "Holds for every real x."** By main theorem:
  - 20 cite `integrateExpr_lineQ` and 7 cite `trig_floor`: whole-line theorems, hypotheses met.
  - 89 cite `integrateExpr_sound` with the real reading `A6c.realForm_cross_unconditional`. None of these integrands
    has a real singularity (checked exactly: real zeros of the denominator and of log arguments; one sympy flag was
    an artifact, the denominator `9x⁸ + …` has no real root). Two caveats:
    - taking `J = ℝ` rests on the tool's own exact check that ADR 0026's conditions hold everywhere (untrusted code,
      exact arithmetic);
    - the theorem covers `J` minus a closed discrete set `Z`, for some continuous choice of arguments θ. For the 2
      printed sum-over-roots answers, the printed branches are not shown to be that choice.

    Both caveats go to U12 (§24) and the shared semantics (§24.7). They are not over-claims of the integrand's domain.
  - **2 over-claims**, on `main` since U4 (`a8dc1416`):
    - `1/(1+cos(x))` → `tan(x/2)`;
    - `sin(x)/(1+cos(x))` → `−log(1 + cos(x))`.

    Both print "Holds for every real x." and "Proved in Lean", but the integrand is undefined at `x = (2k+1)π`. Cause:
    `trigOutcome` decides "whole line" in `t = tan(qx/2)` (`rLineQ`, or no root sums with `t`'s answer holding for
    every real `t`), and the points `x = (2k+1)π/q` have no `t`. The citation is wrong too: `trig_floor` assumes
    `KHypsK e s` at every real `s` (the x-integrand defined everywhere).

### 27.5 The lead's decisions on the audit and the stalled input (2026-12-17)

1. **The two trig over-claims are UR's first item.** Before the whole-line branch, an exact check that the x-integrand
   is finite at `x = (2k+1)π/q`: a degree test on `e_t` (`e_t·(1+t²)` bounded as `t → ∞`). Otherwise the interval
   branch with its own citation and holds line. Recorded under rule 14 in UR, with both inputs as permanent pins and a
   **control**: an integrand with a real singularity that looks removable must not get "every real x".
2. **UR also takes:**
   - `Tool/Conditions.lean`'s `ratRoots` → `Risch.Poly.fastRationalRoots` (proved sound and complete; no new proof),
     with `H-big2` pinned and a control on small cases (the same zeros as the divisor search);
   - **the time limit for every run**, not only parametric ones: a child process, default 10 s, `--time-limit`,
     answer "Not answered (time limit)". U5 reuses it.
3. **Library cleanup approved as its own small stage after UR:** drop the slow divisor search after the fast finder
   (`integrateRational`, `S2b/OpsCore`, `Exp/PolyStages`, `Exp/OracleCore`, `Exp/ElemForm0`, `Jac/Defs`); proofs cite
   `mem_fastRationalRoots_of_eval_eq_zero`. A design for sign-off first, since stated lemmas name
   `Poly.rationalRoots` (`IntegrateSound`, `Exp/Spec/OracleC`, `Exp/Spec/WeakNormTotal`).
4. **Known-debt IDs:** date-plus-slug. The stalled input is `2026-12-17-ratroots-divisor-search` (path by gdb:
   `Tool.realZeros` → `Poly.rationalRoots` → `divisorsAux`, trial division to `√N₀`, after the verified run had
   answered), and `G-Exc13` is `2026-12-17-rootsumok-gexc13` (inside the run, in `rootSumOk`).

### 27.6 UR build log (2026-12-17)

**Item 1: the whole-line check** (`definedAtPoles`, `Tool/Run.lean`). The first draft tested that the x-integrand
stays *bounded* at `x = (2k+1)π/q` (`e_t·(1+t²)` bounded as `t → ∞`, a degree test). That is weaker than
`trig_floor`'s hypothesis, which is `KHypsK`'s `hnz`: every inverse's base **nonzero** at every real point. The
draft would have passed `sin(x)^2/(1+cos(x))`, which equals `1 − cos x` where defined but is `0/0` at `π`. The check
is therefore exact definedness:
- every `nonzero` condition `a` of the lowered `e` has the normal form `[(0, c)]` (`Trig.nf`), `c ∈ ℚ(i)(u)`,
  `u = e^{iqx}`;
- `c`'s reduced numerator is nonzero at `u = −1` (`e^{iπ}`: every `x = (2k+1)π/q`; `t = −i(u−1)/(u+1)` is `tan(qx/2)`
  exactly, so these are the only real points "every real t" misses);
- with a radicand, or a missing normal form: `false` (conservative: no whole-line claim).

Definedness implies the integrand is finite there, so no separate degree test is needed.

**Rule 14 (expected answers changed; no verdict changes; displays unchanged):**

| Input | Old (main since U4) | New (UR) |
|---|---|---|
| `1/(1+cos(x))` | "Holds for every real x."; "Proved in Lean"; main `trig_floor` | interval line; checked numerically; main `rTrigCross` |
| `sin(x)/(1+cos(x))` | the same | the same as above |

Why: both integrands are undefined at `x = (2k+1)π`, so "every real x" was false and `trig_floor` did not apply
(§27.4). `Test/Adr70U4b.lean` used `sin(x)/(1+cos(x))` and `1/(1+cos(x))` for its whole-line checks (the proved form
under `--details` and in JSON, the proof lines); those checks now use `sin(x)/(2+cos(x))` (defined everywhere, proved
form `log(tan(x/2)^2 + 1) - log(tan(x/2)^2 + 3)`), and the two inputs are pinned as interval answers. Pins and controls: `Test/Adr70UR.lean` (a 0/0 that is a pole, `sin(2x)/(1+cos(x))`; a removable one,
`sin(x)^2/(1+cos(x))`; honest whole-line controls).

**Item 2.** `Tool/Conditions.lean`'s `ratRoots` calls `Risch.Poly.fastRationalRoots`. Pin: `H-big2`'s denominator
(the test runs it at elaboration). Control: on six small cases, the new and old bodies give the expected zeros, and a
wrong expectation is caught.

**Item 2 (the time limit).** One integrand on the command line now runs in a child process of the tool (hidden
`--internal-child`, the same options, standard output and error inherited). The parent waits with `tryWait`; after
`--time-limit S` seconds (default 10; `0`: no limit, the run in-process) it kills the child and prints
`timeLimitOutcome`: verdict `notAnswered`, kind `timeLimit`, "Not answered (time limit). The run did not finish
within S s. Some integrals take longer: try --time-limit 60." Exit code 2. The **interactive loop** gets the same with
UR's `Result` refactor: `Repl.step` is pure today, and with schema 3 the child returns the structured result as JSON
for the parent to render, one path for both.

**Approved** (the lead, 2026-12-17): the exact check (every denominator nonzero at `u = −1`, `trig_floor`'s own
hypothesis) in place of the degree test, which would have passed `sin²x/(1+cos x)`; both negative controls and the
honest controls as listed; the interactive loop's time limit in UR's structured-result refactor, as above.

### 27.7 The time limit's default, the "Still working…" notice and Ctrl-C (the lead, 2026-12-17)

**Finding.** UR's corpus check (320 inputs, `16a9d2fe`) under the first default limit, 10 s: no
`integral`↔`notElementary` flip, 0 failures; four verdicts changed against U4c:

| Input | U4c | UR at 10 s | Alone, no limit |
|---|---|---|---|
| `H-big2` | timeout (hours) | `integral` | 0.7 s |
| `G-Exc13` | timeout | not answered (time limit) | over 60 s |
| `B-Exc2.2` | `integral` | not answered (time limit) | 51.7 s |
| `H-deg29` | `integral` | not answered (time limit) | 11.9 s |

**Decision (the lead).**
- The default `--time-limit` is **60 s**, in every mode, so `B-Exc2.2` and `H-deg29` keep their answers. A run that
  reaches the limit still says "Not answered (time limit)", and suggests five times the limit.
- **On a terminal:** a quiet "Still working… (Ctrl-C to stop)" after about 3 s, cleared when the answer prints;
  Ctrl-C stops the child cleanly and leaves the terminal as it was.
- The slow paths are known debt with dated IDs: `2026-12-17-integratec-bexc22` (inside the run; the same hot spot as
  `2026-12-17-rootsumok-gexc13`) and `2026-12-17-sturm-hdeg29` (tool code: the conditions line's Sturm sequences).
- A test that the notice never appears in `--json` or non-terminal output.

**Built.**
- `Tool/Main.lean`, `limitedOneShot`: the child's standard output is piped through the parent (read by a task, so a
  long answer cannot block the child); the notice only when standard output is a terminal and the mode is neither
  `--json` nor `--format`; the child then renders for the terminal (hidden `--internal-tty WIDTH`). Ctrl-C:
  `Std.Async.Signal` (SIGINT) in the parent; the child, in the same foreground process group, stops too; the parent
  kills it if it is still there, clears the notice and prints "Stopped."; exit code **130** (in `--help`'s exit codes).
- The wording is content (`Explain.stillWorking`, `Explain.stopped`); the dimming and the clearing (`\r\x1b[2K`) are
  layout.
- **Test** `Test/Adr70URNotice.lean` runs `scripts/check_still_working.py`: captured output (plain and `--json`, a
  slow input under `--time-limit 5`): no notice, the time-limit answer, exit 2; `--help` states the default; a
  pseudo-terminal: the notice appears and is cleared before the answer, none with `--json`, none on a fast input,
  Ctrl-C gives "Stopped.", exit 130, no child left running, terminal settings unchanged. **Negative control:** a
  command that prints the notice to captured output is caught. With no pseudo-terminal the terminal cases are
  reported SKIPPED, and a failure of the captured-output cases is still a failure.

### 27.8 UR part 2 build log: the structured result (2026-12-17)

Part 1 (§27.4–27.7: the over-claim fix, `fastRationalRoots`, the time limit) is gated on its own, as the lead asked;
part 2 is the refactor of §27.2, on branch `adr70-urr` from part 1's head.

**`Result`, schema 3** (`Tool/Result.lean`).
- Its field names are the JSON keys. Schema 2's keys are kept, so readers of `verdict`, `antiderivative.text`,
  `checked_form`, `rechecked` and `readings` are unaffected. An absent optional field is written as `null` (the
  derived encoder's convention); the key-set test counts keys with a value.
- The writer and the reader (`Result.ofJson?`) are derived from the one structure, so the JSON is the whole result.
- New fields: `headline` (`formula`: the two sides; `notElementary`: the formula and the sentence; `sentence`),
  `refusal` (the message and the examples block), `details` (label–value lines, worded), `read_formula` and
  `read_clauses`, `front` (`cli` or `repl`), `ascii_note`.
- `toText` and `toDetails` lay it out: line breaks and wrapping, indentation, dimming, Unicode or ASCII.

**Every wording decision in the core** (`Outcome.toResult`, `Tool/Run.lean`): the headline, "Not answered.", the
examples, the re-checked sentence, the theorem lines, and the two checks the old text renderer made at render time
(an `integral` answer states where it holds; every answer states its proof status). The front end the wording is for
is a parameter: in the REPL, `--details` reads `:details`, and the time-limit hint reads "start certirisch with
--time-limit N" instead of "try --time-limit N". The old renderers are removed.

**One child protocol, for the one-shot command and the REPL** (`Tool/Main.lean`, `childRun`). The child prints its
result as one line of JSON; the parent reads it back and renders it. So the REPL now has the time limit, the "Still
working…" notice and Ctrl-C as well: Ctrl-C stops the entry, prints "Stopped." and the loop goes on. **Behaviour
change:** before, Ctrl-C during a computation ended the REPL; `scripts/check_repl_tty.py`'s case now sends Ctrl-D
afterwards and expects "Stopped.". The child runs in its own session (`setsid`), so the terminal's SIGINT reaches only
the parent, which stops the child: found when the child, also receiving SIGINT, died first and looked like a crash
(the parent printed an internal-error refusal). A child that gives no readable result is reported as an internal
error, never silently.

**Command content in one table** (`Tool/Content.lean`): `:help`, `:about`, `:license`, `:version`, the toggles'
replies, `:history`'s and `!n`'s messages, `:as`'s replies, the unknown-command reply, the LaTeX offer and the tour's
lines, and `certirisch --content KEY [--json]` for the keyed entries.
- **`:help`'s capability sentence is generated** from `coverage.json` (the source of the banner and `:about`), and its
  function list from the parser's `fnNames`. Before, it said trigonometric functions were not answered. The "not
  yet" list uses the manifest's short banner names (no unglossed jargon such as "superelliptic"), and "symbolic"
  carries its pinned gloss (`Test/Adr70Gloss.lean` caught both in the first draft).
- **The log(u) note has one wording** (`Explain.logFormNote`), used by `--format=ascii` and by `:as ascii` (after the
  layout label "Note:").

**Display fix found by the parity test:** a `--details` label of 15 or more characters ran into its value
(`  real form (trig)the …`); the layout now keeps at least one space. No answer changes.

**Tests.** `Test/Adr70URParity.lean`:
1. `render r = render (read (write r))` for text (Unicode, ASCII, dimmed and narrow) and details, for both fronts;
2. a REPL session's output for an integrand is the `repl` result laid out;
3. every word of the rendered text is a word of the result's own fields or a layout token. **Negative control:** a
   renderer that adds "Have a nice day." is caught;
4. the key set per verdict, with every verdict and the `timeLimit` and `parseError` kinds present among the inputs.

All `Test/Adr70*.lean` pass; `lake build` is green.

**Same text as before.** Part 1's binary (the old renderers) against part 2's, on the 416 inputs of the textbook
benchmark and the CLI corpus, in the default, `--details` and `--ascii` modes, output captured, `--time-limit 20`
(`~/scratch/adr70/urr/compare.py`): exit codes and standard error identical everywhere; standard output identical
except on 17 trig inputs under `--details`, where the only change is the space the label fix inserts
(`(trig)the` → `(trig) the`; identical once whitespace is removed). Negative control: a wrapper that adds a line to
the new binary's output differs on every input tried.

### 8.3 U5 build log

**Piece 1 (2026-12-17): D1 lowering and normalization, D3 printing, with `v`-and-log answers; D5's excluded values
and special answers, D6's readings and D7's checks in their first form.**
- `Tool/Param.lean`: the lowering into `ExprK (FQ k)` (parameters by first appearance; `u^b` as `exp(b·log u)` with
  the obligation; trig with parameters keeps its sentence); the normalization; `FQ k` as text; tower elements to U1's
  `Expr` with **markers** for the parametric coefficients, printed by U1's printer and replaced afterwards (a
  coefficient `1/D` prints as a division by `D`: `exp(a·x)/a`).
- `Tool/Run.lean`, `paramOutcome`: `runE (towerBuilderFQ k) repCanon true` on the normalized input; `viaP` and
  `ranAbs` print. Root sums (D4) and the shapes with new constants (`ranGen`, `ranRel`, the witness forms) say "has an
  elementary antiderivative … this version cannot print it yet" for now.
  - Status line, decision 5: "Proved in Lean for a treated as a symbol; checked numerically at sample values of a
    (including a negative one). Excluded: a = 0." Readings `rParamInt`/`rParamNE` (`integrateE_sound`; `runE` is
    `integrateE` with the `dyn` run parameters).
  - D5: the excluded values are the zeros of every parametric coefficient's denominator (one parameter: rational
    roots, a factor without one as an equation; several: each denominator `= 0`). Each rational one is re-run on the
    substituted input (depth ≤ 2): "At a = 0: x".
  - D7: the printed formula against the integrand, with the parameters replaced by the benchmark's values and by the
    negative set (`DispCheck.check`); a failure hides the formula.
  - `notElementary`: decision 5's line, then §8.1's tried values (−3…5, ±1/2) where the answer is elementary.
- **Rule 14** (expected answers changed; no `integral`↔`notElementary` flip): `x^n` and `a*x^2` were refused
  (symbolic constants not supported) and are `integral` now (`Test/Adr70U1.lean`, `Test/Adr70Variable.lean`); the
  refusal pins use `a*sin(x)` (trig with a parameter, still refused) instead.
- First outputs: `x^n` → `x/(n + 1)·x^n` (to be written `x^(n+1)/(n+1)`), excluded `n = -1`, "At n = -1: log|x|";
  `exp(a*x)` → `exp(a·x)/a`, "At a = 0: x"; `exp(a*x)*exp(b*x)` → `exp((a + b)·x)/(a + b)`, excluded `a + b = 0`;
  `x^n*exp(x)` → not elementary, with n = 0…5 listed.

**Piece 2 (2026-12-18): D4 root sums, display, D5's undefined values, tests, benchmark samples.**
- **D4, step 1:** a root sum whose `R` splits over `FQ k` (`rootsFQ`, each root verified) is the logs `α·log|S(α)|`:
  `1/(a*x+b)` → `log|x + b/a|/a` ("At a = 0: x/b"), `1/(x^2-a^2)`, `1/(x*(x+a))`.
- **D4, step 2 (decision 3, restricted):** a quadratic factor with roots `p ± iβ`, `β ∈ FQ k`, and `S(p + iβ) = P + iQ`
  with `Q` constant in x (its tower derivative is 0): `p·log(P² + Q²) + 2β·arctan(P/Q)`. `1/(x^2+a^2)` →
  `arctan(x/a)/a` ("At a = 0: −1/x"); `1/(x^2+2ax+a^2+1)` → `arctan(x + a)` (arctan's oddness moves a leading minus to
  the coefficient). Otherwise no arctangent form is printed (the lead's control).
- **D4, step 3 (decision 2):** the others are written `Σ_{R(α) = 0} α·log(S(α))`, with the sign note for a quadratic
  ("The explicit form depends on the sign of a: logarithms when a < 0, an arctangent when a > 0. This version writes
  it as a sum over the roots."; `a·b` when the discriminant is `q·(ab)^{±1}`) and a general note from degree 3. D7 for
  these: the explicit part's central difference plus `Σ α·Log(S(α, x+h)/S(α, x−h))/(2h)` over `R`'s numerical roots
  (Durand–Kerner) at the sample, against the integrand; no branch choice is involved. It passes at both samples,
  including the negative one, where the roots are real for `1/(x^2+a)`.
- **Display:** `x·x^m` is merged to `x^(m+1)` (the marker table keeps each value, so `m + 1` is exact): `x^n` →
  `x^(n + 1)/(n + 1)` (the pin). A coefficient `1/D` prints as a division.
- **D5:** a one-monomial denominator in several parameters (`4ab`) gives each parameter `= 0`, re-run; integer content is
  divided out; the integrand's own undefined values (constant factors of an inverse's or a log's argument) are
  reported ("At a = 0 the integrand is undefined."), not re-run (the lead's control: `1/(a*x)`, `log(a*x)`).
- **Tests:** `Test/Adr70U5.lean`, §8.2's pins and controls (all pass).
- **Benchmark:** T-p08 and T-p14 gain the negative sample (`params2`), where the textbook's form and the tool's are
  checked too.
- **Deferred, recorded:** D6's plain-word hypotheses for the shapes with new constants (`ranGen`, `ranRel`, the witness
  forms) — they say "has an elementary antiderivative … this version cannot print it yet" (every probe input was
  `viaP`); the textbook shape `(1/a)·log|a·x + b|` for `log|x + b/a|/a` (they differ by a constant; both pass the
  check).

**Correctness runs (2026-12-18; `--time-limit 300`, times logged separately, not under the lock: the lead).**
- **Textbook benchmark (100):** the parametric row moved from 18 refused to **17 proved and 1 not elementary**, as §8.2
  predicted. All rows: 83 `integral` (81 re-verified by the benchmark, 2 sums over the roots checked by the tool), 1
  `notElementary`, 16 not answered (the radical and mixed classes, unchanged). The negative samples: T-p08's textbook
  form still matches as a complex function at `a = −3/4`; T-p14's does not; the tool's sums over the roots pass its
  own check at both samples.
- **CLI corpus (320):** 170 `integral`, 50 `notElementary`, 100 not answered; 163 re-verified, 7 skipped; 0 failures, 0
  lints. Against UR part 2 one verdict changed, as intended: R-exp-1063, `-x**E + exp(x)` (`E` a symbolic constant),
  was refused and is now `exp(x) − x^(E + 1)/(E + 1)`, excluded `E = -1` ("At E = -1: exp(x) − log|x|"), re-verified.
  No `integral`↔`notElementary` flip; every input without parameters keeps its verdict (conservativity).
- **Times** (1,160 calls): median 0.07 s; G-Exc13 reaches 300 s (known debt `2026-12-17-rootsumok-gexc13`); B-Exc2.2
  53–56 s (`2026-12-17-integratec-bexc22`).
- **For later (the lead, not blocking):** `∫1/(ax+b) dx` in the textbook shape `(1/a)·log|a·x + b|`.

### 24.8 The round trip: build log (2026-12-18)

Branch `adr70-rt`, from U5's head.
- `Tool/RoundTrip.lean`: the checks of §24.3, each taking the printer as an argument (so the tests run them on broken
  printers): `exactOk` (the exact form reads back to the same `Expr`), `displayOk` (the display agrees with the exact
  form numerically at sample points, both with `log u` read as `log|u|`, the display's real form; the two differ by
  imaginary constants only), `unicodeOk` (the Unicode display, through `asciiText`, parses to the same tree),
  `echoOk` (the echo reads back).
- `Tool/Run.lean`, `roundTrip`, in `run`: on every U1 answer printed from an `Expr` (no arctangents or sums over
  roots) and every echo. A failure shows the exact form with a note ("The simplified display failed the tool's
  internal print check, so the exact form is shown.") and a caveat: never an unchecked display. Parametric answers:
  the display against the exact form at both samples, and the Unicode display read back (inside `paramOutcome`).
- **Found by it:**
  - `t^2 dt`: the first draft compared a display in `t` with an exact form printed in `x`; both now use the input's
    variable.
  - The first draft compared only where every log argument was positive, so 12 corpus answers with several
    `log|…|` terms had fewer than three sample points and fell back (false alarms); now `log u` is read as `log|u|` on
    both sides.
  - **A real U5 bug:** the exact form of a division by a parameter printed `inva*exp(a*x)` (`--details`' checked form
    and JSON's `checked_form`; the display `exp(a·x)/a` was right): the marker replacement dropped the call's
    parentheses of `inv(…)` for an atomic coefficient. Fixed (parentheses after a function name are always kept);
    pinned in `Test/Adr70RoundTripCheck.lean`.
- **Tests** (`Test/Adr70RoundTripCheck.lean`): the tutorial's inputs and typical answers (none falls back; the exact
  form reads back; the echo reads back); **negative controls:** a printer dropping a subtracted difference's
  parentheses (`exp(x) − (x − 2)`) and one folding `-(2)` into `-2`, each shown to change the printed text and then
  caught; a display with a dropped minus sign caught.
- **CLI corpus (320):** 0 fallbacks, 0 echo failures, 0 failures; verdicts identical to U5's.
- **Also in this stage (the lead, 2026-12-18; cosmetic):** the Rioboo caveat says "over ℚ" when `d = 1` (not
  "Q(sqrt 1)"), and a checked form with a zero non-log part starts at the sum (`Σ…`, not `0 + Σ…`), seen for
  `1/(1+x^2)`.


### 27.9 Scheduled: the conditions line on F3's verified Sturm sequences (the lead, 2026-12-18)

ADR 0071 F3 is on `main`: verified Sturm sequences (`sturmSeqC`, proved equal to Mathlib's) and complete real root
isolation (`isolate`, `isolateIcc`). The tool's own Sturm code (`Tool/RealRoots.lean`: `sturmA`, `countReal`, used by
the conditions line through `ratAlwaysPos` and `realZeros`) switches to them **in a stage after U6**. H-deg29 (11.9 s,
known debt `2026-12-17-sturm-hdeg29`, mostly these Sturm sequences) is measured before and after.

## 28. Stage UW-preview: the tool in the browser, ahead of UL/UN (the lead, 2026-12-19)

### 28.1 The decision (the lead, 2026-12-19)

A preview web page, ahead of UL and UN, so the tool can be used without a one-hour build: the Lasm browser bundle
from current `main` (the spike's recipe, §26.4), run in a Web Worker; a simple page (input box, the answer in the
tool's Unicode text, its status line, a few clickable examples, a Stop button, a link to the repository), clearly
labelled "preview"; hosted on GitHub Pages under the CertiRisch organization; with the native-vs-wasm parity check on
the benchmark. The full UW design (§26.1: transcript, sharing, KaTeX) stays for later. Plan approved as proposed:
- **Hosting:** a separate repository, `CertiRisch/certirisch.github.io` (the organization's site,
  <https://certirisch.github.io/>), holding only the built site, so the wasm never enters the source repository's
  history or its publish pipeline. Its own deploy key, `~/.ssh/id_ed25519_certirisch_web`, alias
  `github-certirisch-web`, write access to that repository only.
- **The banner:** "Preview: an early web build of CertiRisch. Answers are the same as the command-line tool's; the
  formal guarantees are described in the repository."
- **A 60 s limit** per run (the worker is terminated), and Stop.
- **The parity check is the pre-publish gate**, run by `web/publish_web.sh`, which pushes only after a typed
  `publish <sha12>`. Making it a CI check stays trust-base work for full UW (§26.4).
- **The tool's current JSON schema on `main`** (schema 3, §27).

### 28.2 What was built (branch `uw-preview`)

- `web/`: the page's own Lake project. It requires CertiRisch by path and shares its packages (`packagesDir`); its
  manifest inherits the root's pins unchanged. `main`'s `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`
  are unchanged, and `build_web.sh` checks that they are byte-identical in the build copy. Lasm's library is added
  only in the copy (`lasm editor`).
- `web/Preview.lean`: reads the input through Lasm's `flags` and prints one JSON line: `result`, the structured result
  exactly as `certirisch --json` prints it (`Outcome.toResult "cli"`), and the core's own layouts of it, `text`
  (`Result.toText .unicode`) and `details` (`Result.toDetails`). The page renders these and composes no
  mathematical wording (§27); its own words are about running (Loading, Running, Done in, Stopped, the limit).
- `web/site/`: `index.html`, `page.js`, `style.css`, the logo (128 px, from `assets/certirisch-logo.png`), and
  `worker.js` (one fresh Lean instance per query, as in the spike). Examples: the tutorial's eight inputs and
  `sqrt(1 - x^2)`. The input goes in the address bar (`?q=`), so a link opens with that integral. Links: the
  repository, LICENSE, NOTICE, THIRD_PARTY_NOTICES, and Lasm's notices (`THIRD_PARTY_NOTICES-lasm.txt`, shipped
  with the build; no LGPL code, no GMP).
- `web/build_web.sh COMMIT`: an isolated copy of the commit (packages copied, never linked), the native
  `certirisch` built from the same commit (the parity reference), the Lasm browser build, and the site assembled
  with `build.json` (the commit and its date) and every file's SHA-256.
- `web/parity/`: `compare.py` (inputs: `corpus/textbook.json`'s 100 and `docs/tutorial.md`'s 8; the native answers,
  each in its own process with `--time-limit 0`; the comparison and the negative controls) and `parity.mjs`
  (headless Chrome: the built site's own `worker.js` and wasm over the 108 inputs, 300 s per query; then the page:
  an example button, Stop, the worker restarting).
- `web/publish_web.sh SITE NATIVE WASM`: needs a TTY, refuses under CI, re-runs the parity comparison and checks it
  is of this site's commit, clones the site repository fresh, shows the change, and pushes one fast-forward commit
  after the typed `publish <sha12>`.

### 28.3 First results (2026-12-19, built from `main` 68fa3bbf plus `web/`)

- **Lasm build:** 16 min 33 s (C generated for every module afresh: the new project). Output: `app.<hash>.js` (64 KB)
  and `app.<hash>.wasm`, 7.7 MB (1.6 MB gzip, 0.96 MB brotli; the spike's was 3.9 MB, before U4–U6).
- **Parity (headless Chrome 155): 108 of 108 answers equal** to the native build's: the whole schema-3 JSON, the
  text and the details. The page: the first example button gave the native text, Stop stopped a run, and the worker
  restarted. **Negative controls: 5 of 5 flagged** (a changed antiderivative, a flipped verdict, a dropped note, a
  changed rendered text, a removed answer).
- **`build_web.sh` end to end** from the branch head `f2ccec75`, in a fresh copy: 15 min 55 s; **byte-identical**
  wasm and JS to the first build (`app.41a7092f3d15.wasm`, `app.80e2ba33d4c0.js`: Lasm's release profile is
  reproducible). Parity on that site, against the native `certirisch` built from the same commit: 108 of 108 equal,
  the page checks ok, 5 of 5 controls flagged.
- **Times in the browser** (including each query's fresh instance): median 81 ms; the slowest T-l05
  `1/(x*log(x))` 102 s, then T-t12 and T-t14 0.8 s. Only T-l05 passes the page's 60 s limit (known debt
  `2026-12-17-interval-taylor-exact-sums`; the fix is queued with the optimization session).

### 28.4 Known limits of the preview

- The wording is the command line's: the notes say "--details for the theorem" and the refusal's examples are
  `certirisch '…'` commands, since the page renders the `cli` front end's result. A `web` front end's wording is a
  core change (§27) for full UW.
- No transcript, sharing, LaTeX or history (§26.1, later).

### 28.5 The REPL page, at `/repl/` (the lead, 2026-12-19)

The lead asked for a second page that resembles the CLI REPL (a floating header, a floating `∫` prompt at the bottom,
the output on a scrolling page, the GitHub avatar, the project's banner on load); then, after first placing it at
the root, for the simple page to stay at the root and the REPL to be at `/repl/`, linked from the simple page's
footer, and for the simple page's header to show the avatar too (no header links: the lead). Built on branch
`web-repl`:
- `web/ReplPage.lean`: every line goes through `Repl.step`, the terminal REPL's own logic, so commands, history,
  `!n`, `:details`, `:json`, `:as`, `:about` (with the full logo, as on a terminal), `:license`, `:help` and the
  answers are the CLI REPL's, word for word. The REPL's state (toggles, history, the last result, which has its own
  JSON) travels with each request, since every query is a fresh Lean instance; nothing is re-evaluated. The banner
  is `Coverage.bannerText` beside the avatar (the CLI's default), `:tutorial` is `Repl.tourText` with Enter between
  examples, and the stop message is `Content` `stopped`. The page composes no wording (§27).
- The page: ↑/↓ history, Esc stops (the 60 s limit too), and the last integrand (not commands) in the address bar's
  `?q=` (`replaceState`), so the URL shares it; opening a `?q=` link runs it. `:quit` starts a fresh session (a page has
  nothing to quit). The LaTeX offer is shown, not yet asked.
- Each page has its own Lasm bundle (the REPL's wasm is 8.0 MB, 1.6 MB gzip); `build_web.sh` builds both.
- **Parity, extended:** every input as a one-line REPL session, and a scripted 21-line session, against the native REPL
  (`certirisch --time-limit 0`, standard input not a terminal); the REPL page's banner, a typed answer, the `?q=` URL
  and Esc. Result on the test site, in the final layout (the REPL bundle from `ReplPage.lean` at `main` 8c28329884ad's sources): **108 of
  108** simple-page answers and **108 of 108** REPL replies equal, the **session equal**, both pages' UI checks ok,
  **7 of 7** negative controls flagged (the five before, a changed REPL reply, a changed session output).
  `publish_web.sh` now requires the REPL reference as well.

### 28.6 Versions for public previews (the lead, 2026-12-19)

**Why:** every build said `3.0.0-dev`, so users could not tell public updates apart, and the private commit hashes
the web page showed differ from the public ones. **The scheme** (proposed by the main session at the lead's request,
implemented for the second public push):
- `Tool/BuildInfo.lean`'s `version` is `3.0.0-preview.N`, N counting the public pushes, set in a small commit on
  `main` before each push (the first: `3.0.0-preview.1`). SemVer orders `3.0.0-dev` < `3.0.0-preview.1` < … <
  `3.0.0`. A preview's stamp says "preview" (`BuildInfo.isPreview`), not "development build".
- Shown in `:version` and `--version` (`CertiRisch 3.0.0-preview.1 (preview) · Lean … · Mathlib …`), the REPL banner,
  `--json`'s `tool`, the web REPL's banner, the simple page's footer (`build.json`'s `version`, from
  `Tool/BuildInfo.lean`, replacing the private commit), and the site repository's commit message.
- `CHANGELOG.md` at the root: one entry per preview.
- Between pushes, `main` keeps the last preview's version; the next push's bump makes the published commit's version
  new. **Proposed, for sign-off:** a `verify_public.sh` check that `CHANGELOG.md` has an entry for the version in
  `Tool/BuildInfo.lean` and that the version differs from the current public `main`'s, so a push cannot go out
  without the bump.

### 28.7 The terminal test's 72-column case (2026-12-19)

**Failure.** `Test/Adr70Tty.lean`'s case "72 columns: the image shrinks to 8 rows to fit beside the text" failed in
two gates on 2026-12-19 (general curves `717b43d7`, analytic `3f77fee0`; both attempts of each run).
**Cause: not timing.** The case assumed the banner's longest line is 52 columns, the first line
`CertiRisch 3.0.0-dev · Lean 4.35.0 · Mathlib v4.35.0`. §28.6 made it `CertiRisch 3.0.0-preview.1 · …`, 58
columns. Banner lines are never wrapped, and the picture goes beside them only if 2 + image + 2 + longest fits
(`Tool/Banner.lean`, `startText`). At 72 columns that leaves 10 image columns, less than the smallest image, 6 rows
of 20 px = 12 columns, so the banner correctly stacks. The failure reproduces outside any gate, on every run, with
the binary built from `main` f41956996f19 (`scripts/check_repl_tty.py ~/scratch/uwp/certirisch-f41956996f19`).
**Why preview-version's own gate passed.** Its record (`4037239a`) skipped the Lean lanes, including every `Test/`
file: the lanes' path rule lists `Risch/ Test/ Scripts/ Examples/ …` but not `Tool/`, and that merge changed only
`Tool/` among Lean files. The next merges that changed `Risch/` ran the test and met the failure. (A run outside the
gate passes when `.lake/build/bin/certirisch` was linked before the version change: `lake build Test.Adr70Tty` does
not relink the executable. That fits the report "passes outside the gate", but this session cannot confirm it.)
**Fix (test only; the program's behaviour is unchanged).** `scripts/check_repl_tty.py` measures the longest line
from the program's own stacked banner (`banner_longest`, counting columns as `colWidth` does) and runs the case at
2 + 16 + 2 + longest columns. **Expectation unchanged:** an image of 8 rows of 20 px (sixel header `"1;1;160;160`),
text at column 20 (`ESC[20C`), terminal settings unchanged. Only the terminal width changes, from a fixed 72 to
the measured width + 20 (78 today). **Added:** a boundary case one column narrower, which must shrink to 7 rows
(`"1;1;140;140`, `ESC[18C`, and no 160 px image); a check of `banner_longest` on a made-up output (5 columns; 0
without an image), so the measured width cannot silently be 0. Rule 14: no `integral`/`notElementary` answer is
involved. **Repeat run:** 20 runs of the fixed check on that binary (`~/scratch/tty/repeat-20.log`), recorded in the
merge message.
**Open, for the lead (trust base):** the Lean lanes' path rule omits `Tool/` (and `web/`'s Lean files), so a merge that
changes only the front end runs no `Test/` file. The proposed change, for sign-off: add `Tool/`, plus the `.lean`
files the tests run, to the rule's path list in `scripts/ci_local.sh`.

### 28.8 Web page: width, share links, Chebyshev's integral (the lead, 2026-12-19)

- **Width.** The simple page measures its output box in monospace characters (a hidden 100-character probe in the
  box's font, less the box's padding and border) and passes it as the line width: `web/Preview.lean` reads
  `{"input": …, "width": w}` (a plain input string still means width 100), clamped to 20–100 as the new
  `certirisch --width N`. On a resize or rotation it re-runs the last query at the new width when that run took under
  2 s. `pre` is `white-space: pre; overflow-x: auto`, so the browser never re-wraps the core's lines. The REPL page
  is unchanged (the lead: "the repl is fine as is").
- **Share links.** Both pages write `?q=` with `encodeURIComponent` (`%20`), not `URLSearchParams`' form encoding
  (`+`). Reading uses `URLSearchParams`, which takes both. The reported misreading of `+` links did not reproduce on
  the live site in headless Chrome (both encodings of Chebyshev's link read exactly and answer).
- **Chebyshev's integral** and the variant `(x + 1)/√(x⁴ + 10x² − 96x − 71)` (proved not elementary, 205 ms native)
  are named on the page, in the tutorial (non-tour examples, so parity covers them) and in the README. The variant is
  described as what it is (the lead, 2026-12-19): Chebyshev's integrand plus `1/√(…)`, a first-kind term, which is
  why it is not elementary (the residue-free part), not a torsion failure. The one-constant changes to the radicand
  (−70, −72, −73, 9x², 11x², −95x, −97x, +71, −10x²) all reach the 120–240 s limits: known debt 2026-12-19-chebyshev-pell.
- **Parity** adds: every input laid out at width 40 through the worker against `certirisch --width 40`; the page at
  1280×800 and 360×740 opened by Chebyshev's link in both encodings (input read exactly; the text shown equal to the
  core's layout at the width the page measured; `white-space: pre` and `overflow-x: auto`, since a factor the core
  cannot break, such as Chebyshev's 70-column log argument at width 40, scrolls rather than re-wraps; a `%20` share
  link), with four controls (text not at the measured width, re-wrap allowed, a `+` share link, a misread input) and
  a width-40 text control.
- **Docs:** `sqrt(u)`, `u^(1/3)`, √u and ∛u mean the principal root, defined only where u > 0 (F1-E2: `DExpr.log` and
  `rpow` need a positive argument); a real odd-root input is a later item (after the display ADR).

### 28.9 Constant radicands, messages in the input's terms, the web pages' examples (the lead, 2026-12-19)

- **Constant radicands are evaluated before any reading** (`Syntax.foldConst`, in `parseD`; "Read as" keeps the input
  as typed through `parseRaw`): a root or fractional power of a constant whose value is an exact rational becomes that
  rational. Old → new (rule 14; no `integral`/`notElementary` flip, only `notAnswered` → `integral`):
  `√0`, `x·√0`, `0^(1/3)`, `(1 − 1)^(1/2)`: "Not answered. The integrand is undefined for every x: log(0) divides by 0 or
  takes the log of 0 everywhere." → `C`; `√4` → `2x`, `x·4^(1/2)` → `x²`, `8^(1/3)` → `2x`, `(9/4)^(1/2)` → `(3/2)x`
  (were "… brings in the logarithm of a number …").
- **Other constant roots** are refused in the input's terms (`Unsupported.constRoot`, `Explain.constRoot`, the term in
  Unicode): `√3` "is a root of a number that is not an exact power…"; `(−8)^(1/3)`, `√(−4)` "is a root of a negative
  number, which is not read as a real number here (u^(1/n) means the root for u > 0)"; `0^(−1/2)` "is a negative power
  of 0, which divides by 0". The lead's request that `√3` stay a constant is open: a claim proved for a symbol `s` is not
  a claim about `√3` (which satisfies `s² = 3`), so it waits for the lead's decision on its wording.
- **Undefined everywhere:** `culprit` names a radical as typed (`√(x − x)`), not its internal `log(x − x)`; the message
  is "The integrand is undefined for every x: √(x − x) is not defined at any point." (was "… log(x − x) divides by 0 or
  takes the log of 0 everywhere.").
- **The web front** (`toResult "web"`, `web/Preview.lean`): a refusal carries `refusal.inputs` and `inputs_label`
  (the page shows them as buttons that run them) and no `certirisch '…'` line, and no `--time-limit` hint; parity runs
  the native side with `--internal-front web`, and checks the buttons, that a click runs its input, and that the text
  has no shell command. The REPL page keeps its own plain-input examples.
- **Tests:** `Test/Adr70ConstRoots.lean`: the evaluations, the refusals, "Read as", a scan of 22 refused inputs for
  internal forms (`log(`, `exp(` unless typed; `θ`, `Lvl`, `FQ`, `κ`, `t1`, `logOdd`, `ExprK`, `QI`) with negative
  controls, and the web front's examples with the command line's as control.
### 28.10 ADR 0073's wording in the tool (the lead's approved plan, 2026-12-19)

- **The producer** (untrusted): moved from `Test/LocReal.lean` into `Tool/LocWit.lean` (`Risch.Loc.Prod.produce` and its
  request mirror `colT`/`colTower`/`colAll`); the test imports it, so there is one copy (the lead told the analytic
  session).
- **The wiring** (`Tool/Run.lean`, `locNoteOf`): on U5's `.viaP` `integral` path, `w := produce T top c`; if
  `checkDAll w T top c` (sound by `checkDAll_sound`, LOC-T4), the status line is ADR 0073's claim with the factors from
  `conditionFactors` (re-checked factoring) in the user's letters (`Param.spText`), followed by the numerical-check
  clause; the main reading becomes `rLocReal` (`Risch.Loc.loc_real`, with `checkDAll_sound` and
  `loc_real_nonvacuous_of_check`) and the symbolic reading moves to "also proved". Otherwise the former line stays word
  for word. Old → new (rule 14: wording only, no verdict changes), e.g. `1/(x² + a²)`: "Proved in Lean for a treated as
  a symbol; checked numerically at sample values of a (including a negative one). Excluded: a = 0." → "Proved for all
  parameter values with a ≠ 0; values with a = 0 are not covered by this proof. Checked numerically at sample values
  of a."; `x/(x² + a)`: "… Proved for all parameter values. Checked numerically at sample values of a."
- **The guarantee** (ADR 0073: zeros of the exclusions are "not covered by this proof", never failures): no `integral`
  answer's text, details or JSON contains "fail" or "except". The `notElementary` answers' standard sentence "proved,
  not a failed search" predates this change and is not ADR 0073's claim, so the guard covers the `integral` answers.
- **Regression** (2026-12-19, `~/scratch/paramne/regress.json`): the 502 parametric inputs (the benchmark's `T-p*` and
  the parametric corpus) through `main`'s binary and this branch's: **0 verdict changes**; all **53** `integral` answers
  carry ADR 0073's claim; the added time per answer median 0.000 s, maximum 0.209 s (the plan's stop: 0.5 s).
- **Changed test expectations** (rule 14; wording only): `Test/Adr70U5.lean`'s pins "Excluded: n = -1." (`x^n`),
  "Excluded: a = 0." (`exp(a*x)`, `1/(x^2-a^2)`, `1/(a*x+b)`) and "Excluded: a + b = 0." (`exp(a*x)*exp(b*x)`) now read
  "values with n + 1 = 0 are not covered", "values with a = 0 are not covered", "values with a + b = 0 are not
  covered"; the status-line pin ("treated as … checked numerically at sample values", main reading
  `Risch.S2b.integrateE_sound`) now reads "Proved for all parameter values … Checked numerically at sample values", main
  reading `Risch.Loc.loc_real`. The special answers ("At n = -1: log|x|", "At a = 0: x/b", …) are unchanged.
- **Tests:** `Test/Adr70U5Loc.lean` (all 27 `integral` answers of U5's 32 get the claim, the 5 `notElementary` keep
  their text; pins `1/(x² + a²)`, `x/(x² + a)`, `1/(a·x² + b·x + c)`; the readings; a forged witness, `D[0] := 1`, gives
  no claim while the honest one does). `coverage.json`'s parametric entry names `Risch.Loc.loc_real`
  (`Test/Adr70CoverageNames` imports `Risch.Loc.Real`).

### 28.11 Parametric `notElementary` headlines, part (1) (the lead's approved plan, 2026-12-19)

- **The decision** (the lead, 2026-12-19): the scan first, then (1) the qualified headline, then (2) the `x^n·exp(x)`
  family theorem (ADR 0074, later); no other families. The wording is "For symbolic n" with the explanatory note.
- **What changes in §8's decision 5 for `notElementary` answers** (the change to a recorded decision the lead asked to
  be recorded; D7's numerical checks and §8.1's small values are unchanged in part (1)):
  - **Headline**, old → new: "∫ x^n·exp(x) dx is not an elementary function." → "For symbolic n, ∫ x^n·exp(x) dx is not
    an elementary function." (several constants: "For symbolic n and b, …").
  - **Note**, old → new: "Proved in Lean for n treated as a symbol; particular values can differ." → "Proved in Lean
    for n treated as a symbol (no polynomial relation over ℚ, such as n = π); particular values can differ."
  - **JSON:** `headline.qualifier = "symbolic"` and `headline.qualifier_text = "For symbolic n"`; both absent (`null`)
    on every other answer. The text front ends (CLI, REPL, web) render the headline only through `Result.toText`.
- **Why** (§8's specialization finding): the readings quantify over injective `κ : FQ k →+* ℂ`, so they hold exactly
  for values with no polynomial relation over ℚ; an unqualified headline read as a claim about every value, and three
  inputs list integral particular values below it.
- **The code:** `Outcome.symbolic` (the parameters, set only in `paramOutcome`'s `notElementary` branch);
  `Outcome.toResult` sets the qualifier; `Result.toText` prefixes `qualifier_text ++ ", "`; `Explain.paramNE`'s note.
- **Scan and regression** (2026-12-19, `~/scratch/paramne/scan2.py`, `scan2.json`): the 502 parametric inputs through
  `main`'s binary (`dbd4cc59`) and this branch's: **0 verdict changes** (integral 53, notElementary 93, notAnswered 356
  on both); all **93** `notElementary` answers are parametric and all 93 carry the qualifier (0 before); **0** other
  answers carry it. Three list integral particular values: `T-p02` `x^n·exp(x)` (n = 0, …, 5; part (2)'s family),
  `P-3.4-75` `log(1 + b/x)/x` (b = 0) and `P-3.4-762` `log((a + x²)/x²)/x` (a = 0). (The morning's scan on
  `f4195699` had 99 `notElementary` answers; `main`'s binary has 93 today, the same on both sides here.)
- **Changed test expectations** (rule 14; wording only, no verdict change): `Test/Adr70U5.lean`'s pin "Proved in Lean
  for n treated as a symbol; particular values can differ." (`x^n*exp(x)`) now checks the qualified headline and the
  note's new first half.
- **Tests:** `Test/Adr70ParamNE.lean`: U5's five `notElementary` inputs have verdict `notElementary`, qualifier
  `symbolic`, a headline starting "For symbolic "; the pins "For symbolic n, ∫ x^n·exp(x) dx …" and "For symbolic n and
  b, ∫"; the note; **control** `exp(x^2)` (no constants): no qualifier and the plain headline.

### 28.12 Preview.2: the publish record (2026-12-19)

- **What is published:** private `main` `bc808cd9` (merge `a56e7b1` of `credit-line`: version `3.0.0-preview.2`, the
  credit line; after the ADR 0073 wiring `2ff76dd` and headline part (1) `1f30cab`). The references work is tabled (the
  lead) and not in it.
- **The repository:** `prepare_public.sh` and `verify_public.sh` into `~/scratch/publish-20261219-pv2`: public `main`
  `3387fccd9fc3…`, all 30 checks ok (no PDF in the history, gitleaks clean with its planted-token control, determinism:
  the repeat run gave the same public `main`, fast-forward of the public `main` `9f3bfca0` by 187 commits). Manual runs
  needed `FILTER_REPO` and `GITLEAKS` set to the daily job's paths and `bash` for `verify_public.sh`
  (queued fix, the lead, 2026-12-19).
- **The site:** `web/build_web.sh bc808cd9` → `~/scratch/uwp/site-bc808cd9aceb`. The first build stopped at
  `lasm build Preview.lean` with exit 1 and no message (as the optimization session had seen); the rerun built it.
- **The checker came from branch `parity-stopfix` (`43eff218`), not from `bc808cd9`** (the lead's route A,
  2026-12-19). `bc808cd9`'s `web/parity/parity.mjs` failed on two stale page checks, after every answer ran:
  1. the Stop test's input `1/(x*log(x))` (T-l05) finishes in 0.27 s in the browser since the Taylor fix (`dbd4cc5`),
     so Stop had nothing to stop and the page never returned to "Ready.";
  2. the refusal-buttons check used `foo(x)`, a `needsInput` refusal, which shows no example buttons by design (since
     2026-12-15; the check was added with §28.9 and had not yet run against a built site).

  `43eff218` uses `sin(2x)^2*cos(x)` for Stop (failing loudly if it finishes before Stop) and `abs(x)` for the
  refusal. `compare.py` is unchanged from `bc808cd9`. The site's files are the same whichever checker ran.
- **Parity (the official files `~/scratch/uwp/{native,native-repl,wasm}-bc808cd9aceb.json`):** 110 of 110 answers
  equal (whole JSON, text, details, text at width 40), the REPL replies and the 21-line session equal, the page checks
  pass (example button, Stop, refusal buttons, layout at 1280×800 and 360×740 with both `?q=` forms), all 12 negative
  controls flagged: "parity check: PASSED".
- **Browser times:** T-l05 0.27 s (97 s before the Taylor fix); Chebyshev's integral 0.24 s, its first-kind variant
  0.08 s; the slowest of the 110 0.81 s.
- **Publishing:** the lead runs `web/publish_web.sh` and `notes/pre-release/publish_public.sh` (typed confirmations);
  `parity-stopfix` is gated afterwards.

### 28.13 Preview.2 withdrawn and the pages back to Preview.1's design (the lead, 2026-12-19)

- **What happened:** the lead published Preview.2's site (`85cdf6c` in the site repository, byte-identical to the
  tested build `site-bc808cd9aceb`) and reverted it (`0e9514c`), and cancelled the repository publish: nothing of
  Preview.2 is public. The page had grown text Preview.1 did not have (the credit paragraph, Chebyshev's paragraph with
  two inline buttons, refusal buttons); in a local run without cross-origin headers (as GitHub Pages) it worked, so what
  the lead saw was the clutter or a stale-cache mix of old and new files right after the deploy.
- **The design rule** (the lead, 2026-12-19): both pages exactly as Preview.1, with one addition, an example button
  for Chebyshev's integral. No explanatory text, no credit line (README only), no buttons in refusals. Keep the
  non-visual fixes (`%20` share links, the parity updates, the tool fixes) and the output-wrapping fix only if the page
  looks the same as Preview.1 otherwise.
- **The pages now:** `index.html`, `repl/index.html` and `repl/repl.css` are byte-identical to Preview.1's
  (`f41956996f19`); `style.css` differs in one line (`pre { white-space: pre; overflow-x: auto; …}`, the wrapping fix:
  the tool lays the answer out at the box's measured width, so the browser must not wrap it again; normal answers look
  as before, a line the tool cannot break scrolls, where Preview.1's CSS split it mid-term); `page.js` adds the width
  measurement and resize re-run, the `%20` share link and the button "Chebyshev" (tooltip: its input), and no longer
  renders refusal buttons. The core still sends the web front's `refusal.inputs` (non-visual; the page ignores them).
- **Parity:** the refusal check now requires the message only, no shell commands and no buttons, with two negative
  controls (a button in the refusal, a shell command in it). On the new pages over the Preview.2 build: "parity check:
  PASSED" (110 of 110, every control flagged).
- The CHANGELOG's Preview.2 entries for the credit line and the refusal buttons are corrected; the README keeps the one
  credit sentence; Chebyshev's story and its first-kind variant stay in the README and the tutorial.

### 28.14 Formula line breaking (the lead, 2026-12-19; built before Preview.2 at the lead's change of order)

- **The plan, approved:** a small Wadler/Leijen-style printer, not `Std.Format` (a prototype showed `Std.Format` has
  no column-relative indentation and no break that prints nothing when flat, so at 60 columns it ran past the width or
  left `√`'s argument dangling at column 57); stop at 1,100 lines.
- **The printer** (`Tool/Display.lean`, `Display.LB`): the printed formula is parsed into sums, products and
  bracketed groups; `parse` returns `none` unless the tree prints back to exactly the same text, and the callers fall
  back to the former breaking. Rules:
  - sums break before a term that does not fit, continuation lines aligned with the sum's first term;
  - a product that does not fit breaks before `·` (or `/`), aligned under its first factor, unless its next factor
    would not fit on a line of its own either and its first bracket's argument starts in the left half of the line
    (then it stays, broken inside that bracket);
  - a bracket's argument continues just after the opening bracket, or 2 past its factor's start when that leaves
    fewer than 16 columns;
  - **the lone-term rule** (the lead): no line holds a lone short term (≤ 12 columns) when the term before it can
    join it, applied from the last row up so that a row left holding one short term takes its predecessor's term in
    turn (at a phone's 36 columns, `− 80x³ + 27x²` and `− 528x + 781)`); `+ C` after a term spanning several lines
    keeps its own line (joining it would put the outer sum's last term inside `log|…|`'s last line);
  - the text after a bracket (its closer, and plain text up to the next bracket) is reserved on the bracket's last
    line only;
  - `formulaLines`: the right side after `lhs = ` (A) or on the next line indented 4 (B), by least overflow, then
    fewest lines, then fewest breaks inside brackets and products, then A; a left side too long for `lhs =` puts
    `= ` at the start of the right side's line.
- **Every output line within the width** (the lead: no horizontal scroll): `Result.toText` lays out the formula
  answer (`formulaLines`), the `Read as:` line and the `notElementary` headline (`affixLines`), word-wraps the
  refusal sentence and the hint, and `toDetails` now takes the width (the command line's `--width`, the REPL's, the
  web page's measured width) and wraps each value under its label (`Display.hang`; a word that does not fit moves
  left, and a dotted name or path wider than the line breaks after a `.` or `/`).
- **Pins** (`Test/Adr70LineBreak.lean`): Chebyshev's answer at 36, 38, 60, 80 and 100 columns, exactly; at 60
  `+ 3124x² + 10001` share a line (the lone-term rule), and a control shows the stranded `+ 10001` line does not occur;
  the former breaker's layout differs from the pin at 80 (the pins test the new printer).
- **Corpus checks** (2026-12-19, `~/scratch/fmtproto/check/Check.lean` over `~/scratch/fmtproto/pairs.json`: the 1,181
  radical answers of `~/scratch/c7a/routed-int.json` and the 105 formula answers of the 110-input parity set): at
  widths 38, 40, 60, 80, 100, **0** parse round-trip failures, **0** fallbacks, **0** lines wider than the width
  (none exempted), **0** answers whose text (without spaces) changed; the lone-term count (a line holding one short
  term of a sum whose line above, in the same sum, holds two or more) is 5, all inspected and all the check's own
  blind spot (it does not count `|…|` as a bracket, so it reads a term inside `log|…|` as a second term). The test file repeats the three properties on 21
  of them (the 15 longest and the cases found while building).
- **Changed test expectations** (rule 14; layout only, no answer changed): `docs/tutorial.md`'s Chebyshev example
  (checked by `Test/Adr70Tutorial.lean`) now shows the new layout at 100 columns; its former second line ran to 104
  columns, past the width.

### 28.15 Preview.2: published (2026-12-20)

This supersedes §28.12's commit: the Preview.2 of 2026-12-19 was withdrawn (§28.13), and `preview2-release` was
deleted (the lead's OK; `archive/preview2-release-abandoned`, `dc3dbc144`, stays on origin).
- **What is published:** private `main` `a41b3c24e`, which is the gate merge `3debea5` of `pv2-cache` (local CI
  passed in 27 min) and its CI record. Version `3.0.0-preview.2`.
  - Built since §28.13, all gated to `main` the same day: `pv2-main` (the exp display fix), `adr22-t2gcd`, `pv2-web`
    (the stage note, the 60 s texts, the web toolchain, the README), `pv2-curve` (the clause after `dx`, the
    Lemniscate and Abelian buttons), and `pv2-cache`.
  - `pv2-cache` brought the carry-over of hashed assets, the cached-page check, the opt-in stage note, the T0 and
    class C coverage text, the C7a one-line proof sentence, the non-x variable fix with the symbol guard, the `1/(…)`
    display fallbacks, and the AC4-MC README sentence.
  - Also in it from the other sessions: C7a milestone B, T0, class C `completeOn_MC` (C6c-7) and AC4-MC.
- **The repository:** the lead ran `publish_public.sh` with `~/scratch/publish-20261220-pv2` (prepared and verified
  by `~/scratch/pv2c.sh` from the same commit, `SRC_BRANCH=main`, `source_kind main`).
  - Public `main` is `20f8e71cb62a`, a fast-forward of `9f3bfca0` by 484 commits.
  - `verify_public.sh`: 31 checks ok, including no PDF in the history and gitleaks clean with its two planted-token
    controls flagged. The repeat run gave the same public `main`.
- **The site:** the lead ran `web/publish_web.sh`, and the site repository's `main` is `731d64c`.
  - It is byte-identical to `~/scratch/uwp/site-a41b3c24eb95` (`web/build_web.sh a41b3c24e` with `~/scratch/web-tools`:
    Lasm 0.11.0, Node 24.24.0), plus the four hashed files carried over from Preview.1: `app.4f0e584441e7.js`,
    `app.dc4fc350be99.wasm`, and in `repl/` `app.2999ab4dd25e.js` and `app.e23994f1f01a.wasm`.
- **Parity** (`~/scratch/uwp/{native,native-repl,wasm}-a41b3c24eb95.json`):
  - 126 of 126 answers equal, with the 12 C7a inputs and the two trig-gcd inputs among them. The REPL's 126 replies
    and its 21-line session are equal.
  - The page checks pass: the three named buttons (Chebyshev 0.05 s, Lemniscate 0.01 s, Abelian 0.42 s), Stop with
    the worker restarted, the refusal, the 60 s texts on both pages, and the layout.
  - Every negative control was flagged: "parity check: PASSED".
- **A returning visitor right after the publish** (the lead): a normal browser showed every answer as the old
  `certirisch '…'` refusal of a "LaTeX" input `{"input":…,"width":89}`. The cause was the cached old `worker.js`
  and `app.js` paired with the new `page.js`.
  - A hard refresh did not fetch the worker again, a private window worked, and it cleared on its own after about
    20 minutes.
  - `web/parity/cached.mjs` checked only an all-old cached set (old page, worker and app), never a new page with an
    old worker.
  - A quick `?v=` patch was considered and dropped once the cache expired (the lead). The fix (version tags or hashed
    names, a page–worker handshake, and tests of both mixed pairings with negative controls) is the first item of the
    next release (the lead, 2026-12-20).

### 28.16 Web pages: one release's files per page (design v0, the lead, 2026-12-20)

The fix for §28.15's returning-visitor failure. The live site sends `cache-control: max-age=600` on every file,
hashed or not (checked with `curl -I`, 2026-12-20).
- **Approved** (the lead): content-hashed names for each page's script, worker and stylesheet (`web/finish_site.py`,
  run by `build_web.sh`; the worker imports `app.<hash>.js` directly, so Lasm's fixed-name `app.js` stub is gone);
  `index.html` is the only unhashed entry.
  - **Carry-over** following the published `index.html` pages (`web/carry_over.py`), with Preview.2's fixed names
    kept once, its real `worker.js` among them.
  - **Handshake as the backstop.** The worker's first message is `{ready, build}` (or `{loadFailed, build}`, with the
    wasm fetched before `ready`); every reply carries `build`.
  - **The reload line** "CertiRisch has been updated. Please reload the page." (the lead's wording) on a mismatch, on
    a load failure, and on a missing page script (`onerror`). Never a run's answer or a browser error.
  - **The permanent `worker.js` stub** answers old-protocol pages with the line (the lead: yes).
- **Pairing tests** (`web/parity/pairing.mjs`, run by `publish_web.sh` before the push; replaces `cached.mjs`):
  - **T1:** the new page with Preview.2's and Preview.1's workers. Control: the handshake disabled; with Preview.1's
    worker it reproduces the "looks like LaTeX" failure.
  - **T2:** the old page with the new tree, with and without the carry-over. Control: no stub.
  - **T3:** an old `index.html` after a publish, with a real browser cache; and the `onerror` path. Control: no
    `onerror`.
  - **T4:** a tab open across a publish. Its Stop restarts the worker.
  - Each test ends in a correct answer or the reload line, on both pages.
- **Checked on a dev site** (the published build's app with the new sources, finished by `finish_site.py`):
  - parity 126 of 126, the REPL's 126 replies and its session, every page check and negative control;
  - pairing 23 of 23;
  - `publish_web.sh` end to end against a local bare copy of the site repository (`SITE_URL`), declined at the
    prompt.
- **Before the next publish** (the lead): screenshots of the reload line on both pages, and T1's control output.

### 28.17 Input reads what "Read as" prints: `r, where F`, `∛`, `∜` (the lead, 2026-12-20 and 2026-12-21)

- **`r, where F`.** The "Read as" line and the answers print a typed curve as `r, where F`; typed back, it was refused
  ("unexpected character '='"). Now one splitter, `C7a.whereParts?`, drops one comma (and spaces) before " where ",
  and every reader of the form splits through it (`typedOutcome?`, `Run.whereSplit`), so the CLI, the REPL, the web
  pages and the budgeted run agree. A `where` input the curve reader cannot take now gets its reason in the input's
  terms: a root or function in `r`, an unreadable part, or a curve that is not a polynomial equation in x and y.
  Before, it fell through to the usual run and was refused at the `=`.
- **`∛u` is the real cube root** (the lead, 2026-12-21: "as in calculus", `∛(−8) = −2`; `x^(1/3)` keeps its principal
  meaning; refuse `∛` if the lowering could not express a real odd root). §28.8 had left real odd-root input for later.
  - **The lowering expresses it exactly:** `∛u = u·(u²)^(−1/3) = u·exp((−1/3)·log(u²))` (`Syntax.cbrtE`). For real
    `u ≠ 0` both sides are `sign(u)·|u|^(1/3)`. The obligation is `u² > 0`, so only `u = 0` is excluded (as the
    principal reading excludes `u ≤ 0`). Nothing is read as principal, and no trusted definition changes: the run
    receives an ordinary `Expr`.
  - **Constants** fold to the real root when it is rational (`∛(−8) = −2`, `∛(1/27) = 1/3`, `realCbrt?`). An inexact
    one (`∛2`) is refused like `√3`.
  - **"Read as" shows which root was read:** `∛u` (stored as `cbrt(u)`, `cbrt` in ASCII), with the clause
    "∛ is the real cube root: ∛(−8) = −2". `u^(1/3)` prints as before, never as `∛`.
  - **Numeric checks** (DispCheck, C7a's branch check) evaluate `∛` as the real cube root on both signs.
  - **Also lowered** in the parametric reader (`Param.lean`) and the trigonometric one (`Trig.lean`), the same way.
- **`∜u` is the fourth root for radicands ≥ 0** (the lead): the same reading as `u^(1/4)` (obligation `u > 0`); "Read
  as" shows `∜`, with `(u)^(1/4)` in ASCII. A negative constant radicand is refused.
- **What the answers look like.** Correct, but not yet written with `∛`. The routes answer the lowered form, and the
  printed answer carries its radicand `u²`, expanded: `∫ ∛x dx = (3/4)·(((x²)^(1/3))²/x)⁴ + C`,
  `∫ x²·∛(1 − x³) dx = −(1/4)·((x⁶ − 2x³ + 1)^(1/3))² + C`. These are real for every `u ≠ 0`, and DispCheck checked
  them against the real cube root on both signs. Measured on 7 pairs (2026-12-21, `--time-limit 60`): the same verdict
  as the principal form on 6. On `1/(x·∛(x³ + 1))`, the form typed with ∛ is proved elementary but not printed (no
  printed form passed the check). The principal `1/(x·(x³ + 1)^(1/3))` prints its answer, but it is real only where
  `x³ + 1 > 0` ("y is not real on (−∞, −1)"). A follow-up for the display: print `(Q²)^(k/3)` as `(∛Q)^(2k)`
  (untrusted, with the usual check).
- **Tests:** `Test/Adr70ReadAsInput.lean`.
  - The splitter, the lead's input with and without the comma, and the "Read as" line pasted verbatim: the same
    verdict, and the "Read as" text reads back as itself.
  - The lowering of `∛` (and that it differs from `^(1/3)`'s), its obligation, its real values at −8 and 27, and the
    constant folds.
  - "Read as" and its clause, the Unicode and ASCII display, the REPL.
  - Refusals name `∛u` as typed, never the internal `(u²)^(−1/3)` (§28.9's rule).
  - `∜` as `^(1/4)`.
  - Negative controls: a second comma, a root in `r`, a non-polynomial curve, `∛2`, `∜(−16)`, and a name ending in
    `cbrt`.
  - The 49 test files that import `Tool` pass on the branch.
- **Round-trip scan** (2026-12-21; `~/scratch/readas/scan/`; untrusted). 525 inputs: the 123 parity inputs, 10
  `∛`/`∜`/`where` inputs, and 392 corpus integrands (a fixed-seed sample).
  - Each input's "Read as" line (Unicode, and `--ascii`) was fed back. The verdict was the same on every one.
  - The text read is the same, with two kinds of exception, both by design:
    - a typed curve's "Read as" keeps the input's own spelling (`3*y^2` or `3y²`), so the Unicode line reads back
      as itself, not as the ASCII form;
    - `∜u`'s ASCII line is `(u)^(1/4)`, the same reading.
  - **No "Read as" line contains tan⁻¹, |…|, π or ⌊…⌋** (and nothing in `Tool/` prints tan⁻¹): input that would need
    them is refused before "Read as". They appear only in **answers**: 84 of the 160 printed answers do not read back
    as input (83 use `arctan` or `|…|`, which input refuses as "not yet"; 1 uses `π` and `⌊…⌋`). Reading answers back
    is a separate question for the lead.
- **Docs:** the README's and the tutorial's note on roots. Both had said that `∛u` is *printed* for `u^(1/3)`, which
  the tool never does. CHANGELOG "Unreleased".

### 28.18 The readas follow-ups: `∛` answers printed with `∛`, plain refusals, one "Not answered." (the lead, 2026-12-21)

The lead's four decisions on §28.17's follow-ups.
1. **Answers to `∛` inputs printed with `∛`** (`Tool/CbrtDisplay.lean`, untrusted display code; target
   `∫ ∛x dx = (3/4)·x·∛x`).
   - **The run's own formula, rewritten.** With `t = ∛U` (the real cube root), every radical `(κ³U²)^(k/3)`
     (`κ > 0` rational) becomes `κ^k·t^(2k)`. That is exact for every real `U ≠ 0`: both sides are `κ^k·|U|^(2k/3)`.
     Each maximal algebraic piece is then reduced in `ℚ(x)[t]/(t³ − U)` (inverse through the norm) and printed with
     the highest power of `t` first. Logarithms, arctangents and constant roots are kept, with their arguments
     rewritten. A principal `U^(k/3)` is never rewritten.
   - **Failing that, the principal twin.** The input with `∛u` written `(u)^(1/3)` is run, and its printed formula
     is read on the real branch: `(κ³U)^(k/3) ↦ κ^k·t^k`. Its formula `F(x, y)` is an antiderivative in the function
     field of `y³ = U`, so on every branch of `y`. This is display only: the verdict and the theorem stay the `∛`
     run's.
     - The case: `1/(x·∛(x³ + 1))`. The run proves it, but its radicand-squared form, `(x⁶ + 2x³ + 1)^(1/3)`, failed
       DispCheck. Its rewrite is correct (high-precision derivatives match the integrand to within 4·10⁻¹², on both
       signs), but in doubles it cancels catastrophically near `x = 0⁺`: the log argument has a factor
       `t − t² + x³/3 = O(x⁶)`, computed from terms of size 1. The twin's formula passes, so the answer is now printed.
   - **Shown only if checked:** DispCheck against the input on both signs of `U` (3 sample points or more on each
     side that has any), and the Unicode round trip. Otherwise the earlier print stays. The earlier print becomes the
     proved form (`--details`, JSON `checked_form`). Inside C7a's `printChecked`, the rewritten form is tried first,
     then the original.
   - **Tests** (`Test/Adr70CbrtDisplay.lean`): `∛x`, `x·∛x`, `∛(x + 1)/x` (routed), `x²·∛(1 − x³)` (C7a) and
     `1/(x·∛(x³ + 1))`; the field arithmetic (`a·a⁻¹ = 1`, `t³ = U`).
     - Negative controls: three principal inputs never print `∛`; a principal radical is not rewritten outside the
       twin; the right shape with the wrong derivative (`(3/4)·x·(x²)^(1/3)`) is refused by the check.
2. **No answer read-back.** But forms the answers print are refused as input with a plain reason, never a parse
   error:
   - `tan⁻¹(x)`, `tan^-1(x)` and `tan^(-1) x` (any trigonometric or hyperbolic name with `^(−1)`) are read as the
     inverse, under that name: "Read as" shows `tan⁻¹(x)`, ASCII `tan^(-1)(x)`. They are refused by `notYetInput?`.
   - `⌊u⌋` lexes as `floor(u)`, which is refused the same way. `floor` is now a known name, so a printed answer's
     `⌊…⌋` reads back as an application: DispCheck evaluates it there. (`Test/Adr70U4c` caught the missing case.)
   - `arctan`, `atan`, `|…|` and `π` already were refused this way.
   - Parse-error controls: `exp^-1(x)` and `tan^-2(x)`.
3. **One "Not answered."** C7a's curve refusals dropped their own "Not answered:", which the headline already says.
   `Test/Adr65C7aTool` pins the new text.
4. **The LaTeX hint** suggests `∛(a)` for `\sqrt[3]{a}`; other indices still `(a)^(1/n)`.

### 28.19 Web pages: Back and Forward; the coverage rows for mixed towers (the lead, 2026-12-21)

- **Back and Forward.** Before this, the page updated the URL per integral with `replaceState`, so Back left the
  site. Now:
  - each submitted integral (Integrate or an example button; on the REPL, each integrand line) adds one history
    entry (`pushState`);
  - a keystroke, a command or a resubmission of the integral already shown adds none, and a shared `?q=` link
    replaces the page's own entry;
  - on `popstate`, the main page restores the input and shows the answer kept from this visit (by input and layout
    width), running it again only when there is none;
  - the REPL scrolls to the integrand's transcript entry and marks it (`.entry.current`, with
    `history.scrollRestoration = 'manual'`, since the browser's restoration overrode the scroll on Forward), running
    it again only when the page has no answer for it.
  - **The test** `web/parity/history.mjs` (run by `publish_web.sh` before the push), on both pages: three integrals,
    a resubmission, keystrokes (and on the REPL a command); the history grows by exactly three; Back twice gives the
    first integral's input and answer, Forward the second's; no run is asked again. **Negative control:** `pushState`
    disabled (the earlier behaviour) must fail on each page.
  - **Results on a dev site** (Preview.2's app with these sources, finished by `finish_site.py`): every check
    passed, and both controls were caught. The share-link form (`%20`) is unchanged.
  - The lead asked to see it locally before a release: screenshots in `~/scratch/webhist/shots/`.
- **Coverage rows** (`coverage.json`).
  - "Roots inside exp/log" is now `answers-some` for the library (`routeExpr6_sound`) and the tool: one radical whose
    curve has genus 0, through its rational parametrization; not at genus ≥ 1, nor with several radicals. Its example
    stays `exp(sqrt(x))`.
  - The exp/log row's condition points to that class instead of listing it as unanswered.
  - The README table is regenerated.
  - `decides` may follow if a completeness statement for genus-0 mixed towers exists. The lead is asking the GC
    session.
  - **The first gate failed** (record `a2962452`; not a time limit) on `Test/Adr70Gloss.lean`:
    - the new condition said "genus 0" without its gloss; it now follows the `algebraic` row's pattern ("in the
      jargon, … where integrals usually aren't elementary");
    - `:help`'s capability sentence, one class longer, wrapped "letters standing for unknown numbers" across two
      lines, so the gloss check no longer found it. The gloss is now a line of its own (`Content.helpGloss`).
    - My pre-gate checks had run only 4 of the test files that import `Tool`. All 50 pass after the fix.

### 28.20 Web pages: the wasm compiled as soon as the worker starts (the lead, 2026-12-21)

- **The change.** Both workers call Lasm's `preload()` as soon as they start: one streaming fetch and compile, cached
  for every `mount` of the worker. Lasm calls it by itself only where there is a `document`, which a worker has not.
  `ready` waits for the compiled module, in the worker; the page is not blocked, and a run asked for meanwhile waits
  as `pending`. A wasm that cannot load still ends in the reload line (`loadFailed`). This replaces §28.16's download
  before `ready`, which discarded the bytes.
- **What §28.16's prefetch cost** (found by this measurement): on a cold cache, the server served the wasm **twice**:
  the prefetch, then the app's own fetch for its compile. Preview.2 (published) and this change serve it once. That
  prefetch is on `main` but was never published.
- **Time to first answer** (`web/parity/ttfa.mjs`, under the gate lock; a cold cache per trial; an example button
  clicked as soon as it exists, or 5 s later; medians):

  | | Preview.2 (published) | `main` (§28.16) | this change |
  |---|---:|---:|---:|
  | localhost, click at once (5 trials) | 132 ms | 158 ms | 126 ms |
  | 20 Mbps / 40 ms, click at once (5 trials) | 4,487 ms | 8,614 ms | 4,461 ms |
  | 20 Mbps / 40 ms, click 5 s after load (3 trials) | 4,234 ms | 4,248 ms | **71 ms** |
  | `.wasm` requests served, cold load | 1 | 2 | 1 |

  The download (10.2 MB) dominates; the compile takes tens of milliseconds. A click at once still waits for the
  download. A click a few seconds later is answered at once.
- **Checks on the dev site:** the pairing tests, 23 of 23 (T1–T4 with their controls, the reload line); `history.mjs`
  on both pages, with both controls caught.

### 28.21 C7b in the tool: several radicals that merge into one (GC's wiring spec, the lead, 2026-12-21)

- **Where:** `Tool/C7b.lean`'s `outcome?`, in `Tool/Run.lean` after C7a's form 3 and before the milestone-3 refusal.
  `routeExpr6` stays first.
  - The probe (the budget's first pass) runs only C7b's trusted front end (`toXYm`, `prodM`, `checkSrcM`) and answers
    `pending`.
  - The run is `runC7bFull`, under C7a's budget mechanism.
- **Printing:** the answer is in `(x, w)`, `w^m = T`. It is printed with `w = q·∏ rᵢ^eᵢ` in the input's own radicals
  (`√b`, `b^(k/n)`, `∛u` and its powers), never as `T^(1/m)`. The substitution is exact for every choice of the roots
  (S4). It goes through C7a's `printChecked`: DispCheck and the round trip, and the `∛` rewrite of §28.18.
- **Text:**
  - the spec's two reading sentences ("for any choice of each root (in particular the principal roots; ∛ is the real
    cube root)");
  - "The interval reading is unavailable for this input.";
  - the readings `Risch.C7b.integrateMC_readsM` and, with a cube root, `Risch.C7b.cube_real`;
  - the merge (`w = …, w^m = T`) under `--details`.
- **The refusal** for dependent radicals is the spec's text without its own "Not answered:", which the headline
  already says (as in §28.18). The lead approved it.
- **Conservativity (the lead):** inputs `routeExpr6` answers today keep its answer, since it comes first.
  - These include products of square roots such as `√x·√(x + 1)`, `0·√x·√(x + 1)`, `√x + √(x + 1)` and
    `1/(√(x − 1)·√(x + 1))`. The spec's §5 listed some of them as C7b's.
  - So C7b's tool reach is its library reach minus what `routeExpr6` already answers. GC reports the two separately;
    the README and coverage use the tool figure.
- **A display fix found here** (`Tool/CbrtDisplay.lean`). The two-sided check of §28.18 now counts a side of `U`'s
  sign only where the integrand is defined. Before, with `√x` beside `∛x`, the side `x < 0` had no defined points, so
  the check failed and `∛x·√x`'s answer kept the internal `x·(x²)^(−1/3)`. Now it prints `(6/11)·x·(√x·∛x)`.
- **Results:**
  - `√(1/x)·√(x + 1)`: `integral`, printed in `√(1/x)` and `√(x + 1)`.
  - `∛x·√x`: `integral`.
  - `√(1 − 2x)·(3x + 2)^(5/2)·√(5x + 3)` and `√(x² + 1)·√(x² − 1)`: `notElementary`, 0.3–0.4 s.
  - `√x·√(4x)`: the dependent refusal.
  - `√x + √(4x)`: unchanged (not C7b's).
- **Tests:** `Test/Adr65C7bTool.lean`.
  - Guards: C7b's inputs never reach `toXY`; C7b's answers, readings, printing and refusal; 11 inputs pinned for
    conservativity (`routeExpr6` and C7a, routes and verdicts taken from `main`'s binary).
  - Negative controls: the dependent refusal, and a branch-dependent merge that never reaches C7b.
  - With the branch merged on a build of `adr65-c7b`: the 50 `Tool` test files, this file and GC's `Test/Adr65C7b.lean`
    all pass.
- **`adr65-c7b` at `5583a0bc8` did not build.** `Risch/C7b/Front.lean:1024`: `′` was used before `open scoped
  Differential`. The proof helpers were placed above the file's `open Polynomial CompPoly` and `open scoped
  Differential`. With those two lines moved to the top, the whole build passes (13,161 jobs, no `sorry`). That fix is
  GC's to commit, and was reported via the lead. This branch's tests ran on it, uncommitted.
- **Gate:** after C7b's own gate merges.
- **Update (2026-12-21): GC's fix and the reach.** `adr65-c7b` now carries the `Front.lean` fix (merged here; the
  local copy was dropped) and the signed trust-base package (`08a47f41b`). GC's tool reach (spec §6 (b), ADR 0065
  §28.46): of the 768 multi-radical corpus entries that `routeExpr6` and C7a do not answer, C7b decides 689 within
  300 s (685 within 60 s): 45 `integral`, 644 `notElementary`; it agrees with `routeExpr6` on all 531 entries both
  decide. README ("Not covered" and the algebraic paragraph), `coverage.json` (the `algebraic` row, citing
  `Risch.C7b.integrateMC_readsM`, checked by `Test/Adr70CoverageNames.lean`) and CHANGELOG use these figures, with the
  framing that most new answers are proofs of non-elementarity (the lead, 2026-12-21).
  - **Examples, checked on the built tool.** `∫ √(x² + 1)/√(1 − x²) dx`: not elementary. `∫ ∛x·√x dx =
    (6/11)·x·(√x·∛x) + C`. The draft's `∫ √x·√(x + 1)` is answered by `routeExpr6` (a numerically checked formula, in
    `√x` and `√(x + 1)`), not by C7b, so it is not the C7b example. The draft's dependent example `√(x²)·√x` is
    answered (`integral`, `(2/5)·x·(√(x²)·√x)`); `√(2x² + 2)·√(x² + 1)` is the one refused as dependent.
  - **Refusal texts for roots no route answers** (the lead, 2026-12-21: "the nested-root refusal names it plainly";
    "remove the stale 'until the planned front end (C7) is built'"; "check that no other Explain text still says roots
    aren't handled generally"). `Explain.radical` said "Integrals with roots or fractional powers of non-constant
    expressions are not answered by this version yet" for every `rootOverLog` report no route replaced, inaccurate
    since C7a. Three shapes reach it, so the text now depends on `Run.rootCase` (on the lowered expression):
    - nested (a radicand contains a root): "The integrand contains √(x + √x). Nested roots (a root inside a root, like
      √(x + √x)) are not answered by this version yet." The culprit is the outer root. When a `∛` is inside it, whose internal
      form `x·(x²)^(−1/3)` would show, the `∛` is named as typed instead ("∛x inside another root"; §28.9's rule,
      `Test/Adr70ReadAsInput.lean`);
    - roots with exp or log (`exp(x)·√(x³ + 1)`, `√x·exp(√(x + 1))`): "Roots together with exp or log are answered in
      many cases where there is a single root that a change of variables removes; this integral is not answered by
      this version yet.";
    - several roots that do not combine (`√(x³ + 1) + √(x³ + 2)`): "Integrals with several such roots are not
      answered by this version yet."; otherwise one root "in a form this version does not answer yet".

    `Explain.milestone3` now ends "can't reach this one from a typed formula yet". The other root texts in `Explain`
    name a specific shape (a fractional power of an exponential, a log of a root, a constant root), and the help and
    tutorial make no general claim. Guards: `Test/Adr65C7bTool.lean` (each shape, the inner-`∛` case, and controls:
    no text says "non-constant expressions", the nested sentence never reaches a non-nested input, the exp/log
    sentence never reaches one without exp or log); `Test/Adr70U1.lean` and `Test/Adr70Gloss.lean` take the case.
  - **Changed test expectation** (rule 14): the conservativity pin `x^6·(1 − x³)^(1/3)/((1 − x³)(1 + x³))` was
    `runC7a`, `notAnswered` (taken from `main`'s binary before the c7a-rootsum merge); it is now `runC7a`, `integral`.
    Why: c7a-rootsum (`834cdd2`, ADR 0065 §29.17) prints its sum over roots, so the proved integral is shown; `main`'s
    seed build at `834cdd2` gives the same. Not an `integral`/`notElementary` flip.

### 28.22 Preview.3's last changes (the lead, 2026-12-21)

- **"The printed formula was checked numerically against the integrand."** (`C7a.dispChecked`) on every answer whose
  printed formula passed `DispCheck` against the input, and only there: C7a's and C7b's `printChecked`, and a `∛`
  rewrite of the principal twin's formula (`CbrtDisplay.rewriteAnswer` returns a display only after `DispCheck` passed
  on at least one sign of the radicand). `Explain.provedCompact` is unchanged. Guards, folded into guards that already
  run their inputs (each extra run in the interpreter costs minutes): in `Test/Adr65C7bTool.lean`'s conservativity
  list, C7a's answers carry the line exactly when their display has no `Σ`, and the `routeExpr6` answers never do; C7b
  (`cbrt(x)*sqrt(x)`) carries it; the twin (`Test/Adr70CbrtDisplay.lean`, `1/(x·∛(x³ + 1))`) carries it. Negative
  controls, each a printed or decided answer that did not go through `DispCheck`: sums over roots (the conservativity
  list, and `Test/Adr65C7aRootSum.lean`), an exp/log answer, the `routeExpr6` answers, a C7b `notElementary`.
- **The whole-line trig branch's jump check** (`DispCheck.wholeLineOk`). The branch prints "Holds for every real x";
  it showed the sin/cos form when it passed `DispCheck`'s derivative check, without the jump check the interval branch
  already had. Now the sin/cos form is shown only with no jump at a pole of `tan(qx/2)`; otherwise the proved
  `tan(qx/2)` form. Guards (`Test/Adr70U4b.lean`): a forged display `sin(x)+floor(x/(2*pi)+1/2)` for `cos x` (the right
  derivative, a jump at each odd multiple of π, not longer than the proved form) passes the derivative check but is
  refused; the honest `sin(x)` is chosen; `cos(x)/(2 + sin(x))` still prints `log(2 + sin(x))`.
  - **Measured on T0's random inputs** (ADR 0075's generator, `Test/Adr75Lower.lean`'s copy; in scope: {2, 3} depth 2
    seed 7, 378; {1/2, 1/3} depth 2 seed 12345, 375; {2, 3} depth 3 seed 99, 281; `~/scratch/trigwhole/`): before the
    check, 6 of 1,034 answers used the sin/cos form (3, 2, 1), all continuous on ℝ (polynomials in sin and cos plus a
    linear term, e.g. `−(1/2)·cos(2x) − 3x`). After it, none falls back, and every one of the 1,034 outputs is
    unchanged. No test expectation changed (rule 14).
- **The `provedCompact` audit** (read-only): on the exp/log route the line claims proof only of the form under
  `--details` (a rewritten display is checked numerically against the library's form of the integrand by `SelfCheck`;
  a `Σ` display is the certificate's own form); the generic fallback reaches only C7a and C7b; the whole-line trig
  branch is the one above. Nothing false as shipped.
- **Version** `3.0.0-preview.3`; CHANGELOG's FriCAS entry with the 20 entries rerun on this build under the gate lock
  (`--time-limit 300`: 17 printed, 13 as `Σ`; default 60 s: 15). Rerun after main's `c7a-prinK3fast` (`237248b`)
  on the merged build: every answer's text unchanged; at the default limit 1.1.3.8:1229 now finishes (36.0 s; at
  300 s 62.5 → 36.8 s), so 14 → 15, a timing change only (`~/scratch/c7bwire/gap20-pv3r-*.json`; before:
  `gap20-pv3-*.json`).

### 28.23 Before Preview.3: shorter notes on C7a and C7b answers, the display's origin, the integration constant (the lead, 2026-12-21)

- **The notes, shortened** (approved before/after pairs, `~/scratch/pv3notes/before-after.md`). The normal output states
  each fact once: what is proved and where (intervals with the same statement merged: `C7a.intShort`, `short3`,
  `short12`), that C may differ on each interval, and how the shown form was checked (`C7a.dispChecked`,
  `sumsChecked`, `branchChecked`). Under `--details` (new "note" lines, `Outcome.detailNotes`): the full statements,
  unchanged (`intSentence`, `gapLines3`, `gapLines12` with the `2π·Im c` lattice), "for y any root of …", and "The
  interval reading is unavailable". "read with real logarithms log|u|" only when the proved form has logarithms (its
  log blocks); "and continuous arguments" only with non-real coefficients, as before. Not elementary:
  `C7a.neShort`, "Proved in Lean, not a failed search, including on … separately (--details for the theorem)", the
  interval part dropped when it is `(−∞, ∞)`. A `∛u` input's curve is named `y³ = (u)²` only when the run's radicand
  equals `u²` as a rational-function identity (`P·V² = U²·Q`). No claim is stronger: each short sentence is implied by
  the full lines it replaces.
- **The display's origin, by construction** (the lead: a false claim must not ship). `Outcome.displayFrom`:
  `proved`, `rewrite` or `separate`; `toResult` words the answer from it, and a `rewrite` whose proved form is absent
  is worded as `separate`. The ∛ principal twin (`CbrtDisplay.toPrincipal`, `Tool/Run.lean`) is `separate`: "An
  elementary antiderivative is proved in Lean to exist. This formula for it was checked numerically.", with the run's
  own proved answer under `--details`, marked as a different form. Before, it carried the run's proof and interval
  notes and "Proved in Lean in the form shown by --details; this display rewrites it algebraically" with no proved
  form. The audit of every place a display can replace the run's answer: `~/scratch/pv3notes/display-audit.md` (9
  paths; only the twin claimed more than was done). The rule is permanent: `Outcome.claimsOk` (guards in
  `Test/Adr70CbrtDisplay.lean`, with an outcome shaped like the old one as the control) and
  `web/parity/compare.py check` over every parity input (control: the old output,
  `web/parity/fixtures/claims-twin-before.json`); nine ∛ inputs added to the parity set
  (`web/parity/extra_inputs.json`, `cbrt-01`…`cbrt-09`).
- **The integration constant** (`Run.constName`): `C`, unless the input uses `C`; then the first of `C₁`, `C₂`, …
  whose Unicode and ASCII spellings are both absent; in the answer and every "C may differ" note; ASCII prints `C1`
  (`Display.asciiChar` maps subscript digits). The tool has no LaTeX output. Typed input cannot contain `C1` (names
  are single letters), so `C₂` is pinned by unit tests (`Test/Adr70ConstName.lean`).
- **Changed test expectations (rule 14; text only, no verdict changed):**
  - `Test/Adr65C7aTypedPrint.lean`: `y where y⁵ + y = x`'s holds line, from "Holds along each real branch y of the
    curve, …" to `intShort` (no log wording: the answer has no logarithm).
  - `Test/Adr65C7aTool.lean`: `1/(x²+1)^(1/3)`'s first note, from `neSentence` to `neShort ["(−∞, ∞)"]` (the full
    sentence under `--details`); `y/x where y² = x³ − x`, from `neSentenceF` to `neShort []`; the Abelian curve's text,
    "proved in Lean, not a failed search (--details …)" to "Proved in Lean, not a failed search (--details …)"; the
    display-note control, from "this display rewrites it algebraically" to `dispChecked`; the per-interval lines,
    checked in `detailNotes` (unchanged text), with the short forms added.
  - `Test/Adr65C7bTool.lean`: C7b's first notes, from `intSentenceB`/`neSentenceB` to the holds line `germShort "the
    roots"` and `neShort []` (the full sentences under `--details`).
  - `Test/Adr70CbrtDisplay.lean`: the twin's guard, from "says the printed formula was checked" to the `separate`
    wording and `claimsOk`.

### 28.24 A wrong printed formula on the trig route, found before Preview.3 (the lead, 2026-12-22)

- **The bug.** ∫ (−cos 3x)⁰ dx printed `x + (2/3)·arctan(tan(3x/2))` with "Holds for every real x" and "Proved in Lean"
  (also ∫ cos(x)⁰ dx, ∫ sin(x)² + cos(x)² dx): its derivative is 2 away from the poles, the integrand 1. In the
  published Preview.2 (a41b3c24e) and the first Preview.3 release build (466e9fe06). Found by counting T0's random
  answers for the printing plan A (`~/scratch/trigwhole/`).
- **The layer** (the lead's four questions): (1) the lowering is right: the route integrated `(2/3)/(t² + 1)`, ∫ 1 dx
  in t = tan(3x/2); (2) the proved form is right: `(2/3)·arctan(t)` with the floor term, which is x; the display step
  was wrong: `trigOutcome` writes a lone `c·arctan(t)` as the linear term `c·(q/2)·x`, removing the term by string
  replacement of `Rioboo.rationalAtanT`'s text `"+ (2/3)*arctan(ŧ)"`; as H's first term it has no "+ ", so nothing was
  removed and the linear term was added to it; (3) `DispCheck` never saw it: the whole-line branch shows the route's
  form without a check (it is meant to be the proved form), and the collapse happened after the route; (4) the same in
  Preview.2's binary (the site is built from the same commit, parity 126/126).
- **The lowering, checked in general** (`~/scratch/trigbug/LowerCheck.lean`): over 1,279 inputs (the parity set, T0's
  random inputs, the explog and trig corpora) the integrand the library receives (the lowered expression; for trig,
  the route's `e_t` mapped back through t = tan(qx/2)) agrees with the "Read as" integrand at the sample points:
  0 mismatches (1,249 compared, 1,077 at all 8 points; 30 skipped: not lowered, not parsed, no trig route); control: a
  lowering reading cos as sin is caught.
- **The fix.** The term is removed exactly, also as the first term (with or without a sign); if it is not found,
  nothing is collapsed. **The hole, closed:** `Run.finalCheck` checks every printed formula, in the exact form shown and
  after every rewriting step, against the "Read as" integrand (`DispCheck.counts` at `finalPts`); any disagreeing point:
  not printed ("proved, not printed"). Exempt (their printers check them, the check cannot read them): sums over roots,
  typed curves, symbolic constants. A disagreeing point is retried at 10h and 100h: agreeing there, it agrees (a step
  too small for the formula's rounding); a stable wrong value disagrees; an unstable one (a jump between x − h and
  x + h, or rounding noise) is not counted. Why: the first version stopped `1/(x·∛(x³ + 1))`'s correct formula, whose
  logarithm's argument cancels to O(x⁹) near 0 (in doubles the estimate at x = 0.08 was 14.1 against 12.5); with the
  retry it agrees at 32 points, while `x + (2/3)·arctan(tan(3x/2))` still disagrees (stably 2 against 1).
  Test: `Test/TrigFinalCheck.lean` (the three inputs print `x`; controls: the old
  output fails the check and is not printed by `finalCheck`; a correct answer passes).

### 28.25 Preview.3: published (2026-12-22)

- **What is published:** private `main` `a12cd43e8`, version `3.0.0-preview.3`. It is the CI record of the gate merge
  `efee81d` of `trig-atan-collapse` (the fix and the final check of §28.24).
  - The release commit moved from `466e9fe06` (§28.23's gate) to `a12cd43e8` because of §28.24's wrong printed
    formula.
  - Public copies prepared and verified from `f962ef909` and from `466e9fe06` were not published; they were deleted
    after the publish, with the lead's approval.
- **Checks on the release build before the push:**
  - The rescan of every printed formula in the exact form shown, independent of the tool: SymPy parsing, mpmath
    derivatives at 48 points. The inputs were the parity set, T0's inputs, the trig corpus (154 Rubi trig entries)
    and the other inputs of §28.24's scan, 1,410 in all.
  - Result: 1,058 of 1,064 integral answers checked, all matching; the other 6 are 4 root sums and 2 typed curves.
  - Its controls: the 43 wrong formulas of the build before the fix are all flagged, and every checked formula
    multiplied by 1 + 1e-6 is flagged, except the 17 zero integrands (`~/scratch/rescan/REPORT.md`).
  - The CHANGELOG's FriCAS counts were re-run on the release binary: 17 of 20 at `--time-limit 300`, 15 at the
    default.
- **The repository:** the lead ran `publish_public.sh` on `~/scratch/publish-20261222-pv3rel`.
  - That copy was prepared by `prepare_public.sh a12cd43e8` in **incremental** mode on Preview.2's map. It was the
    first publish with `publish-incremental` (merged `9f0f7e42b`, the lead's sign-off of 2026-12-22).
  - Public `main` is `ab65f1290fdb`, a fast-forward of `20f8e71cb62a` by 238 commits, none pruned. Every Preview.2
    commit keeps its public id.
  - `verify_public.sh`: 38 checks ok, checks 11–15 with their controls. It was re-run by `publish_public.sh` at
    13:28 UTC.
  - The commit map is `notes/pre-release/maps/3.0.0-preview.3.txt` (9,328 commits), for the next release.
- **The site:** the lead ran `web/publish_web.sh`, and the site repository's `main` is `f8b4756`.
  - It is `~/scratch/uwp/site-a12cd43e8c26` (Lasm 0.11.0, Node 24.24.0) plus 10 files of Preview.2 carried over
    for one release. At the root: `page.js`, `style.css`, `app.js`, `app.0cebc23f4007.js`, `app.b36a57f4832a.wasm`.
    In `repl/`: `repl.js`, `repl.css`, `app.js`, `app.461f535af748.js`, `app.1e1946978104.wasm`.
  - On both pages, `worker.js` is Preview.2's own (§28.16; the permanent stub takes that name at the next publish).
  - The tree is identical to the dry run served for the lead's review on 127.0.0.1:8770.
  - Before the push: parity 135 of 135 answers, 135 REPL replies and 135 display claims equal, with every control
    flagged; pairing 23 of 23; history passed.
- **The live site after the cache turned over** (13:50 UTC; `~/scratch/webver/live-check.mjs`, screenshots in
  `~/scratch/pv3web/live/`):
  - The footer reads "CertiRisch 3.0.0-preview.3, built 2026-12-22.", and the REPL banner reads 3.0.0-preview.3.
  - The Chebyshev button and the REPL's `?q=cbrt(x)*sqrt(x)` give the native binary's answers.
  - **A tab opened before the publish** keeps Preview.2's page, which loads Preview.2's carried-over worker and app.
    It answers in Preview.2's wording (Lemniscate, Chebyshev); no "LaTeX" refusal, unlike §28.15.
  - **The new page with an old worker at its URL** (T1, against the live site) shows "CertiRisch has been updated.
    Please reload the page."
  - A stale Preview.2 tab still gives Preview.2's refusals, e.g. "unexpected character '='" for
    `exp(1/(3*y^2 + 1)) where y = x`, which Preview.3 answers with the typed-curve reason.

### 28.26 Every `where` input gets a plain reason (the lead, 2026-12-22)

- **The report:** `exp(1/(3*y^2 + 1)) where y = x` was refused with "unexpected character '='". That was Preview.2's
  answer; a stale Preview.2 tab still gives it (§28.25). Preview.3 gave the typed-curve reason "… (no √, ∛, exp or log
  there): name such a root y instead", which is wrong for a function: exp is not a root to name.
- **Two changes, both in `Tool/C7a.lean`, refusals only:**
  - **A function in `r`** (`typedFunction?`, the first of exp, log, ln, trig, hyperbolic and inverse trig applied in
    `r`'s text): "Functions like exp aren't supported together with "where" yet: before "where", use only x, y,
    numbers, + − · / and integer powers." A root in `r` keeps the old reason.
  - **The shape** (`whereShapeReason?`, checked first by `typedOutcome?`): any input with the word "where", in any
    case, that `whereParts?` cannot split, or whose curve is not one equation, is refused by the typed-curve reader.
    Before, these inputs fell through to the usual run, whose parser said "unexpected character '='".

| Input (release `a12cd43e8`) | Before | After |
|---|---|---|
| `exp(1/(3*y^2 + 1)) where y = x`, `log(y) where y^2 = x`, `sin(y) where y^3 + y = x` | "… name such a root y instead" | "Functions like exp (log, sin) aren't supported together with "where" yet …" |
| `y where y^2 == x`, `y where y^2 = x = 1`, `y where y^2 = x and z = 1` | "unexpected character '='" | "After "where", write one equation in x and y, with one "=" …" |
| `y where y^2 = x where y = 2` | "unexpected character '='" | "Write "where" once …" |
| `y WHERE …`, `y Where …`, a tab before `where`, `where(`, `,where` | "unexpected character '='" | "Write a typed curve as r where F(x, y) = 0, with "where" in lower case and a space on each side of it." |
| `where y^2 = x` | "unexpected character '='" | "Nothing before "where" …" |
| `y where y^2 - x`, `y where` | "'where' is not something this tool knows …" | "After "where", write the curve as an equation …" (resp. the shape sentence) |

- **No answer changes.** No existing test expectation changed. The 7 other test files with `where` inputs pass
  unchanged (`Adr65C7aRootSumTyped`, `Adr65C7aTool`, `Adr65C7aTypedPrint`, `Adr70Gloss`, `Adr70ReadAsInput`,
  `Adr70U4`, `Adr70U4c`).
- **Test** `Test/Adr70WhereRefusals.lean`:
  - each input above is refused by the typed-curve reader (kind `refused`, reason `typed curve: not read`) with the
    sentence shown, never "unexpected character";
  - controls: `1/(3*y^2 + 1) where y^3 + y = x^3 + 1` is still `notElementary`, `y where y^2 = x` and
    `y, where y^2 = x` are still `integral`, and inputs without "where" are untouched.
  - Mutation control: with both checks switched off, 21 of its guards fail.
- **Seen, not changed** (rule 6), for a later item:
  - `y dx where y^2 = x` answers but prints "∫ y dx dx".
  - `y where y^2 = x dx` and `y where y^2 = t dt` read the `dx`/`dt` as part of the curve and get the
    polynomial-curve reason.
  - `y where y^2 = x,` shows the internal form "(y^2 ) - ( x,)".
  - A double space before the curve is kept in the display ("where  y² = x").
  - `y = sqrt(x)`, with no "where", still gets "unexpected character '='".

### 28.27 Typed curves with exp and log in `r`, genus 0, through ADR 0009's G0-Q (the lead, 2026-12-22; phase A)

- **Scope (phase A):** `r where F = 0` with `exp`/`log` in `r`, and `F = c·yⁿ − b(x)`: every middle coefficient is
  zero, and `n = 1` means `y` is rational in `x`. Genus ≥ 1 is refused with the genus named. Curves of another
  form are refused with "the curve must be yⁿ = a(x) … for now"; that is phase B. Trig and other functions keep §28.26's
  reason.
- **No new definitions in `Risch/`.** ADR 0009's signed-off G0-Q does the work: `Tool.Prod.g0` (untrusted) offers
  `x = X(t)`, `y = Y(t)` and the coordinate. `rischG0With` checks the offer (`checkParam`, `checkSrc`) and runs v1
  over `ℚ(t)`. The reading is G3, `Risch.G0.rischG0_sound`, for every producer and every realization, with `y` any
  root of the curve: the typed-curve reading.
- **New Tool code** (`Tool/C7a.lean`, about 150 lines), called from `typedOutcome?` when `toXYE` refuses `r`:
  - `tyXY`: `r` as G0's source, one step per distinct `exp(u)`/`log(u)`, inner steps first.
  - `g0Typed?`: `(source, n, a)`.
  - `radGenus`: Riemann–Hurwitz over `ℚ̄`, used for the refusal.
  - `typedG0Outcome?`: prints the answer with `Routed.inT`/`render` at `t = coord(x, y)`, with C7a's `y`
    placeholder. A3 of ADR 0074 §17 converts that placeholder with C7a's own.
  - Each answer is shown only after `C7aPrint.branchCheck`, `displayOkXY` and `RoundTrip.unicodeOk`; otherwise it is
    reported as proved but not printed.
- **The cusp probe** (before building, `~/scratch/g0typed/Probe.lean`): the hand-built `G0Input`s gave
  `exp(y) where y² = x`: integral; `log(y) where y² = x³`: integral (`x = t²`, `y = t³`, `t = y/x`);
  `exp(1/(3y² + 1)) where y = x`: notElementary; `exp(y) where y² = x³ + 1`: no offer.
- **Outputs** (this branch's binary):
  - `∫ exp(1/(3y² + 1)) dx, where y = x, is not an elementary function.`
  - `∫ exp(y) dx = (2y − 2)·exp(y) + C, where y² = x`
  - `∫ log(y) dx = (y/x)²·log((y/x)³) − (3/2)·(y/x)² + C, where y² = x³`: correct and checked, but not reduced on the
    curve (`(y/x)² = x`). That reduction is display work for ADR 0074 §17.
  - `y² = x³ + 1 has genus 1: exp and log together with "where" are taken only on curves of genus 0 for now.`
- **Test** `Test/Adr70TypedG0.lean`:
  - the answers and refusals above;
  - the reading's theorem exists and is cited;
  - the translation checked numerically on every typed input of the parity set (5 `where` inputs and the
    `RootOf` one) and on 6 exp/log inputs. At the curve's real points, G0's source evaluated step by step equals the
    user's `r`, and `yⁿ = a(x)` holds for curves of radical shape.
  - Controls: a step's kind swapped, `y` read as `x`, and `a` off by one each fail the same check; algebraic typed
    inputs are unchanged.
- **Changed test expectations (rule 14), refused → answered, no integral↔notElementary flip.** In
  `Test/Adr70WhereRefusals.lean` (§28.26, same branch line):
  - `exp(1/(3*y^2 + 1)) where y = x`: old "Functions like exp aren't supported together with "where" yet", new
    `notElementary`.
  - `log(y) where y^2 = x`: old the same reason for log, new `integral`.
  - `y*exp(x) where y^2 = x`: replaced by `cos(x)*y where y^2 = x`, which keeps the function reason.
  - Why: phase A answers exp/log on genus-0 curves.
- **Unchanged:** the 6 typed parity inputs give the same verdict and formula as the release binary. The 9 test files
  with `where` inputs pass.
- **Coverage (`coverage.json`; README regenerated; the lead, 2026-12-22):**
  - The row "roots on curves yⁿ = T(x) and smooth plane curves": the tool's status goes from `answers-some` to
    `decides`, "within the time limit", as the class C row. Its notes already said the typed forms are decided,
    since the tool runs `integrateMC`.
  - The row "roots inside exp/log" adds typed curves `yⁿ = a(x)` of genus 0 with exp or log in `r`, and lists
    `Risch.G0.rischG0_sound`.
  - README History: Preview.3 "built 2026-12-21, published 2026-12-22".
  - The banner's Decides line (the lead, 2026-12-22, option (a)): "Decides: rational functions · exp/log expressions ·
    roots · curves" (66 characters, under the 80 beside the logo). Class C's banner name goes from "class C curves" to
    "curves"; the algebraic row's stays "roots".
  - Changed test expectations (rule 14; no verdict changes), `Test/Adr70Coverage.lean`:
    - the summary guard: old "rational functions · exp/log expressions · plane curves (class C, singular ones
      included)"; new, with "roots on curves yⁿ = T(x) and smooth plane curves" before class C. Why: the algebraic
      row now decides.
    - the banner guard: old "Decides: rational functions · exp/log expressions · class C curves"; new "… · roots ·
      curves". Why: the same, with the lead's wording.
    - the conditional-form control: old "Decides for genus 0: class C curves", new "… : curves" (the banner name).

### 28.28 arctan as input: the wording and the ASCII form (the lead, 2026-12-22; after ADR 0076 §13)

ADR 0076 §13 (the analytic session, branch `adr76-arctan`) makes the tool read `arctan` and `atan`, through the ℚ(i)
route. Main's review of its two `Tool/Syntax.lean` lines (approved) found three texts that the change makes inaccurate;
the lead had them fixed before Preview.4 (on main's branch `arctan-wording`, after `adr76-arctan` merged, since its
gate had started):

- **The ASCII form.** `--format=ascii` and `:as ascii` withheld every answer whose display had `arctan`, saying the input
  syntax "cannot express yet: arctan, …". Now an answer whose ASCII form was withheld only for its `arctan` gets one:
  `Run.asciiOf`, the display's own ASCII text, if it uses only what the input syntax reads (no `floor`, `|…|`, root sums
  or `RootOf`), parses back, and agrees with the display at the round-trip sample points (`RoundTrip.displayOk`). It is
  filled in after the final check (`run`), for answers that are not typed curves and have no symbolic constants.
  `trigAscii` no longer excludes `arctan`. The log(u) note ("the form the checker reads") is not attached to these
  forms, which are the display, not the checked form (`Outcome.asciiFromDisplay`). `Explain.asciiUnreadableCli`/`Repl`
  no longer list arctan.
- **The scope sentence** (`Explain.trigScope`) names arctan, with an example (`x·arctan(x)`) and its two limits (not
  inside sin, cos, …; not of a number). `coverage.json`'s trig row: the plain text, the library and tool notes and the
  second condition mention arctan; "inverse trigonometric functions" in its not-yet list becomes "other than arctan,
  arctan inside sin, cos, … or of a number". README table regenerated. The `short` text (the summary line) is unchanged.
- **Symbolic constants:** trig input with parameters says "with trigonometric functions or arctan" when the input has
  arctan (`Explain.trigParams`); unchanged otherwise. It tests the input text for now; once ADR 0077's step A lands it
  reads the parsed tree's function names (the lead: the string decisions, group C).

Tests: `Test/Adr70ArctanText.lean` (the ASCII forms of `1/(1+x^2)`, `arctan(x)`, `x*arctan(x)`, `arctan(x)/(1+x^2)`,
`atan(t)`, each parsed back, its Unicode display reread to the same tree, compared with the display, and read back by
the parser to a "Read as" form equal to the display; no log(u) note; the texts). Each input runs once and the read back
is the parser's alone: the first version also integrated the ASCII forms again and ran each input several times, and
timed out in the gate (record `6f8b86f7`, 300 s of 300 s; `(1/2)·arctan(x)²` alone takes 8.3 s in the compiled CLI);
the second runs in 35 s. Controls: an ASCII text with a constant
added and one with a factor changed fail the comparison; displays with `|…|` (`tan(x)`) or `⌊…⌋` (`1/(2+cos(x))`) keep
none, as do `asciiOf`'s own `|…|` and `⌊…⌋` inputs; a checked-form ASCII answer (`1/(x^2 - 1)`) keeps its note;
`a·sin(x)`'s sentence is unchanged (`Test/Adr70U5.lean`). Changed test expectations (rule 14): none; all 62 Test files importing Tool pass on the branch.
Cosmetic points from the review (`x·arctan(x)`, keeping `x + 1`'s order) go to the display trees' normalizations
(ADR 0074 §17).

### 28.29 tan⁻¹ read as arctan; reciprocal trig powers read back as 1/… (the lead, 2026-12-22)

- **tan⁻¹ and atan are arctan.** The parser reads `tan⁻¹(u)`, `tan^-1 u`, `tan^(-1)(u)` and `atan(u)` as `arctan(u)`
  (`Syntax.invName`; `atan` at the call), so "Read as" prints `arctan(…)` for every spelling and the reading is
  unambiguous. They are answered through the ℚ(i) route (ADR 0076 §13). `sin⁻¹`, `cos⁻¹` and the other inverses keep
  their written name and their refusal until arcsin and arccos are input; then they are accepted the same way, with
  "Read as" showing `arcsin(…)`/`arccos(…)`.
- **Reciprocal powers of trig functions** read back as `1/tan(x)`, `1/sin(x)^2`, never `(tan(x))⁻¹`, which looks like
  the inverse (`Syntax.readForm`, display only: "Read as" and the `∫ … dx` line). The tree that runs is unchanged, so
  the answer is the same. Positive powers, non-trig bases (`x^(-1)`, `(log(x))^(-1)`) and the hyperbolic functions
  keep their form.
- **Changed test expectations (rule 14),** `Test/Adr70ReadAsInput.lean`: `tan⁻¹(x)`, `tan^-1(x)`, `tan^(-1) x`: old
  refused (`notYetInput "tan⁻¹"`), new integral; "Read as" of the four tan⁻¹ spellings: old `tan⁻¹(x)`, new
  `arctan(x)`, and of `atan(x)`: old `atan(x)`, new `arctan(x)`. Why: the lead's rule above. The refusal and the
  written-name guards move to `sin⁻¹(x)` (unchanged behaviour). No integral↔notElementary flip.

## 29. Standing goal for the scope theorems: the guarantee starts at "Read as" (the lead, 2026-12-20)

**The lead (2026-12-20), verbatim:**

```
Standing goal for the scope theorems (record in ADR 0070): the
guarantee starts at the "Read as" line. Everything from the parsed tree
onward must be proved (lowering included: make the partial defs on the
refusal/answer path total, with correspondence lemmas); parsing from
text stays untrusted, covered by "Read as" and a round-trip check that
parsing the printed "Read as" line gives back the same tree (as a test,
and ideally a run-time check on every input).
```

**What it means for the tool.**
- **Proved, from the parsed tree onward.** This covers the lowering from the parsed tree (`Src`) to the library's input
  (`Tool/Trig.lean`'s `lowerK`, and the ordinary lowering), then the route and the printed answer. Every `partial def`
  on the path to a refusal or an answer is made total (structural or well-founded recursion), with a correspondence
  lemma tying its output to the expression the scope theorem is about. For the trig route, that expression is ADR
  0075's `T0Expr.toK`.
- **Untrusted: parsing from text.** The user checks the "Read as" line. A round-trip check covers the parser: printing
  the parsed tree as the "Read as" line and parsing that line again must give back the same tree. It runs as a test,
  and ideally as a run-time check on every input.
- **First instance.** ADR 0075 T0's failure site T0-F9 (the tool's lowering against `toK`) is covered for now by a
  round-trip test, `Test/Adr75Lower.lean`, which is not a proof. The total `lowerK` with its correspondence lemmas is
  the first piece of this goal. It is due when the scope theorems need the tool-level claim (ADR 0075, the lead's
  decision of 2026-12-20).
- **The unproved translation steps** (the list, the lead 2026-12-22; each gets its Lean correspondence lemma here, and
  is tested until then):
  1. **The lowering** from `Src` to the library's input (`Tool/Trig.lean`'s `lowerK` and the ordinary lowering):
     round-trip test `Test/Adr75Lower.lean`.
  2. **Typed curves with exp/log, `(r, F) ↦ G0Input`** (§28.27: `C7a.tyXY`, `C7a.g0Typed?`, with `curveOfXY?`):
     the statement due is that, in every realization of the typed input (`y` a root of `F`, the exp/log generators
     of `r`), the `G0Input`'s curve is `yⁿ = a` and its source evaluates to `r`. Tested numerically by
     `Test/Adr70TypedG0.lean` on every typed input of the parity set, with controls.

### 28.30 "Proved in Lean" next to a rewritten trig formula; the display claims in both directions (the lead, 2026-12-23)

**The finding.** On the whole-line trig branch (`trigOutcome`, `whole`), the route rewrote its printed real form
`H(tan(qx/2))` before printing it: the rational part back in sin and cos (`TrigBack`, checked numerically at six
points), and `c·arctan(tan(qx/2))` collapsed to a linear term (an exact identity, not checked by the tool or proved in
Lean). The rewritten text was then used as the proved form itself, so the answer said "Proved in Lean (--details for
the theorem)." next to a formula the theorem (`trig_floor`, or R2Q-T with a certificate) is not about. Main and
Preview.3 print the same lines, for example:

```
∫ cos(x)³ dx = (3/4)·sin(x) + (1/12)·sin(3x) + C

  Holds for every real x.
  Proved in Lean (--details for the theorem).
```

**Reach.** Of the comparison set's 1,665 inputs (`~/scratch/step0/inputs-all.txt`, outputs of 2026-12-23 05:31),
127 whole-line trig answers carry that line; 6 show the theorem's own formula (four `0`, two with tan(x/2) and ⌊…⌋),
121 show a rewrite: 61 in sin/cos only, 43 a linear term only (the collapse, e.g. `x`, `−x/2`), 17 both
(`~/scratch/trigclaim/classify.py`). Every one of the 121 formulas is correct: SymPy (the derivative minus the
integrand, rewritten in exp, simplifies to 0) and mpmath (40 digits, 40 random points in [−20, 20]) both pass, and the
tool's own `DispCheck` accepts all 121. The 7 whole-line answers already worded as a rewrite ("this display rewrites
it algebraically") had the same defect one level down: their `--details` "proved form" was the rewritten H.

**The fix (wording only).** Where the display is not the theorem's formula, the answer uses the sentence the ℚ(i)
route already has (`QIRoute.noteNumeric`): "Proved in Lean in the form shown by --details; the formula shown is that
form rewritten, checked numerically at sample points." The theorem's formula (`H0(tan(qx/2))` with the route's own
period term) is shown under `--details` as the proved form. Nothing else changes: the display, the "Holds" line and
the theorem lines are as before.

**The display claims, both directions, every route.** `Outcome.theoremForm` records the formula the main theorem (or
the checker whose theorem backs the status line) is about, printed from the proved object, set where each route has
it. `Outcome.claimsOk`, read on the lines as shown (`Outcome.shownOutcome`, the normalization `toResult` already did,
moved into its own function unchanged): (a) a line calling the shown formula proved stands only next to the theorem's
own formula; (b) a line pointing to the proved form under `--details` has the theorem's formula there; (c) a formula
that is not the theorem's carries a line saying how it was obtained. Guards: `Test/ClaimsBoth.lean` (every route, and
a negative control per direction, each near an honest outcome); over a corpus, `scripts/claims_corpus.py` with the
binary's internal `--internal-claims`.

**Why the permanent claims check missed it.** The check added after the ∛x case (§28.23, `Outcome.claimsOk` and
`compare.py check`) read one direction only: a line saying the proved form is under `--details` must have a proved
form there. It never compared the shown formula with the theorem's, and the trig route gave it nothing to compare:
the rewritten text was the route's proved form (`checked = true`, no `provedForm`, `displayFrom` unset), so every
typed field agreed with the printed "Proved in Lean".

**Why the 12-output audit missed it** (ADR 0077 B1, 2026-12-23). The audit listed the outputs whose printed status
differs from the status the typed fields give (12 of B1's 25 inputs). `sin(x)^2`, one of the 25, has this defect
(`x/2 − (1/4)·sin(2x)`, "Proved in Lean"), but its typed fields were wrong in the same way as its text, so it was not
among the 12. The audit did not sample the outputs where text and fields agree (13 of 25), and for no output did it
compare the displayed formula with the formula the cited theorem is about; whole-line trig answers rewritten to
sin/cos or to a linear term were represented only by `sin(x)^2`.

**Changed test expectations (rule 14).** No verdict and no displayed formula changes. What changes: the proof line of the
affected answers, and their `--details` "proved form" (JSON's `antiderivative.checked_form`), which is now the theorem's
formula (new for the 121; for the 7 already worded as a rewrite, the theorem's formula where the old one had been
rewritten).
- `Test/Adr70U4b.lean`, `sin(x)/(2+cos(x))` (whole line, display `−log(2 + cos(x))`): the proof line was
  `Explain.provedCompact` ("… this display rewrites it algebraically."), now `QIRoute.noteNumeric` ("… the formula
  shown is that form rewritten, checked numerically at sample points."). Why: the display is not the theorem's formula,
  and the lead's sentence for that case is the second.
- `Test/Adr70CbrtDisplay.lean`, the fixture `printedWithForm` (a hand-built outcome): it gains `theoremForm`, which the
  two-way rule (b) needs next to a line pointing to the proved form. Its control `twinBefore` still fails the rule.

**`scripts/cli_corpus_check.py`'s reading (found 2026-12-23).** Its `lam` re-read the printed text of SymPy's
unevaluated parse, and `str` writes `(cos(x/2)^(−1))^(−1)` as `1/1/cos(x/2)`, which reads back as `1/cos(x/2)`: a
correct answer could fail, and an answer for the misread integrand could pass. Fixed by evaluating the tree (`doit`),
with a control for both cases. It hid or invented nothing in earlier runs: no string in any earlier run (811 distinct
inputs, "Read as" texts and displays in the 371 results files under `~/scratch`) and none of the 199 textbook-benchmark
strings is read differently by the old and the fixed reading (`~/scratch/trigclaim/audit_lam.py`).

### 28.31 The trig stopgap: "Proved as printed" by reading the display back (the lead, 2026-12-23; for Preview.4)

**What it does** (`Tool/TrigProved.lean`; ADR 0074 §17 step A1 removes it, when the trig route builds its display as a
tree). The trig route's shown formula is read back with the tool's parser (`parse`, `ToDExpr.ofSrc`), rational
constants folded (and `(−a)/c` written `−(a/c)`, as the printer writes it). A candidate tree counts only if printing it
gives exactly the text shown, in both styles (`Print.toUni` equal to `Display.uniMath` of the display, and its
`Display.asciiText` equal to the ASCII text shown), so the parser and the folding need not be trusted. Then
`checkT` (ADR 0074, `checkT_antiderivOn`), else `checkQ` with `QIRoute.wQ`'s witness (ADR 0076 Q3b,
`checkQ_antiderivOn`, which holds for every witness). Trees over 400 nodes are not tried. On the whole-line branch it
claims "every real x" only for a formula defined at every real point (each condition of `defCond` a nonzero or positive
rational constant), since both theorems assume the display's conditions as well as the integrand's (the analytic
session's finding on the ℚ(i) route); on the interval branch, for any display without ⌊…⌋. A display it proves says
"Proved as printed: …" (`QIRoute.noteCheckT`), cites the checker's theorem first under `--details` (`rDispT`,
`rDispQ`), and its `theoremForm` is the shown text.

**Reach** (the comparison set plus the parity inputs, 1,666 inputs, `--internal-claims` on the branch's build; 28 inputs
did not finish within 60 s in-process and are not counted). "Proved as printed": 659 of 1,250 integral answers (on main
19, all on the ℚ(i) route; 662 of 1,249 after the corrections below). On the trig route 640 of 852; of the 121 whole-line rewrites of §28.30, 117. The 212 trig
answers not proved as printed: 6 show the theorem's own formula (proved in that form: `0`, and tan(x/2) with ⌊…⌋); 141
have a square-root constant (`1/sqrt(3)`, left numeric: the lead); 4 a ⌊…⌋ term; 11 an arctan; 50 others that neither
checker accepts (arguments like tan(x/4) or tan(x/12), which `checkT`'s linear-argument reader does not take, and
integrands such as `(cos(x/2)·sec(x/3))⁰` for which `checkQ`'s producer finds no witness), the 4 remaining rewrites
among them.

**Time** (the compiled `certirisch` CLI, `--time-limit 0 --json`, the 852 trig integral answers, main's build against the
branch's, one run each, under the gate lock; `~/scratch/trigproved/timing.py`): 294 of the 852 trig integral answers, chosen as the first 279 in corpus order plus every one of the 20 slowest (found by timing main's build alone on all 852) not already among them. Median added time 4.2 %, mean +0.034 s; total 671.1 s → 681.0 s. The 20 slowest: median +0.7 %, largest +21 % on one run (24.1 s → 29.1 s); the slowest (53 s in the selection pass) 44.2 s → 45.0 s. No answer became a timeout and no exit code changed (the CLI's own limit is 60 s). The stopgap also skips trees over 400 nodes.

**Every condition of the theorems** (the analytic session's finding and the lead's decisions, 2026-12-23).
- `checkQ_antiderivOn` needs three conditions at each point: the display's, the integrand's, and `SegOK w.c t (diffQ …)`.
  The first build tested only `checkQ`; `x·arctan(sin x / cos x) − x²/2` for `x` passed it and is wrong (its derivative
  is arctan(tan x)). `provedTree` now accepts by `checkQ` only when `segCheck w.c none none (diffQ …)` holds on the
  whole line (`segCheck_sound`: `SegOK` at every point), as the ℚ(i) route does; both forgeries are permanent guards.
  Recount: no answer lost the label (0 of 661), so no shown formula depended on the missing condition.
- "Every real x" for a formula proved as printed needs the display's and the integrand's conditions at every real
  point. `definedEverywhere` (each condition a nonzero or positive rational constant) is proved sound
  (`TrigProved.definedEverywhere_sound`, axioms `propext`, `Classical.choice`, `Quot.sound`) and is required of both;
  `--details` names it. Otherwise the answer says "Holds on each interval where the integrand and the formula are
  defined (C may differ on each)." Recount (1,666 inputs, 29 timeouts in-process): 662 of 1,249 integral answers proved
  as printed; 61 move from "every real x" to that sentence. In 57 the integrand as typed is undefined at isolated
  points (sec, csc, cot, tan, or an inverse of a cosine, e.g. `1/(1/cos(x))`), so the new sentence is the true one. In 4
  the old sentence was true and is now stated more weakly: `cos(x)/(2+sin(x))` (and `sin(x)/(2+cos(x))` in the tests),
  which the constant-plus-sines-and-cosines rule will cover, and `1/(cos(x/2))⁰`, `1/(cos(2x))⁰`,
  `(cos(x/2))⁰·(−1)^(−1)`, which a `u⁰` case and a negated constant will cover; all three in step B (the lead:
  not mostly the 2 + cos(x) kind, so not now).
- Step B (the lead): every checker bundled with all its theorem's conditions in one check per claim, and a test that
  fails if `Tool/` calls a bare checker.

**Never at the cost of an answer** (the lead, 2026-12-23). The check is a pass after the run (`stopgapPass`; the run
marks the candidates, `Outcome.sgKind`). Where a time limit applies (the CLI's child, `Main.budgetedRun`; the web
preview and the web REPL, which now runs the integrand itself as the CLI's REPL does) it starts only if the run took
at most 3/4 of the limit, 45 s of 60 (`stopgapWithin`); otherwise the answer keeps today's wording. Without a limit
(`--time-limit 0`, the tests) it always runs. No input of the 294 timed goes from under 60 s on main to over it (the
slowest: 44.2 s → 45.0 s). **Open, for step B before the web build:** the start time does not bound the pass's own run
time; the finished answer will be kept and used if the pass is cut off or the limit is reached (CLI: the child prints
it first; browser: the same, or the pass's own budget), tested with a pass made to hang.

**Changed test expectations (rule 14).** No verdict or displayed formula changes; the status line and the theorem lines.
- `Test/Adr70U4b.lean`: `tan(x)`, `sec(x)²`, `1/(1+sin(x))`, `cot(x)`, `csc(x)²`, `sin(x)/(1+cos(x))`, `1/(1+cos(x))`
  (interval answers): `Explain.existsChecked` ("An antiderivative is proved to exist on each interval; this formula is
  checked numerically.") → `QIRoute.noteCheckT` ("Proved as printed: …"), `checked` false → true.
- `Test/Adr70U4.lean` (`tan(x)`: `checked`, main theorem `checkT_antiderivOn` with `trig_cross_of_hyps` under "also
  proved", `QIRoute.noteCheckT`, JSON `rechecked` true; was unchecked, `trig_cross_of_hyps`, `Explain.existsChecked`,
  `rechecked` false; `1/(1+sin(x))`, `1/sin(x)`, `sec(x)²` checked, were unchecked), `Test/Adr70U4c.lean`
  (`tan(x)²`, `sec(x)`: the same), and the tutorial's `tan(x)` example (`docs/tutorial.md`, its output and its
  sentence; `Test/Adr70Tutorial.lean` compares it with the live output). Gates `1932e3ec` and `a1de013c` failed on
  these (the first also on `Adr70UR`, below); the Tool-text set (`scripts/tool_text_tests.py`) was not run before them.
- `Test/Adr70UR.lean` (gate `1932e3ec`, which failed on it): `1/(1+cos(x))`, `sin(x)/(1+cos(x))` may be `checked` now
  (proved as printed on each interval; the pin `!(r s).checked` dropped, the over-claim pins kept: no "every real x",
  no floor theorem, no "Proved in Lean"); `floorCited` counts the floor theorem under "also proved" too (a whole-line
  formula proved as printed cites the checker's theorem first).
- `Test/ClaimsBoth.lean` (new in §28.30): `cos(x)³` proved as printed; a rewrite the stopgap cannot prove keeps the
  rewrite's sentence; the definedness control `sin(x)/(2+cos(x))`; the stopgap's own controls (a wrong sign refused by
  the check, a text that does not reprint exactly refused, the honest text accepted).
