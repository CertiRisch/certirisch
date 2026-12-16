# Release usability: how a newcomer uses CertiRisch today, and a proposed friendly layer

Date: 2026-12-15. Requested by the lead (two messages: the audit and proposal, then the design around one core).
**Proposal only: nothing here is built.** Branch `usability-audit`, from `origin/main` at `30441edb`.

Every output quoted in §1 is what the run printed on this branch (build copied from `wt-impr`, rebuilt; light jobs
under `capped.sh 16384`). The probe files are in `~/scratch/usability/` (not committed): `six.json`, `route_one.py`,
`RouteSqrtShow.lean`, `TrigXn.lean`; and `~/scratch/xc-probe/XC2.lean` for `xⁿ`.

## 1. The audit: six integrals, as a newcomer would have to run them

### 1.0 Summary

| Integral | Entry point | What one writes | What comes back | Verdict |
|---|---|---|---|---|
| `x·eˣ` | `integrateExpr` | a JSON tree, or a Lean `Expr` term plus a printer | one JSON line, antiderivative in tower variables | `integral` |
| `e^{x²}` | `integrateExpr` | the same | one JSON line | `notElementary` |
| `1/(2 + cos x)` | `routeTrig3` | a Lean `ExprK QI` term with `cos x = (e^{ix}+e^{−ix})/2`, empty producers, a printer | a root sum in `t = tan(x/2)` | `integral` |
| `√(1−x²)/x` | `routeExpr2` … `routeExpr6` | JSON tree → `expcorpus xy` → Python producers → generated Lean file (imports all of Risch) → `lake env lean` | the tag `base g0 integral`; the antiderivative only with a hand-written printer, in a parameter `t` | `integral` |
| `xⁿ` | `runE` over `FQ 0` | a Lean `ExprK (FQ 0)` term `exp(c₀·log x)`, a representative, the tower builder, a printer | a tower over `ℚ(c₀)` and `v = x·t₂/(c₀+1)` | `integral` (viaP) |
| `∫₁² (x⁴−3x²+6)/(x⁶−5x⁴+5x²+4)` | `integrateExpr` + `checkRioboo` | a hand-built `RiobooCert` (chains, roots, a 512-piece subdivision) | `true` from the checker; the value is a theorem's right-hand side, never printed | checked |

There is **no single entry point, no parser from ordinary notation, no printer of answers, and no `Repr` on the
result types.** The closest thing to a command-line tool is `lake exe expcorpus expr FILE ID`, a corpus runner: it
reads a JSON file of sugar trees, looks an entry up by id, and prints one JSON line. It covers the first two rows
only.

### 1.1 `∫ x·eˣ dx`

The first thing a Lean user tries fails:

```lean
#eval integrateExpr (.mul .x (.exp .x))
-- error: Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
--   ExprResult (Expr.x.mul Expr.x.exp)
```

`ExprResult` carries proofs (`h : repOf e c = .ok o`) and certificates; no instance prints it. What works is the
corpus runner. The input is a JSON *file* of entries with ids:

```json
[{"id": "xex", "expr": ["*", "x", ["exp", "x"]]}]
```

```text
$ lake build expcorpus && .lake/build/bin/expcorpus expr six.json xex
{"build_ms":0,"check_ms":0,"expr":"(x)*(exp(x))","id":"xex","logs":[],"n":1,"obligations":[],
 "outcome":"integral","roots":0,"total_ms":1,"tower":[["exp","(1)*x"]],"v":"((1)*x + (-1))*t1"}
```

The answer `(x − 1)·eˣ` is there, but as `((1)*x + (-1))*t1` with `t1` defined in `tower`. The JSON names no theorem
and states no condition (here there are none).

### 1.2 `∫ e^{x²} dx`

```json
{"id": "gauss", "expr": ["exp", ["^", "x", "2"]]}
```

```text
{"build_ms":0,"check_ms":0,"expr":"exp((x)**(2))","id":"gauss","n":1,"obligations":[],"outcome":"notElementary",
 "total_ms":1,"tower":[["exp","(1)*x^2"]]}
```

Correct and fast. Nothing says that this is a theorem (`integrateExpr_sound`, and on intervals
`integrateExpr_notElementary_on`), which is the project's main point.

### 1.3 `∫ dx/(2 + cos x)`

The JSON front end refuses it (`{"msg":"unsupported function cos","outcome":"parseError"}`): `Risch.Build.Sugar`
has the hyperbolic functions but no trigonometric ones, since `Expr` has no `i`. The trig route takes an
`ExprK QI` (constants `ℚ(i)`), written by hand, with empty producers, and needs its own printer (from
`Test/Kernel/Adr66Trig.lean`):

```lean
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def eCos : ExprK QI := .inv (.add (.cst 2) (.mul (.add (.exp (.mul (.cst ι) .x))
  (.exp (.neg (.mul (.cst ι) .x)))) (.inv (.cst 2))))
#eval … match routeTrig3 pr0 pr20 eCos with …   -- plus ~25 lines of printer
```

```text
q = 1; verdict = (some true)
direct, n = 0: integral: v = 0; logs = []; roots = [((1)*z^2 + (1/3), ((3))*z + ((1)*x))]
```

The answer is `Σ_{z² = −1/3} z·log(3z + t)` in the variable `t = tan(qx/2)`, which the output calls `x`. The reader
must know three things to turn it into `(2/√3)·arctan(tan(x/2)/√3)`: that `x` here is `t = tan(x/2)`, how a root sum
becomes an arctangent, and that this form jumps by `2π/√3` at `x = π + 2kπ`. The last is proved
(`trig_cross_of_hyps`; the floor-and-period form is `cos_floor` in `Test/Adr69A6d1b.lean`). The output mentions none
of them.

### 1.4 `∫ √(1−x²)/x dx`

The JSON front end reads `√` as `exp(½·log(1−x²))` and adds the obligation `1 − x² > 0`. `integrateExpr` gives a
checked report, not an answer:

```text
{"claim":"Risch.Build.Report.expRoot 2 [1]","expr":"(exp(((1/2))*(log(((1) + (-(x)**(2)))))))*(1/(x))",
 "kind":"rootOverLog","obligations":["((1) + (-(x)**(2)))"],"outcome":"report",…}
```

To get an answer one runs the routed pipeline, by hand, in four steps:

1. `expcorpus xy six.json sqrtq` prints `toXY`'s problem (trusted: computed from `e`):
   `{"a":"(-1)*x^2 + (1)","kind":["g0"],"n":2,…}`.
2. The Python producers (`scripts/route_producers.py`, SymPy, untrusted) find the parametrization and the stored
   tower: `producers: {'g0': True, 'sub': False, 'hyp': False}`.
3. `scripts/run_route_corpus.py`'s `lean_file2` writes a 121-line Lean file (`import Risch`) with the stored part as
   Lean text.
4. `lake env lean` on it prints `ROUTED base g0 integral`.

The tag is all that is printed. To see the antiderivative I added a printer:

```text
coord (x, y in t) = [((-1))/((1)*x), ((1))/((1)*x)]
stored tower = Q(x), t1 = log(((1)*x^4 + (-2)*x^2 + (1))/((1)*x^4 + (2)*x^2 + (1)))
stored integrand = (((1/2)*x^2 + (-1/2))/((1)*x))
integral: v = (((2))/((1)*x^2 + (1))); logs = [(1, ((1)*x))]; roots = []
```

Here "x" is the parameter `t = (y − 1)/x`, `y = √(1−x²)`. Decoding by hand: `2/(t² + 1) = 1 + y`, so the
antiderivative is `1 + √(1−x²) + log((√(1−x²) − 1)/x)`. That is correct on `0 < |x| < 1`, but no newcomer can get
there.

### 1.5 `∫ xⁿ dx`, `n` a parameter

`Expr`'s constants are in `ℚ`, so the JSON front end refuses `x^n` (`"bad number n"`). Parameters live in `FQ k =
ℚ(c₀, …, c_k)`, a different expression type (`ExprK (FQ k)`) and a different run (`runE`). From the probe
`XC2.lean`:

```lean
def c : ExprK (FQ 0) := .cst (FQ.fvar 0 0)
#eval … runE (towerBuilderFQ 0) (fun x => repCanon x) true (.exp (.mul c (.log .x))) …   -- plus ~30 lines of printer
```

```text
viaP; tower: Q(c0)(x); t1 = log ([0*x^0 + 1*x^1])/([1*x^0]); t2 = exp (… (1*c0^1) … t1^1 …); f = (… t2^1 …)
  integral: v = (… (1)/((1*c0^1 + 1*c0^0))*x^1 … t2^1 …)
```

This is `x^{c₀+1}/(c₀+1)`, `viaP`, so unconditional (`integrateE_completeOn_repCanon`). The newcomer has to know
that `c₀` is an indeterminate. The answer holds over `ℚ(c₀)`, which says nothing about `c₀ = −1`, where the true
answer is `log x`. Reading the answer at real parameter values is ADR 0068's AC-3, in progress (README, "Not
covered").

### 1.6 A definite integral

No executable evaluates a definite integral. What exists:

- `integrateExpr_definite` (R2-I, `Risch/Analytic/RiobooCheck.lean`): if `integrateExpr e` answers `integral` and
  `checkRioboo` accepts a `RiobooCert` for `a, b`, then `∫ₐᵇ` is the real form, with arctangents read off the
  certificate, at `b` minus at `a`.
- `realForm_cross_integral` (ADR 0066 A6c): `∫ₐᵇ f = G_ℝ(b) − G_ℝ(a)` for `a, b` off the excluded set.

`Test/Adr69R2.lean` shows what a newcomer must write for Bronstein's `∫₁² (x⁴−3x²+6)/(x⁶−5x⁴+5x²+4) dx`: the
chain witnesses (`chP`, `chM`), the root list `[(0, 1/2), (0, −1/2)]`, the coefficient witnesses of `S`, an interval
`(1/2, 5/2)`, a 512-piece subdivision and a precision. The output is `#guard runCheck certB 1 2`. No producer of
Rioboo certificates exists: the R2 corpus measurement accepted 9 of 19 with hand-built ones. The value itself is never printed: it is the right-hand side of a theorem.

### 1.7 What the audit shows

1. **Five input languages** for six integrals (JSON sugar trees, `Expr`, `ExprK QI`, `ExprK (FQ k)`, `AlgInput`;
   the last reaches no expression, known debts 46 and 48), and none of them is ordinary notation.
2. **No printer.** Answers come out in tower variables (`t1`, `t2`), in a substituted variable printed as `x`
   (trig, routed), or as tags.
3. **No dispatch.** The user must know which of `integrateExpr`, `routeExpr6`, `routeTrig3`, `runE` and the
   milestone runs applies.
4. **Producers are Python that emits Lean text** for the routed algebraic answers. So a routed answer needs a
   SymPy venv and an elaboration of `import Risch` per input.
5. **The meaning is not printed:** which theorem covers the answer, its conditions (positivity obligations, the
   excluded points, `Hyp`), and its genericity in parameters.
6. **Definite integrals have a theorem and a checker but no producer and no value printer.**

## 2. The proposal: one core, two front ends

The lead's design (second message): a command-line tool is the core. It reads ordinary notation and prints a
readable answer and JSON (verdict, antiderivative, conditions, covering theorem). On top of it, a Lean
`#integrate` command for the release, and soon after a small Python/SymPy bridge.

```
                 ┌──────────── untrusted ──────────────┐   ┌──── trusted (proved) ────┐
 "1/(2+cos x)" → parse → Sugar → desugar/trig rewrite → dispatch → integrateExpr / routeExpr6 /
                                                                  routeTrig3 / runE / checkRioboo
               ← readable text + JSON ← back-substitution printer ← certificate + covering theorem
```

### 2.1 The core: `lake exe certirisch`

```text
$ certirisch '1/(2 + cos(x))'
input   1/(2 + cos(x))
read as 1/(2 + (exp(i*x) + exp(-(i*x)))/2)          [trig rewrite, ADR 0018 E1]
route   trig (t = tan(x/2)), direct
verdict integral
answer  (2/sqrt(3))*atan(tan(x/2)/sqrt(3))
        valid on every interval between the poles of tan(x/2) (x = π + 2kπ); the continuous antiderivative on all
        of ℝ adds (2π/√3)·⌊(x + π)/(2π)⌋                               [A6d-1a; A6d-1b form]
theorem routeTrig3_sound; trig_cross_of_hyps (interval reading)
```

with `--json` giving the same as one object:

```json
{"input": "1/(2 + cos(x))", "parsed": "…canonical text…", "parsed_tree": […],
 "obligations": [], "route": "trig", "verdict": "integral",
 "antiderivative": {"text": "…", "certificate_form": {"var": "t", "t": "tan(x/2)", "v": "0", "logs": [],
                    "roots": [{"R": "z^2 + 1/3", "S": "3*z + t"}]}},
 "conditions": [{"kind": "excluded", "where": "x = pi + 2*k*pi", "note": "jump 2*pi/sqrt(3)"}],
 "theorems": [{"name": "routeTrig3_sound", "file": "Risch/Trig/Run3.lean", "reading": "every realization"},
              {"name": "trig_cross_of_hyps", "reading": "real intervals"}],
 "hypotheses": [], "caveats": [], "version": {"commit": "…", "toolchain": "…"}}
```

Its parts, by trust:

| Part | Trust | Notes |
|---|---|---|
| **Parser** (string → `Sugar`) | untrusted | A Pratt parser in Lean, so the executable needs no Python. Ordinary notation: `+ - * / ^`, `sqrt`, `exp`, `log`, `sin cos tan cot sec csc`, the hyperbolic functions, `pi`/`E` refused (constants not in ℚ, or routed to `integrateC` later), named parameters (`--param n` or any identifier other than `x`). Extends `Risch.Build.Sugar` with `fn` names and a `param` node. |
| **Desugaring** | untrusted, already exists | `Risch.Build.desugar` (ADR 0008 S6), with its positivity obligations. The trig rewrite (`cos a = (e^{ia}+e^{−ia})/2`, …) moves from `scripts/trig_frontend.py` to Lean, targeting `ExprK QI`. |
| **Dispatcher** | untrusted | Picks the route syntactically: parameters → `runE` over `FQ k`; trig → `routeTrig3`; otherwise `integrateExpr`, then `routeExpr6` on a routable report (`rootOverLog`, `expPair`). Each route's own refusal is printed as is, and the dispatcher never turns a refusal into a different verdict. |
| **The runs** | trusted | Unchanged. The CLI calls the signed-off entry points with their own producers: empty producers at first (§2.4). |
| **Back-substitution printer** | untrusted | Replaces tower variables by their subterms (`o.vals`), the trig `t` by `tan(qx/2)`, the routed `t` by its coordinate in `(x, y)` with `y` the principal radical, and `c_i` by the user's parameter names. Root sums are printed as `Σ_{R(z)=0} z·log S(z, x)` always, and as arctangents only where a Rioboo chain is checked (§2.3). |
| **Theorem table** | untrusted text, checked | A static map from (route, verdict) to theorem names. A self-test checks that every name it prints exists (`#check`, as `check_lemma_map.py` does). |
| **JSON** | untrusted | A stable schema, versioned (`"schema": 1`). |

**Echo and closure checks** (they make the untrusted parts visible or checked):

- *Echo.* The "read as" line is printed from the `Expr`/`ExprK` the run actually receives (the trusted input), not
  from the user's string. A round-trip self-test, `parse (print e) = e`, runs on every corpus expression.
- *Printed antiderivatives checked by the library.* When the printed antiderivative is an `Expr` (rational
  constants, exp/log only), the CLI re-parses its own printed text into `G` and runs `integrateC e G x₀` (ADR
  0026). `integrateC_hasDerivAt_all` then certifies `G′ = e` wherever the conditions hold, so a printer bug cannot
  pass silently on those answers. For answers outside `Expr` (root sums with algebraic constants, `i`, `tan(x/2)`)
  the certificate form is printed beside the readable form, and the readable form is marked "display only".

**Definite integrals** (`--from a --to b`): only for `integrateExpr` answers, and only when a Rioboo certificate is
found and `checkRioboo` accepts it. Then the CLI prints the value as `G(b) − G(a)` in closed form, with
`integrateExpr_definite` as the theorem. This needs a Rioboo-certificate producer, which does not exist (§3). Until
then the CLI prints the antiderivative and says "definite value not certified": it never prints a number computed
by naive substitution (the jump of the naive antiderivative of `1/(2 + cos x)` is the standard example of why).

### 2.2 `#integrate` (for the release)

```lean
import CertiRisch.Integrate
#integrate "1/(2 + cos(x))"
#integrate "x^n" (params := [n])
#integrate "(x^4 - 3*x^2 + 6)/(x^6 - 5*x^4 + 5*x^2 + 4)" from 1 to 2
```

- It is a thin elaborator command over the core: it calls the same parser, dispatcher, run and printer, and logs
  the readable text as an info message. There is one parser for both front ends.
- It evaluates with the compiled code (`#eval` semantics), not the kernel: the run is the verified procedure, and
  the covering theorem applies to its output, exactly as for the CLI. A `(proof := true)` option that states the
  answer as a theorem closed by `decide +kernel` is **not** proposed for the release: kernel runs cost up to 9 GB on
  `1/(2 + cos x)` and 25 GB on Bronstein's definite integral (ADR 0069 §11.2).
- It lives in a separate library (`CertiRisch.Integrate`, or `Scripts/`-like, outside `Risch/`), so it adds nothing
  to the trust base and needs no sign-off as a definition. Its own self-test (the round trip and the theorem-name
  check) runs in CI.

### 2.3 The Python/SymPy bridge (soon after)

```python
from certirisch import integrate
r = integrate("sqrt(1 - x**2)/x")             # a string: parsed with evaluate=False
r = integrate(sympy_expr)                      # an expression: warned that SymPy may already have rewritten it
r.verdict, r.antiderivative, r.conditions, r.theorems, r.read_as
```

- It translates the SymPy tree **node by node** into the CLI's notation, with no `simplify`, `expand`, `together`,
  `powsimp` or `radsimp` before translating. It parses strings with `parse_expr(..., evaluate=False)`, as
  `g0q_frontend.py` already does. SymPy's own construction-time rewriting (`sqrt(x)*sqrt(x) → x`,
  `(2*x)**(1/3) → 2**(1/3)*x**(1/3)`) is outside its reach, and the bridge says so when given an object instead of
  a string.
- It calls `certirisch --json` as a subprocess and **echoes back** `read_as`, the input as the Lean run received it.
- **Numerical check of the input:** the SymPy expression and the CLI's `parsed_tree`, evaluated with mpmath at
  seeded points (real points where the obligations hold, plus complex points with principal branches), must agree
  to a relative 1e-15. On a mismatch the bridge refuses and returns no verdict. This is `g0q_frontend.py`'s rule 3,
  reused.
- Optional, labelled informational: the numerical derivative of the printed antiderivative against the integrand.
- The bridge is untrusted. It adds no claim: the verdict and theorem are the CLI's.
- **Producers.** The bridge is where the routed algebraic answers come in, because their producers are already
  SymPy (`route_producers.py`). For that, the producers must emit their stored parts and certificates as JSON, and
  the CLI must read them (`--offers FILE`) instead of elaborating generated Lean text. This is new code on both
  sides (§3). Until then, `√(1−x²)/x` gets `integrateExpr`'s checked report (`rootOverLog`), printed as "needs the
  algebraic route: install the bridge" rather than as a failure.

### 2.4 Branch care

Each item is enforced where the notation enters, and each assumption is stated in the output.

- **Principal branches, as written.** `a^{p/q}` and `√a` become `exp((p/q)·log a)`, the principal branch, with the
  obligation `a > 0` printed (on the real line). Neither the parser nor the bridge applies `(x²)^{1/2} = x`,
  `√a·√b = √(ab)` or `(u^p)^{1/d} = u^{p/d}` (known debt 48's branch caveat). Each radical node stays a radical of
  its own radicand.
- **`log`.** `log(a^c) = c·log a` adds the obligation `a > 0` (as `desugar` already does). Answers print `log` as
  the certificate has it. Where a real reading is printed, it is `log|u|` with the interval statement
  (`realForm_cross_unconditional`) named.
- **Excluded points.** Every answer with an interval reading lists the points the theorem excludes: zeros of log
  arguments, root-sum points, the poles of `tan(qx/2)` on the trig route. The text says whether the antiderivative
  is continuous across them (A6c, A6d-1a) and, for trig, gives the jump.
- **The routed `y`.** The back-substituted `y` is the principal `√(radicand)`, on the set where the radicand's
  obligation holds. The routed theorems (`*_germ6`) are germ statements at a point, so the text says "near every
  point of `0 < |x| < 1`", not "on (−1, 0) ∪ (0, 1) as one function".
- **Parameters.** `xⁿ` is answered over `ℚ(n)`: the text says "for symbolic `n`", and that special values (such as
  `n = −1`) are not covered by the answer. Real parameter values are AC-3's, in progress. Answers through a ledger
  (`ranGen`, `ranAbs`, `ranRel`) print their hypothesis (`ResultE.Hyp`, or `LedgerIndep` for the scope) under
  "hypotheses". `viaP` answers print none.
- **`notElementary`.** Printed with its strongest proved reading. For `integrateExpr`, `routeExpr6` and
  `routeTrig3`, that is "no elementary antiderivative in any realization, and none elementary on any real
  interval" (AC-1). For `runE`, it is the realization reading only, until AC-3.
- **Definite integrals.** Printed only when certified (§2.1). Never from a formula evaluated across an excluded
  point.

## 3. Rough sizes and order

| Item | Size (rough) | Notes |
|---|---|---|
| Parser (Pratt, Lean) + `Sugar` extension (trig names, parameters) | 300–450 lines | + the round-trip self-test |
| Trig rewrite to `ExprK QI` (from `trig_frontend.py`) | 100–150 | |
| Lifting `Expr` inputs to `ExprK (FQ k)` for parameters | 80–120 | `runE`'s input type |
| Dispatcher | 100–150 | |
| Printer (tower vars, trig `t`, routed `t`, parameters, root sums) | 300–500 | arctangent display only when a chain is checked |
| `integrateC` closure check of printed `Expr` answers | 50–100 | reuses ADR 0026 |
| Theorem table + name check | 50 + a test | |
| JSON schema + `main` | 150–200 | |
| `#integrate` | 80–150 | separate library |
| **Release subtotal** | **≈ 1,200–1,900** | no new trusted code |
| Python bridge (translate, echo, numerical check, tests) | 300–500 | reuses `g0q_frontend.py`'s checks |
| Producers emitting JSON + `--offers` reader | 300–600 | for the routed algebraic answers |
| Rioboo-certificate producer | 300–600 + spike | for certified definite integrals |

Order: parser and printer first, on `integrateExpr`; then trig; then parameters; then `#integrate`; then the
bridge; producers and Rioboo last.

Questions for the lead (no prior decision found: searched `notes/decisions/` and `notes/known-debt.md` for
"front end", "parser", "pretty", "#integrate", "lake exe", "CLI"; ADR 0008 S6 decided the untrusted sugar,
`desugar`, which this reuses; ADR 0065 §7 row C7 plans the algebraic-side expression front end, which this does not
replace):

1. Should the CLI live in this repository (a `lean_exe` beside the corpus runners), or in a separate package that
   depends on `CertiRisch`?
2. For the release, are routed algebraic answers (`√(1−x²)/x`) required? If so, the producers-as-JSON item moves
   before `#integrate`.
3. Should the readable output name one theorem per answer, or the full set (realization, germ, interval)?

## 4. Tutorial outline (worked examples)

Each example gives what one types, what is printed, **what the answer means** (the theorem and its reading), and
**what it does not mean**.

1. **`∫ x·eˣ`.** First run: reading `integral`, the antiderivative, the "read as" echo. Meaning: `integrateExpr_sound`
   in every realization, and one antiderivative on all of `ℝ` (`realForm_cross_unconditional`, no excluded
   points).
2. **`∫ e^{x²}`.** `notElementary` is a theorem: no elementary antiderivative in any realization
   (`integrateExpr_sound`), none elementary on any interval (`integrateExpr_notElementary_on`). It does not mean
   "no closed form at all": `erfi` is not elementary. A contrast with a CAS that answers with `erfi`.
3. **`∫ 1/x` and `∫ log x`: conditions.** Why `log x` carries the condition `x > 0`, and what `log|x|` on
   `x < 0` means (the real form).
4. **`∫ 1/(x² − 2)` and `∫ 1/(x² + 1)`: root sums.** Algebraic constants in the answer: the root sum
   `Σ z·log(x − z)`, and how it becomes `log` or `arctan`. Why `integrateRational` reports "needs an algebraic
   extension" where a root sum is needed, and how `integrateExpr` answers instead.
5. **`∫ 1/(2 + cos x)`.** The half-angle substitution; the readable answer and its jumps at `x = π + 2kπ`; the
   continuous antiderivative on `ℝ` (A6d-1a/1b). The integral over one period is `2π/√3`, not the naive `0`
   (`cos_period`, `Test/Adr69A6d1b.lean`).
6. **`∫ √(1−x²)/x`.** Principal branches and the domain `|x| < 1`; the genus-0 parametrization; the answer back in
   `x`; "near every point" (germs) versus "on an interval". With the bridge.
7. **`∫ xⁿ`.** Symbolic parameters: what "over `ℚ(n)`" means; why `n = −1` is not covered by the printed answer;
   `viaP` answers are unconditional.
8. **A conditional answer.** A `ranGen` input whose answer holds under `LedgerIndep` (constants such as `log 2` and
   `e` algebraically independent); the Schanuel boundary, and why the hypothesis is printed rather than assumed.
9. **A definite integral.** Bronstein's `∫₁² (x⁴−3x²+6)/(x⁶−5x⁴+5x²+4)`: the naive arctangent form is wrong across
   a pole of its argument, and Rioboo's form plus a checked subdivision give the certified value
   (`integrateExpr_definite`).
10. **Refusals and what they mean.** One input per refusal class: a mixed algebraic–transcendental tower, a
    singular plane curve (class C, not built), trig mixed with `exp`/`log` of `x`. Each refusal's reason, and why a
    refusal is not a `notElementary`. The inputs are to be picked from the corpus's recorded refusals when the
    tutorial is written (not run for this note).
11. **Reading the JSON, and citing a result.** The schema, the `theorems` field, and how to state a checked answer
    as a Lean `example` for a paper.

## 5. The lead's decisions (2026-12-15)

1. The tool lives in this repository, as its own Lake library and executable target, outside the trust base.
2. Routed algebraic answers are required at release. First estimate (a) the Python producers emitting JSON, called
   by the tool, against (b) porting the needed producers to Lean as untrusted code; prefer (b) unless it is much
   larger.
3. The JSON lists all readings; the text shows the main covering theorem with its conditions, plus a short "also
   proved" line. Trig answers print the continuous Rioboo/A6d-1b form, not the raw root sum.

Next: a staged plan with sizes, for sign-off.
