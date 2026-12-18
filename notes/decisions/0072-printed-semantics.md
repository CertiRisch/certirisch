# ADR 0072: F1, one real semantics for printed formulas

Status: **built on `adr72-f1` (2026-12-18), provisional** (§7): the lead lifted the hold and had F1 built with the §5
answers below as defaults, to be confirmed by the main session's review before F1's gate. Not merged.
Owner: the analytic-model session (mathematics); branch `adr72-f1`.

Context:
- ADR 0069 §30.1 item 1 and §30.9 decision 2 (F1, the completeness programme);
- ADR 0070 §24.2 and §24.7 (U12: proved display rewrites and their trace checker build on this ADR; one shared
  semantics, the lead, 2026-12-17).

The lead's requirement for this first draft: give a reading to **every** construct the printers emit, including `√`,
rational powers, `sec`, `csc`, `cot`, `tan(qx/2)`, `⌊·⌋` and the sum-over-roots form.

**Not in this ADR:** the parser's reading of printed text into `DExpr`, the trace format and checker, and the rewrite
lemmas. Those are U12's (ADR 0070 §24.2), built on these definitions.

## 1. The design in one paragraph

The printed language `DExpr` is the input language `Expr` plus the constructs the printers add. A `DExpr` has:
- a **total value** `val env t e : ℝ`, using Mathlib's conventions off the domain;
- a **domain** `DefinedAt env t e`.

This is the split `Expr` already has: `realValAt` and `Expr.conditions`.

**Sums over roots** are multivalued: the roots may be complex, and so are their logarithms. So they are not `DExpr`s.
- A printed answer is a `DForm`: a `DExpr` plus sums over roots.
- It is read on an interval by choosing continuous logarithms (`DForm.ReadsOn`).
- The claim an answer makes on an interval is `DForm.AntiderivOn`: its single-valued part is defined there, and a
  reading is an antiderivative there.

**Constants per interval (ADR 0070 §24.1 H1) are built in.** The claim is made interval by interval, and on a connected
interval any two readings differ by a constant (F1-U).

## 2. Definitions for sign-off (`~/scratch/f1/DraftF1.lean`, 192 lines, sha256 `b202092f0eb048c7…`; type-checked, no errors)

| id | definition |
|---|---|
| D-F1-E `DExpr` | `x`, `param i`, `rat q`, `pi`, `add`, `mul`, `neg`, `inv`, `zpow a k` (`k : ℤ`), `rpow a q` (`q : ℚ`), `exp`, `log`, `abs`, `sin` `cos` `tan` `cot` `sec` `csc`, `sinh` `cosh` `tanh` `coth` `sech` `csch`, `arctan`, `floor`, `algRoot P k` |
| D-F1-R `realRoots P` | the real roots of `P ∈ ℚ[X]`, distinct, in increasing order (a sorted `Finset` of `(P.map ℝ).roots`) |
| D-F1-V `DExpr.val env t` | componentwise with Mathlib's functions. `tan = sin/cos`, `cot = cos/sin`, `sec = 1/cos`, `csc = 1/sin`, `coth = 1/tanh`, `sech = 1/cosh`, `csch = 1/sinh`; `rpow a q = Real.rpow a q`; `floor a = ⌊a⌋` (as a real); `algRoot P k` = the `k`-th entry (from 0) of `realRoots P`, or `0` past the end |
| D-F1-D `DExpr.DefinedAt env t` | every subterm defined, and: `inv a`: `a ≠ 0`; `zpow a k`: `0 ≤ k ∨ a ≠ 0`; `rpow a q`, `log a`: `0 < a`; `tan`, `sec`: `cos a ≠ 0`; `cot`, `csc`: `sin a ≠ 0`; `coth`, `csch`: `a ≠ 0`; `algRoot P k`: `P ≠ 0 ∧ k < #realRoots P`. `floor` and `arctan` are defined everywhere |
| D-F1-O `DExpr.ofExpr` | `Expr` into `DExpr`, literally. `exp(q·log a)` stays as written; the printers' `a^q` is ADR 0070's rule A1, a U12 lemma |
| D-F1-S `RootSum` | `⟨R, A, S⟩`, `R, A ∈ ℚ[α]`, `S ∈ ℚ[α][x]`: the printed `Σ_{R(α)=0} A(α)·log S(α, x)` (today `A = α`) |
| D-F1-L `ContLog g I ℓ` | `ℓ` continuous on `I` and `exp ∘ ℓ = g` on `I` |
| D-F1-F `DForm` | `⟨main : DExpr, sums : List RootSum⟩` |
| D-F1-RO `DForm.ReadsOn env d I F` | for some continuous logarithms `ℓ_{j,α}` of `S_j(α, ·)` on `I` (each complex root `α` of `R_j`): `F t = val main t + Σ_j Re Σ_α A_j(α)·ℓ_{j,α}(t)` on `I` |
| D-F1-A `DForm.AntiderivOn env d f I` | `∃ F, ReadsOn env d I F ∧ ∀ t ∈ I, main.DefinedAt env t ∧ HasDerivAt F (f t) t` |

## 3. Statements for sign-off

| id | statement | status in the draft |
|---|---|---|
| F1-E1 `val_ofExpr` | `(ofExpr e).val env t = realValAt t e` | **proved** (one line) |
| F1-E2 `definedAt_ofExpr_iff` | `(ofExpr e).DefinedAt env t ↔ ∀ cd ∈ e.conditions, cd.RealHoldsAt t` | stated |
| F1-U `DForm.readsOn_sub_const` | on a preconnected `I`, two readings differ by a constant | stated |
| F1-N `DForm.exists_readsOn` | non-vacuity: if every `S(α, ·)` is nonzero on a preconnected `I`, a reading exists | stated |

F1-E1 and F1-E2 anchor the semantics to the one every route's theorems already use (`realValAt`, `conditions`).
F1-U and F1-N make `AntiderivOn` mean what "an antiderivative, up to a constant on each interval" says.

**Sanity facts** (proved in the draft):
- `sec 0 = 1`;
- `tan` is not defined at `π/2`;
- `log|x|` is defined at `−1` and `log x` is not;
- `⌊1/2⌋ = 0`;
- `x^(1/2)` is not defined at `0`;
- parameters read through the environment.

## 4. Printer fit: every construct the printers emit, and its reading

Constructs from ADR 0070 §24.1's rule table, and from the printers on `main` (`Tool/Syntax.pr`, `Answer`,
`RootSums`, `Rioboo`, `QuarticSplit`, `Hyperbolic`, `Trig`, `TrigBack`, `TrigSinCos`, `Run`'s floor
terms, `Param`), checked against `Tool/DispCheck.evalSrc`, today's numerical reading of printed text.

| printed | `DExpr` | note |
|---|---|---|
| `x` (or the input's variable), numbers, `p/q` | `x`, `rat` | |
| `a`, `b`, … (U5's parameters) | `param i` | read through `env`. U5's genericity conditions are the parametric answer's, not the semantics' |
| `+ − · /`, unary `−` | `add`, `mul`, `neg`, `inv` | `a/b = a·b⁻¹`, defined iff `b ≠ 0` |
| `aⁿ`, `a^(−n)` | `zpow` | |
| `√a`, `a^(p/q)` | `rpow a (1/2)`, `rpow a (p/q)` | **principal, `a > 0`**: the same reading as the input parser's `lower` (ADR 0070 §5). `√0` is excluded on purpose (no derivative there) |
| `√d` in a constant (`√2/8`, `13/(7√7)`) | `rpow (rat d) (1/2)` | |
| `e`, `exp(…)` | `exp (rat 1)`, `exp` | |
| `log(u)`, `log|u|` | `log u`, `log (abs u)` | rule A3 prints `log|u|`; G8 drops the bars where `u > 0` |
| `|u|` elsewhere | `abs` | |
| `sin`, `cos`, `tan`, `cot`, `sec`, `csc` | the six constructors | G2, G5–G7 |
| `tan(qx/2)` | `tan (mul (rat (q/2)) x)` | G1: an ordinary `tan` of a rational multiple; no special form |
| `sinh`, `cosh` (and the other four on input) | the hyperbolic constructors | F1 |
| `arctan(…)` | `arctan` | C3, D1, E1 |
| `arcsin(…)` (U6, RD4: `adr70-u6`'s `Tool/RadDisplay.lean`) | `arcsin` (added at the build, §7.2) | defined on `(−1, 1)`, where it has a derivative |
| `a^b`, `b` not a rational literal (`.exp (.mul b (.log a))` printed by `Tool/Syntax.pr`) | `exp (mul b (log a))` | no constructor: the printer's own reading (`a > 0` through `log`) |
| U5's symbolic exponents, e.g. `x^(n + 1)` | `exp (mul (add (param n) (rat 1)) (log x))` through `ofExpr` | domain `x > 0` (the `log`); added at the main session's review, §7.7 item 6 |
| `π` | `pi` | G3, G4 |
| `⌊θ/π + 1/2⌋`, `⌊(qx + π)/(2π)⌋` | `floor` | G3, G4. Continuity across a jump is a fact about the whole formula (`AntiderivOn`), not the domain |
| `Σ_{R(α)=0} α·log(S(α))` | a `RootSum` in `DForm.sums` | read on an interval by continuous logarithms. **Printer fit to confirm:** a `Σ` is only ever a summand of the answer, never inside another construct |
| a real algebraic constant without radicals (none printed today; `RootOf` is planned, ADR 0069 §30.2) | `algRoot P k` | the `k`-th real root in increasing order (from 0). Computable through ADR 0071's `isolate` (U12's checker can compare cells) |
| `sign(c)` in C3 | a computed rational constant | printed as `±`; no construct |
| special-function notes (`erf`, `Ei`, …) | none | names in notes, outside U12 (ADR 0070 §24.1) |

**Gaps found against `DispCheck.evalSrc`:**
- `DispCheck` reads `a^b` with `Float.pow` and no domain check. `DExpr` requires `a > 0` for a non-integer
  exponent, matching `lower`. A display `(-8)^(1/3)` would be undefined here; the printers never emit one.
- `DispCheck` has no reading for `Σ`. Answers with sums over roots are not checked numerically today.

## 5. Questions for the review and sign-off

1. **Rational powers and `√`: principal, base `> 0`** (as `lower`), not odd roots of negatives, and not `√0 = 0`?
2. **Sums over roots by continuous logarithms on each interval** (`ReadsOn`; ADR 0069's `ContLogLF` style), not a
   principal-branch value? A principal branch would make `AntiderivOn` fail where an `S(α, ·)` crosses the cut, at
   points where the integrand is continuous.
3. **`Σ` only as a summand** (`DForm`)? The main session to confirm no printer nests it.
4. **`algRoot` indexing:** real roots, increasing, from 0?
5. **Placement:** `Risch/Printed/Semantics.lean` (inside `Risch`: U12's checker theorem, a trusted statement,
   needs it), with its statement check joining `ci.yml` and `fullsuite.sh` (rule 14).

## 6. Build plan, size and stop rule

| piece | lines |
|---|---|
| definitions (as drafted) | 150–180 |
| F1-E2 (by induction over `Expr`, through `subterms`) | 80–150 |
| F1-U (continuous logarithms of one function differ by `2πik` on a connected set; the real part is constant) | 80–150 |
| F1-N (existence of continuous logarithms on an interval; ADR 0069's `contLogLF_exists` covers open sets) | 60–150 |
| tests: the sanity facts, plus a root sum read on `ℝ`. `Σ_{α²+1=0} α·log(x − α)` is an antiderivative of `−2/(1 + x²)`: a control on `ReadsOn`, both its value and its non-vacuity | 120–200 |
| statement check and its script | 100–150 |
| **total** | **590–980** |

I propose the stop rule **1,100**.

**Checklist notes:**
- No witnesses and no producer: these are definitions. Rule 9c applies to U12's traces, not here.
- Degenerate rows to test: `R` with no roots (`Σ` empty), `A = 0`, `S` vanishing somewhere on `I` (F1-N's
  hypothesis), and `algRoot` past the end.

**Numerical pre-check of the planned control** (the habit of checking statements before proving them):
- The reading `Re Σ_{α = ±i} α·Log(x − α)` has a numerical derivative equal to `−2/(1 + x²)` to 8 decimals at
  `x = −3, −0.5, 0, 0.7, 2.5`.
- The principal `Log` is continuous here, since `x ∓ i` never meets the cut.

## 7. Build (2026-12-18): provisional decisions, changes against the draft, results

### 7.1 The lead's instruction (verbatim)

> The hold is lifted; proceed with F1. The main session's review is partial (it's busy with U6), so: (a) add arcsin
> to DExpr, plus arccos and the inverse hyperbolic functions if the U6 displays print them (check the printer code);
> (b) answer §5 yourself where the code settles it: confirm from the printers whether Σ only ever appears as a
> summand, and whether any output needs √ or powers at 0; take principal powers with base > 0, continuous logs per
> interval, algRoot indexing as drafted, and Risch/Printed/Semantics.lean as defaults. Record these as provisional,
> to be confirmed by the main session's review before F1's gate. Then merge main and build. The deprecation cleanup
> can ride along if trivial; the localization-route design comes after F1.

### 7.2 What the printer code settles (read on `main`, merged into `adr72-f1` at e6685417, and on `origin/adr70-u6`)

- **(a) Inverse functions.** U6 prints `arcsin` (`Tool/RadDisplay.lean`, RD4: `arctan z = arcsin L + const`, the
  `fn := "arcsin"` terms). Neither `main` nor `adr70-u6` prints `arccos` or any inverse hyperbolic function: `arccos`,
  `acos` occur only in `Tool/DispCheck.lean`'s numerical reader (accepted text, never emitted) and in
  `Tool/Syntax.lean`'s refused input names (`notYetInputNames`). So **`arcsin` is added; `arccos` and the inverse
  hyperbolics are not.** Domain: `|a| < 1` (open, as `√0` is excluded: no derivative at `±1`). DispCheck reads
  `|y| ≤ 1`; that is the display checker's tolerance, not a claim.
- **(b) §5.3, `Σ` only as a summand: confirmed.** Every printed `Σ` is joined at the top level with ` + `:
  `Tool/Run.lean`'s `join0` (the compact sums after the arctan terms), the U3 path (`answer := … printExpr baseE ++ " + "
  ++ rs`), and U5's `joinSums` (parametric). The routed displays (`Tool/Routed.lean`, `Tool/RadDisplay.lean`) return
  `none` when a root sum stays compact, and the trig files print no `Σ`. No printer nests `Σ` inside another construct.
- **(b) √ and powers at 0: none needed.** Every printed `√`/`a^(p/q)`/`a^b` is `Tool/Syntax.pr`'s rendering of
  `.exp (.mul q (.log a))` (an `Expr`, whose `logArg a` condition already requires `a > 0`, so F1-E2 gives the same
  domain), or `√d` for a positive integer `d` (`RootSums.sqrtE`, the rational-times-`√d` display); U6's routed
  radicals are built the same way (`Routed.lean`: "`exp((1/n)·log a)`, printed `sqrt(a)` or `a^(1/n)`"). So no output
  needs a power read at base `0`.
- **(b) A fit gap the code settles: `RootSum`'s coefficients.** The draft had `R, A ∈ ℚ[α]`, `S ∈ ℚ[α][x]`. The printers'
  `S(α)` has coefficients in the run's tower (`rootArgText g rs.S`: `exp`/`log` of `x`), and U5's parametric sums have
  parameters in `R` and `S` (`Run.lean`'s `sumText RE SE`). So `R` and `S` are now lists of `DExpr` coefficients
  (lowest first); `R`'s must not mention `x` (`hasX`, new) and are read at `x = 0`. This is a definition change against
  the drafted D-F1-S, recorded here for the review.

### 7.3 Provisional answers to §5 (defaults, the lead, 2026-12-18; to be confirmed by the main session's review)

1. Rational powers and `√`: principal, base `> 0` (as `lower`). (§7.2: no output needs base `0`.)
2. Sums over roots read by continuous logarithms on each interval (`ReadsOn`).
3. `Σ` only as a summand (`DForm`): confirmed from the code (§7.2).
4. `algRoot P k`: real roots, distinct, increasing, from `0` (as drafted; `realRoots_X_mul` tests the order).
5. Placement: `Risch/Printed/Semantics.lean`, imported from `Risch.lean`; statement check
   `Test/Adr72Statements.lean` with `scripts/test_adr72_statements.py`, in `ci.yml`'s statement step and `fullsuite.sh`.

### 7.4 Definitions and statements as built (changes against §2–§3)

| id | change | why |
|---|---|---|
| D-F1-E | `arcsin` added (after `arctan`) | §7.2 (a) |
| D-F1-V, D-F1-D | `arcsin a ↦ Real.arcsin a`, defined iff `|a| < 1` | §7.2 (a) |
| D-F1-X `DExpr.hasX` (new) | does a formula mention `x` | `R`'s coefficients must be constants |
| D-F1-S `RootSum` | `⟨R : List DExpr, A : ℚ[X], S : List DExpr⟩`; `polyR env` (R as a complex polynomial, coefficients read at `x = 0`), `roots env`, `argAt env α t`, `coefAt` | §7.2 (b), the fit gap |
| D-F1-W `RootSum.WellFormed env s I` (new) | `R`'s coefficients constant and defined, `polyR env ≠ 0`, `S`'s coefficients defined on `I` | `R = 0` would make an empty sum read `0` (control `ctl_rootSum_zero_R`) |
| D-F1-RO | sums indexed by `Fin d.sums.length` (`DForm.sumsVal`) | no `getD` default |
| D-F1-A | adds `∀ s ∈ d.sums, s.WellFormed env I` | as D-F1-W |
| F1-N | hypotheses `IsOpen I`, `Convex ℝ I`, and `ContinuousOn (s.argAt env α) I` (was: `IsPreconnected I` only) | with `DExpr` coefficients `S(α, ·)` need not be continuous (a `⌊·⌋` coefficient), and the lift through `exp` needs a contractible, locally path-connected domain; as ADR 0069's `contArg_exists` |

F1-E1, F1-E2 and F1-U are as drafted. Horner equations (`polyR_cons`, `argAt_cons`, `sumsVal_cons` and their `nil`
cases) are proved for concrete computation (the tests; U12).

### 7.5 Results

- `Risch/Printed/Semantics.lean` (447 lines, Risch imports only `Risch.Interval.Eval`): all four statements **proved**,
  no `sorry`, no warnings. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` for each.
- `Test/Adr72Printed.lean` (241 lines): sanity facts (`sec 0 = 1`, `sec(π/3) = 2`, `tan` undefined at `π/2`,
  `log|x|`/`log x` at `−1`, `⌊1/2⌋ = 0`, `x^(1/2)` undefined at `0` and defined at `4`, `arcsin` at `0`, `1/2`, `±1`,
  `algRoot` in range, past the end and for `P = 0`, `realRoots (X(X − 1)) = [0, 1]`, `hasX` guards);
  **`probe_rootSum`**: `Σ_{α²+1=0} α·log(x − α)` is an antiderivative of `−2/(1 + x²)` on `ℝ` (`AntiderivOn` proved,
  reading by principal logarithms); negative controls **`ctl_rootSum_wrong_sign`** (`A = −α`: refused, through F1-U)
  and **`ctl_rootSum_zero_R`** (`R = 0`: reads `0`, differentiates to `0`, and is refused by `WellFormed`), `R`
  mentioning `x`, an `S` coefficient undefined on the interval; `A = 0` (degenerate row) reads a constant.
- `Test/Adr72Statements.lean` (237 lines) and `scripts/test_adr72_statements.py` (163 lines): `DExpr` pinned by its
  recursor, `val`/`DefinedAt`/`hasX`/`ofExpr` constructor by constructor, every other D-F1-* by its body, the four
  statements in `∀`-form with `#same_binders`. Run: `Adr72Statements negative control passed (2 positive, 13 negative
  controls; path-test statement check passed (6 statements and #guards), 2 negative controls)`, 33 s.
- Mutation (checklist item 8): `python3 scripts/mutate_common.py notes/research/analytic-model/adr72/mutants-f1.json`,
  exit 0: **13 caught of 13**, no survivors (`mut-f1.out` beside the spec). The first run had one survivor, P9 (`sec`
  read as `cos`: `sec 0 = 1` cannot tell them apart); the test `sec(π/3) = 2` was added and it is caught.
- Size: 1,088 lines (module 447, tests 241, statement check 237, script 163) against the proposed stop rule 1,100.

### 7.6 Checklist notes

- Rule 9c: no witnesses and no producer (definitions only); U12's traces will carry them.
- Degenerate rows, each machine-checked: `R = 0` (`ctl_rootSum_zero_R`), `A = 0` (`FI 0`), `R` mentioning `x`, `S`
  undefined on `I`, `algRoot` past the end and with `P = 0`, `√0` (`rpow` at `0`), `arcsin` at `±1`, empty `I` (F1-U and
  F1-N's proofs), a disconnected `I` (F1-U requires `IsPreconnected`; the script's row 1).
- Non-vacuity (item 10): F1-N, and `probe_rootSum` exhibits a reading and an `AntiderivOn` on `ℝ`.
- Not done here: the full gate. Per the lead, the gate waits for the main session's review of §7.2–§7.4.


### 7.7 The main session's review of §7.2–§7.4 (2026-12-18, at the lead's request)

Read against `main` and `origin/adr70-u6` (U6's printers: `Tool/Routed.lean`, `Tool/RadDisplay.lean`, the U6 wiring in
`Tool/Run.lean`).

1. **`arcsin` added, domain `|a| < 1`: confirmed.** U6 prints `arcsin` only (RD4/RD4b: `arcsin(x)`, `arcsin(√x)`,
   `arcsin(3x/√21)`, `arcsin((x³ − 12x² − 6x − 10)/(x + 2)³)`); no printer emits `arccos` or an inverse hyperbolic
   function (U6 prints `arsinh`/`arcosh` in their log forms, `log|x + √(x² + 1)|`).
2. **`Σ` only as a top-level summand: confirmed.** U6's routed displays never print `Σ` (they give up when a root sum
   stays compact); the other printers join `Σ` at the top level, as §7.2 says.
3. **No output needs `√` or a power at `0`: confirmed, with one remark.** U6's radicals are `exp((1/n)·log a)` with `a`
   the input's own radicand, or `√d` for a positive integer `d`. The one place a display builds a new radicand is RD4's
   `arcsin(±√(L²))` with `L²` a polynomial: if `L²` vanished at an interior point of an interval, the formula would
   simply be undefined there (`DefinedAt` fails), and the claim is made on intervals avoiding it, so the semantics
   still never needs `√0`. In the outputs seen (`arcsin(√x)` for `√x/√(1 − x)`), such a zero is also a point where the
   input is undefined.
4. **Continuous logs per interval, `algRoot` from 0 increasing, `Risch/Printed/Semantics.lean`: agreed.** No printer
   emits `algRoot` today; the indexing is free to choose.
5. **The three changes beyond the draft:**
   - `RootSum`'s `R` and `S` as lists of `DExpr` coefficients: needed and right (tower generators in `S`, U5's
     parameters in `R` and `S`); `R`'s coefficients without `x`: right.
   - `WellFormed` requiring `R ≠ 0`: right; no printer prints a sum over the roots of `0`.
   - F1-N's hypotheses `I` open and convex, `S(α, ·)` continuous on `I`: fine **provided** `S(α, ·)`'s
     non-vanishing on `I` (the draft's "every `S(α, ·)` nonzero on `I`") is still assumed, in F1-N or in what
     `ReadsOn`'s continuous logarithms require: a continuous logarithm of `x` on `(−1, 1)` does not exist. Please
     confirm where it is stated (F1-N is proved, so it must be).
6. **Constructs U6's displays add, beyond §4's table:** `arcsin` (item 1); none other. They also use, all within the
   existing constructors: odd powers of a square root (`√(x + 1)⁵`, `zpow (rpow a (1/2)) 5`), `log|·|` with `abs`,
   `k·√σ` constants, and factored denominators (`zpow` of polynomials). **One fit-table addition from U5 (not U6):**
   powers with a symbolic exponent, printed `x^(n + 1)`, are `exp((n + 1)·log x)` in the printer (`ofExpr` keeps them
   literally, as rational powers; the printed `a^b` is rule A1's, a U12 lemma), domain `a > 0` from the `log`.

Nothing here blocks F1's gate, except confirming item 5's non-vanishing hypothesis.

### 7.8 Item 5 settled: where `S(α, ·) ≠ 0` on `I` is stated (2026-12-18)

The lead's relay of §7.7 asked to confirm where F1-N assumes `S(α, ·)` nonzero on `I`, and to add it if missing. It
was not missing; it is stated in both places the review names:

- **In F1-N**, as its hypothesis `h0 : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ∀ t ∈ I, s.argAt env α t ≠ 0`
  (`Risch/Printed/Semantics.lean`; pinned in `∀`-form by `Test/Adr72Statements.lean`), next to the new continuity
  hypothesis `hc`. The draft's `h` is kept as `h0`.
- **In what `ReadsOn` requires**: D-F1-L `ContLog g I ℓ` includes `exp (ℓ t) = g t` on `I`, and `exp` never vanishes,
  so any reading forces `S(α, t) ≠ 0` on `I`. This is now a proved lemma, `ContLog.ne_zero` (no definition changed).
  So `x` on `(−1, 1)` has no reading: the review's example.

The fit table (§4) has the row for U5's symbolic exponents (§7.7 item 6).
