# ADR 0072: F1, one real semantics for printed formulas

Status: draft, for review (printer fit, by the main session via the lead) and sign-off (2026-12-18). Nothing built.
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
