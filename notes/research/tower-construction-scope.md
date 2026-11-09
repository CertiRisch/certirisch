# Tower construction from exp/log expressions: scoping (draft for ADR 0008)

Status: **scoped proposal, parked** (lead, 2026-11-08). The lead's decisions on §6's questions are
recorded at the end of §6; where they differ from the text above (rescaling, §3.3–3.6), §6 wins.
Research and design only: no library change.
Branch `towers-scope` (worktree `~/scratch/wt-towers`, from `origin/main` `dfea884`), 2026-11-08.

The goal (lead's brief): from an exp/log expression over `ℚ(x)`, build a **regular** tower and an
element representing the expression, using ADR 0006's tower check and its witnesses to rewrite
irregular steps. Where the rewriting would need a **new constant** (`log 2`, `e`) or an
**algebraic function** (`√x`), report that precisely.

Everything below is *our reading* unless a page is cited. Lean code blocks are **design sketches**:
new names, not `#check`ed, not compiled. The Mathlib names this note relies on were `#check`ed on
the pinned Mathlib (Appendix B). The prototype (`tower-construction-proto.py`, next to this note)
is untrusted research code: SymPy does the algebra and nothing in it is proved.

## Summary

- **What exists.** `scripts/make_expcorpus.py` builds towers with SymPy's
  `DifferentialExtension` (unverified; it rewrites with laws that ignore branches, and introduces
  `log 2` silently). Lean has towers (`Tower`, `Step`, `Lvl`, `Tower.D`), realizations, and since
  ADR 0006 an exact check with witnesses (`checkTower`, `stepFrom`). Lean has **no expression
  type and no semantics for expressions**. A realization fixes each generator only up to a
  constant, so it cannot tell `log(2x)` from `log x`. Some stronger semantics is needed.
- **What can be rewritten within ℚ.** At an irregular step the check's witness gives
  - for `log u`: `uᴺ = κ·∏ρⱼ^{kⱼ}` with `κ ∈ ℚ`;
  - for `exp b`: `N·b = q + Σ kⱼθⱼ` with `q ∈ ℚ`.

  These constants are rational because the tower below is regular. The step can be rewritten within
  ℚ iff
  - log: `κ = 1`;
  - exp: `q = 0`, and every log-step exponent `kⱼ` is divisible by `N`. When `N > 1`, earlier exp
    generators are rescaled first (`eˣ = (e^{x/2})²`).

  Otherwise:
  - `κ ≠ 1` gives the new constant `log κ`;
  - `q ≠ 0` gives the new constant `e^q`;
  - a log-step exponent not divisible by `N` gives an algebraic relation, as in
    `exp(log(x)/2)² = x`.
- **Corpus.** The prototype classifies the 124 entries `make_expcorpus.py` excluded as follows:
  - 78 algebraic;
  - 8 new constants;
  - 38 outside exp/log: 33 trigonometric, 4 parse artifacts (`F0`), and 1 constant `e` in the input.

  It builds 168 of the 173 accepted entries without help. The other 5 need the preprocessing
  `make_expcorpus.py` already does (floats, hyperbolic functions).
- **Design.**
  - An `Expr` syntax.
  - A semantics in an abstract **exp/log structure**: a differential field with partial `E`, `Lg`,
    the derivative laws, `E(a+b) = E a·E b`, `E∘Lg = id` on a "positive" set, and `Lg∘E = id`.
    It is modelled by real functions on an interval where the log arguments are positive.
  - A builder that is **untrusted search**, whose output is a **certificate** checked by a verified
    checker. This is the pattern `RischResult.integral` already uses.
  - The headline: for every exp/log structure in which the expression is defined, the tower element
    maps to the expression's value under a differential field embedding. Every report (new
    constant, algebraic, undefined) states a relation that is checked and proved.
- **Beyond ℚ.** New constants can be adjoined as formal transcendentals (the tower language can
  already state them: `exp 0` has derivative 0). But:
  - every regularity statement must move to constants `ℚ(c₁,…,c_k)`;
  - `notElementary` answers become conditional on the `cᵢ` being algebraically independent, which
    for `e` and `log 2` is open; Schanuel's conjecture would give it.

  Recommendation: not before v2. ADR 0008 only reports new constants precisely.
- **Estimate.** Stages 0–6: about 3,400–9,300 lines and 13–33 focused weeks. Earlier estimates in
  this project ran low by up to 10×. The main risk is the embedding lemma (§3.5, S3), behind a
  timebox. The real-analytic model (the Q5 bridge, and the meaningful non-vacuity witness) is a
  separate, optional stage.

---

## 1. What exists

### 1.1 Python: `scripts/make_expcorpus.py`

- **Towers come from SymPy 1.14's `DifferentialExtension(f, x)`**, unverified. The script copies
  SymPy's extensions in order (`DE.exts`, `DE.extargs`) into the JSON step list
  `["exp", e] | ["log", e]`, and the integrand `DE.fa/DE.fd` into an expression tree. It rejects
  an entry (`corpus/explog_excluded.json`) on an algebraic or tangent step, a non-rational
  constant, a parameter, or a float that is not a short decimal.
- **What SymPy does at an irregular step** (`sympy/integrals/risch.py`, `_exp_part` and
  `_log_part`, read for this note):
  - **log:** `is_deriv_k` succeeds, and SymPy substitutes `log(const) + u`. That is how `log 2`
    and `log 3` appear: 4 + 2 excluded entries, with reason "not a rational expression in the
    tower: log(2)".
  - **exp, `n = 1`:** substitutes `exp(const)·∏ uᵢ^{pᵢ}`. The constant `exp(const)` is dropped
    into a TODO: "Add something to backsubs to put exp(const*p) back together".
  - **exp, `n > 1`:** if `const ≠ 0` or several factors, rewrites and restarts the whole build.
    Otherwise it raises "Cannot integrate over algebraic extensions" (e.g. `exp(log(x)/2)`).
  - Before all this, `integer_powers` picks a common generator (`e^{x/2}` for `eˣ, e^{x/2}`).
  - These rewrites assume `log(ab) = log a + log b` and `exp(log u) = u`, branch-free. Over ℝ the
    first needs `a, b > 0`, and over ℂ it fails by multiples of `2πi` (§2.5).
- **Rewrites made by hand** are recorded in the entries' notes:
  - `S-hexp-e9`: the constant factor `e⁹` dropped;
  - `S-issue23948`: `log 5` replaced by `2` ("the identity is polynomial in this constant");
  - `S-ri-logxx`: `log(xˣ)`, which SymPy rewrites to `x·log x`;
  - `S-ri-logsqrt`: `log(√x) = log(x)/2`.
- **Hand-given towers** (`H-…` entries) bypass SymPy (`tower`, `f` given in the entry).
- **Nondeterminism:** SymPy picks `eˣ` or `e^{−x}` as the generator by set iteration order. A fixed
  hash seed stabilizes 16 of 17 such entries, but `R-exp-1162` still varies, so the committed JSON
  is the reference (the script's `__main__` comment). A deterministic builder removes this.

### 1.2 Lean

- **Towers** (`Risch/Tower/Level.lean`; S10, S11, S13, S17):
  - `Lvl n` is a computable field: `Lvl 0 = Frac ℚ`, and `Lvl (n+1) = Frac (Lvl n)`. Every
    generator is transcendental **by construction**.
  - `Step n` is `log u (hu : u ≠ 0)` or `exp b`. `Tower n` is built by `base | snoc T s`.
  - `Tower.D`: `x′ = 1`, `t′ = u′/u`, `t′ = b′·t`.
  - `IsRegularTower T`: every constant of `Lvl n` is rational. `TowerRelation T` is a non-rational
    constant `a`, with `D a = 0`.
- **ADR 0006's check** (`Risch/Structure/Check.lean`, D1–D4, signed off 2026-11-06):
  - `Tower.theta`, `Tower.rad`, `Tower.w` give per step `θᵢ`, `ρᵢ` and `wᵢ = θᵢ′ = ρᵢ′/ρᵢ`:
    `(tᵢ, u, u′/u)` for `log u`, and `(b, tᵢ, b′)` for `exp b`.
  - `spanQ` is exact ℚ-span membership, with a witness `r`.
  - `stepFrom` turns a span witness into the new constant: `t − Σ rⱼθⱼ` for log, `tᴺ/z` for exp,
    with `N = denL r` and `z = ∏ ρⱼ^{N rⱼ}` (`radProd`, `expWitness`).
  - `checkTower` runs bottom-up. Its statements (`Risch/Structure/Statements.lean`):
    - S6, `checkTower_regular_iff`: `regular` iff `IsRegularTower`;
    - S6a, `stepCheck_spec`: one step over a regular tower;
    - S6c, `stepFrom_relation_iff`: the step logic accepts exactly correct witnesses, on any tower;
    - S7, `checkTower_ne_failed`;
    - S2/S3, `logDeriv_isDeriv_iff`, `deriv_isLogDerivRadical_iff`: Cor. 9.3.1 on towers.
- **Realizations** (`Risch/Tower/Realization.lean`, S12): a `Realization T C L` is
  - a ring hom `ρ : Lvl n →+* L` commuting with the derivations,
  - with `C`'s image constant, constants of `L` exactly `C`, and `L` generated over `C`.

  Related facts: `exists_realization` (every regular tower has one, over every algebraically
  closed `C`); `isRegularTower_of_realization` (over `C` algebraic over ℚ, a realization forces
  regularity); `Realization.algebraicIndependent`. `RischResult.Holds`
  (`Risch/Run/RischSound.lean`) says what each answer means in a realization. The headlines
  quantify over realizations with `[IsAlgClosed C]`.
- **Expressions: none in `Risch/`.** The only expression trees are in the unverified runner
  `Scripts/ExpCorpus.lean`:
  - its `eval` reads a JSON tree (rationals, `x`, `tᵢ`, `+ * - neg / ^`) straight into `Lvl n`;
  - its `build` folds `["exp", e] | ["log", e]` into a `Tower`, and throws on `log 0` and on
    division by zero.

  The trees refer to generators `tᵢ`; there is no `exp`/`log` node and no meaning.
- **No analytic semantics.** `Risch/` has no `Real.exp`, `Real.log` or `Complex.exp`. All
  statements are differential-algebraic (e.g. `Risch/Examples/Gaussian.lean` takes any `t` with
  `t′ = −2X·t`). `notes/formal-spec.md` §7 Q5 ("field vs function statements") is open.

### 1.3 Why realizations are not enough

A realization fixes each generator only up to a constant: `ρ(t)` is *some* `y` with `y′ = ρ(u)′/ρ(u)`
(log), or `y′/y = ρ(b)′` (exp). ADR 0006 (A3, the `risch_correct` row) already notes that over `ℂ`
the irregular tower `log x, log x²` has a realization with `t₂ ↦ 2T + π`.

So "the element represents the expression" cannot be "some realization maps it to the
expression": the rewrite `log(2x) ↦ log x` passes that test, and it is wrong by `log 2`.
- **The test it passes.** The differential map `t₂ ↦ t₁` commutes with `D`, because both
  logarithms have derivative `1/x`.
- **Why it is wrong.** Take `f = e^x/x − e^x/(x + log(2x) − log x)`. It is `0` (integrable) if
  `log(2x) = log x`, and `e^x/x − e^x/(x + log 2)` (not elementary) otherwise.

Any useful semantics must pin the constants, and that means the functional equations of `exp`
and `log` (§3.2).

---

## 2. Which irregular steps can be rewritten within ℚ

### 2.1 What the witnesses say

Fix a tower `T` that is regular so far, and a new step. ADR 0006's span answer `r ∈ ℚᵏ` (S5) gives,
with `N = denL r` and `kⱼ = N·rⱼ ∈ ℤ`:

- **`log u`**, with `u′/u = Σ rⱼwⱼ`.
  - `uᴺ/∏ρⱼ^{kⱼ}` has derivative 0. Its log-derivative is `N·u′/u − Σ kⱼwⱼ = 0`.
  - Since `T` is regular, it is a **rational** constant `κ`: `uᴺ = κ·∏ρⱼ^{kⱼ}`.
- **`exp b`**, with `b′ = Σ rⱼwⱼ`.
  - `N·b − Σ kⱼθⱼ` has derivative 0, so it is a rational `q`: `N·b = q + Σ kⱼθⱼ`.

Bronstein states the same two cases on p.285:
- log: "c = t − v ∈ Const(K(t)) and K(t) = C(c)(t₁,…,tₙ)";
- exp: "c = tᵉ/u ∈ Const(K(t)) and K(t) is algebraic over C(c)(t₁,…,tₙ) since tᵉ = cu".

Neither ADR 0006 nor Bronstein computes `κ` or `q`. Both are new here, and both are easy:
- they are constants of a regular tower, so rational (`IsRegularTower`);
- reading off the rational is a small executable function on `Lvl k` (an obligation: it returns
  the `q` with `a = (q : Lvl k)`).

With the laws of §3.2, `Lg(ρⱼ) = θⱼ` and `E(θⱼ) = ρⱼ` for every step:
- log step: `Lg(u) = t` by definition, and `E(Lg u) = u`;
- exp step: `E(b) = t` by definition, and `Lg(E b) = b`.

So the identities become:

```
N·log u = log κ + Σ kⱼθⱼ          i.e.   log u = Σ rⱼθⱼ + (log κ)/N
exp(b)ᴺ = e^q · ∏ ρⱼ^{kⱼ}
```

### 2.2 The classification

| step | witness data | outcome | example |
|---|---|---|---|
| `log u`, span `none` | — | **new generator** | `log(x+1)` over `log x` |
| `log u` | `κ = 1` (any `N`) | **rewrite in ℚ**: `log u = Σ rⱼθⱼ` (rational `rⱼ` are fine) | `log(x²)` over `log x` is `2t₁`; `log(x+1)` over `log((x+1)²)` is `t₁/2`; `log(eˣ)` is `x`; `log 1` is `0` |
| `log u` | `κ ∈ ℚ₊, κ ≠ 1` | **new constant `log κ`** | `log(2x)` over `log x`; `log 2`; `2ˣ = exp(x·log 2)`; `log(2eˣ)` over `eˣ` |
| `log u` | `κ < 0` | **new constant `log κ`**; no real interval makes all log arguments positive; over ℂ it is `iπ + log abs(κ)` (a statement about ℂ's branch, not about an `ExpLog` model: no structure has `−1 ∈ P`, so ADR 0008 v3 reports `κ = −1` as `undefined`; §6, the 2026-11-09 correction) | `log(−x)` over `log x` |
| `exp b`, span `none` | — | **new generator** | `e^{x+1}` (alone); `e^{x·log x}` (`xˣ`) |
| `exp b` | `q = 0`, `N = 1` | **rewrite in ℚ**: `exp b = ∏ρⱼ^{kⱼ}` | `e^{2x}` over `eˣ` is `t₁²`; `e^{x+x²}` over `eˣ, e^{x²}`; `exp(log x)` is `x`; `exp(2 log x)` is `x²`; `exp 0` is `1` |
| `exp b` | `q = 0`, `N > 1`, `N` divides every log-step `kⱼ` | **rescale, rewrite in ℚ**: replace each exp generator `exp(bⱼ)` with `N ∤ kⱼ` by `exp(bⱼ/m)` (`m = N/gcd(N,kⱼ)`); `exp(bⱼ) = exp(bⱼ/m)ᵐ` | `e^{x/2}` over `eˣ`: tower `e^{x/2}`, `eˣ = t₁²`; `e^{(x+x²)/2}` over `eˣ, e^{x²}` |
| `exp b` | `q = 0`, `N ∤ kⱼ` for some log step `j` | **algebraic**: `exp(b)ᴺ = ∏ρⱼ^{kⱼ}`, `N ≥ 2` | `√x = exp(log(x)/2)`; `x^{1/3}·eˣ`; `√(3e^{2x} − 6eˣ − 1)` |
| `exp b` | `q ≠ 0` | **new constant `e^{q/N}`** (if also `N > 1` with a bad `kⱼ`, also algebraic) | `e^{x+1}` over `eˣ` (`e`); `exp 1`; `e^{x/2+1}` over `eˣ` |
| any | the argument evaluates to `0` under `log`, or a divisor to `0` | **undefined** | `log(x − x)`, `1/(eˣ − eˣ)` |

Notes on the table:

- **Order matters only for the shape, never for the outcome class.** With `eˣ` and `e^{2x}` the
  first one met becomes the generator. The outcome class is the same either way (rewrite).
- **The check also deduplicates semantically.** `exp(x + 1 − 1)` after `exp(x)` is a rewrite with
  `N = 1, q = 0`. No syntactic simplifier is needed.
- **The builder never asks the check outside its call-site shape.** It adds a step only to a tower
  it has built regular, so S6a's `IsRegularTower T` hypothesis always holds. ADR 0006 records that
  `stepCheck` above an irregular level can wrongly say `regular`.
- **A new constant is genuinely forced by the subterms.** If `exp(b)ᴺ = E(q)·∏ρⱼ^{kⱼ}` with
  `q ≠ 0`, then `E(q)` is a constant in the field generated by the subterms' values. The same holds
  for `log κ`. Whether `E(q) ∉ ℚ` is a fact about the model: over ℝ it is the irrationality of
  `e^q` and `log κ`. A grep of the pinned Mathlib found neither, nor Hermite–Lindemann; only
  `NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean` exists. The claim is about
  **subterms**: `log(2x) − log x` has the constant value `log 2`, and the builder reports it, even
  though `∫ log 2 dx` is trivially elementary. That is the price of building every subterm
  (compositionality). A user can simplify first.
- **Is the algebraic report forced?** Not always. `exp(log(x²)/2)` is `abs(x)` over ℝ: the log part
  `x²` is a perfect square. Proving "no regular ℚ-tower contains this subterm" needs Kummer theory
  (stage S8, optional). See §2.5 for how the domain rule handles `log(x²)`.

### 2.3 Examples (prototype output)

`~/venvs/risch/bin/python -I notes/research/tower-construction-proto.py`: 29 examples, each with
its expected class; `mismatches: 0` (full output in Appendix A). A selection:

```
rewrite: log(x^2) over log x            -> tower [log x],          value 3*t1      (log x + log x²)
rewrite (rational r): log(x+1) over log(x^2+2x+1) -> [log(x²+2x+1)], 3*t1/2
rewrite: e^(x+x^2) over e^x, e^(x^2)    -> [exp x, exp x²],        2*t1*t2
rewrite: exp(2 log x) = x^2             -> [log x],                t1 + x**2
rescale: e^((x+x^2)/2) over e^x, e^(x^2)-> [exp(x/2), exp(x²/2)],  t1**2 + t1*t2 + t2**2
constant: e^(x+1) over e^x              -> newConstant: exp(x + 1)^1 = exp(1) * t1
constant: log(2x) over log x            -> newConstant: log 2*x = t1 + log(2)/1
constant: log(-x) over log x            -> newConstant: log -x = t1 + log(-1)/1
algebraic: sqrt x = exp(log(x)/2)       -> algebraic: exp(log(x)/2)^2 = x
undefined: log(x - x)                   -> undefined: log 0
```

The negative controls are the 4 regular inputs (`log x, log(x+1)`; `eˣ, e^{x²}`; `xˣ`; `e^{x+1}`
alone). Each must build a new generator per step, with no rewrite and no report. Each does.

### 2.4 The corpus

The prototype was run on both corpus files (commands in Appendix B; about 1 s each).

- **Accepted entries (173): 168 build** with no report. Their tower length equals SymPy's in 166
  of the 168. The other two are the hand-built `H-exp-x-plus-logx` entries (tower
  `log x, exp(x + t₁)` given by hand). From the expression `x·eˣ` alone the builder needs only
  `eˣ`. The 5 that do not build are the floats and hyperbolic functions that `finish()` in
  `make_expcorpus.py` rewrites before calling SymPy. The prototype reads the raw `f_sympy`.
- **Excluded entries (124):**

  | class | count | examples |
  |---|---|---|
  | algebraic | 78 | `exp(√(3x+5))`, `eˣ/√(1−e^{2x})`, `log(x + √(x²+1))`, `1/(x·√log x)`, `x^{1/3}·log x` |
  | new constant | 8 | `log 2`/`log 3`/`log 4` through `2ˣ`, `3^{x²+1}`, `4ˣ` (6); `2^{log x}`, `2^{log(7x−8)}` (2) |
  | not exp/log | 38 | trigonometric (33: `sin` 20, `cos` 10, `tan`, `cot`, `sec`); `F0(x)` (4: an unknown function in the Rubi source, a parse artifact); `x^E` (1: the constant `e` in the input) |

  So ADR 0008 would turn 8 + 1 exclusions into precise "needs `log 2`" (or "`e`") reports, and 78
  into precise algebraic reports. It would make **none** of the 124 integrable within the class.
  That is expected: SymPy already rewrites within ℚ, but without proof.
- One prototype bug found on the way is a design lesson. With the sugar rule
  `log(aᶜ) = c·log a`, the input `exp(log(x²)/2)` built to `x`. That is wrong over ℝ unless `x > 0`
  (§2.5).

### 2.5 Domains and branches

- **The laws hold only on a domain.** `Real.exp_log : 0 < x → exp (log x) = x`.
  `Real.log_mul : x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y`, but only because Mathlib's
  `Real.log` is `log abs(x)`. The real model therefore takes "positive" as the domain of `Lg`.
  Every log argument must then be positive on the chosen interval.
- **Complex functions are a model too, with a base-point branch** (corrected 2026-11-08 by the
  ADR 0008 review, finding M-2; this bullet first said "complex `exp` is not injective, so the laws
  below have no complex model", arguing that `Lg∘E = id` and `E(2πi) = 1` contradict each other).
  That argument holds only if `2πi ∈ A`, and `A` is the structure's choice. A model: `L` the
  meromorphic functions on a simply connected domain `D ∋ z₀`; `A` the holomorphic `f` on `D` with
  `f(z₀) ∈ ℝ` (a subgroup on which `exp` is injective: `exp f = exp g` gives `f − g ∈ 2πiℤ`, real
  at `z₀`, so `0`); `P` the zero-free holomorphic `g` with `g(z₀) > 0`; `E = exp ∘ ·` and `Lg` the
  unique logarithm in `A` (it exists because `D` is simply connected). All seven laws of ADR 0008's
  `ExpLog` hold. Its constants are `ℂ`. The intended model for integration over the reals is still
  real functions on an interval where the log arguments are positive (and the `exp` arguments have
  no pole, ADR 0008 review M-1); it matches how SymPy's rewrites are usually justified.
- **Sugar rules add obligations.** `log(aᶜ) = c·log a` for rational `c` needs `a > 0`, even when
  `a` is not itself a log argument. The builder must record `a` as a **positivity obligation**.
  The output is then "this element represents `e` on every interval where `o₁, …, o_m > 0`".
  `exp(log(x²)/2) = x` is correct under `x > 0`. Without the sugar rule it is reported as algebraic
  (`exp(…)² = x²`).
- **`κ < 0` can never be satisfied.** `log(−x)` next to `log x` would need `x > 0` and `−x > 0`.
  The report says so; over ℂ it is the constant `iπ`.

---

## 3. Design

### 3.1 Syntax

```lean
/-- Exp/log expressions over ℚ(x) (sketch; definition for sign-off). -/
inductive Expr where
  | x
  | rat (q : ℚ)
  | add (a b : Expr) | mul (a b : Expr) | neg (a : Expr) | inv (a : Expr)
  | zpow (a : Expr) (k : ℤ)
  | exp (a : Expr) | log (a : Expr)
  deriving DecidableEq
```

- **Sugar** lives in the parser (untrusted), not in `Expr`:
  - `a − b`, `a / b`;
  - `aᶜ` for rational non-integer `c`, which becomes `exp(c · log a)` and adds the obligation
    `a > 0`;
  - `log(aᶜ)`, which becomes `c·log a` with the obligation `a > 0`;
  - hyperbolic functions written with `exp`;
  - floats that are short decimals.

  The JSON format extends `Scripts/ExpCorpus.lean`'s trees with `["exp", e]` and `["log", e]`
  nodes, replacing the `tᵢ` atoms.
- **`Expr.subterms e`** lists the subterms in post-order, deduplicated syntactically. It is the
  checker's index set: everything a certificate or a report cites is a position in this list,
  **computed from `e`** (rule 9c).

### 3.2 Semantics: exp/log structures

```lean
/-- An exp/log structure on a differential field (sketch; definition for sign-off).
`A`: where `E` is defined; `P`: the "positive" elements, where `Lg` is defined. -/
structure ExpLog (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  P : Subgroup Lˣ
  E : L → L
  Lg : L → L
  E_mem : ∀ a ∈ A, ∃ p ∈ P, (p : L) = E a
  Lg_mem : ∀ p ∈ P, Lg p ∈ A
  E_add : ∀ a ∈ A, ∀ b ∈ A, E (a + b) = E a * E b
  E_Lg : ∀ p ∈ P, E (Lg p) = p
  Lg_E : ∀ a ∈ A, Lg (E a) = a
  deriv_E : ∀ a ∈ A, (E a)′ = a′ * E a
  deriv_Lg : ∀ p ∈ P, (Lg (p : L))′ = (p : L)′ / p
```

- **Derived laws.** `E 0 = 1`, and `Lg(uv) = Lg u + Lg v` on `P`:
  `Lg(uv) = Lg(E(Lg u)·E(Lg v)) = Lg(E(Lg u + Lg v)) = Lg u + Lg v`. So the axioms are only the
  homomorphism `E`, the two inverse laws, and the derivative laws.
- **`Expr.eval S X e : L`** is total (`inv 0 = 0`, `E`, `Lg` junk outside `A`, `P`).
  **`Expr.Defined S X e : Prop`** says:
  - every `inv`/negative `zpow` argument is nonzero;
  - every `log` argument is in `P`;
  - every `exp` argument `a` has `eval a / m ∈ A` for every `m ≥ 1`. Divisibility is needed for
    rescaled generators. It is a hypothesis about `e`'s subterms only, never about the output.
- **The intended model** is real-analytic functions on an open interval `I`:
  - the field is the fraction field of that ring (a domain by the identity theorem,
    `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `#check`ed), with derivation `deriv`;
  - `A` is the functions analytic on `I`, and `P` the positive ones;
  - `E = Real.exp ∘ ·` and `Lg = Real.log ∘ ·`.

  The laws come from `Real.exp_add`, `Real.exp_log`, `Real.log_exp` and the derivative lemmas
  (all `#check`ed). Constructing this model in Lean is stage S7 (§5).
- **Alternatives considered:**
  - *Realizations only / "up to constants"*: rejected (§1.3, `log(2x)`).
  - *Relational semantics* (each `exp a` denotes any `y` with `y′ = a′y`): the same defect, since
    each occurrence takes its own constant.
  - *Real functions directly in the statements*: this is formal-spec Q5. It needs a differential
    field of real functions, which Mathlib lacks. Keeping the abstract structure makes Q5 a
    separate model-construction stage instead of a prerequisite.
  - *Complex functions*: **a model, with the branch normalized at a base point** (§2.5, corrected
    2026-11-08; this line first said "no model"). Not an alternative to the abstract structure but
    another instance of it.

### 3.3 The certificate and the checker

**The builder is untrusted search; a verified checker validates its output.** This is the pattern
of `RischResult.integral c h`, which carries `checkTowerIntegral T f c = true`. Search, rescaling,
restarts and fuel need no proof. Only the checker and its soundness theorem are trusted.

A certificate for `e` (sketch):
- the tower `T : Tower n`;
- a value `R s : Lvl n` for each position `s` of `e.subterms` (with its level, for the induction:
  §5, risk 2);
- for each exp subterm `exp a`, a vector `k : Fin n → ℤ`;
- for each log subterm `log u`, an `N ≥ 1` and a `k : Fin n → ℤ`;
- for each exp step `i` of `T`, a subterm position `exp aᵢ` and an `mᵢ ≥ 1`;
- for each log step `i`, a log subterm position `log uᵢ`.

`checkRep e c` checks:

1. `checkTower T = .regular` (S6 gives `IsRegularTower T`).
2. **`R` follows the syntax.**
   - `R x = x` and `R (rat q) = q`;
   - `R (a+b) = R a + R b`, and likewise for `mul` and `neg`;
   - `R (inv a) = (R a)⁻¹` with `R a ≠ 0`; `zpow` likewise.
3. **Exp subterms:** `R a = Σ kⱼθⱼ` and `R (exp a) = ∏ ρⱼ^{kⱼ}` (D1's `theta`, `rad`;
   `combQ`, `radProd`).
4. **Log subterms:** `R u ≠ 0`, `(R u)ᴺ = ∏ ρⱼ^{kⱼ}`, and `R (log u) = Σ (kⱼ/N)·θⱼ`.
5. **Steps tie to `e`:**
   - exp step `i`: `mᵢ · bᵢ = R aᵢ`;
   - log step `i`: `uᵢ = R uᵢ'` for the cited subterm `log uᵢ'`.

   So every log argument of the tower is a log argument of `e` (the domain obligations cover the
   tower), and every exp argument is a fraction of an exp argument of `e`.

A new generator is the special case `k = eᵢ` (`N = 1`, `m = 1`). So one rule covers new
generators, rewrites and rescalings.

**Rule 9c table (draft):**

| input | witness or problem data |
|---|---|
| `e`, `e.subterms`, positions | problem data, computed by the checker |
| `T`, `R`, `k`, `N`, `mᵢ`, step citations | witnesses; each is checked against `e` |
| positivity obligations | computed: the `R u` of `e`'s log subterms, plus the parser's sugar obligations, which are stated in terms of the source `Expr` |
| report citations (§3.5) | positions in `e.subterms`, never a supplied sub-expression |

### 3.4 The builder

- **Traversal.** Walk `e.subterms` in order, keeping a regular tower and the values so far.
  - At `exp a` / `log u`, compute `R a` / `R u` and call `stepCheck` (S6a applies).
  - On `none`, `snoc` a new generator.
  - On `some r`, compute `N`, `k`, then `q` or `κ` (§2.1), and act on the table of §2.2.
- **Rescaling** rewrites `e` syntactically (`exp a ↦ (exp (a/m))ᵐ`) and restarts with fuel, as
  SymPy does. The certificate still refers to the original `e` (item 5's `mᵢ`), so the restart
  needs no proof. The prototype needed this restart; its first version looped because SymPy's
  `Mul` re-merges `exp` powers.
- **Output** (sketch):

  ```lean
  inductive BuildResult (e : Expr) where
    | ok (c : TowerRep e) (h : checkRep e c = true)
    | newConstant (w : ConstWitness e) (h : checkConst e w = true)
    | algebraic (w : AlgWitness e) (h : checkAlg e w = true)
    | undefined (w : UndefWitness e) (h : checkUndef e w = true)
    | failed   -- fuel or internal; a totality theorem is optional (S8)
  ```

- **Cost.** One `stepCheck` per exp/log subterm. ADR 0006 measured `checkTower` at 10.5 s on a
  3-level control after its L-2 fixes. The new costs:
  - the power checks `(R u)ᴺ = ∏ρʲ`;
  - extracting `κ`/`q`.

  `Frac` powers took 229 s at level 3 before `expWitness`. Expect the same issue; stop trigger T2.

### 3.5 Correctness statements (sketches, for sign-off)

**(Rep) Soundness of a certificate.**

```lean
theorem checkRep_sound (e : Expr) (c : TowerRep e) (h : checkRep e c = true) :
    IsRegularTower c.T ∧
    ∀ {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L),
      X′ = 1 → e.Defined S X →
      ∃ φ : Lvl c.n →+* L, (∀ a, φ (c.T.D a) = (φ a)′) ∧ φ (Lvl.x c.n) = X ∧
        ∀ s ∈ e.subterms, φ (c.R s) = s.eval S X
```

`φ` is defined on generators: `x ↦ X`, `tᵢ ↦ E(φ bᵢ)` or `Lg(φ uᵢ)`. Then the subterm equation
follows by induction on `e`, using the laws and checker items 2–5.

**The embedding lemma (the main new mathematics).** Extending `φ` from `Lvl k` to
`Lvl (k+1) = Frac (Lvl k)` needs `φ(tᵢ)` to be transcendental over `K₀ = φ(Lvl k)`. Nothing about
`L`'s constants is assumed; `K₀`'s constants are ℚ because `φ` is injective and the prefix is
regular.
- *exp step:* if `y = E(φ b)` were algebraic over `K₀`, the argument of Bronstein Thm 5.1.2
  gives `yᴺ = c·z` with `z ∈ K₀` and `c` constant. Then `N·b′ = z′/z`, contradicting S3.
- *log step:* if `y = Lg(φ u)` were algebraic over `K₀`, a trace argument gives
  `u′/u = D(Tr y/m) ∈ D(K₀)`, contradicting S2.

Bronstein cites Thms 5.1.1/5.1.2 for these on p.285. **Not checked here:**
- the exact form of the algebraic direction we need;
- whether Mathlib's Liouville file has the trace-commutes-with-derivation lemma in usable form.

This is the timeboxed risk T1.

**Reports.** Each report cites a position in `e.subterms` and proves, in every `ExpLog` in which the
subterms below it are defined, a relation for the values (`φ` from (Rep) on the partial tower):

- `newConstant` (log): `(ν u)ᴺ = κ·φ(∏ρʲ)` with `κ ∈ ℚ`, `κ ≠ 1`, `N ≥ 1`. So
  `c := ν(log u) − φ(Σ rⱼθⱼ)` is a constant with `E(N·c) = κ`.
- `newConstant` (exp): `(ν(exp a))ᴺ = E(q)·φ(∏ρʲ)` with `q ∈ ℚ`, `q ≠ 0`.
- `algebraic`: `(ν(exp a))ᴺ = φ(z)` with `N ≥ 2`, `z ∈ Lvl`, and the cited non-divisible log-step
  exponent. So `ν(exp a)` is algebraic over `φ(Lvl)`.
- `undefined`: the value of a `log` or `inv` argument is `φ(0) = 0`. So `e` is defined in **no**
  structure.

Only soundness of reports is proposed. Their completeness ("no regular ℚ-tower represents these
subterms") is S8, optional.

**(End to end) Integration of expressions.**
- `integrateExpr e` runs `buildTower e` and, on `ok c h`, calls `risch c.T (c.R e)`.
- **Corollary sketch:** if `Const L = C` is algebraically closed, then `K′ = C⟨φ(Lvl n)⟩ ⊆ L`, with
  the restricted derivation, is a `Realization` (constants `C`, injective, generated). So each
  `risch` answer `Holds` for `e.eval S X` in `K′`.
- **The real model's constants ℝ are not algebraically closed.** Transferring there needs
  `K′(√−1)`, with constants `ℂ` (Bronstein Lemma 3.3.4, cited p.286; **not read**). That is part
  of S7.

### 3.6 Sanity tests and degenerate settings (preview of the checklist)

- **Non-vacuity of `ExpLog`.** A cheap formal model for each regular tower that needs no rescaling:
  `L = Lvl n`, `A = ℤ-span{θⱼ}`, `P = ⟨ρⱼ⟩`, `E(Σkθ) = ∏ρᵏ`.
  - It is well defined because the `wⱼ` are ℚ-independent on a regular tower, so the `θⱼ` are
    independent modulo constants and the `ρⱼ` multiplicatively.
  - Its divisibility clause in `Defined` restricts it to inputs without `exp(b), exp(b/m)` pairs.
  - The real model (S7) is the meaningful witness.
- **Negative semantic control: `log(2x) = log x` is not forced.** Use a formal model on a tower
  with a constant step (`exp 0`, so `c′ = 0`), with `Lg 2 = c`. On the checker side: the forgery
  `R(log(2x)) = t₁` (claiming `κ = 1`) must be rejected.
- **Degenerate inputs:**
  - `e = rat q` and `e = x`: empty tower;
  - `log 1` and `exp 0`: zero `k`, `N = 1`;
  - `log 0` and `1/(eˣ − eˣ)`: undefined;
  - `exp(log 0)`: undefined below.
- **Degenerate witnesses (rule 9b forgeries for `checkRep`):**
  - `N = 0`;
  - `k` with trailing junk or the wrong length;
  - a log step whose argument is not any `R u`;
  - an exp step with `mᵢ = 0`;
  - `R` correct on all but one position;
  - `κ` hidden as `(2x)/(x)·…` (non-canonical encodings: `RatFn` `=` is representational);
  - an irregular `T` with otherwise consistent data;
  - an exp rewrite with `q ≠ 0` passed as `q = 0`.
- **Honest controls:**
  - the 4 regular examples of §2.3;
  - the 168 corpus entries;
  - `exp(x+1)` alone: a generator, not a report.

### 3.7 What needs the lead's sign-off (CLAUDE.md, "Definitions need human sign-off")

- `Expr`, `Expr.subterms`, `Expr.eval`, `Expr.Defined`, `ExpLog`. A headline depends on them.
- The certificate language and `checkRep`, and the report checkers. These are a new certificate
  checker, like `Risch/Certificate/Checker.lean`.
- The statements (Rep), the report statements, and the end-to-end corollary.
- Not the builder or the parser. They are untrusted, and the checker validates their output.

---

## 4. Beyond ℚ, and algebraic cases until v2

### 4.1 The constant problem

- **Constants arise from the input, not from the algorithm.** `log κ` for rational `κ`, `e^q`, and
  `iπ` arise exactly in the `newConstant` rows. Zero-testing among such constants is the
  elementary constant problem (`notes/feasibility.md` §2.1):
  - Richardson (1968) proves the identity problem undecidable for a class of real elementary
    expressions;
  - Richardson's zero test for elementary constants is always sound and terminates unless the
    input contains a counterexample to Schanuel's conjecture (ISSAC '92 p.108; ISSAC '94 p.285;
    as summarized in `r1-parametric-logderiv.md`, not re-read here).
- **What we know about these constants**, our understanding, unverified (no source in `sources/`
  was read for this item):
  - logs of distinct primes are ℚ-linearly independent, by unique factorization;
  - each `log p` and `e` is transcendental (Hermite–Lindemann);
  - algebraic independence of `e` and `log 2` is not known to us. Schanuel's conjecture with
    `z = (1, log 2)` would give it. Note that `1, log 2` are ℚ-independent because `log 2` is
    irrational.
- **Pinned Mathlib** has none of these facts, by grep: no irrationality of `exp`/`log` values, and
  only `Transcendental/Lindemann/AnalyticalPart.lean`. Even "`2ˣ` and `eˣ` form a regular tower"
  needs `log 2 ∉ ℚ`.
- **Bronstein 1990 (p.171)** avoids the problem by assumption: the algorithm is "given an explicit
  transcendence basis for the constant field over ℚ", and a non-integrability result "depends on
  the transcendence basis being correct" (`algebraic-case-bronstein-1990.md` §2).

### 4.2 What going beyond ℚ would take

1. **Representation: nothing new.**
   - `Step.exp 0` (or `log 1`) already adds a generator with derivative 0, a formal transcendental
     constant. Today it makes the tower irregular.
   - The builder would add `c = log 2` as such a step and rewrite `log(2x) = t + c`.
   - Logs of rationals reduce to logs of primes. `e^{q}` for `q ∈ (1/N)ℤ` is a power of a
     constant `e^{1/N}`, so `e` itself would enter as `exp 1` = a formal constant `ε` with `ε′ = 0`
     (and the builder rescales).
2. **Regularity relative to `C₀ = ℚ(c₁,…,c_k)`.** Every statement that says "constants are ℚ"
   changes: `IsRegularTower`, S1–S7, and every headline with `IsRegularTower`. The structure
   theorem needs Lemma 9.3.1 back, and the span check needs Bronstein's projection on a ℚ-basis of
   `C₀` containing 1 (p.285 and its footnote). `v2-structure-theorems.md` §2 already flags both.
3. **The integrator over constants `C₀`.**
   - Stages that use `ToRat` (rational constants) and ℚ-valued log coefficients (`c.logs : ℚ × Lvl`)
     change: residues and log coefficients live in `C₀`. ∫ `c/x` has residue `c`.
   - That is the certificate format question Q6 again, for towers.
   - It reopens much of Phase 3's executable code. Expect the scale of a v2 phase, not an ADR.
4. **Trust split.**
   - **`integral` answers survive unconditionally** if the certificate identity, read as an
     identity in `ℚ(c)(x)(t…)`, has no `c` in its denominators. A cheap extra check; then
     specializing `c ↦ log 2` is valid.
   - **`notElementary` answers are conditional:** they hold for realizations sending the `cᵢ` to
     algebraically independent constants. For `log 2` alone, that needs the transcendence of
     `log 2` (not in Mathlib). For `log 2, e` together it is open (Schanuel).
   - So the theorem would carry the independence as an explicit hypothesis, the honest form
     (feasibility §2.1: "restrict the constant field, assume Schanuel, or allow a verified
     'unknown'").

**Recommendation.**
- ADR 0008 reports new constants precisely, citing the forced relation, and goes no further.
- "Beyond ℚ" belongs with v2, after the structure theorem over `ℚ(c)` (`v2-structure-theorems.md`
  §2–3).
- Formalizing Hermite–Lindemann would make single-constant cases unconditional. It is a
  Mathlib-scale project of its own; we have not estimated it.

### 4.3 Algebraic cases until v2

- **Report.** The `algebraic` report states `exp(a)ᴺ = z`, `N ≥ 2`, at a cited subterm. This
  covers `√`, `x^{p/q}`, `√(eˣ…)`: 78 of the 124 excluded entries.
- **Sugar.** Rational powers inside logarithms (`log √x`, `log((3x+1)^{1/3})`) are rewritten by
  the sugar rule under a positivity obligation (§2.5). They never reach the report.
- **Perfect powers** (`exp(log(x²)/2) = abs(x)`):
  - without sugar, the `algebraic` report is honest (the relation holds), though the subterm is
    not "really" algebraic;
  - an optional refinement detects the perfect power, with a `branch` report or an obligation.
- **Until v2** (Bronstein 1990 scoping, `algebraic-case-bronstein-1990.md`):
  - no algebraic steps in `Lvl`;
  - the report lists the minimal relation (after maximal rescaling) and the subterm;
  - the corpus records these entries as "excluded: algebraic (checked report)" instead of
    "excluded by SymPy".

---

## 5. Estimates, staged plan, stop triggers

Weeks are focused person-weeks, as in ADRs 0003–0007. **Calibration:**
- P10 was estimated at about 1,200 lines and grew to 7,200–12,250 (ADR 0006, "Estimates").
  Widen the line counts accordingly.
- AI-assisted calendar time has been much shorter than the weeks (Phase 3: about a week).

| stage | content | lines | weeks | uncertainty |
|---|---|---|---|---|
| **S0** | ADR 0008: definitions (`Expr`, `eval`, `Defined`, `ExpLog`, certificate) and statements (Rep, reports, end to end) as compiling sketches; the pre-sign-off checklist (rule 9c table, degenerate rows with `#guard`s, failure-site table); **sign-off** | 300–700 | 1–2 | low |
| **S1** | `Expr` and its semantics; the formal `ExpLog` model of a regular tower (non-vacuity for towers without rescaling); the constant-step model (`log(2x) ≠ log x` not forced) | 400–1,000 | 1–3 | low–medium |
| **S2** | `checkRep` and the executable helpers: rational extraction from a constant, powers through `radProd`/`expWitness`-style polynomial building; negative controls and rule 9b forgeries; the corpus timing run | 600–1,500 | 2–4 | medium (cost: T2) |
| **S3** | **the embedding lemma** (§3.5): lawful values of a regular tower give a differential field hom; the algebraic direction of Thms 5.1.1/5.1.2 in `L`, from S2/S3 | 800–2,500 | 3–8 | **high** (T1) |
| **S4** | `checkRep_sound` (Rep): the induction over subterms and levels, the θ/level bookkeeping | 400–1,200 | 2–4 | medium |
| **S5** | the builder (traversal, `stepCheck`, `κ`/`q`, rescale and restart with fuel); `BuildResult`; report checkers and their soundness | 600–1,600 | 2–6 | medium |
| **S6** | `integrateExpr` and the end-to-end corollary (alg. closed constants); parser (JSON with `exp`/`log` nodes; sugar with obligations); `make_expcorpus.py` emits expressions; compare with the SymPy towers on all 297 entries | 300–800 | 2–6 | medium |
| *S7 (optional, separate ADR)* | the real-analytic model (fraction field of analytic functions on an interval, `deriv` as a local `Differential`, `Real.exp`/`Real.log`), complexification to constants `ℂ`; closes formal-spec Q5 for this class | 1,500–4,000+ | 6–16 | high |
| *S8 (optional, research)* | completeness: the builder never reports when the subterms have a regular ℚ-representation (Kummer theory for `algebraic`; for `newConstant`, needs `e^q`, `log κ ∉ ℚ` in the model) | unknown | — | high |

- **Subtotal S0–S6: 3,400–9,300 lines, 13–33 weeks.**
- **The risks:**
  1. **The embedding lemma (S3).** It is new on `L`; the project's monomial lemmas run on models
     `MO C m`, not on arbitrary `L`. The trace argument for the log step and Rosenlicht's
     `yᴺ ∈ K` argument for the exp step are standard on paper, but are not prototyped.
  2. **The level bookkeeping (S4).** `R s` lives at the top level, while `φ` is built level by
     level. The certificate should carry each value at its own level, with lifts, as ADR 0006 does
     for `θ`.
  3. **Kernel and compile cost (S2).** Power identities at levels 2–3.
  4. **The divisibility clause** in `Defined`, which the formal model only partly satisfies. The
     decision could move to S0. Alternatives: drop rescaling from the semantics (the builder then
     reports `exp(b), exp(b/m)` pairs), or accept the real model as the only full witness.

**Stop triggers:**
- **T0.** No Lean code before the S0 sign-off. Definitions and statements first, as for ADRs
  0005–0007.
- **T1, timebox the embedding lemma.** One week, exp step first (the harder one, as in ADR 0006).
  If it needs a Mathlib piece we do not have (e.g. trace commuting with the derivation on an
  algebraic extension in the needed form), or the prototype passes 600 lines, stop and report
  with options before S3 continues.
- **T2, cost.** Stop and rethink the power checks if either holds:
  - `checkRep` takes more than 10× `checkTower` on any corpus entry;
  - any accepted entry passes 300 s (the existing certificate budget).
- **T3, answer flips (rule 14).** Stop and report before committing if a corpus entry's answer
  changes between `integral` and `notElementary` when built from the expression instead of
  SymPy's tower. Also stop if the builder's tower is regular but `risch` disagrees with the
  recorded answer.
- **T4, axioms of `ExpLog`.** If S1 or S7 shows the signed-off axioms inconsistent or too weak
  for a model, stop. Do not patch the definition.
- **T5, fuel.** If the rescale loop exhausts its fuel on any corpus entry, investigate before
  claiming coverage. The prototype hit this once, from a SymPy artifact.
- **T6, scope creep.** Constants beyond ℚ or algebraic steps are out (§4). Any stage that seems
  to need them stops and comes back.

---

## 6. Questions for the lead

1. **Semantics.** Is the abstract `ExpLog` structure (partial `E`/`Lg`, positivity domain, real
   model as the intended one) the right meaning for "represents"? The alternatives (§3.2) all
   fail on `log(2x)` or have no model.
2. **Untrusted builder with a verified checker** (the `RischResult.integral` pattern), with builder
   totality and completeness optional (S8)?
3. **Positivity obligations.** Is it acceptable that the output says "valid where `o₁,…,o_m > 0`",
   and that sugar rules (`log(aᶜ)`) add obligations?
4. **Rescaling** (`eˣ` as `(e^{x/2})²`). Keep it, with the divisibility clause and its non-vacuity
   cost (risk 4)? Or report `exp(b), exp(b/m)` pairs in v1?
5. **S7 (the real model).** A separate ADR after S6, or part of this one? It is the only meaningful
   non-vacuity witness, and it closes Q5 for exp/log expressions.
6. **Beyond ℚ.** Do you agree to defer it to v2 (§4.2) and only report constants now?

### Decisions (lead, 2026-11-08)

**Tower construction is parked as a scoped proposal.** This note is merged as documentation. An
ADR 0008 would start from it, with these decisions:

1. **Meaning.** The exp/log structure (§3.2) is the intended meaning of "represents". It is to be
   checked by review when the ADR is drafted.
2. **Builder.** Untrusted builder, verified checker (§3.3–3.4).
3. **Positivity conditions.** Yes, they appear in the output (§2.5).
4. **Rescaling is deferred.** The builder reports `exp(b)`/`exp(b/m)` pairs instead (checker item
   5 with `mᵢ = 1`), unless the prototype showed many corpus entries need it. The count, measured
   for this decision (prototype instrumented to record each rescale; both corpus files):
   - 31 entries hit a rescale. 5 are excluded entries that end `algebraic` anyway.
   - **24 of the 26 accepted ones are artifacts of traversal order.** The base generator is
     itself an exp subterm: `eˣ` met after `e^{2x}` in R-exp-800–815, 1067, 1116, 1125, 1126,
     1162, 1220, S-hexp-ratexp, S-ri-float; `e^{x²}` in S-hexp-logx2, S-ri-gsoc; `e^{x³}` in
     R-exp-1196; `e^{x·log x}` in R-exp-1161.
   - An untrusted ordering pass in the builder removes these: among exp subterms whose arguments
     are ℚ-multiples of each other, take the base first, as SymPy's `integer_powers` does. The
     checker does not care about step order, so this needs no proof.
   - **2 genuinely need rescaling:** R-exp-1183 and R-exp-1184, `e^{3x}/(e^{2x} ± 1)`. The base
     `eˣ` is not a subterm. Both answer `integral` today on SymPy's tower `eˣ`. Under the decision
     they become checked `exp(2x)`/`exp(3x)` pair reports. That is a coverage loss of 2/173, not a
     flip between `integral` and `notElementary`; record it under rule 14 when the ADR is drafted.
   - So rescaling is not needed by many entries, and the deferral stands. Its consequence: the
     `div_mem`/divisibility clause in `Defined` (risk 4) goes away, and the formal `ExpLog` model
     of §3.6 becomes a full non-vacuity witness.
5. **S7** (the real-analytic model, formal-spec Q5) is a **separate ADR**.
6. **Transcendental constants** (`log 2`, `e`, §4.1–4.2) are deferred. **Number-field constants
   (`ℚ(i)` etc.) are a separate, independent question.**
   - Zero-testing is decidable there, so answers would be unconditional: no Schanuel, no
     transcendence facts.
   - They would bring in the **33 trigonometric exclusions** (§2.4).
   - What it would take, as an outline only (our reading; not scoped):
     - a base field other than `ℚ(x)`: `Lvl 0 = Frac ℚ` is hardwired today;
     - the structure theorem and the check over a number field, where Bronstein's projection on a
       ℚ-basis containing 1 (p.285) is computable;
     - a semantics for `sin`/`cos`. Either complex `exp` with `i`; or Bronstein's real
       tangent/arctangent towers (pp.285–291, Lemma 9.3.3, Thm 9.3.2), where the integrator has
       no tangent steps.
   - **Correction for the constants scoping (2026-11-08, ADR 0008 review M-2).** The outline above
     first said complex `exp` "has no `ExpLog` model (§2.5), so it needs a branch-aware meaning".
     That was wrong: complex functions on a simply connected domain, with the logarithm's branch
     normalized at a base point, are an `ExpLog` model (§2.5). Consequences for this question
     (the lead's decision 6 itself is unchanged):
     - **number-field and trigonometric constants may need no meaning beyond `ExpLog`**: with
       `i` among the constants, `sin`/`cos` are `(E(ix) − E(−ix))/2i` etc. in the complex model
       (`ix ∈ A` when `z₀ = 0`). In that model `−1 ∉ P`, so `log(−1)` stays undefined;
     - **`log(−1) = iπ` is outside every exp/log structure, whatever `A` is** (corrected
       2026-11-09 by the ADR 0008 re-review, M-1; this bullet first said "a meaning with
       `log(−1) = iπ` would need a different `A`"). In characteristic 0 no `ExpLog` has
       `−1 ∈ P`: with `c = Lg(−1)`, `E(2c) = 1` gives `2c = Lg 1 = 0`, so `c = 0` and
       `−1 = E 0 = 1` (ADR 0008 v3, `ExpLog.neg_one_not_mem_P`, machine-checked). Getting `iπ`
       needs a different treatment: dropping `Lg (E a) = a` (over ℂ, `exp` is not injective),
       i.e. a meaning beyond `ExpLog`. **This matters for the constants scoping:** `log` of a
       negative number, and `i` obtained as `exp(iπ/2)`, cannot come from the logarithm of an
       `ExpLog`. (Other negative constants are not excluded: a structure with `E 1 = −2` puts
       `−2` in `P`, `logNegTwo_defined`; `E` need not be continuous.) In ADR 0008, `κ = −1`
       reports are `undefined`; other `κ < 0` stay `logConst`;
     - **the end-to-end theorem's `IsAlgClosed C` applies directly** in the complex model (its
       constants are `ℂ`), after restricting to the subfield the expression generates (the
       restriction of an `ExpLog` to a subfield is generic: `A' = {a ∈ A ∩ L' : E a ∈ L'}`,
       `P' = E(A')`), with no complexification step. ADR 0008's S7 ADR should weigh this route
       against complexifying the real model.

---

## Appendix A: prototype output

`~/venvs/risch/bin/python -I notes/research/tower-construction-proto.py` (2026-11-08):

```
ok   regular: log x, log(x+1) -> ('ok', [('t1', 'log', 'x'), ('t2', 'log', 'x + 1')], 't1*t2')
ok   regular: e^x, e^(x^2) -> ('ok', [('t1', 'exp', 'x'), ('t2', 'exp', 'x**2')], 't1 + t2')
ok   regular: x^x -> ('ok', [('t1', 'log', 'x'), ('t2', 'exp', 't1*x')], 't2')
ok   regular: e^(x+1) alone -> ('ok', [('t1', 'exp', 'x + 1')], 't1')
ok   rewrite: log(x^2) over log x -> ('ok', [('t1', 'log', 'x')], '3*t1')
ok   rewrite: log x over log(x^2) -> ('ok', [('t1', 'log', 'x')], '3*t1')
ok   rewrite: log(x^2+2x+1) over log(x+1) -> ('ok', [('t1', 'log', 'x + 1')], '3*t1')
ok   rewrite (rational r): log(x+1) over log(x^2+2x+1) -> ('ok', [('t1', 'log', 'x**2 + 2*x + 1')], '3*t1/2')
ok   rewrite: e^(2x) over e^x -> ('ok', [('t1', 'exp', 'x')], 't1**2 + t1')
ok   rewrite: e^(x+x^2) over e^x, e^(x^2) -> ('ok', [('t1', 'exp', 'x'), ('t2', 'exp', 'x**2')], '2*t1*t2')
ok   rewrite: exp(log x) = x -> ('ok', [('t1', 'log', 'x')], 't1 + x')
ok   rewrite: log(e^x) = x -> ('ok', [('t1', 'exp', 'x')], 't1 + x')
ok   rewrite: exp(2 log x) = x^2 -> ('ok', [('t1', 'log', 'x')], 't1 + x**2')
ok   rewrite: x^x * x = exp((x+1) log x) -> ('ok', [('t1', 'log', 'x'), ('t2', 'exp', 't1*x')], 't2*x + t2')
ok   rewrite: log(x e^x) over log x, e^x -> ('ok', [('t1', 'log', 'x'), ('t2', 'exp', 'x')], '2*t1 + t2 + x')
ok   rewrite: log(1) = 0, exp(0) = 1 -> ('ok', [], 'x + 1')
ok   rescale: e^(x/2) over e^x -> ('ok', [('t1', 'exp', 'x/2')], 't1**2 + t1')
ok   rescale: e^((x+x^2)/2) over e^x, e^(x^2) -> ('ok', [('t1', 'exp', 'x/2'), ('t2', 'exp', 'x**2/2')], 't1**2 + t1*t2 + t2**2')
ok   constant: e^(x+1) over e^x -> ('report', 'newConstant: exp(x + 1)^1 = exp(1) * t1')
ok   constant: e^1 -> ('report', 'newConstant: exp(1)^1 = exp(1) * 1')
ok   constant: log(2x) over log x -> ('report', 'newConstant: log 2*x = t1 + log(2)/1  [u^1 = 2 * prod rad^k]')
ok   constant: log 2 -> ('report', 'newConstant: log 2 = 0 + log(2)/1  [u^1 = 2 * prod rad^k]')
ok   constant: 2^x -> ('report', 'newConstant: log 2 = 0 + log(2)/1  [u^1 = 2 * prod rad^k]')
ok   constant: log(-x) over log x -> ('report', 'newConstant: log -x = t1 + log(-1)/1  [u^1 = -1 * prod rad^k]')
ok   constant: e^(x/2+1) over e^x -> ('report', 'newConstant: exp(x/2 + 1)^2 = exp(2) * t1')
ok   algebraic: sqrt x = exp(log(x)/2) -> ('report', 'algebraic: exp(log(x)/2)^2 = x')
ok   algebraic: x^(1/3) e^x -> ('report', 'algebraic: exp(log(x)/3)^3 = x')
ok   x under the obligation x > 0 (else |x|): exp(log(x^2)/2) -> ('ok', [('t1', 'log', 'x')], 'x')
ok   undefined: log(x - x) -> ('report', 'undefined: log 0 at log(-x + 0*x + x)')
mismatches: 0
```

Notes on the output:
- "log x over log(x^2)" builds `[log x]`, not `[log x²]`: the sugar rule rewrote `log(x²)` first.
  The rational-coefficient case is the `log(x²+2x+1)` example, which the sugar rule does not touch.
- The prototype does not print the positivity obligations it incurs. The design records them.

## Appendix B: commands run (2026-11-08)

- `ln -s /home/claude/risch/.lake/packages .lake/packages` in the worktree (rule 13), then
  `lake env lean ~/scratch/towers-scope/checks.lean`. It `#check`ed, all present on the pinned
  Mathlib: `Real.exp`, `Real.log`, `Real.exp_log`, `Real.log_mul`, `Real.exp_add`,
  `Real.log_exp`, `Real.deriv_log`, `Real.deriv_exp`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `Differential`,
  `Differential.logDeriv`, `IsLiouville`, `Complex.exp_log`.
- `grep -rn -E 'Irrational \(?(Real\.)?(exp|log)|Transcendental [^ ]* \(?(Real\.)?(exp|log)'` over
  the pinned Mathlib: no output. `ls Mathlib/NumberTheory/Transcendental/Lindemann`:
  `AnalyticalPart.lean` only. A grep is not a proof of absence; check with loogle before relying
  on it.
- `~/venvs/risch/bin/python -I notes/research/tower-construction-proto.py`: Appendix A,
  `mismatches: 0`.
- `… --corpus corpus/explog_excluded.json`: 124 lines. Algebraic 78, newConstant 8, not exp/log 38.
- `… --corpus corpus/explog.json`: 173 lines; `ok` 168. The other 5: `R-exp-302` (float),
  `R-exp-1128` (`sech`), `R-log-403` (`tanh`), `R-log-408` (`coth`), `R-log-423` (`cosh`).
  Tower length equals the committed SymPy tower in 166 of the 168.
- Read: `scripts/make_expcorpus.py`; `Scripts/ExpCorpus.lean`; `Risch/Tower/Level.lean`;
  `Risch/Tower/Realization.lean`; `Risch/Structure/Check.lean`;
  `Risch/Structure/Statements.lean` (declarations); `Risch/Run/RischSound.lean` (`Holds`);
  ADR 0006 (A2, A3, the landing checklist); `notes/formal-spec.md` §2.3, §3.4, §7;
  `notes/feasibility.md` §2.1; `notes/research/v2-structure-theorems.md`;
  `sympy/integrals/risch.py` (`_exp_part`, `_log_part`); Bronstein, *Symbolic Integration I*,
  pp.280–291 via `pdftotext` (PDF pages 288–300; Ch. 9 offset +8, as in
  `structure-theorems-scope.md`).
