# ADR 0008: tower construction, from an exp/log expression to a regular tower

**Date:** 2026-11-08
**Status:** **draft v1, for the lead's review brief. Not signed off.** Nothing here changes the
library; per T0, no Lean code lands before sign-off.
- **The Lean draft:** `~/scratch/adr8/Draft.lean` (Appendix A, verbatim). It compiles against
  `main` at `ba1996f`; the staged statements end in `sorry`.
- **Its tests:** `DraftTests.lean` (Appendix B) and the path test `DraftPathTest.lean` (Appendix C).
- **The prototype** (`notes/research/tower-construction-proto.py`, untrusted, SymPy): extended on
  this branch with ADR 0008's mode (`--adr8`: no rescaling, base-first order) and its negative
  control (`--no-base-first`). Commands and outputs: Appendix D.
- **Branch:** `adr8-towers` (worktree `~/scratch/wt-adr8`), from `origin/main` `ba1996f`.

**Inputs:**
- the scoping note `notes/research/tower-construction-scope.md` (on `main` since `258e33b`);
- **the lead's decisions of 2026-11-08** (that note, §6, "Decisions"). They override §3.3–3.6 of
  the note where they differ: the exp/log structure is the meaning (1); untrusted builder,
  verified checker (2); positivity conditions in the output (3); **rescaling deferred**, the two
  genuine entries recorded under rule 14 (4); the real model is a separate ADR (5); transcendental
  constants deferred, number-field constants a separate question (6);
- the lead's brief for this ADR (2026-11-08): definitions and headline statements for sign-off,
  the constant blindness of realizations, the base-generator-first order, the two rescaling
  entries under rule 14, the S3 embedding-lemma timebox first, stages with stop triggers,
  estimates, and the pre-sign-off checklist.

## Summary

- **What it adds.** An expression type `Expr` and its meaning in **exp/log structures** (D1, D2);
  a certificate of **witnesses only** and a verified checker that **computes the tower and every
  value from the expression** (D3, D4); five checked **reports** (D5, D6); an untrusted builder
  (D7); and `integrateExpr`, which runs `risch` on the computed tower (D8).
- **The constant blindness of realizations is handled by the meaning, not by the tower.** A
  generator's value is pinned by the functional equations of `E` and `Lg` (`E(a+b) = E a·E b`,
  `E∘Lg = id`, `Lg∘E = id`), not only by its derivative. The checker decides each rewrite as an
  exact identity in `Lvl` (`u = ∏ρᵏ`, `a = Σkθ`), so `log(2x) ↦ log x` fails (`2x ≠ x`) where a
  realization would accept it. The embedding lemma (S3) needs **nothing about `L`'s constants**:
  transcendence comes from the regularity of the computed tower.
- **Two changes from the scoping note, both found while drafting** (details below):
  1. **Log rewrites need `N = 1` too** (the note allowed rational `r`). With `N ≥ 2` the sign of
     the root is lost: `log(−(x+1)) + log(x+1)` over `log((x+1)²)` checks, yet is defined in no
     structure. The prototype reproduces this. **No corpus entry needs an `N ≥ 2` log rewrite**
     (measured). Such steps become a checked **log pair** report.
  2. **The base-first order is a "free reading", not syntax.** Grouping `exp` subterms by a
     syntactic rational factor misses `x/2` and R-exp-1161; reading each argument with its inner
     `exp`/`log` subterms as free variables, and grouping by a rational ratio, removes all 24
     order artifacts. Measured on both corpus files: **166 of 173 accepted entries build; the 7
     others are the 5 known preprocessing entries and R-exp-1183/1184** (the lead's count), with
     towers and values identical to the rescaling prototype's on all 166.
- **Rule 14.** R-exp-1183 and R-exp-1184 go from `integral` (SymPy's tower `eˣ`) to a checked
  **exp pair** report. Not a flip between `integral` and `notElementary`; recorded below. One
  excluded entry, R-exp-1223, changes report class (algebraic to exp pair).
- **Stages.** After sign-off, **the S3 embedding-lemma timebox runs first** (one week, T1), then
  S1, S2, S4, S5, S6. Estimate: **3,000–8,600 lines, 12–31 focused weeks** before widening (the
  project has run up to 10× over line estimates).
- **Checklist:** items 1–7, run (below). The draft compiles with 10 `sorry`s, all on staged
  statements; **89 + 6 `#guard`s pass** (87 s and 37 s interpreted), with negative controls; the
  failure-site check passes (11 rows) and its negative control fails. No stand-ins.

## Context

- `risch` (ADR 0005–0007) takes a **tower** `T` and an element `f : Lvl n`. Today towers come
  from SymPy's `DifferentialExtension` through `scripts/make_expcorpus.py`, unverified, with
  branch-free rewrites, and with `log 2` introduced silently (scoping note §1.1).
- ADR 0006 gave an exact regularity check with witnesses (`checkTower`, `spanQ`, `stepFrom`).
  Lean has no expression type and no meaning for expressions (§1.2).
- A realization fixes each generator only up to an additive (log) or multiplicative (exp)
  constant, so "some realization sends the tower element to the expression" accepts
  `log(2x) ↦ log x`, which is wrong by `log 2` (§1.3; the note's example
  `eˣ/x − eˣ/(x + log(2x) − log x)` is `0` or not elementary depending on it).

## Decisions proposed

- **A1. `Expr`** (D1): `x`, rationals, `+ · −`, inverse, integer powers, `exp`, `log`. Sugar
  stays in the parser (S6, untrusted).
- **A2. The meaning is an exp/log structure** (D2; lead's decision 1). `Expr.eval` is total,
  `Expr.Defined` collects the side conditions. The positivity obligations are the arguments of
  `e`'s `log` subterms (`obligations`), and are part of the output (decision 3).
- **A3. The certificate carries witnesses only** (D3; rule 9c). It is a visiting order of
  `e.subterms` with, at each `exp`/`log` position, `gen` or `rw 1 k`. **The checker computes the
  tower**: a `gen` at `exp a` adds the step `exp (value of a)`, at `log u` the step
  `log (value of u)`. So the scoping note's separate witnesses "the tower", "the values `R`" and
  "the step citations" are gone: all three are computed. Every identity is decided exactly in
  `Lvl`; regularity by `checkTower` (S6).
- **A4. Five checked reports** (D5, D6): `undefined`, `logConst` (`log κ`), `expConst` (`e^q`),
  `expRoot` (algebraic, or an exp pair), `logRoot` (a log pair). The **cited position is
  computed** (the first position the visits leave out whose children are visited), and the
  report's **kind is computed** from the checked data (algebraic iff some log step has `N ∤ kⱼ`).
- **A5. Rescaling deferred** (decision 4) and **log rewrites with `N = 1` only** (new, below). A
  rewrite is `rw 1 k`; `N ≥ 2` is a report.
- **A6. The builder is untrusted search** (D7; decision 2): the structure-theorem witnesses
  (`spanQ` on the step targets, `denL`, `ratOf` for `q`, `κ`), and the **base-generator-first
  order** (below). It advances with the checker's own step function, so its output is the
  checker's input by construction; the checker still re-checks everything.
- **A7. `integrateExpr`** (D8): build, check, then `risch` on the computed tower and value. Its
  answer means the expression's value in the structure (E2E).
- **A8. Not in this ADR:** the real-analytic model (S7, a separate ADR; decision 5),
  transcendental and number-field constants (decision 6), rescaling (decision 4), completeness of
  the reports (S8), builder totality (optional, "Questions").

## The constant blindness of realizations, and how the design handles it

**The problem** (scoping note §1.3). A realization `ρ` of a tower fixes `ρ(t)` only by its
derivative: `ρ(t)′ = ρ(u)′/ρ(u)` (log) or `ρ(t)′ = ρ(b)′·ρ(t)` (exp). `log x` and `log(2x)` have
the same derivative, so the map `t₂ ↦ t₁` commutes with `D`, and a realization-based meaning
accepts `log(2x) = log x`.

**What pins the constants here.**
1. **The meaning (D2).** `E` and `Lg` are functions, tied by `E(a+b) = E a·E b`, `E(Lg p) = p`,
   `Lg(E a) = a`. From these, `Lg(uv) = Lg u + Lg v` on `P` (`Lg_mul`, proved), so `Lg(2X) = Lg X`
   would force `E 0 = 2`, while `E 0 = 1` (`E_zero`, proved). The derivative law is one axiom
   among them, not the definition of the value.
2. **The checker decides rewrites as identities, not as derivative equations.** At a `log` rewrite
   it checks `u = ∏ρⱼ^{kⱼ}` in `Lvl` (the derivative relation `u′/u = Σkⱼwⱼ` alone would accept
   `u = 2x` over `ρ = x`); at an `exp` rewrite, `a = Σkⱼθⱼ` (the derivative relation alone accepts
   `a = x + 1` over `θ = x`). The forgeries `log(2x) = t₁` and `e^{x+1} = t₁` are rejected
   (Appendix B, "Forged representation certificates").
3. **The embedding (S3, Rep) sends each generator to the value of its cited subterm** in the
   structure, `tᵢ ↦ E(value of a)` or `Lg(value of u)`, not to "some antiderivative". The
   representation theorem then says `φ(value) = eval` for **every** subterm.
4. **Regularity is checked in `Lvl`, where the constants are computable**, not in `L`, whose
   constants are unknown. The embedding lemma uses only that: if the new generator's value `y`
   were algebraic over `φ(Lvl k)`, the coefficients of its minimal polynomial would give a new
   constant of `Lvl (k+1)` (`D(t − v) = 0` for log, `D(tᴺ/z) = 0` for exp, the shapes of
   ADR 0006's `stepFrom`). So **no hypothesis on `L`'s constants** appears in Rep. Constants enter
   only in the end-to-end theorem, which needs a realization for `notElementary`.

**What it does not do.** It does not decide whether a constant that arises is rational: `log 2 ∉
ℚ` and `e ∉ ℚ` are facts about the model (scoping note §2.2). A report states the relation
(`E c = κ`, `κ ≠ 1`), which is all the abstract structure can say; in the trivial structure
`log 2` is simply undefined. **Checked controls:** the semantic control `logTwo_not_forced`
(stated, S1: a structure with `Lg 2 ≠ 0`) and the checker forgeries (evaluated).

## The visiting order: base generator first

**Why.** Without rescaling, the order in which `exp` subterms become generators decides whether
an expression builds. With `e^{2x}` met before `eˣ`, the generator `e^{2x}` cannot express `eˣ`
(`eˣ = (e^{2x})^{1/2}`), and the step is an exp pair. 24 of the 26 accepted corpus entries that
hit a rescale are such order artifacts (§6, decision 4).

**The rule (D7, `visitOrder`; untrusted).**
1. Read every `exp` argument **freely**: each `exp`/`log` subterm becomes an independent
   generator of `Lvl m` (`freeVal`).
2. Group the `exp` subterms whose free arguments differ by a nonzero rational factor (`spanQ` on
   the one-element family; exact).
3. In each group of two or more, the member with the smallest absolute factor is the **base**.
4. Visit each base's subterms first (children first), then all positions in post-order, each
   once.

**Cost (measured on the draft, interpreted).** The first version read **every** `exp`/`log`
subterm as a generator, so `e^x·e^{x²} + e^{x+x²}` was read in `Lvl 3`, and `spanQ` there took
625 s (and 480 s for `e^{2x·log x} + e^{x·log x}`), against about 20 s for the rest of that
input's build and check. **v1 reads only the subterms inside `exp` arguments** (`elPos`): none
for the first input, one (`log x`) for the second. This is untrusted code, so the change needs no
proof; it is a T2-type finding for S5, where the builder's cost is measured on the corpus.

**Why the checker needs no change.** It accepts any order in which children come before
parents. The order is a witness; correctness never depends on it.

**Alternatives tried, measured on both corpus files (Appendix D):**

| rule | accepted entries that build (of 173) | pair reports among accepted | defect |
|---|---|---|---|
| post-order (no base-first) | 142 | 26 | the 24 artifacts |
| syntactic factor (`as_coeff_Mul`) | 165 | 3 | misses `x/2`, `2x + 2` and R-exp-1161 (`e^{2x·log x}`) |
| restart: move the pairing subterm first | 162 | 6 | cycles on `e^{6x}, e^{5x}, …, eˣ` (S-hexp-ratexp) |
| **free reading, smallest factor first (proposed)** | **166** | **2** (R-exp-1183/1184) | — |
| with rescaling (the scoping prototype) | 168 | 0 | rescaling deferred |

- The proposed rule's 166 towers and values are **identical** to the rescaling prototype's
  (`diff` empty outside R-exp-1183/1184).
- **Not covered:** proportionality visible only through exp/log identities (e.g. `exp(log x)` and
  `x` inside arguments). Such a case builds a pair report, never a wrong answer.
- **Logs.** The same grouping could order `log` subterms (`log(x+1)` before `log((x+1)²)`). No
  corpus entry needs it (0 entries with an `N ≥ 2` log rewrite), so v1 does not include it; the
  scoping note's example `log(x+1)` over `log(x²+2x+1)` becomes a log-pair report.

## Rule 14: the changed expectations

**R-exp-1183, R-exp-1184** (`e^{3x}/(e^{2x} + 1)` and `e^{3x}/(e^{2x} − 1)`; lead's decision 4):

| | old | new | why |
|---|---|---|---|
| tower | SymPy's `eˣ` (`integer_powers` picks the common base) | none: report | the base `eˣ` is not a subterm; `e^{3x}` and `e^{2x}` need a rescaled generator, which ADR 0008 defers |
| answer | `integral` | **checked `expPair` report** at `e^{3x}`: the base-first order visits `e^{2x}` (factor 2/3) first, so `t₁ = e^{2x}` and `(e^{3x})² = t₁³` | |

- **Not a flip between `integral` and `notElementary`**, in either direction: the entries lose
  their answer (a coverage loss of 2/173). So rule 14's stop does not apply; this is the record.
- **When it takes effect:** only when the corpus is built from expressions (S6). The corpus runner
  keeps SymPy's towers until then, and those entries keep `integral`.
- Shape tests: `e^{3x}/(e^{2x} ± 1)` report `expPair` at `e^{3x}` (Appendix B and C).

**Also recorded** (no answer changes):
- **R-exp-1223** (excluded, `e^{3x}/√(16e^{2x} + 25)`): the rescaling prototype reported
  `algebraic`; ADR 0008's builder stops earlier, at the exp pair `e^{3x}, e^{2x}`. Still excluded.
- **The scoping note's example** `log(x+1)` over `log(x²+2x+1)` (§2.3, "rewrite (rational r)"):
  was a rewrite, now a checked `logPair` report (`N = 1` for log rewrites, below). No corpus entry.

## Log rewrites need `N = 1`: the sign of a root (new)

- **Found while stating the formal model (S1).** Over the tower `log((x+1)²)`, both `log(x+1)`
  and `log(−(x+1))` satisfy `u² = ρ` with `κ = 1`, so the note's rule rewrites both to `t₁/2`.
  But in any exp/log structure, `Lg(−(x+1)) = Lg(x+1)` forces `−(x+1) = x+1`: the expression
  `log((x+1)²) + log(x+1) + log(−(x+1))` is **defined in no structure**, and Rep would hold only
  vacuously while the builder answers `ok`.
- **Why `N = 1` fixes it.** With `N = 1`, every log argument is exactly `∏ρⱼ^{kⱼ}`, so the
  subgroup they generate is `⟨ρ⟩`, which contains no constant but `1` (a product `∏ρᵐ` that is
  constant has `Σmⱼwⱼ = 0`, so `m = 0` on a regular tower). Then the formal model
  (`A = ℤ-span θ`, `P = ⟨ρ⟩`) exists for **every** checked certificate (`towerModel`, S1): Rep is
  never vacuous on the builder's output.
- **With `N ≥ 2`** the step is a checked `logRoot` report (`uᴺ = ∏ρᵏ`, and
  `N·Lg u = Σkθ`): honest, and deferred like the exp pair.
- **Cost: none on the corpus** (instrumented prototype: 0 of 297 entries meet an `N ≥ 2` log
  rewrite; Appendix D). The prototype's own example with the sign conflict builds `ok`, which is
  the defect; the draft reports `logPair` (Appendix B).

## Definitions for sign-off (Lean text: Appendix A)

| | names | what |
|---|---|---|
| D1 | `Expr`, `Expr.subterms` (with `post`, `ins`), `Expr.children` | expressions; subterms children first, syntactically deduplicated, `e` last: the index set of every citation |
| D2 | `ExpLog`, `Expr.eval`, `Expr.Defined`, `Expr.obligations`, `Expr.LocalOK` | the meaning: `A : AddSubgroup L`, `P : Set L`, `E`, `Lg`; 7 laws (`P_ne_zero`, `E_mem`, `Lg_mem`, `E_add`, `E_Lg`, `Lg_E`, `deriv_E`); `deriv_Lg`, `Lg_mul`, `E_zero` derived |
| D3 | `Ann`, `RepCert` | witnesses: `(position, plain | gen | rw N k)` in visiting order |
| D4 | `St`, `visitOne`, `walk`, `regularB`, `RepOut`, `repOf` (helpers `vecOf`, `combZ`, `posOf`) | the checker: computes tower and values; exact identities; `checkTower` |
| D5 | `Report`, `ReportCert`, `ReportKind`, `ReportOut`, `citedPos`, `checkReport` (helpers `gcdL`, `Tower.isLog`) | the five reports; cited position and kind computed |
| D6 | `IsRep`, `ReportOut.Holds` | what a representation and a report claim |
| D7 | `ratOf`, `freeVal`, `elPos`, `genAt`, `liftK`, `dedupKeep`, `visitOrder`, `decide`, `build`, `BuildOut` | the builder (**untrusted**: listed for the record, not for sign-off; decision 2) |
| D8 | `ExprResult`, `integrateExpr`, `ExprResult.Holds` | the answer for an expression, and what it means |

**Notes on the definitions:**
- **`ExpLog` is smaller than the scoping note's sketch.** `deriv_Lg` is derived from `deriv_E` and
  `E_Lg`, and `P` needs no group structure (`Lg_mul` holds without it). `P = E(A)` follows from
  `E_mem` and `E_Lg`; `P` is kept as a field for readability.
- **No divisibility clause in `Defined`** (decision 4 removes it with rescaling).
- **`Ann.rw` keeps `N`**, though only `N = 1` passes: a forged `N` is then visible and rejected
  (Appendix B), and lifting the restriction later changes the checker, not the format.
- **Exponent lists must have exactly the current level's length** (rule 9b: no trailing entries).
- **Reports require `gcd(N, k) = 1`**, so a root report cannot be manufactured from a rewrite by
  doubling (`e^{2x}` over `eˣ` as `(e^{2x})² = t₁⁴`: rejected).

## Statements for sign-off (Appendix A)

| | name | statement (informal) | proof status |
|---|---|---|---|
| S3a | `exists_base` | `X′ = 1`, char 0: `x ↦ X` is a differential embedding of `ℚ(x)` | `sorry` (S3) |
| **S3** | `extend_step` | **the embedding lemma**: over `T.snoc s` regular, a value `y` with the step's law (`y′ = φ(u′)/φ(u)`, or `y ≠ 0`, `y′ = φ(b′)·y`) extends `φ` by one level; no hypothesis on `L`'s constants | `sorry` (**S3, the timebox**) |
| **Rep** | `repOf_sound` | **the headline**: a checked certificate gives a regular tower, a value for every subterm, and in every `ExpLog` structure (char 0) where `e` is defined at `X` with `X′ = 1`, a differential embedding sending every value to its subterm's value and the top value to `e`'s | `sorry` (S4) |
| R-u | `report_undefined` | a checked `undefined` report: `e` is defined in no structure | `sorry` (S5) |
| R | `report_sound` | every other checked report's relation holds wherever `e` is defined (`logConst`: a constant `c ∈ A`, `E c = κ ≠ 1`; `expConst`: `E q`, `q ≠ 0`; `expRoot`, `logRoot`: `N`-th power relations, `N ≥ 2`); the tower is regular | `sorry` (S5) |
| — | `logConst_ne_zero` | `E c = κ ≠ 1` gives `c ≠ 0` | **proved** |
| 9c | `integrateExpr_ran` | body equation: `ran`'s answer is `risch` on the computed tower and value | `sorry` (S6; expected `rfl`-level) |
| **E2E** | `integrateExpr_sound` | if `L`'s constants are an algebraically closed `C`, and `L` is generated over `C` by `X` and the subterms' values, then in every structure where `e` is defined, `integrateExpr e`'s answer holds (`integral`: `HasElementaryIntegral L (e.eval S X)`; `notElementary`: `¬ HasElementaryIntegralAnyConstants`; reports: R, R-u) | `sorry` (S6) |
| S1 | `towerModel` | **non-vacuity**: for every checked certificate, the formal model on the tower's own field makes `e` defined with the computed value | `sorry` (S1) |
| S1 | `logTwo_not_forced` | the axioms do not force `log(2x) = log x` | `sorry` (S1) |
| — | `ExpLog.trivial`, `expLog_nonempty`, `E_zero`, `Lg_mul`, `deriv_Lg` | consistency of the axioms; derived laws | **proved** |
| — | `no_hom_charTwo` | no ring hom `ℚ(x) → ZMod 2` (why Rep needs `CharZero`) | **proved** |
| — | `Expr.defined_iff` | `Defined` is the local condition at every subterm (so the obligations are exactly the `log` arguments) | `sorry` (S1) |

**Notes on the statements:**
- **`[CharZero L]` in Rep and the reports is needed, not decoration**: a field of characteristic
  `p` with `X′ = 1` carries the trivial structure, in which `e = x` is defined, and no ring hom
  `ℚ(x) → L` exists (checklist item 2).
- **The end-to-end theorem's `hgen`** is the realization's generation condition, stated on `e`
  alone (computed from `e`, rule 9c). The real model is not generated by finitely many functions;
  S7 must restrict to the generated differential subfield and complexify. An alternative, for the
  lead: state E2E with an explicit sub-structure. Not proposed: it needs a `Differential` on an
  `IntermediateField`, which the library does not have.
- **The tower is witness-dependent.** Two valid certificates can give different towers for the
  same `e` (`log x + log(x²)`: base `log x`, or a log pair). Every statement holds for **any**
  certificate that passes (rule 9c), and `unknown`'s cited questions are `risch`'s own on the
  computed tower (`integrateExpr_ran`; ADR 0007 H-B9). Flagged for the review: no statement says
  the builder picks a canonical tower.
- **Positivity obligations.** `Expr.obligations e` lists the `log` arguments; `defined_iff` shows
  `Defined` is exactly "every obligation in `P`, every inverted argument nonzero, every `exp`
  argument in `A`". In the real model `A` is everything, so the conditions reduce to the
  obligations and the nonzero divisors (decision 3).

## The embedding lemma (S3): the argument, and the timebox

**The argument** (our reading; Bronstein's Thms 5.1.1/5.1.2, which the scoping note cites for it,
are **unverified**: not read for this ADR). Let `K₀ = φ(Lvl k)`, a differential subfield of `L`
(φ commutes with `D`). Suppose the new value `y` is algebraic over `K₀`, with monic minimal
polynomial `p = Yᵈ + a_{d−1}Y^{d−1} + … + a₀` (coefficients pulled back to `Lvl k`).
- **log** (`y′ = η := φ(u′/u)`): differentiating `p(y) = 0` gives `p^D(y) + η·p′(y) = 0`, a
  polynomial of degree `< d` in `y`, so it is identically `0`. Its `Y^{d−1}` coefficient:
  `a_{d−1}′ + d·η = 0`, so `u′/u = D(−a_{d−1}/d)` in `Lvl k`, and `t − (−a_{d−1}/d)` is a new
  constant of `Lvl (k+1)`: not regular. (This is the "trace argument" of the scoping note; no trace
  is needed.)
- **exp** (`y′ = β·y`, `β := φ(b′)`, `y ≠ 0`): `p^D(Y) + βY·p′(Y) − dβ·p(Y)` has degree `< d`
  and vanishes at `y`, so it is `0`: `aᵢ′ = (d − i)·β·aᵢ` for all `i`. `y ≠ 0` and minimality give
  `a₀ ≠ 0`, so `a₀′/a₀ = d·b′`, and `tᵈ/a₀` is a new constant of `Lvl (k+1)`: not regular
  (ADR 0006's S0c/S0e shapes: `D_expWitness_eq_zero`, `expWitness_not_rat`).
- **The extension** once `y` is transcendental: the library's `ratFuncLift` and
  `ratFuncLift_deriv` (`Risch/Monomial/Lift.lean`, T5) already lift a transcendental element with
  the right derivative to a differential map out of `K(t)`, through `Frac.toRF`
  (`Risch/Tower/ModelOver.lean`'s `emb_D` does the same move for the model).
- **The base** (S3a): an algebraic `X` over `ℚ` has `X′ = 0` (minimal polynomial, char 0), so
  `X′ = 1` makes `X` transcendental.

**Why this lowers the risk the note rated "high".** The note expected a trace-commutes-with-`D`
lemma that might be missing from Mathlib. The argument above needs only polynomial
differentiation (`Polynomial.derivative`, the coefficient derivation that `Lift.lean` already
uses through `Differential.deriv_aeval_eq_implicitDeriv`) and minimal polynomials over a field.
**Not prototyped**; the timebox measures it.

**The timebox (T1), first after sign-off.**
- **One week of calendar time**, exp step first (the harder one, as in ADR 0006), then log, then
  the base and the extension.
- **Stop and report** if: the prototype passes 600 lines; it needs a Mathlib piece we do not
  have; or the minimal-polynomial argument needs a hypothesis on `L` (e.g. on its constants) that
  Rep does not have. Report what is proved, the line count and a re-estimate for S4.
- **Why first:** Rep, R and E2E all go through it, and it is the only stage whose difficulty is
  unknown. Everything else is bookkeeping on checked identities.

## Stages, stop triggers

The scoping note's stages, reordered so that **S3 comes first**:

| order | stage | content |
|---|---|---|
| 0 | **S0** | this ADR: definitions, statements, checklist; **sign-off** |
| 1 | **S3** | **the embedding lemma**, timeboxed (T1): `extend_step`, `exists_base` |
| 2 | S1 | `Expr`, `ExpLog` into `Risch/Build/`; `defined_iff`; `towerModel` (the formal model, non-vacuity); `logTwo_not_forced` |
| 3 | S2 | the checker into the library (`repOf`, `checkReport`); the tests of Appendix B as `Test/Build*.lean`; the corpus cost run (T2) |
| 4 | S4 | `repOf_sound` (Rep): the induction over the visits, with the level bookkeeping (values move up with `Lvl.up`, as in `St.push`) |
| 5 | S5 | the builder into the library; `report_undefined`, `report_sound` |
| 6 | S6 | `integrateExpr`, `integrateExpr_ran`, `integrateExpr_sound`; the parser (JSON with `exp`/`log` nodes, sugar with obligations); `make_expcorpus.py` emits expressions; compare with the SymPy towers on all 297 entries (T3) |
| — | S7 | the real-analytic model: **a separate ADR** (decision 5) |
| — | S8 | report completeness (Kummer theory; `e^q`, `log κ ∉ ℚ` in the model): optional research |

**Stop triggers** (the note's, with T1 sharpened and T7 new):
- **T0.** No Lean code in the library before the S0 sign-off.
- **T1, the embedding timebox** (above).
- **T2, cost.** Stop and rethink the power checks if `repOf` takes more than 10× `checkTower` on
  any corpus entry, or any accepted entry passes 300 s.
- **T3, answer flips (rule 14).** Stop and report before committing if an entry's answer changes
  between `integral` and `notElementary` when built from the expression, or if the builder's tower
  is regular but `risch` disagrees with the recorded answer. **R-exp-1183/1184 are recorded above
  and are not a T3 stop.** Any other entry that loses its answer stops too.
- **T4, axioms.** If S1 or S7 shows `ExpLog` inconsistent or too weak for a model, stop. Do not
  patch the definition.
- **T5, fuel.** Not applicable in v1: without rescaling the builder is one pass, no restart. (It
  returns if rescaling comes back.)
- **T6, scope creep.** Constants beyond ℚ, algebraic steps, rescaling: out. Any stage that seems
  to need them stops and comes back.
- **T7 (new), vacuity.** If `towerModel` fails for some checked certificate (as it did for `N ≥ 2`
  log rewrites), stop: the checker accepts a certificate whose Rep is vacuous.

## Estimates

The scoping note's rows, adjusted: the draft already contains the checker and the builder (roughly
half of its 752 lines are executable), and rescaling is gone.

| stage | lines (guess) | widened (P10 yardstick, up to ×10) | weeks | uncertainty |
|---|---|---|---|---|
| S0 (this ADR; draft 752 lines, tests 292) | done | — | — | — |
| **S3** embedding lemma | 500–2,000 | up to 5,000–20,000 | 2–6 (timebox: 1 calendar week) | **medium** (was high: the argument above needs no trace lemma; not prototyped) |
| S1 `Expr`, `ExpLog`, formal model, controls | 400–1,000 | up to 4,000–10,000 | 1–3 | low–medium (the formal model's well-definedness: ℤ-independence of `θ` mod constants) |
| S2 checker into the library, tests, cost run | 300–800 | up to 3,000–8,000 | 1–3 | medium (T2: powers at levels 2–3) |
| S4 Rep | 600–1,800 | up to 6,000–18,000 | 3–7 | medium (the level bookkeeping; the visit-order induction) |
| S5 builder, reports | 600–1,600 | up to 6,000–16,000 | 2–5 | medium |
| S6 `integrateExpr`, E2E, parser, corpus | 600–1,400 | up to 6,000–14,000 | 3–7 | medium (E2E's realization from `hgen`; the parser's sugar) |
| **total S0–S6** | **3,000–8,600** | **up to 30,000–86,000** | **12–31** | |

- The weeks are focused person-weeks, as in ADRs 0003–0007. AI-assisted calendar time has been
  much shorter (Phase 3: about a week; ADR 0007's stage proofs: 210 lines against 600–1,000
  estimated). A calendar guess for S0–S6: 3–8 weeks.
- S7 (real model, separate ADR): the note's 1,500–4,000+ lines, 6–16 weeks, high.

## Questions for the lead

1. **Log rewrites with `N = 1` only** (new; the sign of a root). Agree, with `logRoot` as a
   checked report? (Alternative: allow `N ≥ 2` with a sign witness, i.e. a proof that `−1` is not
   in the group the log arguments generate; more checker, and no corpus entry needs it.)
2. **The base-first order by the free reading** (untrusted, measured). Agree? And the same
   grouping for `log` subterms now, or when a corpus entry needs it?
3. **E2E's hypotheses** (`hgen`, constants an algebraically closed `C`). Agree that the real model
   enters through S7 (restrict and complexify), not through a weaker E2E?
4. **Builder totality** (`build` never `failed` on an expression whose subterms are all
   representable): not proposed. With one pass and no fuel it may be cheap; a candidate statement
   for S5 if wanted.
5. **The tower is witness-dependent** (any certificate that passes; not canonical). Acceptable, or
   should a statement pin the builder's tower (e.g. "the builder's certificate passes", which is
   a completeness statement for the builder)?

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

**1. Rule 9c table.** Every input of every stage and checker:

| stage | input | kind |
|---|---|---|
| `repOf e c`, `checkReport e w` | `e` | problem data (the user's expression) |
| | `e.subterms`, every position's node, its children's positions (`posOf`) | **computed** from `e` |
| | the visiting order (`visit`'s positions) | witness; checked: in range, each once, children first, all of them (`repOf`) |
| | `gen` / `plain` at a position | witness; checked against the node |
| | `rw N k` | witness; `N = 1`, `length k = n`, the identity, checked exactly |
| | **the tower** | **computed**: each `gen` adds the step built from its child's computed value |
| | every value, `θ`, `ρ`, `w` | **computed** (D1 of ADR 0006 on the computed tower) |
| | regularity | **computed** (`checkTower`, S6) |
| `checkReport` | the cited position | **computed** (`citedPos`: the first unvisited position with visited children) |
| | `N`, `k`, `κ`, `q` | witnesses; shape and identity checked; `gcd(N, k) = 1` |
| | the report's kind (algebraic vs exp pair) | **computed** from the checked `N`, `k` and the tower |
| `integrateExpr e` | the tower and integrand passed to `risch` | **computed** (`o.T`, `o.top`); body equation `integrateExpr_ran` |
| | `unknown`'s cited questions | `risch`'s own, on the computed tower (ADR 0007 H-B9) |
| `build e` (untrusted) | everything | computed from `e`; its output is re-checked |
| E2E | `S`, `X`, `C`, `L` | quantified; `hgen`'s generating set is computed from `e` |

No problem data is supplied anywhere. The scoping note's certificate supplied the tower `T` and
the values `R`; both are now computed (A3). **The one witness-dependent object is the tower's
shape** (which subterms become generators): flagged in "Statements" and question 5.

**2. Degenerate settings.**

| setting | behaviour | backed by |
|---|---|---|
| characteristic `p` | Rep and the reports need `[CharZero L]`: the trivial structure exists on any differential field, `x` is defined in it, and no ring hom `ℚ(x) → L` exists | `no_hom_charTwo` (proved, draft); `ExpLog.trivial` (proved, any `L`) |
| zero derivation | excluded by `X′ = 1` (`1 ≠ 0`); `X′ = 1` is what makes `X` transcendental (S3a) | the hypothesis `hX` (reason only: the theorems are vacuous there) |
| `e = rat q`, `e = x` | empty tower, `ok n=0` | `#guard`s |
| `log 1`, `exp 0`, `exp(log 1)`, `log(exp 0)` | `rw 1 []` at level 0, values `0`, `1` | `#guard`s |
| `0⁰` (`zpow (x − x) 0`) | defined, value `1` (not `undefined`) | `#guard` |
| `log 0`, `1/0`, `0⁻¹`, `exp(log 0)` | `undefined` report | `#guard`s; a `gen` at `log 0` is rejected (`#guard`) |
| repeated factors: `log(x²)` over `log x`; `e^{2x}` over `eˣ` | rewrites (`rw 1 [2]`) | `#guard`s |
| repeated factors the other way: `log x` over `log(x²)`, `log(x+1)` over `log((x+1)²)` | `logPair` report (`N = 2`) | `#guard`s |
| **the sign of a log root**: `log((x+1)²) + log(x+1) + log(−(x+1))` | `logPair` report (with `N ≥ 2` log rewrites it was `ok`, defined nowhere) | `#guard`; prototype control; `towerModel` (S1) |
| `κ < 0` (`log(−x)` over `log x`) | `logConst`, `κ = −1` | `#guard` |
| degenerate witnesses: empty visit list; `N = 0`; `N = 2` rewrite; `k` too long, too short, wrong; `κ = 0`, `κ = 1`; `q = 0`; root report with `N = 1` or `gcd ≠ 1` | rejected | `#guard`s (Appendix B, forgeries) |
| inputs outside the builder's shape: any order, any witness (forged certificates) | the checker re-checks everything, on any tower (`checkTower` is exact on every tower, ADR 0006 S6) | the forgery `#guard`s |
| a report on an irregular prefix tower | rejected before the report is read | `#guard` |
| the builder at an irregular state | cannot happen through `build` (it adds `gen` only on `spanQ = none`); the checker rejects it anyway | the irregular-tower `#guard`s |

**3. Honest-input controls**, one per reject exit of the checkers:

| exit | rejecting input (`#guard`) | honest control, not rejected (`#guard`) |
|---|---|---|
| visited twice / out of range / used before visited / not every subterm | forged orders on `e₂` | the honest `e₂` certificate: `ok n=1` |
| inverse of 0, negative power of 0 | `1/(eˣ − eˣ)`, `(x − x)⁻¹` (reports) | `0⁰`: `ok n=0` |
| `log 0` at a `gen` | `e₅` | `log x`: generator |
| witness does not fit the node | `gen` at `x²`; `plain` at `log x` | the honest certificates |
| exp rewrite `N ≠ 1`, exponent length, exp identity | forgeries on `e₄`, `e₃` | `e₄`'s honest `rw 1 [2]`: `ok n=1` |
| log rewrite `N ≠ 1`, exponent length, log identity | forgeries on `e₂`, `e₁` | `e₂`'s honest `rw 1 [2]`: `ok n=1` |
| the tower is not regular | `gen` at `log(2x)` over `log x`; `gen` at `e^{x+1}` over `eˣ` | the regular controls (4 inputs) |
| report shape / identity / does not fit the cited node | forgeries on `e₁`, `e₃`, `e₄`, `e₅`, `e₆` | each kind's honest report: `logConst` (`e₁`), `expConst` (`e₃`), `algebraic` (`e₆`), `undefined` (`e₅`), `expPair`/`logPair` (`shape`) |
| builder (untrusted): pair instead of rewrite without base-first | `baseFirst := false` on `e^{2x} + eˣ` etc. | the same with base-first: `ok n=1` |

**4. No unstated signatures.** Every definition has a stated lemma:
- D1, D2: `defined_iff`, `towerModel`, `logTwo_not_forced`, `E_zero`, `Lg_mul`, `deriv_Lg`,
  `expLog_nonempty`;
- D3, D4: `repOf_sound` (Rep), with S3 (`extend_step`, `exists_base`) and `towerModel`;
- D5, D6: `report_sound`, `report_undefined`, `logConst_ne_zero`;
- D7: none by design (untrusted; decision 2); totality is question 4;
- D8: `integrateExpr_ran`, `integrateExpr_sound`.

**5. Path coverage.**
- **`visitOne`'s branches**, each with a test: `x`, `rat`, `add`, `mul`, `neg`, `inv` (and its
  zero exit), `zpow` (and its exit), `exp`/`log` `gen`, `exp`/`log` `rw` (and their exits), the
  catch-all (witness does not fit).
- **`repOf`'s exits**: walk errors, not every subterm visited, not regular, ok.
- **`checkReport`'s branches**: each of the five report kinds × its node, `algebraic` and
  `expPair` both, the catch-all, the irregular prefix, no position left (not reachable from
  `build`; a report needs a position).
- **`decide`'s branches** (builder): `inv`/`zpow` zero, `exp` (`gen`, `expConst`, `rw`,
  `expRoot`), `log` (zero, `gen`, `logConst`, `rw`, `logRoot`), `plain`; the internal exits
  (`ratOf = none`) are excluded by regularity (the constant is rational) and never hit in the
  tests.
- **`integrateExpr`'s branches**: `ran` with `integral` and with `notElementary`, `report`
  (path test). `failed` is not reached by any test.
- **End-to-end path test** (Appendix C) on a real example of the target class:
  `2e^{2x} + eˣ + (log x + log(x²))/x` flows through every stage: the free reading reorders
  (`eˣ` before `e^{2x}`), an exp generator, an exp rewrite, a log generator, a log rewrite, the
  checker with `checkTower` on the 2-level tower, and `risch`, which answers `integral`. The same
  expression without base-first is an `expPair` (the rule 14 shape). Plus `notElementary` through
  the same path (`e^{x²}`, `1/log x`) and reports through `integrateExpr`.
- **The lead's README check** (ADR 0007's lesson): the README claims nothing about expressions
  today; S6 adds that claim, and the fate of each claimed class is the corpus comparison (T3).

**6. Stand-ins:** none. Every test computes every stage.

**7. Failure-site table.**

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a forged rewrite (`log(2x) = t₁`, `e^{x+1} = t₁`) | a wrong answer for `e`, off by a constant | `repOf_sound` |
| an irregular computed tower | answers that hide a new constant | `repOf_sound`, `regularB`, `checkTower_regular_iff` |
| a generator's value algebraic over the level below | no embedding, so Rep has no `φ` | `extend_step`, `exists_base` |
| constant blindness (a realization-only meaning) | `log(2x) = log x` accepted | `repOf_sound`, `logTwo_not_forced`, `E_zero`, `Lg_mul` |
| a checked certificate that is vacuous (the sign of a log root) | `ok` on an expression defined nowhere | `towerModel` |
| inconsistent `ExpLog` axioms | every statement vacuous | `expLog_nonempty` |
| a forged report | a false new-constant, algebraic or pair claim | `report_sound`, `logConst_ne_zero` |
| a forged `undefined` report | a defined expression called undefined | `report_undefined` |
| a chosen tower or integrand passed to `risch` | `unknown` citing chosen questions | `integrateExpr_ran` |
| `notElementary` in a field with extra functions | a false "not elementary" (e.g. `erf ∈ L`) | `integrateExpr_sound` |
| characteristic `p` | an impossible embedding claimed | `repOf_sound`, `no_hom_charTwo` |

Builder failure (`failed`) is not a failure site: no answer is claimed (question 4).

**Commands run and outputs** (2026-11-08, against `main` at `ba1996f`; `LEAN_PATH` is
`lake env printenv LEAN_PATH` plus `~/scratch/adr8`):
- **The draft compiles:** `lake env lean --root=$HOME/scratch/adr8 -o ~/scratch/adr8/Draft.olean
  ~/scratch/adr8/Draft.lean`, exit 0. Its warnings are 10 `sorry`s: `defined_iff`, `exists_base`,
  `extend_step`, `repOf_sound`, `report_undefined`, `report_sound`, `integrateExpr_ran`,
  `integrateExpr_sound`, `towerModel`, `logTwo_not_forced`.
- **Axioms** (`~/scratch/adr8/Ax.lean`, `#print axioms`): `E_zero`, `deriv_Lg`,
  `expLog_nonempty`, `logConst_ne_zero`, `no_hom_charTwo`: `propext`, `Classical.choice`,
  `Quot.sound`; `Lg_mul`: `propext`, `Quot.sound`. Control: `repOf_sound` shows `sorryAx`.
- **The tests:** `lean ~/scratch/adr8/DraftTests.lean`: **89 `#guard`s, exit 0, 87 s**, 3.5 GB.
- **The path test:** `lean ~/scratch/adr8/DraftPathTest.lean`: **6 `#guard`s, exit 0, 37 s**.
- **Negative controls of both files:** `DraftTests_neg.lean` (`log x + log(2x)` expected `ok n=1`)
  fails, exit 1, at that line; `DraftPathTest_neg.lean` (the path example expected
  `notElementary`) fails, exit 1, at that line.
- **Failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0008-tower-construction.md --section "Pre-sign-off checklist (CLAUDE.md), run on
  draft v1" --draft ~/scratch/adr8/Draft.lean`:

  ```
  ok   row a forged rewrite (`log(2x) = t₁`, `e^{x+1} = t₁`): repOf_sound
  ok   row an irregular computed tower: repOf_sound, regularB, checkTower_regular_iff
  ok   row a generator's value algebraic over the level below: extend_step, exists_base
  ok   row constant blindness (a realization-only meaning): repOf_sound, logTwo_not_forced, E_zero, Lg_mul
  ok   row a checked certificate that is vacuous (the sign of a log root): towerModel
  ok   row inconsistent `ExpLog` axioms: expLog_nonempty
  ok   row a forged report: report_sound, logConst_ne_zero
  ok   row a forged `undefined` report: report_undefined
  ok   row a chosen tower or integrand passed to `risch`: integrateExpr_ran
  ok   row `notElementary` in a field with extra functions: integrateExpr_sound
  ok   row characteristic `p`: repOf_sound, no_hom_charTwo
  failure-site check passed (11 rows, draft /home/claude/scratch/adr8/Draft.lean)
  ```

  Negative control: the same against `Draft_neg.lean` (`towerModel` renamed to a `def`) fails,
  exit 1: `FAIL row a checked certificate that is vacuous (the sign of a log root): names no
  theorem/lemma of the draft; undeclared: towerModel`.

**What the checklist run changed in the draft** (so the reviewer can see what it caught):
- **The sign of a log root** (item 2, while stating `towerModel`): log rewrites restricted to
  `N = 1` (A5, "Log rewrites need `N = 1`").
- **`[CharZero L]`** added to Rep and the reports (item 2), with `no_hom_charTwo`.
- **The free reading's cost** (item 5, the first test run took 25 min): generators only for
  subterms inside `exp` arguments ("The visiting order", Cost).
- **13 wrong position expectations** in the first test file (post-order puts a `mul`'s left factor
  first), fixed to the computed positions; one of them was meant as a forgery and is an honest
  report (`log x` over `log(2x)`, `κ = 1/2`), now tested as such next to a real forgery.

**Not run:** the statement check of ADR 0007 style (not part of the checklist; the statements
are all new); a native build of the builder on the corpus (S2/S5, T2); the Lean builder on the
corpus at all (no parser until S6; the corpus numbers above are the prototype's).

## Appendix A: the Lean draft (`~/scratch/adr8/Draft.lean`, verbatim; v1)

````lean
import Risch

/-!
# ADR 0008 draft v1: tower construction (from an exp/log expression to a regular tower)

**Draft, not library code.** Definitions D1–D8 and statements for sign-off
(`notes/decisions/0008-tower-construction.md`). The executable parts (D3–D7) are evaluated by
`DraftTests.lean` and `DraftPathTest.lean`. Statements whose proofs are the staged work end in
`sorry`: the embedding lemma (S3, the timeboxed first stage), the representation theorem (Rep),
the report statements, the end-to-end theorem and the formal model (S1). Proved here: the trivial
`ExpLog` structure and `expLog_nonempty` (consistency of the axioms), the derived laws (`E_zero`,
`Lg_mul`, `deriv_Lg`), `logConst_ne_zero`, and `no_hom_charTwo` (characteristic `p`).

The library would put D1–D2 in `Risch/Build/Expr.lean`, D3–D6 in `Risch/Build/Check.lean`, D7 in
`Risch/Build/Builder.lean` (untrusted search: its output is checked), D8 in
`Risch/Build/Integrate.lean`.

**Design in one paragraph.** An `Expr` (D1) means its value in an exp/log structure (D2): a
differential field with `E` and `Lg` on domains, tied by the functional equations, which pin the
constants a realization leaves free (`log(2x) ≠ log x + 0`). A certificate (D3) carries only
witnesses: a visiting order of `e`'s subterms and, at each `exp`/`log` subterm, either "new
generator" or exponent vectors. The checker (D4) **computes** the tower and every value from `e`
and the witnesses, checks every identity exactly in `Lvl`, and checks regularity with ADR 0006's
`checkTower`. A report (D5, D6) is a checked relation at a cited position of `e.subterms`. The
builder (D7) finds the witnesses (structure-theorem witnesses, base-generator-first order) and is
not trusted. `integrateExpr` (D8) runs `risch` on the computed tower.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## D1: expressions -/

/-- **D1.** Exp/log expressions over `ℚ(x)`. Sugar (`a − b`, `a / b`, rational powers,
hyperbolic functions, short decimals) lives in the parser (untrusted, stage S6), not here. -/
inductive Expr where
  | x
  | rat (q : ℚ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | inv (a : Expr)
  | zpow (a : Expr) (k : ℤ)
  | exp (a : Expr)
  | log (a : Expr)
  deriving DecidableEq, Repr, Inhabited

namespace Expr

/-- Append `e` unless it is already listed (syntactic deduplication). -/
def ins (e : Expr) (acc : List Expr) : List Expr := if e ∈ acc then acc else acc ++ [e]

/-- Post-order traversal into an accumulator. -/
def post : Expr → List Expr → List Expr
  | .x, acc => ins .x acc
  | .rat q, acc => ins (.rat q) acc
  | .add a b, acc => ins (.add a b) (b.post (a.post acc))
  | .mul a b, acc => ins (.mul a b) (b.post (a.post acc))
  | .neg a, acc => ins (.neg a) (a.post acc)
  | .inv a, acc => ins (.inv a) (a.post acc)
  | .zpow a k, acc => ins (.zpow a k) (a.post acc)
  | .exp a, acc => ins (.exp a) (a.post acc)
  | .log a, acc => ins (.log a) (a.post acc)

/-- **D1.** The subterms of `e`, children first, each once (syntactic equality); `e` is last.
Every position a certificate or a report cites is an index into this list, **computed from `e`**
(rule 9c). -/
def subterms (e : Expr) : List Expr := e.post []

/-- The immediate children. -/
def children : Expr → List Expr
  | .x | .rat _ => []
  | .add a b | .mul a b => [a, b]
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => [a]

/-! ## D2: the meaning — exp/log structures -/

end Expr

/-- **D2.** An exp/log structure on a differential field `L`: `E` is defined on the additive
subgroup `A`, `Lg` on the set `P` (the "positive" elements); `E` is a homomorphism from `A` onto
`P` with inverse `Lg`, and `E` satisfies the derivative law. The derived laws are below
(`E_zero`, `Lg_mul`, `deriv_Lg`). The intended model is real-analytic functions on an open
interval, `A` all of them, `P` the positive ones, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·` (stage
S7, a separate ADR). The functional equations are what pin the constants: `Lg (2 * X) = Lg X`
forces `E 0 = 2` (`E_zero`, `Lg_mul`). -/
structure ExpLog (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  P : Set L
  E : L → L
  Lg : L → L
  P_ne_zero : ∀ p ∈ P, p ≠ 0
  E_mem : ∀ a ∈ A, E a ∈ P
  Lg_mem : ∀ p ∈ P, Lg p ∈ A
  E_add : ∀ a ∈ A, ∀ b ∈ A, E (a + b) = E a * E b
  E_Lg : ∀ p ∈ P, E (Lg p) = p
  Lg_E : ∀ a ∈ A, Lg (E a) = a
  deriv_E : ∀ a ∈ A, (E a)′ = a′ * E a

namespace ExpLog

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

/-- Derived: `E 0 = 1`. -/
theorem E_zero : S.E 0 = 1 := by
  have h := S.E_add 0 S.A.zero_mem 0 S.A.zero_mem
  rw [add_zero] at h
  have hne := S.P_ne_zero _ (S.E_mem 0 S.A.zero_mem)
  have : S.E 0 * (S.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h1

/-- Derived: `Lg (u * v) = Lg u + Lg v` on `P` (no closure of `P` is assumed). -/
theorem Lg_mul {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : S.Lg (p * q) = S.Lg p + S.Lg q := by
  have hA := S.A.add_mem (S.Lg_mem p hp) (S.Lg_mem q hq)
  conv_lhs => rw [← S.E_Lg p hp, ← S.E_Lg q hq, ← S.E_add _ (S.Lg_mem p hp) _ (S.Lg_mem q hq)]
  exact S.Lg_E _ hA

/-- Derived: the derivative law of `Lg`. -/
theorem deriv_Lg {p : L} (hp : p ∈ S.P) : (S.Lg p)′ = p′ / p := by
  have hne := S.P_ne_zero p hp
  have h := S.deriv_E _ (S.Lg_mem p hp)
  rw [S.E_Lg p hp] at h
  rw [h, mul_div_cancel_right₀ _ hne]

/-- **Consistency of D2's axioms** (the trivial structure: `A = 0`, `P = {1}`). Not a useful
model — only `exp 0` and `log 1` are defined in it; the formal tower model (S1, `towerModel`) and
the real model (S7) are the meaningful witnesses. -/
def trivial (L : Type u) [Field L] [Differential L] : ExpLog L where
  A := ⊥
  P := {1}
  E := fun _ => 1
  Lg := fun _ => 0
  P_ne_zero := by rintro p rfl; exact one_ne_zero
  E_mem := by intro a _; rfl
  Lg_mem := by intro p _; exact AddSubgroup.zero_mem _
  E_add := by intro a _ b _; rw [mul_one]
  E_Lg := by rintro p rfl; rfl
  Lg_E := by intro a ha; exact ((AddSubgroup.mem_bot).mp ha).symm
  deriv_E := by
    intro a ha
    rw [(AddSubgroup.mem_bot).mp ha, Derivation.map_one_eq_zero, Derivation.map_zero, zero_mul]

/-- **Consistency of D2's axioms**, as a theorem: every differential field carries an exp/log
structure (`trivial`). -/
theorem expLog_nonempty (L : Type u) [Field L] [Differential L] : Nonempty (ExpLog L) :=
  ⟨trivial L⟩

end ExpLog

namespace Expr

variable {L : Type u} [Field L] [Differential L]

/-- **D2.** The value of `e` (total: `0⁻¹ = 0`, `E` and `Lg` junk outside `A` and `P`). -/
def eval (S : ExpLog L) (X : L) : Expr → L
  | .x => X
  | .rat q => (q : L)
  | .add a b => a.eval S X + b.eval S X
  | .mul a b => a.eval S X * b.eval S X
  | .neg a => - a.eval S X
  | .inv a => (a.eval S X)⁻¹
  | .zpow a k => a.eval S X ^ k
  | .exp a => S.E (a.eval S X)
  | .log a => S.Lg (a.eval S X)

/-- **D2.** `e` is defined in `S` at `X`: every inverted argument (and every argument of a
negative power) is nonzero, every `exp` argument is in `A`, and every `log` argument is in `P`
(the **positivity obligations**, listed by `obligations`). -/
def Defined (S : ExpLog L) (X : L) : Expr → Prop
  | .x | .rat _ => True
  | .add a b | .mul a b => a.Defined S X ∧ b.Defined S X
  | .neg a => a.Defined S X
  | .inv a => a.Defined S X ∧ a.eval S X ≠ 0
  | .zpow a k => a.Defined S X ∧ (k < 0 → a.eval S X ≠ 0)
  | .exp a => a.Defined S X ∧ a.eval S X ∈ S.A
  | .log a => a.Defined S X ∧ a.eval S X ∈ S.P

/-- **D2.** The positivity obligations: the arguments of `e`'s `log` subterms (computed). The
output of `integrateExpr` lists them; the statements assume `Defined`, which contains them
(`defined_iff`). -/
def obligations (e : Expr) : List Expr :=
  e.subterms.filterMap fun | .log a => some a | _ => none

/-- The local condition of one node (`Defined` is these, over all subterms: `defined_iff`). -/
def LocalOK (S : ExpLog L) (X : L) : Expr → Prop
  | .inv a => a.eval S X ≠ 0
  | .zpow a k => k < 0 → a.eval S X ≠ 0
  | .exp a => a.eval S X ∈ S.A
  | .log a => a.eval S X ∈ S.P
  | _ => True

/-- `Defined` is the local condition at every subterm; in particular every obligation is in `P`.
(Statement for sign-off; proof: induction on `e` with `post`'s membership, stage S1.) -/
theorem defined_iff (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ s ∈ e.subterms, s.LocalOK S X := by
  sorry

end Expr

/-! ## D3: certificates (witnesses only) -/

/-- **D3.** The witness at one visited position. `plain`: a node other than `exp`/`log` (no
witness). `gen`: this `exp`/`log` subterm becomes a new tower step. `rw N k`: this subterm is
rewritten over the steps so far: for `exp a`, `N = 1` and `a = Σ kⱼθⱼ`, value `∏ ρⱼ^{kⱼ}`; for
`log u`, `N = 1` and `u = ∏ ρⱼ^{kⱼ}`, value `Σ kⱼθⱼ`. (`N` is kept so that a forged `N ≠ 1`
is visible and rejected; ADR 0008 defers `N ≥ 2`: rescaling for `exp`, and the sign for `log`.)
`k` is a list whose length must be the current level (no trailing entries, rule 9b). -/
inductive Ann where
  | plain
  | gen
  | rw (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D3.** A representation certificate: positions of `e.subterms` in visiting order (children
before parents, each once, all of them), each with its witness. The tower, the values and every
identity are **computed** by the checker (D4); nothing here is problem data. -/
structure RepCert where
  visit : List (ℕ × Ann)
  deriving Repr

/-! ## D4: the checker -/

/-- The checker's state: the tower built so far and the value of each visited position, at the
current top level. -/
structure St where
  n : ℕ
  T : Tower n
  val : List (ℕ × Lvl n)

namespace St

def init : St := ⟨0, .base, []⟩

def get (s : St) (p : ℕ) : Option (Lvl s.n) := (s.val.find? (·.1 = p)).map (·.2)

def getE (s : St) (p : ℕ) : Except String (Lvl s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def set (s : St) (p : ℕ) (v : Lvl s.n) : St := ⟨s.n, s.T, s.val ++ [(p, v)]⟩

/-- Add a step: every value moves up a level; the position's value is the new generator. -/
def push (s : St) (st : Step s.n) (p : ℕ) : St :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)]⟩

end St

/-- An exponent list as a vector; the length is checked separately. -/
def vecOf (k : List ℤ) (n : ℕ) : Fin n → ℤ := fun j => k.getD j 0

/-- `Σ kⱼ θⱼ` with integer coefficients. -/
def combZ {n : ℕ} (k : Fin n → ℤ) (g : Fin n → Lvl n) : Lvl n := combQ (fun j => (k j : ℚ)) g

/-- The position of a child (subterms are deduplicated, so the index is unique). -/
def posOf (sub : List Expr) (c : Expr) : ℕ := sub.idxOf c

/-- **D4, one visit.** Check the witness `a` at position `p` and extend the state. Every value is
computed from the children's values; every identity is decided exactly in `Lvl` (`DecidableEq`). -/
def visitOne (sub : List Expr) (s : St) (p : ℕ) (a : Ann) : Except String St := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  match node, a with
  | .x, .plain => pure (s.set p (Lvl.x s.n))
  | .rat q, .plain => pure (s.set p (q : Lvl s.n))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b k, .plain => do
      let v ← ch b
      if k < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ k))
  | .exp b, .gen => do
      let v ← ch b
      pure (s.push (.exp v) p)
  | .log b, .gen => do
      let v ← ch b
      if h : v = 0 then throw s!"position {p}: log 0" else pure (s.push (.log v h) p)
  | .exp b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: exp rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ combZ (vecOf k s.n) s.T.theta then throw s!"position {p}: exp identity fails"
      pure (s.set p (radProd (vecOf k s.n) s.T.rad))
  | .log b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: log rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ radProd (vecOf k s.n) s.T.rad then throw s!"position {p}: log identity fails"
      pure (s.set p (combZ (vecOf k s.n) s.T.theta))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **D4.** Run the visits in order. -/
def walk (sub : List Expr) (vs : List (ℕ × Ann)) : Except String St :=
  vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) St.init

/-- **D4.** Is the tower regular? (ADR 0006's `checkTower`, S6.) -/
def regularB {n : ℕ} (T : Tower n) : Bool :=
  match checkTower T with
  | .regular => true
  | _ => false

/-- **D4.** The checked output: a regular tower, the value of every subterm, and of `e`. -/
structure RepOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  top : Lvl n

/-- **D4.** The representation checker: walk all positions, check regularity, return the tower
and the value of `e` (the last position). -/
def repOf (e : Expr) (c : RepCert) : Except String RepOut := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularB s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-! ## D5: reports -/

/-- **D5.** A report's claim at the cited position (the first position not visited):
* `undefined`: the argument of an `inv`, of a negative `zpow` or of a `log` is `0`;
* `logConst N k κ`: `uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constant `log κ`);
* `expConst N k q`: `N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0` (a new constant `e^q`);
* `expRoot N k`: `N·a = Σ kⱼθⱼ`, `N ≥ 2`, `gcd(N, k) = 1`: `exp(a)ᴺ = ∏ρⱼ^{kⱼ}`; **algebraic**
  if some log step has `N ∤ kⱼ`, otherwise an **exp pair** (needs a rescaled generator; deferred);
* `logRoot N k`: `uᴺ = ∏ρⱼ^{kⱼ}`, `N ≥ 2`, `gcd(N, k) = 1` (a **log pair**: `log u = Σ (kⱼ/N)θⱼ`
  up to the sign of the root; deferred). -/
inductive Report where
  | undefined
  | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)
  | expConst (N : ℕ) (k : List ℤ) (q : ℚ)
  | expRoot (N : ℕ) (k : List ℤ)
  | logRoot (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D5.** A report certificate: the visits before the cited position, and the claim. The cited
position is **computed**: the first position of `e.subterms` the visits leave out whose children
are all visited (`citedPos`), so the cited subterm is never chosen as data. -/
structure ReportCert where
  visit : List (ℕ × Ann)
  rep : Report
  deriving Repr

/-- `gcd(N, k₁, …, kₙ)`. -/
def gcdL (N : ℕ) (k : List ℤ) : ℕ := k.foldl (fun g z => Nat.gcd g z.natAbs) N

/-- Whether step `j` is a log step. -/
def Tower.isLog : {n : ℕ} → Tower n → Fin n → Bool
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases true fun i => Tower.isLog T i
  | _, .snoc T (.exp _) => Fin.lastCases false fun i => Tower.isLog T i

/-- The kind of a checked report (computed from the checked data, never supplied). -/
inductive ReportKind where
  | undefined | logConst | expConst | algebraic | expPair | logPair
  deriving DecidableEq, Repr

/-- **D5.** The checked output of a report. -/
structure ReportOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  pos : ℕ
  kind : ReportKind

/-- **D5.** The cited position: the first unvisited position whose children are all visited. -/
def citedPos (sub : List Expr) (s : St) : Option ℕ :=
  (List.range sub.length).find? fun p =>
    (s.get p).isNone && (sub[p]?.map fun e => e.children.all fun c => (s.get (posOf sub c)).isSome)
      == some true

/-- **D5.** The report checker. -/
def checkReport (e : Expr) (w : ReportCert) : Except String ReportOut := do
  let sub := e.subterms
  let s ← walk sub w.visit
  if !regularB s.T then throw "the tower is not regular"
  let some p := citedPos sub s | throw "no position left to cite"
  let some node := sub[p]? | throw "internal: cited position out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  let out (k : ReportKind) : ReportOut := ⟨s.n, s.T, s.val, p, k⟩
  match w.rep, node with
  | .undefined, .inv b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .undefined, .zpow b k => do
      if ¬ (k < 0 ∧ (← ch b) = 0) then throw "undefined: not a negative power of 0"
      pure (out .undefined)
  | .undefined, .log b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .logConst N k κ, .log b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ κ = 1 ∨ κ = 0 ∨ gcdL N k ≠ 1 then throw "logConst: shape"
      if v ^ N ≠ (κ : Lvl s.n) * radProd (vecOf k s.n) s.T.rad then throw "logConst: identity fails"
      pure (out .logConst)
  | .expConst N k q, .exp b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ q = 0 ∨ gcdL N k ≠ 1 then throw "expConst: shape"
      if (N : Lvl s.n) * v ≠ (q : Lvl s.n) + combZ (vecOf k s.n) s.T.theta then
        throw "expConst: identity fails"
      pure (out .expConst)
  | .expRoot N k, .exp b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "expRoot: shape"
      if (N : Lvl s.n) * v ≠ combZ (vecOf k s.n) s.T.theta then throw "expRoot: identity fails"
      let kv := vecOf k s.n
      let alg := (List.finRange s.n).any fun j => Tower.isLog s.T j && (kv j % (N : ℤ) != 0)
      pure (out (if alg then .algebraic else .expPair))
  | .logRoot N k, .log b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "logRoot: shape"
      if v = 0 ∨ v ^ N ≠ radProd (vecOf k s.n) s.T.rad then throw "logRoot: identity fails"
      pure (out .logPair)
  | _, _ => throw "the report does not fit the cited node"

/-! ## D6: what the reports mean (statements) -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D6.** `φ` represents the visited subterms: a differential ring hom from the top level,
`x ↦ X`, each visited position's value to the subterm's value. -/
def IsRep (sub : List Expr) {n : ℕ} (T : Tower n) (vals : List (ℕ × Lvl n)) (S : ExpLog L)
    (X : L) (φ : Lvl n →+* L) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (Lvl.x n) = X ∧
    ∀ pv ∈ vals, φ pv.2 = (sub.getD pv.1 .x).eval S X

/-- **D6.** The claim of a checked report, in `S` at `X`, for `e` defined there. `undefined`
claims that `e` is defined nowhere (stated separately, `report_undefined`). The others give a
representation of the visited subterms and the relation at the cited subterm. -/
def ReportOut.Holds (e : Expr) (o : ReportOut) (r : Report) (S : ExpLog L) (X : L) : Prop :=
  ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧
    match r, e.subterms.getD o.pos .x with
    | .logConst N k κ, .log b =>
        ∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧
          (N : L) * S.Lg (b.eval S X) = c + φ (combZ (vecOf k o.n) o.T.theta)
    | .expConst N k q, .exp b =>
        (q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ (radProd (vecOf k o.n) o.T.rad)
    | .expRoot N k, .exp b =>
        2 ≤ N ∧ (S.E (b.eval S X)) ^ N = φ (radProd (vecOf k o.n) o.T.rad)
    | .logRoot N k, .log b =>
        2 ≤ N ∧ (b.eval S X) ^ N = φ (radProd (vecOf k o.n) o.T.rad) ∧
          (N : L) * S.Lg (b.eval S X) = φ (combZ (vecOf k o.n) o.T.theta)
    | _, _ => True

end Meaning

/-! ## D7: the builder (untrusted search; its output is checked by D4/D5) -/

/-- A rational constant of `Lvl n`, if it is one (exact: `spanQ` on the family `(1)`). -/
def ratOf {n : ℕ} (v : Lvl n) : Option ℚ :=
  (spanQ (fun _ : Fin 1 => (1 : Lvl n)) v).map (· 0)

/-- Lift an element `k` levels up. -/
def liftK : (k : ℕ) → {i : ℕ} → Lvl i → Lvl (i + k)
  | 0, _, a => a
  | k + 1, _, a => Lvl.up (liftK k a)

/-- The `i`-th generator (`0` is `x`) of `Lvl m`. -/
def genAt (m i : ℕ) : Lvl m := if h : i < m + 1 then Lvl.gens m ⟨i, h⟩ else 0

/-- The `exp` and `log` subterms that occur **inside some `exp` argument**, children first
(positions in `e.subterms`): the only ones the free reading needs as generators. (v1 first used
all `exp`/`log` subterms; `spanQ` at `Lvl 3` then took 480–625 s on two test inputs.) -/
def elPos (sub : List Expr) : List ℕ :=
  let inner : List Expr := sub.flatMap fun e => match e with
    | .exp a => a.subterms.filter fun s => match s with
      | .exp _ | .log _ => true
      | _ => false
    | _ => []
  (List.range sub.length).filter fun p => match sub[p]? with
    | some s => s ∈ inner
    | none => false

/-- **The free reading** of an expression: its `exp`/`log` subterms as independent generators of
`Lvl m` (`m` = their number). `none` on a division by `0`. Used only to order the visits. -/
def freeVal (sub : List Expr) (m : ℕ) (els : List ℕ) : Expr → Option (Lvl m)
  | .x => some (Lvl.x m)
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← freeVal sub m els a) + (← freeVal sub m els b))
  | .mul a b => do pure ((← freeVal sub m els a) * (← freeVal sub m els b))
  | .neg a => do pure (- (← freeVal sub m els a))
  | .inv a => do
      let v ← freeVal sub m els a
      if v = 0 then none else pure v⁻¹
  | .zpow a k => do
      let v ← freeVal sub m els a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | e@(.exp _) | e@(.log _) => some (genAt m (els.idxOf (posOf sub e) + 1))

/-- Keep the first occurrence of each entry. -/
def dedupKeep (l : List ℕ) : List ℕ :=
  l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) []

/-- **D7, the base-generator-first order.** Group the `exp` subterms whose free arguments differ by
a nonzero rational factor; in each group of two or more, the one with the smallest absolute
factor is the base. The visiting order is each base's subterms (children first), then all
positions in post-order. Untrusted: any children-first order is accepted by the checker. -/
def visitOrder (e : Expr) (baseFirst : Bool := true) : List ℕ :=
  let sub := e.subterms
  let all := List.range sub.length
  if !baseFirst then all else
  let els := elPos sub
  let m := els.length
  let exps : List (ℕ × Lvl m) := all.filterMap fun p => match (sub[p]? : Option Expr) with
    | some (Expr.exp a) => (freeVal sub m els a).map fun v => (p, v)
    | _ => none
  -- groups: (head value, members with |factor|)
  let groups : List (Lvl m × List (ℚ × ℕ)) := exps.foldl (fun gs pv =>
    match gs.findIdx? (fun g => (g.1 ≠ 0 && (spanQ (fun _ : Fin 1 => g.1) pv.2).isSome)) with
    | some i =>
      let hd : Lvl m := (gs[i]?.map (·.1)).getD 1
      let c := ((spanQ (fun _ : Fin 1 => hd) pv.2).map (· 0)).getD 1
      gs.modify i fun g => (g.1, g.2 ++ [(|c|, pv.1)])
    | none => gs ++ [(pv.2, [(1, pv.1)])]) []
  let bases := groups.filterMap fun g =>
    if g.2.length < 2 then none else
    (g.2.foldl (fun best cp => match best with
      | none => some cp
      | some b => if cp.1 < b.1 then some cp else some b) none).map (·.2)
  let pre := bases.flatMap fun p => match sub[p]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  dedupKeep (pre ++ all)

/-- **D7.** The builder's outcome (unchecked). -/
inductive BuildOut where
  | rep (c : RepCert)
  | report (w : ReportCert)
  | failed (msg : String)
  deriving Repr

/-- **D7.** The witness at one position, or a report (structure-theorem witnesses, ADR 0006:
`spanQ` on the step targets; `N = denL r`, `kⱼ = N·rⱼ`; `q`, `κ` read off with `ratOf`). -/
def decide (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : Expr) : Except (Option Report) (Lvl s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error none
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .inv b => do if (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .zpow b k => do if k < 0 ∧ (← ch b) = 0 then throw (some .undefined) else pure .plain
  | .exp b => do
      let v ← ch b
      match spanQ s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf ((N : Lvl s.n) * v - combZ (vecOf k s.n) s.T.theta) with
        | none => throw none
        | some q =>
          if q ≠ 0 then throw (some (.expConst N k q))
          else if N = 1 then pure (.rw 1 k) else throw (some (.expRoot N k))
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      match spanQ s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match ratOf (v ^ N / radProd (vecOf k s.n) s.T.rad) with
        | none => throw none
        | some κ =>
          if κ ≠ 1 then throw (some (.logConst N k κ))
          else if N = 1 then pure (.rw 1 k) else throw (some (.logRoot N k))
  | _ => pure .plain

/-- **D7.** The builder: visit in `visitOrder`, decide each witness, advance with the checker's
own step (`visitOne`), and stop at the first report. -/
def build (e : Expr) (baseFirst : Bool := true) : BuildOut :=
  let sub := e.subterms
  let rec go : List ℕ → St → List (ℕ × Ann) → BuildOut
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decide sub s p with
      | .error (some r) => .report ⟨acc, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrder e baseFirst) St.init []

/-! ## D8: integration of expressions -/

/-- **D8.** The answer for an expression: `risch` on a checked representation, or a checked
report, or a builder failure. `ran` records that the answer is **`risch` on the computed tower and
value** (`integrateExpr_ran`). -/
inductive ExprResult (e : Expr) where
  | ran (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) (r : RischResult o.T o.top)
  | report (w : ReportCert) (o : ReportOut) (h : checkReport e w = .ok o)
  | failed (msg : String)

/-- **D8.** Build, check, integrate. -/
def integrateExpr (e : Expr) : ExprResult e :=
  match build e with
  | .rep c =>
    match h : repOf e c with
    | .ok o => .ran c o h (risch o.T o.top)
    | .error m => .failed m
  | .report w =>
    match h : checkReport e w with
    | .ok o => .report w o h
    | .error m => .failed m
  | .failed m => .failed m

/-! ## Statements for sign-off -/

section Statements

variable {L : Type u} [Field L] [Differential L]

/-- **S3a (embedding lemma, base).** `X′ = 1` in characteristic 0 makes `x ↦ X` a differential
embedding of `ℚ(x)`. (`X` is transcendental over `ℚ`: an algebraic `X` has `X′ = 0`.) -/
theorem exists_base [CharZero L] (X : L) (hX : X′ = 1) :
    ∃ φ : Lvl 0 →+* L, (∀ a, φ ((Tower.base : Tower 0).D a) = (φ a)′) ∧ φ (Lvl.x 0) = X := by
  sorry

/-- **Characteristic `p` (checklist item 2).** No ring hom from `ℚ(x)` into a field of
characteristic 2, so Rep needs `[CharZero L]`: the trivial structure exists there, and `x` is
defined in it. -/
theorem no_hom_charTwo (φ : Lvl 0 →+* ZMod 2) : False := by
  have h : (2 : Lvl 0) * (2 : Lvl 0)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  have h2 := congrArg φ h
  rw [map_mul, map_one, map_ofNat] at h2
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_mul] at h2
  exact zero_ne_one h2

/-- The law a generator's value must satisfy over `φ`. -/
def StepLaw {k : ℕ} (T : Tower k) (φ : Lvl k →+* L) : Step k → L → Prop
  | .log u _, y => y′ = φ (T.D u) / φ u
  | .exp b, y => y ≠ 0 ∧ y′ = φ (T.D b) * y

/-- **S3 (the embedding lemma).** Over a tower that stays regular, a lawful value of the new
generator extends a differential embedding by one level. **Nothing is assumed about `L`'s
constants**: transcendence comes from the regularity of `Lvl`'s tower (an algebraic `y` would
give, from the coefficients of its minimal polynomial, `D(t − v) = 0` for log and
`D(tᴺ/z) = 0` for exp, a new constant). -/
theorem extend_step {k : ℕ} (T : Tower k) (s : Step k) (hT : IsRegularTower (T.snoc s))
    (φ : Lvl k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLaw T φ s y) :
    ∃ ψ : Lvl (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (Lvl.up a) = φ a) ∧ ψ (Lvl.t k) = y := by
  sorry

/-- **Rep (the headline representation theorem).** A checked certificate gives a regular tower
in which every subterm of `e` has a value, and **in every exp/log structure in which `e` is
defined**, a differential embedding of the tower sends each value to the subterm's value, and
the top value to `e`'s. -/
theorem repOf_sound [CharZero L] (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    IsRegularTower o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X →
      ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval S X := by
  sorry

/-- **R-undefined.** A checked `undefined` report: `e` is defined in **no** exp/log structure
(of characteristic 0, with `X′ = 1`). -/
theorem report_undefined [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hk : o.kind = .undefined) (S : ExpLog L) (X : L)
    (hX : X′ = 1) : ¬ e.Defined S X := by
  sorry

/-- **R (the other reports).** A checked report's relation holds in every exp/log structure in
which `e` is defined: `logConst` gives a constant `c` with `E c = κ ≠ 1`; `expConst` the factor
`E q`, `q ≠ 0`; `expRoot` and `logRoot` an `N`-th power relation, `N ≥ 2`. The checked tower is
regular. -/
theorem report_sound [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) : IsRegularTower o.T ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X → o.Holds e w.rep S X := by
  sorry

/-- The new constant is not `0`, and differs from every constant whose `E` is `1`: `κ ≠ 1`, so
`c ≠ 0` (`E 0 = 1`). (Corollary of R; for the record.) -/
theorem logConst_ne_zero [CharZero L] (S : ExpLog L) {c : L} (hc : c ∈ S.A) {κ : ℚ} (hκ : κ ≠ 1)
    (hE : S.E c = κ) : c ≠ 0 := by
  rintro rfl
  rw [S.E_zero] at hE
  have h1 : ((κ : ℚ) : L) = ((1 : ℚ) : L) := by rw [← hE, Rat.cast_one]
  exact hκ (Rat.cast_injective h1)

/-- **Body equation of D8 (rule 9c).** The answer of `ran` is `risch` on the computed tower and
value: nothing is chosen. -/
theorem integrateExpr_ran (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : r = risch o.T o.top := by
  sorry

/-- **D8, the meaning of an answer** in `S` at `X`, through the realization the embedding gives:
`integral` and `notElementary` are claims about `e.eval S X` in `L`. -/
def ExprResult.Holds {e : Expr} (S : ExpLog L) (X : L) : ExprResult e → Prop
  | .ran _ o _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .invalidTower _ => ¬ IsRegularTower o.T
    | .unknown _ => True
  | .report w o _ => if o.kind = .undefined then ¬ e.Defined S X else o.Holds e w.rep S X
  | .failed _ => True

/-- **E2E (end to end).** If `L`'s constants are an algebraically closed `C` and `L` is
generated over `C` by `X` and the values of `e`'s subterms (as a realization is generated), then
in every exp/log structure on `L` in which `e` is defined, `integrateExpr e`'s answer holds. The
real model needs constants `ℂ`, so it enters through S7 (complexification), not here. -/
theorem integrateExpr_sound (e : Expr) {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (integrateExpr e).Holds S X := by
  sorry

/-- **S1 (non-vacuity: the formal tower model).** For every checked certificate there is an
exp/log structure on the computed tower's own field, with its own derivation, in which `e` is
defined and has the computed value (`A = ℤ-span θ`, `P = ⟨ρ⟩`, `E (Σ kθ) = ∏ ρᵏ`; well defined
because the `wⱼ` are ℚ-independent on a regular tower). This is why log rewrites need `N = 1`:
with `N ≥ 2` the sign of the root is lost, and `log(−(x+1)) + log(x+1)` over `log((x+1)²)` would
check while being defined nowhere (`DraftTests.lean`, "the sign conflict"). -/
theorem towerModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    letI : Differential (Lvl o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (Lvl o.n), e.Defined S (Lvl.x o.n) ∧ e.eval S (Lvl.x o.n) = o.top := by
  sorry

/-- **S1 (the constant-step control).** The axioms do not force `log(2x) = log x`: some
exp/log structure (on the tower `log x, exp 0`, with `Lg 2 = t₂`) has `log(2x)` and `log x`
defined with different values. -/
theorem logTwo_not_forced :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : CharZero L) (S : ExpLog L) (X : L),
      X′ = 1 ∧ (Expr.log (.mul (.rat 2) .x)).Defined S X ∧ (Expr.log .x).Defined S X ∧
      (Expr.log (.mul (.rat 2) .x)).eval S X ≠ (Expr.log .x).eval S X := by
  sorry

end Statements

end Risch.Build
````

## Appendix B: the draft's tests (`~/scratch/adr8/DraftTests.lean`, verbatim)

````lean
import Draft

/-!
# ADR 0008 draft v1: sanity tests and checklist controls (evaluated, `#guard`)

`shape e` runs the builder and then the checker on its output (no `risch`): `ok n=…` (a checked
representation over a regular tower of `n` steps), `report …` (a checked report and its computed
kind), or `failed …` / `rejected …`. `chk e c` and `chkR e w` run the checkers on hand-written
(forged) certificates.
-/

open Risch Risch.Build Expr

namespace T

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def q (r : ℚ) : Expr := .rat r
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def sub (a b : Expr) : Expr := a + -b
def dv (a b : Expr) : Expr := a * .inv b
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .algebraic => "algebraic" | .expPair => "expPair" | .logPair => "logPair"

def chk (e : Expr) (c : RepCert) : String :=
  match repOf e c with
  | .ok o => s!"ok n={o.n}"
  | .error m => s!"rejected: {m}"

def chkR (e : Expr) (w : ReportCert) : String :=
  match checkReport e w with
  | .ok o => s!"report {kindS o.kind} at {o.pos}"
  | .error m => s!"rejected: {m}"

def shape (e : Expr) (baseFirst : Bool := true) : String :=
  match build e baseFirst with
  | .rep c => chk e c
  | .report w => chkR e w
  | .failed m => s!"failed: {m}"

/-! ## Honest controls: regular inputs build one generator per step, no rewrite, no report -/

#guard shape (Lg X * Lg (X + 1)) == "ok n=2"
#guard shape (E X + E (X * X)) == "ok n=2"
#guard shape (E (X * Lg X)) == "ok n=2"              -- xˣ: log x, exp(x·t₁)
#guard shape (E (X + 1)) == "ok n=1"                 -- e^{x+1} alone: a generator, not a report

/-! ## Rewrites within ℚ -/

#guard shape (Lg X + Lg (X * X)) == "ok n=1"           -- log(x²) = 2t₁
#guard shape (Lg (X * X) + Lg X) == "report logPair at 3"
  -- log x over log(x²): r = 1/2, N = 2: a log pair (v1 rewrites logs with N = 1 only)
#guard shape (E X + E (2 * X)) == "ok n=1"             -- e^{2x} = t₁²
#guard shape (E X * E (X * X) + E (X + X * X)) == "ok n=2"
#guard shape (Lg X + E (Lg X)) == "ok n=1"              -- exp(log x) = x
#guard shape (E X + Lg (E X)) == "ok n=1"               -- log(eˣ) = x
#guard shape (E (2 * Lg X)) == "ok n=1"                 -- exp(2 log x) = x²
#guard shape (Lg X + E X + Lg (X * E X)) == "ok n=2"   -- log(x eˣ) = t₁ + x

/-! ## The base-generator-first order (and its negative control) -/

#guard shape (E (2 * X) + E X) == "ok n=1"
#guard shape (E (2 * X) + E X) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * X + 2) + E (X + 1)) == "ok n=1"    -- the free reading sees 2x+2 = 2(x+1)
#guard shape (E (2 * X + 2) + E (X + 1)) (baseFirst := false) == "report expPair at 7"
#guard shape (E (q (1/2) * X) + E X) == "ok n=1"       -- base e^{x/2}: eˣ = t₁²
#guard shape (E X + E (q (1/2) * X)) == "ok n=1"
#guard shape (E X + E (q (1/2) * X)) (baseFirst := false) == "report expPair at 4"
#guard shape (E (2 * (X * Lg X)) + E (X * Lg X)) == "ok n=2"  -- free reading: log x is a variable
-- R-exp-1183/1184's shape: the base eˣ is not a subterm, so a pair report (rule 14, the ADR):
-- base-first visits e^{2x} (factor 2/3) first, and cites e^{3x} (position 3): (e^{3x})² = t₁³
#guard shape (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"
#guard shape (dv (E (3 * X)) (sub (E (2 * X)) 1)) == "report expPair at 3"

/-! ## Reports: new constants, algebraic, pairs, undefined -/

#guard shape (Lg X + Lg (2 * X)) == "report logConst at 4"   -- log 2
#guard shape (Lg 2) == "report logConst at 1"
#guard shape (Lg X + Lg (-X)) == "report logConst at 3"      -- κ = −1
#guard shape (E X + E (X + 1)) == "report expConst at 4"     -- e
#guard shape (E 1) == "report expConst at 1"
#guard shape (E X + E (q (1/2) * X + 1)) == "report expConst at 6"
#guard shape (E (q (1/2) * Lg X)) == "report algebraic at 4"  -- √x
#guard shape (E (q (1/3) * Lg X) * E X) == "report algebraic at 4"
#guard shape (Lg (sub X X)) == "report undefined at 3"
#guard shape (dv 1 (sub (E X) (E X))) == "report undefined at 5"
#guard shape (pw (sub X X) (-1)) == "report undefined at 3"
#guard shape (E (Lg (sub X X))) == "report undefined at 3"
-- the sign conflict: log(−(x+1)) and log(x+1) over log((x+1)²); with N = 2 log rewrites this
-- would check while being defined nowhere; v1 reports the log pair instead
#guard shape (Lg ((X + 1) * (X + 1)) + Lg (X + 1) + Lg (-(X + 1))) == "report logPair at 5"

/-! ## Degenerate inputs -/

#guard shape (q 3) == "ok n=0"
#guard shape X == "ok n=0"
#guard shape (Lg 1) == "ok n=0"           -- rw N = 1, k = []: value 0
#guard shape (E 0) == "ok n=0"            -- rw: value 1
#guard shape (pw X 0) == "ok n=0"
#guard shape (pw (sub X X) 0) == "ok n=0" -- 0⁰ = 1: not undefined
#guard shape (E (Lg 1)) == "ok n=0"
#guard shape (Lg (E 0)) == "ok n=0"
#guard shape (Lg X + Lg 1) == "ok n=1"    -- a zero exponent vector at level 1: rw 1 [0]

/-! ## Forged representation certificates (rule 9b), on `e₁ = log x + log(2x)` and others.
Positions of `e₁`: 0 `x`, 1 `log x`, 2 `2`, 3 `2x`, 4 `log(2x)`, 5 the sum. -/

def e₁ : Expr := Lg X + Lg (2 * X)
#guard e₁.subterms.length == 6

-- κ = 2 hidden as κ = 1: `log(2x) = t₁` (the realization-blind rewrite) is rejected
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: log identity fails"
-- the honest certificate with log(2x) as a second generator: the tower is irregular
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₂ : Expr := Lg X + Lg (X * X)   -- 0 x, 1 log x, 2 x², 3 log x², 4 sum
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩ == "ok n=1"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 0 [2]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 2 [4]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 2
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2, 0]), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- trailing 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 []), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- too short
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [3]), (4, .plain)]⟩
  == "rejected: position 3: log identity fails"                               -- wrong k
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .gen), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 2: the witness does not fit the node"               -- gen at `x²`
#guard chk e₂ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 1: the witness does not fit the node"               -- log without witness
#guard chk e₂ ⟨[(0, .plain), (2, .plain), (3, .gen), (1, .rw 1 [1]), (4, .plain)]⟩
  == "rejected: position 1: log identity fails"   -- log x over log x² needs N = 2: not a rewrite
#guard chk e₂ ⟨[(1, .gen), (0, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 used before it is visited"                         -- parent first
#guard chk e₂ ⟨[]⟩ == "rejected: not every subterm is visited"                -- empty witness
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2])]⟩
  == "rejected: not every subterm is visited"                                 -- missing root
#guard chk e₂ ⟨[(0, .plain), (0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 visited twice"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain), (9, .plain)]⟩
  == "rejected: position 9 out of range"

def e₃ : Expr := E X + E (X + 1)     -- 0 x, 1 eˣ, 2 1, 3 x+1, 4 e^{x+1}, 5 sum
-- e^{x+1} = t₁ (dropping the constant `e`, as SymPy's TODO does) is rejected
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: exp identity fails"
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₄ : Expr := E X + E (2 * X)     -- 0 x, 1 eˣ, 2 2, 3 2x, 4 e^{2x}, 5 sum
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [2]), (5, .plain)]⟩
  == "ok n=1"
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 2 [2]), (5, .plain)]⟩
  == "rejected: position 4: exp rewrite needs N = 1"                          -- N = 2 (rescale)
#guard chk e₄ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen), (1, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 1: exp identity fails"         -- eˣ = t₁ over e^{2x}: needs a rescale

def e₅ : Expr := Lg (sub X X)        -- 0 x, 1 −x, 2 x − x, 3 log(x − x)
#guard chk e₅ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .gen)]⟩
  == "rejected: position 3: log 0"

/-! ## Forged reports (rule 9b) -/

-- the honest report on e₁: log(2x) = t₁ + log 2
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 1 [1] 2⟩
  == "report logConst at 4"
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 1 [1] 1⟩
  == "rejected: logConst: shape"                                              -- κ = 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 1 [1] 3⟩
  == "rejected: logConst: identity fails"                                     -- wrong κ
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 2 [2] 4⟩
  == "rejected: logConst: shape"                                              -- gcd(N, k) ≠ 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 1 [1] 0⟩
  == "rejected: logConst: shape"                                              -- κ = 0
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .logConst 0 [0] 2⟩
  == "rejected: logConst: shape"                                              -- N = 0
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain)], .logConst 1 [1] 2⟩
  == "rejected: the report does not fit the cited node"  -- the cited position is computed: 3
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .undefined⟩
  == "rejected: undefined: the argument is not 0"
-- the reverse order is also honest: log x over log(2x) needs log(1/2); the cited position is
-- computed (1, `log x`), not chosen
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], .logConst 1 [1] (1/2)⟩
  == "report logConst at 1"
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], .logConst 1 [1] 2⟩
  == "rejected: logConst: identity fails"

-- e^{x+1} over eˣ: the constant e
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .expConst 1 [1] 1⟩
  == "report expConst at 4"
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .expConst 1 [1] 0⟩
  == "rejected: expConst: shape"                                              -- q = 0
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .expRoot 1 [1]⟩
  == "rejected: expRoot: shape"                                               -- N = 1

-- e^{2x} over eˣ is a rewrite, not a root: a non-canonical root report is rejected
#guard chkR e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], .expRoot 2 [4]⟩
  == "rejected: expRoot: shape"                                               -- gcd(2, 4) = 2

-- √x = exp(log(x)/2): 0 1/2, 1 x, 2 log x, 3 (1/2)·log x, 4 exp
def e₆ : Expr := E (q (1/2) * Lg X)
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], .expRoot 2 [1]⟩
  == "report algebraic at 4"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], .expRoot 2 [2]⟩
  == "rejected: expRoot: shape"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], .expConst 2 [1] 0⟩
  == "rejected: expConst: shape"

-- an undefined report needs the cited argument to be 0
#guard chkR e₅ ⟨[(0, .plain), (1, .plain), (2, .plain)], .undefined⟩ == "report undefined at 3"
#guard chkR e₅ ⟨[(0, .plain), (1, .plain)], .undefined⟩
  == "rejected: the report does not fit the cited node"      -- cites `x − x` (an add node)

-- an irregular prefix tower is rejected before any report is read
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen)], .undefined⟩
  == "rejected: the tower is not regular"

/-! ## The free reading and the order -/

-- positions: 0 `2`, 1 `x`, 2 `2x`, 3 `e^{2x}`, 4 `eˣ`, 5 the sum: the base `eˣ` first
#guard visitOrder (E (2 * X) + E X) == [1, 4, 0, 2, 3, 5]
#guard visitOrder (E (2 * X) + E X) false == [0, 1, 2, 3, 4, 5]

end T
````

## Appendix C: the path test (`~/scratch/adr8/DraftPathTest.lean`, verbatim)

````lean
import Draft

/-!
# ADR 0008 draft v1: the end-to-end path test (evaluated, `#guard`)

Every stage is computed, none supplied: the free reading and the base-first order, the builder's
structure-theorem witnesses (`spanQ`, `denL`, `ratOf`), the checker (`repOf`: values, identities,
`checkTower`), and `risch` on the computed tower and value (`integrateExpr`).
-/

open Risch Risch.Build Expr

namespace P

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def dv (a b : Expr) : Expr := a * .inv b

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .algebraic => "algebraic" | .expPair => "expPair" | .logPair => "logPair"

def res (e : Expr) : String :=
  match integrateExpr e with
  | .ran _ o _ r => s!"n={o.n} " ++ match r with
    | .integral _ _ => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report _ o _ => s!"report {kindS o.kind} at {o.pos}"
  | .failed m => s!"failed: {m}"

/-- The path example: `2e^{2x} + eˣ + (log x + log(x²))/x`. Post-order meets `e^{2x}` before
`eˣ`; the base-first order visits `eˣ` first (generator), then `e^{2x} = t₁²` (exp rewrite),
`log x` (generator), `log(x²) = 2t₂` (log rewrite). The tower `eˣ, log x` is checked regular, and
`risch` integrates `2t₁² + t₁ + 3t₂/x` (`t₁² + t₁ + 3t₂²/2`). -/
def ePath : Expr := 2 * E (2 * X) + E X + dv (Lg X + Lg (X * X)) X

#guard res ePath == "n=2 integral"
-- without the base-first order the same expression is an exp pair (rule 14's coverage loss shape)
#guard (match build ePath false with
  | .report w => (match checkReport ePath w with | .ok o => kindS o.kind | .error m => m)
  | _ => "no report") == "expPair"

-- `notElementary` through the same path: `e^{x²}` and `1/log x`.
#guard res (E (X * X)) == "n=1 notElementary"
#guard res (dv 1 (Lg X)) == "n=1 notElementary"

-- Reports through `integrateExpr`.
#guard res (Lg X + Lg (2 * X)) == "report logConst at 4"
#guard res (dv (E (3 * X)) (E (2 * X) + 1)) == "report expPair at 3"

end P
````

## Appendix D: the prototype runs (2026-11-08)

The prototype is untrusted research code (SymPy). On this branch it gains `--adr8` (no rescaling:
an exp pair is reported; log rewrites with `N ≥ 2` are reported as `logPair`; the base-first order
by the free reading) and `--no-base-first` (the order's negative control). The default mode is
unchanged. `PY=~/venvs/risch/bin/python`, `P=notes/research/tower-construction-proto.py`.

**Examples** (`$PY -I $P [mode]`; 33 examples, 4 new: two order examples, the R-exp-1183 shape,
the sign conflict):
- default: `mismatches: 0` (the sign conflict builds `ok`: the defect);
- `--adr8`: `mismatches: 0` against the ADR 0008 expectations (`ADR8_WANT`: the second rescale
  example, the pair, the rational-`r` log example and the sign conflict are reports; `e^{x/2}`
  over `eˣ` builds, base `e^{x/2}`);
- `--adr8 --no-base-first`: `mismatches: 3`, as intended (the negative control: `e^{x/2}` over
  `eˣ`, and both order examples, become pairs).

**Corpus** (`$PY -I $P [mode] --corpus corpus/<file>.json`; about 1 s each):

| mode | `explog.json` (173) | `explog_excluded.json` (124) |
|---|---|---|
| default (rescaling) | 168 ok, 5 report | 78 algebraic, 8 newConstant, 38 not exp/log |
| **`--adr8`** | **166 ok, 7 report**: R-exp-302, R-exp-1128, R-log-403, R-log-408, R-log-423 (preprocessing), **R-exp-1183, R-exp-1184** (pair) | 77 algebraic, 8 newConstant, 38 not exp/log, **1 pair (R-exp-1223)** |
| `--adr8 --no-base-first` | 142 ok, 31 report (26 pairs: the lead's list) | 73 algebraic, 8, 38, 5 pair |

- `diff` of the default and `--adr8` outputs on `explog.json`, R-exp-1183/1184 removed: empty.
  The 166 towers and values are identical.
- **`logPair` count: 0** in every corpus output; and the instrumented count of `N ≥ 2` log
  rewrites (`~/scratch/adr8/proto/count_logN.py`, which wraps `Builder.log_step`): `entries with
  an N>=2 log rewrite: 0` on both files. Its positive control (`ctl.json`: `log(x²+2x+1) +
  log(x+1)`, and the sign conflict) counts 2.
- **The rejected alternatives** were measured with intermediate versions of the prototype in
  `~/scratch/adr8/proto/`: `proto_coeffmul.py` (the syntactic factor, kept: 165 ok, R-exp-1161
  differs) and the restart rule (not kept: 162 ok, 6 pairs: S-hexp-ratexp, S-hexp-logx2,
  R-exp-1116, R-exp-1162, R-exp-1183, R-exp-1184).
