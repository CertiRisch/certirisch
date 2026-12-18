# ADR 0067: the analytic model, stage A8 (the algebraic integrator's answers as germs at a point): scoping (docs only, for sign-off)

**Status:** scoping, for the lead's sign-off. Docs only; no Lean is written until sign-off.
**Session:** the analytic-model session; branch `adr67-alg-germs` (`~/scratch/wt-adr67`).
**Reserved:** `notes/decisions/RESERVED.md`, 0067 (2026-12-13; row on `a6cd-scope` `ff454b2a`, queued for a docs-only merge to `main`).

## 0. The brief (the lead, 2026-12-13, verbatim)

```
After A6d-1a is gated: pause the continuity track (record Rioboo,
Jeffrey–Rich rectification and certified rewrites as possible future
stages in ADR 0066). Next, docs only: scope a local analytic reading
for the algebraic side's answers (milestones 1–4, AlgResult.Holds),
analogous to ADR 0042's germ reading on the transcendental side. Cover:
what it means for an AlgC answer to hold as germs at a point (choice of
branch of y on the curve, points where the branch is analytic, how the
algebraic realization AlgReal maps into meromorphic germs); what the
theorem shapes would be for integral and notElementary; what existing
machinery carries over (ADR 0042/0046's germ layer, the A7 results for
older algebraic routes); and a staged estimate, surveying before
estimating. Design it so class C's answers can reuse it later. Reserve
the ADR number, write the scoping, and stop for sign-off.
```

**Addendum (the lead, 2026-12-13, verbatim):**

```
In ADR 0067's staging, put first the construction of one concrete
AlgReal (ℂ(z, Y) with Y a branch of y at z₀), as the non-vacuity
instance for milestones 1–4's soundness; the germ reading second.
Also give the publication session one README line: the algebraic
side's realization-based claims are proved, with non-vacuity (a
concrete realization) pending ADR 0067.
```

Recorded: §7's first stage is the concrete realization (A8-R), with instances on milestones 1–4's inputs; the germ
reading (A8-G) is second. The README line is in §12.

## 1. Summary

1. **The reading reduces to one construction: a realization inside the germ field.** Every milestone's meaning
   (`AlgResult.Holds`, `AlgResult2.Holds`) is a statement in **every** abstract realization `R : AlgReal inp Ck L`
   (ADR 0052 A-D4), and every milestone headline is `CompleteOn`/`CompleteOn2`, whose `sound` field quantifies over
   all of them (`Ck L : Type`). So a germ reading needs no new soundness proof: it needs **one realization whose `L`
   is a subfield of the germ field `M z₀`** and whose `x`, `y` are the germs `z` and a branch `Y` of `y`. Then
   `sound` gives the identity (or the non-elementarity) as germs. This is exactly how ADR 0037's T7 and ADR 0040's
   A3-T1 made `risch`'s `notElementary` a statement about germs (`risch_notElementary_germ`), and how ADR 0046 (A7)
   read the older algebraic routes (realizations embedded in `M z₀`).
2. **The branch (§3.1).** A branch of `y` at `z₀` is a germ `Y ∈ M z₀` with `f(z, Y) = 0` in `M z₀` (a
   meromorphic root). Since `f` is monic in `y` with polynomial coefficients, a meromorphic branch is analytic at
   `z₀`. Branches exist exactly at the points where some local root of `f(z₀, ·)` is unramified: at every `z₀`
   off the discriminant's zeros all `n` roots are branches; at a branch point a ramified root has no meromorphic
   germ (Puiseux; `y² = x` at `0`, by orders). So the hypothesis "`Y` is a branch at `z₀`" is the whole point
   condition, and no separate list of excluded points is needed for the realization.
3. **The realization (§3.2).** `K = ℂ(z, Y) ⊆ M z₀` (an intermediate field) is closed under `′`
   (`Y′ = −f_x(z, Y)/f_y(z, Y)`, with `f_y(z, Y) ≠ 0` because `f` is squarefree over `ℂ(x)`, from `inp.Valid`), its
   constants are `ℂ` (the germ field's constants), and `adjoin ℂ {z, Y} = ⊤` in it. So
   `germReal inp z₀ Y : AlgReal inp ℂ K` (with `restrictDifferential`), for **every** valid input and every
   branch. This is also the **first concrete `AlgReal` in the repository** (§2.5): `CompleteOn(2).sound` is not
   vacuous.
4. **Theorem shapes (§4).** One predicate `AlgResult2.GermHolds z₀ Y r` read off an answer, and one theorem for any
   answer that holds in every realization (so for any `CompleteOn2` run, class C's included):
   - `integral`: the integrand's germ `g(z, Y)` is the derivative of the antiderivative germ
     `v(z, Y) + Σ_b Σ_{μ_b(ρ) = 0} Σ c(ρ)·ℓ_{b,ρ,u}` for **every** choice of local logarithms
     `ℓ_{b,ρ,u}` of the germs `u(ρ)(z, Y)` (they exist exactly where those germs are analytic and nonzero at
     `z₀`, A5a's `branch_exists_iff`);
   - `notElementary`: no elementary germ at `z₀` (ADR 0040's `IsElementaryGerm`: elementary over `ℂ(z)`, algebraic
     steps included) has derivative `g(z, Y)`.
5. **Machinery that carries over (§5):** the germ field and its calculus (A1–A4), A3/T7's elementary-germ transfer
   (`hasElemAny_of_elemOver`, `ratZ_le_of_deriv_one`, `adjoin_closed_C`, `restrictDifferential`), A5a's branch layer
   (`AnG`, `expAn`, `branch_exists_iff`), A7's embedding pattern. What does **not** carry over: A5a's `kbridge` and
   A7's `KHyps` (they read an `ExprK` expression; AlgC's input is a curve and a rational function on it, so the
   integrand layer is simpler: `g(z, Y)` is a rational expression in germs).
6. **Estimate (§7):** 1,700–2,750 lines in four stages, the concrete realization first (A8-R, the lead's addendum),
   the germ reading second (A8-G); the existence of branches on plane curves (A8-B′) the most uncertain:
   explicit for `yⁿ = T` (milestones 1–3: `Y = exp(log T / n)` where `T(z₀) ≠ 0`), by Mathlib's implicit-function
   theorem for plane curves (milestone 4, class C).
7. **Class C reuse (§6):** the reading is stated for an arbitrary answer `r : AlgResult2 inp` with
   `∀ R, r.Holds R`, so any run proved `CompleteOn2` on any scope (class C's `completeOn_MC`, as planned by ADR 0065's
   theorem shapes) gets it by a one-line corollary. Nothing in A8 reads a milestone's scope or certificate.

## 2. Survey (what exists, 2026-12-13, `origin/main` `0294063a`)

### 2.1 The algebraic side's meaning

- **ADR 0052 A (`Risch/AlgC/Spec.lean`)**, signed off 2026-11-21:
  - `AlgInput` (A-D1): a `Curve` (`f = yⁿ + Σ_{i<n} aᵢ(x) yⁱ`, monic in `y`, `aᵢ ∈ ℚ[x]`; `Curve.toPoly`), and the
    integrand `(Σ numᵢ(x) yⁱ)/den(x)`. `Valid`: `n ≥ 2`, `f` irreducible over `ℚ(x)`, `den ≠ 0`; absolute
    irreducibility is not required (decision (1)).
  - `AlgReal inp Ck L` (A-D4): `x, y : L` with `x′ = 1`, `f(x, y) = 0`, constants exactly `Ck`,
    `adjoin Ck {x, y} = ⊤`. When `f` is not absolutely irreducible, `y` is a root of one component.
  - `AlgResult.Holds` (A-D5): `integral a`: `μ` monic irreducible over `ℚ`, **for some root** `ρ` of `μ` in `Ck`
    the denominators are nonzero, every log argument is nonzero, and
    `gVal = (eval ρ v)′ + Σ cᵢ(ρ)·(eval ρ uᵢ)′/(eval ρ uᵢ)`; `notElementary`:
    `¬ HasElementaryIntegralAnyConstants L gVal`.
  - `CompleteOn S run` (A-D6): `sound` in every realization (`Ck L : Type`, `Ck` algebraically closed of
    characteristic 0), plus totality and refusal clauses.
- **ADR 0058 part B (`Risch/AlgC/M2/RB/Answer.lean`)**: `AlgAntider2` (`v` and blocks `(μ_b, [(c, u)])`),
  `AlgResult2.Holds` (A-D5′): the log part is `Σ_b Σ_{ρ ∈ rootsZ Ck μ_b} Σ c(ρ)·u(ρ)′/u(ρ)`, **summed over every
  root**, with `v` at `z = 0`; `CompleteOn2`. `toR2` and `completeOn2_of_completeOn` turn milestone 1's answers
  into A-D3′ answers.
- **Headlines on `main`:** `completeOn_M1 : CompleteOn S1b integrateM1` (`M1/RunNEMain.lean`),
  `completeOn_M2 : CompleteOn2 S2 integrateM2`, `completeOn_M3 : CompleteOn2 S3 integrateM3`,
  `completeOn_M4 : CompleteOn2 S4 integrateM4` (and the intermediate `completeOn_M10`, `completeOn_M40`,
  `completeOn_M41`).
- **Class C (ADR 0065, reserved, scoping):** plans `completeOn_MC : CompleteOn2 SC integrateMC` (ADR 0065 §5,
  line 225 at `0294063a`), with the same `AlgInput`. So class C's answers have A-D5′'s meaning.

### 2.2 The germ layer (transcendental side)

- **A1–A4 (`Risch/Analytic/Germ.lean`, `Branch.lean`, `Elementary.lean`, `Complex.lean`):** `M z₀` (meromorphic
  germs, `merSub z₀`) with `d/dz`, `mk`, `mk_eq_mk`, `constants`; `AnG` (analytic germs), `expAn`; `ExpDomain`;
  ADR 0040's `IsElementaryGerm z₀ g := ElemOver z₀ (ratZ z₀) g` (D-A1–D-A3: elementary over `ℂ(z)` in Bronstein's
  sense, algebraic, log or exp steps).
- **T7 / A3-T1 (ADR 0037, 0040; `Elementary.lean`, `Complex.lean`):** `risch_notElementary_germ_of_realization`
  (a realization in a `′`-closed `K ⊆ M z₀` and `risch_sound` give "no elementary germ antiderivative") and
  `risch_notElementary_germ` (from a differential hom `Lvl → M z₀`, `K := adjoin ℂ (range ρ)`). The pieces:
  `adjoin_closed_C`, `restrictDifferential`, `hasElemAny_of_elemOver`, `ratZ_le_of_deriv_one`, `elemOver_mono`.
- **A5a (ADR 0042, `Antideriv.lean`):** `integrateExpr`'s `integral` as germs at `z₀`: the integrand layer is
  `kbridge`'s four hypotheses on a branch choice `(L, D)` for an `ExprK` expression; the antiderivative's branch
  layer is `LogBranches`/`RootBranches`, `antiGerm`, `antiGerm_deriv`; the points where branches exist are
  `branch_exists_iff`.
- **A7 (ADR 0046):** the older algebraic routes (G0, Hyp, HypB, HypK) as germs. Their input is an `ExprK`
  expression with radicals (`exp(½ log ·)`), read through `KHyps`; their realizations are embedded in `M z₀`
  (`ι : K →ₐ[ℂ] M z₀` commuting with `′`, A7-Q1); conjugate log pairs get a pair layer (D-P `PairBranches`); D-NZ
  restricts to nondegenerate terms.
- **A5b, A6a–A6d:** trig route compositions and real-interval continuity; not needed here.

### 2.3 What A7 does and does not give AlgC

A7's germ reading is per route and per expression: `KHyps e z₀ L D` describes a branch choice for the radicals of
an `ExprK` integrand. AlgC's input is not an expression but a curve `f(x, y) = 0` and `g ∈ ℚ(x)[y]`; the branch
is one germ `Y`, and `g(z, Y)` is a rational expression in `z` and `Y`. So A7's integrand layer does not apply;
its **pattern** (a realization in `M z₀`, then the route's soundness) does, and its pair layer is not needed (AlgC's
logs are not paired).

### 2.4 Mathlib (checked with `#check` on the pinned Mathlib, 2026-12-13)

- `implicitFunctionOfBivariate`, `hasStrictFDerivAt_implicitFunctionOfBivariate`,
  `eventually_apply_implicitFunctionOfBivariate` (`Mathlib/Analysis/Calculus/ImplicitFunction/Bivariate.lean`):
  a local solution `Y` of `f(z, Y(z)) = f(z₀, y₀)` near `z₀` with a strict derivative at `z₀`, for `f₂(z₀, y₀)`
  invertible.
- `DifferentiableOn.analyticAt` (complex-differentiable on a neighbourhood ⇒ analytic),
  `ContDiffAt.analyticAt` (`ContDiffAt 𝕜 ⊤`), `AnalyticAt.analyticAt_localInverse`.
- Not found: an analytic implicit-function theorem stated as such (`contDiffAt_implicitFunction` is not a
  constant on the pinned Mathlib; `ImplicitContDiff.lean` exists and was not read further).

### 2.5 A finding: no concrete `AlgReal` exists

A search of `Risch/` and `Test/` (`x_deriv :=`, `AlgReal.mk`) finds realizations built for the older routes
(`G0/Exists.lean`, `Route/BridgeHyp.lean`, `Sqrt/Exists.lean`, …) but **none of type `AlgReal`**. So no
statement today shows that `CompleteOn(2).sound` is not vacuous (a realization of `inp` exists). A8-R's
`germReal` is one, for every valid input and every branch, with concrete instances on each milestone's inputs: A8's
first stage closes that gap (failure-site row "no realization exists", checklist item 10).

## 3. What it means for an AlgC answer to hold as germs at `z₀`

### 3.1 Branches of `y`

**D-Br (definition for sign-off).** `CurveBranch inp z₀ Y :⇔ inp.C.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ (M z₀))
(X z₀)) Y = 0`: `Y` is a meromorphic germ at `z₀` with `f(z, Y(z)) = 0`. (Same expression as `AlgReal.curve`, read
in `M z₀`.)

- **Analytic automatically.** `f` is monic in `y` with coefficients in `ℚ[x]`, so a meromorphic root has order
  `≥ 0` (a pole of order `k` would make `Yⁿ` dominate). A lemma, not a hypothesis.
- **Where branches exist.** Off the zeros of `disc_y f`, `f(z₀, ·)` has `n` simple roots and each continues to an
  analytic germ (implicit function, §2.4; explicitly `Y = ζ·exp(log T / n)` for `yⁿ = T` at `T(z₀) ≠ 0`). At a zero
  of the discriminant, an unramified root still gives a branch (a node), a ramified one does not (Puiseux): the
  control `y² = x` at `z₀ = 0` (no germ with `Y² = z`: `2·ord Y ≠ 1`).
- **Non-absolutely-irreducible `f`** (decision (1)): `Y` is a root of one component over `ℂ(x)`; D-Br and
  `germReal` need nothing more.
- **Which branch.** Every statement quantifies over all branches at `z₀`. The answer's meaning is the same for each
  (it holds in every realization), so there is no branch choice to state; a reading on an interval (continuation
  of `Y` along a path, monodromy at branch points) is a later, A6-like stage (§8).

### 3.2 The realization in the germ field

**D-GR (definition for sign-off).** For `Y` with `CurveBranch inp z₀ Y`:
- `K := IntermediateField.adjoin ℂ {X z₀, Y}` (`ℂ(z, Y)` inside `M z₀`);
- `K` is `′`-closed: `X′ = 1`; `Y′ = −f_x(z, Y)/f_y(z, Y)` (differentiate `f(z, Y) = 0` in `M z₀`), with
  `f_y(z, Y) ≠ 0` because `f` is irreducible over `ℚ(x)` (`inp.Valid`), so squarefree over `ℂ(x)`, so a Bézout
  identity `a f + b f_y = 1` over `ℚ(x)` evaluated at `Y` forbids a common zero (nonzero polynomials in `z` are
  nonzero germs);
- `germReal inp z₀ Y hv hY : AlgReal inp ℂ K` with `restrictDifferential K hK`: `x = X`, `y = Y`; `x_deriv`;
  `curve` (D-Br); `const` (`const_deriv`); `constants` (a constant of `K` is a constant of `M z₀`, so in `ℂ`;
  `constants`); `gen` (as in `risch_notElementary_germ`: the adjoin of the preimages is `⊤`).

So `AlgReal`'s `Ck = ℂ` and `L = K ⊆ M z₀`, and `R.gVal` is the germ `g(z, Y) = (Σ numᵢ(z) Yⁱ)/den(z)`;
`R.eval ρ e` is the germ `e(ρ)(z, Y)`. Nothing is chosen but `Y`.

### 3.3 The integrand's germ as a function

Where `den(z₀) ≠ 0` and `Y` is analytic (always), `g(z, Y)` is the germ of the analytic function
`z ↦ (Σ numᵢ(z) Y(z)ⁱ)/den(z)`; at a zero of `den` it is meromorphic. The `integral` theorem is about germs; its
function-level corollary (A5a's pattern: `mk` and `eq_of_punctured`) holds where everything is analytic.

## 4. Theorem shapes (statement shapes, not compiled)

**D-GH (definition for sign-off).** For `r : AlgResult2 inp`, a branch `Y` at `z₀`:
- `.integral a`: for every log-branch family `ℓ` with `expAn (ℓ b ρ cu) = (eval ρ cu.2)(z, Y)` and
  `ℓ b ρ cu ∈ AnG z₀` for every block `b`, root `ρ ∈ rootsZ ℂ μ_b` and term `cu` (D-LB, A5a's `LogBranches` for
  AlgC), the germ `algAntiGerm a ℓ := (eval 0 a.v)(z, Y) + Σ_b Σ_ρ Σ_{cu} c(ρ)·ℓ b ρ cu` satisfies
  `(algAntiGerm a ℓ)′ = g(z, Y)`;
- `.notElementary`: `¬ ∃ G : M z₀, IsElementaryGerm z₀ G ∧ G′ = g(z, Y)`;
- `.refused _`: `True`.

**A8-G (the germ reading).** For any valid `inp`, any `r : AlgResult2 inp` with
`∀ (Ck L : Type) … (R : AlgReal inp Ck L), r.Holds R` (what `CompleteOn2.sound` gives), any `z₀` and any branch
`Y`: `r.GermHolds z₀ Y`. Proof: instantiate at `germReal`; for `integral`, `antiGerm_deriv`'s computation
(`expAn ℓ = u ⇒ ℓ′ = u′/u`) term by term; for `notElementary`, T7's proof (`hasElemAny_of_elemOver`,
`elemOver_mono`, `ratZ_le_of_deriv_one`: `ℂ(z) ≤ K`).

**A8-G1 (milestone 1, A-D5).** The same for `AlgResult.Holds` through `toR2` (an `integral` there has one block,
summed over every root of `μ`: A-D5's `∃ ρ` becomes, through `toR2_holds` with `μ = z`, the one root `0`; for a
general `μ` the `∃ ρ` reading is a separate corollary with `ρ` existential).

**A8-B (branch existence).** For every valid `inp` and every `z₀` off the zeros of `disc_y f` (and `n` distinct
germs there); for `yⁿ = T` at `T(z₀) ≠ 0` explicitly. **A8-B⁻ (control).** No branch of `y² = x` at `0`.

**A8-M (corollaries).** `completeOn_M1`, `_M2`, `_M3`, `_M4` ⇒ the run's answer `GermHolds` at every branch; each a
line. Class C later: `completeOn_MC` ⇒ the same (§6).

**A8-NV (non-vacuity).** For each milestone, one input with an `integral` and one with a `notElementary` answer
(pinned by the milestones' existing `#guard`s), a point `z₀` and an explicit branch, with every hypothesis met;
the `integral` case with log branches that exist.

**What A8 does not state:** real points and intervals (an A6b/A6c analogue for algebraic answers: real branches,
continuation, crossing branch points), the definite integral, and the excluded set's discreteness (§8).

## 5. Machinery: what carries over, what is new

| piece | source | reuse |
|---|---|---|
| germ field `M z₀`, `mk`, `constants`, `AnG`, `expAn` | A1–A4 | as is |
| `ElemOver`, `ratZ`, `IsElementaryGerm`, `hasElemAny_of_elemOver`, `elemOver_mono`, `ratZ_le_of_deriv_one`, `adjoin_closed_C`, `restrictDifferential` | ADR 0037 T7, ADR 0040 | as is (A8-G's `notElementary` half is T7's proof with `germReal` for the tower realization) |
| `antiGerm_deriv`'s term computation, `branch_exists_iff` | A5a | the computation re-done for AlgC's indexing (blocks × roots × terms); `branch_exists_iff` as is |
| realizations embedded in `M z₀` | A7 | the pattern; AlgC needs no embedding map (`K ⊆ M z₀` directly) |
| `kbridge`, `KHyps`, `PairBranches`, D-NZ | A5a, A7 | **not needed** (no `ExprK` integrand; no paired logs) |
| `toR2_holds`, `completeOn2_of_completeOn` | ADR 0058 B | milestone 1's answers |
| implicit function (bivariate), `DifferentiableOn.analyticAt` | Mathlib | A8-B for plane curves |
| **new** | A8 | D-Br, D-GR (`germReal`, `Y′`, `f_y(Y) ≠ 0`), D-LB/D-GH, A8-G, A8-B, controls |

## 6. Designed for class C

- A8-G takes **an answer and its soundness**, not a run: any `CompleteOn2 S run` gives `∀ R, (run inp).Holds R`.
  ADR 0065 plans `completeOn_MC : CompleteOn2 SC integrateMC` on the same `AlgInput` and `AlgResult2`, so class C's
  germ reading is `A8-G` applied to `completeOn_MC.sound`: one line, no change to A8.
- D-Br and `germReal` read only `inp.C.toPoly` and `inp.Valid`, not G5's or class P's shape, so singular curves are
  covered as they are: at a singular point of the plane curve the branches that exist are the unramified ones
  (D-Br), and `f_y(Y) ≠ 0` as a germ still holds (squarefreeness over `ℂ(x)`, not smoothness).
- A8-B's existence off the discriminant uses only `f` monic and squarefree; it does not need smoothness or a
  normalization. If class C changes the input type (a non-monic `F`, ADR 0065's front end), D-Br needs the leading
  coefficient's zeros excluded (poles of `Y`): a small amendment, recorded here.

## 7. Staged plan and estimate (after the survey)

**First the realization (the lead's addendum), then the reading.**

| stage | content | lines |
|---|---|---|
| **A8-R (first)** | **One concrete `AlgReal`, the non-vacuity instance for milestones 1–4's soundness.** D-Br; `CurveBranch` ⇒ analytic; the derivative of `f(z, Y) = 0` in `M z₀` (polynomial chain rule for `eval₂` in a differential field: check for an existing lemma first); `f_y(Y) ≠ 0` from `Valid` (squarefree over `ℂ(x)`, Bézout); `K = ℂ(z, Y)` `′`-closed; D-GR `germReal inp z₀ Y : AlgReal inp ℂ K`. **Instances:** for one valid in-scope input of each milestone (taken from the inputs its statement check already `#guard`s), an explicit point and branch (`Y = exp(log T / n)` at `T(z₀) ≠ 0` for `yⁿ = T`, milestones 1–3; for milestone 4 a class-P input of the shape `yⁿ = T(x)` if `S4` accepts one, by `#guard`, else an explicit branch by the implicit function at one point), giving `Nonempty (AlgReal inp ℂ K)` and so the first instance of each `completeOn_M*.sound` (A8-NV-R). Sanity tests: `y² = x³ + 1` at `0`; the control `y² = x` at `0` (no branch). | 500–800 |
| **A8-G (second)** | D-LB, D-GH, A8-G (both halves: `integral` by the log-branch computation, `notElementary` by T7's proof), A8-G1 (milestone 1 via `toR2`), A8-M corollaries; path tests: `GermHolds` of the run's answer at the instances' branches, from `completeOn_M*` alone | 350–550 |
| **A8-B** | A8-B for `yⁿ = T` (all `n` branches at `T(z₀) ≠ 0`, roots of unity) and the control A8-B⁻ | 200–350 |
| **A8-B′** | A8-B for plane curves off the discriminant (Mathlib's bivariate implicit function, then analyticity from complex differentiability on a neighbourhood) | 250–450 (the most uncertain: if the strict derivative at one point does not give differentiability nearby cheaply, the local-uniqueness argument adds 100–200) |
| tests, statement check, script | controls, statement check for each stage (the answer's kind on a test input pinned by the existing `#guard`s, recorded as a stand-in only where a test needs the kind) | 400–600 |
| **total** | | **1,700–2,750** |

Order: A8-R (gated on its own: it is the non-vacuity instance, useful to the publication independently of the
reading) → A8-G → A8-B → A8-B′. Stop trigger proposed: past ~3,500 lines, stop and report.

## 8. Not covered, and possible later stages

- **Real points and intervals for AlgC answers** (an A6b/A6c analogue): real branches of `y` on an interval,
  continuation, crossing points where a log argument vanishes, and branch points on the real axis.
- **Excluded sets' discreteness** (zeros of `den`, of log arguments, discriminant zeros): A6-like; not needed for
  the pointwise reading.
- **Algebraic answers through the older routes** (A7's G0X, G0F, Sub, G0K, Sq) are not AlgC and stay with A7's
  later parts.

## 9. Decisions for the lead

1. **The definitions D-Br, D-GR, D-LB, D-GH** (§3–§4), for sign-off at the stage draft.
2. **One reading for both answer types**: A8-G on `AlgResult2` (milestones 2–4, class C), milestone 1 through `toR2`
   (recommended), or separate statements per milestone.
3. **Branch existence in general** (A8-B, A8-B′), or only on the instances of A8-R (saves A8-B′, about 250–450 lines;
   the non-vacuity of milestones 1–4's soundness needs only A8-R's instances).
4. **Order and gating**: A8-R gated on its own (the lead's addendum), then A8-G, then A8-B, then A8-B′ (recommended).

## 10. Pre-sign-off checklist (scoping level)

1. **Rule 9c.** No new inputs: the answer is the run's (`r = run inp` in the corollaries); `z₀`, `Y`, `ℓ` are
   quantified (`∀`); `germReal` is computed from `inp` and `Y`. Nothing is supplied.
2. **Degenerate settings** (to be machine-checked at the draft): a ramified point (no branch, A8-B⁻); `den(z₀) = 0`
   (the integrand's germ meromorphic, the identity still holds as germs); a log argument vanishing at `z₀` (no log
   branch: `GermHolds` vacuous there, as A5a); `f` not absolutely irreducible (a branch of one component);
   `notElementary` with `g = 0`-like degenerate inputs (refused or `integral`, never `notElementary`).
3. **Honest-input controls:** the path tests on the milestones' `#guard`ed inputs.
4. **No unstated signatures:** every stage has a stated lemma (§4).
5. **Path coverage:** every `AlgResult2` answer kind is covered by A8-G; `refused` holds trivially.
6. **Stand-ins:** the answer's kind on a test input pinned by `#guard` (kernel runs of the integrators are not
   attempted; ADR 0046 measured over 12 GB for G0's run).
7.–14. At the stage draft (failure-site table, mutation table, statement check in `ci.yml`).

## 11. Commands run (2026-12-13)

From `~/scratch/wt-a6d1a-build` (`origin/main` `0294063a` plus A6d-1a's branch, no `Risch/AlgC` change):
`grep`s of `Risch/AlgC/Spec.lean`, `Risch/AlgC/M2/RB/Answer.lean`, `Risch/Analytic/{Elementary,Antideriv,Branch,
Germ,Complex}.lean`, `notes/decisions/{0040,0042,0046,0065}*.md`, `Test/` (`#guard … integrateM*`, `x_deriv :=`);
`lake env lean` on a scratch file with `#check` of the Mathlib names in §2.4 (all found but
`contDiffAt_implicitFunction`, reported as not found).

## 12. The README line for the publication (the lead's addendum)

Proposed text (one line, for the README's statement of what is proved):

> The algebraic integrator's realization-based claims (milestones 1–4: every answer holds in every realization of
> the curve, `CompleteOn`/`CompleteOn2`) are proved; their non-vacuity (a concrete realization, `ℂ(z, Y)` with `Y`
> a branch of `y`) is pending ADR 0067.

No publication session was running on 2026-12-13 (`ListAgents`: one peer, the integrator-architecture session), so
the line is recorded here for it.

## 13. The lead's decisions (2026-12-13)

**Verbatim:**

```
ADR 0067 decisions: (1) definitions signed off at each stage draft;
(2) one reading on AlgResult2, milestone 1 via toR2; (3) A8-B yes,
A8-B′ deferred until after class C's C2 (branch producers there); the
plane-curve reading takes branch existence as a hypothesis meanwhile;
(4) order A8-R (gated alone), A8-G, A8-B. Stop rule ~2,800. Add the
README line to notes/pre-release-plan.md. Proceed with A8-R's draft
once the 0067 reservation is on main.
```

**Recorded:**
- (1) D-Br, D-GR, D-LB, D-GH (and any new definition) are signed off at the draft of the stage that introduces them.
- (2) A8-G is stated on `AlgResult2`; milestone 1's answers reach it through `toR2`.
- (3) A8-B (branches of `yⁿ = T`) is in A8; **A8-B′ is deferred** until after ADR 0065's C2 (its branch
  producers). Until then the plane-curve reading takes the existence of a branch as a hypothesis (as A8-G does for
  every curve: it quantifies over branches). Milestone 4's A8-R instance uses an input of the shape `yⁿ = T(x)` if
  `S4` accepts one, otherwise the instance's branch is the one hypothesis left open, recorded.
- (4) Order: A8-R (gated alone), A8-G, A8-B. **Stop rule: about 2,800 lines** (A8 in total, replacing §7's proposed
  3,500); without A8-B′ the estimate is 1,450–2,300.
- The README line is in `notes/pre-release-plan.md` §3 (P8's pending items).
- A8-R's draft starts once the 0067 row is on `main`.

## 14. Stage A8-R: the Lean draft (v1, 2026-12-14), for sign-off

Draft `~/scratch/adr67/DraftA8R.lean` (namespace `Risch.Analytic.A8`), tests `~/scratch/adr67/TestsA8R.lean`
(compiled appended). Copies, with the mutation spec and outputs, are in `notes/research/analytic-model/adr67/a8r/`.
Draft 303 lines, tests 95.

### 14.1 What the draft states

**Definitions for sign-off (decision 1: at this stage's draft):**
- **D-Br** `curveEval z₀ C Y := C.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀)) Y` (the expression of
  `AlgReal.curve`, read in `M z₀`) and `CurveBranch z₀ inp Y :⇔ curveEval z₀ inp.C Y = 0`.
- **D-GR** `branchField z₀ Y := adjoin ℂ (range ![X z₀, Y])` (`ℂ(z, Y)` in `M z₀`); `branchDiff` (the restricted
  derivation, `restrictDifferential`); and `germReal z₀ inp Y hY : AlgReal inp ℂ (branchField z₀ Y)` with
  `x = z`, `y = Y`.

**Statements:**
- `deriv_branch_mem`, `branch_closed`: for a branch, `Y′ ∈ ℂ(z, Y)` and `ℂ(z, Y)` is closed under `′`. Proof:
  `Y` is integral over `ratZ = ℂ(z)` (the curve is monic: `curveZ`, `curveZ_monic`, `aeval_curveZ`,
  `isIntegral_branch`); its minimal polynomial is separable (characteristic 0); Mathlib's
  `Differential.deriv_aeval_eq` and `Separable.aeval_derivative_ne_zero` give `Y′ = −m^∂(Y)/m′(Y)` with both terms
  in `ℂ(z, Y)` (`ratZ_closed`). **No validity hypothesis**: `inp.Valid` (irreducibility over `ℚ(x)`) is not used;
  for a reducible `f`, `Y` is a root of one factor and the construction is unchanged (the scoping's §3.2 planned a
  Bézout argument from `Valid`; the minimal polynomial makes it unnecessary).
- `germReal`: the seven fields of `AlgReal` (`x_deriv` from `X_deriv`; `curve` from D-Br through `eval₂_coe`;
  `const`, `constants` from the germ field's `const_deriv` and `constants`, as T7; `gen` by
  `adjoin_range_eq_top`, as T7); `germReal_constants`, `germReal_gen` restate the last two fields as theorems
  (for the failure-site table).
- **A8-NV-R** `realization_exists`: for any input on `C3` (`y² = x³ + 1`): `∃ L` (a field of germs) with
  `Nonempty (AlgReal inp ℂ L)`. The branch is `Y3 = exp(½ log(1 + z³))` at `0` (`y3_analytic`, `Y3_branch`).
- **A8-NV-M1..M4** `sound_M1`, `sound_M2`, `sound_M3`, `sound_M4`: `completeOn_M1.sound`, …, `completeOn_M4.sound`
  applied to `germReal 0 inp Y3 _`, for any input on `C3`: each milestone's soundness has a concrete instance.
- **A8-B⁻** `no_branch_sq`: `y² = x` has no branch at `0` (orders: `2·ord Y ≠ 1`; `exists_mk`).

**The inputs:** `inpN = ∫ dx/y` and `inpI = (y)′ = 3x²y/(2(x³ + 1))` on `C3`, the inputs milestone 1's
statement check already `#guard`s (`Test/Adr54Statements.lean`, R2). In the tests: `#guard superM1 C3`,
`(basePt C3).isSome`, `kumIn C3` (so `C3` is in the curve classes of `S1b`, `S2`, `S3` and hence `S4 ⊇ S3`), and
milestone 1's answers (`notElementary` on `inpN`, `integral` on `inpI`).

### 14.2 Tests (`TestsA8R.lean`)

- `zero_not_branch` (D-Br is not vacuous: `0` is not a branch), `neg_Y3_branch` (both square roots are branches:
  D-Br is a set, not one germ), `germReal_xy` (`x = z`, `y = Y3`), `Y3_not_const` (`Y3′ ≠ 0`: the realization's
  field is not `ℂ`; by differentiating `Y3² = 1 + z³` twice).
- `inpN_not_elementary`: with milestone 1's `notElementary` on `inpN` as hypothesis (pinned by the `#guard`; a
  recorded stand-in, as A7's), `sound_M1` says that `1/Y3` has no elementary integral over `ℂ(z, Y3)`: the
  instance has content.

### 14.3 Pre-sign-off checklist

1. **Rule 9c.** No witness is supplied by a producer: `germReal` is computed from `inp` and the branch `Y`, which
   is quantified; the instances use explicit germs.
2. **Degenerate settings:** a ramified point ✓ (`no_branch_sq`); a non-branch germ ✓ (`zero_not_branch`); several
   branches ✓ (`neg_Y3_branch`); a reducible `f` (no hypothesis needed, by construction; not separately tested);
   `den = 0` does not arise (the realization does not read the integrand).
3. **Honest-input controls:** `Y3_branch` on the milestones' own inputs.
4. **No unstated signatures:** every lemma is in the draft.
5. **Path coverage:** A8-R gives a realization for every input with a branch at some point; the instances cover all
   four milestones' `sound` on one curve.
6. **Stand-ins:** milestone 1's answer kind on `inpN` (`inpN_not_elementary`'s hypothesis), pinned by `#guard`.
   The four `sound_M*` instances need no stand-in (they hold for whatever the run answers).
7. **Failure-site table** (§14.4).
8. **Mutation table** (§14.5).
9. **Corpus reach:** not applicable (no run changes).
10. **Non-vacuity:** this stage *is* the non-vacuity of milestones 1–4's soundness (`realization_exists`,
    `sound_M1`–`sound_M4`).
11. **Routing:** none.
12. **Negative controls non-vacuous:** `zero_not_branch` and `no_branch_sq` are refuted claims on the same curve
    family that the honest instance satisfies.
13. Not applicable.
14. **Statement check:** at the build (A8-R-b), `Test/Adr67Statements.lean` and its script, with the
    `fullsuite.sh` and `ci.yml` statement step in the same merge.

### 14.4 Failure-site table

| failure site | excluded by |
|---|---|
| no realization of the curve exists (item 10) | `germReal`, `realization_exists`, `sound_M1`, `sound_M2`, `sound_M3`, `sound_M4` |
| the curve relation fails in the realization | `germReal`, `eval₂_coe`, `Y3_branch` |
| the field is not closed under the derivation | `deriv_branch_mem`, `branch_closed`, `ratZ_closed` |
| the field has constants beyond `ℂ` | `germReal_constants` |
| the field is not generated by `x` and `y` | `germReal_gen` |
| the branch definition is vacuous (every germ a branch) | `zero_not_branch` |
| the branch definition allows only one root | `neg_Y3_branch` |
| the realization is degenerate (`y` constant) | `Y3_not_const` |
| branches are claimed at a ramified point | `no_branch_sq` |
| the soundness instance has no content | `inpN_not_elementary` |

`python3 scripts/check_failure_sites.py notes/decisions/0067-analytic-a8-algebraic-germs.md --section "14.4 Failure-site table" --draft ~/scratch/adr67/AllA8R.lean`
(`AllA8R.lean` = draft + tests), exit 0:

```
failure-site check passed (10 rows, draft /home/claude/scratch/adr67/AllA8R.lean)
```

### 14.5 Compile, axioms, mutation

From `~/scratch/wt-a6d1a-build` (`main` with A6d-1a; `Risch/AlgC` unchanged since `0294063a`), under
`systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0`, `-DautoImplicit=false`: draft + tests
(`AllA8R.lean`) exit 0, no error or warning, 11 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`,
`4.01 s 4900104 KB` (`compile-r1.out`).

Mutation: spec `mutants-a8r.json` (8 `prop_mutants`: five definition mutants, three statement or data mutants).
Command (from `~/scratch/adr67`):
`nice -n 19 python3 ~/scratch/wt-a6d1a-build/scripts/mutate_common.py mutants-a8r.json --root ~/scratch/wt-a6d1a-build --strict-listings`.
Output (`mut-r1.out`), exit 0:

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (4.1 s, peak 5591 MB)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (4.0 s, peak 5584 MB)
D1 CurveBranch is True: 0 #guard failures, 7 other errors -> caught (proofs on)
D2 CurveBranch with ≠ 0: 0 #guard failures, 6 other errors -> caught (proofs on)
D3 curveEval reads x as 0: 0 #guard failures, 4 other errors -> caught (proofs on)
D4 branchField without Y: 0 #guard failures, 27 other errors -> caught (proofs on)
D5 germReal with x and y swapped: 0 #guard failures, 4 other errors -> caught (proofs on)
N1 no_branch_sq at z₀ = 1 (a branch exists there): 0 #guard failures, 5 other errors -> caught (proofs on)
Y1 Y3 a cube root (not a branch of y² = x³ + 1): 0 #guard failures, 2 other errors -> caught (proofs on)
C1 C3 is y² = x³ + 2: 1 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
48.29 s 5210592 KB
exit 0
```

Classified (proofs-on caveat):
- **D1, D2** by meaning: `zero_not_branch` is false under both (with `True`, `¬ True`; with `≠ 0`, it would say
  `1 + z³ = 0`).
- **D3** by meaning, argued: with `x ↦ 0` the relation is `Y² = 1`, which `Y3` does not satisfy.
- **D4, D5** by proof shape (`Y ∉ ℂ(z)` is not shown in Lean; `x′ = 1` fails for `x = Y3`, argued from
  `Y3_not_const`'s computation).
- **N1** by proof shape; the mutated statement is false (`√z` is a branch of `y² = x` at `1`), argued.
- **Y1** by proof shape; the cube root `exp(log(1 + z³)/3)` does not square to `1 + z³`, argued.
- **C1** caught by a `#guard` (`basePt C3` is `none` for `y² = x³ + 2`) and by `Y3_branch`.

### 14.6 Actuals and estimate

A8-R draft + tests: 398 lines (estimate §7: 500–800, including the statement check, not yet written: about
250–350 at the build). A8 projected: A8-R ≈ 650–750 at the build, A8-G 350–550, A8-B 200–350, tests and checks
for A8-G and A8-B 300–450: **≈ 1,500–2,100**, under the stop rule (about 2,800).

**Stopped for the lead's sign-off of A8-R (D-Br, D-GR and the statements above).** (A8-G drafted after this, §15.)

## 15. Stage A8-G: the Lean draft (v1, 2026-12-14), drafted ahead for the lead's convenience

The lead's overnight brief allowed drafting A8-G "the same way if time allows". A8-G depends on A8-R's
definitions; it is for sign-off **after** A8-R. Section `~/scratch/adr67/SecA8G.lean`, compiled as
`DraftA8G.lean` (A8-R's draft, with `import Risch.Analytic.Antideriv` added, followed by the section); tests
`TestsA8G.lean`, compiled after `TestsA8R.lean`. Copies in `notes/research/analytic-model/adr67/a8g/`. Section 108
lines, tests 79.

### 15.1 What the draft states

**Definitions for sign-off (decision 1):**
- `germOf hY ρ e := ((germReal z₀ inp Y hY).eval ρ e : M z₀)` (an answer's element at a root `ρ`, as a germ) and
  `gGerm hY := ((germReal z₀ inp Y hY).gVal : M z₀)` (the integrand's germ `g(z, Y)`). Abbreviations through the
  realization: they add no meaning.
- **D-LB** `AlgLogBranches hY a ℓ`: for every block `b`, root `ρ ∈ rootsZ ℂ μ_b` and term `(c, u) ∈ b`,
  `ℓ b ρ (c, u) ∈ AnG z₀` and `expAn z₀ (ℓ b ρ (c, u)) = u(ρ)(z, Y)` (A5a's `LogBranches`, indexed as A-D5′).
- `algAntiGerm hY a ℓ := v(0)(z, Y) + Σ_b Σ_{ρ ∈ rootsZ ℂ μ_b} Σ_{(c, u) ∈ b} c(ρ)·ℓ b ρ (c, u)`.
- **D-GH** `GermHolds hY r`: `integral a`: `∀ ℓ, AlgLogBranches hY a ℓ → (algAntiGerm hY a ℓ)′ = gGerm hY`;
  `notElementary`: `¬ ∃ G, IsElementaryGerm z₀ G ∧ G′ = gGerm hY`; `refused`: `True`.

**Statements:**
- **A8-G** `germ_holds`: for any `r : AlgResult2 inp` with `∀ Ck L R, r.Holds R` (exactly `CompleteOn2.sound`'s
  conclusion at `inp`), any `z₀` and any branch `Y`: `GermHolds hY r`. Proof: `Holds` at `germReal`; for
  `notElementary`, T7's argument (`hasElemAny_of_elemOver`, `elemOver_mono`, `ratZ_le_branch`); for `integral`,
  the identity pushed through the inclusion `ℂ(z, Y) → M z₀` (a ring hom commuting with `′`) and
  `logDeriv_expAn` term by term.
- `integrateM1_mu`: milestone 1's `integral` answers have `μ = z` (from `solveRest_mu`, `resBranch_mu`: a new
  lemma about the run, five lines).
- **A8-M** `germ_M1` (through `toR2` and `toR2_holds`, decision 2), `germ_M2`, `germ_M3`, `germ_M4`: each
  milestone's answer `GermHolds` at every branch. Class C: `germ_holds` applied to `completeOn_MC.sound`, one line
  (§6).

### 15.2 Tests (`TestsA8G.lean`)

- `gGerm_inpN`: on `∫ dx/y` the integrand's germ is `Y3/(1 + z³)` (that is `1/Y3`), computed from `inp`;
  `gGerm_inpN_ne`.
- `wrong_answer_fails` (control): the wrong answer `∫ dx/y = 0` does **not** `GermHolds`: the predicate has teeth.
- `path_M1_notElementary`: with milestone 1's `notElementary` on `inpN` (pinned by `#guard`; stand-in), no
  elementary germ at `0` is an antiderivative of `Y3/(1 + z³) = 1/√(1 + z³)`.
- `path_M1_integral`: with milestone 1's `integral` on `inpI` (pinned by `#guard`; stand-in), the antiderivative
  germ's derivative is the integrand's germ for every choice of local logarithms.
- `path_M234`: `GermHolds` of milestones 2–4's answers on `inpN`, whatever they are (no stand-in).

### 15.3 Failure-site table

| failure site | excluded by |
|---|---|
| no realization exists for the reading | `germ_holds`, `realization_exists` |
| the integrand's germ is not the input's integrand | `gGerm_inpN` |
| the reading is vacuous (every answer holds) | `wrong_answer_fails` |
| `notElementary` is read over all germs (false at analytic points) | `germ_holds`, `path_M1_notElementary` |
| the log branches are not tied to the answer's log arguments | `germ_holds` |
| the conjugate roots of a block are miscounted | `germ_holds` |
| milestone 1's answers do not reach the `AlgResult2` reading | `integrateM1_mu`, `germ_M1` |
| milestones 2–4 are not covered | `germ_M2`, `germ_M3`, `germ_M4`, `path_M234` |
| an `integral` answer's reading has no instance | `path_M1_integral` |

`python3 scripts/check_failure_sites.py notes/decisions/0067-analytic-a8-algebraic-germs.md --section "15.3 Failure-site table" --draft ~/scratch/adr67/AllA8G.lean`
(`AllA8G.lean` = `DraftA8G.lean` + both test files), exit 0:

```
failure-site check passed (9 rows, draft /home/claude/scratch/adr67/AllA8G.lean)
```

### 15.4 Compile, axioms, mutation

Same setting as §14.5: `DraftA8G.lean` + `TestsA8R.lean` + `TestsA8G.lean` (`AllA8G.lean`) exit 0, no error or
warning, 19 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`, `5.10 s 4952020 KB`
(`compile-g1.out`).

Mutation: spec `mutants-a8g.json` (7 `prop_mutants` on D-LB, D-GH and `algAntiGerm`), tests `TestsA8R.lean`,
`TestsA8G.lean`; same command as §14.5 with the spec's name. Output (`mut-g1.out`), exit 0:

```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (5.1 s, peak 5627 MB)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (5.1 s, peak 5626 MB)
G1 GermHolds integral for every ℓ (no branch hypothesis): 0 #guard failures, 4 other errors -> caught (proofs on)
G2 GermHolds notElementary over all germs (not elementary ones): 0 #guard failures, 2 other errors -> caught (proofs on)
G3 algAntiGerm reads v at z = 1: 0 #guard failures, 2 other errors -> caught (proofs on)
G4 algAntiGerm without the coefficients c(ρ): 0 #guard failures, 1 other errors -> caught (proofs on)
G5 AlgLogBranches without analyticity: 0 #guard failures, 1 other errors -> caught (proofs on)
G6 GermHolds refused is False: 0 #guard failures, 1 other errors -> caught (proofs on)
G7 algAntiGerm sums over the roots of z only (one root, not all of μ_b's): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 7 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
44.55 s 4949860 KB
exit 0
```

Classified (proofs-on caveat):
- **G1** by meaning, argued: with no branch hypothesis the claim fails for `ℓ = 0` whenever there is a log term.
- **G2** by meaning: the integrand's germ is analytic at `0`, so it has a germ antiderivative (ADR 0040's
  `exists_primitive_germ`, control C1); `path_M1_notElementary` would be false (argued: the test cites
  `germ_M1`, whose proof breaks first).
- **G3, G4, G7** by proof shape; each changes the antiderivative's value (`v` at `z = 1`, the coefficients
  dropped, one root instead of all), argued false on answers with `z` in `v`, a coefficient `≠ 1`, or `deg μ_b > 1`.
- **G5** by proof shape (`logDeriv_expAn` needs analyticity), argued.
- **G6** by proof shape; `refused` answers claim nothing (A-D5′), so `False` would contradict `CompleteOn2`'s
  refusals.

### 15.5 Actuals

A8-G section + tests: 187 lines (estimate §7: 350–550 with checks). A8 so far: A8-R 398 + A8-G 187 = 585 lines of
draft and tests; with the statement checks at the build (about 400–600 for both) and A8-B (200–350), A8 projects to
**≈ 1,200–1,550**, under the stop rule (about 2,800).

**Stopped:** A8-R for sign-off (§14); A8-G drafted for sign-off after A8-R (§15). No library change.

## 16. Sign-off and the A8-R build (2026-12-14)

**Lead, 2026-12-14:** "A8-R signed off (CurveBranch, germReal); A8-G signed off (AlgLogBranches, GermHolds). Port
into the library with statement checks; gate A8-R on its own, then A8-G, then A8-B (superelliptic branch
existence). Stop rule ~2,800 as agreed. Tell the publication session once A8-R is on main so the README's
non-vacuity line can say it's done."

### 16.1 What was built (branch `adr67-a8r-build`)

| File | Lines | Content |
|---|---|---|
| `Risch/Analytic/BranchReal.lean` | 310 | the draft as signed off; header rewritten, "(for sign-off)" dropped from two docstrings; no statement or body changed |
| `Test/Adr67.lean` | 105 | the draft's tests (`TestsA8R.lean`) with an `import` and a header |
| `Test/Adr67Statements.lean` | 178 | body pins: `curveEval`, `CurveBranch`, `branchField`, `branchDiff`, `germReal`'s `x` and `y` (its other fields are propositions), `C3`, `inpN`, `inpI`, `Y3`, `Csq`; 15 statement copies with `type_of%` `rfl` and `#same_binders` |
| `scripts/test_adr67_statements.py` | 205 | 2 positive and 19 negative controls; the path check (10 statements and `#guard`s of `Test/Adr67.lean`) with 3 negative controls |
| `scripts/fullsuite.sh`, `.github/workflows/ci.yml` | +1, +4 | the check's step, in both in the same merge (rule 14 of the checklist); established pattern, logic unchanged (reported, not for sign-off) |
| `Risch.lean` | +1 | the import |
| `notes/lemma-map.md` | +3 rows | RISCH-0067-1..3 |

The 19 negative controls: 9 body pins changed to a different, type-correct value (`x` read as `0`, `≠ 0`, `ℂ(z)` for
`ℂ(z, Y)`, the zero derivation, `x` read as `Y`, `y` read as `−Y`, `C3` as `y² = 1 − x³`, `inpN`'s numerator `2`,
a cube root for `Y3`); 9 statements made false or different (`IsIntegral ℂ Y3`: `Y3` is transcendental over `ℂ`;
`Y3′ ∈ ℂ(z)`; constants without `w′ = 0`; `ℂ(z, Y)` generated by `x` alone; `curveEval_C3` with `1 − z³`;
`Y3_branch` on every curve, false by `no_branch_sq`; `sound_M1` reading `inpN`'s answer on every input of `C3`,
false on `inpI`; `sound_M4` stated for milestone 1's run; `no_branch_sq` on `C3`, false by `Y3_branch`); 1 binder
kind (`realization_exists` with `{inp}`: same type, caught by `#same_binders`). One control was corrected before the
first run: `Y3_branch`'s perturbation first replaced the proof's `hC` by `sorry`, which would have let the false
statement compile; it now keeps the repository proof, which fails.

### 16.2 Checks run

| Check | Command | Result |
|---|---|---|
| build | `scripts/heavy_run.sh lake build Risch.Analytic.BranchReal` | exit 0, 5,615 jobs; no warning in the module |
| tests | `heavy_run.sh --light lake env lean -DautoImplicit=false Test/Adr67.lean` | exit 0, no output but 11 axiom lines, all `[propext, Classical.choice, Quot.sound]`; 3.1 s, 5.0 GB |
| statement file | the same on `Test/Adr67Statements.lean` | exit 0, no output; 2.9 s, 5.0 GB |
| statement check | `heavy_run.sh --light python3 scripts/test_adr67_statements.py` | exit 0: "Adr67Statements negative control passed (2 positive, 19 negative controls; path-test statement check passed (10 statements and #guards), 3 negative controls)", 63 s |
| mutation at the build | `heavy_run.sh --light python3 scripts/mutate_common.py ~/scratch/adr67/mutants-a8r-build.json --root .` (§14.5's spec, draft = `Risch/Analytic/BranchReal.lean`, tests = `Test/Adr67.lean`) | exit 0; BASE clean (proofs on, 5.5 s); proofs-on summary: **8 caught**, 0 survivors |
| imports | `python3 scripts/check_imports.py` | passed (2113 files) |
| lemma map | `python3 scripts/check_lemma_map.py --text-only` | passed after adding `X_mem_branch`, `Y_mem_branch` to RISCH-0067-1 (check 3b found them unnamed) |
| pre-flight | `scripts/ci_local/preflight.sh` | exit 0 |
| Mathlib names in the rows | `#check` of `Differential.deriv_aeval_eq`, `Polynomial.Separable.aeval_derivative_ne_zero`, `minpoly.irreducible`, `meromorphicOrderAt_pow`, `meromorphicOrderAt_eq_int_iff` | all exist |

The full (audit) lemma-map check runs in the gate: locally only this module was built, so `Test/Axioms.lean` read a
stale root `Risch.olean`.

Stand-in (checklist item 6, unchanged from §14): `inpN_not_elementary` takes milestone 1's answer on `inpN` as a
hypothesis, pinned by `#guard`; no completeness is claimed from it.

### 16.3 Actuals

A8-R at the build: 798 lines (library 310, tests 105, statement check 178 + 205), against §14.6's 650–750. A8
projected: 798 + A8-G (section 108, tests 79, statement check ≈ 250–300) + A8-B (200–350, with tests and checks
≈ 400–550) ≈ **1,650–1,850**, under the stop rule (about 2,800).

## 17. Stage A8-B: the Lean draft (v1, 2026-12-14), for sign-off

Draft `~/scratch/adr67/a8b/DraftA8B.lean` (namespace `Risch.Analytic.A8`, importing `Risch.Analytic.BranchReal`),
tests `TestsA8B.lean` (compiled appended, as `AllA8B.lean`). Draft 181 lines, tests 82. Compiled in
`~/scratch/wt-a8g-build` (A8-R and A8-G built). Copies, with the mutation spec and outputs, are in
`notes/research/analytic-model/adr67/a8b/`.

**No new definition needs sign-off.** The draft first had `supC n S` (milestone 3's `yⁿ = S`); it now reads the
superelliptic class through G5's `superF C = some T` (`Risch/G5/SuperF.lean`, used by milestones 1–3's scopes) and
its `toPoly_of_superF` (`f = yⁿ − T`). That covers more inputs and needs no constructor. The one new `def` is
`polyFn T z = T(z)` (`T` mapped to `ℂ[z]`, evaluated). It is a helper fixed by `mk_polyFn`: its germ is `T`
evaluated at `z` in the germ field, the value `curveEval` reads. The statements below use it, so it is listed for
the lead's review, but it is a plain evaluation.

### 17.1 What the draft states

- `mk_eval_map`, `mk_polyFn`: the germ of `z ↦ T(z)` is `T(z)` in `M z₀`. `curveEval_superF`: on a superelliptic
  curve, `f(z, Y) = Yⁿ − T(z)`.
- **A8-B** `superF_branch`: if `superF inp.C = some T` and `T(z₀) ≠ 0`, a branch of `y` at `z₀` exists, namely
  `c·exp(log(T(z)/T(z₀))/n)` with `c = exp(log T(z₀)/n)`.
- **A8-B-all** `superF_branches`: for any branch `Y` there, `Y ≠ 0`, and `W` is a branch iff `W = ω·Y` with `ωⁿ = 1`.
  So there are exactly `n` branches, all distinct. The proof goes through `(W/Y)ⁿ = 1`: then `(W/Y)′ = 0`, so `W/Y`
  is a constant of `M z₀` (`constants`).
- **A8-B-R** `realization_superF`: a realization over `ℂ` at every such point. `exists_polyFn_ne`: such a point
  exists when `T ≠ 0`. `realization_superF'`: so a realization exists whenever `T ≠ 0`.
- **A8-B-NV** `realization_superM1`: every input whose curve is in `superM1` has a realization. These are milestone
  1's `S1`, `S1b` and milestone 2's `S2`; `T ≠ 0` comes from `superM1_data`'s `2 ≤ deg T`.
  `realization_S3`: every input in milestone 3's `S3`, and so the `S3` part of `S4`, has one. Here `normC_eq` gives
  `superF C = some T`, `normSQ_facts` gives `T = S·Qⁿ` with `Q ≠ 0`, and `kumSqf_data` on `supC n S` gives
  `2 ≤ deg S`.

**Together with A8-R:** milestones 1–3's realization-based claims are non-vacuous on **every input of their
scopes**, not only on `C3`'s. Milestone 4's are non-vacuous on its `S3` part. Its class-P part, plane curves that
are not superelliptic, waits for A8-B′, deferred by decision (3).

### 17.2 Tests (`TestsA8B.lean`)

- `superF_C3`, `polyFn_C3`, `C3_branch_exists`: the hypothesis can be met. On `C3`, `T(0) = 1`, and the branch
  comes from A8-B, not from the hand-built `Y3`.
- **Degenerate case, `T(z₀) = 0`:** `superF_Csq`, `polyFn_Csq`, and `hyp_needed`. The latter shows that A8-B without
  `T(z₀) ≠ 0` is false, refuted by `y² = x` at `0` (`no_branch_sq`).
- `two_branches`: `Y3` and `−Y3` are both branches, and they differ (`n = 2`).
- **Control on `ωⁿ = 1`:** `I_mul_not_branch`. `i·Y3` is not a branch, because `i² = −1`.
- **Path:** `inpN_realization`. A8-B-NV on milestone 1's input `inpN`, with `superM1 C3` pinned by `#guard`.

### 17.3 Pre-sign-off checklist

1. **Rule 9c:** no witnesses. The branch is constructed from `T`, and the point is found from `T ≠ 0`.
2. **Degenerate settings:**
   - `T(z₀) = 0`: `hyp_needed`.
   - `n < 2`: excluded by `superF`, through `two_le_n_of_superF`.
   - `T = 0`: excluded by `realization_superF'`'s hypothesis. `superM1` and `S3` supply that hypothesis.
   - A non-superelliptic curve (`superF = none`): out of A8-B's scope. Class P is A8-B′.
3. **Honest input:** `C3_branch_exists`.
4. **No unstated signatures:** every lemma is in the draft.
5. **Path coverage:** milestones 1–3 are covered on their whole scopes, and milestone 4 on its S3 part (§17.1). The
   end-to-end path is `inpN_realization`.
6. **Stand-ins:** `inpN_realization` takes `superM1 C3` as a hypothesis, pinned by `#guard`.
7. **Failure-site table:** §17.4.
8. **Mutation table:** §17.5.
9. Not applicable.
10. **Non-vacuity:** this stage extends it to the scopes.
11. Not applicable.
12. **Negative controls are non-vacuous:** `hyp_needed` and `I_mul_not_branch` are false claims on the same curves
    the honest instances use.
13. Not applicable.
14. **At the build:** the statement check gains A8-B's block, as A8-G's did.

### 17.4 Failure-site table

| failure site | excluded by |
|---|---|
| no branch exists where `T(z₀) ≠ 0` | `superF_branch`, `curveEval_superF`, `mk_polyFn` |
| A8-B claimed where `T(z₀) = 0` (ramified points) | `hyp_needed`, `no_branch_sq` |
| fewer than `n` branches (only `±`, or one) | `superF_branches`, `two_branches` |
| non-branches counted as branches (`ωⁿ ≠ 1`) | `superF_branches`, `I_mul_not_branch` |
| no point with `T(z₀) ≠ 0` exists | `exists_polyFn_ne` |
| some input in milestone 1's or 2's scope has no realization | `realization_superM1` |
| some input in milestone 3's scope has no realization | `realization_S3` |
| the hypothesis `T(z₀) ≠ 0` is never satisfiable (vacuous statement) | `C3_branch_exists`, `polyFn_C3` |

`python3 scripts/check_failure_sites.py notes/decisions/0067-analytic-a8-algebraic-germs.md --section "17.4 Failure-site table" --draft ~/scratch/adr67/a8b/AllA8B.lean`, exit 0:

```
failure-site check passed (8 rows, draft /home/claude/scratch/adr67/a8b/AllA8B.lean)
```

### 17.5 Compile, axioms, mutation

`heavy_run.sh --light lake env lean -DautoImplicit=false ~/scratch/adr67/a8b/AllA8B.lean`: exit 0, no warnings,
4.7 s, 4.9 GB. Seven axiom lines, all `[propext, Classical.choice, Quot.sound]`: `superF_branch`,
`superF_branches`, `realization_superM1`, `realization_S3`, `hyp_needed`, `two_branches`, `I_mul_not_branch`.

`heavy_run.sh --light python3 scripts/mutate_common.py ~/scratch/adr67/a8b/mutants-a8b.json --root .`, exit 0.
BASE was clean (proofs on, 4.4 s). Proofs-on summary: **8 caught, 0 survivors**. The mutants:

- B1: `polyFn` at `z + 1`.
- B2: `ωⁿ⁺¹ = 1`.
- B3: A8-B without `T(z₀) ≠ 0`.
- B4: `Yⁿ + T`.
- B5: `realization_S3` on all of `S4`.
- B6: `exists_polyFn_ne` without `T ≠ 0`.
- B7: a square root for every `n`.
- B8: one branch only.

### 17.6 Actuals

A8-B draft + tests: 263 lines (§7: 200–350). At the build it adds about 180 library lines, 80 test lines and 80–120
statement-check lines. A8 in total then comes to: A8-R 798, A8-G about 440 (module 127, tests 87, check about 230),
A8-B about 360. That is **≈ 1,600**, under the stop rule (about 2,800).

**Stopped for the lead's sign-off of A8-B** (the statements in §17.1; `polyFn` for review). A8-G's port is ready on
`adr67-a8g-build` and waits for A8-R's gate.

## 18. The A8-G build (2026-12-14; branch `adr67-a8g-build`, on top of `adr67-a8r-build`)

Signed off with A8-R (§16's quote). **Lead, 2026-12-14, on §17:** "A8-B (ADR 0067 §17) signed off, including
polyFn. Build it after A8-G, gate it, and tell the publication session the README's non-vacuity line can now say:
concrete realizations exist for all inputs in milestones 1–3's scopes (and the S3 part of milestone 4's); class-P
inputs await A8-B′."

| File | Lines | Content |
|---|---|---|
| `Risch/Analytic/BranchGerm.lean` | 127 | §15's section as signed off (imports `BranchReal`, `Antideriv`); header rewritten, "(for sign-off)" dropped; no statement or body changed |
| `Test/Adr67G.lean` | 87 | §15's tests, with an `import` and a header |
| `Test/Adr67Statements.lean` | +87 | the A8-G block: body pins of `germOf`, `gGerm`, `AlgLogBranches`, `algAntiGerm`, `GermHolds` (one per constructor); `germ_holds`, `integrateM1_mu`, `germ_M1`..`germ_M4` |
| `scripts/test_adr67_statements.py` | +~45 | 10 negative controls: §15's mutants G1–G6 as body pins, `gGerm` reading `y`, `germ_holds` without its hypothesis, `integrateM1_mu` with `μ = 1`, `germ_M3` claiming `notElementary` (each false); 5 path pins of `Test/Adr67G.lean` and 1 control |
| `notes/lemma-map.md` | +2 rows | RISCH-0067-4..5 |

Checks:

- **Build:** `heavy_run.sh --light lake build Risch.Analytic.BranchGerm` exited 0, with no warning in the module.
- **Tests:** `Test/Adr67G.lean` exited 0, 2.7 s, 4.9 GB. Its 8 axiom lines are all standard.
- **Statement check:** `scripts/test_adr67_statements.py` exited 0: "2 positive, 29 negative controls; path-test
  statement check passed (15 statements and #guards), 4 negative controls".
- **Mutation at the build:** `mutate_common.py ~/scratch/adr67/mutants-a8g-build.json` (draft = `BranchReal.lean`
  and `BranchGerm.lean`, tests = `Test/Adr67.lean` and `Test/Adr67G.lean`) exited 0. Proofs-on summary:
  **7 caught**, 0 survivors.
- **Lemma map:** `check_lemma_map.py --text-only` passed.

Line count: A8-G at the build is about 345 lines (module 127, tests 87, check +131).

## 19. The A8-B build (2026-12-14; branch `adr67-a8b-build`, on top of `adr67-a8g-build`)

Signed off as §18 quotes.

| File | Lines | Content |
|---|---|---|
| `Risch/Analytic/BranchSuper.lean` | 184 | §17's draft as signed off (imports `BranchReal`); header line and sign-off note only |
| `Test/Adr67B.lean` | 90 | §17's tests, with an `import` and a header |
| `Test/Adr67Statements.lean` | +81 | the A8-B block: `polyFn` body pin; `mk_polyFn`, `curveEval_superF`, `superF_branch`, `superF_branches`, `realization_superF`, `exists_polyFn_ne`, `realization_superF'`, `realization_superM1`, `realization_S3` |
| `scripts/test_adr67_statements.py` | +43 | 8 negative controls (`polyFn` at `z + 1`; `mk_polyFn` with `x` as `0`; `Yⁿ + T`; A8-B without `T(z₀) ≠ 0`; `ωⁿ⁺¹ = 1`; one branch; `exists_polyFn_ne` without `T ≠ 0`; a binder kind); 7 path pins of `Test/Adr67B.lean` and 1 control |
| `notes/lemma-map.md` | +2 rows | RISCH-0067-6..7 |

Checks:

- **Build:** `heavy_run.sh --light lake build Risch.Analytic.BranchSuper` exited 0, with no warning in the module.
- **Tests:** `Test/Adr67B.lean` exited 0, 3.0 s, 4.9 GB. Its 7 axiom lines are all standard.
- **Statement check:** exited 0: "2 positive, 37 negative controls; path-test statement check passed (22 statements
  and #guards), 5 negative controls".
- **Mutation at the build:** `mutate_common.py ~/scratch/adr67/a8b/mutants-a8b-build.json` (draft = `BranchReal.lean`
  and `BranchSuper.lean`, tests = `Test/Adr67.lean` and `Test/Adr67B.lean`) exited 0. Proofs-on summary:
  **8 caught**, 0 survivors.
- **Lemma map:** `check_lemma_map.py --text-only` passed. **Imports:** passed (2115 files).

**A8 totals at the build:** about 1,500 lines (A8-R 798, A8-G about 345, A8-B about 380), under the stop rule
(about 2,800). A8-B′ (plane curves, class P) stays deferred until class C's C2.

## 20. A8-B′ (branches on plane curves, class P): scoping draft (2026-12-14; docs only, no build)

The lead (2026-12-14): "scope A8-B′ (class-P branches), now that C2 is on main: is it unblocked, what does it reuse
from C2, rough size. Draft only, no build."

### 20.1 What A8-B′ is

§7's row: A8-B for plane curves off the discriminant. For a curve `f(x, y) = 0` (monic of degree `n` in `y`,
squarefree over `ℚ(x)`, as `AlgInput.Valid` gives) and a point `z₀ ∈ ℂ` where the `y`-discriminant `Δ(x) = disc_y f`
does not vanish, there are exactly `n` branches (D-Br `CurveBranch`): analytic germs `Y₁, …, Yₙ` at `z₀`, pairwise
distinct, with `f(z, Yᵢ) = 0`, one through each root of `f(z₀, y)`. A8-B (§19) proved this for `yⁿ = T` by an explicit
formula (`exp(log T / n)` times roots of unity); a general plane curve has no formula, so the branches come from the
implicit function theorem. Its consumer is ADR 0068 §5's row: AC-2a (A8-G form (b) on intervals) extends to milestone
4's class-P part once branches exist **along a real interval**, not only at a point.

### 20.2 Is it unblocked?

**Yes.** ADR 0067's decision (3) deferred A8-B′ "until after class C's C2 (branch producers there)". C2 is on main
(`9d1a9018`, `ed14cc2d`; ADR 0065 §12.8). But on reading C2, **A8-B′ needs almost nothing from it**:

- C2 produces **places over `ℚ` at the fibres over the discriminant's factors and at infinity** (`supportC2`,
  `fibreC2`, `PlaceWK` witnesses: formal Puiseux-type expansions `x = α + c·tᵉ`, `y = Σ ysᵢ tⁱ` over `ℚ(θ)`, checked by
  `checkPlaceK`). These are **formal** series at **singular or ramified** fibres; they say nothing about convergence.
- A8-B′ is about **unramified analytic** branches at points **off** the discriminant. There it is complex analysis:
  `f(z₀, y)` has `n` simple roots (`Δ(z₀) ≠ 0`), and each continues analytically.

So the deferral's reason ("branch producers there") does not hold for A8-B′ as scoped: it can start now, and does
not wait on C2's number-field version (known-debt 47).

### 20.3 What it reuses

| piece | from | use |
|---|---|---|
| `implicitFunctionOfBivariate`, `eventually_apply_eq_iff_implicitFunctionOfBivariate`, `hasStrictFDerivAt_implicitFunctionOfBivariate` | Mathlib `Analysis/Calculus/ImplicitFunction/Bivariate.lean` (on the pin) | the branch through a simple root: `f(z₀, c) = 0`, `f_y(z₀, c) ≠ 0` |
| `DifferentiableOn.analyticAt` | Mathlib `Analysis/Complex/CauchyIntegral.lean` | analyticity from differentiability on a neighbourhood |
| D-Br, D-GR, `germReal`, A8-G | A8-R, A8-G (on main) | a branch is an `AlgReal`; A8-G reads every answer at it |
| A8-B's statement shape (`superF_branches`, `realization_superF`) | `BranchSuper.lean` | the target shape: `n` distinct branches, each a realization |
| `AlgInput.Valid` (squarefree over `ℚ(x)`) | `AlgC/Spec.lean` | `Δ ≢ 0`, so its zeros are finite |
| **from C2:** the discriminant's monic irreducible factors (`factorQ`, `factorQ_spec`) and the support (`supportC2`) | `GC/C2/` | only to **name** the excluded set in class C's terms (the zeros of `Δ`'s factors). A8-B′ can state its hypothesis as `Δ(z₀) ≠ 0` directly, so even this is optional |
| AC-2a's interval machinery (`branchFn`'s analyticity on `J`, `kxFn`/`evalFn`/`gFn`, `cross_complex`, `cross_globalC`) | ADR 0068 `Coverage2.lean` | the interval extension: everything except D-YJ (`branchFn`, the superelliptic formula) is written for a branch `Y` analytic on `J` |

C2 is reusable later for the **ramified** points: a place with `e ≥ 2` is a Puiseux expansion, and its convergence
(analytic Puiseux) would give branches **at** discriminant zeros, i.e. germs in `t = (x − α)^{1/e}`, not in `M z₀`.
That is outside A8's reading (D-Br is a germ in `M z₀`) and is not proposed.

### 20.4 Parts and rough size

| part | content | lines |
|---|---|---|
| **A8-B′-P** (pointwise) | at `z₀` with `Δ(z₀) ≠ 0`: for each root `c` of `f(z₀, ·)`, the implicit function `ψ_c`; analyticity: at each nearby `z`, the implicit function at `(z, ψ_c(z))` agrees with `ψ_c` near `z` (local uniqueness, `eventually_apply_eq_iff_…`), so `ψ_c` is complex-differentiable on a neighbourhood, hence analytic; `n` distinct germs, each `CurveBranch` and `germReal` | 350–650 (the local-uniqueness step is §7's flagged risk, +100–200 included) |
| **A8-B′-J** (along a real interval) | for an open interval `J` with no zero of `Δ` and a root `c` of `f(t₀, ·)`, `t₀ ∈ J`: one function analytic on a complex neighbourhood of `J` with `f(z, Y(z)) = 0` and `Y(t₀) = c`. By connectedness: the set of `t ∈ J` up to which the continuation exists is open (A8-B′-P at `t`) and closed (roots stay simple and bounded on compact subintervals: monic `f`, `Δ ≠ 0`); local uniqueness glues the pieces | 400–800 |
| **AC-2a-P** (ADR 0068's follow-up, not A8) | AC-2a's statements over an abstract branch `Y` analytic on `J` instead of D-YJ, then milestone 4's class-P answers on intervals from A8-B′-J; a new definition (the branch-along-`J` predicate) for sign-off | 300–700 |
| tests, statement checks, controls | `y³ − 3y + x = 0` type example (`Δ = 27(4 − x²)`, branches on `(−2, 2)`); the control at `x = 2` (a double root: A8-B′-P's hypothesis fails and the count `n` is false); a class-P milestone 4 input pinned by its `#guard` | 250–450 |
| **total** | A8-B′ proper (P + J + tests) 1,000–1,900; with AC-2a-P 1,300–2,600 | |

A8's stop rule (about 2,800) stands at about 1,500 used, so A8-B′ proper fits under it only at the low end; with
AC-2a-P it does not. Proposed: A8-B′ as its own stage with its own stop rule (upper bound + 15%), AC-2a-P under
ADR 0068.

### 20.5 Risks

1. **Local uniqueness** (A8-B′-P): Mathlib's bivariate implicit function gives a strict derivative only at the base
   point. Analyticity needs the identification with the implicit function at nearby points; Mathlib's
   `eventually_apply_eq_iff_implicitFunctionOfBivariate` is the tool, but the bookkeeping (neighbourhoods of the
   product) is where the estimate can slip.
2. **Continuation along `J`** (A8-B′-J): the closedness step needs the roots bounded on compact pieces (monic `f`:
   Cauchy's bound) and a uniform lower bound for `|f_y|` there (from `Δ ≠ 0` and compactness). No Mathlib lemma
   gives root continuity of polynomials directly (to be surveyed; `Polynomial.roots` continuity is not on the pin,
   to be `#check`ed before the draft).
3. **Coherence with A8-G's reading**: A8-G quantifies over branches; A8-B′ only supplies them, so no change to A8-G
   is expected.

### 20.6 Decisions for the lead

1. **Unblock A8-B′ now** (it does not depend on C2's producer), or keep it after class C as decided.
2. **Scope:** A8-B′-P only (pointwise; enough for "every class-P point off `Δ` has `n` branches", A8-G's
   non-vacuity everywhere), or P + J (needed for ADR 0068's interval extension).
3. **Where AC-2a-P lives:** ADR 0068 (recommended: it is AC-2a's generalization) or ADR 0067.
4. **Stop rule:** A8-B′ as its own stage (recommended), or under A8's existing ~2,800.

### 20.7 The lead's decisions (2026-12-14)

(1) A8-B′ is unblocked now; it runs alongside class C. (2) Scope: both branches at a point (A8-B′-P) and continuation
along an interval (A8-B′-J). (3) The AC-2a extension (AC-2a-P) lives in ADR 0068. (4) A8-B′ has its own stop rule:
the upper bound + 15%. Before the full draft: resolve the two risks (§20.5: local uniqueness / nearby
differentiability from Mathlib's implicit function; continuity of polynomial roots on the pin) and report if either
needs a workaround; then the Lean draft for sign-off, after the AC-3 gate and the README coordination.

### 20.8 The two risks, resolved (2026-12-14): no workaround needed

Probes (`notes/research/analytic-model/a8bp/Probe1.lean`, `Probe2.lean`), checked with `lake env lean` against
`main`'s tree (Mathlib v4.35.0).

1. **Nearby differentiability / analyticity of the implicit function: resolved, simpler than §20.5 feared.**
   Mathlib's `ContDiffAt.contDiffAt_implicitFunction` (`Analysis/Calculus/ImplicitContDiff.lean`) holds for any
   order `n : ℕ∞ω` with `n ≠ 0`, **including `n = ω`**, and `ContDiffAt.analyticAt` turns `ContDiffAt 𝕜 ω` into
   `AnalyticAt`. A polynomial equation is analytic (`AnalyticAt.contDiffAt`), so the implicit function
   `ContDiffAt.implicitFunction` is **analytic at the base point directly**: no local-uniqueness or
   nearby-differentiability argument is needed. `Probe1.lean` runs it on `y² − x = 0` at `(1, 1)`: analyticity
   (`hψ`), the root equation near `1` (`hroot`, `eventually_apply_implicitFunction`), and the invertibility side
   condition from `f_y ≠ 0` (a one-line lemma `isInvertible_of_apply_one` for `ℂ →L[ℂ] ℂ`); it compiles with no
   errors and no `sorry`. Local uniqueness remains available (`eventually_apply_eq_iff_implicitFunction`) for
   gluing in A8-B′-J.
2. **Continuity of polynomial roots: on the pin.** `Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`
   (`Analysis/Normed/Field/Approximation.lean`; quantitative: monic `f`, `g` of the same degree, `g` split, all
   coefficients within `ε` ⇒ every root of `f` has a root of `g` within `((deg f + 1)ε)^{1/deg f}·max(‖a‖, 1)`), and
   the root bound `Polynomial.IsRoot.norm_lt_cauchyBound` (`Analysis/Polynomial/CauchyBound.lean`). `#check`ed in
   `Probe2.lean`. Together with A8-B′-P they give A8-B′-J's closedness step (roots bounded on compact pieces, a
   limit root at the endpoint is a root, simple since `Δ ≠ 0` there, and the implicit function at it continues the
   branch, glued by local uniqueness).

**Estimate, revised:** A8-B′-P 250–450 (was 350–650: the local-uniqueness step is not needed); A8-B′-J 400–800
(unchanged); tests 250–450: A8-B′ proper **900–1,700**, stop rule (upper bound + 15%) **1,955**. AC-2a-P (ADR 0068)
300–700, separately. The Lean draft follows after the AC-3 gate and the README coordination.

### 20.9 A8-B′: Lean draft v1 (2026-12-14), for sign-off

Draft: `notes/research/analytic-model/a8bp/DraftA8Bp.lean` (`~/scratch/a8bp/DraftA8Bp.lean`). It type-checks with
`lake env lean -DautoImplicit=false` against `main`'s tree; the proofs are `sorry` (draft only, no build).

**Definitions for sign-off.**

| Name | Body | Why |
|---|---|---|
| D-FB `fibreC C z : ℂ[X]` | `C.toPoly.map (eval₂RingHom (algebraMap ℚ ℂ) z)`: the fibre polynomial `f(z, ·)`, monic of degree `C.n` | the condition is stated on the fibre (`Separable`), so no discriminant needs defining; `Separable` at `z₀` is `Δ(z₀) ≠ 0` |
| D-BA `BranchAlong C J Y` | `∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, (fibreC C z).eval (Y z) = 0` | a branch continued along real points; the input to AC-2a-P (ADR 0068) |

**Statements for sign-off.**

- **A8-B′-P** `branch_of_simple_root`: a simple root `c` of `f(z₀, ·)` ⇒ an analytic `Y` at `z₀` with `Y z₀ = c`,
  `f(z, Y z) = 0` near `z₀`, and its germ a branch (D-Br).
- **A8-B′-Pn** `branches_of_separable`: `inp.C.Valid` and `f(z₀, ·)` separable ⇒ `n` branches at `z₀`, pairwise
  distinct, and **every** branch is one of them.
- **A8-B′-R** `realization_of_separable`: a realization (`AlgReal`, via `germReal`) at every point with a separable
  fibre.
- **A8-B′-J** `branch_along`: on an open preconnected `J ⊆ ℝ` where every fibre is separable, through each root `c` of
  `f(t₀, ·)` (`t₀ ∈ J`), a `Y` with `BranchAlong inp.C J Y` and `Y t₀ = c`.
- Helpers: `curveBranch_of_eventually` (`fibreC` to D-Br's `curveEval`), `curveBranch_of_along` (proved in the draft).

**Proof plan.**
- P: `f̃(x, y) = (fibreC C x).eval y` is a polynomial in two variables, so analytic; `ContDiffAt ℂ ω`; the partial in
  `y` at `(z₀, c)` is `(fibreC C z₀)′(c) ≠ 0`, so `IsInvertible` (§20.8's one-line lemma); `ContDiffAt.implicitFunction`
  with `contDiffAt_implicitFunction` at `ω` and `ContDiffAt.analyticAt` (§20.8, item 1).
- Pn: `n` distinct simple roots (separable, monic, `ℂ` algebraically closed); P at each; distinct values at `z₀` give
  distinct germs. "Every branch": a meromorphic germ that is a root of a monic polynomial with analytic coefficients
  is analytic (a pole of order `k` would make `Wⁿ` dominate); its value at `z₀` is a root `c`; local uniqueness
  (`eventually_apply_eq_iff_implicitFunction`) identifies it with P's `Y_c`.
- J: connectedness on `J` from `t₀` to each side. The set of `s` up to which a continuation exists is open (P at the
  endpoint value) and closed: the values stay in a compact disc (`IsRoot.norm_lt_cauchyBound`, coefficients bounded on
  a compact subinterval), a limit value at the endpoint is a root (continuity of `f̃`), simple there (separable), and
  P's branch at it agrees with the continuation near the endpoint by local uniqueness. Root continuity
  (`exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`, §20.8 item 2) gives the limit's uniqueness if needed.

**Controls (statement check; each genuinely false).**
- A8-B′-P without the simple-root hypothesis: false for `y² − x` at `0`, `c = 0` (`no_branch_sq`: no branch at `0`).
- A8-B′-Pn with `Fin (n + 1)`: false (at most `n` roots, injectivity at `z₀`'s values).
- A8-B′-Pn with `Fin (n − 1)` (keeping "every branch is one of them"): false (the remaining root's branch is not
  listed).
- A8-B′-J without `hsep`: false for `y² − x` on `(−1, 1)`, `t₀ = 1/2`, `c = √(1/2)`: no branch at `0`.
- Pins: `fibreC` (with `z + 1`), `BranchAlong` (without the root equation).

**Sanity tests (draft names):** `Ccub` = `y³ − 3y + x` (`Δ = 27(4 − x²)`): `fibreC_Ccub`, `Ccub_sep` on `(−2, 2)`, and
the control `Ccub_not_sep` at `x = 2` (`(y − 1)²(y + 2)`). Path test at the build: `branch_along` on `(−2, 2)`, and
`realization_of_separable` for a class-P milestone 4 input pinned by its `#guard` (as A8-R did).

**Checklist (scoping level).** Rule 9c: no witnesses or run inputs (the statements are about the curve). Degenerate
settings: `J = ∅` excluded by `t₀ ∈ J`; `n ≥ 2` by `Valid`; a non-separable fibre is excluded by hypothesis, with the
two controls above showing the hypotheses are needed. Non-vacuity: `Ccub_sep`.

**Size:** as §20.8 (900–1,700; stop rule 1,955). AC-2a-P, ADR 0068's extension of AC-2a to class P over `BranchAlong`,
is drafted separately after this sign-off.

## 21. The A8-B′ build (2026-12-15; branch `adr67-a8bp-build`, on top of `adr67-a8bp`)

**Sign-off (the lead, 2026-12-15):** "A8-B′ draft v1 signed off: fibreC, BranchAlong and statements P, Pn, R, J as in
ADR 0067 §20.9, stop rule 1,955. Build it. After it lands, bring the AC-2a extension's draft (ADR 0068) for
sign-off."

| File | Lines | Content |
|---|---|---|
| `Risch/Analytic/BranchPlane.lean` | 571 | D-FB `fibreC`, D-BA `BranchAlong` and A8-B′-P, -Pn, -R, -J as signed off (statement texts unchanged), with `curveBranch_of_eventually`, `curveBranch_of_along`; helpers `eval_fibreC`, `fibreF`, `ift`, `ift_unique`, `curveEval_mk_eq_zero`, `branch_analytic`, `rootOn_unique`, `rootOn_ext`, `exists_rootOn`, `nearRoot` |
| `Test/Adr67Bp.lean` | 127 | sanity tests, path tests and controls (below) |
| `Test/Adr67Statements.lean` | +66 | the A8-B′ block: body pins of `fibreC`, `BranchAlong`; copies of the six statements |
| `scripts/test_adr67_statements.py` | +53 | rows only: 9 negative controls, 8 path pins of `Test/Adr67Bp.lean`, 1 path control |
| `notes/lemma-map.md` | +2 rows | RISCH-0067-8, -9 |

**Proofs (as §20.9's plan, with two changes of route).**
- P: the implicit function of `fibreF C (z, y) = f(z, y)` at order `ω`, analytic by `ContDiffAt.analyticAt`; the
  partial in `y` is identified with `(fibreC C t)′(w)` through `HasFDerivAt.unique`.
- Pn, "every branch": a meromorphic branch is **bounded** near `z₀` (a root `y` of `yⁿ + Σ aᵢyⁱ` has
  `‖y‖ ≤ max 1 (Σ‖aᵢ‖)`, `norm_le_of_root`), so Riemann's removable singularity theorem
  (`Complex.differentiableOn_update_limUnder_of_bddAbove`) makes it analytic; this replaces the pole-order argument
  of §20.9. Its value at `z₀` is a root, simple by separability, and local uniqueness identifies it.
- J: first a continuous root function `y` on `J` through `(t₀, c)` (the set of `s ∈ J` reached from `t₀` along
  `[t₀, s]` is open and relatively closed in `J`; closedness counts the `n` implicit functions at the limit point
  against the at most `n` roots nearby). Then `Y z` is the root of `f(z, ·)` nearest to `y(Re z)` (`nearRoot`), which
  equals the implicit function near each `t ∈ J` by its uniqueness on a product ball. Root continuity
  (`exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`) and the Cauchy bound were not needed.
- `hv` (`Valid`) is not used by Pn or J's proofs (the signed texts keep it; R uses it for `n ≥ 1`).

**Tests (`Test/Adr67Bp.lean`).** `Ccub = y³ − 3y + x` is written with `ofList` (the draft's `CPolynomial.X`
spelling has no `toPoly` simp lemmas on the pin; same curve). `fibreC_Ccub`; `Ccub_sep` on `(−2, 2)` (non-vacuity of
J's hypothesis; an explicit Bézout pair with `Δ ∝ t² − 4`); control `Ccub_not_sep` at `x = 2`; path `path_along`
(A8-B′-J on `(−2, 2)` through `y = 0` at `x = 0`). `Cfer = x³ + y³ = 1`, class P (`#guard classPB inpFer.C &&
inpFer.den != 0`, milestone 4's scope's class): `path_realization` (A8-B′-R at `0`) and `path_three_branches`
(A8-B′-Pn at `0`). Controls: `no_branch_simple` (A8-B′-P without the simple-root hypothesis is false: `y² = x` at
`0`), `no_along_sq` (A8-B′-J without separability is false: `y² = x` on `(−1, 1)` through `y = 1/2` at `x = 1/4`).

**Negative controls of the statement check (each genuinely false or a body change):** `fibreC` pin at `z + 1`;
`BranchAlong` pin without the root equation; P without the simple-root hypothesis (`no_branch_simple`); P with
`Y z₀ = c + 1`; Pn with `Fin (n + 1)` (at most `n` branches: every branch is one of `n`); Pn with `Fin (n − 1)` (the
`n` distinct branches cannot be listed); Pn without separability (`y² = x` at `0`: no branch, `n = 2`); J without
separability (`no_along_sq`); `curveBranch_of_along` with `t` explicit (binders). Path control: `no_along_sq`'s
negation dropped.

**Mutation (rule 8, proofs-on; spec `notes/research/analytic-model/a8bp/mutants-a8bp.json`, output
`mut-a8bp.out`):** `python3 scripts/mutate_common.py notes/research/analytic-model/a8bp/mutants-a8bp.json` exited 0:
P1 `fibreC` at `z + 1`, P2 `BranchAlong` without the root equation, P3 `BranchAlong` at one point of `J`, P4 `fibreF`
with arguments swapped, P5 `RootOn` with `≠ 0`, P6 `nearRoot` returning `a`: **6 caught**, 0 survivors. No `#guard`
table: the stage has no executable definitions besides the pinned `#guard classPB`.

**Checks (2026-12-15, in `~/scratch/wt-a8bpb`):**
- `lake build`: "Build completed successfully (6238 jobs)", exit 0.
- `lake env lean -DautoImplicit=false Test/Adr67Bp.lean`: no errors, 3.28 s, 4.95 GB; its 10 `#print axioms` lines
  are all `[propext, Classical.choice, Quot.sound]`.
- `python3 scripts/test_adr67_statements.py`: "2 positive, 46 negative controls; path-test statement check passed
  (30 statements and #guards), 6 negative controls", exit 0, 2m42s.
- `python3 scripts/check_lemma_map.py`: passed (434 proved rows, 0 warnings). `check_imports.py`: passed (2190 files).
  `scripts/check_axioms.sh`: passed (45285 declarations).

**Size:** 817 lines (library 571), under §20.8's estimate (900–1,700) and the stop rule (1,955).

**Next:** AC-2a-P (ADR 0068's extension of AC-2a to class P over `BranchAlong`), drafted for sign-off after this
lands.

## 22. Statement check: the perturbations judged by the pins (2026-12-18; the lead's sign-off of the wrong-reason fixes)

The wrong-reason scan of the ADR statement scripts (2026-12-17/18, report-only) and T5's first piece
(`scripts/statement_perturb.py`: a perturbed statement's proof replaced by `sorry` in the copy, so only the pins
judge it) changed how `scripts/test_adr67_statements.py`'s perturbations are rejected:

- **`germ_holds without the realization hypothesis`**: its replacement deleted the binders' closing `:`, so the copy
  failed to parse; fixed (the `:` kept) and now rejected by the pins.
- **`Y3_branch on every curve (hypothesis dropped)`**: recorded, as the lead asked, as **caught by another
  declaration**. With the proof replaced by `sorry`, `Y3_branch`'s own pins reject the weaker statement (the
  `type_of%` pin: type mismatch; `#same_binders`: binders differ), and in the same copy a later declaration that
  still passes `hC` to `Y3_branch` fails too ("function expected"). The scan's classifier counts any error outside
  the perturbed declaration and its pins as "another declaration", so this row is listed there although its pins do
  catch it. Before the change, the copy failed first on the proof's use of the removed `hC` (unknown identifier).

The script's 2 positive and 19 negative controls are otherwise unchanged; every perturbation is still rejected.
