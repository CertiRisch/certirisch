# ADR 0018: M2-I, `integral` by certificate over `K`-towers (trigonometric integrands over `ℚ(i)`)

Status: **Signed off (the lead, 2026-11-11) as draft v2**, after the independent review (review note
`notes/reviews/2026-11-11-adr18.md`, of v1 `4b53452`). The lead's condition held: the only
definition and statement changes are removing the report exit (`IntResultK.report`, its `Holds`
case, `integrateK`'s report branch) and its statements K12, K13 and K16. Other v2 changes are
docstrings (K18, K20, CK0 and 4 generated ones), tests, the generator's counting and the ADR's
text. **A1 stays a stated assumption.** P1–P3 are signed off with the ADR. Build: S1–S4 through
`gate_merge.sh`. **Built** (S1–S4, branch `m2i-build`, 2026-11-11): see "Build log".
Follows the lead's decision on the M2 spike (2026-11-11): build **M2-I**; full M2 is "not yet",
and what it would add is recorded (Follow-ups). The spike report is `~/scratch/m2spike/REPORT.md`
(cited **spike**; trial branch `m2-trial`). Numbered 0018: 0017 is on `origin/adr17-route-more`;
0018 is free on `main` and every open branch (`git ls-tree` and `git grep "ADR 0018"`,
2026-11-11).
Cites ADR 0012 (**M1**, `LvlK K`), ADR 0006 (the tower check), ADR 0007 (`cc_tower`), ADR 0008
(tower construction: `Expr`, `ExpLog`, the checker, the builder) and ADR 0015 (the pattern of new
`K`-generic files beside signed-off ones). *Our reading* marks interpretation.

## Summary

- **What it adds.** Answers `integral` for exp/log expressions over a constant field `K` (in
  practice `ℚ(i)`). This is how trigonometric integrands enter: `sin x = (e^{ix} − e^{−ix})/(2i)`.
  - An untrusted producer supplies an antiderivative `G` (an expression).
  - The run builds and checks one tower over `K` for `e + G`, using ADR 0008's builder and checker
    over `K`.
  - It checks the tower's regularity over `K` (`checkTowerK`), and decides `D(value of G) = value of
    e` exactly in `LvlK K n`.
- **Meaning:** the certificate's identity. In every exp/log structure (characteristic 0, `X′ = 1`,
  constants read by any `σ : K →+* L`) where `e` and `G` are defined, `e = G′`. `HasElementaryIntegral`
  is a trivial corollary (K18; review L-2).
- **Answers: `integral` or a refusal.** v2 (review M-1, option (b)): there is no report exit. Any
  failure to build `e + G`, a builder report included, is a refusal, because a report on `e + G`
  can be caused by the witness `G` (rule 9c).
- **No `notElementary`.** `risch` is untouched (full M2 is "not yet").
- **The tower check over `K`** is ADR 0006's algorithm with every `K`-coefficient flattened into
  **all** its ℚ-coordinates. Its correctness comes from ADR 0007's proved `cc_tower`, applied on the
  tower's own field with constants `K`: no realization and no new mathematics.
- **ADR 0008 over `K`:**
  - `ExprK` (a `cst (c : K)` leaf for `rat`);
  - the meaning, with `σ`;
  - the checker and builder, **generated** from the signed-off text by a substitution table, 13
    listed text changes, one counted substitution (`.eval S X ↦ .eval σ S X`), the `K` parameters,
    the dropped `ratOf` body and 4 docstring changes (v2). The script prints every count; the
    gate compares each printed count with the signed-off list.
- **The three points the lead asked for:**
  1. **The `log(sin x)` model.** The Ostrowski/Kolchin step is checked against Kolchin's book (Ch.
     VI §5, Exercises 1(b), 2(b), 4, printed pp. 407–408; page images viewed). Its algebraic core
     is ADR 0008's proved embedding lemma, here **K10 `extend_stepK`**: planned, with a proof route
     over `ℚ` already in the library. The analytic part (meromorphic functions on a disc carry an
     `ExpLog` structure) is an **explicit assumption, A1**, which no Lean statement uses. That
     mirrors ADR 0008's deferred S7.
  2. **The builder change "keep constant factors inside log arguments" is not needed.** The spike
     was wrong here. ADR 0008's `decide` already makes a lone `log u` a generator with the whole
     value `u` as its argument; κ appears only in a rewrite against earlier logs (a relation
     among two **or more** logs; review L-1). A guard shows `log(sin x)` building with no report.
     The producer prints each log part **combined** (Rubi's `ArcTanh` as one log); the split
     forms of R-log-364 and R-log-368 carry a `κ = 2` relation and are refused (guards). **The `K` builder's three provenance bodies
     (`visitOrderK`, `decideK`, `buildK`) are new signed-off provenance bodies, marked for
     separate sign-off.**
  3. **The κ rule over `ℚ(i)`.** A `logConst` report's kind is `undefined` iff `κ` is a root of
     unity other than 1 (`κᵐ = 1`, `m ≤ 2·dim² + 2`). Over `ℚ(i)` that is `−1, ±i`. It extends ADR
     0008's `κ = −1` rule, by the same one-line argument. **v2:** with no report exit (M-1), the
     rule changes no M2-I answer. It stays in the generated checker, is guarded there, and its
     statement (v1's K12) moves to F1 with the report exit.
- **Corpus impact:** all **21** Rubi-elementary trigonometric entries (of 32) are expected
  `integral`, with the log parts printed combined.
  - The prototype verifies all 21 antiderivatives in exp/log form over `ℚ(i)`, symbolically and
    numerically.
  - **Residue fields:** 16 have no log part; the 5 with one all have residue field **`ℚ`**. Two
    (R-exp-1137, R-log-364) need `i` in the log arguments.
  - Three path tests already pass in Lean; the review ran 7 more entries through the draft's run
    (all `integral`, 12–646 s each).
- **Plan.** S1–S4: 2,200–4,300 Lean lines (v2), timebox caps summing to 9 working days, stop triggers
  T0–T7.

## Corrections to the spike (rule 5)

- **The builder claim** (spike §2.2: "today's builder splits off κ and reports `logConst`, which
  would refuse all 23"). **Wrong.** `decide`'s log branch answers `gen` when `u′/u` is not in the
  span of the earlier `w`s. The new step is then `log (value of u)`, constant factor included. κ
  appears only when a log is rewritten over earlier generators. Evidence: the guard
  `run (.log sinE) (q 0)` reaches the identity check, not a report (Appendix B). The lead's point
  (2) is answered below on that basis.
- **The corpus count** (spike §2.2's 23 log-of-trig and 9 others) is confirmed by the prototype.
  The expected `integral` reach is the same 21.

## Changes in v2 (the review, `notes/reviews/2026-11-11-adr18.md`; the lead's decisions, 2026-11-11)

| finding | change |
|---|---|
| **M-1** (a report on `e + G` can be caused by the witness `G`) | **Option (b): no report exit.** `IntResultK` loses its `report` constructor and `Holds` its report case; `integrateK` answers `refused "the certificate does not build: a report on e + G"` on any builder report. The report exit's statements K12 (`report_undefinedK`), K13 (`report_soundK`) and K16 (`buildK_report_order`) are removed (the others keep their numbers). **These are the only definition and statement changes.** A failure-site row (item 7); the review's witnesses 1 and 3 as guards expecting `refused`, with honest controls. |
| **M-2** (stale builds in the mutation harness) | `mutate.py` applies each mutant to a fresh copy with an empty build directory, compiled from `T` through `Tests`, each compile under the lock. Re-run: table corrected. Q9 and Q10 relabelled **builder** mutants (K15's provenance, not K11). Q9 is shown **equivalent**, with the review's Q13, and CK0's re-check claim is dropped (its docstring says so). The review's Q11 is kept. |
| **L-1** (the producer's log-part form) | The producer prints combined log parts (S4). The split forms of R-log-364 and R-log-368 are guards expecting a refusal (`TestsSplit.lean`). Point 2's claim reworded to "no `κ ≠ 1` relation among the logs of `e + G`", which T5 checks with the Lean builder. S4: entries over the 300 s default go to the record, plus a sample as guards, as for Sq. |
| **L-2** (K18 is trivial) | K18 labelled the trivial corollary; the Liouville-sense statement is follow-up F5. |
| **L-3** (`ConstCoords` gives `Algebra.IsAlgebraic ℚ K`) | The degenerate-settings row is corrected. S1 derives the instance (the review's `constCoords_isAlgebraic`, with attribution). The statements' explicit hypothesis is kept, unchanged and redundant. |
| **L-4** (lost coordinates are a completeness loss) | The failure-site row is reworded (lost coordinates give `failed`, a refusal), and a row added for a non-linear coordinate map or an incomplete solver (a false `none`), controlled by Q11. Decision 3 reworded. |
| **L-5** (the generator's gate) | "Each count printed and compared"; the full output under "Commands run"; the `.eval S X ↦ .eval σ S X` substitution counted (6) and listed, and the no-op line removed; 4 docstrings corrected (`κ, q ∈ K`, the root-of-unity rule) as counted `DOC` changes. |

Docstring-only changes besides: K18, K20 (its promise "and `e = G′`" moved to K17, review §6), and
CK0 (`constOfK`).

## Context

- **M1** (ADR 0012, built) made the tower parametric (`LevelData`, `LvlK K`, `TowerK K`,
  `TowerK.D`), with `Lvl := LvlK ℚ` by abbreviation, and the quadratic fields `QF d` with K0
  (`deriv_eq_zero_of_isAlgebraic`).
- **The spike** measured the full refactor of the run: about 39,000 tower-touching lines, about
  60 restated statements, 12–20 days on top. It found:
  - that `cc_tower` makes the structure theorem over `K` mechanical;
  - that the `A′` model hosts `log(sin x)` next to `e^{ix}`.
- **ADR 0008** (built) turns an exp/log expression into a regular tower with checked witnesses:
  - D1–D2: `Expr`, `ExpLog`;
  - D3–D6: the checker and reports;
  - D7: the builder, whose provenance bodies are `visitOrder`, `decide`, `build`;
  - D8: `integrateExpr`, which runs `risch`.

  Its statements (Rep, reports, `towerModel`, `extend_step`) are proved over `ℚ`.
- **ADR 0006/0007** (built): `checkTower` (D1–D4) with `checkTower_regular_iff`, proved through
  ADR 0006's ℚ-only descent. ADR 0007's `cc_tower` is proved for any characteristic-0 constants,
  and nothing uses it yet.

## Scope

- **In:**
  - exp/log expressions over `K` with `[Field K] [DecidableEq K] [CharZero K] [ConstCoords K]`
    (`ℚ`-coordinates), and `[Algebra.IsAlgebraic ℚ K]` for the semantic statements;
  - the answer `integral` by a producer's antiderivative;
  - the trigonometric front end over `QF (−1)` (untrusted).
- **Out (full M2, "not yet"):** `notElementary` and `unknown` over `K` (the run `risch` over `K`).
  The 11 Rubi-special trig entries therefore stay unanswered.
- **Out:**
  - transcendental constants (`log 2`, `e^i`, `π`): `logConst` and `expConst` reports, as ADR 0008;
  - algebraic steps (`log(sin √x)`);
  - real-form output (Rioboo): printed by untrusted code at most;
  - the analytic model's formalization (A1).
- **No signed-off file is edited.** New files: `Risch/TowerK/`, `Risch/StructureK/`,
  `Risch/BuildK/`, `Risch/M2I/`. The ℚ library stays as it is (ADR 0015's pattern).

## Decisions proposed

1. **New `K`-generic files beside the ℚ ones.**
   - **Why not generalize in place (`Expr := ExprK ℚ`, as M1 did for `Tower`):** ADR 0014/0017's
     routing pattern-matches on `Expr` and is under active work by another session. And the spike
     measured that the ℚ statements' text cannot all be kept by `rfl` (casts, `IsRegularTower`).
   - **Cost:** about 3,000 lines of generated or duplicated definitions, and the ADR 0008/0006
     proofs repeated over `K`. Full M2 would unify them (Follow-ups).
2. **The certificate is an expression `G`, not an element of a tower.** The run builds one tower
   for `e + G`, so the producer never needs the checker's tower or the builder's choices. Every
   identity is decided in the computed tower (rule 9c: `G` is a witness; the tower, the values and
   the identity are computed from `e` and `G`, K19).
3. **The tower check over `K` flattens into all coordinates** (Tc2, K1).
   - For rational `r`, `Σ rⱼ·vⱼ = 0` in `K` iff every ℚ-coordinate vanishes.
   - Projecting on `1` (Bronstein p.285's wording, on our reading) is not enough: `r·i = 0` projects
     to `0 = 0`. **That is a completeness loss, not a soundness one** (review L-4): dropping rows
     only adds solutions, every `some r` is re-decided by `stepFromK`, so a projection gives
     `failed`, never a false `regular`. Mutant Q1 (projection on `1`) is caught by 23 guards.
   - **The soundness side** rests on `coords` being ℚ-linear (K1's ⇒) and the solver's
     completeness (K2): a non-linear map or an incomplete solver could give a false `none`, which
     becomes `regular` unchecked. Mutant Q11 (each coordinate row squared) is caught by 19
     guards.
   - The unknowns stay rational (Thm 9.3.1's `rᵢ ∈ ℚ`), so ADR 0006's `spanQ`/`solveArr` are
     unchanged.
4. **Its correctness comes from `cc_tower` on the tower's own field** (K3).
   - Take `L = LvlK K n` with `Differential := ⟨T.D⟩`, `C = K` through `LvlK.cst` (its constants
     are `K` by regularity), `x`, the generators, `s = 1`, `γ = (1)`, and `U = u`.
   - `cc_tower` gives `N·v = Σ rᵢ·(aᵢ or θᵢ) + c`, which is ADR 0006's `structure_radical` over `K`.
   - No realization is needed. The spike's §1.6 listed a realization over `K` as item 1; it is
     not needed.
5. **The meaning reads constants by `σ : K →+* L`** (E2). Every embedding is allowed, and its
   image is constant (K0; `K` is algebraic over `ℚ` by `ConstCoords`, review L-3). `IsRepK` gains `∀ c, φ (cst c) = σ c` (a listed
   change).
6. **The κ rule** (E3; point 3 below).
7. **The answer is `integral` or a refusal** (v2, review M-1, option (b)). **`integral` means the
   identity `e = G′`** (R2), with no `φ` in the meaning. Rep's
   `φ` gives it: `(G.eval)′ = φ(D vG) = φ(ve) = e.eval`. This is the F3/E9 style the lead asked
   for in ADRs 0013 and 0015.
8. **The intended analytic model is assumption A1** (point 1 below). Every statement is about all
   `ExpLog` structures, as in ADR 0008. Non-vacuity is the formal model (K14, K20).
9. **The trig front end and producer are untrusted Python** (S4). The rewriting is
   `sin, cos, tan, cot, sec, csc → exp(±i·a)`, and `atanh, atan → log`. The antiderivative comes
   from Rubi's answer (the corpus) or SymPy. There are exact and numeric checks before writing, as
   ADR 0009's rule 3.

## Point 1: the `log(sin x)` model

**The model (spike §2.1, made precise).** Let `T` be the regular tower over `K = ℚ(i)` that the
checker computes for `e + G`. Let `D` be an open disc on which:
- every `exp` argument is holomorphic;
- every `log` argument is holomorphic and zero-free, with a chosen holomorphic branch.

Let `ρ` send `x ↦ z` and each generator to its function. Put
`L′ = ρ(LvlK K n) ⊆ Mer(D)`, `A′ = {a ∈ L′ holomorphic on D : exp∘a ∈ L′}`, `P′ = exp(A′)`,
`E = exp∘·`, and `Lg p =` the unique `a ∈ A′` with `exp a = p`.
- **(i)** These satisfy ADR 0008's seven `ExpLog` laws **iff `2πi ∉ L′`**. Uniqueness of `Lg`
  fails exactly when two logarithms in `A′` differ by `2πik ∈ L′`.
- **(ii)** `ρ` is a well-defined injective differential embedding, and the constants of `L′` are
  `ρ(K)`. By induction on the steps:
  - each generator's function is transcendental over the previous image, because otherwise a
    formal new constant appears (`t − v` for a log step, `tᵐ/z` for an exp step);
  - a constant `ρz` has `ρ(Dz) = 0`, so `Dz = 0` and `z ∈ K`.
- **(iii)** `2πi ∉ ℚ(i)`, because `π` is irrational. So the model is valid for every checked
  certificate, and `log(sin x)` (on a disc around `π/2`) and `e^{ix}` are both defined in it.

**Checked against Kolchin** (`~/sources-local/kolchin-differential-algebra-and-algebraic-groups.pdf`,
Ch. VI §5 "Examples", Exercises, printed pp. 407–408, PDF pp. 421–422; **page images viewed**, not
only OCR). Let 𝒞 be the constants of 𝓕.
- **Ex. 1(b) (primitives):** there is an `α` with the given derivative such that either `α` is
  transcendental over 𝓕 and the constants of `𝓕⟨α⟩` are 𝒞, or `α ∈ 𝓕`. Hint: "when α is algebraic
  of degree n replace α by n⁻¹ times its trace".
- **Ex. 2(b) (exponentials):** either transcendental with constants 𝒞, or algebraic of degree `n`
  with `αⁿ ∈ 𝓕`. Hint: "replacing α by an nth root of its norm".
- **Ex. 4 (Ostrowski [32a], Kolchin [21]):** if `α₁, …, αₙ` are algebraically dependent over 𝓕
  and the constants of `𝓕⟨α₁, …, αₙ⟩` are 𝒞, then a nontrivial 𝒞-combination of primitives lies
  in 𝓕 (a), or a nontrivial integer product of exponentials does (b).

**How (ii) uses it.** (ii) is the one-element case, with the trace and norm arguments of the hints.
It replaces Kolchin's hypothesis "the constants of `𝓕⟨α⟩` are 𝒞", which we cannot know for `L′`
in advance, by **regularity of the formal tower**. That is exactly ADR 0008's embedding lemma S3
(`extend_step`, "no hypothesis on `L`'s constants"), proved in `Risch/Build/Embed.lean` over `ℚ`.

**Decision:**
- **(ii) is planned:** K10 `extend_stepK`, ported from `extend_step` (its proof uses regularity
  only; S3).
- **The analytic facts are assumption A1, stated and not formalized:**
  - `Mer(D)` is a differential field;
  - holomorphic branches exist on small discs;
  - `exp∘a` is meromorphic for holomorphic `a`;
  - two logarithms differ by `2πik`;
  - `π` is irrational (`irrational_pi` in Mathlib).

  As ADR 0008's S7, the intended model is a separate future item. **No Lean statement assumes
  A1**: every claim quantifies over all `ExpLog` structures, and non-vacuity is the formal model
  (K14, K20), where `log(sin x)` and `e^{ix}` are both defined (the guards build such towers).
  A1 is only the bridge to "the functions you mean".
- **The real model** (ADR 0008's intended model on an interval) cannot host `e^{ix}`. Over `ℚ(i)`
  the intended model is the complex one; Rioboo's real form is presentation (spike §4.2).

## Point 2: the builder and constant factors

**No change is needed, and none is proposed.** ADR 0008's `decide` (a signed-off provenance body)
answers `gen` at `log u` when `u′/u` is not in the ℚ-span of the earlier `w`s. The new step is
`log (value of u)`, so `sin x = (θ² − 1)/(2iθ)` is the argument with its constant `1/(2i)` inside.
κ arises only when `u′/u` is in the span (a rewrite against earlier generators), as in
`log(sin x) + log(2·sin x)` (`logConst`, κ = 2) or `log(sin x) + log(−sin x)` (κ = −1). In those
the constant is genuinely a relation among the logs. **The relation can involve several logs, not
only a pair** (review L-1): `log(cos x) = log(θ + i) + log(θ − i) − ix − log 2`.
- **Machine-checked:** `bkind (.log sinE)` is `rep` and `run (.log sinE) (q 0)` reaches the
  identity check, and the three path tests build towers containing `log(sin x)`.
- **The producer prints each log part combined** (Rubi's `ArcTanh(z)` as `½·log((1 + z)/(1 − z))`,
  one log). Split over irreducible factors, as v1's corpus table wrote them for exposition, the
  log parts of R-log-364 and R-log-368 give a `κ = 2` relation with the integrand's `log(cos x)` or
  `log(sin x)`. The builder then reports (`logConst`, the review's run: 253.7 s and 268.0 s), and
  the run refuses. Both split forms are guards expecting that refusal (`TestsSplit.lean`); the
  combined forms answer `integral` (the review: 408.6 s and 646.4 s).
- **Corpus claim (v2):** with the producer's combined forms, **no `κ ≠ 1` relation among the logs
  of `e + G`** for the 21, which T5 checks with the Lean builder in S4. (v1 said "no two logs
  differing by a constant factor", which is not the condition.)

**What does need separate sign-off.** The `K` builder `visitOrderK`, `decideK`, `buildK` (CK,
generated) are new provenance bodies in the sense of ADR 0008's sign-off record. They fix which
true answer the run gives, and so where every cited sub-problem comes from (rule 9c). **They are
listed as P1–P3 for separate sign-off**, with their text changes from ADR 0008's (the substitution
table plus `ratOf ↦ constOfK`, `spanQ ↦ spanQK`, and the `cst` leaf in `freeVal`). Their body
equation is K15 (v1's K16, for reports, is removed in v2 with the report exit).

## Point 3: the κ rule over `ℚ(i)`

ADR 0008 v3 made a `logConst` report with `κ = −1` of kind `undefined`. If `E c = −1` with
`c ∈ A`, then `E(c + c) = 1`, so `2c = 0`, `c = 0`, and `E 0 = 1 ≠ −1`
(`ExpLog.neg_one_not_mem_P`).

**The same argument for any root of unity `κ ≠ 1`:** if `κᵐ = 1` and `E c = κ`, then
`E(m·c) = κᵐ = 1 = E 0`, so `m·c = 0` (by `Lg_E`), `c = 0`, and `κ = 1`. A contradiction.

**Over `ℚ(i)` the roots of unity are `±1, ±i`.**

**The rule (E3, a listed change to `checkReportK`):** the kind is `undefined` iff
`isRootOfUnityB (rouBound K) κ`, i.e. `κ ≠ 1` and `κᵐ = 1` for some `1 ≤ m ≤ 2·dim² + 2`.
- The bound covers every root of unity of a number field of degree `d`: an order-`m` root has
  `φ(m) ≤ d`, so `m ≤ 2d²`.
- **Soundness does not need the bound to be complete.** A missed root of unity leaves a
  `logConst` report whose claim holds vacuously, since the expression is defined nowhere.
- v1's K12 stated the `undefined` meaning; v2 moves it to F1 (below).

**Guards:** on the generated builder and checker (`bkind`), `κ = −1, i, −i` give `undefined` and
`κ = 2` gives `logConst`. `isRootOfUnityB` is checked on `±1, ±i, 2, 1 + i`. Mutants Q4 (no roots
of unity) and Q5 (ADR 0008's `κ = −1` only) are caught by 4 and 2 guards.

**v2 (review M-1, option (b)).** The run has no report exit, so the κ rule changes no M2-I answer:
every report on `e + G`, of any kind, is a refusal (guards: `κ = −1` and `κ = 2` both refused).
The rule stays in the generated checker (E3, CK's listed change), faithful to ADR 0008's text, for
full M2. Its statement, v1's K12 (`report_undefinedK`, with the argument above), is removed with
the report exit and moves to F1, with K13 and K16.

## Definitions for sign-off (Lean text: Appendix A)

| # | names | what | file |
|---|---|---|---|
| Tc1 | `LvlK.cst`, `IsRegularTowerK`, `TowerRelationK` | the constants inside a level; regularity over `K`; a new constant `a ∉ K` | T |
| Tc2 | `ConstCoords` (and instances for `ℚ`, `QF d`), `TowerK.theta`, `TowerK.rad`, `TowerK.w`, `flatQK`, `spanQK`, `combQK`, `radProdK` | ℚ-coordinates of `K`; ADR 0006's D1–D2 over `K`, flattening into all coordinates | T |
| Tc3 | `TowerCheckK`, `TowerRelationK.up`, `expWitnessK`, `stepTargetK`, `stepFromK`, `stepCheckK`, `checkTowerK` | ADR 0006's D3 over `K` (`LvlK.cst` for the rational casts) | T |
| E1–E2 | `ExprK` (`cst` leaf), `ins`, `post`, `subterms`, `children`, `eval` (with `σ`), `Defined`, `Cond`, `conditions`, `Cond.Holds` | ADR 0008's D1–D2 over `K` (`ExpLog` unchanged) | E |
| E3 | `isRootOfUnityB` | the κ rule's test | E |
| CK0 | `constOfK`, `rouBound` | the exact constant reader (replaces `ratOf`); the root-of-unity bound | CK |
| CK | `Ann`, `RepCertK`, `St`, `visitOne`, `walk`, `regularB`, `RepOutK`, `repOfK`, `ReportK`, `ReportCertK`, `ReportKind`, `ReportOutK`, `citable`, `checkReportK`, `IsRepK`, `ReportOutK.Holds` | ADR 0008's D3–D6 over `K`, **generated** (Appendix C) by the substitution table and the listed changes (below). v2: the report part (D5–D6: `ReportK` … `ReportOutK.Holds`) is not called by the run; it is generated with the rest and kept for F1 | CK |
| P1–P3 | `visitOrderK`, `decideK`, `buildK` | **provenance bodies, for separate sign-off** (point 2) | CK |
| — | `freeVal`, `powRatio`, `groupBases`, `logSig`, `elPos`, `genAt`, `liftK`, `dedupKeep`, `BuildOut` | the builder's untrusted helpers over `K` (not for sign-off, as ADR 0008's) | CK |
| R1 | `RepOutK.get`, `IntResultK`, `integrateK` | the answer (`integral` or `refused`; v2: no report exit) and the run on `e + G` | R |
| R2 | `IntResultK.Holds` | the meaning: `integral` ⇒ `e = G′`; refusals nothing | R |

**The generated part, and its gate.** `gen_ck.py` (Appendix C) reads ADR 0008's D3–D7 from
`Risch/Build/Check.lean` and `Builder.lean` and applies, counting every occurrence:

1. **The substitution table:**
   - `Expr ↦ (ExprK K)` and qualified `Expr.f ↦ ExprK.f`;
   - `Tower ↦ TowerK K`, `Step ↦ StepK K`, `Lvl ↦ LvlK K`, `Lvl.f ↦ LvlK.f`;
   - `combQ, radProd, spanQ, checkTower, ratOf ↦` their `K` versions;
   - the `K` suffix on the output names (`repOfK`, `checkReportK`, `buildK`, `visitOrderK`,
     `decideK`, `RepOutK`, `ReportK`, `ReportCertK`, `ReportOutK`, `RepCertK`, `IsRepK`);
   - an explicit `K` parameter on the `K`-dependent structures (`St`, `RepOutK`, `ReportK`,
     `ReportCertK`, `ReportOutK`, `BuildOut`).
2. **The listed text changes** (13 entries; each count printed and compared with the list
   below: `deriving Repr` is found 3 times, every other entry once):
   - the `cst` leaf's value (`LvlK.cst s.n c`, in `visitOne` and `freeVal`);
   - `κ, q : K` in `ReportK`;
   - `LvlK.cst` in `checkReportK`'s two identities;
   - **the κ rule** (`isRootOfUnityB (rouBound K) κ`);
   - `σ κ`, `σ q` in `ReportOutK.Holds`;
   - `IsRepK` with `σ` and `∀ c, φ (cst c) = σ c`;
   - `ReportOutK.Holds` with `σ`;
   - dropping `deriving Repr` (`Repr K` is not assumed).
3. **The counted substitution** `.eval S X ↦ .eval σ S X` (6; v2, review L-5: v1 applied it
   uncounted, followed by a no-op line, now removed).
4. **The `K` parameters** on `St`, `RepOutK`, `ReportK`, `ReportCertK`, `ReportOutK`, `BuildOut`
   (counted per name), and **dropping `ratOf`'s body** (replaced by CK0; counted).
5. **Docstrings (v2, review L-5; `DOC`, counted):** `κ, q ∈ K` in `ReportK`'s docstring and
   the root-of-unity rule there; `κ ∈ K` in `powRatio`'s and `visitOrderK`'s (P1). No code.

The script's full output (every count) is under "Commands run". **S2's gate** (T2) re-runs it
against the then-current ADR 0008 text, compares **each printed count** with that output, and
compares the result with the library's `Risch/BuildK/` files.

## Statements for sign-off (Appendix A, `R.lean`; all `sorry` in the draft)

| # | name | statement (informal) | plan |
|---|---|---|---|
| K1 | `flatQK_spec` | `Σ rⱼ vⱼ = 0` iff `r` is orthogonal to every flattened row | ADR 0006's `flatQ_spec` plus `ConstCoords` at level 0 |
| K2 | `spanQK_spec` | `spanQK` is exact (a solution is one; `none` means none) | ADR 0006's `spanQ_spec` |
| K3 | `structure_radicalK` | on a regular tower over `K`, `N·Dv = Du/u` gives `v + Σ rᵢθᵢ ∈ K`, `rᵢ ∈ ℚ` | **`cc_tower`** on the tower's own field (decision 4) |
| K4, K5 | `logDeriv_isDeriv_iffK`, `deriv_isLogDerivRadical_iffK` | the two step criteria as ℚ-span conditions | ADR 0006's, from K3 |
| K6, K7 | `stepCheckK_spec`, `checkTowerK_regular_iff` | the tower check over `K` is correct and never `failed` on a regular prefix | ADR 0006's, with K2, K4, K5 and Thms 5.1.1–5.1.2 over `K` (the trial's `RegularIffK`, compiled) |
| K8 | `isRegularTowerK_rat_iff` | at `K = ℚ`, regularity is today's | proved on the trial branch (3 lines) |
| K9 | `exists_baseK` | `X′ = 1` and any `σ` give the base embedding, `φ ∘ cst = σ` | ADR 0008's `exists_base`; `X` transcendental over `σ(K)` by K0 |
| K10 | `extend_stepK` | **the embedding lemma over `K`** (point 1's algebraic core) | ADR 0008's `extend_step` (regularity only) |
| K11 | `repOfK_sound` | Rep over `K`: a checked certificate gives a regular tower and, in every structure where `e` is defined, `φ` with `IsRepK σ` and `φ top = e.eval σ` | ADR 0008's `repOf_sound` with K7, K9, K10 |
| ~~K12~~ | ~~`report_undefinedK`~~ | **removed in v2** with the report exit (M-1); moves to F1 | — |
| ~~K13~~ | ~~`report_soundK`~~ | **removed in v2** with the report exit; moves to F1 | — |
| K14 | `towerModelK` | non-vacuity: the formal model on the tower's own field, `σ = cst` | ADR 0008's `towerModel`; `Lg`'s uniqueness from K3 |
| K15 | `buildK_rep_order` | body equation of P1–P3 | ADR 0008's `build_rep_order` |
| ~~K16~~ | ~~`buildK_report_order`~~ | **removed in v2** with the report exit (a report is a refusal, which cites nothing); moves to F1 | — |
| K17 | `integrateK_sound` | in every structure (char 0, `X′ = 1`) where `e`, `G` are defined, the answer holds (`integral`: `e = G′`) | K11 on `e + G` |
| K18 | `integrateK_elementary` | **the trivial corollary** (review L-2): `integral` ⇒ `HasElementaryIntegral L (e.eval σ S X)`, with `L` its own elementary extension; no content beyond K17. The Liouville-sense statement is F5 | K17 and `hasElementaryIntegral_of_eq_deriv` |
| K19 | `integrateK_build` | the run's certificate is the builder's (rule 9c) | unfold |
| K20 | `integrateK_nonvacuous` | an `integral` answer has a model where `e`, `G` are defined (the identity there is K17's) | K14 on `e + G` |

`[Algebra.IsAlgebraic ℚ K]` is a hypothesis of K9–K11, K17 and K18 (K0 needs it). It follows from
`[ConstCoords K]` (review L-3: an injective ℚ-linear map to `ℚ^dim`, so `K` is finite over `ℚ`;
the review's `constCoords_isAlgebraic`, 13 lines). **S1 derives the instance**; the statements keep
the hypothesis unchanged (redundant, harmless). Statements about the run only (K15, K19) and the
formal ones (K1–K8, K14, K20) do not take it.

## Corpus impact

Source: Rubi's exp and log files (`corpus/explog_excluded.json`: 33 trigonometric exclusions;
spike §3). Untrusted prototype `notes/research/adr18-trig-corpus.py` (the sub-agent's script,
`~/scratch/adr18/trig_corpus.py`, copied).
- **How it works:**
  - it rewrites each integrand and Rubi's antiderivative into exp/log form over `ℚ(i)` with
    unevaluated logs, so `log(sin x)` keeps its argument whole;
  - it verifies `G′ = f` symbolically (as a derivation in the generators) and numerically
    (30 digits, 3 complex points, relative residual < 1e-15);
  - it factors the new log terms over `ℚ(i)` and reports the coefficient field (**residue field**)
    and whether an argument needs `i` (**argument field**).
- **Controls:** 5 perturbed certificates are all rejected.

| id | integrand (Rubi) | generators | log part of `G` | residue field | argument field |
|---|---|---|---|---|---|
| R-exp-1097 | `E^(4x³)·x²·Cos[7x³]` | `e^{7ix³}`, `e^{4x³}` | none | — | — |
| R-exp-1124 | `Cos[3x]/E^x` | `e^{ix}`, `eˣ` | none | — | — |
| R-exp-1127 | `E^(3x)·Cos[5x]` | `e^{ix}`, `eˣ` | none | — | — |
| R-exp-1130 | `E^x·Cos[4 + 3x]` | `e^{i(3x+4)}`, `eˣ` | none | — | — |
| R-exp-1137 | `E^x·Sec[1 − E^x]³` | `e^{i(eˣ−1)}`, `eˣ` | ½·log(T + i) − ½·log(T − i)* | ℚ | **ℚ(i)** |
| R-exp-1182 | `E^(6x)·Sin[3x]` | `e^{ix}`, `eˣ` | none | — | — |
| R-log-282 | `Sin[Log[x]]²/x` | `x^i = e^{i log x}` | ½·log x | ℚ | ℚ |
| R-log-320 | `Cos[x]·Log[x] + Sin[x]/x` | `e^{ix}` | none | — | — |
| R-log-531 | `Sin[x Log[x]]·(1 + Log[x])` | `e^{ix log x}` | none | — | — |
| R-log-352 | `Cos[x]·Log[(1 − Cos[2x])/2]` | `e^{ix}` | none | — | — |
| R-log-354 | `Cot[x]/Log[E^Sin[x]]` | `e^{ix}` | none (`G = −csc x`) | — | — |
| R-log-355 | `Log[Cos[x]]·Sec[x]²` | `e^{ix}` | none | — | — |
| R-log-356 | `Cot[x]·Log[Sin[x]]` | `e^{ix}` | none | — | — |
| R-log-357 | `Cos[x]·Log[Sin[x]]·Sin[x]²` | `e^{ix}` | none | — | — |
| R-log-359 | `Tan[x]/Log[Cos[x]]` | `e^{ix}` | −log(log(cos x)) | ℚ | ℚ |
| R-log-362 | `Log[Cos[x]]·Tan[x]` | `e^{ix}` | none | — | — |
| R-log-363 | `Log[Cos[x]]·Sin[x]` | `e^{ix}` | none | — | — |
| R-log-364 | `Log[Cos[x]]·Cos[x]` | `e^{ix}` | log(T + i) − log(T − i)* | ℚ | **ℚ(i)** |
| R-log-366 | `Log[Sin[x]]·Cos[x]` | `e^{ix}` | none | — | — |
| R-log-368 | `Log[Sin[x]]·Sin[x]³` | `e^{ix}` | −⅔·log(T + 1) + ⅔·log(T − 1)* | ℚ | ℚ |
| R-log-370 | `Log[Sin[x]]·Csc[x]²` | `e^{ix}` | none | — | — |

(`T` is the table row's first generator.) \* The log part is shown **split over irreducible
factors**, for the residue and argument fields only. The producer prints it **combined**, as
Rubi's `ArcTanh` (one log; the prototype's `G_exp` does). Split, R-log-364 and R-log-368 are refused
(a `κ = 2` relation; point 2 and `TestsSplit.lean`); R-exp-1137 split was not run to completion by
the review (its run ended with no output), so its split behaviour is unverified. The log terms of `log(sin x)` and `log(cos x)` already in
the integrand's field appear polynomially in `G` and are not counted as new.

- **21 of 21 verified** (largest relative residual 3.9e-30).
- **Residue fields:** the 5 with a log part all have residue field `ℚ`; no entry needs `i` in a
  residue. Two need `i` in a log **argument** (`ArcTanh(sin ·)`: `log((T + i)/(T − i))`). So
  `K = ℚ(i)` is needed for the tower (every entry has `e^{ix}`) and for those two arguments, but
  not for any residue.
- **R-log-282** has a second valid form, `−(i/2)·log θ` with `θ = x^i`. The producer uses `½·log x`.
- **R-log-354:** `Lg(E(sin x)) = sin x` (ADR 0008's `Lg_E`), so the integrand is `cos x/sin²x`.
  Rubi's own answer is degenerate (it divides by `sin x − log(e^{sin x}) = 0`); the producer uses
  `G = −csc x`. Recorded as a Rubi-comparison oddity, not a difference.
- **Already in Lean (Appendix B, the run on the draft):** R-log-356, R-log-366 and R-exp-1124 answer
  `integral`. **The review** ran 7 more through the draft's run (`Probe/C0`–`C9`, outside this
  ADR's tests), all `integral`, log parts combined: R-log-364 408.6 s, R-log-368 646.4 s, R-exp-1137
  394.8 s, R-log-359 60.4 s, R-log-282 20.2 s, R-log-370 12.4 s, R-log-355 12.0 s (3.25–3.39 GB).
  So 10 of the 21 have a Lean run giving `integral`; the other 11 have the prototype's and the
  review's independent mpmath checks (`corpus_check21.txt`).
- **Not reached:** the 11 Rubi-special entries (367, 598–602, 605–609; full M2), and `log(sin √x)`
  (algebraic).
- **Rule 14:** refusal → `integral` only, for Rubi-elementary entries. No flip.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox |
|---|---|---|---|
| **S0** | this draft; checklist; review; **sign-off**, with P1–P3 separately | v2: 1,275 (draft 1,103 + tests 172) | — |
| **S1** | `Risch/TowerK/`, `Risch/StructureK/` (Tc1–Tc3 verbatim; K1–K8; K3 by `cc_tower`; the trial's `RegularK`, `RegularIffK`; v2: the instance `Algebra.IsAlgebraic ℚ K` from `ConstCoords`, the review's proof with attribution); `Test/TowerKChecks.lean`; the statements in `Test/M2ISignedOff.lean` | 900–1,600 | **3 days** |
| **S2** | `Risch/BuildK/` (E1–E3, CK generated by the script; P1–P3); K9–K11, K14, K15 (ADR 0008's proofs over `K`: Embed, Rep, Model, Order; v2: Reports is not ported, K12, K13, K16 being removed) | 800–1,700 | **3 days** |
| **S3** | `Risch/M2I/` (R1–R2; K17–K20); Appendix B as `Test/M2IChecks.lean`, `TestsSplit.lean` as two files, one guard each (373.5 s together in the draft, so about 190 s each, under the 300 s default) | 200–500 | **1 day** |
| **S4** | the trig front end and producer (`scripts/trig_frontend.py`, from the prototype, log parts combined; `ExprK` printing); the 21 entries run one per file under the 300 s default (proclimit), each answer, time and peak memory **recorded** (corpus results and the build log); entries over 300 s stay in the record only, and a **sample** of those under it becomes `Test/M2ICorpus*.lean` guards, as for Sq (the lead, 2026-11-11); README; build log | 300–500 (+ Python 600–1,000) | **2 days** |

- **Total Lean: 2,200–4,300 lines (v1: 2,400–4,600; the spike's 2,500–5,000); caps sum to 9
  working days** (the spike's 7–11).
- **Calibration:** ADR 0015 built 475 lines in about half a day, with half its proofs from its
  review. ADR 0008's proofs (about 2,000 lines) are the template for S2, and the trial measured
  10–12% hand edits for ℚ-dense files.
- **Stop triggers:**
  - **T0.** No library code before sign-off (P1–P3 included).
  - **T1 (signed-off ℚ code).** Any edit to an existing file under `Risch/` other than
    `Risch.lean`'s imports: stop and report.
  - **T2 (the generated part).** `gen_ck.py` against the then-current ADR 0008 text must print
    the same counts as signed off, line for line (the full output under "Commands run"). Any
    other difference stops S2.
  - **T3 (a false statement).** If any of K1–K20 is false as stated, stop and report the
    counterexample.
  - **T4 (`cc_tower`).** If K3 needs more than `cc_tower` and the regularity hypothesis (e.g. a
    hypothesis on `cc_tower`'s `htr` that the tower's own field does not give), or passes 600
    lines, stop and compare with porting ADR 0006's descent.
  - **T5 (the corpus).** Stop on any `integral` for a Rubi-special entry (rule 14). Stop if the Lean
    builder reports on any of the 21 with the producer's combined log parts (a refusal), or fewer
    than 21 `integral` answers (the prototype's count; entries over 300 s count by their recorded
    run).
  - **T6 (memory, time).** Each new test file's time and peak memory before gating (6,144 MB);
    anything under the lock gets `timeout 900`. The draft's tests take 94.5 s (`Tests.lean`) and 373.5 s (`TestsSplit.lean`, two guards). **The review
    measured single entries at 12–646 s** (R-log-368 combined: 646.4 s), so S4 runs one entry per
    file and records those over the 300 s default instead of gating them (S4 row).
  - **T7 (scope).** `notElementary` over `K`, transcendental constants, algebraic steps,
    formalizing A1: refuse, never extend this ADR.

## Build log (S1–S4, 2026-11-11; branch `m2i-build`)

**Commits** (each stage separate): S1 `ee5b9ef` (Tc1–Tc3, `T.lean` verbatim, header only), `430212a`
(the instance, review L-3), `c18b811` (`RegularK`, `RegularIffK`, K8), `b371a40` (S1 tests),
`91fa05c` (imports), `fb3fe51` (K1–K7); S2 `4b4942d` (E1–E3, CK, P1–P3), `915b3a8` (K9–K11, K14,
K15); S3 `3421511` (R1–R2, K17–K20), `3f602a6` (S3 tests); S4 `b636463` (front end, runner),
`2d3d142` (corpus, guards).

**Lines** (Lean library; plan in the Stages table):

| stage | files | lines | plan |
|---|---|---|---|
| S1 | `TowerK/Check` 296, `TowerK/Algebraic` 29, `StructureK/CCBridgeK` 313, `Statements` 394, `RegularK` 82, `RegularIffK` 98 | 1,212 | 900–1,600 |
| S2 | `BuildK/Expr` 121, `Check` 486 (generated), `Embed` 140, `Walk` 564, `Model` 285, `Rep` 279, `Order` 45 | 1,920 | 800–1,700: **over by 220** (`Walk`, support for K11 only, is ADR 0008's walk machinery ported whole) |
| S3 | `M2I/Run` 69, `Sound` 112 | 181 | 200–500 |
| S4 | no library code; tests below | 0 | 300–500 (the tests: 239) |
| total | | **3,313** | 2,200–4,300 |

Python (S4): `scripts/trig_frontend.py` 670 and `scripts/run_trig_corpus.py` 398, 1,068 (plan
600–1,000: over by 68); `scripts/gen_buildk.py` 133 (S2: Appendix C's `gen_ck.py`, paths and header
only changed).

**Stop triggers.** None fired.
- T1: no existing file under `Risch/` edited (only `Risch.lean`'s imports).
- T2: `gen_buildk.py` printed the signed-off counts line for line; `Check.lean`'s bodies are
  byte-identical to Appendix C.
- T3: K1–K20 (K12, K13, K16 removed) proved as stated; the text between `theorem` and `:=` is
  unchanged (`Test/M2ISignedOff.lean`, all 17, with a negative control that fails).
- T4: K3 by `cc_tower` on the tower's own field (`CCBridgeK`, 313 lines, under 600).
- T5: 21 of 21 `integral` with combined log parts; no Rubi-special entry produced or run.
- Axioms: all 17 statements and the instance depend only on `propext`, `Classical.choice`,
  `Quot.sound`. `lake build Risch` green; `check_imports.py` passes.

**Proof deviations from the plan** (proofs only; no statement changed):
- **K14** (`towerModelK`): `Lg`'s uniqueness by a direct argument, not via K3. The last nonzero
  coefficient `kⱼ` of a constant `Σ kᵢθᵢ` (log step) puts `tⱼ` in the level below
  (`LvlK.t_ne_up`); for an exp step, `∏ ρᵢ^{kᵢ} = c` puts `tⱼ^{kⱼ}` there (`t_zpow_ne_upK`).
- **K15** (`buildK_rep_order`): by induction on `buildK.go` (the accumulator plus the positions
  still to visit stay fixed). ADR 0008's `build_spec` is not ported: no totality over `K`.
- **K9** (`exists_baseK`): K0 makes `σ(K)` constant, so `L` is a differential `K`-algebra with
  the zero derivation on `K`; `X` is transcendental over `K` by `s3_log_core`, and the embedding
  is `exists_fracLift`.
- **K10** (`extend_stepK`): ported from `extend_step`; the new constants `t − v` and `tᵈ/a`
  contradict regularity over `K`.
- **K19** (`integrateK_build`): `unfold integrateK; dsimp only; split`. **K20**
  (`integrateK_nonvacuous`) sits under `set_option linter.unusedVariables false in` (the
  signed-off statement names a hypothesis its proof does not use).
- Support lemmas over `K` carry a `K` suffix or the `Risch.M2I` namespace (no clash with
  `Risch.TowerK`'s).

**Tests (T6)**, each measured under `flock ~/scratch/ci-local/lock timeout 900` with
`/usr/bin/time -f "%e s %M KB" lake env lean` (cap 6,144 MB; 300 s default):

| file | guards | time | peak RSS |
|---|---|---|---|
| `Test/TowerKChecks.lean` | 10 | 3.38 s | 3.27 GB |
| `Test/M2IChecks.lean` | 33 | 93.62 s | 3.29 GB |
| `Test/M2ISplit364.lean` | 1 | 185.50 s | 3.29 GB |
| `Test/M2ISplit368.lean` | 1 | 192.76 s | 3.28 GB |
| `Test/M2ICorpus1.lean` | 6 | 46.16 s | 3.20 GB |
| `Test/M2ICorpus2.lean` | 6 | 49.0 s | 3.20 GB |
| `Test/M2ICorpus3.lean` | 1 | 57.94 s | 3.24 GB |
| `Test/M2ICorpus4.lean` | 5 | 37.58 s | 3.24 GB |

`Test/M2ISignedOff.lean` checks the statements (no guards).

**Corpus (S4)**, one entry per run, under the lock, proclimit 300 s and 6,144 MB
(`corpus/TRIG_RESULTS.md`): **21 of 21 `integral`**. 18 finished under the default (5.1–56.5 s).
3 are over it and stay in the record only: R-exp-1137 344.5 s, R-log-364 358.8 s, R-log-368
613.6 s (re-run once at 900 s). Peak RSS about 4.0 GB per run (4,006–4,011 MB) (the proclimit session, `lake`
included). The producer's own tests were run by hand (ADR 0011):
- `trig_frontend.py --selftest`: 98 cases (18 honest, 80 negative), PASS. The negatives include
  a forgery `G + h` with `h′` vanishing at the numeric points (caught only by the exact check) and
  `G + log(2 sin x) − log(sin x)` (caught by the log-relation flag). The review's split forms of
  R-log-364/368 are flagged.
- `run_trig_corpus.py --selftest`: 14 cases, PASS (it found and fixed a duplicated row counting
  towards 21).

**Deviations and corrections:**
- Commit `b371a40`'s message says "11 guards"; `Test/TowerKChecks.lean` has **10**. The message
  stays (pushed); this is the correction.
- The three 900 s re-runs used `timeout 960` inside the flock (proclimit's 900 s plus 60 s), not
  the literal `timeout 900`.
- SymPy's parser normalizes some arguments (`sec(1 − eˣ)` printed as `sec(eˣ − 1)`); the same
  function, and the producer compares `e` with Rubi's integrand numerically.
- R-exp-1137's split log parts (Lean's answer on them) remain unverified, as point 2 says.

## Questions for the lead (v1), decided at sign-off (2026-11-11)

The lead signed off the ADR as drafted, so each question takes its proposed answer. The lead
named A1 explicitly ("A1 stays a stated assumption").

1. **New files beside the ℚ ones (decision 1), or generalize ADR 0008 in place?** Proposed: new
   files. In-place generalization would touch ADR 0014/0017's routing (another session's active
   work) and the ℚ statements' text.
2. **The certificate as an expression `G` (decision 2).** Proposed. The alternative, an element of
   the computed tower, needs the producer to replicate the builder.
3. **A1 as a stated assumption**, with the algebraic core proved (K10) and the analytic model a
   future item like ADR 0008's S7? Proposed: yes.
4. **P1–P3 (the `K` builder's provenance bodies): sign off with the ADR, or after S2** (when their
   body equation K15 is proved)? Proposed: with the ADR, as ADR 0008's were. **Signed off with the
   ADR** (P1–P3's text changes in v2 are docstrings only: `visitOrderK`'s `κ ∈ K`).

## Follow-ups

- **F1 (full M2: what it would add; the lead's "not yet").**
  - The run `risch` over `K` (Exp, Run, P11b, B1; about 39,000 tower-touching lines) gives
    `notElementary`/`unknown` for the 11 Rubi-special trig entries. Expected: some
    `notElementary`; `unknown` stays possible (P11b is not complete with exponentials).
  - It also gives a decision procedure for exp/log integrands over `K` without a producer.
  - **Cost (spike):** 12–20 working days after M2-I's S1–S2, about 60 restated statements, the
    certificate language over `K` (S14 logs, `RootSumG`), and 4 restated P11b provenance bodies.
  - It would also unify M2-I's duplicated `K` files with the ℚ ones.
  - **v2: the report exit over `K`** (review M-1). M2-I refuses every report on `e + G`. Full M2
    would answer reports, and then needs them **from `e` alone** (the review's option (a): build
    `e` first, report there with `checkReportK e w`, and refuse a report on `e + G`), with v1's
    statements over `K`: K12 `report_undefinedK` (the root-of-unity rule, point 3's argument),
    K13 `report_soundK`, K16 `buildK_report_order`, and the body equation
    `integrateK e G = .report w o h → checkReportK e w = .ok o`.
- **F2.** The analytic model (A1) as its own ADR, with ADR 0008's S7 (the real model).
- **F3.** Real-form output (Rioboo) as untrusted presentation, checked numerically.
- **F4.** Lemma-map rows for ADR 0018's statements, with the existing lemma-map follow-up for ADRs
  0009–0016.
- **F5 (the Liouville-sense statement; review L-2).** "∫e is elementary over the field of `e`":
  `e`'s own tower as the base field, `e + G`'s regular tower as the elementary extension over it.
  K18 is the trivial corollary (`L` its own extension); this would be the substantive one.
- **F8 (the split tests' margin; lead, 2026-11-13).** `Test/M2ISplit364.lean` and
  `Test/M2ISplit368.lean` take 185.5 s and 192.8 s alone (S3), about two thirds of the 300 s
  default. Under load they time out: ADR 0021 S1's gate (record `1b3c0ef…`, 2026-11-13, `Busy:
  yes`, the owner's inference jobs) failed only on them, timeouts at 300.1 s in the parallel
  phase; the passing re-run (`87acc50`, quiet machine) took 218.0 s and 227.9 s there.
  **Resolved (lead, 2026-11-13):** both files moved to `scripts/run_tests.py`'s `TIMED` tier with
  300 s limits, so they run one at a time after the parallel phase, as their times alone were
  measured.
- **F7 (the corpus extension; lead, 2026-11-11).** The untrusted triage of Rubi's trig files
  (`sources/rubi-trig/`, `notes/research/rubi-trig-triage.md`) put 363 parameter-free entries
  within M2-I's reach. Through `integrateK` with the S4 producer (`scripts/run_trig_corpus2.py`,
  `corpus/TRIG2_RESULTS.md`): **350 `integral`, 3 refused, 10 without an answer within 900 s.**
  - **The `expPair` limitation costs 3 entries** (recorded, no builder ADR; the lead): the builder
    over `K` does not introduce a common exp generator when two arguments are in a non-integer
    ratio (`2ix`, `3ix`) and none divides the others. ADR 0014 did the analogue over `ℚ` by
    substitution.
  - **Tests:** a sample of 40 entries in `Test/M2ITrig01`–`06.lean`, one or two files per Rubi
    section. The rest (304 more under 300 s, the 6 slow ones, and the 10 without an answer, for a
    longer run) are for the compiled routed check, extended with a path filter on the M2-I code
    (`Risch/M2I/`, the `K` builder, the data), like `routecheck`. That extension is a CI change:
    it is to be proposed with measured compiled times for the lead's sign-off, after the gate
    restructure lands.
- **F6 (the three slow entries; lead, 2026-11-11).** R-exp-1137, R-log-364 and R-log-368
  (over the 300 s default, record only) are candidates for the compiled routed check, once it
  exists (`notes/p14-slow-inputs.md`).

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `e` | `integrateK` | problem data | the joint expression `e + G`, its subterms, every position |
| `G` | `integrateK` | **witness** (the antiderivative) | its subterms and values in the computed tower; the identity `D vG = ve` |
| the builder's certificate (visits, `gen`/`rw` witnesses) | `buildK` → `repOfK` | witness (internal; the builder's, by K19) | every value, every step, every rewrite identity, regularity (`checkTowerK`) |
| a builder report on `e + G` | `buildK` | v2: **not an output**: the run refuses (M-1). The report can be caused by `G`, so nothing cites it | — |
| `K`, its `ConstCoords` instance | type parameter | witness side (decision 1 of ADR 0015, *our reading*): every statement holds for every `K` | — |
| `σ` | the meaning | universally quantified | — |

No problem data is supplied by a witness. **Cited sub-problems: none** (v2). `integral` cites
nothing beyond `e` and `G` themselves, and refusals cite nothing. v1's report exit cited a position
of `e + G`, and the review found it could be `G`'s choice (M-1); option (b) removed it.

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | test |
|---|---|---|
| `K = ℚ` | the run works over `ℚ` (`∫ 1/x = log x`: `integral`); regularity agrees with today's (K8) | guard; K8 proved on the trial |
| the zero integrand, `G = 0` | `integral` | guard |
| `G = 0` for a nonzero integrand | refused (identity fails) | guard |
| an undefined integrand (`1/0`) | v2: refused (v1: `undefined` report); the checker's kind is `undefined` | two guards |
| **a degenerate witness `G = 1/0`** for a defined `e = cos x` (review M-1, witness 1) | v2: refused (v1: `report undefined`, about `G`'s sub-problem) | guard; honest control `G = sin x`: `integral` |
| **a witness adding a relation**: `e = log(−sin x)`, `G = 0·log(sin x)` (M-1, witness 3) | v2: refused (v1: `report undefined`) | guard; honest control `G = 0`: reaches the identity check |
| a lone `log(sin x)` (constant factor inside) | a generator, no report (point 2) | two guards (`bkind`, `run`) |
| `κ = −1, ±i` | checker kind `undefined` (point 3); the run refuses | three `bkind` guards; a `run` guard (`κ = −1`) |
| `κ = 2` | checker kind `logConst`; the run refuses | `bkind` and `run` guards |
| a log part split over irreducible factors (R-log-364, R-log-368) | a `κ = 2` relation among three logs: refused (review L-1) | two guards (`TestsSplit.lean`) |
| a forged span answer (`stepFromK` with a wrong `r`) | `failed` (the identity is decided) | guard; kills Q3 |
| the coordinate trap (`exp((1+i)x)`, then `exp(x)`) | regular (all coordinates); projection on `1` alone would give `failed` | guard; kills Q1 |
| irregular towers (`log θ`; `exp(2ix)` over `θ`) | `relation` | two guards |
| characteristic `p`; the zero derivation | out (`CharZero`; `X′ = 1`), as ADR 0008 | — |
| `K` not algebraic over `ℚ` | **cannot occur** (v2, review L-3): the run needs `[ConstCoords K]`, an injective ℚ-linear map to `ℚ^dim`, so `K` is a number field. The semantic statements' `[Algebra.IsAlgebraic ℚ K]` is redundant (S1 derives the instance) | the review's `constCoords_isAlgebraic` (13 lines, standard axioms); S1 |
| `d` a square | no `Field (QF d)` (its `Fact` cannot be built), as M1 | — |
| **outside the call-site shape**: K17 for any `G`, not only the producer's | the generality holds: the identity is decided for any `G` | the forgeries |

### 3. Honest-input controls (every reject exit)

| exit | honest input not rejected |
|---|---|
| refused (identity fails) | R-log-356, R-log-366, R-exp-1124 (the producer's `G`s) and `cos x` with `G = sin x` answer `integral` |
| refused (a report on `e + G`; v2) | the lone `log(sin x)` and the path tests build with no report; `e = log(−sin x)` with `G = 0` reaches the identity check; the combined log parts of R-log-364/368 answer `integral` (the review's runs; S4 records them) |
| `checkTowerK` relation | `T1` (`e^{ix}`) and `T4` (the coordinate trap) are regular |
| checker kinds (`bkind`, kept for F1) | `κ = 2` is `logConst`, not `undefined`; `isRootOfUnityB` false on `1, 2, 1 + i` |

### 4. No unstated signatures

Every function has a statement:
- `flatQK`/`spanQK` (K1, K2); `stepFromK`/`stepCheckK`/`checkTowerK` (K6, K7);
- `ExprK.eval`/`Defined` (through K11–K14, K17); `repOfK` (K11, K14);
- `buildK`/`visitOrderK` (K15);
- `integrateK`/`Holds` (K17–K20); `constOfK`: called by the builder only, and the checker
  re-decides every `κ` and `q` it reads, so no statement needs it (v2: its re-checks are
  redundant, Q9/Q13 equivalent; mutation controls); `isRegularTowerK` (K8).
- **v2: not called by the run, no statement in this ADR:** the generated report checker
  (`checkReportK`, `ReportOutK.Holds`), `isRootOfUnityB` (E3) and `rouBound`. They are kept, as
  generated and guarded, for F1, where K12, K13 and K16 state them. None is a stage of M2-I.

### 5. Path coverage

`integrateK`'s exits (v2) are `integral` and `refused` (a builder report on `e + G`, a builder
failure, a checker error, a missing value, the identity failing). Each is reached by a guard,
except a builder failure (`failed`, internal) and a checker error, which ADR 0008's totality
excludes on `ℚ` (its S5). Over `K` they are refusals that claim nothing.

**End-to-end path test:** R-log-356, `∫ cot x·log(sin x)`.
- The front end's shape is `cot x = i(θ + θ⁻¹)/(θ − θ⁻¹)` and `sin x = (θ − θ⁻¹)/(2i)`.
- The producer's `G` is `½·log(sin x)²`.
- The run builds `e + G` over `ℚ(i)`: `θ = e^{ix}` (gen), `e^{−ix}` (a rewrite, `θ⁻¹`),
  `log(sin x)` (gen, its constant inside). It checks regularity over `K` and decides `G′ = e`.
- The answer is `integral`.

The README has no claim about trig integrands yet (S4 writes it). *Build:* written in S4 ("What is
proved", the M2-I bullet; checked against K17/K18 and `corpus/TRIG_RESULTS.md`).

### 6. Stand-ins

The three path tests' `G`s are hand-written in `ExprK` (Rubi's antiderivatives in exp form; the
prototype verifies the same `G`s). S4 re-runs them with `scripts/trig_frontend.py`'s output
before signing off completeness. The trial's `RegularK`/`RegularIffK` are stand-ins for S1's
library files.

*Build:* both stand-ins are retired. S1 made `RegularK`/`RegularIffK` library files. S4 ran
R-log-356, R-log-366 and R-exp-1124 with the producer's own `G`s (`scripts/trig_frontend.py`):
all three answer `integral` (`Test/M2ICorpus1.lean`, `Test/M2ICorpus2.lean`, `Test/M2ICorpus4.lean`).
`Test/M2IChecks.lean` keeps the hand-written `G`s as the signed-off Appendix B.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a `K`-coefficient projected on `1` only (lost coordinates) | v2 (review L-4): extra span solutions, each re-decided, so `failed` (a refusal): a completeness loss only | `flatQK_spec`, `spanQK_spec`, `stepCheckK_spec` |
| a non-linear or wrong coordinate map, or an incomplete solver | a false `none`, hence an irregular tower declared regular (v2, review L-4; mutant Q11) | `flatQK_spec` (⇒), `spanQK_spec`, `checkTowerK_regular_iff` |
| the structure theorem over `K` applied with `c ∉ K` or `r ∉ ℚ` | a regular tower declared irregular, or the converse | `structure_radicalK`, `stepCheckK_spec` |
| an irregular tower over `K` accepted | `Lg` not unique; Rep vacuous | `checkTowerK_regular_iff`, `repOfK_sound` |
| a constant leaf read through the wrong embedding | an identity about another integrand | `repOfK_sound` (through `IsRepK`'s constants conjunct), `exists_baseK` |
| the embedding fails to extend over `K` (an algebraic generator value) | Rep false in some structure | `extend_stepK`, `repOfK_sound` |
| a report on `e + G` caused by the witness `G` (v2, review M-1) | an answer about a sub-problem `G` chose (rule 9c) | `IntResultK` (no report constructor), `integrateK_sound` (refusals claim nothing) |
| a rewrite through `κ ≠ 1` | a false value | `repOfK_sound` |
| the integral identity skipped or reversed | `integral` for a wrong `G` | `integrateK_sound` |
| `integral`'s meaning vacuous (no structure where `e`, `G` are defined) | a claim true for want of models | `integrateK_nonvacuous`, `towerModelK` |
| the run's tower not the builder's (a chosen tower) | an answer about a chosen sub-problem (rule 9c) | `integrateK_build`, `buildK_rep_order` |
| the ℚ results changed | a regression | `isRegularTowerK_rat_iff` (and T1: no ℚ file edited) |
| the corollary not tied to the meaning | `HasElementaryIntegral` without the identity (v2: K18 is the trivial corollary, L-2) | `integrateK_elementary` |

`check_failure_sites.py` output (v2, on the concatenated draft `T + E + CK + R`):

```
ok   row a `K`-coefficient projected on `1` only (lost coordinates): flatQK_spec, spanQK_spec, stepCheckK_spec
ok   row a non-linear or wrong coordinate map, or an incomplete solver: flatQK_spec, spanQK_spec, checkTowerK_regular_iff
ok   row the structure theorem over `K` applied with `c ∉ K` or `r ∉ ℚ`: structure_radicalK, stepCheckK_spec
ok   row an irregular tower over `K` accepted: checkTowerK_regular_iff, repOfK_sound
ok   row a constant leaf read through the wrong embedding: repOfK_sound, IsRepK, exists_baseK
ok   row the embedding fails to extend over `K` (an algebraic generator value): extend_stepK, repOfK_sound
ok   row a report on `e + G` caused by the witness `G` (v2, review M-1): IntResultK, integrateK_sound
ok   row a rewrite through `κ ≠ 1`: repOfK_sound
ok   row the integral identity skipped or reversed: integrateK_sound
ok   row `integral`'s meaning vacuous (no structure where `e`, `G` are defined): integrateK_nonvacuous, towerModelK
ok   row the run's tower not the builder's (a chosen tower): integrateK_build, buildK_rep_order
ok   row the ℚ results changed: isRegularTowerK_rat_iff
ok   row the corollary not tied to the meaning: integrateK_elementary
failure-site check passed (13 rows, draft /home/claude/scratch/adr18/Draft.lean)
exit=0
```

Negative control (`integrateK_sound` replaced by `integrateK_bogus` in the M-1 row of a copy; the row's
other name, `IntResultK`, is a definition, not a lemma):

```
FAIL row a report on `e + G` caused by the witness `G` (v2, review M-1): names no theorem/lemma of the draft; undeclared: integrateK_bogus
exit=1
```

### Mutation controls (Appendix B's guards against mutants of the new and changed code)

`~/scratch/adr18/mutate.py`, v2 (review M-2). Each mutant is applied to a **fresh copy** of the
draft with an empty build directory, so no mutant reads another's `.olean`. The copy is compiled
`T → E → CK → R → Tests`, each compile under `flock ~/scratch/ci-local/lock timeout 900`.
`TestsSplit.lean` is not compiled for mutants: it takes 373.5 s, and no mutant targets only its
path. (v1's harness restored the mutated file without rebuilding it, so later mutants were
compiled against an earlier mutant's `.olean`, and v1's counts for Q5–Q10 were inflated.)

| mutant | what | guards failing (v2 `Tests.lean`) | controls |
|---|---|---|---|
| Q1 | flatQK keeps only coordinate 0 (projection on 1) | 23 | K7's ⇐ (completeness; L-4) |
| Q2 | checkTowerK: every step regular | 2 | K7 |
| Q3 | stepFromK: log relation without the identity check | 1 (the forged-span guard: **KEEP**) | K7 |
| Q4 | isRootOfUnityB always false | 4 | E3 (checker kinds, F1's K12) |
| Q5 | the κ rule of ADR 0008 only (κ = −1) | 2 | E3 (F1's K12) |
| Q6 | the constant leaf's value is 0 | 11 | K11 |
| Q7 | integrateK skips the identity | 5 | K17 |
| Q8 | integrateK checks the swapped identity | 5 | K17 |
| Q9 | **(builder)** constOfK without the level-0 re-check | **0: equivalent** (below) | — |
| Q10 | **(builder)** decideK rewrites through κ ≠ 1 | 7 | K15 / P2 (which answer); `visitOne` refuses the wrong rewrite |
| Q11 | (review) a non-linear coordinate row (squared) | 19 | K1's ⇒, K7's ⇒ (soundness; L-4) |

**10 of 11 caught; Q9 is equivalent.** Statement-level:
- Q1 makes K7 false in its ⇐ direction only (a regular tower gets `failed`). Q2 and Q3 make it
  false outright. **Q11** makes it false in its ⇒ direction: a false `none` declares an irregular
  tower regular (T3 at line 65 of `Tests.lean`).
- Q4 and Q5 change only the checker's report kinds. Since v2 these are not answers (M-1), so the
  mutants control E3 for F1, not any M2-I statement.
- Q6 makes K11 false.
- Q7 and Q8 make K17 false. They need `sorry` in the proof field, so the axiom check catches them
  first.
- **Q9 and Q10 are builder mutants** (review M-2). They change which answer the run gives
  (K15, P1–P3), not K11: the checker re-decides every `κ` and `q` it reads, and `visitOne` refuses
  Q10's wrong rewrite.
- **Q9 (and the review's Q13) are equivalent.** `Frac` holds reduced fractions: the denominator
  is monic and coprime to the numerator (`RatFn.IsReduced`), and reduced representatives are
  unique (`Frac.toRF_injective`).
  - When `constOfK`'s guard holds, the numerator and the denominator have degree 0. A monic
    denominator of degree 0 is `1`, so `v = C a` with `a = num.coeff 0`, and `c = a / 1 = a`.
  - Then `LvlK.cst 0 c` and `v` denote the same rational function, so they are equal: the
    re-check succeeds whenever it is reached.
  - At level `n + 1` the same holds, with the recursive reading and
    `LvlK.cst (n + 1) = LvlK.up ∘ LvlK.cst n`.

  This argument is on paper, not machine-checked. Nothing relies on the re-checks, so v2 drops
  the claim "exact: re-checked" from CK0 (its docstring and checklist item 4) and keeps them as
  defensive code.

## Commands run (2026-11-11; v2)

All in `~/scratch/wt-adr18` (branch `adr18-m2i`; `lake build Risch`, 3145 jobs). Lean runs of the
tests and mutants are under `flock ~/scratch/ci-local/lock timeout 900`.
- `~/scratch/adr18/mk.sh T E CK R Tests` (`lake env lean --root … -o …`; `v2_tests.out`):
  - **T** 2.53 s, 3.52 GB; **E** 2.09 s; **CK** 2.56 s;
  - **R** 2.11 s, **17 `sorry`** (K1–K20 less K12, K13, K16);
  - **Tests** 94.5 s, 3.51 GB, **all 33 guards pass** (exit 0 for every module).
- `~/scratch/adr18/mk.sh TestsSplit` (`v2_split.out`): 373.5 s, 3.47 GB, both guards pass.
- `~/venvs/risch/bin/python -I ~/scratch/adr18/gen_ck.py` (`gen_ck.out`, the **full output**: the
  gate's counts, review L-5; `CK.lean` differs from v1's in docstrings only, by `diff`):

  ```
     2  \bExpr\.(eval|exp|log|x|cst|add|mul|neg|inv|zpow|subterms|children|Defined)\b
    24  \bExpr\b
     1  \brepOf\b
     1  \bcheckReport\b
     2  \bbuild\b
     4  \bvisitOrder\b
     4  \bdecide\b
     4  \bTower\.isLog\b
     6  \bTower\b
     1  \bStep\b
     7  \bLvl\.(x|up|t|gens)\b
    41  \bLvl\b
     1  \bcombQ\b
     8  \bradProd\b
     7  \bspanQ\b
     2  \bcheckTower\b
     6  \bratOf\b
     5  \bReport\b
     5  \bReportOut\b
     3  \bReportCert\b
     2  \bRepOut\b
     3  \bRepCert\b
     2  \bIsRep\b
     1  CHANGE | .rat q, .plain => pure (s.set p (q : LvlK K s.n)
     1  CHANGE   | .rat q => some (q : LvlK K m)
     1  CHANGE   | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)
     1  CHANGE   | expConst (N : ℕ) (k : List ℤ) (q : ℚ)
     1  CHANGE   deriving DecidableEq, Repr⏎⏎/-- **D5.** A report
     1  CHANGE if v ^ N ≠ (κ : LvlK K s.n) * radProdK
     1  CHANGE pure (out (if κ = -1 then .undefined else .logCons
     1  CHANGE if (N : LvlK K s.n) * v ≠ (q : LvlK K s.n) + combZ
     1  CHANGE ∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧
     1  CHANGE (q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ
     3  CHANGE   deriving Repr⏎
     1  CHANGE def IsRepK (sub : List (ExprK K)) {n : ℕ} (T : Tow
     1  CHANGE def ReportOutK.Holds (e : (ExprK K)) (o : ReportOu
     6  SUB \.eval S X -> .eval σ S X
     1  DOC `uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constan
     1  DOC `N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0`
     1  DOC (`vᵇ = κ·hᵃ`, `κ ∈ ℚ`, `1 ≤ |a| ≤ 4`,
     1  DOC related by `vᵇ = κ·uᵃ` (`κ ∈ ℚ`,
    16  PARAM St
     2  PARAM RepOutK
     5  PARAM ReportK
     3  PARAM ReportCertK
     4  PARAM ReportOutK
     3  PARAM BuildOut
     1  DROP ratOf body
  wrote ~/scratch/adr18/lean/M2I/CK.lean 443 lines
  ```
- `~/venvs/risch/bin/python -I ~/scratch/adr18/mutate.py` (v2 harness: a fresh copy per mutant;
  `mutate.out`): 10 of 11 caught, Q9 equivalent (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr18/Draft.lean` (`Draft.lean` = `T + E + CK + R`, 1,103 lines): 13 rows ok, exit 0.
  Negative control (`integrateK_sound` → `integrateK_bogus` in the M-1 row of a copy): 1 FAIL,
  exit 1 (item 7).
- Provenance check of the review report: `python3 ~/scratch/adr18/prov.py <reviewer transcript>
  ~/scratch/review-adr18/REPORT.md` → replayed writes equal the file, and the last message
  contains it (the review note).
- **From v1 (unchanged):** Kolchin (`pdftotext -layout`; PDF pp. 421–422 viewed as images); the
  corpus prototype (`trig_corpus.py`, exit 0; 21 verified, 16 / 3 / 2).

## Amendment (ADR 0044 P-C0; signed off by the lead, 2026-11-20)

An unused `[ConstCoords K]` binder is dropped from four of this ADR's statements: K9
`exists_baseK`, K10 `extend_stepK`, and the walk lemmas they rest on, in
`Risch/BuildK/{Walk,Model,Embed,Rep}.lean` (the section `variable` lines). The four lemmas about
`repOfK` itself keep it explicitly: `regularB_iffK`, `repOfK_ok`, K14 `towerModelK` and K11
`repOfK_sound`.
- **Strictly stronger:** each changed statement loses a hypothesis it never used.
- **Proof bodies unchanged.**
- `Test/M2ISignedOff.lean` compiles unchanged.
- **Why:** ADR 0044's checker over `ConstSpan` fields (`QT k`, which has no `ConstCoords`) reuses
  the walk's soundness instead of copying it (about 1,200 lines). Commit `ee6d52bc` on branch
  `adr44-param-front`; it lands with ADR 0044's build.

## Appendix A: the Lean draft (`~/scratch/adr18/lean/M2I/{T,E,R}.lean`, verbatim; CK in Appendix C)

### `T.lean`

```lean
import Risch

/-!
# ADR 0018 draft, part T: towers and the tower check over `K`

New `K`-generic definitions beside the `ℚ` ones (nothing signed off is edited). `Tc1`–`Tc3` are
for sign-off; the support lemmas (from the M2 spike's trial branch `m2-trial`) are not.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Tc1: the constants of a level, regularity over `K` -/

/-- **Tc1.** The constants `K` inside level `n`. -/
def LvlK.cst : (n : ℕ) → K →+* LvlK K n
  | 0 => LvlK.const
  | n + 1 => LvlK.up.comp (LvlK.cst n)

/-- **Tc1.** No new constants over `K`: every constant of the top level is in `K`. -/
def IsRegularTowerK {n : ℕ} (T : TowerK K n) : Prop :=
  ∀ a : LvlK K n, T.D a = 0 → ∃ c : K, a = LvlK.cst n c

/-- **Tc1.** A witness that the tower is not regular over `K`: a new constant. -/
structure TowerRelationK {n : ℕ} (T : TowerK K n) where
  a : LvlK K n
  deriv_eq : T.D a = 0
  not_const : ∀ c : K, a ≠ LvlK.cst n c

/-! ### Support (trial branch; not for sign-off) -/

theorem LvlK.up_injective {n : ℕ} : Function.Injective (LvlK.up (K := K) (n := n)) :=
  (LvlK.up (K := K) (n := n)).injective

@[simp] theorem LvlK.up_cst (n : ℕ) (c : K) : LvlK.up (LvlK.cst n c) = LvlK.cst (n + 1) c := rfl

theorem LvlK.t_ne_up {n : ℕ} (a : LvlK K n) : LvlK.t n ≠ LvlK.up a := Frac.X_ne_C (K := LvlK K n) a

theorem LvlK.t_ne_zero (n : ℕ) : LvlK.t (K := K) n ≠ 0 := Frac.X_ne_zero

theorem LvlK.x_ne_zero : (n : ℕ) → LvlK.x (K := K) n ≠ 0
  | 0 => Frac.X_ne_zero
  | n + 1 => by
    change LvlK.up (LvlK.x n) ≠ 0
    rw [← map_zero (LvlK.up (K := K) (n := n))]
    exact LvlK.up_injective.ne (LvlK.x_ne_zero n)

@[simp] theorem TowerK.D_log_t {n : ℕ} (T : TowerK K n) (u : LvlK K n) (hu : u ≠ 0) :
    (T.snoc (.log u hu)).D (LvlK.t n) = LvlK.up (T.D u / u) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C _

@[simp] theorem TowerK.D_exp_t {n : ℕ} (T : TowerK K n) (b : LvlK K n) :
    (T.snoc (.exp b)).D (LvlK.t n) = LvlK.up (T.D b) * LvlK.t n := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C_mul_X _

@[simp] theorem TowerK.D_up {n : ℕ} (T : TowerK K n) (s : StepK K n) (a : LvlK K n) :
    (T.snoc s).D (LvlK.up a) = LvlK.up (T.D a) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  cases s with
  | log u hu => exact Frac.derivation_C _ a
  | exp b => exact Frac.derivation_C _ a

theorem LvlK.transcendental_t (n : ℕ) :
    letI : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (K := K) (n := n)).toAlgebra
    Transcendental (LvlK K n) (LvlK.t (K := K) n) := by
  let _ : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (K := K) (n := n)).toAlgebra
  let φ : LvlK K (n + 1) →ₐ[LvlK K n] RatFunc (LvlK K n) :=
    { (Frac.toRFHom (K := LvlK K n)) with
      commutes' := fun c => by
        change Frac.toRF (Frac.C c) = _
        rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
  intro h
  have h' : IsAlgebraic (LvlK K n) (φ (LvlK.t (K := K) n)) :=
    (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
  have hX : φ (LvlK.t (K := K) n) = RatFunc.X := Frac.toRF_X
  rw [hX] at h'
  exact RatFunc.transcendental_X h'

theorem t_zpow_ne_upK {n : ℕ} {m : ℤ} (hm : m ≠ 0) (c : LvlK K n) :
    LvlK.t n ^ m ≠ LvlK.up c := by
  let _ : Algebra (LvlK K n) (LvlK K (n + 1)) := (LvlK.up (n := n)).toAlgebra
  have ht := LvlK.transcendental_t (K := K) n
  have hpow : ∀ (k : ℕ) (c : LvlK K n), 0 < k → LvlK.t n ^ k ≠ LvlK.up c := fun k c hk h => by
    apply ht
    refine ⟨Polynomial.X ^ k - Polynomial.C c, ?_, ?_⟩
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
      omega
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h]; exact sub_self _
  intro h
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hpow k c (by omega) (by rwa [zpow_natCast] at h)
  · have hk : 0 < k := by omega
    rw [zpow_neg, zpow_natCast] at h
    have hc : c ≠ 0 := fun hc0 => by
      rw [hc0, map_zero, inv_eq_zero] at h
      exact pow_ne_zero k (LvlK.t_ne_zero (K := K) n) h
    exact hpow k c⁻¹ hk (by rw [map_inv₀, ← h, inv_inv])

/-! ## Tc2: the step data and the span over `ℚ`, flattened through `K`'s coordinates -/

/-- **Tc2.** `ℚ`-coordinates of the constant field: `dim` rationals per element, `ℚ`-linear and
injective. Instances: `ℚ` (one coordinate) and `QF d` (`re`, `im`). -/
class ConstCoords (K : Type) [Field K] where
  dim : ℕ
  coords : K → Fin dim → ℚ
  coords_add : ∀ a b, coords (a + b) = coords a + coords b
  coords_ratMul : ∀ (q : ℚ) (a : K), coords ((q : K) * a) = q • coords a
  coords_eq_zero : ∀ a, coords a = 0 → a = 0

instance : ConstCoords ℚ where
  dim := 1
  coords q := fun _ => q
  coords_add _ _ := rfl
  coords_ratMul q a := by funext; simp
  coords_eq_zero a h := congrFun h 0

instance (d : ℚ) [Fact (¬ IsSquare d)] : ConstCoords (QF d) where
  dim := 2
  coords z := ![z.re, z.im]
  coords_add a b := by funext i; fin_cases i <;> simp
  coords_ratMul q a := by funext i; fin_cases i <;> simp
  coords_eq_zero a h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact QuadraticAlgebra.ext h0 h1

variable [ConstCoords K]

/-- **Tc2.** `θᵢ`, `ρᵢ`, `wᵢ` over `K` (ADR 0006 D1, the signed-off text with `Lvl ↦ LvlK K`). -/
def TowerK.theta : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (LvlK.t _) fun i => LvlK.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (LvlK.up b) fun i => LvlK.up (T.theta i)

/-- **Tc2.** -/
def TowerK.rad : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (LvlK.up u) fun i => LvlK.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (LvlK.t _) fun i => LvlK.up (T.rad i)

/-- **Tc2.** -/
def TowerK.w : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (LvlK.up (T.D u / u)) fun i => LvlK.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (LvlK.up (T.D b)) fun i => LvlK.up (T.w i)

/-- **Tc2. The flattening (the ADR's decision 3).** `ℚ`-rows of a family over `K`: at level 0 the
`K`-coefficient rows (`coeffRows`, as ADR 0006's `flatQ`), each split into **all** `dim`
coordinate rows (for rational `r`, `Σ rⱼ·vⱼ = 0` in `K` iff every coordinate vanishes; the
projection on `1` alone is not enough: `r·i = 0` projects to `0 = 0`); level `k+1` recurses as
`flatQ`. -/
def flatQK : (k : ℕ) → {m : ℕ} → (Fin m → LvlK K k) → List (Fin m → ℚ)
  | 0, _, v => ((coeffRows fun j => ((v j : LvlK K 0) : Frac K).1).2).flatMap fun row =>
      List.ofFn fun c : Fin (ConstCoords.dim K) => fun j => ConstCoords.coords (row j) c
  | k + 1, _, v =>
      ((coeffRows fun j => ((v j : LvlK K (k + 1)) : Frac (LvlK K k)).1).2).flatMap (flatQK k)

/-- **Tc2.** `f` in the `ℚ`-span of `g` (ADR 0006's `spanQ` over `flatQK`). -/
def spanQK {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) : Option (Fin m → ℚ) :=
  let rows := flatQK k (Fin.snoc g f)
  let A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray
  match Linear.solveArr rows.length m A b with
  | .inl x => some (Linear.Arr.toVec m x)
  | .inr _ => none

/-- **Tc2.** `Σ rⱼ gⱼ` with rational coefficients. -/
def combQK {k m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K k) : LvlK K k :=
  ∑ j, (r j : LvlK K k) * g j

/-- **Tc2.** `∏ ρⱼ^{eⱼ}`. -/
def radProdK {k m : ℕ} (e : Fin m → ℤ) (ρ : Fin m → LvlK K k) : LvlK K k := ∏ j, ρ j ^ e j

/-! ## Tc3: the tower check over `K` (ADR 0006 D3, with `TowerRelationK`) -/

/-- **Tc3.** -/
inductive TowerCheckK {n : ℕ} (T : TowerK K n) where
  | regular
  | relation (w : TowerRelationK T)
  | failed

/-- **Tc3.** A new constant stays one a level up. -/
def TowerRelationK.up {n : ℕ} {T : TowerK K n} (s : StepK K n) (w : TowerRelationK T) :
    TowerRelationK (T.snoc s) where
  a := LvlK.up w.a
  deriv_eq := by rw [TowerK.D_up, w.deriv_eq, map_zero]
  not_const c h := w.not_const c (LvlK.up_injective (by rw [h]; rfl))

/-- **Tc3.** The exp witness `tᴺ/z`, as `toL (z⁻¹·Xᴺ)` (ADR 0006's `expWitness`). -/
def expWitnessK {k : ℕ} (N : ℕ) (z : LvlK K k) : LvlK K (k + 1) :=
  ((⟨RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹), RatFn.ofPoly_isReduced _⟩ :
    Frac (LvlK K k)) : LvlK K (k + 1))

theorem expWitnessK_eq {k : ℕ} (N : ℕ) (z : LvlK K k) :
    expWitnessK N z = LvlK.t k ^ N / LvlK.up z := by
  apply Frac.toRF_injective
  show (RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹)).toRatFunc =
    Frac.toRF ((Frac.X : Frac (LvlK K k)) ^ N / Frac.C z)
  rw [Frac.toRF_div, Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, RatFn.toRatFunc_def]
  show algebraMap _ (RatFunc (LvlK K k)) (CompPoly.CPolynomial.monomial N z⁻¹).toPoly /
      algebraMap _ (RatFunc (LvlK K k)) (1 : Poly (LvlK K k)).toPoly = _
  rw [CompPoly.CPolynomial.monomial_toPoly, CompPoly.CPolynomial.toPoly_one, map_one, div_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_inv₀, div_eq_mul_inv, mul_comm]

theorem D_expWitnessK_eq_zero {k : ℕ} (T : TowerK K k) (b : LvlK K k) (N : ℕ) (z : LvlK K k)
    (h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitnessK N z) = 0 := by
  rw [expWitnessK_eq]
  by_cases hz : z = 0
  · rw [hz, map_zero, div_zero, map_zero]
  · have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
    have hpow : (T.snoc (.exp b)).D (LvlK.t k ^ N) =
        LvlK.up ((N : LvlK K k) * T.D b) * LvlK.t k ^ N := by
      rw [Derivation.leibniz_pow, TowerK.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h' : (N : LvlK K k) * T.D b * z = T.D z := by
      rw [Int.cast_natCast] at h
      rw [h, div_mul_cancel₀ _ hz]
    rw [Derivation.leibniz_div, hpow, TowerK.D_up, smul_eq_mul, smul_eq_mul, ← h', map_mul,
      map_mul]
    field_simp
    simp only [map_mul]
    ring

theorem expWitnessK_not_const {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : LvlK K k) (hz : z ≠ 0) (c : K) :
    expWitnessK N z ≠ LvlK.cst (k + 1) c := by
  rw [expWitnessK_eq]
  intro h
  have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
  apply t_zpow_ne_upK (m := (N : ℤ)) (by exact_mod_cast hN) (LvlK.cst k c * z)
  rw [zpow_natCast, map_mul, LvlK.up_cst, ← h, div_mul_cancel₀ _ hz']

/-- **Tc3.** What a step asks the span. -/
def stepTargetK {k : ℕ} (T : TowerK K k) : StepK K k → LvlK K k
  | .log u _ => T.D u / u
  | .exp b => T.D b

/-- **Tc3. The step logic** (ADR 0006's `stepFrom`, with `LvlK.cst` for the rational casts). -/
def stepFromK {k : ℕ} (T : TowerK K k) :
    (s : StepK K k) → Option (Fin k → ℚ) → TowerCheckK (T.snoc s)
  | _, none => .regular
  | .log u _, some r =>
      let v := combQK r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := LvlK.t k - LvlK.up v
            deriv_eq := by rw [map_sub, TowerK.D_log_t, TowerK.D_up, h, sub_self]
            not_const := fun c hc => LvlK.t_ne_up (v + LvlK.cst k c)
              (by rw [map_add, LvlK.up_cst, ← hc]; ring) }
      else .failed
  | .exp b, some r =>
      let N : ℕ := denL r
      let z := radProdK (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        if h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z then
          .relation
            { a := expWitnessK N z
              deriv_eq := D_expWitnessK_eq_zero T b N z h
              not_const := expWitnessK_not_const N (denL_pos r).ne' z hz }
        else .failed
      else .failed

/-- **Tc3.** One step. -/
def stepCheckK {k : ℕ} (T : TowerK K k) (s : StepK K k) : TowerCheckK (T.snoc s) :=
  stepFromK T s (spanQK T.w (stepTargetK T s))

/-- **Tc3. The tower check over `K`**, bottom-up. -/
def checkTowerK : {n : ℕ} → (T : TowerK K n) → TowerCheckK T
  | 0, .base => .regular
  | _, .snoc T s =>
    match checkTowerK T with
    | .relation w => .relation (w.up s)
    | .failed => .failed
    | .regular => stepCheckK T s

end Risch
```

### `E.lean`

```lean
import M2I.T

/-!
# ADR 0018 draft, part E: expressions over `K` and their meaning (ADR 0008's D1–D2 over `K`)

`ExprK K` is ADR 0008's `Expr` with the rational leaf `rat (q : ℚ)` replaced by a constant leaf
`cst (c : K)`. The meaning reads constants through a ring hom `σ : K →+* L` (every embedding; its
image is constant by K0 when `K` is algebraic over `ℚ`). `ExpLog` is ADR 0008's (generic in `L`),
unchanged. Everything else is ADR 0008's text with `Expr ↦ ExprK K`.
-/

universe u

namespace Risch.M2I

open Risch
open Risch.Build (ExpLog)
open scoped Differential

variable (K : Type) [Field K] [DecidableEq K]

/-- **E1.** Exp/log expressions over `K(x)`. -/
inductive ExprK where
  | x
  | cst (c : K)
  | add (a b : ExprK)
  | mul (a b : ExprK)
  | neg (a : ExprK)
  | inv (a : ExprK)
  | zpow (a : ExprK) (k : ℤ)
  | exp (a : ExprK)
  | log (a : ExprK)
  deriving DecidableEq

variable {K}

namespace ExprK

/-- **E1.** Append unless listed. -/
def ins (e : ExprK K) (acc : List (ExprK K)) : List (ExprK K) := if e ∈ acc then acc else acc ++ [e]

/-- **E1.** Post-order traversal. -/
def post : ExprK K → List (ExprK K) → List (ExprK K)
  | .x, acc => ins .x acc
  | .cst c, acc => ins (.cst c) acc
  | .add a b, acc => ins (.add a b) (b.post (a.post acc))
  | .mul a b, acc => ins (.mul a b) (b.post (a.post acc))
  | .neg a, acc => ins (.neg a) (a.post acc)
  | .inv a, acc => ins (.inv a) (a.post acc)
  | .zpow a k, acc => ins (.zpow a k) (a.post acc)
  | .exp a, acc => ins (.exp a) (a.post acc)
  | .log a, acc => ins (.log a) (a.post acc)

/-- **E1.** The subterms, children first, each once; `e` last (every cited position indexes this
list, computed from `e`: rule 9c). -/
def subterms (e : ExprK K) : List (ExprK K) := e.post []

/-- **E1.** The immediate children. -/
def children : ExprK K → List (ExprK K)
  | .x | .cst _ => []
  | .add a b | .mul a b => [a, b]
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => [a]

variable {L : Type u} [Field L] [Differential L]

/-- **E2.** The value of `e` in `S` at `X`, constants read by `σ`. -/
def eval (σ : K →+* L) (S : ExpLog L) (X : L) : ExprK K → L
  | .x => X
  | .cst c => σ c
  | .add a b => a.eval σ S X + b.eval σ S X
  | .mul a b => a.eval σ S X * b.eval σ S X
  | .neg a => - a.eval σ S X
  | .inv a => (a.eval σ S X)⁻¹
  | .zpow a k => a.eval σ S X ^ k
  | .exp a => S.E (a.eval σ S X)
  | .log a => S.Lg (a.eval σ S X)

/-- **E2.** `e` is defined in `S` at `X` (ADR 0008's conditions). -/
def Defined (σ : K →+* L) (S : ExpLog L) (X : L) : ExprK K → Prop
  | .x | .cst _ => True
  | .add a b | .mul a b => a.Defined σ S X ∧ b.Defined σ S X
  | .neg a => a.Defined σ S X
  | .inv a => a.Defined σ S X ∧ a.eval σ S X ≠ 0
  | .zpow a k => a.Defined σ S X ∧ (k < 0 → a.eval σ S X ≠ 0)
  | .exp a => a.Defined σ S X ∧ a.eval σ S X ∈ S.A
  | .log a => a.Defined σ S X ∧ a.eval σ S X ∈ S.P

/-- **E2.** One condition (ADR 0008's `Cond`). -/
inductive Cond (K : Type) [Field K] [DecidableEq K] where
  | nonzero (a : ExprK K)
  | expArg (a : ExprK K)
  | logArg (a : ExprK K)

/-- **E2.** The conditions of `e`, computed from `e`. -/
def conditions (e : ExprK K) : List (Cond K) :=
  e.subterms.filterMap fun
    | .inv a => some (.nonzero a)
    | .zpow a k => if k < 0 then some (.nonzero a) else none
    | .exp a => some (.expArg a)
    | .log a => some (.logArg a)
    | _ => none

/-- **E2.** What a condition says. -/
def Cond.Holds (σ : K →+* L) (S : ExpLog L) (X : L) : Cond K → Prop
  | .nonzero a => a.eval σ S X ≠ 0
  | .expArg a => a.eval σ S X ∈ S.A
  | .logArg a => a.eval σ S X ∈ S.P

end ExprK

/-- **E3 (the κ rule over `K`; the ADR's decision 6).** `κ` is a root of unity other than `1`,
detected by `κᵐ = 1` for some `1 ≤ m ≤ B` (`B` a bound passed by the caller; for `ℚ(i)`, `B = 4`
finds every root of unity: `±1, ±i`). Detection need not be complete for soundness: a missed
root of unity leaves a `logConst` report whose claim holds vacuously (the expression is then
defined nowhere). -/
def isRootOfUnityB (B : ℕ) (κ : K) : Bool :=
  κ ≠ 1 && (List.range B).any fun m => κ ^ (m + 1) = 1

end Risch.M2I
```

### `R.lean`

```lean
import M2I.CK

/-!
# ADR 0018 draft, part R: the `integral` run over `K`, and the statements

`R1` (the answer and the run) and `R2` (its meaning) are for sign-off; `K1`–`K20` are the
statements (`sorry`, each with its plan). v2 (review M-1, option (b)): the report exit is removed,
with its statements K12, K13 and K16; the numbers of the others are kept.
-/

universe u

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-! ## R1: the answer and the run -/

/-- **R1.** The value of a position in a checked output (the first entry; positions are unique). -/
def RepOutK.get (o : RepOutK K) (p : ℕ) : Option (LvlK K o.n) :=
  (o.vals.find? (·.1 = p)).map (·.2)

/-- **R1.** The answer for `e` with a producer's antiderivative `G`: `integral` (the checked joint
representation of `e + G`, and the identity `D(value of G) = value of e` decided in `LvlK K n`),
or a refusal (claims nothing). v2 (review M-1, option (b)): there is no report exit. A builder
report on `e + G` can be caused by the witness `G` (rule 9c), so it is a refusal. -/
inductive IntResultK (e G : ExprK K) where
  | integral (c : RepCertK) (o : RepOutK K)
      (hrep : repOfK (ExprK.add e G) c = .ok o)
      (hid : ∃ ve vG, o.get ((ExprK.add e G).subterms.idxOf e) = some ve ∧
        o.get ((ExprK.add e G).subterms.idxOf G) = some vG ∧ o.T.D vG = ve)
  | refused (why : String)

/-- **R1. The run** (rule 9c: the tower, the values and every identity are computed from `e` and
`G`; the builder's witnesses are re-checked): build the joint expression `e + G` (ADR 0008's
builder over `K`), check it, then decide `D(value of G) = value of e`. Any failure to build `e + G`
(a builder report or failure) is a refusal (v2, review M-1). -/
def integrateK (e G : ExprK K) : IntResultK e G :=
  let j := ExprK.add e G
  match buildK j with
  | .rep c =>
    match hr : repOfK j c with
    | .ok o =>
      match hve : o.get (j.subterms.idxOf e), hvG : o.get (j.subterms.idxOf G) with
      | some ve, some vG =>
        if hid : o.T.D vG = ve then
          .integral c o hr ⟨ve, vG, hve, hvG, hid⟩
        else .refused "the identity G′ = e fails"
      | _, _ => .refused "a value is missing"
    | .error m => .refused m
  | .report _ => .refused "the certificate does not build: a report on e + G"
  | .failed m => .refused m

/-! ## R2: what an answer means -/

variable {L : Type u} [Field L] [Differential L]

/-- **R2.** In `S` at `X`, constants through `σ`: `integral` means `e = G′` (the certificate's
identity); refusals claim nothing. -/
def IntResultK.Holds {e G : ExprK K} (σ : K →+* L) (S : ExpLog L) (X : L) :
    IntResultK e G → Prop
  | .integral .. => e.eval σ S X = (G.eval σ S X)′
  | .refused _ => True

/-! ## Statements: the tower check over `K` -/

/-- **K1.** The flattening is exact: `Σ rⱼ·vⱼ = 0` iff `r` is orthogonal to every row. *Plan: as
ADR 0006's `flatQ_spec`, plus `ConstCoords` (`coords_add`, `coords_ratMul`, `coords_eq_zero`)
at level 0.* -/
theorem flatQK_spec (k : ℕ) {m : ℕ} (v : Fin m → LvlK K k) (r : Fin m → ℚ) :
    combQK r v = 0 ↔ ∀ row ∈ flatQK k v, ∑ j, r j * row j = 0 := by
  sorry

/-- **K2.** The span is exact. *Plan: ADR 0006's `spanQ_spec` over K1.* -/
theorem spanQK_spec {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) :
    (∀ r, spanQK g f = some r → combQK r g = f) ∧
    (spanQK g f = none → ∀ r : Fin m → ℚ, combQK r g ≠ f) := by
  sorry

/-- **K3 (the structure theorem over `K`, radical form).** *Plan: `cc_tower` (ADR 0007, any
constants) on the tower's own field `L = LvlK K n` with `Differential := ⟨T.D⟩`, `C = K` through
`LvlK.cst` (its constants are `K` by `hT`), `x`, the generators, `s = 1`, `γ = (1)`, `U = u`, and
`v ↦ N·v`; then divide by `N`.* -/
theorem structure_radicalK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (N : ℤ)
    (hN : N ≠ 0) (v u : LvlK K n) (h : (N : LvlK K n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (c : K), v + combQK r T.theta = LvlK.cst n c := by
  sorry

/-- **K4.** *Plan: as ADR 0006's `logDeriv_isDeriv_iff`, from K3.* -/
theorem logDeriv_isDeriv_iffK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (u : LvlK K n) :
    (∃ v : LvlK K n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQK r T.w := by
  sorry

/-- **K5.** *Plan: as ADR 0006's `deriv_isLogDerivRadical_iff`, from K3.* -/
theorem deriv_isLogDerivRadical_iffK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (b : LvlK K n) :
    (letI : Differential (LvlK K n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQK r T.w := by
  sorry

/-- **K6.** *Plan: as ADR 0006's `stepCheck_spec` (K2, K4, K5, Thms 5.1.1–5.1.2 over `K`: the
trial branch's `RegularIffK`).* -/
theorem stepCheckK_spec {k : ℕ} (T : TowerK K k) (hT : IsRegularTowerK T) (s : StepK K k) :
    (stepCheckK T s = .regular ↔ IsRegularTowerK (T.snoc s)) ∧ stepCheckK T s ≠ .failed := by
  sorry

/-- **K7 (the tower check over `K` is correct).** *Plan: as ADR 0006's `checkTower_regular_iff`.* -/
theorem checkTowerK_regular_iff {n : ℕ} (T : TowerK K n) :
    checkTowerK T = .regular ↔ IsRegularTowerK T := by
  sorry

/-- **K8 (the bridge at `ℚ`).** Regularity over `K = ℚ` is today's. *Proved on the trial branch
(`isRegularTowerK_rat_iff`, `LvlK.cst_rat`).* -/
theorem isRegularTowerK_rat_iff {n : ℕ} (T : Tower n) : IsRegularTowerK T ↔ IsRegularTower T := by
  sorry

/-! ## Statements: ADR 0008 over `K` -/

/-- **K9 (the base, with `σ`).** *Plan: ADR 0008's `exists_base` with `σ` on the constants: `X` is
transcendental over `σ(K)` (algebraic over `ℚ`; an algebraic `X` would give `1 = v′` with `v`
algebraic over `ℚ`, so `v′ = 0` by K0).* -/
theorem exists_baseK [CharZero L] [Algebra.IsAlgebraic ℚ K] (σ : K →+* L) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  sorry

/-- The law a generator's value satisfies over `φ` (ADR 0008's `StepLaw` over `K`). -/
def StepLawK {k : ℕ} (T : TowerK K k) (φ : LvlK K k →+* L) : StepK K k → L → Prop
  | .log u _, y => y′ = φ (T.D u) / φ u
  | .exp b, y => y ≠ 0 ∧ y′ = φ (T.D b) * y

/-- **K10 (the embedding lemma over `K`).** *Plan: ADR 0008's `extend_step`, whose proof uses only
regularity (here `IsRegularTowerK`; the new constants `t − v`, `tᵈ/a` are not in `K`). This is the
algebraic core of the intended analytic model (the ADR's decision 8; Kolchin VI.5, Ex. 1(b),
2(b)).* -/
theorem extend_stepK {k : ℕ} (T : TowerK K k) (s : StepK K k) (hT : IsRegularTowerK (T.snoc s))
    (φ : LvlK K k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLawK T φ s y) :
    ∃ ψ : LvlK K (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (LvlK.up a) = φ a) ∧ ψ (LvlK.t k) = y := by
  sorry

/-- **K11 (Rep over `K`).** *Plan: ADR 0008's `repOf_sound` with K9, K10, K7.* -/
theorem repOfK_sound [CharZero L] [Algebra.IsAlgebraic ℚ K] (e : ExprK K) (c : RepCertK)
    (o : RepOutK K) (h : repOfK e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L) (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  sorry

/-- **K14 (non-vacuity: the formal model over `K`).** *Plan: ADR 0008's `towerModel` on the
tower's own field, `σ = LvlK.cst`; uniqueness of `Lg` from K3 (no nonzero `ℤ`-combination of the
`θ` is constant on a regular tower).* -/
theorem towerModelK (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfK e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  sorry

/-- **K15 (body equation of the builder over `K`).** *Plan: ADR 0008's `build_rep_order`.* -/
theorem buildK_rep_order (e : ExprK K) (c : RepCertK) (hb : buildK e = .rep c) :
    c.visit.map Prod.fst = visitOrderK e := by
  sorry

/-! ## Statements: the run -/

/-- **K17 (soundness of the run).** In every structure (characteristic 0, `X′ = 1`) where `e` and
`G` are defined, the answer holds. *Plan: `integral`: K11 on `e + G` gives `φ` with
`φ(value) = eval` at every subterm, so `(G.eval)′ = φ(D vG) = φ(ve) = e.eval`; refusals:
`True`.* -/
theorem integrateK_sound [CharZero L] [Algebra.IsAlgebraic ℚ K] (e G : ExprK K) (σ : K →+* L)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (he : e.Defined σ S X) (hG : G.Defined σ S X) :
    (integrateK e G).Holds σ S X := by
  sorry

/-- **K18 (the trivial corollary; review L-2).** An `integral` answer gives an elementary integral:
`e` is a derivative in `L`, and `L` is its own elementary extension. It adds nothing to K17's
identity; the Liouville-sense statement (over the field of `e`'s own tower) is a follow-up (F5).
*Plan: K17 and `hasElementaryIntegral_of_eq_deriv`.* -/
theorem integrateK_elementary [CharZero L] [Algebra.IsAlgebraic ℚ K] (e G : ExprK K)
    (σ : K →+* L) (S : ExpLog L) (X : L) (hX : X′ = 1) (he : e.Defined σ S X)
    (hG : G.Defined σ S X) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) :
    HasElementaryIntegral L (e.eval σ S X) := by
  sorry

/-- **K19 (rule 9c: the run's tower is the builder's).** *Plan: unfold `integrateK`.* -/
theorem integrateK_build (e G : ExprK K) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) : buildK (ExprK.add e G) = .rep c := by
  sorry

/-- **K20 (non-vacuity of `integral`).** An `integral` answer has a model: the formal model of
K14, where `e` and `G` are defined (the identity `e = G′` there is K17's, with `σ = LvlK.cst`).
*Plan: K14 on `e + G`, `Defined` of `add`.* -/
theorem integrateK_nonvacuous (e G : ExprK K) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      G.Defined (LvlK.cst o.n) S (LvlK.x o.n) := by
  sorry

end Risch.M2I
```

## Appendix B: the tests (`~/scratch/adr18/lean/M2I/Tests.lean` and `TestsSplit.lean`, verbatim)

### `Tests.lean`

```lean
import M2I.R

/-! # ADR 0018 draft: tests (Appendix B) -/

namespace Risch.M2I.Tests
open Risch Risch.M2I

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

abbrev Ki := QF (-1)
/-- `i` and rational constants of `ℚ(i)`. -/
def iK : Ki := ⟨0, 1⟩
def qK (q : ℚ) : Ki := ⟨q, 0⟩

/-! ## Expressions over `ℚ(i)` (the trig front end's output shape) -/

abbrev E := ExprK Ki
def X : E := .x
def c (k : Ki) : E := .cst k
def I : E := .cst iK
def q (r : ℚ) : E := .cst (qK r)
def sub (a b : E) : E := .add a (.neg b)
def dv (a b : E) : E := .mul a (.inv b)
/-- `θ = e^{ix}`, `θ⁻¹ = e^{−ix}`. -/
def θ : E := .exp (.mul I X)
def θi : E := .exp (.neg (.mul I X))
/-- `sin x = (θ − θ⁻¹)/(2i)`, `cos x = (θ + θ⁻¹)/2`. -/
def sinE : E := dv (sub θ θi) (.mul (q 2) I)
def cosE : E := dv (.add θ θi) (q 2)

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] {e G : ExprK K} :
    IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {m}"

def run (e G : E) : String := kind (integrateK e G)

/-- v2: the generated builder and checker on one expression (not the run, which has no report exit
since v2): `rep`, or the checked report's kind. Keeps the κ rule (E3, CK) under test for F1. -/
def bkind (e : E) : String :=
  match buildK e with
  | .rep _ => "rep"
  | .report w => match checkReportK e w with
    | .ok o => s!"report {repr o.kind}"
    | .error m => s!"report rejected: {m}"
  | .failed m => s!"failed: {m}"

/-! ## Sanity: `x′ = 1`, `i′ = 0`, `θ′ = i·θ` (over the tower `exp(i·x)`) -/

def T1 : TowerK Ki 1 := TowerK.base.snoc (.exp (LvlK.cst 0 iK * LvlK.x 0))
#guard T1.D (LvlK.x 1) = 1
#guard T1.D (LvlK.cst 1 iK) = 0
#guard T1.D (LvlK.t 0) = LvlK.cst 1 iK * LvlK.t 0
#guard T1.D (LvlK.t 0) ≠ LvlK.t 0          -- not the derivation of `eˣ`

/-! ## The tower check over `K` -/

#guard (match checkTowerK T1 with | .regular => true | _ => false)
-- `log θ` is `i·x`: `u′/u = i` is in the ℚ-span of `w = (i)`: a new constant `t₂ − i·x`... over
-- `K` the span finds `r = 1` and the relation is checked: irregular
def T2 : TowerK Ki 2 := T1.snoc (.log (LvlK.t 0) (LvlK.t_ne_zero 0))
#guard (match checkTowerK T2 with | .relation _ => true | _ => false)
-- `exp(2ix)` over `θ`: `2i = 2·w`: irregular (`t₂/θ²` constant)
def T3 : TowerK Ki 2 := T1.snoc (.exp (LvlK.cst 1 (qK 2) * LvlK.cst 1 iK * LvlK.x 1))
#guard (match checkTowerK T3 with | .relation _ => true | _ => false)
-- the coordinate trap: `exp((1+i)x)` then `exp(x)`: projecting on `1` alone would read
-- `1 = r·(1+i)` as `r = 1`; all coordinates give no solution: regular
def T4 : TowerK Ki 2 :=
  (TowerK.base.snoc (.exp (LvlK.cst 0 ⟨1, 1⟩ * LvlK.x 0))).snoc (.exp (LvlK.x 1))
#guard (match checkTowerK T4 with | .regular => true | _ => false)
#guard flatQK 0 (fun _ : Fin 1 => (LvlK.cst 0 iK : LvlK Ki 0)) = [fun _ => 0, fun _ => 1]
-- a forged span answer (rule 9b; `stepFromK` takes it as an argument): over `θ = e^{ix}`, the
-- step `log x` with the forged `r = (1)` claims `D(i·x) = 1/x`; the identity is decided: `failed`
#guard (match stepFromK T1 (.log (LvlK.x 1) (LvlK.x_ne_zero 1)) (some fun _ => 1) with
  | .failed => true | _ => false)

/-! ## Path tests: the run on trig entries (the producer's `G`: stand-ins until S4) -/

-- R-log-356: `∫ cot x·log(sin x) = log(sin x)²/2`
def cotE : E := dv (.mul I (.add θ θi)) (sub θ θi)
#guard run (.mul cotE (.log sinE)) (.mul (q (1/2)) (.zpow (.log sinE) 2)) == "integral"
-- R-log-366: `∫ log(sin x)·cos x = sin x·log(sin x) − sin x`
#guard run (.mul (.log sinE) cosE) (sub (.mul sinE (.log sinE)) sinE) == "integral"
-- R-exp-1124: `∫ e^{−x} cos 3x` (Rubi's antiderivative, in exp form)
def θ3 : E := .exp (.mul (.mul (q 3) I) X)
def θ3i : E := .exp (.neg (.mul (.mul (q 3) I) X))
def em : E := .exp (.neg X)
#guard run (.mul em (dv (.add θ3 θ3i) (q 2)))
  (.add (.mul (q (-1/10)) (.mul em (dv (.add θ3 θ3i) (q 2))))
        (.mul (q (3/10)) (.mul em (dv (sub θ3 θ3i) (.mul (q 2) I))))) == "integral"

/-! ## Forgeries (rule 9b) -/

-- the antiderivative without the factor `1/2`
#guard run (.mul cotE (.log sinE)) (.zpow (.log sinE) 2) == "refused: the identity G′ = e fails"
-- `i ↦ −i` in `G` only (the conjugate antiderivative of a different integrand)
#guard run (.mul (.log sinE) cosE)
  (sub (.mul (dv (sub θ θi) (.mul (q (-2)) I)) (.log sinE)) sinE) ==
  "refused: the identity G′ = e fails"
-- `G = 0` (an empty certificate) for a nonzero integrand
#guard run cosE (q 0) == "refused: the identity G′ = e fails"

/-! ## Reports are refusals (v2, review M-1, option (b)) -/

-- the review's witnesses: a report caused by the witness `G` (rule 9c) is a refusal
-- (1) `e = cos x` is defined; `G = 1/0` (v1: `report undefined`)
#guard run cosE (.inv (q 0)) == "refused: the certificate does not build: a report on e + G"
-- (3) `e = log(−sin x)` builds alone; `G = 0·log(sin x)` adds a `κ = −1` relation (v1: `report undefined`)
#guard run (.log (.neg sinE)) (.mul (q 0) (.log sinE)) == "refused: the certificate does not build: a report on e + G"
-- honest controls: the same `e`s with honest `G`s are not refused for a report
#guard run cosE sinE == "integral"
#guard run (.log (.neg sinE)) (q 0) == "refused: the identity G′ = e fails"

/-! ## The κ rules (the ADR's decision 6), on the generated builder and checker (`bkind`) -/

-- `κ = −1`: `log(sin x) + log(−sin x)`: defined nowhere (ADR 0008's rule, over `K`)
#guard bkind (.add (.log sinE) (.log (.neg sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = i`: `log(sin x) + log(i·sin x)`: defined nowhere (new: `i⁴ = 1`)
#guard bkind (.add (.log sinE) (.log (.mul I sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = −i`
#guard bkind (.add (.log sinE) (.log (.mul (.neg I) sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = 2`: a transcendental constant `log 2`: `logConst`
#guard bkind (.add (.log sinE) (.log (.mul (q 2) sinE))) == "report Risch.M2I.ReportKind.logConst"
-- the run refuses each of them (v1: the reports above)
#guard run (.add (.log sinE) (.log (.neg sinE))) (q 0) == "refused: the certificate does not build: a report on e + G"
#guard run (.add (.log sinE) (.log (.mul (q 2) sinE))) (q 0) == "refused: the certificate does not build: a report on e + G"
-- honest control: a lone `log(sin x)` keeps its constant factor `1/(2i)` inside (a generator)
#guard bkind (.log sinE) == "rep"
#guard run (.log sinE) (q 0) == "refused: the identity G′ = e fails"
#guard isRootOfUnityB 4 iK && isRootOfUnityB 4 (-iK) && isRootOfUnityB 4 (qK (-1)) &&
  !isRootOfUnityB 4 (qK 1) && !isRootOfUnityB 4 (qK 2) && !isRootOfUnityB 4 (⟨1, 1⟩ : Ki)

/-! ## Degenerate settings -/

-- `K = ℚ`: `∫ 1/x = log x` over `ℚ`
#guard kind (integrateK (K := ℚ) (.inv .x) (.log .x)) == "integral"
-- the zero integrand and `G = 0`
#guard run (q 0) (q 0) == "integral"
-- an undefined integrand (`1/0`): refused (v1: `report undefined`); the checker's kind is `undefined`
#guard run (.inv (q 0)) (q 0) == "refused: the certificate does not build: a report on e + G"
#guard bkind (.inv (q 0)) == "report Risch.M2I.ReportKind.undefined"

end Risch.M2I.Tests
```

### `TestsSplit.lean` (v2, review L-1)

```lean
import M2I.Tests

/-! # ADR 0018 draft v2: the split log parts (review L-1; a separate file: about 4–5 min each)

The producer prints each log part **combined** (Rubi's `ArcTanh` as one log). Written split over
irreducible factors (v1's corpus table), the logs of `e + G` carry a `κ = 2` relation among three
logs (`log(cos x)`, `log(θ + i)`, `log(θ − i)`), the builder reports, and the run refuses. The
expressions are the review's (`~/scratch/review-adr18/lean/Probe/C1.lean`, `C3.lean`), where the
v1 run answered `report logConst` (253.7 s, 268.0 s). -/

namespace Risch.M2I.Tests
open Risch Risch.M2I

def one : E := q 1
-- R-log-364: `∫ log(cos x)·cos x = ArcTanh(sin x) − sin x + log(cos x)·sin x`, log part split
def e364 : E := .mul (.log cosE) cosE
def G364b : E :=
  .add (sub (.log (.add θ I)) (.log (sub θ I))) (.add (.neg sinE) (.mul (.log cosE) sinE))
#guard run e364 G364b == "refused: the certificate does not build: a report on e + G"
-- R-log-368: `∫ log(sin x)·sin³x = −⅔·ArcTanh(cos x) + ⅔cos x − cos³x/9 − cos x·log(sin x)
-- + ⅓cos³x·log(sin x)`, log part split
def e368 : E := .mul (.log sinE) (.zpow sinE 3)
def rest368 : E := .add (.mul (q (2/3)) cosE) (.add (.mul (q (-1/9)) (.zpow cosE 3))
  (.add (.neg (.mul cosE (.log sinE))) (.mul (q (1/3)) (.mul (.zpow cosE 3) (.log sinE)))))
def G368b : E :=
  .add (.add (.mul (q (-2/3)) (.log (.add θ one))) (.mul (q (2/3)) (.log (sub θ one)))) rest368
#guard run e368 G368b == "refused: the certificate does not build: a report on e + G"

end Risch.M2I.Tests
```

## Appendix C: the generator (`~/scratch/adr18/gen_ck.py`, verbatim) and its output (`CK.lean`, verbatim)

```python
"""ADR 0018 draft: generate the checker and builder over K (CK.lean) from ADR 0008's signed-off
definitions (Risch/Build/Check.lean lines of D3–D6, Risch/Build/Builder.lean) by the ADR's
substitution table, then the listed text changes. Prints every substitution count (the gate's
evidence: no other change)."""
import re, sys
from pathlib import Path
WT = Path.home()/"scratch/wt-adr18"
chk = (WT/"Risch/Build/Check.lean").read_text()
a = chk.index("inductive Ann where"); b = chk.index("/-! ## The walk: what a successful visit does")
bld = (WT/"Risch/Build/Builder.lean").read_text()
c = bld.index("/-! ## D7: the builder"); d = bld.index("end Risch.Build")
src = chk[a:b] + "\n" + bld[c:d]
# 1. the substitution table (types and names; Part R′)
TABLE = [
 (r"\bExpr\.(eval|exp|log|x|cst|add|mul|neg|inv|zpow|subterms|children|Defined)\b", r"ExprK.\1"), (r"\bExpr\b", "(ExprK K)"),
 (r"\brepOf\b", "repOfK"), (r"\bcheckReport\b", "checkReportK"), (r"\bbuild\b", "buildK"),
 (r"\bvisitOrder\b", "visitOrderK"), (r"\bdecide\b", "decideK"),
 (r"\bTower\.isLog\b", "TowerK.isLog"), (r"\bTower\b", "TowerK K"), (r"\bStep\b", "StepK K"),
 (r"\bLvl\.(x|up|t|gens)\b", r"LvlK.\1"), (r"\bLvl\b", "LvlK K"),
 (r"\bcombQ\b", "combQK"), (r"\bradProd\b", "radProdK"), (r"\bspanQ\b", "spanQK"),
 (r"\bcheckTower\b", "checkTowerK"), (r"\bratOf\b", "constOfK"),
 (r"\bReport\b", "ReportK"), (r"\bReportOut\b", "ReportOutK"), (r"\bReportCert\b", "ReportCertK"),
 (r"\bRepOut\b", "RepOutK"), (r"\bRepCert\b", "RepCertK"), (r"\bIsRep\b", "IsRepK"),
]
counts = []
for pat, rep in TABLE:
    src, n = re.subn(pat, rep, src); counts.append((pat, n))
# 2. the text changes (each listed in the ADR; counted)
CHANGES = [
 # constants: the leaf and its value
 ("| .rat q, .plain => pure (s.set p (q : LvlK K s.n))", "| .cst c, .plain => pure (s.set p (LvlK.cst s.n c))"),
 ("  | .rat q => some (q : LvlK K m)", "  | .cst c => some (LvlK.cst m c)"),
 # report constants in K
 ("  | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)", "  | logConst (N : ℕ) (k : List ℤ) (κ : K)"),
 ("  | expConst (N : ℕ) (k : List ℤ) (q : ℚ)", "  | expConst (N : ℕ) (k : List ℤ) (q : K)"),
 ("  deriving DecidableEq, Repr\n\n/-- **D5.** A report certificate", "\n/-- **D5.** A report certificate"),
 ("if v ^ N ≠ (κ : LvlK K s.n) * radProdK", "if v ^ N ≠ LvlK.cst s.n κ * radProdK"),
 ("pure (out (if κ = -1 then .undefined else .logConst))", "pure (out (if isRootOfUnityB (rouBound K) κ then .undefined else .logConst))"),
 ("if (N : LvlK K s.n) * v ≠ (q : LvlK K s.n) + combZ", "if (N : LvlK K s.n) * v ≠ LvlK.cst s.n q + combZ"),
 # the meaning: constants through σ
 ("∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧", "∃ c ∈ S.A, c′ = 0 ∧ S.E c = σ κ ∧"),
 ("(q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ", "σ q ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E (σ q) * φ"),
 # Repr derivations need Repr K: dropped
 ("  deriving Repr\n", "\n"),
 ("def IsRepK (sub : List (ExprK K)) {n : ℕ} (T : TowerK K n) (vals : List (ℕ × LvlK K n)) (S : ExpLog L)\n    (X : L) (φ : LvlK K n →+* L) : Prop :=\n  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (LvlK.x n) = X ∧",
  "def IsRepK (σ : K →+* L) (sub : List (ExprK K)) {n : ℕ} (T : TowerK K n)\n    (vals : List (ℕ × LvlK K n)) (S : ExpLog L) (X : L) (φ : LvlK K n →+* L) : Prop :=\n  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (LvlK.x n) = X ∧ (∀ c, φ (LvlK.cst n c) = σ c) ∧"),
 ("def ReportOutK.Holds (e : (ExprK K)) (o : ReportOutK) (r : ReportK) (S : ExpLog L) (X : L) : Prop :=\n  ∃ φ : LvlK K o.n →+* L, IsRepK e.subterms o.T o.vals S X φ ∧",
  "def ReportOutK.Holds (σ : K →+* L) (e : (ExprK K)) (o : ReportOutK) (r : ReportK) (S : ExpLog L)\n    (X : L) : Prop :=\n  ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧"),
]

for old, new in CHANGES:
    k = src.count(old)
    if k == 0: print("CHANGE NOT FOUND:", old[:70]); sys.exit(1)
    src = src.replace(old, new); counts.append(("CHANGE " + old[:50], k))
# eval takes σ (v2, review L-5: counted, and the v1 no-op `.replace` with identical strings removed)
src, n = re.subn(r"\.eval S X", ".eval σ S X", src); counts.append((r"SUB \.eval S X -> .eval σ S X", n))

# docstrings only (v2, review L-5): constants are read in `K`, and the κ rule is the root-of-unity rule
DOCS = [
 ("`uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constant `log κ`); kind\n  **`undefined`** when `κ = −1` (v3): then `−1 ∈ P` would follow, and no structure has that;",
  "`uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ K`, `κ ≠ 1` (a new constant `log κ`); kind\n  **`undefined`** when `κ` is a root of unity (ADR 0018, E3): then `κ ∈ P` with `κᵐ = 1` would\n  follow, and no structure has that;"),
 ("`N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0`", "`N·a = q + Σ kⱼθⱼ`, `q ∈ K`, `q ≠ 0`"),
 ("(`vᵇ = κ·hᵃ`, `κ ∈ ℚ`, `1 ≤ |a| ≤ 4`,", "(`vᵇ = κ·hᵃ`, `κ ∈ K`, `1 ≤ |a| ≤ 4`,"),
 ("related by `vᵇ = κ·uᵃ` (`κ ∈ ℚ`,", "related by `vᵇ = κ·uᵃ` (`κ ∈ K`,"),
]
for old, new in DOCS:
    k = src.count(old)
    if k == 0: print("DOC NOT FOUND:", old[:70]); sys.exit(1)
    src = src.replace(old, new); counts.append(("DOC " + old[:50], k))

# 3. K-dependent structures take K explicitly (Part R′: a type parameter, as `TowerK K`)
PARAM = "(K : Type) [Field K] [DecidableEq K] [CharZero K]"
for name in ["St", "RepOutK", "ReportK", "ReportCertK", "ReportOutK", "BuildOut"]:
    src, n1 = re.subn(rf"^(structure|inductive) {name} where", rf"\1 {name} {PARAM} where", src, flags=re.M)
    src, n2 = re.subn(rf"(?<![.\w]){name}(?![.\w])(?! {re.escape(PARAM)})", f"({name} K)", src)
    # undo inside declarations and namespace lines
    src = src.replace(f"structure ({name} K) {PARAM}", f"structure {name} {PARAM}")
    src = src.replace(f"inductive ({name} K) {PARAM}", f"inductive {name} {PARAM}")
    src = src.replace(f"namespace ({name} K)", f"namespace {name}").replace(f"end ({name} K)", f"end {name}")
    counts.append((f"PARAM {name}", n1 + n2))
# drop the renamed ratOf body (replaced by the header's constOfK)
i = src.index("/-- A rational constant of `LvlK K n`, if it is one")
j = src.index("/-- Lift an element `k` levels up. -/")
src = src[:i] + src[j:]; counts.append(("DROP ratOf body", 1))

for p, n in counts: print(f"{n:4d}  {p}".replace("\n", "⏎"))
hdr = '''import M2I.T
import M2I.E

/-! # ADR 0018 draft, part CK: ADR 0008's checker and builder (D3–D7) over `K`, generated by
`~/scratch/adr18/gen_ck.py` from the signed-off text (substitution table and listed changes). -/

universe u

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **CK0 (new).** A constant of `K` inside level `n`, if `v` is one. Replaces `ratOf`; called by
the builder only (`decideK`, `powRatio`): the checker re-decides every `κ` and `q` it reads. The
re-checks `LvlK.cst n c = v` are redundant on reduced fractions (the ADR, M-2: mutants Q9, Q13 are
equivalent) and are kept as defensive code; nothing relies on them. -/
def constOfK : {n : ℕ} → LvlK K n → Option K
  | 0, v =>
    let f : Frac K := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      let c := f.1.num.coeff 0 / f.1.den.coeff 0
      if LvlK.cst 0 c = v then some c else none
    else none
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      match constOfK (n := n) (f.1.num.coeff 0 / f.1.den.coeff 0) with
      | some c => if LvlK.cst (n + 1) c = v then some c else none
      | none => none
    else none

/-- **CK0 (new).** The root-of-unity search bound: `2·dim² + 2` (every root of unity in a
number field of degree `d` has order `m` with `φ(m) ≤ d`, so `m ≤ 2d²`). -/
def rouBound (K : Type) [Field K] [ConstCoords K] : ℕ := 2 * ConstCoords.dim K ^ 2 + 2

'''
out = Path.home()/"scratch/adr18/lean/M2I/CK.lean"
out.parent.mkdir(exist_ok=True)
out.write_text(hdr + src + "\nend Risch.M2I\n")
print("wrote", out, len(src.splitlines()), "lines")
```

```lean
import M2I.T
import M2I.E

/-! # ADR 0018 draft, part CK: ADR 0008's checker and builder (D3–D7) over `K`, generated by
`~/scratch/adr18/gen_ck.py` from the signed-off text (substitution table and listed changes). -/

universe u

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **CK0 (new).** A constant of `K` inside level `n`, if `v` is one. Replaces `ratOf`; called by
the builder only (`decideK`, `powRatio`): the checker re-decides every `κ` and `q` it reads. The
re-checks `LvlK.cst n c = v` are redundant on reduced fractions (the ADR, M-2: mutants Q9, Q13 are
equivalent) and are kept as defensive code; nothing relies on them. -/
def constOfK : {n : ℕ} → LvlK K n → Option K
  | 0, v =>
    let f : Frac K := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      let c := f.1.num.coeff 0 / f.1.den.coeff 0
      if LvlK.cst 0 c = v then some c else none
    else none
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      match constOfK (n := n) (f.1.num.coeff 0 / f.1.den.coeff 0) with
      | some c => if LvlK.cst (n + 1) c = v then some c else none
      | none => none
    else none

/-- **CK0 (new).** The root-of-unity search bound: `2·dim² + 2` (every root of unity in a
number field of degree `d` has order `m` with `φ(m) ≤ d`, so `m ≤ 2d²`). -/
def rouBound (K : Type) [Field K] [ConstCoords K] : ℕ := 2 * ConstCoords.dim K ^ 2 + 2

inductive Ann where
  | plain
  | gen
  | rw (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D3.** A representation certificate: positions of `e.subterms` in visiting order (children
before parents, each once, all of them), each with its witness. The tower, the values and every
identity are **computed** by the checker (D4); nothing here is problem data. -/
structure RepCertK where
  visit : List (ℕ × Ann)


/-! ## D4: the checker -/

/-- The checker's state: the tower built so far and the value of each visited position, at the
current top level. -/
structure St (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  val : List (ℕ × LvlK K n)

namespace St

def init : (St K) := ⟨0, .base, []⟩

def get (s : (St K)) (p : ℕ) : Option (LvlK K s.n) := (s.val.find? (·.1 = p)).map (·.2)

def getE (s : (St K)) (p : ℕ) : Except String (LvlK K s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def set (s : (St K)) (p : ℕ) (v : LvlK K s.n) : (St K) := ⟨s.n, s.T, s.val ++ [(p, v)]⟩

/-- Add a step: every value moves up a level; the position's value is the new generator. -/
def push (s : (St K)) (st : StepK K s.n) (p : ℕ) : (St K) :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)]⟩

end St

/-- An exponent list as a vector; the length is checked separately. -/
def vecOf (k : List ℤ) (n : ℕ) : Fin n → ℤ := fun j => k.getD j 0

/-- `Σ kⱼ θⱼ` with integer coefficients. -/
def combZ {n : ℕ} (k : Fin n → ℤ) (g : Fin n → LvlK K n) : LvlK K n := combQK (fun j => (k j : ℚ)) g

/-- The position of a child (subterms are deduplicated, so the index is unique). -/
def posOf (sub : List (ExprK K)) (c : (ExprK K)) : ℕ := sub.idxOf c

/-- **D4, one visit.** Check the witness `a` at position `p` and extend the state. Every value is
computed from the children's values; every identity is decided exactly in `LvlK K` (`DecidableEq`). -/
def visitOne (sub : List (ExprK K)) (s : (St K)) (p : ℕ) (a : Ann) : Except String (St K) := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : (ExprK K)) := s.getE (posOf sub c)
  match node, a with
  | .x, .plain => pure (s.set p (LvlK.x s.n))
  | .cst c, .plain => pure (s.set p (LvlK.cst s.n c))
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
      pure (s.set p (radProdK (vecOf k s.n) s.T.rad))
  | .log b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: log rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ radProdK (vecOf k s.n) s.T.rad then throw s!"position {p}: log identity fails"
      pure (s.set p (combZ (vecOf k s.n) s.T.theta))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **D4.** Run the visits in order. -/
def walk (sub : List (ExprK K)) (vs : List (ℕ × Ann)) : Except String (St K) :=
  vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) St.init

/-- **D4.** Is the tower regular? (ADR 0006's `checkTowerK`, S6.) -/
def regularB {n : ℕ} (T : TowerK K n) : Bool :=
  match checkTowerK T with
  | .regular => true
  | _ => false

/-- **D4.** The checked output: a regular tower, the value of every subterm, and of `e`. -/
structure RepOutK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  top : LvlK K n

/-- **D4.** The representation checker: walk all positions, check regularity, return the tower
and the value of `e` (the last position). -/
def repOfK (e : (ExprK K)) (c : RepCertK) : Except String (RepOutK K) := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularB s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-! ## D5: reports -/

/-- **D5.** A report's claim at the cited position (unvisited, its children visited):
* `undefined`: the argument of an `inv`, of a negative `zpow` or of a `log` is `0`;
* `logConst N k κ`: `uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ K`, `κ ≠ 1` (a new constant `log κ`); kind
  **`undefined`** when `κ` is a root of unity (ADR 0018, E3): then `κ ∈ P` with `κᵐ = 1` would
  follow, and no structure has that;
* `expConst N k q`: `N·a = q + Σ kⱼθⱼ`, `q ∈ K`, `q ≠ 0` (a new constant `e^q`);
* `expRoot N k`: `N·a = Σ kⱼθⱼ`, `N ≥ 2`, `gcd(N, k) = 1`: `exp(a)ᴺ = ∏ρⱼ^{kⱼ}`; kind
  **`rootOverLog`** if some log step has `N ∤ kⱼ` (an `N`-th root of a product with a log step's
  argument, e.g. `√x`; not a claim that the value is outside `ℚ(x)`: `exp(½·log(x²))` is
  `rootOverLog` and is `±x`), otherwise an **exp pair** (a rescaled exp generator expresses it;
  deferred);
* `logRoot N k`: `uᴺ = ∏ρⱼ^{kⱼ}`, `N ≥ 2`, `gcd(N, k) = 1` (a **log pair**: `log u = Σ (kⱼ/N)θⱼ`
  up to the sign of the root; deferred). -/
inductive ReportK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  | undefined
  | logConst (N : ℕ) (k : List ℤ) (κ : K)
  | expConst (N : ℕ) (k : List ℤ) (q : K)
  | expRoot (N : ℕ) (k : List ℤ)
  | logRoot (N : ℕ) (k : List ℤ)

/-- **D5.** A report certificate: the visits before the cited position, the cited position, and
the claim. **The position is a witness** (v2; review M-4): the checker accepts any position that
is unvisited and whose children are all visited, so by itself it does not fix which subterm is
cited; the relation is checked there and is true wherever it is cited. `integrateExpr`'s citation
**is** computed from `e`: it is the builder's (`integrateExpr_report_build`), the next position in
`visitOrderK e` (`build_report_order`). v1 computed the position as the first such position in
index order; the builder could then report at a different one (`log 2 + e¹ + e²`: `failed`). -/
structure ReportCertK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  visit : List (ℕ × Ann)
  pos : ℕ
  rep : (ReportK K)


/-- `gcd(N, k₁, …, kₙ)`. -/
def gcdL (N : ℕ) (k : List ℤ) : ℕ := k.foldl (fun g z => Nat.gcd g z.natAbs) N

/-- Whether step `j` is a log step. -/
def TowerK.isLog : {n : ℕ} → TowerK K n → Fin n → Bool
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases true fun i => TowerK.isLog T i
  | _, .snoc T (.exp _) => Fin.lastCases false fun i => TowerK.isLog T i

/-- The kind of a checked report (computed from the checked data, never supplied). -/
inductive ReportKind where
  | undefined | logConst | expConst | rootOverLog | expPair | logPair
  deriving DecidableEq, Repr

/-- **D5.** The checked output of a report. -/
structure ReportOutK (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  pos : ℕ
  kind : ReportKind

/-- **D5.** May position `p` be cited: in range, unvisited, and every child visited? -/
def citable (sub : List (ExprK K)) (s : (St K)) (p : ℕ) : Bool :=
  (s.get p).isNone && (sub[p]?.map fun e => e.children.all fun c => (s.get (posOf sub c)).isSome)
      == some true

/-- **D5.** The report checker. -/
def checkReportK (e : (ExprK K)) (w : (ReportCertK K)) : Except String (ReportOutK K) := do
  let sub := e.subterms
  let s ← walk sub w.visit
  if !regularB s.T then throw "the tower is not regular"
  let p := w.pos
  if !citable sub s p then throw "the cited position is visited, out of range, or has a child not visited"
  let some node := sub[p]? | throw "the cited position is out of range"
  let ch (c : (ExprK K)) := s.getE (posOf sub c)
  let out (k : ReportKind) : (ReportOutK K) := ⟨s.n, s.T, s.val, p, k⟩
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
      if v ^ N ≠ LvlK.cst s.n κ * radProdK (vecOf k s.n) s.T.rad then throw "logConst: identity fails"
      -- v3 (re-review M-1): `κ = −1` would put `−1 = uᴺ/∏ρᵏ` in `P`, which no structure allows
      -- (`ExpLog.neg_one_not_mem_P`): the cited subterm is defined nowhere
      pure (out (if isRootOfUnityB (rouBound K) κ then .undefined else .logConst))
  | .expConst N k q, .exp b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ q = 0 ∨ gcdL N k ≠ 1 then throw "expConst: shape"
      if (N : LvlK K s.n) * v ≠ LvlK.cst s.n q + combZ (vecOf k s.n) s.T.theta then
        throw "expConst: identity fails"
      pure (out .expConst)
  | .expRoot N k, .exp b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "expRoot: shape"
      if (N : LvlK K s.n) * v ≠ combZ (vecOf k s.n) s.T.theta then throw "expRoot: identity fails"
      let kv := vecOf k s.n
      let alg := (List.finRange s.n).any fun j => TowerK.isLog s.T j && (kv j % (N : ℤ) != 0)
      pure (out (if alg then .rootOverLog else .expPair))
  | .logRoot N k, .log b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "logRoot: shape"
      if v = 0 ∨ v ^ N ≠ radProdK (vecOf k s.n) s.T.rad then throw "logRoot: identity fails"
      pure (out .logPair)
  | _, _ => throw "the report does not fit the cited node"

/-! ## D6: what the reports mean (statements) -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D6.** `φ` represents the visited subterms: a differential ring hom from the top level,
`x ↦ X`, each visited position's value to the subterm's value. -/
def IsRepK (σ : K →+* L) (sub : List (ExprK K)) {n : ℕ} (T : TowerK K n)
    (vals : List (ℕ × LvlK K n)) (S : ExpLog L) (X : L) (φ : LvlK K n →+* L) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (LvlK.x n) = X ∧ (∀ c, φ (LvlK.cst n c) = σ c) ∧
    ∀ pv ∈ vals, φ pv.2 = (sub.getD pv.1 .x).eval σ S X

/-- **D6.** The claim of a checked report, in `S` at `X`, for `e` defined there. `undefined`
claims that `e` is defined nowhere (stated separately, `report_undefined`). The others give a
representation of the visited subterms and the relation at the cited subterm. -/
def ReportOutK.Holds (σ : K →+* L) (e : (ExprK K)) (o : (ReportOutK K)) (r : (ReportK K)) (S : ExpLog L)
    (X : L) : Prop :=
  ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧
    match r, e.subterms.getD o.pos .x with
    | .logConst N k κ, .log b =>
        ∃ c ∈ S.A, c′ = 0 ∧ S.E c = σ κ ∧
          (N : L) * S.Lg (b.eval σ S X) = c + φ (combZ (vecOf k o.n) o.T.theta)
    | .expConst N k q, .exp b =>
        σ q ∈ S.A ∧ (S.E (b.eval σ S X)) ^ N = S.E (σ q) * φ (radProdK (vecOf k o.n) o.T.rad)
    | .expRoot N k, .exp b =>
        2 ≤ N ∧ (S.E (b.eval σ S X)) ^ N = φ (radProdK (vecOf k o.n) o.T.rad)
    | .logRoot N k, .log b =>
        2 ≤ N ∧ (b.eval σ S X) ^ N = φ (radProdK (vecOf k o.n) o.T.rad) ∧
          (N : L) * S.Lg (b.eval σ S X) = φ (combZ (vecOf k o.n) o.T.theta)
    | _, _ => True

end Meaning


/-! ## D7: the builder (untrusted search; its output is checked by D4/D5) -/

/-- Lift an element `k` levels up. -/
def liftK : (k : ℕ) → {i : ℕ} → LvlK K i → LvlK K (i + k)
  | 0, _, a => a
  | k + 1, _, a => LvlK.up (liftK k a)

/-- The `i`-th generator (`0` is `x`) of `LvlK K m`. -/
def genAt (m i : ℕ) : LvlK K m := if h : i < m + 1 then LvlK.gens m ⟨i, h⟩ else 0

/-- The `exp` and `log` subterms that occur **inside some `exp` argument**, children first
(positions in `e.subterms`): the only ones the exp groups' free reading needs as generators. (v1
first used all `exp`/`log` subterms; `spanQK` at `LvlK K 3` then took 480–625 s on two test inputs.)
-/
def elPos (sub : List (ExprK K)) : List ℕ :=
  let inner : List (ExprK K) := sub.flatMap fun e => match e with
    | .exp a => a.subterms.filter fun s => match s with
      | .exp _ | .log _ => true
      | _ => false
    | _ => []
  (List.range sub.length).filter fun p => match sub[p]? with
    | some s => s ∈ inner
    | none => false

/-- **The free reading** of an expression: its `exp`/`log` subterms as independent generators of
`LvlK K m` (`m` = their number). `none` on a division by `0`. Used only to order the visits. -/
def freeVal (sub : List (ExprK K)) (m : ℕ) (els : List ℕ) : (ExprK K) → Option (LvlK K m)
  | .x => some (LvlK.x m)
  | .cst c => some (LvlK.cst m c)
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

/-- The relative exponent `a/b` of `v` against `h` (`vᵇ = κ·hᵃ`, `κ ∈ K`, `1 ≤ |a| ≤ 4`,
`1 ≤ b ≤ 4`), if any: the log groups' test (untrusted; a bounded search, enough for the forms in
the review, L-5). S5 (re-review L-1 follow-up): `a` is signed, so `log(x⁻²)` groups with
`log x`; v3 searched `1 ≤ a ≤ 4` only. -/
def powRatio {m : ℕ} (h v : LvlK K m) : Option ℚ :=
  if h = 0 ∨ v = 0 then none else
  let as : List ℤ := [1, 2, 3, 4, -1, -2, -3, -4]
  let cands := (List.range 4).flatMap fun b => as.map fun a => (a, (b + 1 : ℕ))
  (cands.find? fun ab => (constOfK (v ^ ab.2 / h ^ ab.1)).isSome).map fun ab => (ab.1 : ℚ) / ab.2

/-- Group `(position, free value)` pairs: a member joins the first group whose head it relates
to by `rel` (`some c`, `c ≠ 0`), with factor `|c|`; else it starts a group (factor `1`). Returns
each group of two or more members' smallest-factor member (the **base**). -/
def groupBases {m : ℕ} (rel : LvlK K m → LvlK K m → Option ℚ) (items : List (ℕ × LvlK K m)) : List ℕ :=
  let groups : List (LvlK K m × List (ℚ × ℕ)) := items.foldl (fun gs pv =>
    match gs.findIdx? (fun g => ((rel g.1 pv.2).filter (· ≠ 0)).isSome) with
    | some i =>
      let hd : LvlK K m := (gs[i]?.map (·.1)).getD 1
      let c := (rel hd pv.2).getD 1
      gs.modify i fun g => (g.1, g.2 ++ [(|c|, pv.1)])
    | none => gs ++ [(pv.2, [(1, pv.1)])]) []
  groups.filterMap fun g =>
    if g.2.length < 2 then none else
    (g.2.foldl (fun best cp => match best with
      | none => some cp
      | some b => if cp.1 < b.1 then some cp else some b) none).map (·.2)

/-- The **signature** of a `log` argument: the positions of the `exp`/`log` subterms inside it.
Log groups form only within one signature, read in `LvlK K` of that signature's size. A group can
be missed (an `exp` rewrite inside changes it, `powRatio`'s search is bounded); that costs a
report, never a wrong answer (v3, re-review L-1). S5 (the L-1 follow-up): the signature is sorted,
so `log((log x·eˣ)²)` and `log(eˣ·log x)` share one (v2: reading
all `log` arguments over every inner `exp`/`log` subterm took 363 s on `log(eˣ) + exp(log x) +
log(log x)`, `constOfK` at `LvlK K 2` about 4 s per call). -/
def logSig (sub : List (ExprK K)) (a : (ExprK K)) : List ℕ :=
  (dedupKeep ((a.subterms.filter fun s => match s with
    | .exp _ | .log _ => true
    | _ => false).map (posOf sub))).mergeSort (· ≤ ·)

/-- **D7, the base-generator-first order. A provenance body (v3, re-review M-2; signed off with
`decideK` and `buildK`):** its correctness is not needed for soundness (every certificate the
checker accepts gives a true answer), only for *which* true answer `integrateExpr` gives. **Exp groups:** read every `exp` argument freely
(`freeVal`, over `elPos`); the `exp` subterms whose free arguments differ by a nonzero rational
factor. **Log groups** (v2, review L-5): the `log` subterms with the same signature (`logSig`)
whose free arguments, read over that signature, are related by `vᵇ = κ·uᵃ` (`κ ∈ K`,
`1 ≤ a, b ≤ 4`). In each group of two or more, the member with the smallest absolute factor
(exponent) is the base. The visiting order is each base's subterms (children first; bases
in position order), then all positions in post-order. Untrusted: any children-first order is
accepted by the checker; the order is part of `integrateExpr`'s body (`build_rep_order`,
`build_report_order`). -/
def visitOrderK (e : (ExprK K)) (baseFirst : Bool := true) : List ℕ :=
  let sub := e.subterms
  let all := List.range sub.length
  if !baseFirst then all else
  let els := elPos sub
  let m := els.length
  let exps : List (ℕ × LvlK K m) := all.filterMap fun p => match (sub[p]? : Option (ExprK K)) with
    | some (ExprK.exp a) => (freeVal sub m els a).map fun v => (p, v)
    | _ => none
  let expRel (h v : LvlK K m) : Option ℚ :=
    if h = 0 then none else (spanQK (fun _ : Fin 1 => h) v).map (· 0)
  let logs : List (ℕ × (ExprK K)) := all.filterMap fun p => match (sub[p]? : Option (ExprK K)) with
    | some (ExprK.log a) => some (p, a)
    | _ => none
  let sigs : List (List ℕ) := (logs.map fun pa => logSig sub pa.2).foldl
    (fun acc g => if g ∈ acc then acc else acc ++ [g]) []
  let logBases : List ℕ := sigs.flatMap fun g =>
    groupBases powRatio ((logs.filter fun pa => logSig sub pa.2 = g).filterMap fun pa =>
      (freeVal sub g.length g pa.2).map fun v => (pa.1, v))
  let bases := (groupBases expRel exps ++ logBases).mergeSort (· ≤ ·)
  let pre := bases.flatMap fun p => match sub[p]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  dedupKeep (pre ++ all)

/-- **D7.** The builder's outcome (unchecked). -/
inductive BuildOut (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  | rep (c : RepCertK)
  | report (w : (ReportCertK K))
  | failed (msg : String)


/-- **D7, a provenance body (v3, re-review M-2).** The witness at one position, or a report (structure-theorem witnesses, ADR 0006:
`spanQK` on the step targets; `N = denL r`, `kⱼ = N·rⱼ`; `q`, `κ` read off with `constOfK`). -/
def decideK (sub : List (ExprK K)) (s : (St K)) (p : ℕ) : Except (Option (ReportK K)) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : (ExprK K)) : Except (Option (ReportK K)) (LvlK K s.n) :=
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
      match spanQK s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match constOfK ((N : LvlK K s.n) * v - combZ (vecOf k s.n) s.T.theta) with
        | none => throw none
        | some q =>
          if q ≠ 0 then throw (some (.expConst N k q))
          else if N = 1 then pure (.rw 1 k) else throw (some (.expRoot N k))
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      match spanQK s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        match constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad) with
        | none => throw none
        | some κ =>
          if κ ≠ 1 then throw (some (.logConst N k κ))
          else if N = 1 then pure (.rw 1 k) else throw (some (.logRoot N k))
  | _ => pure .plain

/-- **D7, a provenance body (v3, re-review M-2).** The builder: visit in `visitOrderK`, decideK each witness, advance with the checker's
own step (`visitOne`), and stop at the first report. -/
def buildK (e : (ExprK K)) (baseFirst : Bool := true) : (BuildOut K) :=
  let sub := e.subterms
  let rec go : List ℕ → (St K) → List (ℕ × Ann) → (BuildOut K)
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decideK sub s p with
      | .error (some r) => .report ⟨acc, p, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrderK e baseFirst) St.init []


end Risch.M2I
```
