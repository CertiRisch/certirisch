# ADR 0037: the analytic model, stages A0–A2 (germs of meromorphic functions as a realization target; `notElementary` and ADR 0026's `integral` as statements about functions)

- **Status:**
  - **Stage A2: signed off by the lead (2026-11-17)** on draft v1 plus the review's resolutions
    (A2-H, D-G, D-R, NV3, D4 as amended by L-3). Built on branch `adr37-a2` (see "A2 build log"),
    merged through `gate_merge.sh`.
  - **Stage A1: draft v1 reviewed, not signed off.** The review is
    `notes/reviews/2026-11-17-adr37.md`. A1 v2 (H-1, M-1 to M-3, L-1, L-4, L-5) is on branch
    `adr37-a1`, for a targeted re-review.
  - The Lean draft (Appendix A) and tests (Appendix B) are in `~/scratch/adr37/lean/`. Copies, with T1's prototype `AlgClosed.lean`, A2's first prototype
  `A2.lean` and the mutation spec, are in `notes/research/analytic-model/adr37/` on branch
  `adr37-analytic-model`.
- **Number:** reserved in `RESERVED.md` (`92095dca`, rule 14b).
- **From:** spike S8-A (`spike/analytic-model`, `27605c40`;
  `notes/research/analytic-model/REPORT.md` there), and the lead's decisions D1–D4 on it
  (2026-11-17, below).
- **Session:** the analytic-model session; worktree `~/scratch/wt-adr37`.

## Summary

Today every answer is proved in formal realizations (differential fields, ADR 0005/0030 models),
which cannot see signs or branches. This ADR makes two kinds of answer into statements about
actual functions, through one object: the **field of meromorphic germs at a point**, `M z₀`
(over `ℝ` or `ℂ`, `′ = d/dz`, constants exactly `ℝ` or `ℂ`; prototype P1, proved).

1. **A1, `notElementary` (risch's towers).** If `risch T f = .notElementary`, then in every
   realization `ρ` of `T` in a `′`-closed subfield `K` of the complex germ field at `z₀`, **no
   elementary germ** has derivative `ρ f` (T7, `risch_notElementary_germ`). "Elementary germ" is
   decision D2: finitely many exp/log/algebraic adjunctions over `ℂ(z)` inside the germ field
   (`IsElementaryGerm`, a new definition for sign-off). The spike's four conditions are the
   hypotheses: (a) `K` is the realization's own field (`Realization.gen`); (b) constants `ℂ`;
   (c) D2; (d) `ρ` is given, and its existence is non-vacuity NV2. Non-vacuity NV1 is a closed
   analytic theorem: **at every `z₀ ∈ ℂ`, no elementary germ is an antiderivative of
   `exp(−z²)`** (through T4 and the library's H6, not through `risch`).
2. **A2, ADR 0026's `integral` (`integrateC`).** If `integrateC e G x₀` answers `integral` with
   precision `p`, then for every real `r` with `|r − x₀| ≤ 2^{-p}`,
   `HasDerivAt (fun t => realValAt t G) (realValAt r e) r` (A2-H, `integrateC_hasDerivAt`).
   That is `G′ = e` as real functions on the certified closed interval. **Proved in the draft**
   against `main`'s KC3 (`integrateC_sound`) and KC8 (`integrateC_sample`), with the standard
   axioms only. It uses the real exp/log structure on the real germ field (`realS`, P2, proved).

What is proved, what is `sorry`, and where the risk is:

| part | content | in the draft |
|---|---|---|
| germ field (D-G) | `M z₀`, field, `Differential`, `Algebra 𝕜`, `CharZero`, constants exactly `𝕜` | proved |
| real structure (D-R) | `realS r : ExpLog (M r)`, `bridge`, `hasDerivAt_of_formal` | proved |
| A2-H | `integrateC_hasDerivAt` | **proved** (against `main`) |
| NV3 | some run answers `integral` | **proved** at A2 (`Test/Adr37Path.lean`, kernel; the reviewer's proof) |
| D2 | `ElemOver`, `ratZ`, `IsElementaryGerm` | definitions; sanity tests proved |
| T1 | algebraic steps keep `′`-closure | **proved** |
| T2–T7 | the transfer | `sorry`, with plans |
| NV1, NV2, C1 | non-vacuity, the control | `sorry`, with plans |

No answer changes (rule 14): this ADR adds meanings; it does not touch `risch`, `integrateExpr`
or `integrateC`.

## The lead's decisions (2026-11-17), as this ADR applies them

- **D1: per-point germs** (not ADR 0008 D2's interval fraction field). A statement at every point
  of an interval is a statement on the interval (A2-H is one).
- **D2: an elementary tower inside the germ field**, finitely many exp/log/algebraic adjunctions
  over `ℂ(x)`, stated as a definition with sanity tests: D-A1 to D-A3 below, tests in Appendix B,
  non-vacuity NV1.
- **D3: the pointwise integral first.** A2-H is pointwise at every point of the certified
  interval. Whole-domain branch-consistent statements and risch's `integral` through its
  certificate (report stages A5–A6) are not in this ADR.
- **D4: amend ADR 0008 D2's docstring** by a recorded amendment, docstring only. As amended by
  the review's L-3 (the lead, 2026-11-17):
  - **The real-model sentences are replaced.** The span runs from "**The intended real model**"
    to "(`conditions`)." in the `ExpLog` docstring, `Risch/Build/Expr.lean`. The new text:

    > **The intended real model** (ADR 0037, `Risch.Analytic.realS`): the field of meromorphic
    > germs at a point `r`, `A` the germs analytic at `r`, `P` those positive at `r`,
    > `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`; a statement at every point of an interval is a
    > statement on the interval. So `A ≠ L`: `exp(1/x)` is undefined at `r = 0` (`conditions`).

  - **The complex-model sentence is deferred to A3**, unchanged now. A3's first task will
    probably change it.
  - **The record is `0008-amendment-A-d2-docstring.md`**, the established letter convention, not
    "D4", which would read as ADR 0008's own D4.
  - **ADR 0026's F1 is closed.** The old text's "stage S7, a separate ADR" was F1, and A2-H
    discharges F1's purpose in pointwise form (decision D1). F1 now records its closure (ADR 0026,
    Follow-ups).
  - **`A ≠ L` is tested** (L-5): `inv_X_not_mem_A` in `Test/Adr37.lean`.
  - **It goes through the gate.** The change is to a `.lean` file, so it is not
    documentation-only and merges with A2 through `gate_merge.sh`. `Test/Adr8Statements.lean`
    does not check docstrings.

## Corrections to the spike report (rule 5)

1. **The transfer moves earlier.** The report put the `notElementary` transfer in A3/A4. It needs
   no exp/log structure on the complex germ field, only a realization (a hypothesis) and the
   library's `HasElementaryIntegralAnyConstants`. So it is A1 here (T1–T7), and A1's estimate
   grows (below).
2. **Non-vacuity without `risch`.** NV1 uses the library's `gaussian_not_elementary` (H6) directly
   on the subfield `ℂ(z)(e^{−z²})` of the germ field. It needs no complex exp/log structure and no
   kernel run, and it holds at every `z₀ ∈ ℂ` (no branch: `exp` is entire).
3. **ADR 0026 S3 is built** (`07711a7`), so A2 no longer waits for KC3/KC8. A2-H is proved.
4. **`integrateExpr`'s `notElementary` at real points stays in A3.** It needs the complex
   real-point structure (the D4 docstring's complex model), which this ADR does not define.

## Context

- `Realization T C L` (`Risch/Tower/Realization.lean`, S12) and `RischResult.Holds`
  (`Risch/Run/RischSound.lean:417`): `notElementary` means `¬ HasElementaryIntegralAnyConstants L
  (ρ.ρ f)` in every realization; `risch_sound` holds for every `C` algebraically closed of
  characteristic 0 (`Risch/Structure/Switch.lean:49`).
- `IsElementaryOver`, `ElementaryTower`, `HasElementaryIntegralAnyConstants`
  (`Risch/DifferentialAlgebra/Elementary.lean`); `restrictDifferential`,
  `differentialAlgebra_restrict_top`, `adjoin_deriv_mem` (`Risch/DifferentialAlgebra/Restrict.lean`);
  `IsElementaryOver.map` (`Risch/Monomial/ElemExtend.lean`).
- `integrateC`, `IntResultC.Holds`, KC3 `integrateC_sound`, KC8 `integrateC_sample`
  (`Risch/Const/Defs.lean`, `Risch/Const/Sound.lean`); `realValAt`, `Cond.RealHoldsAt`
  (`Risch/Interval/Eval.lean`).
- Mathlib (all `#check`ed on the pin): `MeromorphicAt` (`inv`, `deriv`,
  `eventually_eq_zero_or_eventually_ne_zero`), `Filter.Germ`, `Field.ofIsUnitOrEqZero`,
  `Filter.EventuallyEq.nhdsNE_deriv`, `analyticAt_rexp`, `analyticAt_log`, `AnalyticAt.clog`,
  `Complex.log_exp`, `Differential.deriv_aeval_eq`, `Differential.coeff_mapCoeffs`,
  `Polynomial.Separable.aeval_derivative_ne_zero`, `Irreducible.separable`,
  `DifferentiableOn.isExactOn_ball`. Mathlib has no field of meromorphic germs and no derivation
  on one; this ADR builds them.

## Scope

In: A0 (this ADR), A1 (the germ field, D2, the transfer T1–T7, NV1, NV2, C1), A2 (the real
structure, A2-H, NV3), the D4 docstring amendment.

Out (later ADRs): A3, the complex structure on germs and `integrateExpr`'s `notElementary` at
points (first task below); A4, elementary-germ sanity beyond NV1 and the expression corollary;
A5, risch's `integral` through its certificate; A6, interval/domain integrals and real-form
certificates; A7, algebraic steps in `integrateExpr`'s towers.

**A3's first task (spike report §3.1(d)): the exponential's domain for `e^{ix}`.** The D4
docstring's complex model takes `A` to be the germs holomorphic at `z₀` with `f z₀ ∈ ℝ`, so that
`Lg ∘ E = id` near `z₀`. At a real point `r`, the argument of `e^{ix}` is `i·x`, with value `i·r`,
not real, so `e^{ix}` is outside `A` and trig integrands are undefined in that structure. A3
must choose `A` per point (e.g. all holomorphic germs, with `Lg` on a germ-dependent branch, and
`Lg_E` checked against `ExpLog`'s laws), or work at points off the real axis. This is our reading;
it is not prototyped.

## Definitions for sign-off (Lean text: Appendix A)

All in namespace `Spike` in the draft; at build, `Risch.Analytic` in `Risch/Analytic/`.

**D-G, the germ field** (generic over `{𝕜} [RCLike 𝕜]`, `z₀ : 𝕜`):

- `G z₀ := Germ (𝓝[≠] z₀) 𝕜` (germs on the punctured neighbourhood);
- `IsMer`, `merSub : Subring (G z₀)` (the meromorphic ones), `M z₀ := merSub z₀`;
- `noncomputable instance : Field (M z₀)` (`Field.ofIsUnitOrEqZero`; a meromorphic germ is
  eventually zero or eventually nonzero);
- `gderiv`, `D0`, `Dz : Derivation ℤ (M z₀) (M z₀)` (`deriv` on representatives);
- **`instance : Differential (M z₀)`**: a new global `Differential` instance, on a new type only
  (it cannot change the meaning of an existing type's derivation);
- `mk`, `constHom`, **`instance : Algebra 𝕜 (M z₀)`**, `X z₀ := mk z₀ id _`,
  **`instance : CharZero (M z₀)`**.

Sanity tests (Appendix B, proved): `X′ = 1` over `ℝ` and over `ℂ` at `z₀ = i`; `c′ = 0`;
`X ∉ 𝕜`; constants exactly `𝕜` (`constants`); `(e^z)′ = e^z`.

**D-R, the real structure** (`r : ℝ`): `Aset r`, `Aₛ r` (germs analytic at `r`), `Pₛ r` (those
positive at `r`), `Eₛ r = Real.exp ∘ ·`, `Lgₛ r = Real.log ∘ ·`, **`realS r : ExpLog (M r)`**
(all seven laws proved), `RealLocal`. Tests: the honest control and negative controls 1–2
(Appendix B).

**D2, elementary germs** (`z₀ : ℂ`):

- **D-A1** `ElemOver z₀ K g`: there are `n` and `t : Fin n → M z₀` with each `t i` satisfying
  `IsElementaryOver` (the library's Bronstein Def. 5.1.3: algebraic, a logarithm, or an
  exponential) over `K⟮t '' Iio i⟯`, and `g ∈ K⟮range t⟯`.
- **D-A2** `ratZ z₀ := ℂ⟮X z₀⟯`.
- **D-A3** `IsElementaryGerm z₀ g := ElemOver z₀ (ratZ z₀) g`.

Sanity tests (Appendix B, proved): `X` is elementary (no steps); `e^z` is elementary (one
exponential step: `logDeriv t = X′`); over `K = ⊤` every germ is "elementary" (the degenerate
base, so the base matters). The test that fails if D2 were trivial is NV1 (`sorry` now; a build
obligation of A1, and mutation debt P2 below).

## Statements for sign-off (Appendix A)

| id | name | statement (short) | status |
|---|---|---|---|
| A2-H | `integrateC_hasDerivAt` | `integrateC e G x₀ = .integral …` (precision `p`) → `∀ r, \|r − x₀\| ≤ 1/2^p → HasDerivAt (realValAt · G) (realValAt r e) r` | proved |
| D-R′ | `hasDerivAt_of_formal` | an identity `e = G′` in every char-0 `ExpLog` structure with `X′ = 1`, plus `e`'s and `G`'s conditions at `r` in the real reading → `HasDerivAt` at `r` | proved (P2) |
| NV3 | `integrateC_integral_exists` | `∃ e G x₀, ∀ w, integrateC e G x₀ ≠ .refused w` | proved at A2 (`Test/Adr37Path.lean`) |
| T1 | `deriv_mem_adjoin_of_isAlgebraic` | `t` algebraic over a `′`-closed `F` → `t′ ∈ F⟮t⟯` | proved |
| T2 | `elemOver_closed` | a germ tower over a `′`-closed `K` generates a `′`-closed field | `sorry` |
| T3 | `hasElemAny_of_elemOver` | an elementary germ antiderivative of `a ∈ K` → `HasElementaryIntegralAnyConstants K a` (restricted derivation) | `sorry` |
| T4 | `not_elemOver_of_formal` | the transfer: the formal negative → no elementary germ antiderivative over `K` | proved from T3 |
| T5 | `elemOver_mono` | `K ≤ K'` → `ElemOver K g → ElemOver K' g` | `sorry` |
| T6 | `ratZ_le_of_deriv_one` | `y ∈ K`, `y′ = 1` → `ℂ(z) ≤ K` | `sorry` |
| T7 | `risch_notElementary_germ` | **A1 headline** (Summary, item 1) | `sorry` |
| NV1 | `gaussian_germ_not_elementary` | `∀ z₀ : ℂ`, no elementary germ `g` with `g′ = e^{−z²}` | `sorry` |
| NV2 | `risch_germ_nonvacuous` | some `T`, `f` with `risch T f = .notElementary` and a realization in a germ field | `sorry` |
| C1 | `exists_primitive_germ` | every germ analytic at `z₀` has an antiderivative in `M z₀` | `sorry` |

Each `sorry` has a plan in its docstring (Appendix A). A2-H's proof is short. It takes the
conditions at `r` from KC8, then applies KC3 inside `realS r` (`L := M r`, `X := X r`). The
side-condition classes do not matter, because a defined `G` satisfies all its conditions
(`defined_iff_conditions`). The last step is `hasDerivAt_of_formal`. A formal identity of germs
holds only on the punctured neighbourhood, but `bridge` makes both sides analytic at `r`, so they
agree at `r`.

## Stages, estimates, stop triggers

Estimates are in Lean lines, including tests; they are this session's guesses.

| stage | content | done in the draft | estimate (remaining) |
|---|---|---|---|
| A0 | this ADR, review, sign-off | draft v1 | — |
| A1 | germ field port (`Risch/Analytic/Germ.lean`), D2, T1–T7, NV1, NV2, C1, tests, statement check | germ field, D2, T1, T4 proved | 700–1,500 |
| A2 | real structure port (`Risch/Analytic/Real.lean`), A2-H, NV3, D4 amendment, tests, statement check | `realS`, `bridge`, A2-H proved | 150–400 |

The report's A1 + A2 estimate was 1,100–2,200; this one is 850–1,900 remaining, with the transfer
moved in (correction 1) and A2 mostly done.

Order: A2 first (it is nearly built, and it is the user-visible statement: ADR 0026's answers as
derivatives of real functions), then A1. One branch per stage; a merge at the end of each (rule 12;
A2's merge carries the D4 docstring change, so it goes through the gate).

Stop triggers (stop and report to the lead):

- **A1-S1:** T3's transport (germ tower in `M` → `ElementaryTower K L` in the subfield `L`) passes
  400 lines. Fallback to propose, not to take: restate D-A1 with an `IntermediateField`-valued
  tower, which needs re-sign-off.
- **A1-S2:** NV1's transcendence of the `e^{−z²}` germ over `ℂ(z)` needs more than the library's
  `s3_exp_core`-type lemma plus `not_isLogDerivRadical_algebraMap_polynomial`, or passes 250 lines.
- **A1-S3:** NV2 has no proof of `risch T f = .notElementary` on any tower with a germ realization
  within 400 lines. No kernel evaluation of `risch` on `Lvl` exists (`RatFunc`), so the route is
  completeness on log towers (`risch_ne_unknown_of_logTower`, `risch_ne_internal`) plus a formal
  non-elementarity of `li`, which is still to be found or proved. If it stops, T7 does not merge
  as a headline, and the failure-site row "no realization exists" stays open.
- **A1-S4:** any signed-off definition must change (`Realization`, `IsElementaryOver`,
  `HasElementaryIntegralAnyConstants`, `ExpLog`), or the `Differential (M z₀)` instance clashes
  with `restrictDifferential` or Mathlib's instances on intermediate fields.
- **A2-S1:** KC3/KC8's statements on `main` differ from those A2-H was proved against
  (`92095dca`).
- **A2-S2:** any declaration needs an axiom outside the three.
- **A2-S3:** NV3's kernel proof (`decide +kernel` on `integrateC (1/x) (log x) 2`) exceeds the 300 s
  test budget. Then NV3 is evidenced by a `#guard` only, recorded as debt, and A2-H's failure-site
  row "no run answers `integral`" stays open.
- **Timebox:** A2 1.5 days, A1 3 days. Past it, stop and report.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No new checker or stage is introduced. The new statements are meanings and transfers.

| statement | input | kind |
|---|---|---|
| A2-H | `e` | problem data (the integrand) |
| A2-H | `G`, `x₀` | witnesses (as in ADR 0026; the run computes the tower, values, identity and conditions from `e` and `G`) |
| A2-H | `c, s, hw, hid, hfam, p, hsample` | fixed by `hint` from the run's own output (KC5: the certificate is the builder's) |
| A2-H | `r` | quantified (every point of the certified interval) |
| T7 | `T`, `f` | problem data; the answer is `risch`'s own (`hr`) |
| T7 | `z₀`, `K`, `hK`, `ρ` | quantified (every realization in every germ field) |
| T4 | `K`, `a` | quantified |
| D2 | `t` (the generators) | existential inside the meaning; not supplied by a producer |

Nothing a producer supplies is cited as a sub-problem.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p` | not applicable: `M z₀` has characteristic 0 (`CharZero` instance, proved); T1 assumes `CharZero L` (separability) | proved instance |
| zero derivation | impossible on `M z₀` | test `X′ = 1` (ℝ and ℂ) |
| constants larger than `𝕜` | excluded | `constants` (proved) |
| base `K = ⊤` (whole germ field) | every germ is "elementary" over it, and every analytic germ has a primitive (C1), so T4's hypothesis is false there: no contradiction, and the reason T7 needs `ρ.gen` | test `ElemOver z₀ ⊤ g` (proved); C1 (`sorry`) |
| base `ℂ` instead of `ℂ(z)` | `X` is not elementary (no steps) | mutant P4, caught |
| empty tower `n = 0` | `g ∈ K` | test (`X` elementary) |
| `e = 0` in A2-H | `G` locally constant; `HasDerivAt … 0` | consistent; not separately tested |
| `f = 0` in T7 | `hr` false (`0` has an elementary integral), statement vacuous | argued, not tested |
| `r` at the interval's end (`\|r − x₀\| = 2^{-p}`) | covered (KC8's `≤`) | A2-H's statement |
| condition false at `r` | the statement claims nothing there | negative control 2 (`log x` at `r = −2`) |
| a wrong formal identity | refuted in the model | negative control 1 (`x`, `log x` at `2`) |
| inputs beyond the call site | `hasDerivAt_of_formal` holds for every `e`, `G` (more general than `integrateC`'s use); T1 for every char-0 `L` | both proved in that generality |

### 3. Honest-input controls

There is no reject exit. Positive controls: `∫ 1/x = log x` gives `HasDerivAt` at `2` (through
`hasDerivAt_of_formal`); `X` and `e^z` are elementary germs.

### 4. No unstated signatures

Every statement is in Appendix A, with a plan where it is `sorry`.

### 5. Path coverage

- **A2-H:** `integrateC` answers `integral` → KC8 at `r` → `realLocal_of_conditions` and `bridge` →
  `e`, `G` defined in `realS r` → KC3 → a germ identity → `HasDerivAt`. A `refused` answer claims
  nothing. The end-to-end example on a real run is NV3 plus A2-H at `e = 1/x`, `G = log x`,
  `x₀ = 2` (A2 build; stop trigger A2-S3).
- **T7:** `risch_sound` → T6 (`ρ(x)′ = 1`) → T5 → T4 → T3 → T2 → T1. The end-to-end example is NV2.
  NV1 exercises T4 and T5 on `e^{−z²}` (not through `risch`).

### 6. Stand-ins

- **S-1:** the honest control supplies the formal identity `1/x = (log x)′` by hand, not from a
  run. **Replaced at A2:** `path_log_inv` (`Test/Adr37Path.lean`) runs `integrateC (1/x) (log x) 2`
  in the kernel and gets `HasDerivAt (realValAt · (log x)) (realValAt r (1/x)) r` on the certified
  interval through A2-H. The honest control stays as a unit test of `hasDerivAt_of_formal`.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the germ ring is not a field (a germ neither a unit nor zero) | `M_isUnit_or_eq_zero` |
| the derivation is not `d/dz` on representatives | `deriv_mk`, `X_deriv` |
| new constants in the germ field | `constants` |
| the real structure's laws fail (log of a non-positive germ; `E`, `Lg` not inverse) | `realS`, `Eₛ_mk`, `Lgₛ_mk` |
| an expression's formal value differs from its real reading | `bridge` |
| a condition fails at some `r` of the interval | `integrateC_hasDerivAt`, with the library's `integrateC_sample` |
| germs agree only off `r`, so no derivative at `r` | `hasDerivAt_of_formal` |
| no run answers `integral` (A2-H vacuous) | `integrateC_integral_exists` |
| an algebraic step leaves the field not `′`-closed | `deriv_mem_adjoin_of_isAlgebraic`, `elemOver_closed` |
| a germ tower is not a formal elementary tower | `hasElemAny_of_elemOver` |
| the base is the whole germ field (every germ has a primitive) | `exists_primitive_germ`, `risch_notElementary_germ` |
| D2 is vacuous (every germ elementary) | `gaussian_germ_not_elementary` |
| the realization's field misses `ℂ(z)` | `ratZ_le_of_deriv_one`, `elemOver_mono` |
| no realization exists (item 10) | `risch_germ_nonvacuous` |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness)

Spec `~/scratch/adr37/mutants.json` (draft, tests, 7 `prop_mutants`). The draft is all
definitions and meanings, so there are no `#guard`s and the `#guard` table is empty. The
proofs-on table (rule 8) is the evidence; it is weaker than a `#guard`, because a proof may break
for a reason unrelated to the meaning.

Command: `python3 scripts/mutate_common.py ~/scratch/adr37/mutants.json` (from `~/scratch/wt-adr37`). Output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 X constant: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 ElemOver self-referential steps: 0 #guard failures, 0 other errors -> survives (listed: weakening (each step may refer to itself, so every germ is elementary); only a non-elementarity proof can catch it: NV1 gaussian_germ_not_elementary, sorry in the draft. Debt: at A1, re-run with NV1 proved; it must catch P2.)
P3 ratZ is the whole germ field: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 elementary over ℂ instead of ℂ(z): 0 #guard failures, 2 other errors -> caught (proofs on)
P5 real log domain: nonzero instead of positive: 0 #guard failures, 9 other errors -> caught (proofs on)
P6 A2-H: derivative of G is G: 0 #guard failures, 1 other errors -> caught (proofs on)
P7 real exp is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 1 listed survivors, 0 unexplained survivors []
exit 0
```

Per mutant:
- P3 (`ratZ = ⊤`) is caught only because the test lemma `X_mem_ratZ`'s proof
  (`subset_adjoin … rfl`) breaks, not because of what the mutant means. Its meaning (every germ
  elementary) is caught only by NV1.
- P2 (each step may refer to itself) survives and is listed. **Debt:** at A1, re-run with NV1
  proved; P2 and P3 must then fail NV1's proof.
- P1 and P4 break the D-G/D2 sanity tests (`X′ = 1`, `X` elementary).
- P6 breaks A2-H's proof.
- P5 and P7 break proofs in the real structure (9 and 1 errors). Which law each breaks was not
  inspected; the harness reports only counts.

### 9. Corpus reach

There is no reach claim: no answer changes.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A2-H | runs answering `integral` | NV3 (`sorry`; A2-S3) |
| T7 | realizations in germ fields | NV2 (`sorry`; A1-S3) |
| D2's negation (T4) | elementary germs | NV1 (`sorry`; A1-S2) |
| `realS` | — | constructed (proved) |

Each has a failure-site row.

### 11. Routing conservativity

Not applicable: there is no routing change.

### 12. Negative controls are non-vacuous

- **Control 1** perturbs only `e` in the honest pair: `x` against `1/x`, with `G = log x` kept.
  Its claim is false, since `(log x)′(2) = 1/2 ≠ 2`, and the model refutes it.
- **Control 2's** condition `log x` holds at `2` (the honest control) and fails at `−2`. So the
  control rejects for the reason under test.
- **The `K = ⊤` test** is a degenerate positive, not a rejection.

### 13. Implementations of a level's questions

Not applicable: there are no new implementations.

### 14. Statement check in ci.yml

`Test/Adr37Statements.lean` (statements of Appendix A, `type_of%` equality and
`#same_binders`, as `Test/Adr26Statements.lean`) joins `ci.yml`'s statement step in the same merge
that adds it to `fullsuite.sh`. There is one per stage merge: A2's statements first, then A1's.

## A2 build log (2026-11-17; branch `adr37-a2`, worktree `~/scratch/wt-adr37-a2`)

Signed off by the lead on draft v1 plus the review's resolutions: A2-H, D-G, D-R, NV3 and D4 as
amended by L-3.

**Files**

| file | content | lines |
|---|---|---|
| `Risch/Analytic/Germ.lean` | D-G: the germ field, verbatim from Appendix A's germ part, namespace `Risch.Analytic` | 271 |
| `Risch/Analytic/Real.lean` | D-R, `bridge`, `hasDerivAt_of_formal`, A2-H, verbatim from Appendix A | 253 |
| `Test/Adr37.lean` | D-G sanity tests, P2's controls, `inv_X_not_mem_A` (`A ≠ L`, L-5) | 85 |
| `Test/Adr37Path.lean` | NV3 (`nv3_log`, the reviewer's kernel proof; `integrateC_integral_exists`), the negative control `nv3_log_neg`, the path test `path_log_inv` (replaces S-1) | 60 |
| `Test/Adr37Statements.lean` | statement check: `constants`, `hasDerivAt_of_formal`, A2-H | 77 |
| `scripts/test_adr37_statements.py` | its negative control (2 positive, 8 negative), on ADR 0026's pattern | 106 |
| `scripts/fullsuite.sh`, `.github/workflows/ci.yml` | the negative control added to the statement steps (checklist item 14; one line each, the established pattern, reported here as rule "Checker scripts" asks) | +1, +1 |
| `notes/lemma-map.md` | RISCH-0037-1 to 3 | +3 |
| `Risch/Build/Expr.lean` | D4: `ExpLog`'s docstring (docstring only) | 4 lines changed |
| `notes/decisions/0008-amendment-A-d2-docstring.md` | D4's record | new |
| `notes/decisions/0026-transcendental-constants.md` | F1: closed | +7 |
| `notes/reviews/2026-11-17-adr37.md` | the review, verbatim, with provenance | new |

`Real.lean` keeps the draft's text except the docstring label "A2-H (draft)", which became
"A2-H". `Germ.lean` adds one import (`Mathlib.Algebra.CharP.Algebra`, for
`charZero_of_injective_algebraMap`: the draft got it transitively).

**Commands and outputs** (from `~/scratch/wt-adr37-a2`; correctness runs, not under the gate
lock, so times and memory are indicative, not measurements)

1. `lake build Risch.Analytic.Real`: the first run failed with `Unknown identifier
   charZero_of_injective_algebraMap` (the missing import). After adding it, it printed
   `Build completed successfully (3596 jobs).`
2. `lake build` (all of `Risch`): `Build completed successfully (4602 jobs).`
3. `python3 scripts/check_imports.py`: `import check passed (668 files under Risch/, all imported)`.
4. `/usr/bin/time -v lake env lean Test/Adr37.lean`: no errors, 2.4 s, 3.72 GB peak. Axioms
   `[propext, Classical.choice, Quot.sound]` for `hasDerivAt_of_formal`, `constants`, `realS`,
   `integrateC_hasDerivAt` and `inv_X_not_mem_A`.
5. `/usr/bin/time -v lake env lean Test/Adr37Path.lean`: no errors, 14.0 s, 4.91 GB peak. That is
   under run_tests.py's 6,144 MB parallel cap, so the file stays in `Test/`, not `Test/Kernel/`
   (no change to run_tests.py). It is close to the "~5 GB" guideline, so the gate record is
   checked for it. Axioms standard for `integrateC_integral_exists` and `path_log_inv`.
6. `lake env lean Test/Adr37Statements.lean`: no output.
7. `python3 scripts/test_adr37_statements.py`:
   `Adr37Statements negative control passed (2 positive, 8 negative controls)`.
8. `python3 scripts/check_lemma_map.py --text-only`. Before the rows were added it failed (three
   signed-off statements with no `proved` row); after:
   `lemma-map text-only check passed (250 proved rows, 24 superseded rows, 22 headlines, 481
   signed-off statements (2 exempt); …)`.
9. The review note's copy: `diff` of the lines between its `---` separators against
   `~/scratch/review-adr37/REPORT.md` printed nothing.
10. Self-tests after the `ci.yml` change and the gate: see "A2 merge".

## Commands run (2026-11-17)

All from `~/scratch/wt-adr37` unless stated. `.lake/packages` is symlinked from the shared checkout.

1. **Reservation.** Commit `3e03710e`, pushed to `origin/adr37-analytic-model`. Then
   `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr37/reserve_merge.sh` (fetch, detached
   worktree at `origin/main`, merge, `docs_only.sh origin/main HEAD`, push). Output:
   ```
   docs_only: docs-only
      5f4bcbf9..92095dca  HEAD -> main
   92095dca Merge adr37-analytic-model: reserve ADR 0037 (the analytic model, A0-A2). Docs only
   ```
2. `lake build Risch.Const.Sound Risch.Build.EndToEnd Risch.DifferentialAlgebra.Elementary` printed
   `Build completed successfully (3297 jobs).`
3. `lake build Risch.Examples.Gaussian Risch.Structure.Switch` printed
   `Build completed successfully (2956 jobs).`
4. `lake env lean ~/scratch/adr37/lean/A2.lean` (P2 plus A2-H, before the A1 parts were added)
   printed only deprecation/linter warnings, then
   `'Spike.integrateC_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]`.
5. `lake env lean ~/scratch/adr37/lean/AlgClosed.lean` (T1's prototype) printed no output.
6. `cat Draft.lean Tests.lean > Combined.lean; lake env lean Combined.lean` printed 0 errors and 9
   `declaration uses 'sorry'` warnings (T2, T3, T5, T6, T7, NV1, NV2, NV3, C1), besides
   deprecation/linter warnings. Its `#print axioms` lines:
   ```
   'Spike.integrateC_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Spike.deriv_mem_adjoin_of_isAlgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Spike.hasDerivAt_of_formal' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Spike.constants' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Spike.realS' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
7. `python3 scripts/mutate_common.py ~/scratch/adr37/mutants.json`: output in item 8, exit 0.
   The run was repeated after NV3 was added; the output above is the second run.
8. `python3 scripts/check_failure_sites.py notes/decisions/0037-analytic-model.md --section
   "Failure-site table" --draft ~/scratch/adr37/lean/Draft.lean`. The first run failed 2 rows (the
   `realS` row named only a `def`; another row had a backticked non-name); both were fixed. Final
   output:
   ```
   ok   row the germ ring is not a field (a germ neither a unit nor zero): M_isUnit_or_eq_zero
   ok   row the derivation is not `d/dz` on representatives: deriv_mk, X_deriv
   ok   row new constants in the germ field: constants
   ok   row the real structure's laws fail (log of a non-positive germ; `E`, `Lg` not inverse): realS, Eₛ_mk, Lgₛ_mk
   ok   row an expression's formal value differs from its real reading: bridge
   ok   row a condition fails at some `r` of the interval: integrateC_hasDerivAt, integrateC_sample
   ok   row germs agree only off `r`, so no derivative at `r`: hasDerivAt_of_formal
   ok   row no run answers `integral` (A2-H vacuous): integrateC_integral_exists
   ok   row an algebraic step leaves the field not `′`-closed: deriv_mem_adjoin_of_isAlgebraic, elemOver_closed
   ok   row a germ tower is not a formal elementary tower: hasElemAny_of_elemOver
   ok   row the base is the whole germ field (every germ has a primitive): exists_primitive_germ, risch_notElementary_germ
   ok   row D2 is vacuous (every germ elementary): gaussian_germ_not_elementary
   ok   row the realization's field misses `ℂ(z)`: ratZ_le_of_deriv_one, elemOver_mono
   ok   row no realization exists (item 10): risch_germ_nonvacuous
   failure-site check passed (14 rows, draft /home/claude/scratch/adr37/lean/Draft.lean)
   exit 0
   ```

## Appendix A: the Lean draft (`~/scratch/adr37/lean/Draft.lean`, verbatim)

```lean
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Risch.Build.Expr
import Risch.Interval.Eval
import Risch.Const.Sound
import Risch.Structure.Switch
import Risch.Examples.Gaussian
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Spike prototype P2: ADR 0026's real reading is the pointwise germ model

Scratch only (spike/analytic-model). The generic germ field of `GermFieldK.lean` (pasted), then:
* `realS r`: an `ExpLog` structure on the real germ field `M r` (`A` = germs analytic at `r`,
  `P` = those positive at `r`, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`);
* `bridge`: if every condition of `e` holds in ADR 0026's real reading at `r`, then `e` is
  `Defined` in `realS r` at `X`, its value is the germ of `s ↦ realValAt s e`, which is analytic at `r`;
* `hasDerivAt_of_formal`: a KC3-shaped formal identity (`e = G′` in every exp/log structure where
  `e` and `G` are defined) gives `HasDerivAt (realValAt · G) (realValAt r e) r` at every such `r`.
-/

open Filter Topology

noncomputable section

namespace Spike

variable {𝕜 : Type} [RCLike 𝕜] (z₀ : 𝕜)

/-- Germs on the punctured neighbourhood. -/
abbrev G := Germ (𝓝[≠] z₀) 𝕜

/-- "Meromorphic at `z₀`" as a predicate on punctured germs. -/
def IsMer (g : G z₀) : Prop :=
  Germ.liftOn g (fun f => MeromorphicAt f z₀)
    (fun _ _ h => propext (MeromorphicAt.meromorphicAt_congr h))

@[simp] theorem isMer_coe (f : 𝕜 → 𝕜) : IsMer z₀ (f : G z₀) ↔ MeromorphicAt f z₀ := Iff.rfl

def merSub : Subring (G z₀) where
  carrier := {g | IsMer z₀ g}
  mul_mem' := by
    rintro a b ha hb
    induction a using Germ.inductionOn; induction b using Germ.inductionOn
    exact MeromorphicAt.mul ha hb
  one_mem' := MeromorphicAt.const 1 z₀
  add_mem' := by
    rintro a b ha hb
    induction a using Germ.inductionOn; induction b using Germ.inductionOn
    exact MeromorphicAt.add ha hb
  zero_mem' := MeromorphicAt.const 0 z₀
  neg_mem' := by
    rintro a ha
    induction a using Germ.inductionOn
    exact MeromorphicAt.neg ha

/-- **The field of meromorphic germs at `z₀`.** -/
abbrev M := merSub z₀

theorem M_isUnit_or_eq_zero (a : M z₀) : IsUnit a ∨ a = 0 := by
  obtain ⟨g, hg⟩ := a
  induction g using Germ.inductionOn with
  | h f =>
  rcases (show MeromorphicAt f z₀ from hg).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · right; exact Subtype.ext (Germ.coe_eq.mpr h0)
  · left
    refine ⟨⟨⟨(f : G z₀), hg⟩, ⟨((f⁻¹ : 𝕜 → 𝕜) : G z₀), (show MeromorphicAt f z₀ from hg).inv⟩,
      ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      show ((f * f⁻¹ : 𝕜 → 𝕜) : G z₀) = ((1 : 𝕜 → 𝕜) : G z₀)
      exact Germ.coe_eq.mpr (hne.mono fun z hz => by simp [hz])
    · apply Subtype.ext
      show ((f⁻¹ * f : 𝕜 → 𝕜) : G z₀) = ((1 : 𝕜 → 𝕜) : G z₀)
      exact Germ.coe_eq.mpr (hne.mono fun z hz => by simp [hz])

noncomputable instance : Field (M z₀) := Field.ofIsUnitOrEqZero (M_isUnit_or_eq_zero z₀)

/-! ## The derivation -/

/-- `deriv` on punctured germs (well defined by `EventuallyEq.nhdsNE_deriv`). -/
def gderiv (g : G z₀) : G z₀ :=
  Germ.liftOn g (fun f => ((deriv f : 𝕜 → 𝕜) : G z₀))
    (fun _ _ h => Germ.coe_eq.mpr h.nhdsNE_deriv)

theorem eventually_differentiableAt {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt 𝕜 f z :=
  hf.eventually_analyticAt.mono fun _ h => h.differentiableAt

def D0 : M z₀ →+ M z₀ where
  toFun a := ⟨gderiv z₀ a.1, by
    obtain ⟨g, hg⟩ := a
    induction g using Germ.inductionOn with
    | h f => exact (show MeromorphicAt f z₀ from hg).deriv⟩
  map_zero' := by
    apply Subtype.ext
    show ((deriv (fun _ : 𝕜 => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
    simp
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn with | h f => ?_
    induction b using Germ.inductionOn with | h g => ?_
    apply Subtype.ext
    show ((deriv (f + g) : 𝕜 → 𝕜) : G z₀) = ((deriv f + deriv g : 𝕜 → 𝕜) : G z₀)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_differentiableAt z₀ (show MeromorphicAt f z₀ from ha),
      eventually_differentiableAt z₀ (show MeromorphicAt g z₀ from hb)] with z h1 h2
    exact deriv_add h1 h2

/-- **The derivation of `M z₀`** (`′ = d/dz`). -/
def Dz : Derivation ℤ (M z₀) (M z₀) :=
  Derivation.mk' (D0 z₀).toIntLinearMap (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn with | h f => ?_
    induction b using Germ.inductionOn with | h g => ?_
    apply Subtype.ext
    show ((deriv (f * g) : 𝕜 → 𝕜) : G z₀) = ((f * deriv g + g * deriv f : 𝕜 → 𝕜) : G z₀)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_differentiableAt z₀ (show MeromorphicAt f z₀ from ha),
      eventually_differentiableAt z₀ (show MeromorphicAt g z₀ from hb)] with z h1 h2
    rw [deriv_mul h1 h2]; simp only [Pi.add_apply, Pi.mul_apply]; ring)

instance : Differential (M z₀) := ⟨Dz z₀⟩

open scoped Differential

/-- Elements from functions. -/
def mk (f : 𝕜 → 𝕜) (hf : MeromorphicAt f z₀) : M z₀ := ⟨(f : G z₀), hf⟩

theorem deriv_mk (f : 𝕜 → 𝕜) (hf : MeromorphicAt f z₀) :
    (mk z₀ f hf)′ = mk z₀ (deriv f) hf.deriv := rfl



/-! ## Constants -/

def constHom : 𝕜 →+* M z₀ where
  toFun c := mk z₀ (fun _ => c) (MeromorphicAt.const c z₀)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra 𝕜 (M z₀) := (constHom z₀).toAlgebra

theorem const_deriv (c : 𝕜) : (algebraMap 𝕜 (M z₀) c)′ = 0 := by
  apply Subtype.ext
  show ((deriv (fun _ : 𝕜 => c) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
  simp

/-- The segment `t ↦ z₀ + t` (`t > 0` real) tends to `z₀` inside the punctured neighbourhood. -/
theorem tendsto_seg : Tendsto (fun t : ℝ => z₀ + (t : 𝕜)) (𝓝[>] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun t : ℝ => z₀ + (t : 𝕜)) (𝓝 0) (𝓝 (z₀ + ((0 : ℝ) : 𝕜))) :=
      tendsto_const_nhds.add (RCLike.continuous_ofReal.tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, RCLike.ofReal_eq_zero]
    exact ht.ne'

/-- **Constants are `𝕜`.** A meromorphic germ with zero derivative is a constant germ: it is constant
along the segment `z₀ + t` (`t ∈ (0, ε)`), and a meromorphic function vanishing on a sequence
accumulating at `z₀` vanishes on a punctured neighbourhood (isolated zeros). -/
theorem constants (a : M z₀) (ha : a′ = 0) : a ∈ Set.range (algebraMap 𝕜 (M z₀)) := by
  obtain ⟨g, hg⟩ := a
  induction g using Germ.inductionOn with
  | h f =>
  have hf : MeromorphicAt f z₀ := hg
  have hd : deriv f =ᶠ[𝓝[≠] z₀] fun _ => 0 := by
    have := congrArg Subtype.val ha
    exact Germ.coe_eq.mp this
  -- along the segment, `f` has derivative `0`
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      DifferentiableAt 𝕜 f (z₀ + (↑t : 𝕜)) ∧ deriv f (z₀ + (↑t : 𝕜)) = 0 :=
    (tendsto_seg z₀).eventually ((eventually_differentiableAt z₀ hf).and hd)
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      DifferentiableAt 𝕜 f (z₀ + (↑t : 𝕜)) ∧ deriv f (z₀ + (↑t : 𝕜)) = 0 := by
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 hev
    exact ⟨u, hu, fun t h0 h1 => hsub ⟨h0, h1⟩⟩
  let φ : ℝ → 𝕜 := fun t => f (z₀ + (↑t : 𝕜))
  have hφ : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt φ 0 t := by
    intro t ⟨h0, h1⟩
    obtain ⟨hdiff, hzero⟩ := hεs t h0 h1
    have h2 : HasDerivAt (fun s : ℝ => z₀ + (↑s : 𝕜)) 1 t := by
      have := (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
      simpa using this.const_add z₀
    have := hdiff.hasDerivAt.scomp t h2
    simpa [φ, hzero, Function.comp_def] using this
  have hconst : ∀ t ∈ Set.Ioo 0 ε, φ t = φ (ε / 2) := by
    intro t ht
    have hopen : IsOpen (Set.Ioo (0 : ℝ) ε) := isOpen_Ioo
    exact hopen.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hφ s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hφ s hs).deriv) ht ⟨by positivity, by linarith⟩
  set c := φ (ε / 2)
  refine ⟨c, ?_⟩
  -- `f - c` vanishes frequently near `z₀`, hence eventually
  have hm : MeromorphicAt (fun z => f z - c) z₀ := hf.sub (MeromorphicAt.const c z₀)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z - c = 0 := by
    have : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (z₀ + (↑t : 𝕜)) - c = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      simpa [sub_eq_zero] using hconst t ht
    exact ((tendsto_seg z₀).frequently this.frequently)
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · apply Subtype.ext
    show ((fun _ => c : 𝕜 → 𝕜) : G z₀) = (f : G z₀)
    exact Germ.coe_eq.mpr (h0.mono fun z hz => (sub_eq_zero.mp hz).symm)
  · exact absurd hfreq (not_frequently.mpr hne)

/-- Sanity: `X′ = 1`, so `X` is not a constant and the derivation is not zero. -/
def X : M z₀ := mk z₀ id (MeromorphicAt.id z₀)

theorem X_deriv : (X z₀)′ = 1 := by
  apply Subtype.ext
  show ((deriv (id : 𝕜 → 𝕜) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (1 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
  simp

theorem X_not_const : X z₀ ∉ Set.range (algebraMap 𝕜 (M z₀)) := by
  rintro ⟨c, hc⟩
  have h := X_deriv z₀
  rw [← hc, const_deriv] at h
  exact zero_ne_one h


/-! ## Generic helpers on `mk` -/

theorem mk_eq_mk {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf = mk z₀ g hg ↔ f =ᶠ[𝓝[≠] z₀] g := by
  constructor
  · intro h; exact Germ.coe_eq.mp (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (Germ.coe_eq.mpr h)

theorem mk_add {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf + mk z₀ g hg = mk z₀ (f + g) (hf.add hg) := rfl

theorem mk_mul {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf * mk z₀ g hg = mk z₀ (f * g) (hf.mul hg) := rfl

theorem mk_neg {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) :
    -mk z₀ f hf = mk z₀ (-f) hf.neg := rfl

theorem mk_pow {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (n : ℕ) :
    mk z₀ f hf ^ n = mk z₀ (f ^ n) (hf.pow n) := rfl

theorem mk_one : (1 : M z₀) = mk z₀ (fun _ => 1) (MeromorphicAt.const 1 z₀) := rfl

theorem mk_inv {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (h0 : f z₀ ≠ 0) :
    (mk z₀ f hf.meromorphicAt)⁻¹ = mk z₀ f⁻¹ hf.meromorphicAt.inv := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul, mk_one, mk_eq_mk]
  have hne : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 := hf.continuousAt.eventually_ne h0
  filter_upwards [nhdsWithin_le_nhds hne] with z hz
  simp [hz]

theorem mk_ne_zero {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (h0 : f z₀ ≠ 0) :
    mk z₀ f hf.meromorphicAt ≠ 0 := by
  intro h
  have h' : f =ᶠ[𝓝[≠] z₀] fun _ => 0 := (mk_eq_mk z₀ _ (MeromorphicAt.const 0 z₀)).1 h
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  obtain ⟨z, hz1, hz2⟩ := (h'.and hne).exists
  exact hz2 hz1

/-- Two functions continuous at `z₀` that agree on a punctured neighbourhood agree at `z₀`. -/
theorem eq_of_punctured {f g : 𝕜 → 𝕜} (hf : ContinuousAt f z₀) (hg : ContinuousAt g z₀)
    (h : f =ᶠ[𝓝[≠] z₀] g) : f z₀ = g z₀ :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

instance : CharZero (M z₀) := charZero_of_injective_algebraMap (algebraMap 𝕜 (M z₀)).injective

/-! ## The real exp/log structure at a point -/

section RealS

open Risch.Build Risch.Interval

variable (r : ℝ)

def Aset : Set (M r) := {a | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, a = mk r f hf.meromorphicAt}

def Aₛ : AddSubgroup (M r) where
  carrier := Aset r
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def Pₛ : Set (M r) :=
  {p | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, 0 < f r ∧ p = mk r f hf.meromorphicAt}

open Classical in
def Eₛ (a : M r) : M r :=
  if h : a ∈ Aset r then
    mk r (Real.exp ∘ h.choose) (analyticAt_rexp.comp h.choose_spec.choose).meromorphicAt
  else 0

open Classical in
def Lgₛ (p : M r) : M r :=
  if h : p ∈ Pₛ r then
    mk r (Real.log ∘ h.choose)
      ((analyticAt_log h.choose_spec.choose_spec.1).comp h.choose_spec.choose).meromorphicAt
  else 0

theorem Eₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) :
    Eₛ r (mk r f hf.meromorphicAt) = mk r (Real.exp ∘ f) (analyticAt_rexp.comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Aset r := ⟨f, hf, rfl⟩
  rw [Eₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.symm
  filter_upwards [this] with z hz
  simp [hz]

theorem Lgₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) (hpos : 0 < f r) :
    Lgₛ r (mk r f hf.meromorphicAt) =
      mk r (Real.log ∘ f) ((analyticAt_log hpos).comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Pₛ r := ⟨f, hf, hpos, rfl⟩
  rw [Lgₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.2.symm
  filter_upwards [this] with z hz
  exact congrArg Real.log hz

/-- **The real exp/log structure on the germ field at `r`** (ADR 0008 D2's laws). -/
def realS : ExpLog (M r) where
  A := Aₛ r
  P := Pₛ r
  E := Eₛ r
  Lg := Lgₛ r
  P_ne_zero := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    exact mk_ne_zero r hf hpos.ne'
  E_mem := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf]
    exact ⟨_, analyticAt_rexp.comp hf, Real.exp_pos _, rfl⟩
  Lg_mem := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos]
    exact ⟨_, (analyticAt_log hpos).comp hf, rfl⟩
  E_add := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [mk_add, Eₛ_mk r (hf.add hg), Eₛ_mk r hf, Eₛ_mk r hg, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Real.exp_add]
  E_Lg := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos, Eₛ_mk r ((analyticAt_log hpos).comp hf), mk_eq_mk]
    have : ∀ᶠ z in 𝓝 r, 0 < f z := continuousAt_const.eventually_lt hf.continuousAt hpos
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    simp [Real.exp_log hz]
  Lg_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, Lgₛ_mk r (analyticAt_rexp.comp hf) (Real.exp_pos _), mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  deriv_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.exp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-! ## The bridge from ADR 0026's real reading -/

/-- A subterm's own condition holds in the real reading at `r`. -/
def RealLocal (s : Expr) : Prop := ∀ c, Expr.condOf s = some c → c.RealHoldsAt r

theorem bridge : ∀ e : Expr, (∀ s ∈ e.subterms, RealLocal r s) →
    e.Defined (realS r) (X r) ∧ ∃ ha : AnalyticAt ℝ (fun t => realValAt t e) r,
      e.eval (realS r) (X r) = mk r _ ha.meromorphicAt
  | .x, _ => ⟨trivial, analyticAt_id, rfl⟩
  | .rat q, _ => by
    refine ⟨trivial, analyticAt_const, ?_⟩
    show ((q : M r)) = _
    rw [← map_ratCast (algebraMap ℝ (M r))]
    rfl
  | .add a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [Expr.eval, ea, eb, mk_add]; rfl⟩
  | .mul a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [Expr.eval, ea, eb, mk_mul]; rfl⟩
  | .neg a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    exact ⟨da, ha.neg, by simp only [Expr.eval, ea, mk_neg]; rfl⟩
  | .inv a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, ha.fun_inv h0, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha h0
    · simp only [Expr.eval, ea]
      rw [mk_inv r ha h0]; rfl
  | .zpow a k, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    refine ⟨⟨da, fun hk => ?_⟩, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha (h0 hk)
    · rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · refine ⟨by simpa [realValAt] using ha.fun_pow n, ?_⟩
        simp only [Expr.eval, ea, zpow_natCast, mk_pow]; rfl
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · refine ⟨by simpa [realValAt] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) r), ?_⟩
          simp only [Expr.eval, Int.natCast_zero, neg_zero, zpow_zero]; rfl
        · have h0' := h0 (by omega)
          have hp : AnalyticAt ℝ (fun t => realValAt t a ^ n) r := ha.fun_pow n
          have hp0 : realValAt r a ^ n ≠ 0 := pow_ne_zero n h0'
          refine ⟨by simpa [realValAt, zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
          simp only [Expr.eval, ea, zpow_neg, zpow_natCast, mk_pow]
          rw [show mk r ((fun t => realValAt t a) ^ n) ((ha.meromorphicAt).pow n) =
            mk r (fun t => realValAt t a ^ n) hp.meromorphicAt from rfl, mk_inv r hp hp0]
          apply (mk_eq_mk r _ _).2
          exact Eventually.of_forall fun z => by simp [realValAt, zpow_neg, zpow_natCast]
  | .exp a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    refine ⟨⟨da, ?_⟩, analyticAt_rexp.comp ha, ?_⟩
    · show a.eval (realS r) (X r) ∈ Aset r
      rw [ea]; exact ⟨_, ha, rfl⟩
    · show Eₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Eₛ_mk r ha]; rfl
  | .log a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, AnalyticAt.log ha hpos, ?_⟩
    · show a.eval (realS r) (X r) ∈ Pₛ r
      rw [ea]; exact ⟨_, ha, hpos, rfl⟩
    · show Lgₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Lgₛ_mk r ha hpos]; rfl

theorem realLocal_of_conditions {e : Expr} (h : ∀ c ∈ e.conditions, c.RealHoldsAt r) :
    ∀ s ∈ e.subterms, RealLocal r s := by
  intro s hs c hc
  exact h c (by rw [Expr.conditions_eq]; exact List.mem_filterMap.2 ⟨s, hs, hc⟩)

/-- **The transfer (ADR 0026's first instance, in KC3's shape).** A formal identity `e = G′`,
proved in every exp/log structure on every char-0 differential field where `e` and `G` are
defined, gives the real derivative at every point where ADR 0026's real readings of `e`'s and
`G`'s conditions hold. -/
theorem hasDerivAt_of_formal (e G : Expr)
    (hK : ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
      e.Defined S X → G.Defined S X → e.eval S X = (G.eval S X)′)
    (hr : ∀ c ∈ e.conditions ++ G.conditions, c.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  obtain ⟨de, he, ee⟩ := bridge r e (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  obtain ⟨dG, hG, eG⟩ := bridge r G (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  have hid := hK (M r) (realS r) (X r) (X_deriv r) de dG
  rw [ee, eG, deriv_mk, mk_eq_mk] at hid
  have h := eq_of_punctured r he.continuousAt hG.deriv.continuousAt hid
  rw [h]
  exact hG.differentiableAt.hasDerivAt


/-! ## A2 headline: `integrateC`'s answer as a statement about real functions -/

open Risch.Const in
/-- **A2-H (draft).** If `integrateC` answers `integral` with precision `p`, then at every real `r`
within `2^{-p}` of the sample point `x₀`, the real reading of `G` is differentiable with derivative
the real reading of `e`. KC8 (conditions hold at `r`) + KC3 (in the germ structure at `r`) +
`hasDerivAt_of_formal`. -/
theorem integrateC_hasDerivAt (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  intro r hr
  refine hasDerivAt_of_formal r e G (fun L _ _ _ S X hX he hG => ?_)
    (integrateC_sample e G x₀ hint r hr)
  have h := integrateC_sound e G x₀ S X hX he
  rw [hint] at h
  have hc := (Expr.defined_iff_conditions S X G).mp hG
  exact h (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)
    (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)

open Risch.Const in
/-- **NV3 (non-vacuity of A2-H's hypothesis).** Some run answers `integral`. *Plan:
`e = 1/x`, `G = log x`, `x₀ = 2` (`Test/ConstChecks.lean`'s `#guard` shows the answer); a kernel
proof (`decide +kernel` on `integrateC`, no `native_decide`): **stop trigger A2-S3** if it exceeds
the 300 s test budget.* -/
theorem integrateC_integral_exists :
    ∃ (e G : Expr) (x₀ : ℚ), ∀ w, integrateC e G x₀ ≠ .refused w := by
  sorry

end RealS

end Spike

/-! # Part D (A1): elementary germs (decision D2)

Over `ℂ` only: the transfer needs constants `ℂ` (condition (b)), and `integrateExpr_sound`/
`risch_sound` need algebraically closed constants. -/

namespace Spike

open Risch
open scoped Differential

section Elementary

variable (z₀ : ℂ)

/-- **D-A1.** `g` is **elementary over `K`** inside the germ field: finitely many germs
`t₀, …, tₙ₋₁`, each elementary (the library's `IsElementaryOver`, Bronstein Def. 5.1.3: algebraic,
a logarithm, or an exponential) over `K⟮t₀, …, tᵢ₋₁⟯`, with `g ∈ K⟮t₀, …, tₙ₋₁⟯`. -/
def ElemOver (K : IntermediateField ℂ (M z₀)) (g : M z₀) : Prop :=
  ∃ (n : ℕ) (t : Fin n → M z₀),
    (∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) ∧
    g ∈ IntermediateField.adjoin K (Set.range t)

/-- **D-A2.** `ℂ(z)` inside the germ field at `z₀`. -/
def ratZ : IntermediateField ℂ (M z₀) := IntermediateField.adjoin ℂ {X z₀}

/-- **D-A3 (decision D2).** An **elementary germ** at `z₀`: elementary over `ℂ(z)`. -/
def IsElementaryGerm (g : M z₀) : Prop := ElemOver z₀ (ratZ z₀) g

end Elementary

/-! # Part T (A1): the `notElementary` transfer -/

section Transfer

variable {z₀ : ℂ}

/-- **T1** (prototyped, `AlgClosed.lean`). An algebraic adjunction to a `′`-closed intermediate
field keeps `t′` in `F⟮t⟯`: differentiate the minimal polynomial; it is separable (char 0). -/
theorem deriv_mem_adjoin_of_isAlgebraic {F₀ L : Type*} [Field F₀] [Field L] [CharZero L]
    [Differential L] [Algebra F₀ L] (F : IntermediateField F₀ L) (hF : ∀ x ∈ F, x′ ∈ F)
    {t : L} (ht : IsAlgebraic F t) : t′ ∈ IntermediateField.adjoin F {t} := by
  have hint : IsIntegral F t := ht.isIntegral
  set p := minpoly F t
  set pL : Polynomial L := p.map (algebraMap F L)
  have h0 := Differential.deriv_aeval_eq (A := L) t pL
  have hpL : Polynomial.aeval t pL = 0 := by
    simp only [pL, Polynomial.aeval_map_algebraMap]; exact minpoly.aeval F t
  rw [hpL, Derivation.map_zero] at h0
  have hlift : Differential.mapCoeffs pL ∈ Polynomial.lifts (algebraMap F L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Differential.coeff_mapCoeffs]
    simp only [pL, Polynomial.coeff_map]
    exact ⟨⟨_, hF _ (p.coeff n).2⟩, rfl⟩
  obtain ⟨q, hq⟩ := hlift
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd : Polynomial.aeval t (Polynomial.derivative p) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval F t)
  have hdL : Polynomial.aeval t (Polynomial.derivative pL) =
      Polynomial.aeval t (Polynomial.derivative p) := by
    simp [pL, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hqL : Polynomial.aeval t (Differential.mapCoeffs pL) = Polynomial.aeval t q := by
    rw [← hq]; simp [Polynomial.aeval_map_algebraMap]
  have hmem : ∀ q : Polynomial F, Polynomial.aeval t q ∈ IntermediateField.adjoin F {t} :=
    fun q => IntermediateField.algebra_adjoin_le_adjoin F {t}
      (Polynomial.aeval_mem_adjoin_singleton F t)
  have ht' : t′ = -(Polynomial.aeval t q) / Polynomial.aeval t (Polynomial.derivative p) := by
    rw [hdL, hqL] at h0
    rw [eq_div_iff hd]
    linear_combination -h0
  rw [ht']
  exact div_mem (neg_mem (hmem q)) (hmem _)

/-- **T2.** The field an elementary germ tower generates over a `′`-closed `K` is `′`-closed.
*Plan: induction on `i`; exp and log steps by their equations, algebraic steps by T1; then the
library's `adjoin_deriv_mem`.* -/
theorem elemOver_closed (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) {n : ℕ}
    {t : Fin n → M z₀}
    (ht : ∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) :
    ∀ x ∈ IntermediateField.adjoin K (Set.range t),
      x′ ∈ IntermediateField.adjoin K (Set.range t) := by
  sorry

/-- **T3.** An elementary germ antiderivative of `a ∈ K` gives the formal statement.
*Plan: `L := K⟮t⟯` with `restrictDifferential` (T2), `DifferentialAlgebra K L`
(`differentialAlgebra_restrict` pattern), the tower `gen i := ⟨tᵢ, _⟩`, each step transported from
`M` to `L` along the inclusion (a converse of the library's `IsElementaryOver.map`), `top` by
`IntermediateField.adjoin` on the preimage.* -/
theorem hasElemAny_of_elemOver (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) (a : K)
    (h : ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀)) :
    letI := restrictDifferential K hK
    HasElementaryIntegralAnyConstants K a := by
  sorry

/-- **T4 (the transfer).** A formal non-elementarity statement over a `′`-closed subfield `K` of
the germ field rules out every elementary germ antiderivative over `K`. -/
theorem not_elemOver_of_formal (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) (a : K)
    (h : letI := restrictDifferential K hK
      ¬ HasElementaryIntegralAnyConstants K a) :
    ¬ ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀) :=
  fun hg => h (hasElemAny_of_elemOver K hK a hg)

/-- **T5 (monotonicity).** *Plan: the same generators; `IsElementaryOver.mono`.* -/
theorem elemOver_mono {K K' : IntermediateField ℂ (M z₀)} (hle : K ≤ K') {g : M z₀}
    (hg : ElemOver z₀ K g) : ElemOver z₀ K' g := by
  sorry

/-- **T6.** A subfield containing an element with derivative `1` contains `ℂ(z)`.
*Plan: `y − X` has derivative 0, so it is a constant (`constants`); `X = y − c ∈ K`.* -/
theorem ratZ_le_of_deriv_one (K : IntermediateField ℂ (M z₀)) {y : M z₀} (hy : y ∈ K)
    (hy' : y′ = 1) : ratZ z₀ ≤ K := by
  sorry

/-- **T7 (A1 headline).** If `risch` answers `notElementary`, then in every realization of the
tower in a `′`-closed subfield `K` of the germ field at `z₀` (constants `ℂ`; `K` generated by the
realization: `Realization.gen`), no **elementary germ** has derivative `ρ f`. Conditions (a)–(d)
of the spike report: (a) `ρ.gen`, (b) `C = ℂ`, (c) `IsElementaryGerm`, (d) `ρ` is a hypothesis
(non-vacuity: NV1, NV2). *Plan: `risch_sound`; `ρ(x)′ = 1` and T6 give `ℂ(z) ≤ K`; T5; T4.* -/
theorem risch_notElementary_germ {n : ℕ} (T : Tower n) (f : Lvl n)
    (hr : risch T f = .notElementary) (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) :
    letI := restrictDifferential K hK
    ∀ ρ : Realization T ℂ K,
      ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = ((ρ.ρ f : K) : M z₀) := by
  sorry

end Transfer

/-! # Non-vacuity and the statement-level control (A1) -/

section NonVacuity

/-- **NV1 (non-vacuity of D2 and T4; the first analytic theorem).** At every `z₀ ∈ ℂ`, no
elementary germ is an antiderivative of `exp(−z²)`. *Plan: `K := ℂ(z)(t)`, `t` the germ of
`exp(−z²)`; `t` is transcendental over `ℂ(z)` (if algebraic, the library's `s3_exp_core`-type
lemma gives `−2nz = c′/c` with `c ∈ ℂ(z)`, refuted by `not_isLogDerivRadical_algebraMap_polynomial`);
then H6 (`gaussian_not_elementary`, constants `ℂ` with the zero derivation), H7
(`hasElementaryIntegral_iff_anyConstants`), T4, T5.* -/
theorem gaussian_germ_not_elementary (z₀ : ℂ) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧
      g′ = mk z₀ (fun z => Complex.exp (-z ^ 2))
        (by fun_prop : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z ^ 2)) z₀).meromorphicAt := by
  sorry

/-- **NV2 (non-vacuity of T7's hypotheses).** Some tower has a `notElementary` answer and a
realization in a germ field. *Plan: `T` = `ℚ(x)(t)`, `t′ = 1/x` (a log tower), `f = 1/t`, `z₀ = 2`.
The answer: `risch_ne_unknown_of_logTower`, `risch_ne_internal`, and `integral` refuted in the
model (the formal non-elementarity of `li`; **to be located or proved: stop trigger A1-S3**).
The realization: `x ↦ z`, `t ↦` the germ of `log z`, transcendental over `ℂ(z)` (if algebraic,
P3's primitive case gives `b ∈ ℂ(z)` with `b′ = 1/z`, refuted by a residue count); `K` its generated
field (`ρ.gen` by definition), constants by `constants`.* -/
theorem risch_germ_nonvacuous :
    ∃ (n : ℕ) (T : Tower n) (f : Lvl n), risch T f = .notElementary ∧
      ∃ (z₀ : ℂ) (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K),
        letI := restrictDifferential K hK
        Nonempty (Realization T ℂ K) := by
  sorry

/-- **Control C1 (condition (a) is load-bearing).** In the whole germ field every analytic germ
has an antiderivative, so "no antiderivative germ" without D2's restriction is false.
*Plan: `DifferentiableOn.isExactOn_ball` on a disc around `z₀`.* -/
theorem exists_primitive_germ (z₀ : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ g : M z₀, g′ = mk z₀ f hf.meromorphicAt := by
  sorry

end NonVacuity

end Spike

#print axioms Spike.integrateC_hasDerivAt
#print axioms Spike.deriv_mem_adjoin_of_isAlgebraic
```

## Appendix B: the tests (`~/scratch/adr37/lean/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0037 tests (Appendix B): sanity tests for the definitions, P2's controls -/

namespace Spike.Tests

open Spike Risch
open scoped Differential

/-! ## The germ field (D-G): `X′ = 1`, `c′ = 0`, a non-constant, constants exactly `𝕜`, over ℝ and ℂ -/

example : (X (2 : ℝ))′ = 1 := X_deriv _
example : (X (Complex.I))′ = 1 := X_deriv _
example (c : ℂ) : (algebraMap ℂ (M (0 : ℂ)) c)′ = 0 := const_deriv _ c
example : X (2 : ℝ) ∉ Set.range (algebraMap ℝ (M (2 : ℝ))) := X_not_const _
example (a : M (1 : ℂ)) (ha : a′ = 0) : a ∈ Set.range (algebraMap ℂ (M (1 : ℂ))) := constants _ a ha
/-- `(e^z)′ = e^z` (not the zero derivation on a non-constant). -/
example (z₀ : ℂ) : (mk z₀ Complex.exp analyticAt_cexp.meromorphicAt)′ =
    mk z₀ Complex.exp analyticAt_cexp.meromorphicAt := by
  rw [deriv_mk]; simp only [Complex.deriv_exp]

/-! ## D2: elementary germs -/

theorem X_mem_ratZ (z₀ : ℂ) : X z₀ ∈ ratZ z₀ := IntermediateField.subset_adjoin _ _ rfl

/-- `z` is an elementary germ (no generators). -/
example (z₀ : ℂ) : IsElementaryGerm z₀ (X z₀) :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem (⟨X z₀, X_mem_ratZ z₀⟩ : ↥(ratZ z₀))⟩

/-- `e^z` is an elementary germ (one exponential step over `ℂ(z)`: `logDeriv t = z′`). -/
example (z₀ : ℂ) : IsElementaryGerm z₀ (mk z₀ Complex.exp analyticAt_cexp.meromorphicAt) := by
  set t := mk z₀ Complex.exp analyticAt_cexp.meromorphicAt
  have ht0 : t ≠ 0 := mk_ne_zero z₀ analyticAt_cexp (Complex.exp_ne_zero _)
  refine ⟨1, fun _ => t, fun i => ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  refine Or.inr (Or.inr ⟨ht0, ⟨X z₀, IntermediateField.algebraMap_mem _
    (⟨X z₀, X_mem_ratZ z₀⟩ : ratZ z₀)⟩, ?_⟩)
  show t′ / t = (X z₀)′
  rw [X_deriv, deriv_mk]; simp only [Complex.deriv_exp]; exact div_self ht0

/-- Degenerate base (condition (a)): over the whole germ field every germ is "elementary", so
D2's base `ℂ(z)` and T7's generated `K` are load-bearing (with Control C1). -/
example (z₀ : ℂ) (g : M z₀) : ElemOver z₀ ⊤ g :=
  ⟨0, Fin.elim0, fun i => i.elim0,
    (IntermediateField.adjoin _ _).algebraMap_mem
      (⟨g, trivial⟩ : ↥(⊤ : IntermediateField ℂ (M z₀)))⟩

end Spike.Tests

/-! ## The real structure (P2): the honest control and two negative controls -/

open scoped Differential

open Risch.Build Risch.Interval in
/-- Honest control: `∫ 1/x = log x` gives `HasDerivAt` at `r = 2`. -/
example : HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 2 (.inv .x)) 2 := by
  refine Spike.hasDerivAt_of_formal 2 (.inv .x) (.log .x) ?_ ?_
  · intro L _ _ _ S X hX _ dG
    have hp : X ∈ S.P := dG.2
    simp only [Expr.eval]
    rw [S.deriv_Lg hp, hX, one_div]
  · intro c hc
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
    rcases hc with rfl | rfl <;> norm_num [Expr.Cond.RealHoldsAt, realValAt]

open Risch.Build Risch.Interval in
/-- Negative control 1 (the model is not degenerate): the formal hypothesis is **false** for the
wrong pair `e = x`, `G = log x`; the real germ model at `2` refutes it. -/
example : ¬ ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
    Expr.Defined S X .x → Expr.Defined S X (.log .x) →
    Expr.eval S X .x = (Expr.eval S X (.log .x))′ := by
  intro hK
  have h := Spike.hasDerivAt_of_formal 2 .x (.log .x) hK (by
    intro c hc
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
    subst hc; norm_num [Expr.Cond.RealHoldsAt, realValAt])
  have h2 : HasDerivAt (fun t => realValAt t (.log .x)) (2 : ℝ)⁻¹ 2 := by
    simpa [realValAt] using Real.hasDerivAt_log (x := (2 : ℝ)) (by norm_num)
  have := h.unique h2
  norm_num [realValAt] at this

open Risch.Build Risch.Interval in
/-- Negative control 2 (the hypothesis is not vacuous): at `r = −2` the real reading of
`log x`'s condition fails, so the transfer claims nothing there. -/
example : ¬ ∀ c ∈ (Expr.inv .x).conditions ++ (Expr.log .x).conditions, c.RealHoldsAt (-2) := by
  intro h
  have := h (.logArg .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
  norm_num [Expr.Cond.RealHoldsAt, realValAt] at this

#print axioms Spike.hasDerivAt_of_formal
#print axioms Spike.constants
#print axioms Spike.realS
```
