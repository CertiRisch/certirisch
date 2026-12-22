# ADR 0039: S2 of the integrator architecture — constants beyond ℚ as levels

**Status:** **Part 1 (D1–D5, S1–S8, S12) signed off by the lead (2026-11-17) on draft v2**, after
an independent review of v1 (`notes/reviews/2026-11-17-adr39.md`) and a re-check of Part 1
(`notes/reviews/2026-11-17-adr39v2.md`); §13. **Scope (the lead, 2026-11-17): (b), log towers first,
generalized in place**; the exp-tower part is the next stage **S2b** (§13). **Part 2** (D6/S9–S11,
restricted to log towers, in Lean; §14) **signed off by the lead (2026-11-18) on draft v3.2**, after
its review, re-review and targeted check (`notes/reviews/2026-11-17-adr39p2.md`,
`2026-11-18-adr39p2v2.md`, `2026-11-18-adr39p2v3.md`). **ADR 0039 (D1–D6, S1–S12) is signed off
(the lead, 2026-11-18)**; the build starts at M0 (§14.11). The `ToRat` docstring amendment
(§12) is approved, to be applied with S2's first code merge.
**Build:** M0 merged (`fa7efc24`, CI record `1bab0cac`). **M1 built** on `adr39-m1` with the
`K₀` model (option (a), the lead, 2026-11-18): every M1 goal and M2's `exists_realizationK` proved
(§15).
- **Branch** `adr39-s2` (`~/scratch/wt-adr39`, documentation only). **Number** 0039, reserved on
  `main` (rule 14b, `3de93ff4`).
- **Draft files** (Lean, outside the repo): `~/scratch/adr39/Draft.lean` (Appendix A),
  `Tests.lean` (Appendix B), compiled with `lake env lean` against `main`'s `Risch/` (`e9193a74`).
- **Mutation spec:** `~/scratch/adr39/mutants.json`, also `notes/decisions/0039-mutants.json`.

**Sources:** ARCHITECTURE.md (spike branch) §4 S2 row and its calibration notes; ADR 0034 §6.1
(O0c, "a level's constant field", the S2 scope note, the 2× note) and §6.4; ADR 0036 (S1) and
`notes/2026-11-17-adr36-status.md`; ADR 0018 (`ConstCoords`, `TowerK`, Tc1–Tc3, M2-I); ADR 0033
(`NF P`, N4 held) and `notes/2026-11-16-adr33-status.md`; ADR 0026 (F3, F5) and
`notes/2026-11-17-adr26-status.md`. No paper is cited.

## 1. The lead's instruction (2026-11-17)

> ... draft the S2 ADR (reserve the number, rule 14b): constants beyond ℚ as levels. Scope: the
> ℚ-only residue in the step code (logs : ℚ × F, RootSumG, intLimFrom, solveSel) generalized to
> constant-coordinate fields; O0c on demand; NF P from ADR 0033 (its held N4); purely
> transcendental constant fields ℚ(c₁, …, cₖ) as levels, for ADR 0026's F5. Estimates with the 2×
> calibration and S1's actuals. Full checklist; stop for my review brief.

## 2. What exists, and the residue (survey of `main`, `e9193a74`)

**Already generic over a constant field `K`** (ADR 0018, signed off 2026-11-11):
- `LvlK K n`, `TowerK K n` (`Risch/Tower/Level.lean`), with `Lvl n := LvlK ℚ n`;
- the tower check over `K` (`checkTowerK`, Tc1–Tc3, `Risch/TowerK/Check.lean`) and the structure
  theorems over `K` (`Risch/StructureK/`), on **`ConstCoords K`**: a global, finite, injective
  `ℚ`-linear coordinate map, with instances `ℚ`, `QF d`, `BQ a b` (`Risch/Const/`), `NF P`
  (`NF.constCoords`, ADR 0033 S2g);
- M2-I, the `integral` yes-checker over `K` (`Risch/M2I/`).
- The per-level procedures (`rootSumX`, `unitTest`, `dynRem`, `intLimFrom`, `coreG`, …) are written
  over a generic field `K` (the level's field), **but the tower recursion and the headlines are over
  `Tower n`/`Lvl n`, that is `ℚ`** (138 files mention `Tower n`).

**The ℚ-only residue** (what makes `K₀ ≠ ℚ` constants impossible today):

| site | what is `ℚ` | role | generalization |
|---|---|---|---|
| `RootSumG` (`Risch/Run/RootSum.lean`): `R, u, v : Poly ℚ`, `e : ℚ`; `rootOkG`, `contribG` (`powerSumsC` over `ℚ`) | the Rothstein–Trager resultant and its evidence | the log part's root sums | `RootSumC K₀ K` with `ι : K₀ →+* K` (D5); power sums over `K₀` |
| `logs : List (ℚ × F)` (`runX`'s `.int`, `certOf`, `IntCheck`, `LogPartSpec`) | log coefficients | explicit log terms (rational roots of `R`) | `List (K₀ × F)` (roots of `R` in `K₀`) |
| `readMonic`, `unitTest`, `dynRem`, `factorWitnessOk`, `fastRationalRoots`, `sqfreeQ` (`Risch/Run/Run.lean`) | `R` read into `ℚ[z]`, factored over `ℚ`, dynamic evaluation over `ℚ[z]/(R)` | the log-part producer | `K₀[z]`; D5 dynamic evaluation (no factorization needed); an unverified factor producer where one exists |
| `intLimFrom` (`Risch/P11b/Exec.lean:356`): `ToRat.toRat? c`, then `q.den = 1` | is `c ∈ ℤ`? | primitive-level limited integration | the same code with a **lawful** reader on the level's constants (D4); correctness lemmas generalized from `lvlToRat_ratCast`/`lvlToRat_sound`. **Both laws are used** (v2, review M-2): the `some q` exit needs soundness, and the `toRat? c = none → .no` exit needs **completeness** (`ratCast`): a sound reader answering `none` everywhere would make it answer a false `.no` at `c = 1` (`qNone_not_lawful`, CP7) |
| `solveSel` (`Risch/Linear/ArrQ.lean:148`): `ι : ℚ →+* K`, `toQ` | a fast path over `ℚ` | speed only | **none needed for correctness**: `solveSel_eq` holds for any reader (an unverified reader changes only speed). A `K₀` fast path is optional |
| `ToRat` (signed off, ADR 0005, as an **unverified** class) | reading rationals | the two uses above | a lawful class beside it (D4), **a wrapper around the existing `Risch.Exp.OracleSpec.ToRatLawful`** (v2, review M-3; `toRatLawful_iff`); `ToRat` unchanged. Its docstring's "no correctness of the reader is assumed anywhere" is false for `intLimFrom`'s and the exp oracles' `.no` exits: a proposed amendment, §12 |
| `ConstCoords` (ADR 0018 Tc2) | finite global coordinates | `spanQ` in the structure theorems, the tower check | `ConstSpan` beside it (D1): **`ConstCoords` makes a field algebraic over `ℚ`** (`constCoords_isAlgebraic`), so `ℚ(c₁, …, cₖ)` has no instance |

**This table is incomplete (review H-1):** the definitions above are generic, but the correctness and
totality proofs assume rational constants (`IsRegularTower` and its 98 consumer files, the
`∀ a, a′ = 0 → ∃ q : ℚ, a = q` hypotheses, `linearIndependent_constants_of_rat`, the exp oracles'
`ℚ` factorization, `reduceX`). Part 2's survey extends it before M1 (§11).

**The per-row family convention (v2, review L-3).** `ConstCoords` enters `StructureK` only through
`flatQK_spec`'s single-row lemma (`Risch/StructureK/Statements.lean:150–193`). Over `ConstSpan`, each
row is framed with **its own entries as the family** (`F := List.ofFn row`): `frame_lin` then gives
`frame F 0 = 0`, and with `frame_inj`, `Σ rⱼ rowⱼ = 0 ↔ Σ rⱼ frame F (rowⱼ) = 0`. Frames of different
families need not agree, and the proof never compares them. **Framing a row with any other family is
unsound** (the laws hold only on the family's span). The lift needs the cast between
`Fin (List.ofFn row).length` and `Fin m` (`List.length_ofFn`).

**Design principle (as ADR 0018):** generic definitions are added **beside** the signed-off `ℚ`
ones; nothing signed off is edited. The `ℚ` instance of each generalized definition is proved equal
to today's (conservativity), e.g. `rootOkC_ofQ` (S6, proved by `rfl`).

### 2.1 H-1 survey (Part 2, step 1; read-only; `origin/main` at `3de93ff4`, `Risch/` = `e9193a74`'s)

The lead (2026-11-17): "Start Part 2's H-1 survey now, read-only, while the re-check runs; stop
after the survey for my scope decision." Raw greps: `~/scratch/adr39/survey/` (`isreg_files.txt`,
`isreg_counts.txt`, `rat_destruct.txt`, `rat_hyps.txt`, `qlog_consumers.txt`, `dir_sizes.txt`).
**Classification:** *generalizes* (the proof carries over with the `K₀` hypothesis, re-proof
estimated), *speed-only* (correctness independent of the site), *outside S10* (not needed for
S10's claims: soundness in every realization, totality on log towers, the `ℚ` instance equal to
`risch`).

**The finding that dominates the estimate.** `IsRegularTower T` (S13, `Risch/Tower/Level.lean:169`)
is *by definition* "every constant is rational" (`∀ a, T.D a = 0 → ∃ q : ℚ, a = q`), and the run,
its stage lemmas and the headlines are typed over `Tower n = TowerK ℚ n` / `Lvl n = LvlK ℚ n`
(`abbrev`s). So lifting the run to `TowerK K₀` is not a change of hypotheses at a few sites: every
tower-typed definition and lemma on the run's path is re-typed. Tower-typed code by directory
(files mentioning `Tower n`/`Lvl n`/`IsRegularTower`; lines of those files):

| dir | files (all) | tower-typed files | their lines | on the log-tower run (`runX`, P10)? |
|---|---|---|---|---|
| `Run/` | 52 | 29 | 6,197 | **yes** (P10's run, log part, side conditions, limited integration, O4) |
| `P11b/` | 46 | 25 | 6,087 | no (P11b: exp and mixed towers; `runUW`'s dispatch) |
| `Exp/` | 33 | 14 | 9,376 | no (P11a; the exp oracles) |
| `QLog/` | 9 | 7 | 3,828 | no (K1: never-`unknown` on exp towers) |
| `B1/` | 10 | 8 | 1,180 | no (PLD on exp levels) |
| `Tower/` | 11 | 9 | 1,673 | partly (realizations, S12, `RegularIff`) |
| `Structure/` | 8 | 5 | 1,387 | the `K` versions exist (`StructureK/`, ADR 0018 Tc2/Tc3) |
| `Spec/` | 21 | 16 | 8,905 | outside S2 (Q1 deferred, S3 debt) |
| `Rde/`, `Monomial/`, `Linear/`, `Rational/` | 58 | 0 | 13,919 | generic over the field already |

`IsRegularTower` has 104 consumer files (P11b 19, Run 13, Spec 12, Exp 11, Route 8, Tower 7, Build
7, QLog 5, B1 5, NonVac 4, G0 4, Structure 3, G0F 2, StructureK/G0K/Certificate/Analytic 1 each).
Route, Build, G0*, NonVac, Certificate and Analytic are **outside S10** (the expression builder,
routes and algebraic stages; S10 is the run over `TowerK K₀`).

**Sites that use the rational content** (36 `obtain ⟨q, …⟩ := hreg …` extractions,
`rat_destruct.txt`; 36 explicit rational-constant hypotheses, `rat_hyps.txt`), by group:

| group | representative sites | what the proof uses | classification | re-proof |
|---|---|---|---|---|
| **integer tests on constants** | `P11b/Spec/PrimLevel.lean:98` (`intLimFrom_correct`), `Exp/Spec/LogLevelDriverSpec.lean:460`, `Exp/OracleCore.lean:41` (`intOfG`) | the reader reads `c` as `q`, then `q.den = 1` | **generalizes** with a lawful reader (D4): `c ∉ ℚ` gives `none`, and `none → .no` is correct since `c ∉ ℤ` (completeness, M-2) | 20–40 each; log path: `intLimFrom` only |
| **reader totality** ("every constant reads as a rational") | `Run/SideSpec.lean:33`, `Run/LimIntXSpec.lean:116`, `Exp/Spec/WeakNormTotal.lean:1074` (`hsome`), `Run/UnitTestTotal.lean`, `Run/RootSumIsSome.lean:156`, `Run/PipelineTotal`, `Run/ParamAnsTotal` | totality proofs show the reader never fails | **mixed:** `LimIntX`/`Pipeline` use `solveSel` (same answer as `solveArr` for any reader, `solveSel_eq`): **speed-only**, re-proof through `solveArr` 30–60 each. `SideSpec`/`UnitTestTotal`/`RootSumIsSome`/`Run.lean:153,188` read the log part's resultant into `Poly ℚ`: **generalizes by M1's redesign** (D5 `RootSumC`), already budgeted in M1 | 30–60 (speed-only) |
| **O4 `reduceX`** | `Run/Reduce.lean:222` | none for soundness: `reduceX_spec` holds for any `ψ` and any answer; on a non-rational entry it returns `ans` unchanged; totality is `isSome` through `Option.map` (`ParamAnsTotal.lean:45,63`) | **speed-only** (answer size), for S10 | 0 |
| **exp oracles' ℚ factorization** | `Exp/OracleCore.lean:41–70` (`intOfG`, `stripG`: `readMonic`, `sqfreeQ`, `fastRationalRoots`/`rationalRoots`), `Exp/Driver.lean:271` (`cheapYes`), `Exp/Spec/OracleNo.lean:173,261`, `B1/NoRoot.lean:189` | rational roots of the residue resultant; rational constants | **generalizes** with a new integrality lemma: the residues of a log-derivative are integers, so a non-rational coefficient of the monic resultant means a non-integer root, and `stripG`'s `none → .no` stays correct; `OracleNo`/`NoRoot` take the constant in `K₀` instead of `ℚ` | 200–500; **exp towers only** |
| **K1 (`IsQLogForm`), M-1** | `QLog/Drv.lean:90` (`hT c₁ hc1`), `QLog/Param.lean:571`; consumers: `QLog/` 8 files, `Spec/` 7 | ℚ coefficients of a Liouville form; `b1At_qlog` | **outside S10** in both scopes: K1 serves B1's decidedness on exp levels (never-`unknown`); on log towers `PLDQ` is empty and `η₀ = Du/u` is ℚ-log; soundness does not use it. Over `K₀` on exp towers, `x^c` (`Db = c·x′/x`, `c ∉ ℚ`) is not ℚ-log, so a totality claim there would need `IsQLogForm` with `K₀` coefficients (a later ADR) | 0 for S10 |
| **realizations** | `Tower/Realization.lean:411` (`linearIndependent_constants_of_rat`), used by S12 `Realization.algebraicIndependent` (`:462`) | ℚ-independence of monomials and rational constants | **generalizes**: over `K₀` with `IsRegularTowerK`, the monomials are `K₀`-independent (the generators are algebraically independent over `K₀`), constants are `K₀`; needs D6's realization over `K₀` (H-2) | 150–300 with the realization's definition |
| **structure theorems, tower check** | `Structure/Descent.lean:113,182,235`, `Structure/Statements.lean:247`, `Tower/RegularIff.lean`, `Tower/Regular.lean:80` | rational constants in the descent | **generalizes**: the `K` versions exist (`StructureK/`, `RegularIffK`, `RegularK`: Tc1–Tc3, ADR 0018); M2b adds the `ConstSpan` variant beside them (Q3) | 300–700 (M2b, as drafted) |
| **S1's layer** | `Spec/Tower/Level.lean:188–230`, `Spec/Tower/Obligations.lean:242,282` | levels' constants | **outside S2** (Q1 deferred; S3 debt) | 0 |
| **outside the run** | `Build/Embed.lean`, `Build/Totality.lean`, `G0/Exists.lean`, `GCInt/Bound.lean`, `JacK/CompleteK.lean`, `NonVac/CanonAccept.lean`, `Route/Run4.lean` | | **outside S10** | 0 |

**What the reviewer's proxy adds** (`qonly_files.txt`, 43 files): beyond the rows above, the log
part's files (`Run/RootSum*`, `LogPart*`, `LogStage*`, `DynGcd*`, `Sqfree*`, `RemPoly*`,
`UnitTest*`, `IntCheck`, `Producer*`, `RootOk*`, `Leaf*`) are M1's (§6's "≈ 2,900 lines over 9
files" undercounts them: 17 files); `Run/Run.lean`, `Run/Risch.lean`, `Run/RischSound.lean`,
`Run/Core2.lean`, `Run/S14.lean` are the run's top (M2a); the rest are P11a/P11b/QLog (exp
towers).

## 3. Scope and non-goals

**In scope:**
1. **D1–D4:** the constant-field interface (`ConstSpan`, the lawful reader) and its instances: `ℚ`,
   `QF d`, `BQ a b`, `NF P` (via `ConstCoords`), and `ℚ(c₁, …, cₖ)` (D2–D3, fractions level by level).
2. **D5:** the log part's residue over `K₀` (`RootSumC`, `rootOkC`, `contribC`, `logs : List (K₀ × F)`,
   the producer over `K₀[z]`), with conservativity at `K₀ = ℚ`.
3. **The run over `TowerK K₀`** (`runX`, the drivers, `runUW`'s dispatch) for `K₀` a `ConstSpan`
   field with a lawful reader, with v1's headlines over `K₀`: soundness of `integral` and
   `notElementary` in every realization whose constant map extends an embedding of `K₀`; totality on
   log towers; the `ℚ` instance equal to today's `risch` (verdicts and certificates).
4. **O0c on demand** (ADR 0034 §6.1): the level `K₀ ⊗ ℚ[z]/(m)` for an irreducible `m`, i.e. `NF`
   over `K₀` (`CompPoly`'s `ExtensionParams F` is generic in `F`), used where an answer needs an
   explicit algebraic constant.
5. **`NF P` from ADR 0033** (its held N4): towers over `NF P`, and the 26 nested-radical trig entries.
6. **`ℚ(c₁, …, cₖ)` as levels, for ADR 0026's F5:** towers over `QT k`, and F5's groundwork, the
   evaluation map at algebraically independent constants (S7) with its negative control (S8).

**Not in scope:** F5 itself (the conditional `notElementary` answer for ADR 0026's expressions: a
later ADR, as ADR 0026 schedules it); S1's specification layer over `K₀` (open question Q1); the
algebraic case (S3 onwards); `unknown`'s generic headlines (ADR 0034 §6.4's limitation).

## 4. Definitions for sign-off (Appendix A)

| # | name | content | sanity tests (Appendix B) |
|---|---|---|---|
| D1 | `ConstSpan K` | per finite family `F`: `width F`, `frame F : K → Fin (width F) → ℚ`, `ℚ`-linear (`frame_lin`) and injective (`frame_inj`) **on `F`'s `ℚ`-span** | on `ℚ`: `frame [] (3/4) = [3/4]`, `frame [1/2] 0 = [0]` |
| S1 | `ConstSpan.ofConstCoords` (a low-priority instance, **proved**), `ofConstCoords_frame` | every `ConstCoords` field is `ConstSpan` (global coordinates for every family) | — |
| D2 | `denP`, `clearP`, `degB`, `lowFam`, `fracWidth`, `fracFrame`, `fracSpan` | `ConstSpan (Frac K)` from `ConstSpan K`: clear the family's denominators, frame the coefficients one level down | linearity on `[c, 1/(c+1)]` (three combinations); **independence by a rank check** (a nonzero 2×2 minor, `indep2`; v2, review L-1), with its control (proportional frames of `c`, `2c` fail it); `0 ↦ 0`; empty family; a constant `5`; `c` is not `1` |
| D3 | **`def QT k`** (v2, review L-4: a `def` over `LvlK ℚ k`, not an `abbrev`, with `Field`/`DecidableEq`/`CharZero`/`ToRat` by `inferInstanceAs`), `cvar`, `qtSpan` | the purely transcendental constant fields as iterated fractions; their indeterminates; `ConstSpan` level by level. Being a `def`, `ConstSpan` is an instance on `QT k` but **not on the tower levels `Lvl k`** (fields of non-constants) that share its carrier | `#synth ConstSpan (QT 2)` succeeds and `#synth ConstSpan (Lvl 2)` fails (`#guard_msgs`); two indeterminates: `c₁ ≠ c₂`, linearity, **pairwise ℚ-independent frames** (rank checks) on `[c₁, c₂, c₁c₂]`, with a proportional control (`c₁`, `3c₁`); a nested coefficient of positive degree (`c₂·c₁²`) |
| D4 | `ToRatLawful K` (`ratCast`, `sound`), **a class wrapper around `Risch.Exp.OracleSpec.ToRatLawful`** (v2, review M-3: `toRatLawful_iff`); `nfToRat` | the lawful reader beside the unverified `ToRat`, one notion with the exp oracles'; the `NF P` reader (rational iff all non-constant coordinates vanish). **Both laws are needed:** `qNone_not_lawful` (a sound reader answering `none` everywhere is not lawful; review M-2) | `toRat? (3/4) = some (3/4)`, `toRat? c = none`, `toRat? (c/c) = some 1`, `toRat? (c₁c₂) = none`; on `ℚ(√2)`: `√2 ↦ none`, `3/4 ↦ 3/4`, `√2·√2 ↦ 2` |
| D5 | `RootSumC K₀ K`, `RootSumC.ofQ`, `rootOkC ι` | the Rothstein–Trager evidence over `K₀` with `ι : K₀ →+* K` | S6 (`rfl`) |
| D6 | (M1–M2, specified here, written at the build) `contribC`, `logs : List (K₀ × F)`, `readMonicC`, `unitTestC`, `dynRemC`, `rootSumXC`, `intLimFrom` at `LvlK K₀`, `runXK`, `runUWK`, `rischK₀` | the log part and the run over `K₀`; each `ℚ` instance proved equal to today's | at the build |

## 5. Statements

| # | name | status | content |
|---|---|---|---|
| S1 | `ConstSpan.ofConstCoords`, `ofConstCoords_frame` | **proved** | `ConstCoords K → ConstSpan K`, with the global coordinates as frames |
| S2 | `fracFrame_lin` | goal (M0) | `fracFrame` is `ℚ`-linear on the span of `F` |
| S3 | `fracFrame_inj` | goal (M0) | `fracFrame` is injective on the span of `F` |
| S4 | `toRatLawfulLvl` | **proved** | today's level reader is lawful: v2, the existing `Risch.Exp.OracleSpec.lvlToRat_lawful` through `toRatLawful_iff` (review M-3) |
| S5 | `toRatLawful_frac` | **proved in v2** (review M-3) | the `Frac` reader is lawful over a lawful reader: the generic form of `lvlToRat_ratCast`/`lvlToRat_sound_aux`'s successor step |
| S6 | `rootOkC_ofQ` | **proved** (`rfl`) | conservativity of the root-sum check at `K₀ = ℚ` |
| S7 | `evalQT_exists` | goal (M4) | algebraically independent `γ` in a field `C` give a ring map `ℚ(c) → C`, `cᵢ ↦ γᵢ` (F5's realization step) |
| S8 | `evalQT_zero_none`, **`evalQT_one_none`, `evalQT_square_none`** (v2, review M-4) | **proved** | no such map at a dependent value: `c ↦ 0`; `c ↦ 1` (nonzero); and `(c₁, c₂) ↦ (t, t²)` in `ℚ(t)`, an injective family of transcendentals that is dependent (`c₂ − c₁² ↦ 0`). Together they pin S7's hypothesis to algebraic dependence itself, not to "nonzero", "injective" or "each entry transcendental" |
| S9 | (M1) `logStageC_sound`, `rootOkC_sound` | goal | the generalized log part's certificate is sound (as `logStage_ok_data`, `rootOkG_map`) |
| S10 | (M2) `rischK₀_sound`, `rischK₀_total_log`, `rischK₀_ofQ` | goal | the run over `K₀`: soundness in every realization extending `K₀ ↪ C`; totality on log towers; at `K₀ = ℚ` equal to `risch` (verdicts and certificates) |
| S11 | (M4) `notElem_transfer_indep` | goal (statement at M4, for F5) | a `notElementary` over `QT k` holds in every structure realizing the tower over algebraically independent constants (S7 + S10) |
| S12 | (M0) `nfToRat_lawful` | goal | the `NF P` reader is lawful. `Fact (Irreducible P.poly)` stays (v2, review L-2): the statement's cast `(q : NF P)` and the coordinates are read through `NF P`'s `Field` instance (`NF.instField`, `ratCast_eq_ofRat`), which assumes it; `nfToRat` itself, a coordinate test, does not |

**Sorry'd goals in the draft (v2):** S2, S3, S7, S12 (and through S2/S3 `fracSpan`, `qtSpan`):
`#print axioms` shows `sorryAx` for exactly these (§9.8). S5 is proved in v2. S9–S11 are stated at
their milestones (their types depend on D6; Part 2 states them in Lean before M1, review H-2).

## 6. Milestones, estimates and stop triggers

**Calibration** (the lead, 2026-11-17; ADR 0034 §6.1): S1's actuals were 11,881 raw Lean lines
against 6,350–9,900; transliteration ran at **0.55×** its estimate (M2), composition proofs at
**about 2×** (M3). Rows marked (C) are composition and carry the 2× factor; ARCHITECTURE's S2 row
(2,500–5,000) is widened, not narrowed (its calibration rule).

| milestone | content | raw | with 2× on (C) |
|---|---|---|---|
| **M0** | D1–D4 into `Risch/Const/` beside `ConstCoords`; S2, S3, S5, S12; instances `ℚ`, `QF`, `BQ`, `NF P`, `QT k`; sanity tests | 500–900 | 500–900 |
| **M1** | D5–D6's log part over `K₀`: `RootSumC`, `contribC` (power sums over `K₀`), `logs : List (K₀ × F)`, the producer over `K₀[z]`, their specs (today ≈ 2,900 lines over 9 files); S9; conservativity lemmas | 1,500–2,600 | 1,500–2,600 |
| **M2a** (pilot) | `runX` over `TowerK K₀` on log towers, with soundness and totality | 600–1,200 (C) | 1,200–2,400 |
| **M2b** | the rest of the run (`drvs`, P11a/P11b dispatch, `runUW`), the ConstSpan-based tower check (Tc2/Tc3 beside the signed-off ones), S10 | 900–2,300 (C) | 1,800–4,600 |
| **M3** | O0c on demand (`NF` over `K₀`) | 400–1,000 | 400–1,000 |
| **M4** | `QT k` levels end to end; S7, S11 | 300–700 (C) | 600–1,400 |
| **M5** | corpus: N4's 26 trig entries over `NF`/`QF`/`BQ`; the `ℚ` instance against `risch` on the 173 exp/log entries (verdicts and certificates equal); `QT k` examples; timing | 300–600 | 300–600 |
| **S2** | | **4,500–9,300** | **6,300–13,500** |

(M3 is deferred to S2b by the lead, 2026-11-19, §16.3. M5's row is narrowed by the lead, 2026-11-19: no `notElementary` answer over `K₀ ≠ ℚ` is reported
until `Sound.stage_no` for `dyn`'s stage is proved; §16.3.)

If Q1 (S1's specification layer over `K₀`) is in scope: **+3,500–7,000** (C), from S1's 11,881
lines at 0.3–0.6× (most of S1's proofs are over a generic level field; the class and tree layers are
re-typed).

**Stop triggers:**
1. **Total:** S2's running total exceeds **13,500** raw lines (the upper estimate with the factor).
2. **Pilot (M2a):** M2a exceeds **2,400** lines: stop and re-estimate M2b from its actuals.
3. **Conservativity:** the `ℚ` instance of a generalized definition is not provably equal to today's
   (verdicts and certificates) without changing a signed-off body: stop.
4. **Signed-off definitions:** any change to a signed-off definition (`ConstCoords`, `ToRat`,
   `RootSumG`, `certOf`/`TowerIntegralCert`'s `logs`, Tc1–Tc3) instead of a definition beside it.
   **Amended (the lead, 2026-11-17):** in-place generalization of code that is **not** signed off is
   allowed when the `ℚ` instance is `rfl`-equal to today's; any signed-off body still may not be
   edited. (The `ToRat` docstring amendment, §12, is a separately approved docstring-only edit.)
5. **Timing:** the `ℚ` instance is more than 10% slower on the corpus (a timing measurement, under
   the lock, rule 12).
   **Amended (the lead, 2026-11-19; §18.4):** at M5 it fired (10.6%, 10.4% on P10's 57 entries),
   and the profile put the whole overhead in H-1's run-level re-check of each stage's `ok`
   (`checkOkK` in `stepRunK`/`baseRunK`, signed-off bodies), not in a slip outside them. Trigger 5
   is amended to allow that measured overhead (10.4–10.6% summed; per entry median 1.13×, up to 1.32× on entries over 5 ms): ℚ users
   keep today's `risch`, proved equal (`runXK_ofQ`), so the overhead applies only where `K₀ ≠ ℚ`.
   Any further slowdown beyond it still stops.
6. **`QT k` frames:** S2/S3 not provable for the iterated construction (D2) as defined: stop and
   report (the frame would need a different normal form).
7. **Rational-constant hypotheses (review M-6; the lead, 2026-11-17):** stop if replacing a
   rational-constant hypothesis (`IsRegularTower`'s "every constant is in ℚ", `∀ a, a′ = 0 → ∃ q : ℚ,
   a = q`, `hsome`) by its `K₀` form forces re-proving more than **150 lines of one stage**.

The total trigger stays **13,500** (the lead, 2026-11-17).

### 6.1 Re-estimate after H-1 (Part 2, step 1)

§6's M2a/M2b assumed the run's proofs are generic over the field. They are generic over the
*level* field, but the run is typed over `ℚ`-towers, so lifting it re-types every tower-typed
definition and lemma on its path (§2.1). Two ways to do that, which the ADR has not chosen
(trigger 4 forbids editing signed-off definitions; trigger 3 contemplates a "generalized
definition" whose `ℚ` instance is `rfl`-equal):
- **(i) generalize in place:** the run's definitions take `K₀`, and `Tower n := TowerK ℚ n` keeps
  every signed-off statement and the `ℚ` instance `rfl`-equal. Lines changed, not copied. It edits
  P11b's signed-off provenance bodies (their types), so for scope (a) it needs the lead's sign-off;
  P10's run bodies (`Run/`) are not on CLAUDE.md's list.
- **(ii) copies beside:** a `K₀` copy of every tower-typed file on the path, signed-off code
  untouched.

Estimates (raw lines added, as the triggers count them; in-place churn counted as lines changed,
15–30% of the tower-typed lines on the path, from S1's M2: 0.55× for transliteration):

| scope | M2 (in place) | M2 (copies beside) | S2 total (in place) | S2 total (copies) |
|---|---|---|---|---|
| **(a) full scope as drafted** (P10 + P11a + P11b + exp oracles + B1 over `K₀`; tower-typed path ≈ 25,600 lines: `Run/` 6.2k, `P11b/` 6.1k, `Exp/` 9.4k, `B1/` 1.2k, `QLog/` ≈ 1k for soundness, `Tower/` 1.7k) | churn 3,800–7,700 + rational-content sites ≈ 30 × 40–100 = 1,200–3,000 + exp integrality lemma 200–500 = **5,200–11,200** | 0.6–1.0 × 25,600 + sites = **16,600–28,600** | **8,500–17,700** | **19,900–35,100** |
| **(b) log towers first** (P10 `runX` over `K₀`; path ≈ 7,000 lines: `Run/` 6.2k, `Tower/` realizations ≈ 0.8k) | churn 900–1,900 + sites 300–800 + realization over `K₀` 150–300 + Tc2/Tc3 `ConstSpan` variant 300–700 = **1,700–3,700** | 0.6–1.0 × 7,000 + 1,000 = **5,200–8,000** | **5,000–10,200** | **8,500–14,500** |

(S2 total = M0 500–900 + M1 1,500–2,600 + M2 + M3 400–1,000 + M4 600–1,400 + M5 300–600; M1 and
M4 as in §6. With the 2× composition factor on M2 the in-place figures become (a) 13,700–28,900,
(b) 6,700–13,900; M2 here is mostly re-typing, not composition, so the factor is shown but not
applied in the table.)

**M4's estimate, v3.2 (ADR 0039 Part 2's targeted check, L-3; the lead, 2026-11-18).** M4 also
proves F5's bridge `F5Model.ofRealizationK` (§14.3), whose substantive step is the **descent**
(`RealizationK.gens_indep`): (1) the constants of `Frac (C ⊗_{QT k} K)` are `C`; (2) a `v` there
with `Dv ∈ K` can be replaced by one in `K` (trace for the algebraic part of `C`, specialization
for the transcendental part); then a log generator algebraic over a level with the same constants
lies in it. New mathematics, not composition: **+400–900** raw, so M4 is **700–1,600** raw and
**1,000–2,300** with the 2× on its (C) part; S2's totals become **4,900–10,200** raw and
**6,700–14,400** with the factor, and (b)'s in-place total **5,400–11,100**. The tables above are
Part 1's (signed off) and are left as they were. **Against stop trigger 1:** the trigger is on the
running raw total (13,500); the revised raw upper bound (10,200) is below it, but the upper bound
with the factor (14,400) now exceeds it, so trigger 1 can fire inside the estimate's range.

**So (a) grows well past 13,500** in every variant but in-place's lower end, and past it in all
variants with the factor. **(b) stays within 13,500** in place (and in copies up to its middle).

### 6.2 Proposal: log towers first (for the lead's scope decision)

**Keep (S2 as scoped):**
- M0 (D1–D5, S1–S8, S12, as signed off in Part 1), M1 (the log part over `K₀`), M3 (O0c), M4
  (`QT k` levels, S7, S11);
- M2 = `runX` (P10) over `TowerK K₀` on **log towers**, with the `ConstSpan` tower check beside
  Tc2/Tc3 (Q3), realizations over `K₀`, `intLimFrom`'s integer test through the lawful reader;
- S10 restated: soundness in every realization **on log towers over `K₀`**, totality on log towers,
  the `ℚ` instance equal to `risch` on log towers (where `risch` = `runX` through `runUW`'s
  dispatch, ADR 0036 §4.1); S11 (F5's transfer) on log towers;
- M5: the `ℚ` instance against `risch` on the corpus's log-tower entries (P10's 57); `NF`/`QF`/`BQ`/
  `QT k` log-tower examples.

**Defer (a later S2b or its own ADR, re-estimated from (b)'s actuals):**
- P11a, P11b and `runUW`'s exp/mixed dispatch over `K₀`; the exp oracles' integrality lemma; B1;
- K1 over `K₀` (M-1: `IsQLogForm` with `K₀` coefficients for `x^c`);
- **N4's 26 trig entries** (they are exp towers, `e^{ix}` with `i` in `QF`/`NF`): the held N4 corpus
  is not reached by (b). This is (b)'s main cost against ADR 0033's motivation.

**Statements that change:** S10 (log towers only), S11 (log towers only), M5's corpus claim. D1–D5,
S1–S8, S12 are unchanged.

**Estimate (b):** **5,000–10,200** raw in place (8,500–14,500 with copies beside); triggers:
total 13,500 (unchanged; or 10,200 if the lead prefers (b)'s upper end), M2a's pilot trigger
becomes M2's (2,400 raw at the pilot = `runX`'s first stage set), and M-6's new trigger (stop if
replacing a rational-constant hypothesis forces re-proving more than 150 lines of one stage).

**Decisions for the lead:**
1. Scope: (a) full, or (b) log towers first (with N4's trig entries deferred).
2. Method: (i) generalize the run in place (`Tower n := TowerK ℚ n`, `ℚ` instance `rfl`-equal;
   under (a) this edits P11b's signed-off provenance bodies' types and needs sign-off), or (ii) copies
   beside (trigger 4 as drafted). The estimates differ by about 2× (b) to 3× (a).

## 7. Open questions: the lead's answers (2026-11-17)

The lead, verbatim:

> Answers: Q1 defer, recorded as S3 debt (S3 needs algebraic steps over constants in specification
> form; revisit with S2's actuals); Q2 beside; Q3 yes; Q4 dynamic evaluation only for this ADR
> (factorization over NF/ℚ(c) a later follow-up if reach needs it); Q5 yes. Record these; the
> review is starting.

| question | answer | consequence in this ADR |
|---|---|---|
| **Q1.** S1's specification layer (levels, `p11bLevel`, S23–S26) over `K₀` | **deferred; S3 debt** | Not in S2's scope or estimate (the +3,500–7,000 row is excluded). **S3 debt:** S3 needs algebraic steps over constants in specification form; revisit with S2's actuals. S2's run over `K₀` refines `risch` at `ℚ` (S10) and is sound (S9) without the specification layer |
| **Q2.** `ConstSpan` beside `ConstCoords`, or generalize `ConstCoords` | **beside** | D1 as drafted; `ConstCoords` (ADR 0018) unchanged; `ConstCoords → ConstSpan` (S1) |
| **Q3.** the tower check and structure theorems over `QT k` | **yes**: a `ConstSpan` variant beside Tc2/Tc3 | M2b builds it; their proofs do not use algebraicity of the constants (stop trigger 6 if they do) |
| **Q4.** the log part's factorization over `K₀` | **dynamic evaluation only** for this ADR | No factorizer over `NF P` or `ℚ(c)`: explicit `logs` over `K₀` appear only for roots a producer proposes; root sums otherwise stay implicit (`RootSumC`). Factorization over `NF`/`ℚ(c)` is a later follow-up, if corpus reach needs it |
| **Q5.** O0c's trigger | **yes**: only where a certificate needs an explicit algebraic constant | Root sums stay implicit; M3 builds O0c for that case only |

## 8. Rule 9c table

| stage / checker | input | witness or problem data |
|---|---|---|
| `ConstSpan.frame F a` | `F`, `a` | problem data: the family is the run's constants, computed from `f` (rule 9c); the frame is computed |
| `ToRatLawful` reader | a constant | problem data; the reader is lawful (D4), not a witness |
| `rootOkC ι rs` | `rs.R` | problem data (computed: the Rothstein–Trager resultant over `K₀`) |
| | `rs.u, rs.v, rs.S, rs.A, rs.B, rs.Q, rs.e, rs.g, rs.H` | witnesses (Bézout and evidence), checked by `rootOkC` |
| the log-part producer over `K₀` | factor proposals | witnesses, checked by multiplication (as `factorWitnessOk`); a missing factorization only defers to dynamic evaluation |
| `evalQT_exists` | `γ` | hypothesis data (the actual constants); independence is a stated hypothesis, never checked by a run (F5) |

## 9. Checklist

### 9.1 Degenerate settings (machine-checked in Appendix B unless stated)

| setting | result |
|---|---|
| empty family `F = []` | frame of `0` is `0`; on `ℚ`, `frame [] (3/4) = [3/4]` (global coordinates) (`#guard`s) |
| zero element | frame `0` (`#guard`s on `ℚ` and `ℚ(c)`) |
| a constant family `[5]` | linear (`#guard`) |
| a rational constant vs an indeterminate | `c` and `1` get different frames; `toRat? c = none`, `toRat? (c/c) = some 1` (`#guard`s) |
| nested fields (`ℚ(c₁, c₂)`) with a lower coefficient of positive degree | `c₂·c₁²` has a nonzero frame, different from `c₂·c₁`'s (`#guard`s; they catch CM4) |
| an element outside the family's span | the frame is not claimed there (D1's laws are on the span only); `clearP` returns `0` for a non-polynomial, by design |
| a dependent value for `c` | no evaluation map (S8, proved) |
| characteristic `p`, the zero derivation | not reachable: `CharZero` is assumed; constants carry the zero derivation by construction |
| `NF P` with a reducible `m` | the `Fact (Irreducible P.poly)` hypothesis of `NF.constCoords` (ADR 0033); `nfToRat` (a coordinate test) does not need it, but S12's statement does, through `NF P`'s `Field` instance (v2, review L-2) |
| a sound but incomplete reader (`none` everywhere) | not lawful (`qNone_not_lawful`); `intLimFrom`'s `none → .no` exit needs completeness (v2, review M-2) |
| `ConstSpan` on a tower level (a field of non-constants) | not an instance: `QT` is a `def` (`#synth ConstSpan (Lvl 2)` fails, `#guard_msgs`; v2, review L-4) |
| `e = 0`, `R = 0`, `B = 0` in a root sum | rejected by `rootOkC` as by `rootOkG` (S6; CP1 shows dropping `e ≠ 0` breaks S6) |

### 9.2 Honest-input controls

Every reject exit has an accepted honest input: the frames of `c`, `1/(c+1)`, `c₁c₂` are nonzero and
pairwise ℚ-independent (rank checks, v2); `toRat? (3/4)` and `toRat? (√2·√2)` read rationals; S6 accepts exactly
`rootOkG`'s root sums.

### 9.3 No unstated signatures

D1–D5, S1–S8 and S12 are in Appendix A. D6 and S9–S11 are specified in §4–§5 and stated at their
milestones (their types depend on the generalized run); the review should check §4's D6 row covers
every residue site in §2's table.

### 9.4 Path coverage

At the draft stage only `D2 → D4` runs end to end (`ℚ(c)` frames and readers). The end-to-end path
test for the run over `K₀` is M2a's (a log tower over `QT 0`, e.g. `∫ c/x`), then M5's (N4's trig
entries over `NF P`; the `ℚ` instance on the 173 entries). **Stand-ins:** none.

### 9.5 Non-vacuity (item 10)

D1's laws quantify over families and coefficient vectors, not realizations. S7 quantifies over
fields `C`; its non-vacuity: `C := QT k` itself with `γ := cvar k` (to be proved with S7, M4). S11
quantifies over structures with independent constants; its failure-site row is "a `QT k` answer
transferred to dependent constants" (excluded by S7's hypothesis, S8).

### 9.6 Routing (item 11)

No routing change in the draft. M5 must keep every existing route's answers (the `ℚ` instance equal
to `risch`, verdicts and certificates; `Test/RouteCorpus*` unchanged).

### 9.7 Failure sites (section "9.7 Failure sites")

| failure site | consequence | excluded by |
|---|---|---|
| a `ℚ`-relation among constants invented or missed (frame not linear or not injective on the span) | a wrong structure-theorem verdict (a new constant missed, a regular tower refused) | `fracFrame_lin`, `fracFrame_inj`, `ConstSpan.ofConstCoords` |
| a non-integer constant read as an integer (`intLimFrom`'s `some q` exit; soundness) | a wrong limited-integration answer | `toRatLawfulLvl`, `toRatLawful_frac`, `ToRatLawful`, `toRatLawful_iff` |
| an integer constant not read (`intLimFrom`'s `none → .no` exit; completeness) | a false `.no` | `qNone_not_lawful`, `toRatLawful_iff`, `ToRatLawful` |
| an `NF P` element read as rational when it is not | as above | `nfToRat_lawful`, `nfToRat` |
| the `ℚ` instance's log part changes | a verdict or certificate differs from today's `risch` | `rootOkC_ofQ` |
| a `ConstCoords`-only result applied to `ℚ(c)` | an unproved algebraicity assumption | `ofConstCoords_frame`, `ConstSpan.ofConstCoords` |
| a `QT k` answer transferred to dependent constants | a false `notElementary` about actual functions | `evalQT_zero_none`, `evalQT_one_none`, `evalQT_square_none`, `evalQT_exists` |

Script output: §9.10.

### 9.8 Compilation and axioms (v2)

Appendix A + Appendix B compile with 0 errors (warnings: `declaration uses 'sorry'` for the listed
goals; one info line, `#synth ConstSpan (QT 2)`): **14.6 s, 4.05 GB peak RSS** (`/usr/bin/time`,
`lake env lean` from `~/scratch/wt-s1build`, not a timing measurement; v1's 6.2 s did not import
`Risch.Exp.Spec.OracleAB`, which D4's wrapper now needs). A deliberately flipped `#guard` (the F1
rank check negated) fails ("did not evaluate to `true`"), so the guards run. `#print axioms`:

```
'Risch.S2.ConstSpan.ofConstCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.ofConstCoords_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.fracSpan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.qtSpan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.toRatLawful_iff' depends on axioms: [propext, Quot.sound]
'Risch.S2.toRatLawfulLvl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toRatLawful_frac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.rootOkC_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.evalQT_zero_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.evalQT_one_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.evalQT_square_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.qNone_sound' does not depend on any axioms
'Risch.S2.qNone_not_lawful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.fracFrame_lin' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.fracFrame_inj' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.nfToRat_lawful' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.evalQT_exists' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`sorryAx` appears exactly in the four goals S2, S3, S7, S12 and in `fracSpan`/`qtSpan` (through S2,
S3). `toRatLawful_iff` uses `[propext, Quot.sound]`, `qNone_sound` no axioms.

### 9.9 Mutation table (v2)

`main`'s harness (`scripts/mutate_common.py` at `origin/main`, checked equal), spec
`~/scratch/adr39/mutants.json` (also `notes/decisions/0039-mutants.json`), root `~/scratch/wt-s1build`,
both modes. v2 adds **CP7** (`ToRatLawful.ratCast := True`, review M-2) and corrects CP6's reason (S7
is at M4; review L-2). v1's first run (CM4 surviving, fixed by the `c₂·c₁²` guards) and its re-run
are in `da64bc38`. The v2 run:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
CM1 clearP ignores the denominators: 3 #guard failures, 0 other errors -> caught
CM2 degB is 0: 4 #guard failures, 0 other errors -> caught
CM3 fracFrame reads only the constant coefficient: 4 #guard failures, 0 other errors -> caught
CM4 lowFam keeps only constant coefficients: 2 #guard failures, 0 other errors -> caught
CM5 cvar: the new indeterminate is an old one: 2 #guard failures, 1 other errors -> caught
CM6 ConstCoords frame is zero: 6 #guard failures, 4 other errors -> caught
CM7 nfToRat skips the coordinate check: 1 #guard failures, 0 other errors -> caught
CM8 fracFrame zero when the lower width is positive: 5 #guard failures, 1 other errors -> caught
summary: 8 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
CP1 rootOkC drops e ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
CP2 rootOkC uses ι on S·A's constant (B mapped twice): 0 #guard failures, 3 other errors -> caught (proofs on)
CP3 ConstSpan.frame_inj := True: 0 #guard failures, 17 other errors -> caught (proofs on)
CP4 ConstSpan.frame_lin := True: 0 #guard failures, 17 other errors -> caught (proofs on)
CP5 ToRatLawful.sound := True: 0 #guard failures, 6 other errors -> caught (proofs on)
CP6 evalQT_exists without independence: 0 #guard failures, 0 other errors -> survives (listed: goal (S7 evalQT_exists is a sorry'd goal in the draft): the false statement survives until M4 proves S7 (v2, review L-2: S7 is at M4, not M3); the needed-hypothesis direction is S8/S8b/S8c (evalQT_zero_none, evalQT_one_none, evalQT_square_none, proved), the permanent controls)
CP7 ToRatLawful.ratCast := True (v2, review M-2: the completeness law): 0 #guard failures, 10 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 1 listed survivors, 0 unexplained survivors []

real	3m4.652s
user	3m4.202s
sys	0m14.100s
exit 0
```

**CP7 is caught by meaning:** `qNone_not_lawful` (a sound reader answering `none` everywhere is not
lawful) and `toRatLawful_iff` break. CP6 (`evalQT_exists` without independence) stays listed: S7 is a
goal, so the false form survives until M4 proves S7; S8, S8b, S8c are the permanent controls.

### 9.10 Failure-site check (v2)

```
ok   row a `ℚ`-relation among constants invented or missed (frame not linear or not injective on the span): fracFrame_lin, fracFrame_inj, ConstSpan.ofConstCoords
ok   row a non-integer constant read as an integer (`intLimFrom`'s `some q` exit; soundness): toRatLawfulLvl, toRatLawful_frac, ToRatLawful, toRatLawful_iff
ok   row an integer constant not read (`intLimFrom`'s `none → .no` exit; completeness): qNone_not_lawful, toRatLawful_iff, ToRatLawful
ok   row an `NF P` element read as rational when it is not: nfToRat_lawful, nfToRat
ok   row the `ℚ` instance's log part changes: rootOkC_ofQ
ok   row a `ConstCoords`-only result applied to `ℚ(c)`: ofConstCoords_frame, ConstSpan.ofConstCoords
ok   row a `QT k` answer transferred to dependent constants: evalQT_zero_none, evalQT_one_none, evalQT_square_none, evalQT_exists
failure-site check passed (7 rows, draft Draft.lean)
exit 0
```

### 9.11 Items 12–14

Negative controls are non-vacuous (§9.8's flipped guard; the rank checks have their proportional
controls; every executable mutant is caught by a `#guard`; the proofs-on rows CP1–CP5 and CP7 break
S1, S4, S6, `toRatLawful_iff`, `qNone_not_lawful`). Item 13 (`ImplSound` per implementation) does not
apply (Q1 deferred). Item 14: S2's statement check (`Test/Adr39Statements.lean`, its negative-control
script, the `fullsuite.sh` and `ci.yml` lines) is added with M0, in one merge.

## 10. What the review should check

1. §2's residue table against the code: is anything `ℚ`-only missing (e.g. `QLog`'s `IsQLogForm` with
   `ℚ` coefficients — expected to stay `ℚ`: the structure theorems relate constants by `ℚ`-linear
   relations), and is `solveSel`'s "speed only" reading right?
2. D1's laws (span-local) suffice for Tc2/Tc3's `spanQ` and the structure theorems over `K₀` (Q3).
3. D2's construction: is `clearP`'s "polynomial or `0`" sound on the span, and are S2/S3 true as
   stated (degree bound, the family one level down)?
4. D4: is lawfulness enough for `intLimFrom`'s correctness over `K₀`?
5. D5/D6: conservativity at `ℚ` (S6 by `rfl`; the rest at M1), and Q4 (no factorizer over `K₀`).
6. The estimates and triggers against S1's actuals; Q1's scope.

## 11. The review of v1 (`da64bc38`) and its resolutions

Independent review: `notes/reviews/2026-11-17-adr39.md` (REPORT.md verbatim, provenance checked).
Recommendation: not ready as a whole; sign off D1–D5, S1–S8, S12 now (after L-1, M-2's CP7, M-4's
controls), and D6/S9–S11 by an amendment before M1. The lead split the work into Part 1 (this v2,
for sign-off now, after a short re-check) and Part 2 (before M1).

| finding | resolution |
|---|---|
| **H-1** §2's table misses the proofs' rational-constant assumptions | **Done (§2.1, §6.1–§6.2; scope decided §13):** the full survey (every site: `IsRegularTower`'s consumers, the rational-constant hypotheses, `linearIndependent_constants_of_rat`, the exp oracles' `ℚ` factorization, `reduceX`; for each: generalizes, speed-only, or outside S10), then M2 re-estimated; if the total grows well past 13,500, a proposal to scope S2 to log towers first. §2 notes the gap now |
| **H-2** D6, S9–S11 on prose | **Part 2 (§14):** D6 and S9–S11 (log towers) in Lean (Appendix C): the run's recursion, certificate, check, realization, meaning and component obligations concrete; S9a–S11 goals. For its own review |
| **M-1** QLog's ℚ coefficients over `K₀` on exp towers | **Part 2 (§14.4):** K1 is outside S10 under scope (b) (P10 consults no K1 lemma); exp towers over `K₀` (`x^c`) are S2b (`runXK_exp`) |
| **M-2** `intLimFrom`'s `.no` exit needs completeness; no control | **Done (v2):** §2's row and the failure-site table say so (two rows: soundness, completeness); `qNone_not_lawful` (a sound, incomplete reader is not lawful); **CP7** `ToRatLawful.ratCast := True` added and caught (§9.9). `ToRat`'s docstring: a proposed amendment, §12 |
| **M-3** D4 duplicates `Risch.Exp.OracleSpec.ToRatLawful`; S4 restates `lvlToRat_lawful` | **Done (v2):** D4 is a class wrapper with `toRatLawful_iff`; S4 is `lvlToRat_lawful` through it; **S5 proved** (the generic form of `lvlToRat_ratCast`/`lvlToRat_sound_aux`'s successor step), so S5 leaves the goal list |
| **M-4** S8 a weak control | **Done (v2):** `evalQT_one_none` (`c ↦ 1`) and `evalQT_square_none` (`(c₁, c₂) ↦ (t, t²)`) proved; S8's text says the three pin the hypothesis to dependence |
| **M-5** conservativity of D6 needs a factor-producer parameter; an `intLimFrom` path test with `c ∉ ℚ` | **Part 2 (§14.1, §14.5):** `FactorProducer` with `ofQ` today's path (v2, Part 2 review M-2: connected through `logStageK`, goal `logStageK_ofQ`, `RunParamsK.ofFP_ofQ`), `runXK_ofQ` and `checkTowerIntegralK_ofQ` proved; the `intLimFrom` test over `ℚ(c)(x)` reaches `c ∉ ℚ` (`no`, correct), with a stand-in `LI` until M2 |
| **M-6** estimates not supported until H-1; a trigger on H-1's sites | **Done:** the survey's re-estimate (§6.1) and trigger 7 (§6, the lead 2026-11-17) |
| **L-1** vacuous/weak tests | **Done (v2):** rank checks (`indep2`, a nonzero 2×2 minor) for F1 and F2's three pairs, each with a proportional control that fails it |
| **L-2** CP6's reason; S12's `Fact` | **Done (v2):** CP6's reason says M4; S12 keeps `Fact (Irreducible P.poly)`, explained (§5, §9.1): the statement's cast goes through `NF P`'s `Field` instance |
| **L-3** the per-row family convention | **Done (v2):** stated in §2 (the convention, why any other family is unsound, the `Fin` cast) |
| **L-4** `ConstSpan` an instance on every `Lvl n` | **Done (v2):** `QT` is a `def` with transported instances; `#synth ConstSpan (Lvl 2)` fails (`#guard_msgs`); `rootOkC_ofQ` (S6) still `rfl` (it does not involve `QT`) |

## 12. Recorded amendment: `ToRat`'s docstring (approved; applied with S2's first code merge)

**Approved by the lead (2026-11-17)**, first: "Approved: the ToRat docstring amendment (§12's
text), as a recorded amendment applied through gate_merge.sh (it edits a code file), with or before
S2's first code merge." Then, after the Part 1 re-check (`notes/reviews/2026-11-17-adr39v2.md`):
"The ToRat docstring amendment is approved once the re-check's M-1 is fixed: add the sentence that
the log part's totality, certificate-completeness and unknown lemmas use soundness
(lvlToRat_sound), and replace the consumer table by the grep that generates it (lvlToRat_ratCast,
lvlToRat_sound, lvlToRat_lawful, ToRatLawful, lvl_hsound, lvl_hsome) with its current output; apply
it through gate_merge.sh with S2's first code merge." M-1 is fixed below. It is applied to
`Risch/Run/ToRat.lean` (docstring only) on S2's build branch and merged through `gate_merge.sh`
with S2's first code merge.

`ToRat` (`Risch/Run/ToRat.lean`) is signed off (ADR 0005 "P10c status 5") with a docstring whose
reason is false today (review M-2). This ADR only proposes the correction; the code file is not
edited here.

**Current text** (`Risch/Run/ToRat.lean:14–19`, verbatim):

```
/-- A constant of `K` read as a rational, if it is one (unverified helper).

**Signed off as a new class (ADR 0005 "P10c status 5")** because no correctness of the reader is
assumed anywhere. In particular, `solveSel_eq` gives the same answer as `solveArr` for **any**
reader: a wrong `toRat?` changes only speed (a rejected witness falls back to `solveArr`). The
other uses check its output as well (`rootOkG`, `ratWitnessOk` in `reduceX`). -/
```

**Proposed text:**

```
/-- A constant of `K` read as a rational, if it is one (unverified helper).

**Signed off as a new class (ADR 0005 "P10c status 5").** The class itself assumes nothing about
the reader. Some uses need no correctness: `solveSel_eq` gives the same answer as `solveArr` for
**any** reader (a wrong `toRat?` changes only speed), and `rootOkG`, `ratWitnessOk` (in `reduceX`)
check its output. **Other uses do rely on a lawful reader (sound, and complete on rationals), and
their correctness lemmas assume it explicitly** (`Risch.Exp.OracleSpec.ToRatLawful`, or
`lvlToRat_sound`/`lvlToRat_ratCast` for the level reader): `intLimFrom`'s `none → .no` exit and the
exp oracles' `.no` exits use completeness, and the log part's totality, certificate-completeness and
`unknown` lemmas use soundness (`lvlToRat_sound`) (ADR 0039 §12). -/
```

**Consumers relying on the reader's laws** (re-check M-1: the table is replaced by the grep that
generates it). Command, run on `adr39-s2` after merging `origin/main` (`76728b31`; `Risch/` as on
`main`), and its output (80 lines, 32 files):

```
git grep -n -w -E "lvlToRat_ratCast|lvlToRat_sound|lvlToRat_lawful|ToRatLawful|lvl_hsound|lvl_hsome" -- Risch/
```

```
Risch/Exp/Spec/BaseDecided.lean:252:theorem stripG_ne_none (hL : ToRatLawful K) (tp : Poly K) (α : Frac K) : stripG tp α ≠ none := by
Risch/Exp/Spec/DerivExpSpec.lean:456:    fun x q h => lvlToRat_sound n x q h
Risch/Exp/Spec/ExpStepSpec.lean:1344:      (fun a q h => lvlToRat_sound n a q h) (fun R hR0 hmc => readMonic_isSome T hreg R hR0 hmc)
Risch/Exp/Spec/ExpStepSpec.lean:1346:  refine ⟨logs, roots, hp, xI_roots_ok (fun x q hx => lvlToRat_sound n x q hx) tp (ofL f) _ logs
Risch/Exp/Spec/ExpStepSpec.lean:1368:  obtain ⟨j, p, hj⟩ := xI_rem_laurent (fun x q hx => lvlToRat_sound n x q hx) (emb Cb n)
Risch/Exp/Spec/LogLevelDriverSpec.lean:462:    rw [hq, lvlToRat_ratCast] at h
Risch/Exp/Spec/LogLevelDriverSpec.lean:1454:theorem wn0_r0 (hL : OracleSpec.ToRatLawful K) (tp : Poly K) :
Risch/Exp/Spec/LogLevelDriverSpec.lean:1473:theorem wn0_fst (hL : OracleSpec.ToRatLawful K) (tp : Poly K) :
Risch/Exp/Spec/LogLevelDriverSpec.lean:1482:theorem wn0_check (hL : OracleSpec.ToRatLawful K) (η₀ : K)
Risch/Exp/Spec/LogLevelDriverSpec.lean:1522:  rw [wn0_fst (OracleSpec.lvlToRat_lawful n), polyDM_one, OracleSpec.ofP_zero', zero_div, sub_zero]
Risch/Exp/Spec/LogLevelDriverSpec.lean:1523:  exact wn0_check (OracleSpec.lvlToRat_lawful n) _ (hncL T' u hu hreg)
Risch/Exp/Spec/OracleAB.lean:20:theorem lvlToRat_lawful (n : ℕ) : ToRatLawful (Lvl n) := ⟨fun x q h => Run.lvlToRat_sound n x q h, fun q => Run.lvlToRat_ratCast n q⟩
Risch/Exp/Spec/OracleAB.lean:219:theorem intOfG_sound (hL : ToRatLawful K) {s : K} {M : ℤ} (h : intOfG s = some M) :
Risch/Exp/Spec/OracleAB.lean:233:theorem intOfG_int (hL : ToRatLawful K) (m : ℤ) : intOfG (m : K) = some m := by
Risch/Exp/Spec/OracleC.lean:530:lemma readMonic_of_rat (hL : ToRatLawful K) (R : Poly K) (Q : Polynomial ℚ)
Risch/Exp/Spec/OracleC.lean:670:theorem stripG_of_logDeriv (hL : ToRatLawful K) (tp : Poly K) {α z : Frac K} (hz : z ≠ 0)
Risch/Exp/Spec/OracleC.lean:767:theorem stripG_not (hL : ToRatLawful K) (tp : Poly K) {α : Frac K}
Risch/Exp/Spec/OracleD.lean:347:theorem GD.intOfG_intCast (hL : ToRatLawful K) (m : ℤ) : intOfG (m : K) = some m := by
Risch/Exp/Spec/OracleD.lean:354:theorem GD.candG_cases (hL : ToRatLawful K) (exact special : Bool) (tp : Poly K)
Risch/Exp/Spec/OracleD.lean:515:theorem candG_correct (hL : ToRatLawful K) (exact special : Bool) (tp : Poly K)
Risch/Exp/Spec/OracleDefs.lean:25:* `OracleAB.lean`: the rational reader (`lvlToRat_lawful`, `intOfG_sound`, `intOfG_int`) and the
Risch/Exp/Spec/OracleDefs.lean:40:def ToRatLawful (K : Type) [Field K] [CharZero K] [ToRat K] : Prop :=
Risch/Exp/Spec/OracleNo.lean:51:theorem ratLawful : ToRatLawful ℚ :=
Risch/Exp/Spec/OracleNo.lean:123:    · exact stripG_not (lvlToRat_lawful _) _ (Or.inr hs) hF
Risch/Exp/Spec/OracleNo.lean:124:    · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hF
Risch/Exp/Spec/OracleNo.lean:395:    have hc := candG_correct (lvlToRat_lawful _) false false (CompPoly.CPolynomial.C (T'.D u / u))
Risch/Exp/Spec/OracleNo.lean:427:        exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs') hβ
Risch/Exp/Spec/OracleNo.lean:460:    have hc := candG_correct (lvlToRat_lawful _) false true
Risch/Exp/Spec/OracleNo.lean:488:      · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hβ
Risch/Exp/Spec/RunU.lean:727:  obtain ⟨-, hroots⟩ := expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
Risch/Exp/Spec/RunU.lean:841:    expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
Risch/Exp/Spec/WeakNormTotal.lean:1069:lemma lvl_hsome {n : ℕ} (T' : Tower n) (hreg : IsRegularTower T') :
Risch/Exp/Spec/WeakNormTotal.lean:1075:  exact ⟨q, by rw [hq]; exact lvlToRat_ratCast n q⟩
Risch/Exp/Spec/WeakNormTotal.lean:1077:lemma lvl_hsound (n : ℕ) : ∀ (x : Lvl n) (q : ℚ), ToRat.toRat? x = some q → x = (q : Lvl n) :=
Risch/Exp/Spec/WeakNormTotal.lean:1078:  fun x q h => lvlToRat_sound n x q h
Risch/Exp/Spec/WeakNormTotal.lean:1097:    (lvl_hsome T' (IsRegularTower.of_snoc hreg)) (lvl_hsound n) (ofL f)
Risch/Exp/Spec/WeakNormTotal.lean:1111:    (lvl_hsome T' (IsRegularTower.of_snoc hreg)) (lvl_hsound n) (ofL f)
Risch/P11b/Spec/ExpLevel.lean:49:    (WN.lvl_hsome T' (IsRegularTower.of_snoc hreg)) (WN.lvl_hsound n) (ofL f)
Risch/P11b/Spec/LogDeriv3Spec.lean:51:      exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) ⟨z, hz, hα⟩
Risch/P11b/Spec/LogDeriv3Spec.lean:100:      exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) ⟨z, hz, hα⟩
Risch/P11b/Spec/LogDeriv3Total.lean:121:    have hs := stripG_ne_none (lvlToRat_lawful _) (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α)
Risch/P11b/Spec/LogDeriv3Total.lean:153:    have hs := stripG_ne_none (lvlToRat_lawful _)
Risch/P11b/Spec/OracleAll.lean:37:    · exact stripG_not (lvlToRat_lawful _) _ (Or.inr hs) hF
Risch/P11b/Spec/OracleAll.lean:38:    · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hF
Risch/P11b/Spec/OracleAll.lean:81:    have hc := candG_correct (lvlToRat_lawful _) false false (CompPoly.CPolynomial.C (T'.D u / u))
Risch/P11b/Spec/OracleAll.lean:113:        exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs') hβ
Risch/P11b/Spec/OracleAll.lean:145:    have hc := candG_correct (lvlToRat_lawful _) false true
Risch/P11b/Spec/OracleAll.lean:173:      · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hβ
Risch/P11b/Spec/PrimLevel.lean:39:    (WN.lvl_hsome T' (IsRegularTower.of_snoc hreg)) (WN.lvl_hsound n) (ofL f)
Risch/P11b/Spec/PrimLevel.lean:100:      rw [hqc]; exact lvlToRat_ratCast n q
Risch/P11b/Spec/RunWAll.lean:562:  have hlogs := logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ (ofL f) hs
Risch/P11b/Spec/RunWExp.lean:156:    expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
Risch/QLog/Headline.lean:111:    have hr0 := logStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ f hf hs
Risch/QLog/Headline.lean:143:    have hr0 := expLogStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ (ofL f) hf hs
Risch/QLog/Headline.lean:170:      have hr0 := logStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ (ofL f) hf hs
Risch/QLog/Headline.lean:188:      have hr0 := expLogStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ (ofL f) hf hs
Risch/QLog/Residue.lean:316:theorem restQ_readMonic_nil (hL : OracleSpec.ToRatLawful K) (R : Poly K) (Rm : Poly ℚ)
Risch/QLog/Residue.lean:428:theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
Risch/QLog/Residue.lean:456:theorem expLogStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
Risch/Run/DynGcdTotal.lean:250:  dynGcd_ne_fail_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) R hR h1 a B d hd hd1 ha hB
Risch/Run/IntCheck.lean:13:`logPartB_logs_ne_zero` (with the sound reader `lvlToRat_sound`), the root sums pass by
Risch/Run/IntCheck.lean:292:    have hlogs := logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ f hs
Risch/Run/IntCheck.lean:311:the `int` path is exact; the nonzero conditions come from coprimality and `lvlToRat_sound`. -/
Risch/Run/LimIntXSpec.lean:117:    rw [hq, lvlToRat_ratCast]
Risch/Run/LimIntXSpec.lean:133:    exact (lvlToRat_sound n _ _ (hread i (liCol j))).symm
Risch/Run/LogPartSpec.lean:312:  logPartB_isSome_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h)
Risch/Run/LogStageTotal.lean:43:    have hok := logPartB_roots_ok (fun x q hx => lvlToRat_sound n x q hx) (T.D u / u) f Rs logs
Risch/Run/RemPolySpec.lean:421:  exact logRem_mem_range_gen (fun x q hx => lvlToRat_sound n x q hx) (emb C n)
Risch/Run/RootSumIsSome.lean:156:  rootSumsB_isSome_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) η₀ a B d hd hd1 ha hB R hR h1
Risch/Run/SideSpec.lean:16:ratio a `T.D` constant, regularity makes it rational, `lvlToRat_ratCast` reads it. -/
Risch/Run/SideSpec.lean:36:    rw [lvlToRat_ratCast]
Risch/Run/ToRatSpec.lean:6:`lvlToRat` is complete on rationals (`lvlToRat_ratCast`) and sound (`lvlToRat_sound`), at every
Risch/Run/ToRatSpec.lean:58:theorem lvlToRat_ratCast : (n : ℕ) → (q : ℚ) → lvlToRat n (q : Lvl n) = some q
Risch/Run/ToRatSpec.lean:74:    exact lvlToRat_ratCast n q
Risch/Run/ToRatSpec.lean:103:theorem lvlToRat_sound (n : ℕ) (a : Lvl n) (q : ℚ) (h : lvlToRat n a = some q) :
Risch/Run/UnitTestTotal.lean:41:    rw [lvlToRat_ratCast]
Risch/Run/UnitTestTotal.lean:178:  unitTest_ne_fail_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) R hR h1 c hc
Risch/Run/UnknownLocal.lean:282:  obtain ⟨-, hroots⟩ := expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ _ _ hs'
Risch/Spec/Tower/P11bFields.lean:711:  have hs := stripG_ne_none (OracleSpec.lvlToRat_lawful _) (CompPoly.CPolynomial.C (T.D u / u)) (ofL α)
Risch/Spec/Tower/P11bFields.lean:742:  have hs := stripG_ne_none (OracleSpec.lvlToRat_lawful _)
```

Each assumes the law explicitly (a hypothesis or the level reader's lemma), so nothing is unsound;
only the docstring's reason is wrong. Applying it is a docstring-only edit to a signed-off file
(approved above), through `gate_merge.sh` with S2's first code merge.

## 13. Part 1 sign-off and the scope decision (the lead, 2026-11-17)

> 1. Part 1 re-check: copy ~/scratch/review-adr39v2/REPORT.md verbatim into notes/reviews/ with the
> provenance check. Record D1–D5, S1–S8 and S12 as signed off by the lead, and merge Part 1
> (docs-only, under the lock). The ToRat docstring amendment is approved once the re-check's M-1 is
> fixed: add the sentence that the log part's totality, certificate-completeness and unknown lemmas
> use soundness (lvlToRat_sound), and replace the consumer table by the grep that generates it
> (lvlToRat_ratCast, lvlToRat_sound, lvlToRat_lawful, ToRatLawful, lvl_hsound, lvl_hsome) with its
> current output; apply it through gate_merge.sh with S2's first code merge. At M0: QNone and its
> lemmas in Test/, not Risch/; note the #guard_msgs text's toolchain sensitivity; recompile against
> the merge base.
>
> 2. Scope decision: (b), log towers first, generalized in place. Amend trigger 4: in-place
> generalization of code that is not signed off is allowed when the ℚ instance is rfl-equal to
> today's; any signed-off body still may not be edited. Add M-6's trigger (stop if replacing a
> rational-constant hypothesis forces re-proving more than 150 lines of one stage); the total
> trigger stays 13,500. Record the deferred part as a named next stage, S2b (exp towers over K₀:
> P11a/P11b, the exp-oracle integrality lemma, B1, K1 over K₀, reaching N4's 26 trig entries).
>
> Then write Part 2's Lean amendment (D6/S9–S11 restricted to log towers; M-1; M-5's factor
> producer as a parameter, with the ℚ instance today's path; the intLimFrom path test reaching
> c ∉ ℚ), run the full checklist, and stop for its review.

**Part 1 signed off:** D1–D5, S1–S8 and S12 as in draft v2 (Appendix A; open goals S2, S3, S7, S12
proved at their milestones). The re-check's L-1 (`QNone` and its lemmas move to `Test/` at M0), L-2
(the `#guard_msgs` text is toolchain-sensitive: noted in the statement check at M0) and L-3
(recompile against the merge base at M0) are M0 obligations; M-1 is fixed in §12.

**Scope: (b), log towers first, generalized in place** (§6.2). S10 and S11 are restricted to log
towers; M2 is P10's `runX` over `TowerK K₀` with the `ConstSpan` tower check and realizations over
`K₀`; M5's corpus is P10's 57 log-tower entries plus examples over `NF`, `QF`, `BQ`, `QT k`.
Triggers: 4 amended, 7 added (M-6), total 13,500 (§6).

**S2b, the next stage (named, not yet scoped):** exp towers over `K₀`: P11a and P11b over `K₀`, the
exp oracles' integrality lemma (a non-rational coefficient of the monic resultant gives a
non-integer root), B1, K1 (`IsQLogForm`) over `K₀`, and the exp/mixed dispatch; it reaches N4's 26
trig entries (`e^{ix}` towers), which (b) does not. It also owns **`intLimFrom`'s own path**
(the lead, 2026-11-17, at Part 2's open question 1): `intLimFrom` sits on P11b's path
(`paramPrimX0`), not P10's, so its run over `K₀` is S2b's; Part 2's generic test (§14.5) is kept as
evidence until then.

## 14. Part 2: D6 and S9–S11 (log towers), v3.2, signed off (the lead, 2026-11-18)

**Status (v3, 2026-11-18):** draft v3, **not signed off**. v2 (`1e95d1e4`) was re-reviewed
(`notes/reviews/2026-11-18-adr39p2v2.md`: H-1 (S11 false: a degenerate `F5Model`), L-1–L-3; v1's
findings resolved; D6 and S9a–S10c ready); v3 applies the lead's resolutions (§14.10) and re-runs
the checklist; it stops for a targeted check of S11 and the `Total` changes only. The lead: "D6 and
S9a–S10c will be signed off with that check."
**v3.1 (2026-11-18):** adds the goal `exists_F5Model` (M4; S11's non-vacuity), cited in the new
failure-site row "no `F5Model` exists", at the lead's request (§14.10); checklist re-run (§14.7).
**v3.2, signed off (the lead, 2026-11-18):** the targeted check (`notes/reviews/2026-11-18-adr39p2v3.md`;
no High or Medium; S11, `exists_F5Model` and `Total` ready) recommended sign-off; v3.2 applies its
lows (§14.11): the bridge `F5Model.ofRealizationK` is the goal and `exists_F5Model` is proved from
it. **Part 2 (D6, S9–S11) is signed off; with Part 1, ADR 0039 (D1–D6, S1–S12) is signed off.**
**v2's status (2026-11-17):** draft v2, **not signed off**. v1 (`bd42388f`) was reviewed
(`notes/reviews/2026-11-17-adr39p2.md`: H-1, H-2, M-1–M-4, L-1–L-3); v2 applies the lead's
resolutions (§14.9) and re-runs the checklist (§14.6–14.7); it stops for a targeted re-review.
v1's status: for its own review (the lead, 2026-11-17: "write Part 2's
Lean amendment (D6/S9–S11 restricted to log towers; M-1; M-5's factor producer as a parameter, with
the ℚ instance today's path; the intLimFrom path test reaching c ∉ ℚ), run the full checklist, and
stop for its review"). Draft Lean: `~/scratch/adr39/Part2.lean` (Appendix C), appended to Part 1's
`Draft.lean` (signed off, unchanged); tests `Part2Tests.lean` (Appendix D). Compiled together as
`full2.lean` (`mkfull2.py`); the mutation spec's draft is `D2.lean` (Draft + Part 2), tests
`Tests.lean` + `Part2Tests.lean`. Mutation spec: `~/scratch/adr39/mutants2.json`, also
`notes/decisions/0039-mutants2.json`. Base: `~/scratch/wt-s1build`'s build (its `Risch/` is
`main`'s at `e9193a74` plus S1's later milestones, all on `main`; nothing Part 2 imports changed).

### 14.1 Design (review H-2, M-5)

The run over `K₀` is **P10's `runX` recursion re-typed over `TowerK K₀ n`, written concretely**
(`runXK`), with its two per-level components as **parameters** (`RunParamsK`):
- the **log stage** at `T.snoc (log u)` and at the base (Hermite, the residue exit, the log part,
  the IPP entry: `logStage` today). Its body over `K₀` is **M1's**; it takes the **factor
  producer** (`FactorProducer`, M-5);
- the **limited integration** on a level (`limitedIntegrateX` today; M2 re-types `paramAns`,
  `pipeline`, `reduceX` in place);
- and `rischK₀` takes the tower check (`checkTowerK` over `ConstSpan`, M2b, Q3) as a parameter.

**v2 (H-1): a stage's `ok` is checked by the run, not trusted.** `LogResC.ok` carries `(v₀, logs,
roots)` and no remainder. The run recomputes the remainder `f − Dv₀ − Σ ι(cᵢ)·Duᵢ/uᵢ − Σ
contributions` (`remK`), checks every root sum (`rootOkC`) and that the remainder is a polynomial
in `t` (`ippEntryX`), as `logStageTailH` does today (`checkOkK`), and hands IPP that `p`. A failed
check is an internal error, never a `no`. So `f = Dv₀ + Σ … + p` holds by construction and `f` is
elementary iff `p` is, whatever the stage answers: no `stage_ok` obligation. The base level checks
its stage's `ok` the same way (`baseRunK`). Review P1 is no longer expressible (§14.9).

**The `ℚ` instance of every parameter is today's code** (`RunParamsK.ofQ`: `logStage` with the factor
source `[rest]`, `limitedIntegrateX`), and **`runXK_ofQ` proves the recursion conservative**:
`runXK RunParamsK.ofQ T f = (runX T f).toC` on every `ℚ`-tower (by induction; `stepRunK_ofQ` per
level, `baseRunK_ofQ` at the base). v2: today's `ok` always passes the run's check with today's
remainder (`logStage_ok_cond`, `checkOkK_ofQ`), so the check costs no conservativity. With
`checkTowerIntegralK_ofQ` (the `K₀` check at `ℚ` is `checkTowerIntegral`, proved), the remaining
conservativity work for S10c is `risch`'s log-tower dispatch (`runUW`'s `isLogB` branch,
`rischB`), and M1's goal `logStageK_ofQ` (v2, M-2: the stage with `FactorProducer.ofQ` is
`logStage`; `RunParamsK.ofFP_ofQ` then gives `ofFP (ofQ …) limitedIntegrateX = RunParamsK.ofQ`).

**Why parameters, not the bodies:** the log stage over `K₀` is M1's redesign (`RootSumC`, power sums
over `K₀`, dynamic evaluation over `K₀[z]/(R)`), and `LI` over `K₀` is M2's re-typing; writing them
here would be the build. What is fixed now, in Lean, is everything the statements depend on: the
recursion, the answer and certificate types, the check, the realization, the meaning, the
component obligations (`RunParamsK.Sound`, `.Total`) and S9–S11's statements.

### 14.2 Definitions (D6, for sign-off)

| # | names | content |
|---|---|---|
| D6a | `psNextK`, `psListK`, `esymmK`, `powerSumsK`, `contribK`, `RootSumC.map` | power sums and a root sum's contribution over `K₀` (`psList`/`contribG` are `ℚ`-only: a residue site §2's table lacked; M1) |
| D6b | `TowerIntegralCertK`, `checkTowerIntegralK`, `TowerIntegralCert.toK` | the certificate over `K₀` (logs `(cᵢ, uᵢ)` with `cᵢ ∈ K₀`, `RootSumC` root sums) and its computable check (`rootOkC` with `ι := LvlK.cst n`) |
| D6c | `ToConst`, `ToConstLawful`, `fracToConst`, `lvlToConst`, `lvlToConstInst`, `readMonicK`, **`FactorProducer`**, `FactorProducer.ofQ`, `FactorProducer.dyn`, **`logStageK`** (signature; body M1), `selfConst`, `FactorProducer.dyn0` (v3) | the `K₀`-constant reader (`ToRat` is its `ℚ` instance), lawful along `ι`; v2 (M-2): `dyn`'s reader on levels (`lvlToConst`, `lvlToRat` with `ℚ ↦ K₀`; law `lvlToConst_lawful`, goal M1); **M-5: the factor producer** (read — on `R` and inside dynamic evaluation —, squarefree part, proposed roots, proposed factors **of `rest`**; all unverified, checked downstream), **its `ℚ` instance today's path** (`readMonic`, `sqfreeQ`, `fastRationalRoots`, `[rest]`), over `K₀` **dynamic evaluation only** (Q4); v2 (M-2): **M1's stage signature** `logStageK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : LogResC K₀ K` (`ι` embeds the constants; the body is M1's, `sorry` here); v3 (re-review L-1): the base stage's producer `dyn0` (`dyn` reading `K₀` by `selfConst := ⟨some⟩`, not an instance: it would overlap `ToRat ℚ`'s at `ℚ`) |
| D6d | `RunResC`, `LogResC`, `RunResG.toC`, `LogRes.toC`, **`remK`**, **`checkOkK`**, `stepRunK`, `baseRunK`, `polyIntK`, `RunParamsK`, **`runXK`**, `RunParamsK.ofQ`, **`RunParamsK.ofFP`** | the run's answers over `K₀` (v2: `LogResC.ok` without a remainder), v2 (H-1): the remainder and the run's check of a stage's `ok`, the level step and the base (both checking the stage), the parameters, the run on `TowerK K₀ n` (log steps; exp steps `.notYetImplemented`, S2b), today's parameters, and v2 (M-2) the parameters built from a factor producer per level through `logStageK` |
| D6e | `RealizationK`, `Realization.toK`, `RischResultK`, `RischResultK.Holds`, **`rischK₀`**, `RischResult.toK` | a realization of a `K₀`-tower (`Realization` with the constant map extending `κ : K₀ →+* C`), every `ℚ`-realization one; the answer and its meaning (`invalidTower` means `¬ IsRegularTowerK`); `rischK₀` = tower check, `runXK`, the certificate checked |
| — | `RunParamsK.Sound`, `RunParamsK.Total` | the component obligations M1/M2 discharge (concrete propositions). `Sound` (v2, H-2: every field over **all** `C L : Type u`): a stage's and `LI`'s `.no` true in every realization over `K₀` on regular log towers, the tower check's answers correct; no `ok` obligation (H-1). `Total` (v2, M-1: per component): `stage_ok` (never `err`; `ok` passes `checkOkK`; logs nonzero), `stage0_ok` (never `no`/`err`), `LI_ne_fail`, **`LI_sol_ok`** (v3, re-review L-2, replacing v2's `ipp_fuel`: each `sol b c` of `LI` on a polynomial's leading coefficient passes `ippCheckX`), `check_ne_failed` |
| — | `TowerRelation.toK`, `TowerCheck.toK`, `checkQ` | v2 (L-1): today's relation and tower check over `K₀ = ℚ` |
| — | **`F5Model`** | v2 (M-3): F5's structure: algebraically independent `γ`, images `gen` of the tower's generators, and the tower's equations under `cᵢ ↦ γᵢ` (for any ring map with `cᵢ ↦ γᵢ`, generators to `gen`), constants `C`, `L` generated over `C`; **v3 (re-review H-1): `gen_indep : AlgebraicIndependent C gen`**, so the substitution exists (S7 and the universal property of the purely transcendental levels) and `eqns` is not vacuous |

### 14.3 Statements

| # | name | status | content |
|---|---|---|---|
| — | `psListK_ofQ`, `powerSumsK_ofQ`, `contribK_ofQ`, `RootSumC.ofQ_map` | **proved** | conservativity of D6a at `ℚ` |
| — | `checkTowerIntegralK_ofQ` | **proved** | the `K₀` check at `ℚ` is `checkTowerIntegral` (trigger 3) |
| — | `toConstLawful_ofQ`, `readMonicK_ofQ`, `lvlToConst_ofQ` | **proved** | the reader's laws at `ℚ` are D4's; `dyn`'s level reader at `ℚ` is `lvlToRat` (v2). (v1's `FactorProducer.ofQ_eq`, about its own definition, is removed: review M-2) |
| — | `lvlToConst_lawful` | **proved (M1)** | v2 (M-2): `dyn`'s reader is sound and complete along `LvlK.cst n` |
| — | `checkOkK_ofQ`, `stepRunK_ofQ`, `baseRunK_ofQ`, `polyIntK_ofQ`, **`runXK_ofQ`** | **proved** | the recursion with today's parameters is `runX`; v2: the run's check of today's `ok` is `logStageTailH`'s, and today's `ok` passes it |
| — | `logStageK_ofQ` | **proved (M1)** | v2 (M-2): the stage with `FactorProducer.ofQ` is `logStage` (remainder dropped) |
| — | `RunParamsK.ofFP_ofQ` | **proved** from `logStageK_ofQ` | v2 (M-2): `RunParamsK.ofQ` is `ofFP` with today's producer |
| — | `logStageK_dyn_ok` | **proved (M1, §15)** | v2 (L-2): `dyn`'s stage never errs and its `ok` passes the run's check, given the reader law (the reader's consumer); v3 (re-review L-1): in `Total.stage_ok`'s exact shape, **with the nonzero-logs conjunct** |
| — | `logStageK0_dyn_ok` | **proved (M1, §15)** | v3 (re-review L-1): the base counterpart: `dyn0`'s base stage never answers `no` or errs, its `ok` passes the check, logs nonzero (`Total.stage0_ok`'s shape) |
| — | `selfConst_lawful` | **proved** | v3: `selfConst` is lawful along `id` |
| — | `RunParamsK.ofFP_dyn_total` | **proved** from `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `lvlToConst_lawful` | v3 (re-review L-1): `dyn`'s stages discharge `Total`'s stage fields **exactly** (the structure is built from the goals): replacing a total parameter set's stages by `ofFP` with `dyn0`/`dyn` keeps it total |
| — | `exists_realizationK` | **proved (M1, §15; moved from M2, option (a))** | v2 (M-4): every regular tower over `K₀` has a realization over any algebraically closed `C` of characteristic 0 with `κ : K₀ →+* C`, with that `κ` |
| — | `exists_realizationK_QT` | **proved** from S7, `exists_realizationK` | v2 (M-4): over `QT k`, given `k + 1` algebraically independent elements of `C` |
| — | `polyIntK_deriv` | **proved (M2, §16)** | v2 (M-1): the base's polynomial part is integrated (`D(∫p) = p`) |
| — | `ippLoop_ne_err_chk`, `RunParamsK.Total.ippLoop_ne_err` | **proved** | v3 (re-review L-2): the fixed IPP loop with fuel `deg p + 1` never errs for an `LI` that never fails and whose `sol` answers pass `ippCheckX` (`ippLoop_ne_err_of`'s argument, `ippNextX_natDegree_lt`); from `Total`'s `LI_ne_fail` and `LI_sol_ok` |
| — | `RunParamsK.Total.run_int_or_no_of` | **proved (M2, §16)** | v3 (re-review L-2): the run's totality from `Total` and the loop's never-err (hypothesis `hipp`) |
| — | `RunParamsK.Total.run_int_or_no` | **proved** from `run_int_or_no_of` and `Total.ippLoop_ne_err` (v3) | v2 (M-1): the run's totality is a consequence of `Total`'s components (v2: a goal) |
| — | `RunParamsK.ofQ_sound`, `RunParamsK.ofQ_total` | **proved (M2, §16)** | v2 (M-1): non-vacuity of `Sound` and `Total` at `ℚ` (with `checkQ`) |
| — | `runXK_exp` | **proved** | an exp step is S2b's (M-1) |
| — | `Realization.toK`, `realizationK_nonempty_ofQ` | **proved** | every `ℚ`-realization is one over `K₀ = ℚ`; non-vacuity (item 10) |
| — | `RischResult.toK_holds` | **proved** | at `ℚ` an answer over `K₀` means in `ρ.toK` what today's means in `ρ` (v2, L-1: `invalidTower` included, `isRegularTowerK_rat_iff`) |
| S9a | `integralK_holds` | **proved (M1)** | a checked `K₀` certificate is an elementary integral in every realization over `K₀` |
| S10a | `rischK₀_sound` | **proved (M2, §16)** | log towers: every answer of `rischK₀ P check` holds in every realization over `K₀`, given `P.Sound check` (v2: `Sound` over all `(C, L)`) |
| S10b | `rischK₀_total_log` | **proved** from `run_int_or_no` (v2) | log towers: never `unknown`, given `P.Total check` and the check's `regular` correct |
| S10c | `rischK₀_ofQ` | **proved (M2, §16)** | log towers at `ℚ`: `(risch T f).toK = rischK₀ RunParamsK.ofQ checkQ T f`, verdict **and certificate** (v2, L-1: irregular towers included; no `Option`) |
| S11 | `notElem_transfer_indep` | goal (M4) | v2 (M-3): **F5's transfer**, log towers: over `QT k`, given an `F5Model` (independent `γ`, the tower's equations under `cᵢ ↦ γᵢ`), the substitution `σ` exists and `σ f` has no elementary integral when `rischK₀` answers `notElementary`. **v3 (re-review H-1):** `F5Model` has `gen_indep`; proof: S7 gives `κ : QT k →+* C` (`cᵢ ↦ γᵢ`); `gen` independent over `C` extends it through the purely transcendental levels to `σ` (universal property); `eqns` makes `σ` a `RealizationK`; S10a |
| — | `F5Model.ofRealizationK` | goal (M4) | **v3.2 (targeted check L-1): F5's bridge.** A realization `ρ` over `QT k` of a regular log tower with `ρ.κ (cvar k i) = γ i` and `γ` independent over `ℚ` gives an `F5Model` with `gen = ρ ∘ gens`; so S11 applies to every realization over independent constants (F5 as ADR 0026 states it). Sketch: `gen_indep` (the substantive step, to be named `RealizationK.gens_indep` at M4: regularity, then the descent from `C` to `QT k`); `eqns` since a ring map out of `LvlK (QT k) n` is fixed by the `cᵢ` and the generators; `const`, `constants` from `ρ`; `top` from `ρ.gen` |
| — | `exists_F5Model` | **proved** from S7, `exists_realizationK` and `F5Model.ofRealizationK` (v3.2; v3.1's goal) | **v3.1 (the lead, 2026-11-18): S11's non-vacuity.** For every regular log tower over `QT k` and every algebraically closed `C` of characteristic `0` with `k + 1` algebraically independent `γ` (the hypotheses of `exists_realizationK_QT`), an `F5Model k T C L γ` exists over some `L`. `hreg` is necessary; `hT` is used only through the bridge (targeted check L-3) |

**Sorry'd declarations (Part 2, v3):** the goals `lvlToConst_lawful`, `logStageK_ofQ`,
`logStageK_dyn_ok`, `logStageK0_dyn_ok` (v3), `exists_realizationK`, S9a, S10a, `polyIntK_deriv`,
`run_int_or_no_of` (v3; v2's goal `run_int_or_no` is now proved from it), `ofQ_sound`, `ofQ_total`,
S10c, S11, `F5Model.ofRealizationK` (v3.2; v3.1's goal `exists_F5Model` is now proved from it),
and the body of `logStageK` (M1's; a signature only): 15. Proved from goals (`sorryAx`
through them only): `ofFP_ofQ`, `exists_realizationK_QT`, `run_int_or_no` (v3), S10b,
`ofFP_dyn_total` (v3), `exists_F5Model` (v3.2) (§14.7).
(Part 1's goals S2, S3, S7, S12 are unchanged.)

### 14.4 M-1: K1 (`IsQLogForm`) is outside S10 under scope (b)

`runX` (P10) asks no `PLDQ` question and consults no K1 lemma: K1 serves B1's decidedness on exp
levels (P11b, `runUW`'s non-log branches), which is S2b. `RunParamsK.stage`, `LI` and S9–S11's
hypotheses have no `IsQLogForm` argument. Over `K₀` on exp towers, `x^c = exp(c·log x)`
(`Db = c·x′/x`, `c ∉ ℚ`) is not a ℚ-log form, so S2b needs `IsQLogForm` with `K₀` coefficients (a
later amendment); under (b) every exp step is `runXK`'s `.notYetImplemented` branch (`runXK_exp`,
and a `QT 0` exp tower `e^{c·x}` in D's tests).

### 14.5 The `intLimFrom` path test reaching `c ∉ ℚ` (review M-5)

**Fact from the code:** `intLimFrom` (`Risch/P11b/Exec.lean:356`) is on P11b's path
(`paramPrimX0`'s degree bound), **not** on `runX`'s: P10's limited integration is
`limitedIntegrateX` (`paramAns`, `pipeline`, `solveSel`, `reduceX`), which has no integer test. So
under scope (b) `intLimFrom` itself is S2b's; the test exercises it now, generically over a `K₀`
level, as the review asked.

Over `K = ℚ(c)(x)` (`LvlK (QT 0) 0`, `Dx = 1`, `Dc = 0`), `η₀ = 1/x`. **Stand-in** (checklist item 6):
the level's limited integration over `K₀` is M2's, so `liStd` answers `(0, α/η₀)` only when `α/η₀`
is a constant: a checked, correct answer (guard: `α = D0 + s·η₀`, `Ds = 0`). It is replaced by the
re-typed `limitedIntegrateX` at M2, and the test re-run (S2b for `intLimFrom`'s own path).

| input | reader | `intLimFrom` | correct? |
|---|---|---|---|
| `α = c/x` | `toRat? c = none` (`c ∉ ℚ`; guard) | **`no`** (the `none → .no` exit, completeness, M-2) | yes: `c ∉ ℤ` |
| `α = 3/x` (honest control) | `some 3` | `yes 3` | yes |
| `α = (1/2)/x` | `some (1/2)` | `no` (`den ≠ 1`) | yes |
| `α = x` (not of the form) | — | `none` (the stand-in has no answer) | yes (no claim) |

### 14.6 Checklist (Part 2)

**Rule 9c table (D6 rows).**

| stage / checker | input | witness or problem data |
|---|---|---|
| `runXK P T f` | `T`, `f` | problem data; every sub-problem computed by the recursion from `f` (v2, H-1: the remainder `p` recomputed from `f` and the stage's witnesses by `checkOkK`, not taken from the stage; `LI`'s leading coefficients; `down`'s `a₀`), as `runX` |
| `checkOkK ι η₀ f v₀ logs roots` | `v₀`, `logs`, `roots` | witnesses (the stage's), checked: root sums by `rootOkC`, the remainder computed from `f` and checked to be a polynomial |
| `checkTowerIntegralK T f c` | `c = ⟨v, logs, roots⟩` | witnesses, checked (no gcd: as S14′) |
| `FactorProducer` | proposed roots, factors | witnesses (unverified; a root yields a log term only through the certificate check; factors pass the witness check or become `[rest]`) |
| `RunParamsK` | stage, `LI`, check | procedures, not inputs; their outputs are answers checked downstream or obligations (`Sound`, `Total`) |

**Degenerate settings** (machine-checked in Appendix D unless stated): `f = 0` (`runXK = runX`); a
zero log coefficient, a zero log argument (also with the equation holding: `⟨0, [(c, x), (c, 0)]⟩`),
a wrong `v`, a rational coefficient for a non-rational residue (`1` for `c`) — all rejected by the
`K₀` check; `∫ c = c·x` accepted, `x` rejected; an exp step (`nyi`); characteristic `p` and the zero
derivation are excluded by `CharZero K₀` and `Dx = 1` (D6d's base); `η₀ = 1/x` with `α` not of the
form (no answer). **v2 (H-1), degenerate stage witnesses:** an empty `ok` (`ok 0 [] []`, review P1's
closest form) on `D(x)`, `D(x·log x)`, `log x/(x+1)` and `1/log x` (the last: the recomputed
remainder `1/t` is not a polynomial, an internal error, never `no`); a root sum with `R = 0`
(fails `rootOkC`: internal error); forged logs `(1, x), (−1, x)` (harmless: a checked `integral`).
**v3 (re-review L-1, L-3), forged stage logs and `v₀`** (the reviewer's, at `ℚ(x)(log x)`, on 7
elementary and 3 non-elementary integrands): a zero log coefficient `(0, t)` and a zero log argument
`(1, 0)` pass `checkOkK`, the run answers `int`, the certificate check rejects it (`unknown` on every
elementary integrand, never `integral` on a non-elementary one): why `Total.stage_ok` requires
nonzero logs; `v₀ = 1/t`: an internal error on every input, never `no`. **v3 (re-review H-1), a
degenerate model:** the reviewer's `degen` (`gen := 0`, `L = C0`) satisfies every v2 field of
`F5Model` (`degen_v2_fields`, proved) and fails `gen_indep` (`degen_not_gen_indep`); no `F5Model`
with `L = C0` exists (`F5Model_C0_empty`, proved). **v2 (M-2), the reader:** `c` read at levels 0 and 1, `x`, `t`, `c·x` not read, `(c·x)/x` read after
normalization.

**Honest-input controls:** `∫ c/x = c·log x` and `∫ c = c·x` accepted over `ℚ(c)`; `α = 3/x` gives
`yes 3`; at `ℚ`, `runXK` equals `runX` on `1/x`, `x`, `1/(x²+1)` (a root sum), `log x`, `1/log x`
(`no`), `1/(x·log x)`, `log x/(x+1)` (IPP's `no`). v2: with today's parameters `rischK₀` answers
`integral` on `D(x)` and `D(x·log x)` and `notElementary` on `log x/(x+1)`; `ℚ(x)(log x)` is
`regular` under `checkQ`.

**No unstated signatures:** every D6 definition and S9–S11 statement is in Appendix C (review H-2).

**Path coverage:** at `ℚ` the whole log-tower run flows through `runXK` (`runXK_ofQ`, and the guards on
`ℚ(x)` and `ℚ(x)(log x)`, including a root sum and both `no` exits: the stage's and IPP's). Over
`K₀ = ℚ(c)` the certificate check and `intLimFrom` run end to end; **the run over `K₀` cannot run
yet**: its stage is M1's and its `LI` is M2's (a gap recorded, as Part 1's §9.4 did; M1's and M2's
path tests close it).

**Stand-ins:** `liStd` (§14.5), until M2.

**Non-vacuity (item 10):** S10 quantifies over realizations over `K₀`; `realizationK_nonempty_ofQ`
(proved) gives one for every regular `ℚ`-tower; v2 (M-4): `exists_realizationK` (goal, M2) for every
`K₀` with an embedding `κ : K₀ →+* C`, and `exists_realizationK_QT` (proved from it and S7) for `QT k`
given `k + 1` algebraically independent elements of `C` (none over `ℚ̄`: S10 over `QT k` is then
vacuous, correctly). v2 (M-1): the obligations themselves are satisfiable at `ℚ`: `ofQ_sound`,
`ofQ_total` (goals, M2); and `Sound` is not satisfied by everything: review P2 fails it
(`not_sound_P2`, proved). v3 (re-review H-1): the negative side of `F5Model` is machine-checked
(`degen_not_gen_indep`, `F5Model_C0_empty`). **v3.1 (the lead, 2026-11-18): `F5Model`'s positive
non-vacuity is part of this sign-off,** `exists_F5Model`: over every algebraically closed `C` of
characteristic `0` with `k + 1` algebraically independent `γ`, every regular log tower over `QT k`
has an `F5Model` (the same `(C, γ)` as `exists_realizationK_QT`; none over `ℚ̄`, where S11 is
vacuous, correctly). **v3.2 (targeted check L-2):** the model's base is the algebraically closed
`C` itself (`F5Model.constants`: the constants of `L` are exactly `C`), not `ℚ(γ)`: S7 gives
`κ : QT k →+* C` with `cᵢ ↦ γᵢ`, `exists_realizationK` a realization `ρ` over `C` and `κ`, and the
bridge `F5Model.ofRealizationK` (goal, M4) the model with `gen = ρ ∘ gens`; `exists_F5Model` is
proved from these three. It is cited in the failure-site row "no `F5Model` exists".

**Routing (item 11):** no routing change.

**Items 12–14:** negative controls are non-vacuous (two flipped guards fail: §14.7; v2: two more;
v3: two more, §14.7); `ImplSound` is
not in scope (Q1); the statement check for D6/S9–S11 joins `Test/Adr39Statements.lean` at M0/M1.

**Failure sites** (section "14.6 Checklist (Part 2)").

| failure site | consequence | excluded by |
|---|---|---|
| a `K₀` certificate accepted with a zero coefficient or log argument | a wrong log term | `checkTowerIntegralK`, `integralK_holds` |
| the `K₀` check at `ℚ` differs from today's | `ℚ` instance not conservative (trigger 3) | `checkTowerIntegralK_ofQ`, `rootOkC_ofQ`, `contribK_ofQ` |
| the recursion at `ℚ` differs from `runX` | `ℚ` instance not conservative (trigger 3) | `runXK_ofQ`, `stepRunK_ofQ`, `baseRunK_ofQ`, `checkOkK_ofQ` |
| a stage's `ok` hands IPP a forged remainder or root sum (review H-1, P1) | a false `no` | `checkOkK`, `remK`, `rischK₀_sound` |
| a component obligation vacuous below the top realization (review H-2, P2) | a false `no` from an inner level | `RunParamsK.Sound`, `rischK₀_sound`, `notElem_transfer_indep` |
| the obligations unsatisfiable at `ℚ`, or `Total` the run's totality restated (review M-1) | S10 vacuous; no target per component | `RunParamsK.ofQ_sound`, `RunParamsK.ofQ_total`, `RunParamsK.Total.run_int_or_no`, `rischK₀_total_log` |
| the IPP loop errs on checked `LI` answers, or `Total` states the fixed loop instead of `LI`'s obligation (re-review L-2) | `unknown` on a log tower; M2's target partly the loop | `ippLoop_ne_err_chk`, `RunParamsK.Total.ippLoop_ne_err`, `RunParamsK.Total.run_int_or_no_of` |
| a stage's logs with a zero coefficient or argument, or `dyn`'s stage goals weaker than `Total`'s fields (re-review L-1) | the certificate check rejects: `unknown` | `RunParamsK.Total`, `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `RunParamsK.ofFP_dyn_total` |
| the factor producer at `ℚ` is not today's path (M-5, review M-2) | certificates differ at `ℚ` | `logStageK_ofQ`, `RunParamsK.ofFP_ofQ`, `readMonicK_ofQ` |
| an unlawful `K₀` reader (`none → .no` false; dyn's stage errs) | a false `no`, or a stage error | `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `selfConst_lawful`, `lvlToConst_lawful`, `lvlToConst_ofQ`, `toConstLawful_ofQ` |
| an exp step over `K₀` answered (`x^c`, M-1) | a claim outside S10 | `runXK_exp` |
| no realization over `K₀` | S10 vacuous | `realizationK_nonempty_ofQ`, `exists_realizationK`, `exists_realizationK_QT`, `Realization.toK` |
| a meaning over `K₀` that differs from today's at `ℚ` (`invalidTower` included, L-1) | S10 not a generalization | `RischResult.toK_holds`, `TowerRelation.toK` |
| `notElementary` over `QT k` claimed for dependent constants, or F5's transfer assumed (review M-3) | F5 false | `notElem_transfer_indep`, `F5Model`, `evalQT_exists`, `evalQT_square_none` |
| an `F5Model` admitting no substitution (`gen` degenerate, `eqns` vacuous; re-review H-1) | S11 false: no sound `notElementary` over `QT k` allowed | `F5Model`, `notElem_transfer_indep`, `evalQT_exists` |
| no `F5Model` exists (v3.1, the lead; item 10; v3.2: the bridge) | S11 vacuous | `exists_F5Model`, `F5Model.ofRealizationK`, `F5Model`, `exists_realizationK`, `evalQT_exists` |

### 14.7 Script outputs (Part 2 v3.2)

**v3.2 re-run (2026-11-18, the final files: the bridge `F5Model.ofRealizationK` a goal,
`exists_F5Model` proved from it, the header updated):** compile: 0 errors, **19** `sorry` warnings
(Part 1's 4; Part 2's 15: the bridge replaces `exists_F5Model` among the goals), every `#guard`
passes, 75.1 s, 4.12 GB peak RSS (`nice -n 19`, a loaded machine; not a timing measurement);
axioms: 50 declarations (below), `sorryAx` in the 15 goals and the 6 declarations proved from goals;
mutation: re-run on v3.2's `D2.lean` before the header edit (`diff` with the final `D2.lean`: the
module docstring only, lines 326 and 335–336), results identical to v3's and v3.1's line for line,
exit 0, 21m31s; failure sites: **16 rows** ok, exit 0 (output below). **v3.1's** negative control
for the new row (it fails with `exists_F5Model` renamed: "undeclared: exists_F5Model", exit 1)
stands. The rest of this section is v3's output, unchanged except where marked.


**Compilation:** `full2.lean` (Part 1's Draft + Tests, Part 2 v3's draft + tests; `mkfull2.py`, v3
adds the import `Risch.Run.IppTotal`) compiles with **0 errors** against `~/scratch/wt-s1build`'s
build; 18 `declaration uses 'sorry'` warnings (Part 1's 4; Part 2's 14 listed in §14.3); every
`#guard` passes; **33.5 s, 4.15 GB peak RSS** (`/usr/bin/time`, `nice -n 19`; not a timing
measurement). **Flipped guards** (v3's new controls are non-vacuous): expecting `no` from the
`v₀ = 1/t` forgery (`flip3a.lean`) and `err` from the zero-coefficient forgery on `D(x)`
(`flip3b.lean`) each fail with one error, at the flipped guard ("Expression … did not evaluate to
`true`"). **The reviewer's `cex/Cex2.lean`**, appended unchanged to v3's `full2.lean`
(`cex3/fullcex2v3.lean`): one error, at `degen`: "Fields missing: `gen_indep`"; its forgery guards
(130 runs) pass.

**Axioms** (`#print axioms`, 50 declarations in v3.2: v3.1 added `exists_F5Model`, v3.2 `F5Model.ofRealizationK`; `ax2.lean`):

```
'Risch.S2.psListK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.powerSumsK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.contribK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RootSumC.ofQ_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_castHom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.checkTowerIntegralK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toConstLawful_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.readMonicK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.lvlToConst_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.lvlToConst_lawful' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.checkOkK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.stepRunK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.polyIntK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_castHom'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.baseRunK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.runXK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.logStageK' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.logStageK_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofFP_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.logStageK_dyn_ok' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.runXK_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.realizationK_nonempty_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.exists_realizationK' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.exists_realizationK_QT' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RischResult.toK_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.integralK_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_sound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.polyIntK_deriv' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.Total.run_int_or_no' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.Total.run_int_or_no_of' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_total_log' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofQ_sound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofQ_total' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.notElem_transfer_indep' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.F5Model.ofRealizationK' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.exists_F5Model' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.T2.not_sound_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Realization.toK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.TowerRelation.toK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.selfConst_lawful' depends on axioms: [propext, Quot.sound]
'Risch.S2.logStageK0_dyn_ok' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.ippLoop_ne_err_chk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.Total.ippLoop_ne_err' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofFP_dyn_total' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.T2.degen_v2_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.T2.degen_not_gen_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.T2.F5Model_C0_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.T2.γ0_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorryAx` appears exactly in the 15 goals/signature of §14.3 (v3.2) and the six declarations proved from
goals (`ofFP_ofQ`, `exists_realizationK_QT`, `run_int_or_no`, `rischK₀_total_log`,
`ofFP_dyn_total`, `exists_F5Model` (v3.2)). v3's proved lemmas `ippLoop_ne_err_chk`, `Total.ippLoop_ne_err` and the controls
`degen_v2_fields`, `degen_not_gen_indep`, `F5Model_C0_empty`, `γ0_indep` use the standard three only
(`selfConst_lawful`: `propext`, `Quot.sound`).

**Mutation table** (`origin/main`'s `scripts/mutate_common.py`, checked equal; spec
`~/scratch/adr39/mutants2.json`, also `notes/decisions/0039-mutants2.json`; draft `D2.lean`
(`mkd2.py`); root `~/scratch/wt-s1build`; both modes). v3 adds XM15 (`remK` drops `Dv₀`: the
`v₀ = 1/t` guards) and XP10–XP13 (`F5Model.gen_indep`, the nonzero-logs conjuncts of
`logStageK_dyn_ok` and `logStageK0_dyn_ok`, `Total.LI_sol_ok`). XP2 stays a listed survivor (M1
debt, §14.10). v3's run used a `D2.lean` differing from v3's final one only in Part 2's module
docstring; the v3.1 re-run used v3.1's final `D2.lean`, with identical results (times below are
v3.2's).
Command: `nice -n 19 python3 -u scripts/mutate_common.py ~/scratch/adr39/mutants2.json --root
~/scratch/wt-s1build`:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 2 #guard failures, 1 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 2 #guard failures, 1 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 2 #guard failures, 1 other errors -> caught
XM4 stepRunK drops the level's own logs: 4 #guard failures, 1 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 6 #guard failures, 1 other errors -> caught
XM6 baseRunK forgets the polynomial part: 7 #guard failures, 1 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 5 #guard failures, 2 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 4 other errors -> caught
XM9 checkOkK drops the root-sum check (v2, H-1): 1 #guard failures, 1 other errors -> caught
XM10 stepRunK reads a failed check of the stage's ok as no (v2, H-1): 7 #guard failures, 0 other errors -> caught
XM11 remK drops the log terms (v2, H-1): 3 #guard failures, 1 other errors -> caught
XM12 fracToConst skips the numerator-degree check (v2, M-2): 4 #guard failures, 2 other errors -> caught
XM13 TowerCheck.toK drops relations (v2, L-1): 3 #guard failures, 0 other errors -> caught
XM14 checkOkK's remainder ignores the root sums (v2, H-1): 3 #guard failures, 1 other errors -> caught
XM15 remK drops Dv₀ (v3, re-review L-3: the v₀ = 1/t forgery): 2 #guard failures, 1 other errors -> caught
summary: 15 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 3 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 0 other errors -> survives (listed: v2 (review M-2): the producer's conservativity is now the goal logStageK_ofQ (M1; cited by the failure-site row), not v1's self-referential FactorProducer.ofQ_eq (removed); logStageK's body is M1's (sorry), so no proof sees ofQ's fields until M1, whose proof of logStageK_ofQ is false under XP2. Debt: re-run at M1, where XP2 must be caught. v3 (the lead, 2026-11-18): accepted as listed debt; M1's checklist carries 'XP2 must be caught', by M1's proof of logStageK_ofQ (both of today's paths: the fast path, then the tail, in that fallback order).)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 1 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 2 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 1 other errors -> caught (proofs on)
XP6 the q-instance LI swaps its arguments: 5 #guard failures, 2 other errors -> caught (proofs on)
XP7 Sound.LI_no claims nothing (v2, H-2: P2 must fail Sound): 0 #guard failures, 1 other errors -> caught (proofs on)
XP8 RischResultK.Holds: invalidTower claims nothing (v2, L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP9 the base stage's ok is checked against Dx = 0 (v2, H-1): 5 #guard failures, 1 other errors -> caught (proofs on)
XP10 F5Model drops gen_indep (v3, re-review H-1: degen must fail to be an F5Model): 0 #guard failures, 1 other errors -> caught (proofs on)
XP11 logStageK_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP12 logStageK0_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP13 Total.LI_sol_ok claims nothing (v3, re-review L-2): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 12 caught, 1 listed survivors, 0 unexplained survivors []

real	21m30.547s
user	22m37.995s
sys	0m28.669s
exit 0
```

**Failure sites:** `origin/main`'s `scripts/check_failure_sites.py <ADR> --section "14.6 Checklist
(Part 2)" --draft ~/scratch/adr39/D2.lean --root ~/scratch/wt-s1build` (checked equal to `main`'s):

```
ok   row a `K₀` certificate accepted with a zero coefficient or log argument: checkTowerIntegralK, integralK_holds
ok   row the `K₀` check at `ℚ` differs from today's: checkTowerIntegralK_ofQ, rootOkC_ofQ, contribK_ofQ
ok   row the recursion at `ℚ` differs from `runX`: runXK_ofQ, stepRunK_ofQ, baseRunK_ofQ, checkOkK_ofQ
ok   row a stage's `ok` hands IPP a forged remainder or root sum (review H-1, P1): checkOkK, remK, rischK₀_sound
ok   row a component obligation vacuous below the top realization (review H-2, P2): RunParamsK.Sound, rischK₀_sound, notElem_transfer_indep
ok   row the obligations unsatisfiable at `ℚ`, or `Total` the run's totality restated (review M-1): RunParamsK.ofQ_sound, RunParamsK.ofQ_total, RunParamsK.Total.run_int_or_no, rischK₀_total_log
ok   row the IPP loop errs on checked `LI` answers, or `Total` states the fixed loop instead of `LI`'s obligation (re-review L-2): ippLoop_ne_err_chk, RunParamsK.Total.ippLoop_ne_err, RunParamsK.Total.run_int_or_no_of
ok   row a stage's logs with a zero coefficient or argument, or `dyn`'s stage goals weaker than `Total`'s fields (re-review L-1): RunParamsK.Total, logStageK_dyn_ok, logStageK0_dyn_ok, RunParamsK.ofFP_dyn_total
ok   row the factor producer at `ℚ` is not today's path (M-5, review M-2): logStageK_ofQ, RunParamsK.ofFP_ofQ, readMonicK_ofQ
ok   row an unlawful `K₀` reader (`none → .no` false; dyn's stage errs): logStageK_dyn_ok, logStageK0_dyn_ok, selfConst_lawful, lvlToConst_lawful, lvlToConst_ofQ, toConstLawful_ofQ
ok   row an exp step over `K₀` answered (`x^c`, M-1): runXK_exp
ok   row no realization over `K₀`: realizationK_nonempty_ofQ, exists_realizationK, exists_realizationK_QT, Realization.toK
ok   row a meaning over `K₀` that differs from today's at `ℚ` (`invalidTower` included, L-1): RischResult.toK_holds, TowerRelation.toK
ok   row `notElementary` over `QT k` claimed for dependent constants, or F5's transfer assumed (review M-3): notElem_transfer_indep, F5Model, evalQT_exists, evalQT_square_none
ok   row an `F5Model` admitting no substitution (`gen` degenerate, `eqns` vacuous; re-review H-1): F5Model, notElem_transfer_indep, evalQT_exists
ok   row no `F5Model` exists (v3.1, the lead; item 10; v3.2: the bridge): exists_F5Model, F5Model.ofRealizationK, F5Model, exists_realizationK, evalQT_exists
failure-site check passed (16 rows, draft /home/claude/scratch/adr39/D2.lean)
exit 0
```

<details><summary>v2's outputs (1e95d1e4), kept for the record</summary>

**v2 (§14.7 as re-reviewed)**

**Compilation:** `full2.lean` (Part 1's Draft + Tests, Part 2 v2's draft + tests; `mkfull2.py`)
compiles with **0 errors** against `~/scratch/wt-s1build`'s build; 17 `declaration uses 'sorry'`
warnings (Part 1's 4: `fracFrame_lin`, `fracFrame_inj`, `nfToRat_lawful`, `evalQT_exists`; Part 2's 13
listed in §14.3); every `#guard` passes; **27.5 s, 4.13 GB peak RSS** (`/usr/bin/time`, `nice -n 19`;
not a timing measurement). **Flipped guards** (v2's new controls are non-vacuous): expecting
`notElementary` from P1 on `∫ D(x)` (`flip2a.lean`) and `some 0` from `lvlToConst` on `x`
(`flip2b.lean`) each fail (exit 1, "Expression … did not evaluate to `true`"); v1's two flips are
unchanged.

**Axioms** (`#print axioms`, 38 declarations; `ax2.lean`):

```
'Risch.S2.psListK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.powerSumsK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.contribK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RootSumC.ofQ_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_castHom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.checkTowerIntegralK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toConstLawful_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.readMonicK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.lvlToConst_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.lvlToConst_lawful' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.checkOkK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.stepRunK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.polyIntK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_castHom'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.baseRunK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.runXK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.logStageK' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.logStageK_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofFP_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.logStageK_dyn_ok' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.runXK_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.realizationK_nonempty_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.exists_realizationK' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.exists_realizationK_QT' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RischResult.toK_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.integralK_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_sound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.polyIntK_deriv' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.Total.run_int_or_no' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_total_log' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofQ_sound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.RunParamsK.ofQ_total' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.notElem_transfer_indep' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.T2.not_sound_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Realization.toK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.TowerRelation.toK' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorryAx` appears exactly in the 13 goals/signature of §14.3 and the three declarations proved from
goals (`ofFP_ofQ`, `exists_realizationK_QT`, `rischK₀_total_log`). `not_sound_P2` (P2 fails `Sound`)
uses the standard three only.

**Mutation table** (`origin/main`'s `scripts/mutate_common.py`, checked equal; spec
`~/scratch/adr39/mutants2.json`, also `notes/decisions/0039-mutants2.json`; draft `D2.lean`
(`mkd2.py`); root `~/scratch/wt-s1build`; both modes). v2 adds XM9–XM14 (the run's check, the
reader, the tower check's relations) and XP7–XP9 (P2's `Sound` failure, `invalidTower`'s meaning,
the base check); XM6's pattern follows `baseRunK`'s new body. **XP2 is a listed survivor** (debt):
the producer's conservativity is now the goal `logStageK_ofQ` (M1), so nothing proved reads
`FactorProducer.ofQ`'s fields until M1, where XP2 must be caught (re-run at M1). Command:
`nice -n 19 python3 -u mutate_common_main.py mutants2.json --root ~/scratch/wt-s1build`:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 1 #guard failures, 1 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 2 #guard failures, 1 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 1 #guard failures, 1 other errors -> caught
XM4 stepRunK drops the level's own logs: 1 #guard failures, 1 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 5 #guard failures, 1 other errors -> caught
XM6 baseRunK forgets the polynomial part: 6 #guard failures, 1 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 4 #guard failures, 2 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 4 other errors -> caught
XM9 checkOkK drops the root-sum check (v2, H-1): 1 #guard failures, 1 other errors -> caught
XM10 stepRunK reads a failed check of the stage's ok as no (v2, H-1): 3 #guard failures, 0 other errors -> caught
XM11 remK drops the log terms (v2, H-1): 2 #guard failures, 1 other errors -> caught
XM12 fracToConst skips the numerator-degree check (v2, M-2): 4 #guard failures, 2 other errors -> caught
XM13 TowerCheck.toK drops relations (v2, L-1): 3 #guard failures, 0 other errors -> caught
XM14 checkOkK's remainder ignores the root sums (v2, H-1): 3 #guard failures, 1 other errors -> caught
summary: 14 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 2 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 0 other errors -> survives (listed: v2 (review M-2): the producer's conservativity is now the goal logStageK_ofQ (M1; cited by the failure-site row), not v1's self-referential FactorProducer.ofQ_eq (removed); logStageK's body is M1's (sorry), so no proof sees ofQ's fields until M1, whose proof of logStageK_ofQ is false under XP2. Debt: re-run at M1, where XP2 must be caught.)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 1 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 2 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 1 other errors -> caught (proofs on)
XP6 the q-instance LI swaps its arguments: 3 #guard failures, 2 other errors -> caught (proofs on)
XP7 Sound.LI_no claims nothing (v2, H-2: P2 must fail Sound): 0 #guard failures, 1 other errors -> caught (proofs on)
XP8 RischResultK.Holds: invalidTower claims nothing (v2, L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP9 the base stage's ok is checked against Dx = 0 (v2, H-1): 4 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 1 listed survivors, 0 unexplained survivors []

real	11m35.025s
user	12m9.967s
sys	0m21.725s
exit 0
```

**Failure sites:** `origin/main`'s `scripts/check_failure_sites.py <ADR> --section "14.6 Checklist (Part 2)"
--draft ~/scratch/adr39/D2.lean --root ~/scratch/wt-s1build` (checked equal to `main`'s):

```
ok   row a `K₀` certificate accepted with a zero coefficient or log argument: checkTowerIntegralK, integralK_holds
ok   row the `K₀` check at `ℚ` differs from today's: checkTowerIntegralK_ofQ, rootOkC_ofQ, contribK_ofQ
ok   row the recursion at `ℚ` differs from `runX`: runXK_ofQ, stepRunK_ofQ, baseRunK_ofQ, checkOkK_ofQ
ok   row a stage's `ok` hands IPP a forged remainder or root sum (review H-1, P1): checkOkK, remK, rischK₀_sound
ok   row a component obligation vacuous below the top realization (review H-2, P2): RunParamsK.Sound, rischK₀_sound, notElem_transfer_indep
ok   row the obligations unsatisfiable at `ℚ`, or `Total` the run's totality restated (review M-1): RunParamsK.ofQ_sound, RunParamsK.ofQ_total, RunParamsK.Total.run_int_or_no, rischK₀_total_log
ok   row the factor producer at `ℚ` is not today's path (M-5, review M-2): logStageK_ofQ, RunParamsK.ofFP_ofQ, readMonicK_ofQ
ok   row an unlawful `K₀` reader (`none → .no` false; dyn's stage errs): logStageK_dyn_ok, lvlToConst_lawful, lvlToConst_ofQ, toConstLawful_ofQ
ok   row an exp step over `K₀` answered (`x^c`, M-1): runXK_exp
ok   row no realization over `K₀`: realizationK_nonempty_ofQ, exists_realizationK, exists_realizationK_QT, Realization.toK
ok   row a meaning over `K₀` that differs from today's at `ℚ` (`invalidTower` included, L-1): RischResult.toK_holds, TowerRelation.toK
ok   row `notElementary` over `QT k` claimed for dependent constants, or F5's transfer assumed (review M-3): notElem_transfer_indep, F5Model, evalQT_exists, evalQT_square_none
failure-site check passed (12 rows, draft /home/claude/scratch/adr39/D2.lean)
exit 0
```

</details>

<details><summary>v1's outputs (bd42388f), kept for the record</summary>

**v1 (§14.7 as reviewed)**

**Compilation:** `full2.lean` (Part 1's Draft + Tests, Part 2's draft + tests) compiles with **0
errors** against `~/scratch/wt-s1build`'s build; 9 `declaration uses 'sorry'` warnings (Part 1's S2,
S3, S7, S12; Part 2's S9a, S10a, S10b, S10c, S11); every `#guard` passes; **18.4 s, 4.11 GB peak RSS**
(`/usr/bin/time`, `nice -n 19`; not a timing measurement). **Flipped guards** (negative controls are
non-vacuous): negating the honest `∫ c/x` certificate guard and expecting `yes 0` from `intLimFrom`
at `α = c/x` each fail ("did not evaluate to `true`": 2 of 2).

**Axioms** (`#print axioms`, 22 declarations):

```
'Risch.S2.psListK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.powerSumsK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.contribK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RootSumC.ofQ_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.cst_eq_castHom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.checkTowerIntegralK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toConstLawful_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.readMonicK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.FactorProducer.ofQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.stepRunK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.polyIntK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.runXK_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.runXK_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.realizationK_nonempty_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.RischResult.toK_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.integralK_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_sound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_total_log' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rischK₀_ofQ' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.notElem_transfer_indep' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.Realization.toK' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Mutation table** (`origin/main`'s `scripts/mutate_common.py`, checked equal; spec
`~/scratch/adr39/mutants2.json`, also `notes/decisions/0039-mutants2.json`; root
`~/scratch/wt-s1build`; both modes). **The first run exited 1** with two survivors, both test gaps:
XM5 (IPP's `no` read as an error) survived because no guard reached IPP's `no` (`1/log x`'s `no` is
the stage's); fixed by the `log x/(x+1)` guards (IPP's `LI` answers `no`). XP5 (`notElementary`
meaning `True`) survived because only goals consumed the meaning; fixed by
`RischResult.toK_holds` (proved: the meaning at `ℚ` is today's). `realizationK_nonempty_ofQ` moved
from the tests into the draft (a failure-site citation). The re-run:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 1 #guard failures, 1 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 1 #guard failures, 1 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 1 #guard failures, 1 other errors -> caught
XM4 stepRunK drops the level's own logs: 1 #guard failures, 1 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 2 #guard failures, 1 other errors -> caught
XM6 baseRunK forgets the polynomial part: 2 #guard failures, 1 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 3 #guard failures, 1 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 4 other errors -> caught
summary: 8 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 2 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 1 other errors -> caught (proofs on)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 1 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 2 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 1 other errors -> caught (proofs on)
XP6 the q-instance LI swaps its arguments: 1 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 0 listed survivors, 0 unexplained survivors []

real	5m1.358s
user	5m11.965s
sys	0m13.992s
exit 0
```

**Failure sites:** `origin/main`'s `scripts/check_failure_sites.py <ADR> --section "14.6 Checklist (Part 2)"
--draft ~/scratch/adr39/D2.lean --root ~/scratch/wt-s1build` (checked equal to `main`'s):

```
ok   row a `K₀` certificate accepted with a zero coefficient or log argument: checkTowerIntegralK, integralK_holds
ok   row the `K₀` check at `ℚ` differs from today's: checkTowerIntegralK_ofQ, rootOkC_ofQ, contribK_ofQ
ok   row the recursion at `ℚ` differs from `runX`: runXK_ofQ, stepRunK_ofQ
ok   row the factor producer at `ℚ` is not today's path (M-5): FactorProducer.ofQ_eq, readMonicK_ofQ
ok   row an unlawful `K₀` reader (`none → .no` false): toConstLawful_ofQ, toRatLawful_frac
ok   row an exp step over `K₀` answered (`x^c`, M-1): runXK_exp
ok   row no realization over `K₀`: realizationK_nonempty_ofQ, Realization.toK
ok   row a meaning over `K₀` that differs from today's at `ℚ`: RischResult.toK_holds
ok   row `notElementary` over `QT k` claimed for dependent constants: notElem_transfer_indep, evalQT_square_none
failure-site check passed (9 rows, draft /home/claude/scratch/adr39/D2.lean)
exit 0
```

</details>

### 14.8 Decisions on Part 2's open questions (the lead, 2026-11-17)

> Decisions: (1) yes, intLimFrom's path belongs to S2b; record it in S2b's scope, with the generic
> test kept as evidence now. (2) Accepted: the stage and limited integration as parameters with
> their obligations as Lean propositions (RunParamsK.Sound/Total), bodies at M1/M2, each proving the
> propositions; M1's ℚ stage must equal today's logStage for S10c. The review is starting.

1. **`intLimFrom`'s path is S2b's** (recorded in §13's S2b paragraph). The generic test of §14.5
   (`c/x`, `3/x`, `(1/2)/x`, `x` over ℚ(c)(x), stand-in `liStd`) stays as evidence; its stand-in
   entry under checklist item 6 stays open until M2 (P10's limited integration) and S2b
   (`intLimFrom`'s own run).
2. **`RunParamsK` as parameters, accepted.** `runXK` keeps the stage and limited integration as
   parameters, with their obligations the propositions `RunParamsK.Sound` and `RunParamsK.Total`.
   M1 writes the stage's body and M2 limited integration's, each proving those propositions for
   its body. **M1 obligation (for S10c):** M1's stage instantiated at `FactorProducer.ofQ` over ℚ
   equals today's `logStage` (stated and proved at M1, beside `runXK_ofQ`).

Part 2's review is under way; nothing in §14 is signed off.

### 14.9 v2: the review's findings and their resolutions (the lead, 2026-11-17)

The review (`notes/reviews/2026-11-17-adr39p2.md`, of `bd42388f`) found that `RunParamsK.Sound`
admitted parameter sets making S10a false (H-1: no obligation on a stage's `ok`; H-2: fields stated
at the top realization's `(C, L)` only), with two counterexamples P1 and P2 (`cex/Cex.lean`). The
lead's resolutions, and where v2 applies them:

| finding | the lead's resolution | v2 |
|---|---|---|
| **H-1** `.ok` trusted | the run recomputes and checks the stage's remainder, as `logStageTailH`; no `stage_ok` obligation | `LogResC.ok` has no remainder; `remK`, `checkOkK` (root sums by `rootOkC`, remainder a polynomial by `ippEntryX`); `stepRunK` and `baseRunK` check the stage, a failed check is `internalError`; conservativity kept (`checkOkK_ofQ`, `baseRunK_ofQ`, `stepRunK_ofQ`, `runXK_ofQ` proved, via `logStage_ok_cond`) |
| **H-2** `Sound` at one `(C, L)` | quantify the fields over all `C L : Type u`, as `runX_no`; S11 inherits it | `stage_no`, `LI_no` quantify over all `(C, L)` with the section's instances; S10a takes `Sound.{u}`, S11 `Sound.{0}` |
| **M-1** `Total` = S10b restated | component fields; `run_int_or_no` a consequence; `ofQ.Sound`, `ofQ.Total` as goals | `stage_ok`, `stage0_ok`, `LI_ne_fail`, `ipp_fuel`, `check_ne_failed`; the base part's polynomial integration is fixed code, so it is the goal `polyIntK_deriv`, not a field; `run_int_or_no` (goal), S10b proved from it; `ofQ_sound`, `ofQ_total` (goals, with `checkQ`) |
| **M-2** producer not connected | fix `logStageK`'s signature; `logStageK (ofQ K) η₀ f = (logStage η₀ f).toC` as a goal cited by the row; `rest` not `R`; the dynamic-evaluation read; `dyn`'s reader instances and laws | `logStageK (ι) (fp) (η₀) (f)` (body M1's; `ι : K₀ →+* K` embeds the constants, which the lead's signature leaves implicit); `logStageK_ofQ` (goal) cited by the row; `RunParamsK.ofFP` and `ofFP_ofQ` (proved from the goal); `factors` documented and instantiated on `rest`; `read` documented as also used in `unitTest`; `lvlToConst`, `lvlToConstInst`, law `lvlToConst_lawful` (goal), `lvlToConst_ofQ` (proved); v1's self-referential `FactorProducer.ofQ_eq` removed |
| **M-3** S11 not F5's transfer | a structure with independent `γ` and the tower's equations under `cᵢ ↦ γᵢ`; proof via S7 and S10a; drop `hγ` | `F5Model` (no map on `QT k` given; `eqns` for any ring map with `cᵢ ↦ γᵢ` and generators to `gen`); S11 concludes that the substitution exists and `σ f` has no elementary integral; `hγ` dropped (`F5Model.indep`, used for existence) |
| **M-4** non-vacuity over `K₀ ≠ ℚ` | a goal generalizing `exists_realization` (`κ : K₀ →+* C`; transcendence degree ≥ k+1 for `QT k`) | `exists_realizationK` (goal, M2); `exists_realizationK_QT` proved from it and S7 (γ independent) |
| **L-1** `invalidTower` dropped | keep it via `isRegularTowerK_rat_iff` | `TowerRelation.toK`, `TowerCheck.toK`, `checkQ`; `RischResult.toK` total; `toK_holds` covers `invalidTower`; S10c over every log tower with `checkQ`, no `Option` |
| **L-2** reader row without a consumer | name the consumer, or move to S2b | the row cites `logStageK_dyn_ok` (goal, M1: `dyn`'s stage never errs and passes the run's check, **given** the reader law as hypothesis `hlaw`) |
| L-3 | information | no action (the H-1 survey needs no further pass) |
| P1, P2 | permanent negative controls; both must fail `Sound` | see below |

**P1 and P2 (rule 9b), and one point for the lead.** P2 (an `LI` answering `no` at level 0 only)
**fails `Sound`**: `not_sound_P2` (proved, clean axioms: in a realization of `ℚ(x)`, `1 = (x)′ + 0·w`
refutes `LI_no` at level 0), and the guard keeps its run's `notElementary` on `D(x·log x)` on
record. **P1 cannot fail `Sound` under H-1's chosen fix**, and should not: with the check in the run
there is no obligation on `ok` (the lead: "no stage_ok obligation needed"), so a stage that never
answers `no` satisfies `stage_no` vacuously. P1's forgery (a chosen remainder `(1/(x+1))·t`) is no
longer expressible, since `LogResC.ok` has no remainder. P1 is kept in its closest form (`ok 0 [] []`
on every input) as a run-level negative control: v1 answered `notElementary` on `∫ D(x)`, v2 answers
`integral`; on `1/log x` the recomputed remainder `1/t` is not a polynomial and the run errs
(`unknown`), never `no`. Two forgeries join it (a root sum with `R = 0`: an internal error; forged
logs: still a checked `integral`). So P1 is excluded by the run, not by `Sound`.

**The lead's decisions on v2's two points (2026-11-18):**

> Decisions: (1) accepted: P1 is excluded by the run (checkOkK), which
> is the H-1 fix's purpose; keep its run-level control as permanent.
> (2) accepted: XP2 listed as a survivor until M1, re-run there and
> caught by logStageK_ofQ. The targeted re-review is starting.

1. **P1** is excluded by the run (`checkOkK`), not by `Sound`; its run-level controls in Appendix D
   (P1, P1r, P1l) are permanent.
2. **XP2** stays a listed survivor until M1. **M1 debt:** re-run the mutation spec there; XP2 must
   be caught by M1's proof of `logStageK_ofQ`.

**Size.** Part 2's draft is 815 lines (v1 525) and its tests 235 (v1 120); the growth is the goals
and controls the review asked for, not build work.


### 14.10 v3: the re-review's findings and their resolutions (the lead, 2026-11-18)

The re-review (`notes/reviews/2026-11-18-adr39p2v2.md`, of `1e95d1e4`) found v1's findings resolved
and D6 and S9a–S10c ready for sign-off, and one new finding against S11: **H-1**, an `F5Model` with
`gen := 0` (`degen`) satisfied every field vacuously, so S11's first conjunct (the substitution
exists) was false, and S11 would forbid every sound `notElementary` over `QT k`. The lead's
resolutions, and where v3 applies them:

| finding | the lead's resolution | v3 |
|---|---|---|
| **H-1** S11 false (`degen`) | `gen_indep : AlgebraicIndependent C gen` in `F5Model` (option (a)); `degen` a permanent negative control that must fail to be an `F5Model`; S11's proof sketch: S7 plus the universal property of the purely transcendental levels | `F5Model.gen_indep`; S11's docstring sketch rewritten (S7 gives `κ`; `gen` independent over `C` extends it level by level; `eqns` makes `σ` a `RealizationK`; S10a). Controls (Appendix D, proved, clean axioms): `degen_v2_fields` (`degen`'s data satisfies every v2 field: the control is non-vacuous), `degen_not_gen_indep`, `F5Model_C0_empty` (no model with `L = C0` at all). The reviewer's own `cex/Cex2.lean`, re-run unchanged against v3, fails exactly at `degen` ("Fields missing: `gen_indep`"), and its 130 forged runs still pass. Mutant XP10 (`gen_indep` dropped) is caught |
| **L-1** `logStageK_dyn_ok` weaker than `Total.stage_ok` | `Total.stage_ok`'s exact shape (nonzero logs); the base counterpart; two zero-coefficient/zero-argument forgeries as guards | `logStageK_dyn_ok` with the nonzero-logs conjunct; `logStageK0_dyn_ok` (goal, M1) for `dyn0` (`dyn` with `selfConst`); `RunParamsK.ofFP_dyn_total` (proved from them) builds `Total`'s stage fields from the goals, so the shapes are checked by Lean (mutants XP11, XP12 caught). Guards: the forgeries `(0, t)` and `(1, 0)` (`int`, then `unknown` on all 7 elementary integrands, never `integral` on the 3 non-elementary ones) |
| **L-2** `ipp_fuel` | `LI_sol_ok` (each `sol` passes `ippCheckX`); the loop's never-err a proved consequence used in `run_int_or_no` | `Total.LI_sol_ok` replaces `ipp_fuel`; `ippLoop_ne_err_chk` and `Total.ippLoop_ne_err` **proved** (clean axioms; `ippLoop_ne_err_of`'s argument with the check as hypothesis); the goal is now `run_int_or_no_of` (with the loop's never-err as hypothesis `hipp`) and `run_int_or_no` is proved from it and `Total.ippLoop_ne_err` (mutant XP13 caught) |
| **L-3** points for M1 | record: XP2 must be caught; `logStageK_ofQ` covers both of today's paths (fast path, then tail, fallback order); add the `v₀ = 1/t` forgery | recorded below; the `v₀ = 1/t` guards (internal error on all 10 integrands) and mutant XM15 (`remK` drops `Dv₀`), caught |

**Recorded for M1 (re-review L-3; the lead, 2026-11-18):**
1. **XP2 must be caught at M1.** Re-run the mutation spec (`0039-mutants2.json`) at M1; XP2
   (`FactorProducer.ofQ` proposes no roots) must be caught by M1's proof of `logStageK_ofQ`. Until
   then it is a listed survivor (accepted, §14.9).
2. **`logStageK_ofQ` covers both of today's paths, in today's order.** `logStageBH`
   (`Risch/Run/Run.lean:535`) first takes the residue exit (`no`), then the fast path
   (`logStageFastH`, producer `logPartF`), and only when that returns `none` the tail
   (`logStageTailH`, producer `logPartB`). M1's stage at `ℚ` with `FactorProducer.ofQ` must
   reproduce both paths, the fast path's `none` cases and the fallback order; otherwise the
   certificates differ at `ℚ` (S10c). Both paths read the producer's fields, so `FactorProducer`
   needs no change.
3. **The `v₀ = 1/t` forgery** is a permanent guard (Appendix D).

**Size (v3).** Part 2's draft is 920 lines (v2 815) and its tests 337 (v2 235).

**v3.1 (the lead, 2026-11-18), S11's non-vacuity.** The lead: "Add a goal now (proved at M4):
F5Model existence for independent constants, e.g. for algebraically independent γ in some C (with
transcendence degree enough for the tower's generators), an F5Model exists over a suitable L. Cite
it in the failure-site row "no F5Model exists" so S11's non-vacuity is part of the sign-off."
Applied as `exists_F5Model` (goal, M4; §14.3), with S11's own hypotheses on the tower (log,
regular: regularity is needed, since a tower with two equal logarithms has a new constant, so no
`gen` is algebraically independent over `C`) and `exists_realizationK_QT`'s on `(C, γ)` (`C`
algebraically closed of characteristic `0`, `γ` independent over `ℚ`; `C` itself has the needed
transcendence degree `≥ k + 1`, and `L` supplies the generators' `n + 1` more). It quantifies over
every such `C` (not "some `C`"), so S11's hypotheses are satisfiable wherever S10 over `QT k` is.
It is cited in the new failure-site row "no `F5Model` exists" (16 rows). Size (v3.1): Part 2's
draft is 941 lines; tests unchanged (337).

### 14.11 v3.2: the targeted check, its lows, and the sign-off (the lead, 2026-11-18)

The targeted check (`notes/reviews/2026-11-18-adr39p2v3.md`, of `0e1b9845` and the working copy
with `exists_F5Model`) found no High or Medium: S11 with `gen_indep` true as stated (given S7 and
S10a), `exists_F5Model` the right non-vacuity statement, `Total`'s changes resolving the
re-review's L-1 and L-2, and D6 and S9a–S11 ready for sign-off. The lead:

> No further check needed: the reviewer's targeted check (copy
> ~/scratch/review-adr39p2v3/REPORT.md verbatim into notes/reviews/ with
> the provenance check) already covered exists_F5Model from your working
> copy and recommends sign-off. Apply its lows:
> - L-1: state F5Model.ofRealizationK as the goal (regular T, a
>   RealizationK ρ with ρ.κ (cvar k i) = γ i and γ independent ⇒ an
>   F5Model with gen := ρ ∘ gens), optionally naming
>   RealizationK.gens_indep; prove exists_F5Model from it, evalQT_exists
>   and exists_realizationK.
> - L-2: the row is in; fix §14.6's non-vacuity sentence (the base is C,
>   via exists_realizationK).
> - L-3: in M4's estimate, count the descent step; note hreg is
>   necessary and hT unused.
> Then record ADR 0039 (D1–D6, S1–S12) as signed off by the lead, merge
> it (docs-only, under the lock), and start the build at M0 (with Part
> 1's M0 notes: QNone in Test/, the #guard_msgs toolchain note,
> recompiling against the merge base, and the ToRat docstring amendment
> through the gate), under its stop triggers.

| finding | v3.2 |
|---|---|
| **L-1** the bridge as its own goal | `F5Model.ofRealizationK` (goal, M4): `T.IsLogTower`, `IsRegularTowerK T`, `ρ : RealizationK T C L`, `∀ i, ρ.κ (cvar k i) = γ i`, `AlgebraicIndependent ℚ γ` ⇒ `∃ M : F5Model k T C L γ, ∀ j, M.gen j = ρ.ρ (gens j)` (a `Prop` with `gen` pinned, since `F5Model` is data). `exists_F5Model` is **proved** from it, `evalQT_exists` and `exists_realizationK` (4 lines). `RealizationK.gens_indep` is named in the bridge's sketch as M4's lemma for the substantive step (not a separate goal now). Two hypotheses beyond the lead's wording, both weakening the goal: `T.IsLogTower` (the sketch's descent is the log case; the exp case is S2b's) and `IsAlgClosed C` (S11's and `exists_F5Model`'s own) |
| **L-2** non-vacuity sentence; the row | the sentence after item 9 (§14.6) now says the base is the algebraically closed `C` (`F5Model.constants`), via S7, `exists_realizationK` and the bridge; the row "no `F5Model` exists" also cites `F5Model.ofRealizationK`. (`F5Model_C0_empty` is in the tests, which the failure-site check does not read, so it is cited in the non-vacuity text, not the row.) |
| **L-3** `hreg`, `hT`, the descent | `exists_F5Model`'s docstring: `hreg` is necessary (the `log x`, `log x` tower), `hT` is used only through the bridge. M4's estimate (§6.1, after the tables) counts the descent: +400–900 raw, M4 700–1,600 raw / 1,000–2,300 with the factor. The `hreg`-necessity control needs S11's first conjunct (a goal), so it is an M4 corollary beside `F5Model_C0_empty` |

**Sign-off.** ADR 0039 (D1–D6, S1–S12) is signed off by the lead (2026-11-18): Part 1 on v2
(2026-11-17), Part 2 on v3.2. **Next: M0** (§6.1), with Part 1's M0 notes (§13): `QNone` into
`Test/`, the `#guard_msgs` toolchain note, recompiling against the merge base, the `ToRat`
docstring amendment (§12) through `gate_merge.sh`, and the statement check
`Test/Adr39Statements.lean`; under the stop triggers (§6).


## 15. M1 build record (option (a): the `K₀` model built in M1)

### 15.1 The lead's decision (2026-11-18)

M1 stopped at **stop trigger 7**: `logStageK_dyn_ok` needed the remainder-is-a-polynomial step
(`logPartB_rem_poly`) over `K₀`, which works in the model `MO C n` and its constants lemma
`MO_constants`, both typed over `ℚ`-towers with `IsRegularTower`; rebuilding them with
`IsRegularTowerK` meant re-proving about 400 lines of one stage (the trigger's limit is 150). The
lead:

> Option (a): build the K₀ model in M1 (~400 lines), proving
> logStageK_dyn_ok / logStageK0_dyn_ok, and with it M2's
> exists_realizationK and M4's descent step. Account for it as work
> moved from M2/M4 (re-project those milestones in the ADR); stop and
> report if the model passes ~600 lines. Then finish M1 (XP2 caught)
> and merge through gate_merge.sh.

### 15.2 What was built (raw Lean lines, as the triggers count them)

| file | lines | content |
|---|---|---|
| `Risch/Const/LogK.lean` | 170 | D5, D6a, D6b and their `ofQ` lemmas |
| `Risch/Const/Reader.lean` | 169 | D6c's reader and producer; `lvlToConst_lawful` (goal) proved |
| `Risch/Const/RunK.lean` | 230 | D6d and its `ofQ` lemmas |
| `Risch/Const/StageK.lean` | 580 | `logStageK`'s body (beside `logStageBH`, trigger 4); `logStageK_ofQ` (goal) proved; `ofFP_ofQ` |
| `Risch/Const/RealK.lean` | 111 | D6e, `Realization.toK`, `checkQ`, `realizationK_nonempty_ofQ` |
| `Risch/Const/SoundK.lean` | 269 | Newton/Vieta through `κ`, `contribK_sound`; S9a `integralK_holds` (goal) proved |
| **`Risch/Const/ModelK.lean`** | **402** | **the model over `K₀` (option (a))**: `embK`, `MDK` over the same `MO C n`, `embK_D`, `embK_cst`, `MDK_algC`, `embK_gen`, **`MOK_constants`** (the model's constants are `C` on a tower regular over `K₀`), `constantsAlgClosed_MOK`, `MOK_log_noNewConstants`, `LvlK.eq_cst_of_isAlgebraic`, `monic_dvd_cst`; **`exists_realizationK` (M2's goal) proved** |
| `Risch/Const/DynSpecK.lean` | 1,073 | `K₀` copies beside today's `ProducerSpec`, `UnitTestTotal`, `DynGcdSpec`, `DynGcdTotal`, `LeafSpec`, `RootOkSpec`, `RootSumIsSome` (mechanical: `Poly ℚ ↦ Poly K₀`, `toK ↦ mapRingHom ι`, the reader hypothesis ↦ `ReadSound ι fp`) |
| `Risch/Const/TotalK.lean` | 817 | the reader and `dyn`'s squarefree part, `DynLike`, the log part, `remK_mem_range_gen` (the remainder is a polynomial in the model, `logRem_mem_range_gen` over `K₀`), `logStageK_ok_gen`; **`logStageK_dyn_ok`, `logStageK0_dyn_ok` (goals) proved** |
| `Test/Adr39M1.lean` | 313 | Part 2's tests (Appendix D) for M1's definitions, and `dyn`'s stage over `K₀` (§15.4) |
| **M1** | **4,134** | of which the model **402** (work moved from M2/M4) |

The model stayed under the lead's 600-line stop (402). The statements of `logStageK_dyn_ok`,
`logStageK0_dyn_ok` and `exists_realizationK` are Appendix C's verbatim (compared with
whitespace normalized: identical). Their proofs use the three standard axioms only.

**How the remainder step went over `K₀`.** `logStageK_ok_gen` is stated for any producer that is
`DynLike` (its reader is sound along `ι` and reads every `ι`-image, it proposes no explicit roots,
its squarefree part is `R / gcd(R, R′)`) and any differential embedding `φ` into a field with
algebraically closed constants, `φ ∘ ι` constant, and no new constants in the step. The level
instance uses `φ := embK C κ n` over `C := AlgebraicClosure K₀`, `κ := algebraMap`
(`constantsAlgClosed_MOK` from `IsRegularTowerK T`, which `IsRegularTowerK.of_snoc` gives from the
signed-off hypothesis; `MOK_log_noNewConstants` from `IsRegularTowerK (T.snoc (log u))`); the base
instance uses `C(x)` with the zero derivation, as today's `logStage_base_ok`. The root sums'
contributions go through S9a's `contribK_sound` with `κ := (φ ∘ ι)` into the constants of the model.
The logs are empty for `dyn` (no explicit roots), so the nonzero-logs conjunct holds vacuously; the
forged-logs controls (re-review L-1, `Test/Adr39M1.lean`) keep it necessary for other stages.
`hT` (`IsLogTower`) is unused by the proof, as in today's `logStage_ne_err`.

### 15.3 Re-projection of M2 and M4 (the lead: account the model as work moved)

- **M2:** §6.1's (b) in-place row has "realization over `K₀` 150–300": done (`exists_realizationK`).
  M2 becomes **1,550–3,400** raw (was 1,700–3,700).
- **M4:** §6.1's v3.2 note adds +400–900 for the bridge's descent: (1) the constants of
  `Frac (C ⊗_{QT k} K)` are `C`; (2) a `v` with `Dv ∈ K` replaced by one in `K`; then the generator
  step. For `K = LvlK (QT k) n`, `C ⊗_{QT k} K` is the model `MO C n` through `embK` (iterated
  rational functions over `C`), so (1) is `MOK_constants` (proved). (2) and the generator step remain:
  **+250–550**, so M4 becomes **550–1,250** raw (**850–1,950** with the 2× on its (C) part).
- **M1's own overrun:** M1 without the model is 3,732 raw against 1,500–2,600 (+44% over the upper
  bound). The re-typed specs (`DynSpecK` 1,073 + `TotalK` 817 = 1,890 against today's ≈ 2,900 in
  §2.1's 9 files) ran at **0.65×**, above S1's 0.55× transliteration rate; D5–D6 and their `ofQ`
  lemmas (1,529) were the rest.
- **S2's running total after M1:** M0 908 + M1 4,134 = **5,042** raw. **Projected total:** 5,042 +
  M2 1,550–3,400 + M3 400–1,000 + M4 550–1,250 + M5 300–600 = **7,842–11,292** raw (**8,142–11,992**
  with the 2× on M4's (C) part; M2's figure is re-typing, the factor not applied, as in §6.1).
  Below trigger 1's **13,500**. If M2's churn overruns as M1's re-typing did (+40%), M2's upper
  bound is ≈ 4,800 and the total's ≈ 12,700, still below 13,500 but with ≈ 6% margin.

### 15.4 Tests and checks

`Test/Adr39M1.lean` (95 s, 4.45 GB peak RSS, `lake env lean`): Part 2's tests (Appendix D) for the
definitions merged at M1, minus the parts whose definitions come later (the `Sound` control P2
with `Sound`, M2; S10c's `RischResult.toK` guards with `rischK₀_ofQ`, M2; the `F5Model` control
with `F5Model`, M4), and **`dyn`'s stage over `K₀`**: honest inputs (`1/(x² − c)`, `c/x`, `x`,
`(x + c)/(x² + 1)` over `ℚ(c)`; `1/(x² + 1)`, `1/x` over `ℚ`; `c/(x log x)`, `1/(x (log x + c))`
over `ℚ(c)(x)(log x)`; `1/(x log x)`, `log x / x` over `ℚ(x)(log x)`) answer an `ok` with no logs
whose run check passes; **control**: a producer that reads nothing (`noRead`) errs on the same
inputs (the reader conditions of `logStageK_ok_gen` are not vacuous).

Commands run on `adr39-m1` (after merging `origin/main`, `ce1fa56e`): `lake build` (passed);
`python3 scripts/check_imports.py` (755 files, passed); `scripts/check_axioms.sh` (21,627
declarations, passed); `python3 scripts/check_lemma_map.py` (262 proved rows, passed; RISCH-0039-2).

**Statement check (item 14; the lead, 2026-11-18: pinned in the same merge, no separate
sign-off):** `Test/Adr39Statements.lean` now also pins M1's newly proved signed-off statements
(`lvlToConst_lawful`, `logStageK_ofQ`, `logStageK_dyn_ok`, `logStageK0_dyn_ok`, S9a
`integralK_holds`, `exists_realizationK`) by copy, `type_of%` (universes pinned with `.{u}`) and
`#same_binders` (3.7 s, 4.42 GB). `scripts/test_adr39_statements.py` gains 7 negative-control rows:
`lvlToConst_lawful` one level up (true, different), `logStageK_ofQ`'s `η₀` implicit and
`logStageK_dyn_ok`'s `hT` implicit (binder kinds), `logStageK_dyn_ok` without the nonzero-logs
conjunct (XP11's form), the base stage allowing `no`, S9a without `IsAlgClosed C`, and
`exists_realizationK` without `ρ.κ = κ`. Output: `Adr39Statements negative control passed (2
positive, 20 negative controls)`, 1m16s. **D5–D6's definitions (the lead, 2026-11-18: pinned in
the same merge, as M0 did for D2–D4):** copies of 52 bodies (`rootOkC`, D6a, D6b, D6c's readers and
producers, D6d, D6e, and `logStageK`'s M1 body with its 18 helpers) equal to the repository's by
`rfl`, the six structural recursions (`psListK`, `lvlToConst`, `runXK`, `dynRemK`, `dynGcdK`,
`rootSumsBK`) by induction; the 12 structures and inductives (`RootSumC`, `TowerIntegralCertK`,
`ToConst`, `ToConstLawful`, `FactorProducer`, `RunResC`, `LogResC`, `RunParamsK`, `RealizationK`,
`RischResultK`, `UnitTestC`, `DynGcdC`) by their constructors' types, and the five inductives'
constructor sets by exhaustive `match`es. The repository's D5–D6 text equals Appendices A and C's
(whitespace normalized; checked by script) except `logStageK`, whose body is M1's (its signature
is Appendix C's). The negative-control script gains **70 rows**, one per pinned body, constructor
type and constructor set; each alteration is type-correct and was checked to fail **only** at its
own comparison (one error each, at the `rfl`/induction/type/`match` line). Two definitions have no
row: `Realization.toK` and `TowerRelation.toK`, whose data fields are projections fixed by their
proof fields (no type-correct alteration exists; their `rfl` comparisons stay). File: 3.9 s, 4.47 GB.
Output: `Adr39Statements negative control passed (2 positive, 90 negative controls)`, 6m52s.

**M2's start (the lead, 2026-11-18):** before M2 starts, its re-typed specs are re-estimated at
M1's actual **0.65×** ratio (not §6.1's 0.55×), and M2's estimate and the S2 projection above are
revised from that.

### 15.5 Mutation re-run at M1 (XP2 must be caught)

Spec `~/scratch/adr39/m1mut/mutants_m1.json` (also `notes/decisions/0039-m1-mutants.json`): Part 2's
spec (`mutants2.json`) with the draft replaced by M1's code (the nine M1 modules concatenated,
`M1Draft.lean`, 3,837 lines) and the tests by `Test/Adr39M1.lean`; XP7 (`Sound`), XP10 (`F5Model`)
and XP13 (`Total`) are left out (their definitions merge at M2 and M4); `prop_survivors` emptied
(XP2 must now be caught). Command (no lock, `nice -n 19`):
`python3 scripts/mutate_common.py ~/scratch/adr39/m1mut/mutants_m1.json --root ~/scratch/wt-adr39-m1 --strict-listings`

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 2 #guard failures, 1 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 2 #guard failures, 2 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 2 #guard failures, 1 other errors -> caught
XM4 stepRunK drops the level's own logs: 4 #guard failures, 1 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 5 #guard failures, 1 other errors -> caught
XM6 baseRunK forgets the polynomial part: 6 #guard failures, 1 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 4 #guard failures, 2 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 2 other errors -> caught
XM9 checkOkK drops the root-sum check (v2, H-1): 1 #guard failures, 1 other errors -> caught
XM10 stepRunK reads a failed check of the stage's ok as no (v2, H-1): 7 #guard failures, 0 other errors -> caught
XM11 remK drops the log terms (v2, H-1): 3 #guard failures, 1 other errors -> caught
XM12 fracToConst skips the numerator-degree check (v2, M-2): 4 #guard failures, 4 other errors -> caught
XM13 TowerCheck.toK drops relations (v2, L-1): 2 #guard failures, 0 other errors -> caught
XM14 checkOkK's remainder ignores the root sums (v2, H-1): 10 #guard failures, 5 other errors -> caught
XM15 remK drops Dv₀ (v3, re-review L-3: the v₀ = 1/t forgery): 2 #guard failures, 2 other errors -> caught
summary: 15 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 5 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 6 other errors -> caught (proofs on)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 3 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 5 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 0 other errors -> SURVIVES
XP6 the q-instance LI swaps its arguments: 5 #guard failures, 2 other errors -> caught (proofs on)
XP8 RischResultK.Holds: invalidTower claims nothing (v2, L-1): 0 #guard failures, 0 other errors -> SURVIVES
XP9 the base stage's ok is checked against Dx = 0 (v2, H-1): 4 #guard failures, 1 other errors -> caught (proofs on)
XP11 logStageK_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP12 logStageK0_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 0 listed survivors, 2 unexplained survivors ['XP5', 'XP8'], 0 stale listings []

real	39m27.693s
user	46m37.939s
sys	0m29.248s
exit 1
```

**XP2 is caught** (proofs on: `logStageK_ofQ`'s proof breaks), the debt Part 2 listed for M1 (§14.7)
is paid. All 15 executable mutants are caught. **XP5 and XP8 survive** (exit 1): both mutate
`RischResultK.Holds`, whose consumers (`rischK₀_sound`, `RischResult.toK_holds`, S10a/S10c) merge
at M2, so no M1 proof reads it; in the draft they were caught through those statements. At M1
they are caught by the statement check instead: `Holds`' body is pinned (`rfl`), XP5's exact form
is the control row "D6e RischResultK.Holds: notElementary claims nothing (XP5)", and XP8's form
(`invalidTower _ => True`) fails `Test/Adr39Statements.lean` at the `Holds` comparison (checked:
one error, line 780, `example : @C_RischResultK_Holds = …`). Debt: re-run XP5/XP8 (and XP7, XP10,
XP13) proofs-on at M2/M4 when their consumers merge.
**Listing (the lead, 2026-11-18):** XP5 and XP8 are listed in the spec's `prop_survivors` with that
reason, so the M1 record exits 0 (re-run below); at M2, `--strict-listings` flags the listing as
stale once M2's proofs catch them, and it is removed then.
**Re-targeted at the library (CLAUDE.md checklist item 8, harness rule 10; merged to `main` after
the M1 gate, 2026-11-18).** The spec `notes/decisions/0039-m1-mutants.json` now names, as `draft`,
the nine merged modules `Risch/Const/{LogK, Reader, RunK, StageK, RealK, SoundK, ModelK, DynSpecK,
TotalK}.lean` in dependency order (imports hoisted by the harness), and, as `tests`,
`Test/Bodies/Adr39M1.lean`: `Test/Adr39M1.lean` without its `import` line, since rule 10
refuses test files with imports (`run_tests.py` runs only `Test/*.lean` and `Test/Kernel/*.lean`,
so the copy is not run as a test). This copy is temporary (the lead, 2026-11-18): when the harness
accepts narrow imports, the spec names `Test/Adr39M1.lean` directly and the copy is deleted. It is
drift-checked: `scripts/test_adr39_statements.py` first asserts that it equals `Test/Adr39M1.lean`
without its header imports (1 positive, 6 negative controls: an edited body, the import kept, a
truncated body, a trailing newline, the test file changed under an unchanged body, an empty body;
also shown to reject an edited body on disk, at line 41). Run: "Adr39Statements negative control
passed (2 positive, 90 negative controls); M1 test body matches Test/Adr39M1.lean (1 positive, 6
negative drift controls)", 6m29s, exit 0. `Test/Adr39M1.lean` itself now imports
`Risch.Const.TotalK` instead of `Risch` (the lead), so it uses only the listed modules and their
dependencies and can be named directly once the harness allows it: compiles clean, 70.8 s, 4.0 GB
peak (was 95 s, 4.45 GB). All 25 patterns occur once in the assembled library text.

**First follow-up gate FAILED (record `notes/ci-runs/7cf4085ac5b35ac8e06755005ff0fbb473aee68d.md`,
kept per rule 12).** The copy was first committed as `notes/decisions/0039-m1-tests.lean`; the host
self-test `scripts/test_docs_only.sh` failed ("FAIL tripwire: scripts/test_adr39_statements.py
mentions a documentation path: 'notes'"), the container was not started, nothing was pushed. The
tripwire was right: a check reading a file under `notes/` lets a documentation-only merge change
what the gate checks. Resolution (the lead, option (a)): the copy moved to
`Test/Bodies/Adr39M1.lean` (a pure rename), the spec's `tests` and the drift check follow it;
`test_docs_only.sh` and the other rule-12 self-tests pass before re-gating.

Re-run (the record, on the library; no lock, nice 19):

```
$ nice -n 19 python3 scripts/mutate_common.py notes/decisions/0039-m1-mutants.json \
    --root ~/scratch/wt-adr39-m1 --strict-listings
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 2 #guard failures, 1 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 2 #guard failures, 2 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 2 #guard failures, 1 other errors -> caught
XM4 stepRunK drops the level's own logs: 4 #guard failures, 1 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 5 #guard failures, 1 other errors -> caught
XM6 baseRunK forgets the polynomial part: 6 #guard failures, 1 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 4 #guard failures, 2 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 2 other errors -> caught
XM9 checkOkK drops the root-sum check (v2, H-1): 1 #guard failures, 1 other errors -> caught
XM10 stepRunK reads a failed check of the stage's ok as no (v2, H-1): 7 #guard failures, 0 other errors -> caught
XM11 remK drops the log terms (v2, H-1): 3 #guard failures, 1 other errors -> caught
XM12 fracToConst skips the numerator-degree check (v2, M-2): 4 #guard failures, 4 other errors -> caught
XM13 TowerCheck.toK drops relations (v2, L-1): 2 #guard failures, 0 other errors -> caught
XM14 checkOkK's remainder ignores the root sums (v2, H-1): 10 #guard failures, 5 other errors -> caught
XM15 remK drops Dv₀ (v3, re-review L-3: the v₀ = 1/t forgery): 2 #guard failures, 2 other errors -> caught
summary: 15 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 5 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 6 other errors -> caught (proofs on)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 3 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 5 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 0 other errors -> survives (listed: M1 (the lead, 2026-11-18): RischResultK.Holds's consumers (rischK0_sound, RischResult.toK_holds; S10a/S10c) arrive at M2, so no M1 proof reads Holds; caught now by Test/Adr39Statements.lean's body pin of Holds (rfl; control row 'D6e RischResultK.Holds: notElementary claims nothing (XP5)'; XP8's form checked to fail at the Holds comparison). At M2, --strict-listings flags this listing as stale once M2's proofs catch it; remove it then.)
XP6 the q-instance LI swaps its arguments: 5 #guard failures, 2 other errors -> caught (proofs on)
XP8 RischResultK.Holds: invalidTower claims nothing (v2, L-1): 0 #guard failures, 0 other errors -> survives (listed: M1 (the lead, 2026-11-18): RischResultK.Holds's consumers (rischK0_sound, RischResult.toK_holds; S10a/S10c) arrive at M2, so no M1 proof reads Holds; caught now by Test/Adr39Statements.lean's body pin of Holds (rfl; control row 'D6e RischResultK.Holds: notElementary claims nothing (XP5)'; XP8's form checked to fail at the Holds comparison). At M2, --strict-listings flags this listing as stale once M2's proofs catch it; remove it then.)
XP9 the base stage's ok is checked against Dx = 0 (v2, H-1): 4 #guard failures, 1 other errors -> caught (proofs on)
XP11 logStageK_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
XP12 logStageK0_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 8 caught, 2 listed survivors, 0 unexplained survivors [], 0 stale listings []

real	39m10.323s
user	46m23.908s
sys	0m29.710s
exit 0
```

The same verdicts as the scratch-draft run above: 15/15 executable caught; proofs on, 8 caught
(XP2 among them), XP5 and XP8 survive as listed; no stale or orphan listings; **exit 0**.


**Copy removed (the lead, 2026-11-18): harness narrow imports.** With `mutate_common.py`'s
narrow-import support on `main` (`a2151075`: test files' imports hoisted, an import of a listed
module dropped, a downstream import a spec error), the spec names `Test/Adr39M1.lean` directly
(its only import, `Risch.Const.TotalK`, is a listed module); `Test/Bodies/Adr39M1.lean` is deleted
and the drift check removed from `scripts/test_adr39_statements.py` (restored to its text before
`c801419c`; trust base, reported). Re-run, no lock, nice 19: 15/15 executable caught; proofs on, 8
caught, XP5/XP8 listed survivors; 0 stale, 0 orphan listings; **exit 0**, 36m45s
(`~/scratch/adr39/m1mut/mutants_m1_direct.out`). The statement check: "Adr39Statements negative
control passed (2 positive, 90 negative controls)", 6m13s, exit 0.

### 15.6 M2 re-estimated at M1's 0.65× (the lead, 2026-11-18)

> Re-estimate M2's re-typed specs at 0.65× and record it in the ADR. If S2's projected total stays
> under trigger 1 (13,500), start M2 without waiting for me; if it crosses, stop and report.

**M2's work** (§14.3's M2 goals and §14.1's parameters): `LI` over `K₀` (`paramAns`, `pipeline`,
`reduceX` re-typed; its `Sound` and `Total` fields over `K₀`), S10a `rischK₀_sound`, S10c
`rischK₀_ofQ`, `RunParamsK.Total.run_int_or_no_of`, `RunParamsK.ofQ_sound`/`ofQ_total`,
`polyIntK_deriv`, and the `ConstSpan` tower check beside Tc2/Tc3 (Q3). `exists_realizationK` is
done (M1, §15.3).

**Re-typed specs: today's tower-typed lines on that path** (`wc -l` on `main` at `d4b4cf65`;
files typed over `Tower n`/`Lvl n`/`IsRegularTower`; the generic files `Pipeline`, `PipelineSpec`,
`PipelineTotal`, `PipeTotal`, `Stages`, `Chain`, `Liou`, `Witness`, `IppTotal`, `Reduce` and the
generic part of `RischSound` (`logStage_no`, `ippLoop_spec`, `stepRunG_no`) need no re-typing):

| today's file (or part) | lines | M2 item |
|---|---|---|
| `Run/LimIntX.lean` | 175 | `LI` over `K₀`; `limitedIntegrateX_no` (its `Sound` field) |
| `Run/ParamAns.lean` | 160 | `paramAns` over `K₀`, `paramAns_spec` |
| `Run/LimIntXSpec.lean` | 200 | `liSolve_const`, `limitedIntegrateX_sol` (`LI_sol_ok`) |
| `Run/ParamAnsTotal.lean` | 94 | `paramAns_isSome`, `limitedIntegrateX_ne_fail` (`LI_ne_fail`) |
| `Run/RunTotal.lean` | 65 | `run_int_or_no_of` |
| `Run/RischSound.lean`, `runX_no` (l. 370–397) | 28 | S10a's induction |
| `Tower/Uniqueness.lean` | 322 | `equivModel` over `K₀` (a realization is the model `MO C n` through `embK`) |
| `Tower/Invariance.lean`, `transfer_negative` | 17 | S10a's `no` carried to every realization |
| `Run/Headline.lean`, `rischP11a_sound` (l. 44–67) | 24 | S10a's assembly |
| **total** | **1,085** | |

At **0.65×**: **705** raw. M1's survey listed 9 files where the build touched 17 (§2.1's
"undercounts them"), so the upper end allows **+50%** for files not yet found: **705–1,060**.

**Composition and new pieces ((C), not re-typing):** the `ConstSpan` tower check beside Tc2/Tc3
300–700 (§6.1, unchanged); S10c (`runUW`'s log dispatch and the certificate at `ℚ`) 100–250;
`ofQ_sound`/`ofQ_total` from today's `ℚ` lemmas 150–350; S10a's glue (`Sound`'s fields to the
generic `stepRunG_no`, realizations to the model) 100–250; `polyIntK_deriv` 20–50: **670–1,600**.

**M2: 1,375–2,660** raw (§15.3: 1,550–3,400); **2,045–4,260** with the 2× on its (C) part
(ARCHITECTURE.md, the lead 2026-11-17).

**S2 projected total:** 5,042 + M2 1,375–2,660 + M3 400–1,000 + M4 550–1,250 + M5 300–600 =
**7,667–10,550** raw; with the 2× on M2's and M4's (C) parts (M4 850–1,950, §15.3):
**8,637–12,850**. **Below trigger 1 (13,500)**, with a 650-line (4.8%) margin at the top of the
factored range. **Stress case, recorded:** if M2 also overruns its factored upper bound as M1
overran its own (+44%, §15.3), M2 is ≈ 6,000 and the total ≈ 14,550, above 13,500. Trigger 1 counts
the running raw total, so it fires during M2 if that happens; M2's pilot trigger (2,400 raw at
`runX`'s first stage set, §6.2) and trigger 7 (150 lines re-proved in one stage) apply as before.

**Decision (per the lead's instruction above):** the projection stays under 13,500, so M2 starts.

## 16. M2 build record

### 16.1 The lead's decisions (2026-11-18)

> Re-estimate M2's re-typed specs at 0.65× and record it in the ADR. If S2's projected total stays
> under trigger 1 (13,500), start M2 without waiting for me; if it crosses, stop and report.

(§15.6: projected 8,637–12,850 with the factors; M2 started.) At M2's last items (stop for a
decision: `paramAns` and `limitedIntegrateX` are signed off, ADR 0005 Appendix H v5, so §14.1's
"re-types … in place" is excluded by trigger 4):

> LI over K₀: Copies, untrusted (Recommended). Tower check: Same as LI (Recommended).

So `LI` over `K₀` and the `ConstSpan` tower check are **untrusted parameter implementations** beside
today's code, not signed-off definitions: S10's statements quantify over the parameters, and the
`Sound`/`Total` fields they discharge are proved as theorems.

### 16.2 What was built (raw Lean lines, as §15.2 counts them)

| file | lines | content |
|---|---|---|
| `Risch/Const/StatementsK.lean` | 331 | Appendix C's `Statements` section verbatim (`RunParamsK.Sound`, `Total`, S10a–S10c and the proved-from-goals lemmas); **S10a, S10c, `run_int_or_no_of`, `ofQ_sound`, `ofQ_total`, `polyIntK_deriv` proved** |
| `Risch/Const/IntCheckK.lean` | 284 | `IntCheck`/`RunTotal` re-typed: `rootOkC_map`, `contribK_map`, `checkOkK_eq`, `stepRunK_int`, `runXK_int_or_no_aux` |
| `Risch/Const/OfQK.lean` | 92 | `runUW_logTower` (S10c's dispatch); `Total`'s fields at `ℚ` |
| `Risch/Const/UniqK.lean` | 296 | every realization over `K₀` is the model: `LvlK.mem_of_gens`, the generators' independence over `K₀`, S12 over `K₀` (`RealizationK.algebraicIndependent`), `RealizationK.equivModel`, `transfer_negativeK` |
| `Risch/Const/RunNoK.lean` | 237 | `runX_no` re-typed: `MOK_log_not_deriv`, `down_iffK`, `checkOkK_elem` (with M1's `contribK_sound`), `runXK_no_model` |
| `Risch/Const/OfQSoundK.lean` | 68 | `embK_ofQ`, `MDK_ofQ` (at `ℚ` the model over `K₀` is today's), `LI_no_transfer` |
| `Risch/Const/LIK.lean` | 388 | **`LI` over `K₀` (untrusted)**: `paramAnsK`, `limitedIntegrateXK` (`solveArr`), `solveArr_inl_mem`, their spec/totality/`no`/`sol`; `Sound.LI_no`, `Total.LI_ne_fail`, `Total.LI_sol_ok` in their shapes |
| `Risch/Const/CheckSpanK.lean` | 526 | **the tower check over `ConstSpan` (Q3, untrusted)**: `flatQS` (level 0 in each row's own frame), `spanQS`, `stepCheckS`, `checkTowerS`; `flatQS_spec` (K1), `spanQS_spec` (K2), ADR 0018's support lemmas and K4–K7 copied without the unused `ConstCoords` instance; `checkTowerS_ne_failed`; the check's `Sound`/`Total` fields |
| `Test/Adr39M2.lean` | 175 | §16.4 |
| **M2** | **2,397** | §15.6 estimate 1,375–2,660 |

**Triggers.** S2's running total is 5,042 + 2,397 = **7,439** raw (trigger 1: 13,500). M2's pilot
trigger (2,400 raw at `runX`'s first stage set, §6.2): the first stage set (the six goals) was done
at 1,314; M2 as a whole is 2,397, 3 lines under 2,400 even on that reading. Trigger 7 (150 lines
re-proved because a rational-constant hypothesis is replaced): `UniqK` re-types today's uniqueness
(its one rational-constant site, `linearIndependent_constants_of_rat`, is M1's
`linearIndependent_constantsK` argument, 22 lines); `CheckSpanK` replaces `ConstCoords`, not a
rational-constant hypothesis, and re-proves about 80 lines (the frame lemma and K1's level 0), the
rest being copies without an unused instance. **Projection:** 7,439 + M3 400–1,000 + M4 550–1,250 +
M5 300–600 = **8,689–10,289** raw (**8,989–10,989** with the 2× on M4's (C) part).

### 16.3 Statuses

All of M2's goals in §14.3 are proved (S10a, S10c, `run_int_or_no_of`, `ofQ_sound`, `ofQ_total`,
`polyIntK_deriv`; `exists_realizationK` at M1). With `run_int_or_no` and S10b (proved from them),
S10 holds for any parameters satisfying `Sound`/`Total`; at `ℚ` today's satisfy both (non-vacuity),
and at `K₀ ≠ ℚ` `dyn`'s stages (M1) with `limitedIntegrateXK` and `checkTowerS` satisfy `Total`'s and
the `LI`/check fields of `Sound` (proved here); `Sound.stage_no` for `dyn`'s stage over `K₀ ≠ ℚ` is
not an M2 goal (M5's examples over `K₀ ≠ ℚ` cite their answers through it: recorded for M5).

**M5's scope (the lead, 2026-11-19):** no `notElementary` answer over a constant field `K₀ ≠ ℚ` is
reported (in M5's corpus, examples or this ADR's claims) until `Sound.stage_no` for `dyn`'s stage
over `K₀` is proved. Until then S10a covers `notElementary` over `K₀ ≠ ℚ` only for parameters whose
`Sound` is proved, which `dyn`'s stages are not; `integral` and `invalidTower` answers over `K₀ ≠ ℚ`
are unaffected (`Total`'s fields and `Sound`'s `LI`/check fields are proved for them, §16.3).
`Test/Adr39M2.lean`'s two `notElementary` guards over `ℚ(c)` test the executable run only and are
not reported as answers.
Remaining S2 goals: S11 and `F5Model.ofRealizationK` (M4), S2/S3/S7/S12 per Part 1.

**M3 deferred to S2b (the lead, 2026-11-19).** M3 (O0c, the constant level `K₀ ⊗ ℚ[z]/(m)`) has no
consumer under scope (b): root sums stay implicit (Q4, Q5), so no log-tower answer needs an
explicit algebraic constant. It moves to S2b, where N4's trig entries (`e^{ix}`, `i` in `QF`/`NF`)
consume it. **A second consumer is recorded:** the conditional-Schanuel follow-up (F5, revised),
which needs algebraic constants over `ℚ(c)` (e.g. `log 2` with `√2`); O0c is to be designed for
both. Facts gathered for the design (2026-11-19, before the decision): ADR 0034 §6.1 fixes O0c's
presentations as `(m : Poly ℚ) × IrrCert m`; `k ⊗ ℚ[z]/(m)` is a field over `ℚ` (today's `NF`) and
over `QT k` (ℚ is algebraically closed in `ℚ(c)`: Mathlib's
`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` with an evaluation at `c = 0`), but
not in general over `NF P` (`z² − 2` over `ℚ(√2)`). M3's re-estimate from M0–M2's actuals (7,439
raw against midpoints 5,250, 1.42×) was 1,000–1,400 raw, above its 400–1,000 row; it is S2b's.

**S2 re-projected without M3:** 7,439 + M4 550–1,250 + M5 300–600 = **8,289–9,289** raw
(**8,589–9,989** with the 2× on M4's (C) part); trigger 1 is 13,500.

### 16.4 Tests and checks

`Test/Adr39M2.lean` (86.8 s, 4.08 GB peak; 64.7 s, 4.07 GB after 7b8837ad): S10c's evidence (`(risch T f).toK` against `rischK₀
ofQ checkQ`, regular and irregular towers, a non-vacuity control); `LI` over `ℚ(c)(x)` (checked
`sol`, `no`, the coefficient `c` itself; the same kinds as `limitedIntegrateX` at `ℚ`);
`checkTowerS` over `ℚ(c)` (regular log and exp towers; the relation `log(cx) − log x`; agrees with
`checkQ` at `ℚ`); the run over `ℚ(c)` with `dyn`'s stages, `limitedIntegrateXK`, `checkTowerS`
(`integral` with checked certificates, `notElementary`, `invalidTower`); review P2's `Sound` control
(moved with `Sound`): `lyingLI` makes the run answer `notElementary` on `∫ (log x + 1)`, and
`not_sound_P2` is proved.

Statement check (checklist item 14, pinned in this merge): M2's 13 signed-off statements (copies,
`type_of%`, `#same_binders`), `RunParamsK.Sound`/`Total` by their 9 fields' types, `RischResult.toK`
by a body copy; 23 new negative-control rows, each failing only at its own comparison (checked one
by one); one M1 row lengthened by a line to stay unique. "Adr39Statements negative control passed
(2 positive, 113 negative controls)", 10m39s; the file alone 5.6 s, 4.52 GB.

`lake build` (4,724 jobs), `check_axioms.sh` (the three standard axioms only; S10a–S10c,
`ofQ_sound`, `ofQ_total`, `run_int_or_no_of`, `polyIntK_deriv` listed), `check_imports.py`:
at 7b8837ad (2026-11-18): "Build completed successfully (4724 jobs)"; "axiom audit passed
(22037 declarations, 25 CompPoly bridge declarations)"; "import check passed (771 files under
Risch/, all imported)"; `check_lemma_map.py`: "lemma-map check passed (270 proved rows, 24
superseded rows, 22 headlines checked, 556 signed-off statements checked (2 exempt), 0 warnings, 1
external names checked)", and the `--text-only` run passed with the same counts.

### 16.5 Mutation run (M2's spec)

`notes/decisions/0039-m2-mutants.json`: the draft is M1's nine modules and M2's eight (harness
rule 10), the tests `Test/Adr39M1.lean` and `Test/Adr39M2.lean` (narrow imports); M1's 25 mutants,
XP7 and XP13 (deferred at M1, their consumers now merged), five new executable mutants on `LI` over
`K₀` and `checkTowerS` (XM16–XM20) and three proofs-on mutants on `Sound` (XP14–XP16); XP5/XP8 are
no longer listed (`prop_survivors` empty): S10a's proof reads `Holds`. XP10 (`F5Model`) stays M4's.

The first run (2026-11-18) stopped at BASE (exit 2, five `universe u already declared`): the
concatenated draft needs each module to close its namespace and scope its universes; fixed in
5f7701b0 (`end Risch.S2` in `StatementsK.lean`, `ModelK.lean`'s `universe u` inside its
namespace; no declaration changed). The second run caught XM1–XM19, then stopped (exit 1) on
XM20: with `checkTowerS` answering `regular` on every tower, the guard
`rischK₀ Pc checkTowerS TbadC … == "invalidTower"` ran the integrator on the irregular tower and
did not finish within the harness's 1800 s compile limit, and `mutate_common.py` exits on the
`TimeoutExpired` instead of reporting the mutant (no record, no table; noted for the lead, not
changed: the harness is trust base). The guard now tests the check's answer first (7b8837ad:
`kindCk (checkTowerS TbadC) == "relation" && …`, same expectations; the test 64.7 s, 4.07 GB
peak); XM20 alone then: caught, 3 `#guard` failures, exit 0 (4m17s). The full run:

`nice -n 19 python3 -u scripts/mutate_common.py notes/decisions/0039-m2-mutants.json --root ~/scratch/wt-adr39-m2 --strict-listings` at 7b8837ad, no lock (2026-11-18/19):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
XM1 checkTowerIntegralK drops the coefficient-nonzero check: 2 #guard failures, 2 other errors -> caught
XM2 checkTowerIntegralK drops the log coefficients: 2 #guard failures, 3 other errors -> caught
XM3 checkTowerIntegralK drops the log-argument-nonzero check: 2 #guard failures, 2 other errors -> caught
XM4 stepRunK drops the level's own logs: 5 #guard failures, 7 other errors -> caught
XM5 stepRunK reads IPP's no as an internal error: 8 #guard failures, 2 other errors -> caught
XM6 baseRunK forgets the polynomial part: 8 #guard failures, 2 other errors -> caught
XM7 the q-instance stage uses Du instead of Du/u: 6 #guard failures, 8 other errors -> caught
XM8 runXK answers no on an exp step: 1 #guard failures, 4 other errors -> caught
XM9 checkOkK drops the root-sum check (v2, H-1): 1 #guard failures, 2 other errors -> caught
XM10 stepRunK reads a failed check of the stage's ok as no (v2, H-1): 7 #guard failures, 1 other errors -> caught
XM11 remK drops the log terms (v2, H-1): 5 #guard failures, 2 other errors -> caught
XM12 fracToConst skips the numerator-degree check (v2, M-2): 4 #guard failures, 4 other errors -> caught
XM13 TowerCheck.toK drops relations (v2, L-1): 5 #guard failures, 2 other errors -> caught
XM14 checkOkK's remainder ignores the root sums (v2, H-1): 14 #guard failures, 6 other errors -> caught
XM15 remK drops Dv₀ (v3, re-review L-3: the v₀ = 1/t forgery): 2 #guard failures, 3 other errors -> caught
XM16 limitedIntegrateXK reads the inconsistency as a failure (M2): 5 #guard failures, 1 other errors -> caught
XM17 limitedIntegrateXK drops b (M2): 2 #guard failures, 1 other errors -> caught
XM18 paramAnsK's base oracle fails (M2): 11 #guard failures, 2 other errors -> caught
XM19 flatQS reads no frame coordinates (M2): 11 #guard failures, 1 other errors -> caught
XM20 checkTowerS skips the step check (M2): 3 #guard failures, 2 other errors -> caught
summary: 20 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
XP1 ToConstLawful drops completeness: 0 #guard failures, 5 other errors -> caught (proofs on)
XP2 FactorProducer.ofQ proposes no roots (not today's path): 0 #guard failures, 6 other errors -> caught (proofs on)
XP3 checkTowerIntegralK accepts every root sum: 0 #guard failures, 4 other errors -> caught (proofs on)
XP4 RealizationK.toK-incompatible: realizations over K0 drop the constant map's compatibility: 0 #guard failures, 10 other errors -> caught (proofs on)
XP5 RischResultK.Holds: notElementary claims nothing: 0 #guard failures, 2 other errors -> caught (proofs on)
XP6 the q-instance LI swaps its arguments: 7 #guard failures, 5 other errors -> caught (proofs on)
XP8 RischResultK.Holds: invalidTower claims nothing (v2, L-1): 0 #guard failures, 2 other errors -> caught (proofs on)
XP9 the base stage's ok is checked against Dx = 0 (v2, H-1): 8 #guard failures, 2 other errors -> caught (proofs on)
XP11 logStageK_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 2 other errors -> caught (proofs on)
XP12 logStageK0_dyn_ok drops the nonzero-logs conjunct (v3, re-review L-1): 0 #guard failures, 2 other errors -> caught (proofs on)
XP7 Sound.LI_no claims nothing (v2, H-2: P2 must fail Sound): 0 #guard failures, 3 other errors -> caught (proofs on)
XP13 Total.LI_sol_ok claims nothing (v3, re-review L-2): 0 #guard failures, 2 other errors -> caught (proofs on)
XP14 Sound.check_regular claims nothing (M2): 0 #guard failures, 3 other errors -> caught (proofs on)
XP15 Sound.stage_no claims nothing (M2): 0 #guard failures, 2 other errors -> caught (proofs on)
XP16 Sound.check_relation claims nothing (M2): 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 15 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []

real	88m41.184s
user	103m39.543s
sys	0m45.103s
exit 0
```

All 20 executable and 15 proofs-on mutants caught; XP5 and XP8 (survivors at M1, listed then) are now caught by S10a's proof, so `prop_survivors` is empty and `--strict-listings` reports no stale listing.

## 17. M4 build record

### 17.1 The lead's decisions (2026-11-19)

After M2's merge (`55d49061`, record `381f4524`): (1) timed-out mutants get their own category in
`mutate_common.py`, not counted as caught (the main session's harness fix; not this branch);
(2) M5's scope: no `notElementary` over `K₀ ≠ ℚ` reported until `Sound.stage_no` for `dyn`'s stage
is proved (§16.3); (3) the M1 spec re-pointed at `Test/Adr39M1.lean` and the `Test/Bodies` copy
deleted: already on `main` (`f4fbd6bd`, merged in `12c47f5d`, record `05b74267`), nothing left to
do; (4) M3 deferred to S2b (§16.3); (5) M4 under triggers 1, 2 and 7.

### 17.2 What was built (raw Lean lines, as §15.2 counts them)

| file | lines | content |
|---|---|---|
| `Risch/Const/EvalQT.lean` | 75 | **S7** `evalQT_exists`: `QT k ≃ₐ[ℚ] ℚ(γ)` by `algEquivOfIndep` (the indeterminates are the level's generators, `cvar_eq_gens`; independent and generating), then `ℚ(γ) ⊆ C`; `exists_realizationK_QT` (Appendix C's proof) |
| `Risch/Const/F5K.lean` | 304 | `F5Model` (Appendix C verbatim); `MOgens`, `embK_gens`, **`MO_gens_indep`** (the model's generators are independent over `C` with no regularity); `QT.ringHom_ext`; `F5Model.exists_realizationK` (the substitution exists and is a `RealizationK`: the model through `embK` at S7's `κ`, then `algHomOfIndep` into `L`; `eqns` by `deriv_eq_of_adjoin`), `F5Model.subst_unique`; **S11** `notElem_transfer_indep` (S10a on that realization); **F5's bridge** `F5Model.ofRealizationK`; `exists_F5Model` (Appendix C's proof) |
| `Test/Adr39M4.lean` | 214 | §17.4 |
| **M4** | **593** | estimate 550–1,250 (§15.3; 850–1,950 with the 2× on its (C) part) |

**Triggers.** S2's running total is 7,439 + 593 = **8,032** raw (trigger 1: 13,500). Trigger 2
(M2's pilot) does not apply to M4. Trigger 7: no rational-constant hypothesis was replaced; nothing
re-proved. **Projection:** 8,032 + M5 300–600 = **8,332–8,632** raw (M3 is S2b's).

**Why M4 came in at the low end.** (1) The descent budgeted for the bridge (§6.1 v3.2, +400–900;
§15.3, +250–550) was already done: `gen_indep` is `RealizationK.algebraicIndependent` (M2's
`UniqK`, S12 over `K₀`), which holds on every regular tower over any `K₀`, `QT k` included. (2) S11
needs no regularity: the model's generators are the `RatFunc.X`s, independent over `C` outright
(`MO_gens_indep`), so `algHomOfIndep` builds the substitution from `gen_indep` alone.

### 17.3 Statuses and findings

All of M4's goals are proved: S7, `exists_realizationK_QT`, S11, `F5Model.ofRealizationK`,
`exists_F5Model`. With M0–M2's, **every goal of Parts 1 and 2 is proved**; M5 (corpus, examples,
timing) remains, under §16.3's scope. Findings:

- **The bridge does not use `hT`** (kept, as signed off; the linter is silenced for that
  declaration only): `gen_indep`, `eqns`, `top` hold for a realization of any regular tower, exp
  steps included. S11 itself stays log-only through S10a.
- **`hreg` is necessary** (§14.11 L-3's control, now proved; `Test/Adr39M4.lean`): on
  `ℚ(c)(x)(log x)(log x)` no `F5Model` exists over any `(C, L)`, since its substitution is a
  realization (`F5Model.exists_realizationK`) in which the new constant `t₂ − t₁` lands in `C`,
  against `gen_indep`; at `(C0, γ0)` every other hypothesis of `exists_F5Model` holds.
- **`QT 1` runs are slow when interpreted** (measured 2026-11-19, one file per guard, net of a
  6 s import): at the base 2–46 s (the root sum `1/(x² − c₁c₂)` 46 s); the check on a regular
  two-log tower 24 s; at a log level 130 s to over 240 s (five integrands: 130, 131, 225, 225 s and
  over 240 s); the check on irregular towers 179 s (`log(c₁x), log(c₂x)`) and over 240 s
  (`log(c₁x), log x`), the run on the first over 240 s. `Test/Adr39M4.lean` keeps the base and the regular checks; log-level and
  irregular runs are tested over `QT 0` (`Test/Adr39M2.lean`). For M5's timing item.

### 17.4 Tests and checks

`Test/Adr39M4.lean` (140.8 s, 4.08 GB peak): Appendix D's permanent controls verbatim
(`degen_v2_fields`, `degen_not_gen_indep`, `F5Model_C0_empty`); `F5Model_irregular_empty` and
`exists_F5Model_needs_hreg`; S7's positive control at `(C0, γ0)` beside S8–S8c; over
`QT 1 = ℚ(c₁, c₂)`: the indeterminates distinct and not rational, `checkTowerS` `regular` on
`log(c₁x)`, `log(c₁x), log(x + c₁)`, `exp(c₁c₂x)`, and `integral` with checked certificates for
`c₁/(x + c₂)`, `c₁c₂x`, `1/(x² − c₁c₂)`.

Statement check (checklist item 14, pinned in this merge): the five M4 statements (copies,
`type_of%`, `#same_binders`), `F5Model` by its seven fields' types and `F5Model.mk`'s; 13 new
negative-control rows, each failing only at its own comparison (checked one by one). "Adr39Statements
negative control passed (2 positive, 126 negative controls)", 9m10s; the file alone 4.0 s, 4.53 GB.

`lake build`, `check_axioms.sh`, `check_imports.py`, `check_lemma_map.py` at 8cfbeb52
(2026-11-19): "Build completed successfully (4727 jobs)"; "axiom audit passed (22149 declarations,
25 CompPoly bridge declarations)"; "import check passed (774 files under Risch/, all imported)";
"lemma-map check passed (275 proved rows, 24 superseded rows, 22 headlines checked, 572 signed-off
statements checked (2 exempt), 0 warnings, 1 external names checked)", and the `--text-only` run
passed with the same counts (row RISCH-0039-4 added).

### 17.5 Mutation run (M4's spec)

`notes/decisions/0039-m4-mutants.json`: the draft is M2's 17 modules and M4's two (harness rule 10),
the test `Test/Adr39M4.lean`; five proofs-on mutants on `F5Model`: XP10 (`gen_indep` dropped; M4's
since Part 2) and XP17–XP20 (`eqns`, `constants`, `top`, `const` claiming nothing). M4 adds no
executable code and changes none of M1/M2's modules, whose 20 executable and 15 proofs-on mutants
are M2's spec's (§16.5).

`nice -n 19 python3 -u scripts/mutate_common.py notes/decisions/0039-m4-mutants.json --root ~/scratch/wt-adr39-m2 --strict-listings` at 8cfbeb52, no lock (2026-11-19):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
XP10 F5Model drops gen_indep (v3, re-review H-1: degen must fail to be an F5Model): 0 #guard failures, 6 other errors -> caught (proofs on)
XP17 F5Model.eqns claims nothing (M4): 0 #guard failures, 2 other errors -> caught (proofs on)
XP18 F5Model.constants claims nothing (M4): 0 #guard failures, 2 other errors -> caught (proofs on)
XP19 F5Model.top claims nothing (M4): 0 #guard failures, 3 other errors -> caught (proofs on)
XP20 F5Model.const claims nothing (M4): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 5 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []

real	12m50.305s
user	15m35.702s
sys	0m8.204s
exit 0
```

All five proofs-on mutants caught; XP10, deferred to M4 since Part 2, is paid.

## 18. M5 build record (S2's final milestone)

### 18.1 The lead's decisions (2026-11-19)

M5 starts with `Sound.stage_no` for `dyn`'s stage: estimate it, prove it if it fits under trigger 1
(else stop and report), so that M5 can report `notElementary` over `K₀ ≠ ℚ` (§16.3's scope). Then
M5 as planned: P10's 57 entries (equal to `risch` at `ℚ`; the `ℚ` instance within 10% of today's
time, trigger 5); examples over `NF`, `QF`, `BQ` and `ℚ(c)` sized from §17.3's `QT 1` costs; every
certificate re-checked; a perturbed-implementation control. At trigger 5 (§18.4): profile for up to
an hour without editing signed-off bodies; if the cause is the signed-off design, amend trigger 5
with the measured overhead and finish M5 (the lead, 2026-11-19).

### 18.2 What was built (raw Lean lines, as §15.2 counts them)

| file | lines | content |
|---|---|---|
| `Risch/Run/RischSound.lean` | +22 (−4) | `logStage_no` split: its residue argument is now `logStage_no_of_cond` (the `no` exit's condition `0 < natDegree ∧ monicConstB (rtResultantM …) = false`, for any `η₀` with the model's hypotheses); `logStage_no`'s statement is unchanged and is a wrapper (via `logStage_no_cond`) |
| `Risch/Const/StageNoK.lean` | 94 | `logStageK_no_cond` (the `no` exit of `logStageK` is that condition); **`RunParamsK.ofFP_stage_no`** (`Sound.stage_no` for **every** `ofFP` parameter set: the condition, then `logStage_no_of_cond` in the model (`embK`, `MOK_log_noNewConstants`, `constantsAlgClosed_MOK`), then `transfer_negativeK`); **`RunParamsK.dyn_sound`**: `dyn`'s parameters are `Sound` with `checkTowerS` |
| `Test/Adr39M5a.lean` | 77 | §18.3 (`QF 2`) |
| `Test/Adr39M5b.lean` | 74 | §18.3 (`NF (z⁴+1)`) |
| `Test/Adr39M5c.lean` | 71 | §18.3 (`BQ (−1) 2`) |
| `Test/Adr39M5d.lean` | 67 | §18.3 (`QT 0`, `QT 1` at the base) |
| `Scripts/SpecCorpus.lean` | +87 (−2) | opt-in paths `k0`, `k0pert` (§18.4) and the profiling mode `k0prof` (§18.5) |
| **M5** | **492** | estimate 300–600 (§6); `stage_no` 116 against its estimate 80–150; the tests' split (§18.3) added 106 (each file repeats the shared setup) |

(`Risch.lean`'s import line is not counted, as before; `scripts/run_constcorpus.py` is Python.)

**Triggers.** S2's running total is 8,032 + 492 = **8,524** raw (trigger 1: 13,500). Trigger 7:
no rational-constant hypothesis replaced, nothing re-proved (the split moves `logStage_no`'s proof).
Trigger 4: no signed-off body edited (`logStage_no`'s statement unchanged; `logStageK`, `stepRunK`,
`baseRunK` untouched). Trigger 5 fired and is amended (§6, §18.5).

**Why `stage_no` was small.** The model already had every hypothesis of today's `logStage_no`
proof at a log level over `K₀` (`MOK_log_noNewConstants`, `constantsAlgClosed_MOK`, M1–M2), and
`logStageK`'s `no` exit tests the same condition as today's, so the residue argument transfers
unchanged once split off from `logStage`'s own unfolding.

### 18.3 Statuses and examples

**Every goal of S2 (without M3) is proved**, and §16.3's scope restriction is lifted: since
`dyn_sound`, S10a covers `notElementary` over `K₀ ≠ ℚ` with `dyn`'s parameters; standard axioms only.
`Test/Adr39M2.lean`'s two `notElementary` guards over `ℚ(c)` (executable-only until now, §16.3)
are covered by it too.

Examples (`dyn`'s parameters `PD`, `checkTowerS`; each file instantiates `RunParamsK.Sound.{0}
(PD K₀) checkTowerS := RunParamsK.dyn_sound` for its fields; `ans` re-checks every `integral`
certificate by `checkTowerIntegralK` and answers `BADCERT` otherwise):

| field | integral | notElementary | invalidTower | perturbed |
|---|---|---|---|---|
| `QF 2 = ℚ(√2)` | `√2/x`, `1/(x²−2)`, `1/(x²+1)`, `√2/(x log x)` | `1/log x` | `log x, log(√2x)` | `√2/(x log x)` → `notElementary` |
| `BQ (−1) 2 = ℚ(i, √2)` | `i/x`, `1/(x²+1)`, `√2/(x²−2)`, `i/(x log x)` | `1/log x` | | |
| `NF (z⁴+1) = ℚ(ζ₈)` (cert c8) | `ζ/x`, `1/(x⁴+1)`, `ζ/(x log x)` | `1/log x` | | `ζ/(x log x)` → `notElementary` |
| `QT 0 = ℚ(c)` | `c/x`, `c/(x log x)` | `1/log x` | | |
| `QT 1 = ℚ(c₁, c₂)` | `c₁c₂x` (base) | | | |

`QT 1` is at the base only (§17.3: its log-level runs take 130 s to over 240 s interpreted).
`Test/Adr39M5a.lean` 107.3 s, 4.15 GB peak; `Test/Adr39M5b.lean` 124.9 s, 4.32 GB (one 226 s file
split under `run_tests.py`'s 300 s default). **Split again into four files (the lead, 2026-11-20)**
after gate record `c603643e` (Busy: yes, mean 17.8 busy cores) timed both out at 300 s; the earlier
gate `4aeeb376` had them at 270.7 s and 290.3 s. Each file now holds one field (`a`: `QF 2`; `b`:
`NF`; `c`: `BQ`; `d`: `QT`), with the same guards (21 in all) and the shared setup repeated. Under the
lock on a quiet machine (load about 2; `/usr/bin/time`, `lake env lean`): `a` 48.8 s, `b` 69.6 s,
`c` 58.4 s, `d` 50.5 s; 4.13–4.31 GB peak. The mutation spec (`0039-m5-mutants.json`) lists all four. **Negative control:** in a probe copy with `PD`
replaced by the perturbed parameters, the honest guards fail (2 guards in part a, the log-level
integrals), so the guards can fail.

### 18.4 Corpus (P10's 57 entries; correctness, no lock)

`scripts/run_constcorpus.py` (selftest: 2 honest, 7 negative controls, passed) runs
`.lake/build/bin/speccorpus corpus/explog.json ID {risch,k0,k0pert}` per entry (nice 19, 300 s,
6144 MB): `k0` is `rischK₀ RunParamsK.ofQ checkQ`, its certificate checked by
`checkTowerIntegralK` and compared with `(risch T f).toK`, verdict **and** certificate (S10c, by
`sameK`); `k0pert` is the same with every log stage answering `no`. Output
(`corpus/CONSTCORPUS.md`, `corpus/constcorpus_results.json`):

```
| entries | k0 = risch (verdict and certificate) | integral | notElementary |
|---|---|---|---|
| 57 | 57 | 40 | 17 |

integral certificates re-checked: 80
perturbation changed 38 verdicts: H-nested-log, H-repeated-pole-log, S-prim-log, S-ri-logxx, S-ri-logsqrt, R-log-166, R-log-269, R-log-271, R-log-274, R-log-278, R-log-280, R-log-283, R-log-284, R-log-286, R-log-290, R-log-435, R-log-449, R-log-451, R-log-452, R-log-453, R-log-476, R-log-484, R-log-486, R-log-487, R-log-488, R-log-489, R-log-511, R-log-513, R-log-514, R-log-515, R-log-518, R-log-532, R-log-534, R-log-535, R-log-537, R-log-567, R-log-570, R-log-576
problems: 0
exit 0
```

(80 = 40 `risch` and 40 `k0` certificates.) M5's §6 row also named N4's 26 trig entries: they need
O0c (M3), deferred to S2b with it (§16.3).

### 18.5 Timing (trigger 5) and the profile

`run_constcorpus.py --time`, under the lock (`flock … timeout`), one process at a time, `risch` and
`k0` alternated, 5 reps, sums of per-entry medians (`corpus/constcorpus_timing_run1.json`,
`corpus/constcorpus_timing.json`):

| run | `risch` | `k0` | ratio |
|---|---|---|---|
| 1 | 5,616.4 ms | 6,210.9 ms | 1.106 |
| 2 | 5,613.2 ms | 6,196.8 ms | 1.104 |

Per-entry median ratio 1.13–1.14; on entries over 5 ms up to 1.32 (R-log-541, R-log-527); the
slowest entry, R-log-518 (1.7 s), 1.00. **Trigger 5 fired; M5 stopped and reported.**

**Profile** (the lead: up to an hour, no signed-off body edited). `speccorpus … k0prof` times each
component alone (median of 5), under the lock, on six mid-sized entries and R-log-518
(`corpus/constcorpus_profile.jsonl`; ms):

| entry | n | `runUW combFam` | `runX` | `(runX).toC` | `runXK ofQ` | gap | `checkOkK` (top level) | `rCert` | `kCert` | `checkTower` | `checkQ` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| H-nested-log | 2 | 274.3 | 277.1 | 275.4 | 394.1 | 116.9 | 117.7 | 106.2 | 108.4 | 4.2 | 4.2 |
| R-log-280 | 2 | 416.7 | 416.5 | 416.9 | 489.2 | 72.7 | 70.7 | 53.7 | 54.6 | 4.2 | 4.2 |
| S-prim-logloglog | 2 | 312.0 | 310.9 | 309.0 | 371.8 | 60.9 | 66.2 | 0.0 | 0.0 | 4.2 | 4.2 |
| R-log-278 | 1 | 184.0 | 185.8 | 185.7 | 232.6 | 46.9 | 54.4 | 44.3 | 44.2 | 0.0 | 0.0 |
| R-log-514 | 1 | 146.9 | 146.3 | 146.3 | 184.4 | 38.1 | 42.4 | 34.4 | 34.3 | 0.0 | 0.0 |
| R-log-271 | 1 | 53.0 | 52.8 | 53.1 | 65.3 | 12.5 | 12.7 | 10.2 | 10.3 | 0.0 | 0.0 |
| R-log-518 | 1 | 1677.2 | 1682.0 | 1691.7 | 1713.8 | 31.8 | 3.6 | 2.9 | 2.9 | 0.0 | 0.0 |

(gap = `runXK ofQ` − `runX`; R-log-518's gap is noise at 1.7 s: −1.3 ms in the first profile run.)
The tower checks, the certificate checkers and the `toC` conversions cost the same on both paths,
and today's `runUW combFam` equals `runX` on these log towers. The whole gap is `runXK` against
`runX`, and `checkOkK` on the top level's `ok` alone accounts for it: H-1's design (§14, review v2
H-1) has the run re-check each stage's `ok` and recompute the remainder `p` (`stepRunK`,
`baseRunK`) rather than trust it, while today's `stepRunG` uses the `p` that `logStage`'s own tail
check already computed. That is in signed-off bodies, so there is no cheap fix outside them.

**Trigger 5 amended (the lead, 2026-11-19; §6):** the measured overhead is allowed, with that
reason. `ℚ` users keep today's `risch`, proved equal (`runXK_ofQ`, S10c; 57/57 above), so the
overhead applies only where `K₀ ≠ ℚ`, where no faster run exists.

### 18.6 Mutation run (M5's spec)

`notes/decisions/0039-m5-mutants.json`: the draft is M4's 19 modules and `StageNoK.lean` (harness
rule 10), the tests `Test/Adr39M5a.lean` and `Test/Adr39M5b.lean`; one executable mutant XM21 and its
proofs-on twin XP21: `logStageK`'s `no` exit ignores the resultant test (`monicConstB`), so the stage
answers `no` whenever the residue polynomial has positive degree. M1–M4's mutants are their specs'
(§15.5, §16.5, §17.5); M5 changes none of their modules' code.

A first run at 951fb1a3 stopped at BASE (exit 2, 65 errors): harness rule 12 (748fda89) cut
statements whose type contains `letI … :=` at that `:=` (42 cuts). The main session's parser fix
(`6b2537bb`, merged into the branch at 350724a9) resolves it; the re-run:

`nice -n 19 python3 -u scripts/mutate_common.py notes/decisions/0039-m5-mutants.json --root ~/scratch/wt-adr39-m2 --strict-listings` at 350724a9, no lock (2026-11-19):

```
proofs sorried (rule 12): 190; kept: ['psListK_ofQ (equations)', 'lvlToConst_lawful_aux (equations)', 'lvlToConst_ofQ (equations)', 'runXK_ofQ (equations)', 'dynRemK_ofQ (equations)', 'dynGcdK_ofQ (equations)', 'mapM_map_ofQ (equations)', 'rootSumsBK_ofQ (equations)', 'length_psListK (equations)', 'psListK_spec (equations)', 'embK_D (equations)', 'MDK_algC (equations)', 'embK_cst (equations)', 'embK_gen (equations)', 'LvlK.eq_cst_of_isAlgebraic (equations)', 'dynRem_splitK (equations)', 'dynGcd_splitK (equations)', 'rootSumsB_prod_auxK (equations)', 'dynRem_specK (equations)', 'dynGcd_spec_auxK (equations)', 'dynRem_total_genK (equations)', 'dynGcd_total_genK (equations)', 'dynGcd_gcd_redK (equations)', 'rootSumsB_leafK (equations)', 'rootSumsB_leaf_dvdK (equations)', 'sum_roots_prodK (equations)', 'runXK_int_or_no_aux (equations)', 'runUW_logTower (equations)', 'LvlK.mem_of_gens (equations)', 'LvlK.algebraicIndependent_gens (equations)', 'runXK_no_model (equations)', 'embK_ofQ (equations)', 'MDK_ofQ (equations)', 'ippLoop_ne_err_chk (equations)', 'solveArr_inl_mem (equations)', 'paramAnsK_spec (equations)', 'paramAnsK_isSome (equations)', 'cvar_eq_gens (equations)', 'embK_gens (equations)', 'MO_gens_indep (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (260.4 s)
XM21 logStageK's no exit ignores the resultant test (M5): 13 #guard failures, 0 other errors -> caught
summary: 1 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (281.9 s)
XP21 logStageK's no exit ignores the resultant test, proofs on (M5: stage_no): 13 #guard failures, 7 other errors -> caught (proofs on)
proofs-on summary: 1 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []

real	15m38.325s
user	17m29.432s
sys	1m8.699s
exit 0
```

Both caught: XM21 by 13 `#guard` failures (integral answers turned `notElementary`); XP21 also breaks `ofFP_stage_no`'s proof (7 other errors), so `stage_no` depends on
the resultant test, as it must.

### 18.7 Checks

`lake build`, `check_axioms.sh`, `check_imports.py`, `check_lemma_map.py` (and `--text-only`) at
407000c6 (2026-11-19, no lock):

```
Build completed successfully (4754 jobs).
axiom audit passed (22452 declarations, 25 CompPoly bridge declarations)
import check passed (801 files under Risch/, all imported)
lemma-map check passed (277 proved rows, 24 superseded rows, 22 headlines checked, 581 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)
lemma-map text-only check passed (277 proved rows, 24 superseded rows, 22 headlines, 581 signed-off statements (2 exempt); existence, axioms and external names NOT checked)
```

Lemma-map row RISCH-0039-5 (`logStage_no_of_cond`, `logStageK_no_cond`, `ofFP_stage_no`,
`dyn_sound`; Bronstein Thm 5.6.1(ii), p. 149). M5 adds no signed-off statement, so
`Test/Adr39Statements.lean` is unchanged.

## 19. Amendment F: the fast root sums' evidence by exact division (signed off by the lead 2026-12-22, including the change to C_rootSumFK's pinned body)

**The lead (2026-12-21), verbatim:**

> Approved: draft the ADR 0039 amendment: one shared exact-division helper for rootSumF and rootSumFK, C_rootSumFK's
> pinned body updated, rootSumFK_ofQ re-proved, rootSumOfS unchanged for logPartB. For sign-off, bring:
> - the frozen pinned-body diff;
> - the comparison harness results over T0's random test, the parity set, CorpusCertificates and LogPartFast, with the
>   three negative controls and the existing wrong-S forgery;
> - the count of old-succeeds/new-refuses cases (expected 0; if not 0, list them and confirm logPartB gives the same
>   answer);
> - end-to-end times for the 12 slow inputs with the real fix;
> - one timing of cos(2x)·sin(3x)/tan(5x), to settle whether main's printing gap is related.
> Stop if any integral↔notElementary flip or printed-text change appears.

### 19.1 Why (known debt 2026-12-19-trig-t0-slow)

The fast root sum (ADR 0005 P10c status 14; unverified) took `S` from the subresultant PRS, then called `rootSumOfS`,
which finds `A = B·S⁻¹` modulo `R` by extended Euclid over `K(t)`. Every `+` and `×` there runs a gcd over `K[t]`
(`Frac`), and the coefficients swell: on T0 input 373, `A` had `t`-degree 35–36 and coefficients of about 1,190 bits,
and the run's `rootOkG` then multiplied it (twice: in the stage, and again in `checkTowerIntegral`). Profile:
`~/scratch/trigprof/REPORT.md`.

### 19.2 The change

- **`fastEvid`** (`Risch/Run/Run.lean`, new, unverified): for `S` monic in `t` over `K[z]/(R)`, `A = d / S` by exact
  division over `K[z]/(R)` (`tDivMonic`; `none` if the remainder is nonzero), `B = d`, `Q = (S·A − B)/R`, and `g`, `H`
  as `rootSumOfS` computes them. `S·A ≡ B (mod R)` holds by construction, and `A` is a polynomial in `t`.
- **All four fast root sums use it**, each keeping its own Bézout pair `u, v` for `R, R′`: `rootSumF` (ℚ, `C η₀`),
  `rootSumFK` (K₀, `C η₀`; pinned), `rootSumFT` (ℚ, `tp`; exp levels) and `rootSumFTK` (K₀, `tp`).
  **Wider than the approval (two producers):** `logPartFK_eq_T` (`logPartFK` is `logPartFTK` at `tp = C η₀`, by
  `rfl`) and `rootSumFTK_ofQ` tie the four together, and ADR 0039's and ADR 0051's `K₀` totality chains rest on those
  bridges; changing two of the four makes the bridges false. Neither `rootSumFT` nor `rootSumFTK` is pinned by a
  statement check.
  **The lead (2026-12-21), verbatim:**
  > OK: the shared exact-division helper covers all four producers (rootSumF, rootSumFK, rootSumFT, rootSumFTK), with
  > the chaining equalities re-proved; record it in §19.2 for the sign-off. Make sure the comparison harness also
  > reaches the exp-level root sums (rootSumFT/FTK), with their own count of inputs exercised; if the parity set and T0
  > don't reach them, add inputs that do.
- **Unchanged:** `rootSumOfS`, `rootSumOfSK`, `rootSumOfST`, `rootSumOfSTK` (the tail `logPartB` and its copies use
  them), every checker, every signed statement.
- **Re-proved:** `rootSumFK_ofQ`, `rootSumFTK_ofQ` (same shape: the Bézout pair and `fastEvid`'s call coincide at ℚ).
- **Pinned text:** `C_rootSumFK` in `Test/Adr39Statements.lean` (§19.3).

**Why this is safe without a proof:** a fast result is used only if every root sum passes `rootOkG` (`rootOkC`) and
the remainder is a polynomial (Laurent at exp levels); otherwise the signed tail runs (P10c status 14). So a wrong
`fastEvid` can only cost time (a fallback), never an answer; the comparison (§19.4) measures how often each happens.

### 19.3 The frozen pinned-body diff

`git diff 6d2276308 f10de3364 -- Test/Adr39Statements.lean` (sha256 of the diff text `17af139e…7a01`): `C_rootSumFK`'s `some li` branch only; every other pinned body is unchanged.

```diff
diff --git a/Test/Adr39Statements.lean b/Test/Adr39Statements.lean
index 6657955c1..80288cf15 100644
--- a/Test/Adr39Statements.lean
+++ b/Test/Adr39Statements.lean
@@ -907,7 +907,13 @@ def C_rootSumFK (ι : K₀ →+* K) (η₀ : K) (a B d R : Poly K) (Ri : Poly K
     let Gr := G.map (eRed RK)
     match eInv RK (tLc Gr) with
     | none => none
-    | some li => rootSumOfSK ι η₀ Ri (Gr.map fun e => eRed RK (e * li))
+    | some li =>
+      let y := xgcdUFuel (Ri.val.size + Ri.val.size + 1) Ri (CPolynomial.derivative Ri) 1 0 0 1
+      if y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
+      (fastEvid (CPolynomial.C η₀) RK (CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) Ri) Ri.natDegree d
+          (Gr.map fun e => eRed RK (e * li))).map fun w =>
+        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
+          w.A, w.B, w.Q, 1, w.g, w.H⟩
 
 def C_logPartBodyFK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K)
     (Rm : Poly K₀) : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
```

`scripts/test_adr39_statements.py` on the branch: "Adr39Statements negative control passed (2 positive, 126 negative
controls; 128 compiles, 2 at a time)", rc 0 (2026-12-21).

### 19.4 The comparison

**Harness.** An instrumented build (branch `rootsumf-exact-cmp` at `e5125c787`, scratch only, never merged) adds
`@[implemented_by]` twins of the four fast root sums. Each call computes today's result (`rootSumOfS*`, the old
evidence) and amendment F's (`fastEvid`), runs the run's own acceptance on both (`rootOkG`/`rootOkC` on every root
sum, and the polynomial or Laurent remainder), and prints one `RSFCMP` line: `old=`/`new=` (`accN` = accepted with
`N` root sums, `rootOk-fail`, `rem-fail`, `none`), whether the root sums, logs, contributions and remainder are
identical, and the three mutants of the new evidence run through the same acceptance:
- `mutA2`: `A` doubled; `mutB1`: `B` replaced by `B + 1`;
- `mutWrongS` (the existing wrong-S forgery of `Test/LogPartFast.lean`, moved to the new evidence): `fastEvid`
  on `d` made monic, which divides `d` but is not the gcd; `wsEq` says whether it equals the true `S`.

The CLI discards a child's stderr on success, so the instrumented CLI ran in-process (`--time-limit 0`, a 600 s
external limit). Main's CLI (`certirisch` at main `6d2276308`'s build) ran the same lists with its own 300 s
limit. Scripts and outputs: `~/scratch/rsfexact/cmp/` (`runcli.py`, `analyze.py`, `analysis-final.txt`).

**Inputs** (2,619): T0's random test (`t0.json`, the `randG_*`, `randS_*`, `randT_*` families), the parity set
(`parity.json`), the rational set (`rational.json`), the exp-level set (`explevel.json`, added for `rootSumFT/FTK`
as the lead asked) and the 12 slow inputs (`slow12.json`). `Test/CorpusCertificates.lean` and
`Test/LogPartFast.lean` were compiled on the branch (the real fix, not the instrumented build): both rc 0, every
`#guard` passing (91 s and 78 s, 2026-12-22). The `K₀` producers, which the CLI reaches only through the parity
set, were also called directly (`~/scratch/rsfexact/k0direct/RsfK0.lean`: `logStageK` and `expLogStageK` over
`ℚ(c)`, `ℚ(i)`, `ℚ(√2)`), and through the library tests `Test/Adr39M1.lean`, `Test/Adr59FQ.lean`,
`Test/S2bE1.lean`, `Test/S2bE2.lean` compiled against the instrumented build.

**Answers** (main's CLI vs the instrumented CLI, whole JSON):

| | inputs |
|---|---|
| compared | 2,619 |
| identical JSON | 2,570 |
| integral ↔ notElementary flips | **0** |
| other verdict changes not explained by a time limit | **0** |
| same verdict, different JSON (printed text) | **0** |
| differences where a side hit its time limit | 49 |

Of the 49: 39 are main `notAnswered` (300 s limit) and the instrumented build killed (600 s); 4 are main
`integral` (112–217 s) and the instrumented build killed (it runs both evidences and three mutants per root sum);
6 are main `notAnswered` (300 s) and the instrumented build `integral`. 

**Rechecked** with a 2,400 s limit (2026-12-22, recording each run's CPU time): the plain branch CLI (the real fix)
on the 4, and main's CLI on the 6. All 10 answer `integral` with JSON identical to the other side's: the 4 on the
branch match main's answers (CPU 109–231 s against main's 112–217 s wall), and main's 6 match the instrumented
build's (CPU 130–668 s). The 39 remain time-limited on both sides (no answer to compare). These runs shared the
light slice (2 CPUs for every session's light jobs), and their wall times were 1–4× their CPU times, so the 300 s
and 600 s limits above are limits on contended wall time, not on work.

**Root sums** (`RSFCMP` lines; `rs` = at least one root sum accepted, `no-rs` = accepted with none):

| producer | lines with root sums (inputs) | lines without (inputs) | old accepted, new refused | new accepted, old refused | both accepted, not identical |
|---|---|---|---|---|---|
| `rootSumF` (ℚ) | 1,087 (1,081) | 1,480 (1,443) + 95 neither accepted | 0 | 0 | 0 |
| `rootSumFT` (ℚ, exp levels) | 19 (19) | 35 (25) | 0 | 0 | 0 |
| `rootSumFK` (`K₀`), CLI | 10 (8) | 20 (13) | 0 | 0 | 0 |
| `rootSumFTK` (`K₀`, exp), CLI | 1 (1) | 9 (9) | 0 | 0 | 0 |
| `rootSumFK`, direct + library tests | 33 | 4 (+3 `none` on both) | 0 | 0 | 0 |
| `rootSumFTK`, direct + library tests | 17 | 7 (+2 refused by both, +2 `none` on both) | 0 | 0 | 0 |

So the count the lead asked for, old-succeeds/new-refuses, is **0** on every producer, and every accepted pair is
identical (root sums, logs, contributions, remainder).

**Negative controls** (on lines with root sums; the same acceptance as the run):

| mutant | ℚ (`rootSumF`) | ℚ exp (`rootSumFT`) | `K₀` (`rootSumFK`/`FTK`, all sources) |
|---|---|---|---|
| `mutA2` | 1,087 of 1,087 refused (`rootOk`) | 19 of 19 | all refused |
| `mutB1` | 1,087 of 1,087 refused (`rootOk`) | 19 of 19 | all refused |
| `mutWrongS` | 1,182 of 1,182 refused (remainder) | 19 of 19 (remainder) | refused where `wsEq=false`; accepted only where `wsEq=true` |

Every `mutWrongS` acceptance (5 CLI lines on parity T-p10, T-p13, T-p14 (2), T-p17, rerun with the `wsEq` build;
and the direct/library lines) has `wsEq=true`: there `d` made monic **is** the gcd `S`, so the mutant equals the
honest evidence and is not a forgery. Wherever the mutant differs from `S` (`wsEq=false`) it is refused. On the
ℚ path a wrong `S` passes `rootOkG` and is refused by the remainder check, as `Test/LogPartFast.lean` documents for
the old evidence; the `K₀` path refuses it at `rootOkC`.

### 19.5 Timings

The 12 slow inputs of debt 2026-12-19-trig-t0-slow, end to end through the CLI (`--json`, default child mode).
**Branch** (the real fix, `81f01fc8d`'s build): under the gate lock, `--time-limit 600`
(`~/scratch/rsfexact/timing/time12.py`, `times.jsonl`). **Main** (`6d2276308`): `slow:373` and `slow:125` under the
lock (`time_main2.py`); the rest in the light slice with `--time-limit 7200` (`cmp/main-slow.jsonl`), so their wall
times include contention.

| input | branch (s) | main (s) | answers |
|---|---|---|---|
| slow:373 | 0.23 | 34.9 (lock) | identical JSON (`notAnswered`, trig: answer shape not printed) |
| slow:125 | 0.33 | 63.8 (lock) | identical JSON (same) |
| slow:158 | 1.87 | > 7,200 (limit) | branch: not printed; main: time limit |
| slow:23-167 | 0.29 | > 7,200 (limit) | as above |
| slow:23-183 | 0.86 | > 7,200 (limit) | as above |
| slow:23-235 | 0.86 | > 7,200 (limit) | as above |
| slow:h-253 | 0.39 | > 7,200 (limit) | as above |
| slow:124-167 | 0.13 | 326.6 | identical JSON (not printed) |
| slow:124-183 | 0.34 | 171.3 | identical JSON (not printed) |
| slow:124-197 | 0.72 | 394.3 | identical JSON (not printed) |
| slow:124-210 | 0.36 | 5690.7 | identical JSON (not printed) |
| slow:124-235 | 0.13 | 60.6 | identical JSON (not printed) |

All 12 answer within 2 s on the branch, every one `notAnswered` with the reason "trig: answer shape not printed"
(the run proves an elementary antiderivative; the printer refuses its shape, §19.6). Where main finished, its JSON
is identical. Where main hit the limit, there is no answer to compare; no flip is possible there (main gives no
verdict).

### 19.6 The trig printing gap

Separate from this amendment. `cos(2*x)*sin(3*x)/tan(5*x)` answers in 0.18 s on main and 0.15 s on the branch, both
`notAnswered`, route `routeTrig3`, reason "trig: answer shape not printed", identical JSON (timed under the gate
lock, CLI `--json --time-limit 600`). The run is not slow there; the printer refuses the answer's shape. The 12 slow
inputs end the same way on both builds (§19.5): the amendment makes them fast, not printed.

### 19.7 Changed test expectations (rule 14)

The first gate of this amendment (record `271a78c8`, 2026-12-22) FAILED on two guards that pin producer output; no
verdict changed (no `integral`↔`notElementary` flip, no other verdict). Both updates were approved by the lead
(2026-12-22). Since then every Test file depending on a changed module (701, from the import graph) runs before a gate.

- **`Test/LocReal.lean`, `dW eAtan`** (the localization route's `D` witness for `1/(x² + a²)`):
  old `["(4*c0^2)", "(4*c0^4)", "(2*c0^2)", "(8*c0^4)"]`, new `["(4*c0^2)"]`. Why: the exact-division evidence
  (`B = d`) gives one denominator factor where `rootSumOfS`'s Euclid gave four; all four were the condition `a ≠ 0`,
  and the printed condition is unchanged (`["a"]`, its guard passed in the failed gate). The forgery guard dropped
  factors 0–3; on the new one-factor `D` the drops at 1–3 fall past the end, leave the honest witness and were
  accepted (no forgery was accepted: the controls became vacuous). It now drops each factor over `D`'s actual
  length, and a new guard pins `(dW eAtan).length == 1`, so a shorter `D` cannot silently empty a control again.
- **`Test/Kernel/Adr69Sq.lean`, `sqCLit`** (ADR 0069 §29.13's literal `g0` component, pinned to the producer's output
  so a producer change is noticed): regenerated from the branch's producer with the same untrusted printer
  (`~/scratch/sq/lit/Print.lean`). Of its one root sum, `R`, `S`, `u`, `v`, `e` and everything outside the root sum
  are textually identical; `A`, `B`, `Q`, `g`, `H` changed. Why: `fastEvid` (`Risch/Run/Run.lean`) sets `A = d/S` by
  exact division and `B = d`, then `Q = (S·A − B)/R`, `g = (X·S′·A) mod R`, `H = (X·S′·A) div R`; the checker
  `rootOkG` requires `S·A − B = R·Q`, `e·X·S′·A = g + R·H` and `deg g < deg R`, which (with `R ≠ 0`) fix `Q`, `g`, `H`
  uniquely from `A`, `B`. With the new literal `kernel_IS`, `kernel_A` and `kernel_checks` pass (`decide +kernel`),
  and the guard that the producer's output is the literal passes. Peak memory 8,225 MB, 27.6 s (run_tests.py, host,
  outside the container), against §29.13's 9.5 GB note; the failed gate's run with the old literal peaked at
  8,481 MB inside the container.

```
A old: (CompPoly.CPolynomial.C (((((((1 : ℚ) / 4)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C (((((((1 : ℚ) / 2)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1)
A new: (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1)
B old: (((((((1 : ℚ) / 4)) : Lvl 0) * Lvl.x 0 ^ 0) + (((((1 : ℚ) / 4)) : Lvl 0) * Lvl.x 0 ^ 2)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)))
B new: ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)))
Q old: (CompPoly.CPolynomial.C ((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0)
Q new: (CompPoly.CPolynomial.C ((((((-4 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0)
g old: (CompPoly.CPolynomial.C (((((((-1 : ℚ) / 8)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C (((((((1 : ℚ) / 4)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1)
g new: (CompPoly.CPolynomial.C (((((((-1 : ℚ) / 2)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1)
H old: (CompPoly.CPolynomial.C (((((((1 : ℚ) / 2)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0)
H new: (CompPoly.CPolynomial.C ((((((2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0)
```

## Appendix A: `Draft.lean` (v2)

```lean
import Risch.TowerK.Algebraic
import Risch.Run.ToRatSpec
import Risch.Run.RootSum
import Risch.Linear.ArrQ
import Risch.NumField.Field
import Risch.Const.Biquadratic
import Risch.NumField.Embed
import Risch.Exp.Spec.OracleAB

/-!
# ADR 0039 (S2, constants beyond ℚ as levels): DRAFT v2 (Part 1: D1–D5, S1–S8, S12)

Definitions D1–D6 for sign-off and statements S1–S9 (proved, or `sorry` as listed goals).
Draft only; compiled against `main` (`e9193a74`'s `Risch/`).
-/

namespace Risch.S2

open Risch Risch.Run

/-! ## D1: local `ℚ`-coordinates of a constant field (`ConstSpan`)

`ConstCoords` (ADR 0018 Tc2) is a global, finite `ℚ`-coordinate map; it makes the field algebraic
over `ℚ` (`Risch/TowerK/Algebraic.lean`), so `ℚ(c₁, …, cₖ)` has no instance. What the structure
theorems need is weaker: `ℚ`-linear relations among the FINITELY MANY constants a run meets. D1
asks for coordinates per finite family, `ℚ`-linear and injective on that family's `ℚ`-span. -/

/-- **D1.** Coordinates for each finite family `F`, `ℚ`-linear and injective on `F`'s `ℚ`-span. -/
class ConstSpan (K : Type) [Field K] [CharZero K] where
  width : List K → ℕ
  frame : (F : List K) → K → Fin (width F) → ℚ
  frame_lin : ∀ (F : List K) (c : Fin F.length → ℚ),
    frame F (∑ i, (c i : K) * F.get i) = ∑ i, c i • frame F (F.get i)
  frame_inj : ∀ (F : List K) (c : Fin F.length → ℚ),
    frame F (∑ i, (c i : K) * F.get i) = 0 → ∑ i, (c i : K) * F.get i = 0

/-- **S1 (proved).** Every `ConstCoords` field is a `ConstSpan` field (its global coordinates, for
every family): `ℚ`, `QF d`, `BQ a b`, `NF P` keep their instances. -/
@[reducible] def ConstSpan.ofConstCoords (K : Type) [Field K] [CharZero K]
    [ConstCoords K] : ConstSpan K where
  width _ := ConstCoords.dim K
  frame _ := ConstCoords.coords
  frame_lin F c := by
    have h0 : ConstCoords.coords (0 : K) = 0 := by
      have h := ConstCoords.coords_add (0 : K) 0
      rw [add_zero] at h
      simpa using h
    let f : K →+ (Fin (ConstCoords.dim K) → ℚ) := ⟨⟨ConstCoords.coords, h0⟩, ConstCoords.coords_add⟩
    show f _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ConstCoords.coords_ratMul (c i) (F.get i)
  frame_inj _ _ h := ConstCoords.coords_eq_zero _ h

attribute [instance low] ConstSpan.ofConstCoords

/-- **S1′ (proved).** Through S1 the frame is `ConstCoords`' global coordinates, for every family
(so a `ConstCoords` field, which is algebraic over `ℚ` by `constCoords_isAlgebraic`, never needs
D2). -/
theorem ofConstCoords_frame (K : Type) [Field K] [CharZero K] [ConstCoords K] (F : List K) (a : K) :
    (ConstSpan.ofConstCoords K).frame F a = ConstCoords.coords a := rfl

/-! ## D2: `ConstSpan` on fractions, so `ℚ(c₁, …, cₖ)` (iterated `Frac`) is a constant field

On the span of `F ⊆ K(c)`, multiplying by `D = ∏ den f` gives polynomials of degree `≤ N`; their
coefficients lie in the span of the coefficient family `G ⊆ K`, framed by `K`'s instance. -/

section FracSpan
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The product of the denominators. -/
def denP (F : List (Frac K)) : Poly K := F.foldr (fun f d => f.1.den * d) 1

/-- `a·D` as a polynomial (`0` if it is not one: outside the span; the frame is only claimed on
the span). -/
def clearP (F : List (Frac K)) (a : Frac K) : Poly K :=
  let b := a * Frac.ofP (denP F)
  if b.1.den = 1 then b.1.num else 0

/-- The degree bound. -/
def degB (F : List (Frac K)) : ℕ := (F.map fun f => (clearP F f).natDegree).foldr max 0

/-- The coefficient family one level down. -/
def lowFam (F : List (Frac K)) : List K :=
  (F.map fun f => (List.range (degB F + 1)).map fun j => (clearP F f).coeff j).flatten

/-- **D2.** The frame on `Frac K`. -/
def fracWidth (F : List (Frac K)) : ℕ := (degB F + 1) * ConstSpan.width (lowFam F)

def fracFrame (F : List (Frac K)) (a : Frac K) (i : Fin (fracWidth F)) : ℚ :=
  let w := ConstSpan.width (lowFam F)
  if h : 0 < w then ConstSpan.frame (lowFam F) ((clearP F a).coeff (i.val / w)) ⟨i.val % w, Nat.mod_lt _ h⟩
  else 0

/-- **S2 (goal).** `fracFrame` is `ℚ`-linear on the span of `F`. -/
theorem fracFrame_lin (F : List (Frac K)) (c : Fin F.length → ℚ) :
    fracFrame F (∑ i, (c i : Frac K) * F.get i) = ∑ i, c i • fracFrame F (F.get i) := by
  sorry

/-- **S3 (goal).** `fracFrame` is injective on the span of `F`. -/
theorem fracFrame_inj (F : List (Frac K)) (c : Fin F.length → ℚ)
    (h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : ∑ i, (c i : Frac K) * F.get i = 0 := by
  sorry

/-- **D2.** The instance-valued construction. -/
@[reducible] def fracSpan : ConstSpan (Frac K) where
  width := fracWidth
  frame := fracFrame
  frame_lin := fracFrame_lin
  frame_inj := fracFrame_inj

end FracSpan

/-! ## D3: the purely transcendental constant fields `ℚ(c₁, …, cₖ₊₁)`

`QT k := LvlK ℚ k`: `k + 1` indeterminates (the derivation is NOT `LvlK`'s tower derivation: as a
constant field it carries the zero derivation; only the field is used). -/

/-- **D3.** `ℚ(c₁, …, cₖ₊₁)`. A `def`, not an `abbrev` (v2, review L-4): `ConstSpan (QT k)` must
not become an instance on the tower levels `Lvl k` (fields of NON-constants) that share its
carrier. Its field structure is `Lvl k`'s, transported by `inferInstanceAs`. -/
def QT (k : ℕ) : Type := LvlK ℚ k

instance (k : ℕ) : Field (QT k) := inferInstanceAs (Field (LvlK ℚ k))
instance (k : ℕ) : DecidableEq (QT k) := inferInstanceAs (DecidableEq (LvlK ℚ k))
instance (k : ℕ) : CharZero (QT k) := inferInstanceAs (CharZero (LvlK ℚ k))
instance (k : ℕ) : ToRat (QT k) := inferInstanceAs (ToRat (Lvl k))

/-- **D3.** The indeterminates. -/
def cvar : (k : ℕ) → Fin (k + 1) → QT k
  | 0, _ => LvlK.x 0
  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (cvar k j)) i

/-- **D3.** `ConstSpan` on `ℚ(c₁, …, cₖ₊₁)`, by `fracSpan` level by level. -/
@[reducible] def qtSpan : (k : ℕ) → ConstSpan (QT k)
  | 0 => (fracSpan (K := ℚ) : ConstSpan (Frac ℚ))
  | k + 1 => letI := qtSpan k; (fracSpan (K := QT k) : ConstSpan (Frac (QT k)))

instance (k : ℕ) : ConstSpan (QT k) := qtSpan k

/-! ## D4: the lawful constant reader

`ToRat` is unverified (ADR 0005); the integer test in `intLimFrom` and the reading of the
Rothstein–Trager resultant need it lawful on the level's constants. -/

/-- **D4.** A lawful reader: complete on rationals and sound. **v2 (review M-3):** a class wrapper
around the existing `Risch.Exp.OracleSpec.ToRatLawful` (a `Prop` def with the same two laws, used
by the exp oracles' proofs), so the run's and the oracles' notions are one (`toRatLawful_iff`).
**Both laws are used:** `ratCast` (completeness) is what `intLimFrom`'s `toRat? c = none → .no`
exit needs, `sound` is what its `some q` exit needs (review M-2). -/
class ToRatLawful (K : Type) [Field K] [CharZero K] [ToRat K] : Prop where
  ratCast : ∀ q : ℚ, ToRat.toRat? (q : K) = some q
  sound : ∀ (a : K) (q : ℚ), ToRat.toRat? a = some q → a = (q : K)

/-- **D4 (v2, M-3).** The wrapper is the existing definition. -/
theorem toRatLawful_iff (K : Type) [Field K] [CharZero K] [ToRat K] :
    ToRatLawful K ↔ Risch.Exp.OracleSpec.ToRatLawful K :=
  ⟨fun h => ⟨h.sound, h.ratCast⟩, fun h => ⟨h.2, h.1⟩⟩

instance : ToRatLawful ℚ where
  ratCast q := by simp [ToRat.toRat?]
  sound a q h := by
    have : a = q := Option.some.inj h
    simp [this]

/-- **S4 (proved; conservativity).** Today's level reader is lawful: v2 (M-3), the existing
`Risch.Exp.OracleSpec.lvlToRat_lawful` through the wrapper. -/
instance toRatLawfulLvl (n : ℕ) : ToRatLawful (Lvl n) :=
  (toRatLawful_iff (Lvl n)).mpr (Risch.Exp.OracleSpec.lvlToRat_lawful n)

instance (k : ℕ) : ToRatLawful (QT k) := toRatLawfulLvl k

/-- **S5 (proved in v2, M-3).** The fraction reader is lawful over a lawful reader: the generic form
of `lvlToRat_ratCast`/`lvlToRat_sound_aux`'s successor step. -/
theorem toRatLawful_frac {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [hK : ToRatLawful K] : ToRatLawful (Frac K) where
  ratCast q := by
    have h := Frac.repr_of_toRF_eq_C (K := K) (q : Frac K) (q : K) (by simp)
    simp only [ToRat.toRat?]
    rw [h.1, h.2]
    simp only [CompPoly.CPolynomial.natDegree_C, CompPoly.CPolynomial.natDegree_one,
      Poly.coeff_C_zero', Poly.coeff_one_zero', div_one, and_self, ite_true]
    exact hK.ratCast q
  sound a q hq := by
    simp only [ToRat.toRat?] at hq
    split_ifs at hq with hdeg
    have h := hK.sound _ q hq
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero (K := K) a hdeg.1 hdeg.2, h]
    rw [Frac.toRF_ratCast, map_ratCast]

/-- **D4.** The reader on `NF P`: rational iff every coordinate but the constant one is `0`
(unverified; `nfToRat_lawful` is the goal). -/
def nfToRat {P : CompPoly.Extension.ExtensionParams ℚ} (a : Risch.NumField.NF P) : Option ℚ :=
  if h : 0 < P.d then
    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then
      some (Risch.NumField.NF.coord a ⟨0, h⟩) else none
  else none

/-- **S12 (goal).** The `NF P` reader is lawful. (v2, review L-2: `Fact (Irreducible P.poly)` is
kept because `(q : NF P)` and `NF P`'s coordinates are only meaningful through `NF P`'s `Field`
instance, which needs it; `nfToRat` itself, a coordinate test, does not.) -/
theorem nfToRat_lawful {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q ↔ a = (q : Risch.NumField.NF P) := by
  sorry

/-! ## D5: the log part's residue over the constant field `K₀`

`RootSumG` fixes the Rothstein–Trager data over `ℚ` (`R, u, v : Poly ℚ`, `e : ℚ`). D5 replaces `ℚ`
by `K₀` with an embedding `ι : K₀ →+* K`; `logs : List (ℚ × F)` likewise becomes `List (K₀ × F)`
(M1). -/

/-- **D5.** A root sum over `K₀`. -/
structure RootSumC (K₀ K : Type*) [Field K₀] [Field K] where
  R : Poly K₀
  S : Poly K
  u : Poly K₀
  v : Poly K₀
  A : Poly K
  B : K
  Q : Poly K
  e : K₀
  g : Poly K
  H : Poly K

/-- The `ℚ` instance. -/
def RootSumC.ofQ {K : Type*} [Field K] (rs : RootSumG K) : RootSumC ℚ K :=
  ⟨rs.R, rs.S, rs.u, rs.v, rs.A, rs.B, rs.Q, rs.e, rs.g, rs.H⟩

section RootC
variable {K₀ : Type*} [Field K₀] [DecidableEq K₀]
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **D5.** The per-root-sum check over `K₀` (`rootOkG` with `ℚ ↦ K₀`, `Rat.castHom ↦ ι`). -/
def rootOkC (ι : K₀ →+* K) (rs : RootSumC K₀ K) : Bool :=
  decide (rs.R ≠ 0) && decide (1 ≤ rs.R.natDegree) && decide (rs.R.eval 0 ≠ 0) &&
  decide (rs.u * rs.R + rs.v * CompPoly.CPolynomial.derivative rs.R = 1) &&
  decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&
  decide (rs.g = 0 ∨ rs.g.natDegree < rs.R.natDegree) &&
  decide (rs.S * rs.A - CompPoly.CPolynomial.C rs.B =
    CompPoly.CPolynomial.mapRingHom ι rs.R * rs.Q) &&
  decide (CompPoly.CPolynomial.C (ι rs.e) * CompPoly.CPolynomial.X * dz rs.S * rs.A =
    rs.g + CompPoly.CPolynomial.mapRingHom ι rs.R * rs.H)

/-- **S6 (proved; conservativity).** At `K₀ = ℚ` the check is today's `rootOkG`. -/
theorem rootOkC_ofQ (rs : RootSumG K) : rootOkC (Rat.castHom K) (RootSumC.ofQ rs) = rootOkG rs :=
  rfl

end RootC

/-! ## D6 and the F5 groundwork: evaluating `ℚ(c₁, …, cₖ₊₁)` at independent constants -/

/-- **S7 (goal).** At algebraically independent constants `γ` of a field `C ⊇ ℚ`, there is a ring
map `ℚ(c) → C` with `cᵢ ↦ γᵢ` (so a tower over `ℚ(c)` realizes over `ℚ(γ)`: F5's transfer). -/
theorem evalQT_exists {C : Type} [Field C] [CharZero C] (k : ℕ) (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) : ∃ ρ : QT k →+* C, ∀ i, ρ (cvar k i) = γ i := by
  sorry

/-- **S8 (proved; the hypothesis is needed).** At a dependent value (`c ↦ 0`) no such map exists.
v2 (review M-4): with `evalQT_one_none` (`c ↦ 1`, nonzero) and `evalQT_square_none` (an injective
family of transcendentals, `(c₁, c₂) ↦ (t, t²)`), these pin S7's hypothesis to dependence itself,
not to "nonzero", "injective" or "each entry transcendental". -/
theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by
  rintro ⟨ρ, hρ⟩
  have hx : (cvar 0 0 : QT 0) ≠ 0 := LvlK.x_ne_zero (K := ℚ) 0
  have h1 : ρ (cvar 0 0 * (cvar 0 0)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, hρ, zero_mul] at h1
  exact zero_ne_one h1

/-- **S8b (proved; v2, M-4).** A nonzero dependent value (`c ↦ 1`) has no such map either (the
reviewer's `evalQT_one_none`). -/
theorem evalQT_one_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 1 := by
  rintro ⟨ρ, hρ⟩
  have hx : (cvar 0 0 - 1 : QT 0) ≠ 0 := by
    rw [sub_ne_zero]
    change (Frac.X : Frac ℚ) ≠ 1
    rw [← map_one (Frac.C (K := ℚ))]
    exact Frac.X_ne_C 1
  have h1 : ρ ((cvar 0 0 - 1) * (cvar 0 0 - 1)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, map_sub, hρ, map_one, sub_self, zero_mul] at h1
  exact zero_ne_one h1

/-- **S8c (proved; v2, M-4).** An injective family of transcendental values that is algebraically
DEPENDENT: `(c₁, c₂) ↦ (t, t²)` in `ℚ(t) = QT 0`. No ring map exists, since `c₂ − c₁² ≠ 0` would go to
`0`. -/
theorem evalQT_square_none :
    ¬ ∃ ρ : QT 1 →+* QT 0, ρ (cvar 1 0) = cvar 0 0 ∧ ρ (cvar 1 1) = cvar 0 0 ^ 2 := by
  rintro ⟨ρ, h0, h1⟩
  have hne : (cvar 1 1 - cvar 1 0 ^ 2 : QT 1) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact LvlK.t_ne_up (K := ℚ) (cvar 0 0 ^ 2 : LvlK ℚ 0)
      (h.trans (map_pow (LvlK.up (K := ℚ) (n := 0)) (cvar 0 0) 2).symm)
  have h2 : ρ ((cvar 1 1 - cvar 1 0 ^ 2) * (cvar 1 1 - cvar 1 0 ^ 2)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hne, map_one]
  rw [map_mul, map_sub, map_pow, h0, h1, sub_self, zero_mul] at h2
  exact zero_ne_one h2

/-- **The completeness law is needed (v2, review M-2): a sound reader that is not complete.** On a
type synonym of `ℚ` the reader that answers `none` everywhere is sound but not `ToRatLawful`; with it
`intLimFrom` would answer a false `.no` at `c = 1`. Refuted here, so a `ratCast := True` mutant
(CP7) breaks this proof. -/
def QNone : Type := ℚ
instance : Field QNone := inferInstanceAs (Field ℚ)
instance : CharZero QNone := inferInstanceAs (CharZero ℚ)
instance : ToRat QNone := ⟨fun _ => none⟩

theorem qNone_sound : ∀ (a : QNone) (q : ℚ), ToRat.toRat? a = some q → a = (q : QNone) :=
  fun _ _ h => by cases h

theorem qNone_not_lawful : ¬ ToRatLawful QNone := fun h => by
  have := h.ratCast 1
  cases this

end Risch.S2
```

## Appendix B: `Tests.lean` (v2)

```lean
/-! # ADR 0039 draft tests: sanity tests and controls for D1–D6 -/
namespace Risch.S2.T
open Risch Risch.Run Risch.S2

def frameL {K : Type} [Field K] [CharZero K] [ConstSpan K] (F : List K) (a : K) : List ℚ :=
  List.ofFn (ConstSpan.frame F a)

/-- **Rank check (v2, review L-1):** two frames are ℚ-linearly independent iff some 2×2 minor is
nonzero (no `q` with `b = q·a` or `a = q·b`). -/
def indep2 (a b : List ℚ) : Bool :=
  (List.range a.length).any fun i => (List.range a.length).any fun j =>
    a.getD i 0 * b.getD j 0 != a.getD j 0 * b.getD i 0

/-! ## D1 on `ℚ` (through `ConstCoords`) -/
#guard frameL ([] : List ℚ) (3 / 4) == [3 / 4]
#guard frameL ([1 / 2] : List ℚ) 0 == [0]

/-! ## D2/D3 on `ℚ(c)` -/
abbrev c : QT 0 := cvar 0 0
abbrev F1 : List (QT 0) := [c, 1 / (c + 1)]

-- `ℚ`-linear on the span
#guard frameL F1 (2 * c) == (frameL F1 c).map (2 * ·)
#guard frameL F1 (c + 1 / (c + 1)) == List.zipWith (· + ·) (frameL F1 c) (frameL F1 (1 / (c + 1)))
#guard frameL F1 (c - 3 * (1 / (c + 1))) ==
  List.zipWith (· - ·) (frameL F1 c) ((frameL F1 (1 / (c + 1))).map (3 * ·))
-- injective on the span: independent elements get ℚ-independent frames (a nonzero 2×2 minor;
-- v2, review L-1), `0` gets `0`
#guard indep2 (frameL F1 c) (frameL F1 (1 / (c + 1)))
#guard (frameL F1 (c - c)).all (· == 0)
-- the rank check has teeth: proportional frames (`c` and `2c`) are not independent
#guard !indep2 (frameL F1 c) (frameL F1 (2 * c))
-- degenerate families: empty, zero element, a constant
#guard (frameL ([] : List (QT 0)) 0).all (· == 0)
#guard frameL [(5 : QT 0)] 5 == (frameL [(5 : QT 0)] 1).map (5 * ·)
#guard (frameL [(0 : QT 0)] 0).all (· == 0)
-- a rational constant `c` is NOT a rational number: the frame tells `c` from `1`
#guard frameL [c, 1] c != frameL [c, 1] 1

/-! ## L-4 (v2): `QT` is a `def`, so `ConstSpan` is an instance on `QT k`, not on the tower levels -/
#synth ConstSpan (QT 2)
/--
error: failed to synthesize
  ConstSpan (Lvl 2)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth ConstSpan (Lvl 2)

/-! ## Two indeterminates `ℚ(c₁, c₂)` -/
abbrev c1 : QT 1 := cvar 1 0
abbrev c2 : QT 1 := cvar 1 1
abbrev F2 : List (QT 1) := [c1, c2, c1 * c2]
#guard c1 != c2
#guard frameL F2 (c1 + c2) == List.zipWith (· + ·) (frameL F2 c1) (frameL F2 c2)
-- pairwise ℚ-independent frames (v2, L-1: a rank check, not "frames differ")
#guard indep2 (frameL F2 c1) (frameL F2 c2) && indep2 (frameL F2 c2) (frameL F2 (c1 * c2)) &&
  indep2 (frameL F2 c1) (frameL F2 (c1 * c2))
#guard !indep2 (frameL F2 c1) (frameL F2 (3 * c1))

-- nested coefficients of positive degree (`c₂·c₁²`: the coefficient `c₁²` must be framed with its
-- own degree; the mutant that frames only constant coefficients maps it to `0`)
#guard (frameL [c2 * c1 ^ 2] (c2 * c1 ^ 2)).any (· != 0)
#guard frameL [c2 * c1 ^ 2, c2 * c1] (c2 * c1 ^ 2) != frameL [c2 * c1 ^ 2, c2 * c1] (c2 * c1)

/-! ## D4: the reader (today's `lvlToRat` on `ℚ(c)` = `Lvl 0`) -/
#guard ToRat.toRat? ((3 / 4 : ℚ) : QT 0) == some (3 / 4)
#guard ToRat.toRat? c == none
#guard ToRat.toRat? (c / c) == some 1
#guard ToRat.toRat? (c1 * c2) == none

/-! ## D4 on `NF P`: `√2` is not rational, `3/4` is -/
open Risch.GC Risch.NumField CompPoly in
def m2 : PQ := ofList [-2, 0, 1]
open Risch.GC Risch.NumField CompPoly in
abbrev P2 := nfParams m2 (by decide +kernel)
open Risch.NumField in
#guard nfToRat (NF.gen : NF P2) == none
open Risch.NumField in
#guard nfToRat ((3 : NF P2) / 4) == some (3 / 4)
open Risch.NumField in
#guard nfToRat (NF.gen * NF.gen : NF P2) == some 2

/-! ## Statements -/
example : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := evalQT_zero_none
-- S7's hypothesis is dependence itself (v2, M-4): a nonzero value, and an injective family of
-- transcendentals that is dependent
example : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 1 := evalQT_one_none
example : ¬ ∃ ρ : QT 1 →+* QT 0, ρ (cvar 1 0) = cvar 0 0 ∧ ρ (cvar 1 1) = cvar 0 0 ^ 2 :=
  evalQT_square_none
-- the completeness law is needed (v2, M-2): a sound reader that is not lawful
example : ¬ ToRatLawful QNone := qNone_not_lawful
-- S5 (v2): the fraction reader is lawful over a lawful one
example : ToRatLawful (Frac (Lvl 0)) := toRatLawful_frac
-- conservativity at `K₀ = ℚ` (S6) and the lawful level reader (S4)
example {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (rs : RootSumG K) :
    rootOkC (Rat.castHom K) (RootSumC.ofQ rs) = rootOkG rs := rootOkC_ofQ rs
example (n : ℕ) : ToRatLawful (Lvl n) := inferInstance

end Risch.S2.T
```

## Appendix C: `Part2.lean` (Part 2, v3.2, signed off)

Appended to Appendix A's `Draft.lean` (its imports merged with Part 2's: `Risch.Run.Risch`,
`Risch.Run.RischSound`, `Risch.Structure.Switch`, `Risch.P11b.Exec`, `Risch.TowerK.Check`,
`Risch.Tower.Realization`, `Risch.Run.LimIntX`, v2's `Risch.StructureK.RegularK`, and v3's `Risch.Run.IppTotal`; `mkfull2.py`,
`mkd2.py`).

```lean
/-!
# ADR 0039 (S2) Part 2: D6 and S9–S11, restricted to log towers (v3.2, signed off by the lead 2026-11-18)

The lead (2026-11-17): scope (b), log towers first, generalized in place; "write Part 2's Lean
amendment (D6/S9–S11 restricted to log towers; M-1; M-5's factor producer as a parameter, with the
ℚ instance today's path; the intLimFrom path test reaching c ∉ ℚ)". Appended to Part 1's
`Draft.lean` (signed off; unchanged). Definitions are concrete; statements whose proofs are M1–M4's
are `sorry` goals, listed in ADR 0039 §14. **v2** applies the review's resolutions (ADR 0039 §14.9:
H-1, H-2, M-1–M-4, L-1, L-2). **v3** applies the re-review's (ADR 0039 §14.10: H-1 `F5Model.gen_indep`;
L-1 `dyn`'s stage goals in `Total`'s shape; L-2 `Total.LI_sol_ok`, the loop's never-err proved).
**v3.1** adds `exists_F5Model` (S11's non-vacuity); **v3.2** applies the targeted check's L-1
(ADR 0039 §14.11: the bridge `F5Model.ofRealizationK` is the goal, `exists_F5Model` proved from it).

**Design (review H-2, M-5).** The run over `K₀` is P10's `runX` recursion over `TowerK K₀ n`,
written here concretely (`runXK`), with its two per-level components as **parameters**:
- the **log stage** (Hermite, the residue exit, the log part, the IPP entry; `logStage` today),
  whose body over `K₀` is M1's (`logStageK`, signature fixed here) and which takes the **factor
  producer** (`FactorProducer`, M-5);
- the **limited integration** at a log level (`limitedIntegrateX` today; M2 re-types it);
plus the tower check (`checkTowerK` over `ConstSpan`, M2b, Q3). **v2 (H-1):** a stage's `ok` is
checked by the run (`checkOkK`: the remainder recomputed from `f`, root sums by `rootOkC`), not
trusted. The `ℚ` instance of every parameter is today's code (`RunParamsK.ofQ`), and `runXK_ofQ`
proves the recursion conservative given that.
-/

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

universe u

/-! ## D6a. Power sums and root-sum contributions over `K₀` (`psList`/`contribG` are over `ℚ`) -/

section PS
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

/-- One Newton step over `K₀` (`psNext` with `ℚ ↦ K₀`). -/
def psNextK (e : ℕ → K₀) (n k : ℕ) (ps : List K₀) : K₀ :=
  if k = 0 then (n : K₀) else
    (-1) ^ (k + 1) * k * e k -
      ∑ i ∈ Finset.range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * e i * ps.getD (k - i) 0 else 0

/-- The first `k` power sums over `K₀`. -/
def psListK (e : ℕ → K₀) (n : ℕ) : ℕ → List K₀
  | 0 => []
  | k + 1 => psListK e n k ++ [psNextK e n k (psListK e n k)]

/-- `eᵢ` over `K₀`. -/
def esymmK (r : Poly K₀) (i : ℕ) : K₀ :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

/-- The power sums `p₀ … p_{n−1}` of `R ∈ K₀[z]`. -/
def powerSumsK (r : Poly K₀) : List K₀ := psListK (esymmK r) r.natDegree r.natDegree

/-- **(proved; conservativity)** `psListK` at `K₀ = ℚ` is `psList`. -/
theorem psListK_ofQ (e : ℕ → ℚ) (n : ℕ) : ∀ k, psListK e n k = psList e n k
  | 0 => rfl
  | k + 1 => by
    simp only [psListK, psList, psListK_ofQ e n k]
    rfl

/-- **(proved; conservativity)** `powerSumsK` at `ℚ` is `powerSumsC`. -/
theorem powerSumsK_ofQ (r : Poly ℚ) : powerSumsK r = powerSumsC r := by
  unfold powerSumsK powerSumsC
  rw [psListK_ofQ]
  rfl

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **D6a.** A root sum's contribution `(Σⱼ pⱼ·gⱼ)/(e·B)` over `K₀` (`contribG` with `ℚ ↦ K₀`). -/
def contribK (ι : K₀ →+* K) (rs : RootSumC K₀ K) : K :=
  (∑ j ∈ Finset.range rs.R.natDegree, ι ((powerSumsK rs.R).getD j 0) * rs.g.coeff j) /
    (ι rs.e * rs.B)

/-- **(proved; conservativity)** at `K₀ = ℚ` the contribution is `contribG`'s. -/
theorem contribK_ofQ [Differential K] (rs : RootSumG K) :
    contribK (Rat.castHom K) (RootSumC.ofQ rs) = contribG rs := by
  simp only [contribK, contribG, RootSumC.ofQ, powerSumsK_ofQ, eq_ratCast]

/-- A root sum mapped along a ring hom of the level (as `RootSumG.map`). -/
def RootSumC.map {K' : Type} [Field K'] [DecidableEq K'] (φ : K →+* K') (rs : RootSumC K₀ K) :
    RootSumC K₀ K' :=
  ⟨rs.R, CompPoly.CPolynomial.mapRingHom φ rs.S, rs.u, rs.v,
    CompPoly.CPolynomial.mapRingHom φ rs.A, φ rs.B, CompPoly.CPolynomial.mapRingHom φ rs.Q, rs.e,
    CompPoly.CPolynomial.mapRingHom φ rs.g, CompPoly.CPolynomial.mapRingHom φ rs.H⟩

/-- **(proved)** `ofQ` commutes with `map`. -/
theorem RootSumC.ofQ_map {K' : Type} [Field K'] [DecidableEq K'] (φ : K →+* K') (rs : RootSumG K) :
    RootSumC.ofQ (RootSumG.map φ rs) = (RootSumC.ofQ rs).map φ := rfl

end PS

/-! ## D6b. The certificate over `K₀` and its check (S14′ with `ℚ ↦ K₀`, `(q : Lvl n) ↦ LvlK.cst n c`) -/

section Cert
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6b.** `v`, logs `(cᵢ, uᵢ)` with `cᵢ ∈ K₀`, root sums over `K₀`. -/
structure TowerIntegralCertK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  v : LvlK K₀ n
  logs : List (K₀ × LvlK K₀ n)
  roots : List (RootSumC K₀ (LvlK K₀ n))

/-- **D6b. The check** (computable): `f = Dv + Σ cᵢ·Duᵢ/uᵢ + Σ contributions`, every `cᵢ, uᵢ ≠ 0`,
every root sum passing `rootOkC` with `ι := LvlK.cst n`. -/
def checkTowerIntegralK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (c : TowerIntegralCertK T f) :
    Bool :=
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  c.logs.all (fun cu => decide (cu.1 ≠ 0) && decide (cu.2 ≠ 0)) &&
  c.roots.all (rootOkC (LvlK.cst n)) &&
  decide (f = T.D c.v + (c.logs.map fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2)).sum +
    (c.roots.map (contribK (LvlK.cst n))).sum)

/-- The `ℚ` certificate as one over `K₀ = ℚ`. -/
def _root_.Risch.TowerIntegralCert.toK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) :
    TowerIntegralCertK T f :=
  ⟨c.v, c.logs, c.roots.map RootSumC.ofQ⟩

theorem cst_eq_cast : ∀ (n : ℕ) (q : ℚ), LvlK.cst (K := ℚ) n q = (q : Lvl n) :=
  fun n q => eq_ratCast (LvlK.cst (K := ℚ) n) q

theorem cst_eq_castHom (n : ℕ) : LvlK.cst (K := ℚ) n = Rat.castHom (Lvl n) :=
  RingHom.ext fun q => cst_eq_cast n q

/-- **(proved; conservativity, trigger 3)** at `K₀ = ℚ` the check is today's `checkTowerIntegral`. -/
theorem checkTowerIntegralK_ofQ {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) :
    checkTowerIntegralK T f c.toK = checkTowerIntegral T f c := by
  unfold checkTowerIntegralK checkTowerIntegral TowerIntegralCert.toK
  simp only [cst_eq_castHom, List.all_map, List.map_map, Function.comp_def, Rat.coe_castHom]
  have h2 : ∀ rs : RootSumG (Lvl n),
      (letI : Differential (Lvl n) := ⟨T.D⟩; contribK (Rat.castHom (Lvl n)) (RootSumC.ofQ rs)) =
        contrib T rs := fun rs => by
    letI : Differential (Lvl n) := ⟨T.D⟩
    exact contribK_ofQ rs
  simp only [h2]
  rfl

end Cert


/-! ## D6c. The constant reader over `K₀`, and the factor producer (review M-5, Q4; v2: M-2) -/

/-- **D6c.** A reader of `K₀`-constants in a field `K` (unverified, as `ToRat`; `ToRat` is its
`ℚ` instance). -/
class ToConst (K₀ K : Type) where
  toConst? : K → Option K₀

instance {K : Type} [ToRat K] : ToConst ℚ K := ⟨ToRat.toRat?⟩

/-- **D6c.** Lawful along `ι : K₀ →+* K` (sound and complete on `K₀`), as D4 for `ℚ`. -/
class ToConstLawful (K₀ K : Type) [Field K₀] [Field K] [ToConst K₀ K] (ι : K₀ →+* K) : Prop where
  sound : ∀ (a : K) (c : K₀), ToConst.toConst? a = some c → a = ι c
  complete : ∀ c : K₀, ToConst.toConst? (ι c) = some c

/-- **(proved)** at `K₀ = ℚ`, `ToConstLawful` along `Rat.castHom` is D4's `ToRatLawful`. -/
theorem toConstLawful_ofQ (K : Type) [Field K] [CharZero K] [ToRat K] :
    ToConstLawful ℚ K (Rat.castHom K) ↔ ToRatLawful K := by
  constructor
  · intro h
    exact ⟨fun q => h.complete q, fun a q hq => h.sound a q hq⟩
  · intro h
    exact ⟨fun a q hq => h.sound a q hq, fun q => h.ratCast q⟩

section Read
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

/-- **D6c (v2, M-2). The reader on fractions** (`ToRat (Frac K)`'s body with `ℚ ↦ K₀`): a fraction
whose numerator and denominator are constants is read through the lower reader `r`. -/
def fracToConst {K : Type} [Field K] [DecidableEq K] (r : K → Option K₀) (f : Frac K) :
    Option K₀ :=
  if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then r (f.1.num.coeff 0 / f.1.den.coeff 0)
  else none

/-- **D6c (v2, M-2). `dyn`'s reader on a level** (`lvlToRat` with `ℚ ↦ K₀`). -/
def lvlToConst [CharZero K₀] : (n : ℕ) → LvlK K₀ n → Option K₀
  | 0 => fracToConst (K := K₀) some
  | n + 1 => fracToConst (K := LvlK K₀ n) (lvlToConst n)

/-- **D6c (v2, M-2). `dyn`'s reader instance** on every level over `K₀`. -/
instance lvlToConstInst [CharZero K₀] (n : ℕ) : ToConst K₀ (LvlK K₀ n) := ⟨lvlToConst n⟩

/-- **(goal, M1; v2 M-2) `dyn`'s reader law:** sound and complete along `LvlK.cst n` at every level
(the `K₀` form of `lvlToRat_sound`/`lvlToRat_ratCast`). Its consumer is `logStageK_dyn_ok`. -/
theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := by
  sorry

end Read

/-- **(proved; conservativity)** at `K₀ = ℚ`, `dyn`'s level reader is `lvlToRat`. -/
theorem lvlToConst_ofQ : (n : ℕ) → lvlToConst (K₀ := ℚ) n = lvlToRat n
  | 0 => rfl
  | n + 1 => by
    show fracToConst (lvlToConst n) = _
    rw [lvlToConst_ofQ n]
    rfl

section Read2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [ToConst K₀ K]

/-- **D6c.** The monic part of `R ∈ K[z]` read into `K₀[z]` (`readMonic` with `ℚ ↦ K₀`). -/
def readMonicK (R : Poly K) : Option (Poly K₀) :=
  let cs := (List.range (R.natDegree + 1)).map fun i =>
    (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀)
  if cs.any Option.isNone then none else
    some (CompPoly.CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)

end Read2

/-- **(proved; conservativity)** at `K₀ = ℚ`, `readMonicK` is `readMonic`. -/
theorem readMonicK_ofQ {K : Type} [Field K] [DecidableEq K] [ToRat K] (R : Poly K) :
    readMonicK (K₀ := ℚ) R = readMonic R := rfl

/-- **D6c, M-5 (v2: M-2's corrections). The factor producer** of the log part, **all unverified**:
- `read`: the monic part of a polynomial over `K` read into `K₀[z]`. It is used **twice** today: on
  the resultant `R` (`logPartB`), and **inside dynamic evaluation**, on a split's monic gcd
  (`unitTest`, `Run.lean:210`); M1's stage uses `read` at both places.
- `sqfree`: the squarefree part `Rq` of the read resultant.
- `roots`: explicit roots in `K₀` of `Rq` (each gives a log term only after its `gcd` is built and
  the certificate is checked).
- `factors`: a factorization of **`rest`** (`Rq` with the explicit roots divided out, `restQ`), not
  of `R` (today: `factorsOf rest (Rs rest)`; a proposed factorization passes `factorWitnessOk`'s
  `K₀` form or is replaced by `[rest]`). -/
structure FactorProducer (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] where
  read : Poly K → Option (Poly K₀)
  sqfree : Poly K₀ → Poly K₀
  roots : Poly K₀ → List K₀
  factors : Poly K₀ → List (Poly K₀)

/-- **D6c. The `ℚ` instance is today's path**: `readMonic` (on `R` and in `unitTest`), `sqfreeQ`,
`fastRationalRoots`, and `logStage`'s factor source `Rs := fun R => [R]`, applied to `rest`. -/
def FactorProducer.ofQ (K : Type) [Field K] [DecidableEq K] [ToRat K] : FactorProducer ℚ K :=
  ⟨readMonic, sqfreeQ, Poly.fastRationalRoots, fun rest => [rest]⟩

/-- **D6c, Q4. Over `K₀`: dynamic evaluation only.** No root finder or factorizer over `K₀`: no
explicit roots, the whole `rest` one root sum (dynamic evaluation splits it on demand, reading each
split with `read`). The squarefree part is `R / gcd(R, R′)` as for `ℚ`. Its reader is the
`ToConst K₀ K` instance (on levels: `lvlToConstInst`, law `lvlToConst_lawful`). -/
def FactorProducer.dyn (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] : FactorProducer K₀ K :=
  ⟨readMonicK, fun R => CompPoly.CPolynomial.divR R
      (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R)),
    fun _ => [], fun rest => [rest]⟩

/-! ## D6d. The run over `TowerK K₀` on log towers (`runX`'s recursion, components as parameters) -/

section Run
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6d.** A run's answer over `K₀` (`RunResG` with `ℚ ↦ K₀`). -/
inductive RunResC (K₀ F : Type) [Field K₀] [Field F] where
  | int (v : F) (logs : List (K₀ × F)) (roots : List (RootSumC K₀ F))
  | no
  | internalError
  | notYetImplemented

/-- **D6d (v2, H-1).** The log stage's answer over `K₀`. **v2:** `ok` carries no remainder: the
run recomputes it from `f` and the stage's `(v₀, logs, roots)` and checks it (`checkOkK`). -/
inductive LogResC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
  | no
  | err

/-- Today's answers at `K₀ = ℚ`. -/
def _root_.Risch.Run.RunResG.toC {F : Type} [Field F] [DecidableEq F] : RunResG F → RunResC ℚ F
  | .int v logs roots => .int v logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .internalError => .internalError
  | .notYetImplemented => .notYetImplemented

/-- Today's stage answer at `K₀ = ℚ` (its remainder `p` dropped: the run recomputes it). -/
def _root_.Risch.Run.LogRes.toC {K : Type} [Field K] [DecidableEq K] : LogRes K → LogResC ℚ K
  | .ok v₀ logs roots _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **D6d (v2, H-1). The remainder** after the stage's `v₀`, logs and root sums (`logRemH` with
`ℚ ↦ K₀`, coefficients through `ι`), computed by the run from `f`. -/
def remK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum

/-- **D6d (v2, H-1). The run's check of a stage's `ok`** (`logStageTailH`'s checks): every root sum
passes `rootOkC`, and the recomputed remainder is a polynomial `p` in `t` (`ippEntryX`), which the
run then uses. A stage's `ok` is **checked by the run, not trusted**: `f = Dv₀ + Σ ι(cᵢ)·Duᵢ/uᵢ +
Σ contributions + p` holds by construction, so `f` is elementary iff `p` is, whatever the stage. -/
def checkOkK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Poly K) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then ippEntryX (remK ι η₀ f v₀ logs roots).1 else none

/-- **D6d (v2, H-1). One log level** `K(t)`, `Dt = η₀` (`stepRunG` with `ℚ ↦ K₀`): the stage's
answer, **checked** (`checkOkK`; a failed check is an internal error, never a `no`), the IPP loop
with `LI` on the recomputed `p`, then `down` on the degree-0 remainder. -/
def stepRunK (ι : K₀ →+* K) (stage : LogResC K₀ K) (η₀ : K) (f : Frac K) (LI : K → LIAnswer K)
    (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some p =>
    match ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (v₀ + acc + Frac.C v') (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

/-- **(proved; v2)** at `K₀ = ℚ`, the run's check of a stage's `ok` is `logStageTailH`'s. -/
theorem checkOkK_ofQ (η₀ : K) (f v₀ : Frac K) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    checkOkK (Rat.castHom K) η₀ f v₀ logs (roots.map RootSumC.ofQ) =
      if roots.all rootOkG then ippEntryX (logRemH η₀ f v₀ logs roots).1 else none := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have hι : (Frac.C : K →+* Frac K).comp (Rat.castHom K) = Rat.castHom (Frac K) :=
    Subsingleton.elim _ _
  have hl : ∀ q : ℚ, (Frac.C : K →+* Frac K) (Rat.castHom K q) = (q : Frac K) := by
    intro q; rw [← RingHom.comp_apply, hι]; rfl
  unfold checkOkK remK logRemH
  simp only [List.all_map, Function.comp_def, hι, rootOkC_ofQ, List.map_map, contribK_ofQ, hl]

variable [ToRat K] [FastResultant K]

/-- **(proved; conservativity)** at `K₀ = ℚ`, `stepRunK` on today's stage is `stepRunG`: today's
`ok` always passes the run's check, with today's remainder (`logStage_ok_cond`). -/
theorem stepRunK_ofQ (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K) :
    stepRunK (Rat.castHom K) (logStage η₀ f).toC η₀ f LI (fun a => (down a).toC) =
      (stepRunG η₀ LI down f).toC := by
  unfold stepRunG
  cases h : logStage η₀ f with
  | no => rfl
  | err => rfl
  | ok v₀ logs roots p =>
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    obtain ⟨hr, hp⟩ := logStage_ok_cond η₀ f h
    have hck : checkOkK (Rat.castHom K) η₀ f v₀ logs (roots.map RootSumC.ofQ) = some p := by
      rw [checkOkK_ofQ]
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      simp only [this, ↓reduceIte]
      exact hp
    simp only [LogRes.toC, stepRunK, hck]
    cases ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | no => rfl
    | err => rfl
    | done a₀ acc =>
      simp only
      cases down a₀ with
      | int v' logs' roots' =>
        simp only [RunResG.toC, List.map_append, List.map_map]
        rfl
      | no => rfl
      | internalError => rfl
      | notYetImplemented => rfl

end Run

section Tower
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6d. The run's parameters** (the per-level components; the tower check is `rischK₀`'s). -/
structure RunParamsK (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  /-- the base level's log stage (`Dx = 1`, `D = 0` on `K₀`) -/
  stage0 : Frac K₀ → LogResC K₀ K₀
  /-- the log stage at `T.snoc (log u)`, `Dt = Du/u` (M1: `logStageK` with a `FactorProducer`) -/
  stage : {n : ℕ} → (T : TowerK K₀ n) → (u : LvlK K₀ n) → LvlK K₀ (n + 1) →
    LogResC K₀ (LvlK K₀ n)
  /-- limited integration on level `T` (M2: `limitedIntegrateX` re-typed) -/
  LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)

/-- `∫ p dx` for `p ∈ K₀[x]` (`polyIntQ` with `ℚ ↦ K₀`). -/
def polyIntK (p : Poly K₀) : Poly K₀ :=
  CompPoly.CPolynomial.ofArray ((List.range (p.natDegree + 2)).map fun i =>
    if i = 0 then 0 else p.coeff (i - 1) / i).toArray

/-- **D6d (v2, H-1). The base level** over `K₀` (`baseRun`): the stage, its `ok` checked as at a
log level (`checkOkK`, `Dx = 1`, `D = 0` on `K₀`), the recomputed polynomial part integrated. -/
def baseRunK (stage0 : Frac K₀ → LogResC K₀ K₀) (f : Frac K₀) : RunResC K₀ (Frac K₀) :=
  letI : Differential K₀ := ⟨0⟩
  match stage0 f with
  | .ok v₀ logs roots =>
    match checkOkK (RingHom.id K₀) 1 f v₀ logs roots with
    | some p => .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots
    | none => .internalError
  | .no => .internalError
  | .err => .internalError

/-- **D6d. The run on a tower over `K₀`** (`runX`'s recursion; an exp step is S2b). -/
def runXK (P : RunParamsK K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (runXK P T)
  | _, .snoc _ (.exp _), _ => .notYetImplemented

/-- **D6d. The `ℚ` parameters are today's code:** `logStage` (factor source `[rest]`, i.e.
`FactorProducer.ofQ`'s) and `limitedIntegrateX`. Through `logStageK`: `ofFP_ofQ`. -/
def RunParamsK.ofQ : RunParamsK ℚ where
  stage0 f := letI : Differential ℚ := ⟨0⟩; (logStage (1 : ℚ) f).toC
  stage T u f := letI : Differential (Lvl _) := ⟨T.D⟩; (logStage (T.D u / u) f).toC
  LI T lc w := limitedIntegrateX T lc w

theorem polyIntK_ofQ (p : Poly ℚ) : polyIntK p = polyIntQ p := rfl

theorem cst_eq_castHom' (n : ℕ) : (LvlK.cst n : ℚ →+* Lvl n) = Rat.castHom (Lvl n) :=
  Subsingleton.elim _ _

/-- **(proved; conservativity at the base, v2)** today's base stage passes the run's check. -/
theorem baseRunK_ofQ (f : Frac ℚ) : baseRunK RunParamsK.ofQ.stage0 f = (baseRun f).toC := by
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ))⟩
  unfold baseRunK baseRun
  simp only [RunParamsK.ofQ]
  have hid : RingHom.id ℚ = Rat.castHom ℚ := Subsingleton.elim _ _
  cases h : logStage (1 : ℚ) f with
  | no => rfl
  | err => rfl
  | ok v₀ logs roots p =>
    obtain ⟨hr, hp⟩ := logStage_ok_cond (1 : ℚ) f h
    have hck : checkOkK (RingHom.id ℚ) 1 f v₀ logs (roots.map RootSumC.ofQ) = some p := by
      rw [hid, checkOkK_ofQ]
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      simp only [this, ↓reduceIte]
      exact hp
    simp only [LogRes.toC, hck, RunResG.toC]
    rfl

/-- **(proved; conservativity of the recursion)** with today's parameters, `runXK` is `runX`. -/
theorem runXK_ofQ : {n : ℕ} → (T : Tower n) → (f : Lvl n) →
    runXK RunParamsK.ofQ T f = (runX T f).toC
  | 0, .base, f => baseRunK_ofQ f
  | _, .snoc T (.log u hu), f => by
    letI : Differential (Lvl _) := ⟨T.D⟩
    show stepRunK _ _ _ _ _ (runXK RunParamsK.ofQ T) = _
    have ih : runXK RunParamsK.ofQ T = fun a => (runX T a).toC := funext (runXK_ofQ T)
    rw [ih, cst_eq_castHom']
    exact stepRunK_ofQ (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f
  | _, .snoc _ (.exp _), _ => rfl

end Tower

/-! ## D6c/D6d (v2, M-2): M1's stage signature, and the parameters built from a factor producer -/

section Stage
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6c (v2, M-2): M1's log stage over `K₀`, signature fixed now; body M1's** (Hermite, the
residue exit, the log part with the factor producer `fp`, the IPP entry). `ι` embeds the constants.
Its `ok` needs no obligation (the run checks it, H-1). -/
def logStageK {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (ι : K₀ →+* K)
    (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : LogResC K₀ K :=
  sorry

/-- **(goal, M1; v2 M-2) The stage with today's producer is today's stage** (M-5's conservativity,
in Lean): `logStageK` at `ℚ` with `FactorProducer.ofQ` is `logStage`, its remainder dropped (the
run recomputes it, `checkOkK_ofQ`). Cited by the failure-site row "the factor producer at `ℚ` is
not today's path". -/
theorem logStageK_ofQ {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
    [FastResultant K] (η₀ : K) (f : Frac K) :
    logStageK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f = (logStage η₀ f).toC := by
  sorry

/-- **D6d (v2, M-2). The parameters from a factor producer per level** and a limited integration:
`logStageK` at every level (`ι := LvlK.cst n`; at the base `ι := id`, `Dx = 1`). -/
def RunParamsK.ofFP (fp0 : FactorProducer K₀ K₀) (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n))
    (LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)) :
    RunParamsK K₀ where
  stage0 f := letI : Differential K₀ := ⟨0⟩; logStageK (RingHom.id K₀) fp0 1 f
  stage T u f := letI : Differential (LvlK K₀ _) := ⟨T.D⟩; logStageK (LvlK.cst _) (fp _) (T.D u / u) f
  LI := LI

/-- **(proved from `logStageK_ofQ`; v2 M-2)** today's parameters are `ofFP` with today's producer:
the factor producer is connected to the stage, and `RunParamsK.ofQ` goes through it. -/
theorem RunParamsK.ofFP_ofQ :
    RunParamsK.ofFP (FactorProducer.ofQ ℚ) (fun n => FactorProducer.ofQ (Lvl n))
      (fun T lc w => limitedIntegrateX T lc w) = RunParamsK.ofQ := by
  unfold RunParamsK.ofFP RunParamsK.ofQ
  congr 1
  · funext f
    letI : Differential ℚ := ⟨0⟩
    rw [show RingHom.id ℚ = Rat.castHom ℚ from Subsingleton.elim _ _]
    exact logStageK_ofQ (1 : ℚ) f
  · funext n T u f
    letI : Differential (Lvl n) := ⟨T.D⟩
    show logStageK (LvlK.cst n) (FactorProducer.ofQ (Lvl n)) (T.D u / u) f = _
    rw [cst_eq_castHom']
    exact logStageK_ofQ (T.D u / u) f

/-- **(goal, M1; v2 L-2: the reader's consumer) `dyn`'s stage never errs** on a regular log level
over `K₀`, its `ok` passes the run's check, **and its logs have nonzero coefficients and arguments**
(v3, re-review L-1: `Total.stage_ok`'s exact shape), given `dyn`'s reader law (`lvlToConst_lawful`,
the hypothesis `hlaw`): the stage component of `Total` for `ofFP` with `FactorProducer.dyn`
(`RunParamsK.ofFP_dyn_total`, proved from it). -/
theorem logStageK_dyn_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p, logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f =
        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  sorry

/-- **D6c (v3, re-review L-1). `K₀`'s reader of itself** (`some`), for the base stage's producer.
Not an instance: at `K₀ = ℚ` it would overlap `ToRat ℚ`'s `ToConst ℚ ℚ`. -/
def selfConst (K₀ : Type) : ToConst K₀ K₀ := ⟨some⟩

/-- **(proved)** `selfConst` is lawful along `id`. -/
theorem selfConst_lawful : @ToConstLawful K₀ K₀ _ _ (selfConst K₀) (RingHom.id K₀) :=
  @ToConstLawful.mk K₀ K₀ _ _ (selfConst K₀) (RingHom.id K₀)
    (fun a c h => Option.some.inj h) (fun _ => rfl)

/-- **D6c (v3, re-review L-1). The base stage's producer over `K₀`:** `dyn` reading `K₀` by
`selfConst`. -/
def FactorProducer.dyn0 (K₀ : Type) [Field K₀] [DecidableEq K₀] : FactorProducer K₀ K₀ :=
  @FactorProducer.dyn K₀ _ _ K₀ _ _ (selfConst K₀)

/-- **(goal, M1; v3, re-review L-1: the base counterpart of `logStageK_dyn_ok`)** `dyn0`'s base stage
(`Dx = 1`, `D = 0` on `K₀`) never answers `no` or errs, its `ok` passes the run's check, and its logs
are nonzero: `Total.stage0_ok`'s exact shape for `ofFP` with `FactorProducer.dyn0`. -/
theorem logStageK0_dyn_ok (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧
      checkOkK (RingHom.id K₀) 1 f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  sorry

end Stage

/-! ## D6e. Realizations over `K₀`, the answer, its meaning, and `rischK₀` -/

section Real
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6e. A realization of `T` over `K₀`** (`Realization` with the constant map extending an
embedding `κ : K₀ → C`): `ρ` sends `K₀`'s constants to `C` through `κ`. At `K₀ = ℚ` every
`Realization` is one (`κ := Rat.castHom C`; `Realization.toK`). -/
structure RealizationK {n : ℕ} (T : TowerK K₀ n) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : LvlK K₀ n →+* L
  κ : K₀ →+* C
  cst : ∀ c : K₀, ρ (LvlK.cst n c) = algebraMap C L (κ c)
  deriv : ∀ a, ρ (T.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- **(proved)** every realization of a `ℚ`-tower is a realization over `K₀ = ℚ`. -/
def _root_.Risch.Realization.toK {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Realization T C L) : RealizationK T C L where
  ρ := R.ρ
  κ := Rat.castHom C
  cst c := by
    rw [cst_eq_cast, map_ratCast, Rat.coe_castHom, map_ratCast]
  deriv := R.deriv
  const := R.const
  constants := R.constants
  gen := R.gen

/-- **D6e. The answer over `K₀`** (`RischResult` with D6b's certificate and Tc1's relation). -/
inductive RischResultK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  | integral (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true)
  | notElementary
  | unknown
  | invalidTower (w : TowerRelationK T)

/-- **D6e. What an answer means** in a realization over `K₀` (`RischResult.Holds`). -/
def RischResultK.Holds {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) : RischResultK T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTowerK T
  | .unknown => True

/-- **D6e. `rischK₀`:** a tower check (`checkTowerK` over `ConstSpan`, M2b), then `runXK`, its
`int` certificate checked (`rischB` with `checkTowerIntegralK`). -/
def rischK₀ (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXK P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown

end Real

/-! ## L-1 (v2): today's tower check and relation over `K₀ = ℚ` -/

/-- **(v2, L-1)** a `ℚ` relation is one over `K₀ = ℚ` (`cst_eq_cast`). -/
def _root_.Risch.TowerRelation.toK {n : ℕ} {T : Tower n} (w : TowerRelation T) :
    TowerRelationK T :=
  ⟨w.a, w.deriv_eq, fun c h => w.not_rat c (by rw [h, cst_eq_cast])⟩

/-- **(v2, L-1)** today's tower check's answer over `K₀ = ℚ`. -/
def _root_.Risch.TowerCheck.toK {n : ℕ} {T : Tower n} : TowerCheck T → TowerCheckK T
  | .regular => .regular
  | .relation w => .relation w.toK
  | .failed => .failed

/-- **(v2, L-1)** today's tower check as `rischK₀`'s check at `ℚ`. -/
def checkQ {n : ℕ} (T : Tower n) : TowerCheckK T := (checkTower T).toK

/-- **(proved; item 10, non-vacuity)** S10 quantifies over realizations over `K₀`: at `K₀ = ℚ` every
regular tower has one (`exists_realization` through `Realization.toK`). Over other `K₀`:
`exists_realizationK` (goal, M2). -/
theorem realizationK_nonempty_ofQ {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (C : Type)
    [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (RealizationK T C L) := by
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_realization T hT C
  exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨R.toK⟩⟩

/-- **(goal, M2; v2 M-4) Non-vacuity over `K₀`:** every regular tower over `K₀` has a realization
over any algebraically closed `C` of characteristic `0` **with an embedding `κ : K₀ →+* C`**, and
the realization's constant map is that `κ` (`exists_realization` with `ℚ ↦ K₀`). -/
theorem exists_realizationK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ := by
  sorry

/-- **(proved from S7 and `exists_realizationK`; v2 M-4)** over `QT k`, a realization exists over
any `C` with `k + 1` algebraically independent elements (transcendence degree `≥ k + 1`). Over
`C = ℚ̄` there is none (no `QT k →+* ℚ̄`: S8's `evalQT_none`), and S10 over `QT k` is vacuous there,
correctly. -/
theorem exists_realizationK_QT (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : IsRegularTowerK T)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (RealizationK T C L) := by
  obtain ⟨κ, -⟩ := evalQT_exists k γ hγ
  obtain ⟨L, i1, i2, i3, ρ, -⟩ := exists_realizationK T hT C κ
  exact ⟨L, i1, i2, i3, ⟨ρ⟩⟩

/-! ## S9–S11, restricted to log towers (goals; M1, M2, M4) -/

section Statements
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **S9a (goal, M1).** The certificate over `K₀` is sound in every realization over `K₀`: a
checked certificate is an elementary integral (S14′ over `K₀`; `checkTowerIntegral_sound_gen` with
`rootOkC`/`contribK` and `κ`-coefficients). No regularity, no log-tower hypothesis. -/
theorem integralK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n}
    (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true) (ρ : RealizationK T C L) :
    HasElementaryIntegral L (ρ.ρ f) := by
  sorry

/-- **The component obligations** M1 and M2 discharge for `P` (concrete propositions). **v2 (H-2):**
every field quantifies over **all** `C L : Type u` (as `runX_no` quantifies over `C`), so a level's
field is not vacuous below the top. **v2 (H-1):** no obligation on a stage's `ok` (the run checks
it). On a regular log tower over `K₀`, a stage's `.no` and `LI`'s `.no` are true in every
realization, and the tower check's answers are correct. -/
structure RunParamsK.Sound (P : RunParamsK K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_no : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  LI_no : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
    P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w
  check_relation : ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
    ¬ IsRegularTowerK T
  check_regular : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T

/-- **S10a (goal, M2). Soundness over `K₀`, log towers:** every answer of `rischK₀` holds in every
realization over `K₀`, given the components' obligations (as `rischW_sound` from the stage specs). -/
theorem rischK₀_sound (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{u} P check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀ P check T f).Holds ρ := by
  sorry

/-- **The totality obligations, per component (v2, M-1)**, M1 and M2 discharge for `P` on regular
log towers (P10's totality, decomposed):
- `stage_ok`: the stage never errs, and its `ok` passes the run's check (`checkOkK`), with nonzero
  log coefficients and arguments (M1);
- `stage0_ok`: the base stage never answers `no` or errs, and its `ok` passes the check (M1);
- `LI_ne_fail`: `LI` never fails on a log level's questions (M2);
- `LI_sol_ok` (**v3, re-review L-2**, replacing v2's `ipp_fuel`): each `sol b c` of `LI` on a
  polynomial's leading coefficient passes the IPP check `ippCheckX` (M2). That the fixed loop, with
  its fuel `deg p + 1`, then never errs is a proved consequence (`Total.ippLoop_ne_err`, from
  `ippLoop_ne_err_chk`: each checked step lowers the degree);
- `check_ne_failed`: the tower check never fails (M2b).
The base part's polynomial integration is fixed code, not a parameter: `polyIntK_deriv` (goal).
`run_int_or_no` is proved from `run_int_or_no_of` (goal, M2) and `Total.ippLoop_ne_err`, and S10b
from `run_int_or_no` (proved). -/
structure RunParamsK.Total (P : RunParamsK K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  stage0_ok : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  LI_ne_fail : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T lc (T.D u / u) ≠ .fail
  LI_sol_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n), (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true
  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed

/-- **(goal, M2; v2 M-1: the base part)** the base's polynomial part is integrated: `D(∫p) = p`
over `K₀(x)` (`Dx = 1`). -/
theorem polyIntK_deriv (p : Poly K₀) :
    (TowerK.base : TowerK K₀ 0).D (Frac.mk (RatFn.ofPoly (polyIntK p))) =
      Frac.mk (RatFn.ofPoly p) := by
  sorry

/-- **(proved; v3, re-review L-2)** the IPP loop never errs for an `LI` that never fails and whose
`sol` answers pass `ippCheckX` (`ippLoop_ne_err_of` with the check as hypothesis): each checked
step lowers the degree (`ippNextX_natDegree_lt`), so the fuel `deg p + 1` suffices. -/
theorem ippLoop_ne_err_chk {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)
    (hchk : ∀ (p : Poly K) (b c : K), LI p.leadingCoeff = .sol b c → ippCheckX η₀ p b c = true) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K), p.natDegree < fuel → ippLoop η₀ LI fuel p acc ≠ .err
  | 0, p, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, p, acc, h => by
    unfold ippLoop
    split_ifs with h0
    · exact fun e => by cases e
    · cases hl : LI p.leadingCoeff with
      | fail => exact absurd hl (hLI _)
      | no => simp [ippFromLI]
      | sol b c =>
        have hc := hchk p b c hl
        have hc' := hc
        simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [ippFromLI, hc, ite_true]
        refine ippLoop_ne_err_chk η₀ LI hLI hchk fuel _ _ ?_
        have := ippNextX_natDegree_lt η₀ p b c (Nat.pos_of_ne_zero h0) hc'.2 hc'.1
        omega

/-- **(proved; v3, re-review L-2) The loop's never-err, a consequence of `Total`:** on a regular
log level, the IPP loop with fuel `deg p + 1` never errs (`LI_ne_fail`, `LI_sol_ok`). -/
theorem RunParamsK.Total.ippLoop_ne_err {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  exact ippLoop_ne_err_chk _ _ (fun a => hP.LI_ne_fail T u hu a hT hreg)
    (fun q b c h => hP.LI_sol_ok T u hu q b c hT hreg h) _ _ _ (Nat.lt_succ_self _)

/-- **(goal, M2; v3, re-review L-2) The run's totality from the components and the loop's
never-err** (the hypothesis `hipp`, discharged by `Total.ippLoop_ne_err` in `run_int_or_no`): on a
regular log tower, `runXK` answers a checked `int` or `no`. -/
theorem RunParamsK.Total.run_int_or_no_of {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by
  sorry

/-- **(proved from `run_int_or_no_of` and `Total.ippLoop_ne_err`; v2 M-1, v3 L-2) The run's
totality from the components:** on a regular log tower, `runXK` answers a checked `int` or `no`. -/
theorem RunParamsK.Total.run_int_or_no {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no :=
  hP.run_int_or_no_of (fun T u hu p hT hreg => hP.ippLoop_ne_err T u hu p hT hreg) T f hT hreg

/-- **(proved from the goals `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `lvlToConst_lawful`; v3,
re-review L-1)** `dyn`'s stages discharge `Total`'s stage components **exactly**: replacing any
total parameter set's stages by `ofFP` with `dyn0`/`dyn` keeps it total. -/
theorem RunParamsK.ofFP_dyn_total {Q : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hQ : Q.Total check) :
    (RunParamsK.ofFP (FactorProducer.dyn0 K₀) (fun n => FactorProducer.dyn K₀ (LvlK K₀ n))
      (fun T lc w => Q.LI T lc w)).Total check :=
  ⟨fun T u hu f hT hreg => logStageK_dyn_ok (fun n => lvlToConst_lawful n) T u hu f hT hreg,
    fun f => logStageK0_dyn_ok f, hQ.LI_ne_fail, hQ.LI_sol_ok, hQ.check_ne_failed⟩

/-- **S10b (proved from `run_int_or_no`; v2 M-1). Totality on log towers over `K₀`:** never
`unknown`. -/
theorem rischK₀_total_log (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.Total check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀ P check T f ≠ .unknown := by
  unfold rischK₀
  beta_reduce
  cases hc : check T with
  | relation w => simp
  | failed => exact absurd hc (hP.check_ne_failed T)
  | regular =>
    rcases hP.run_int_or_no T f hT (hreg T hc) with ⟨v, logs, roots, hr, hck⟩ | hr
    · simp only [hr, hck, dite_true]
      simp
    · simp only [hr]
      simp

/-- **(goal, M2; v2 M-1: non-vacuity of `Sound`)** today's parameters and tower check satisfy the
soundness obligations (from `logStage_no`, `limitedIntegrateX`'s soundness, `checkTower`'s). -/
theorem RunParamsK.ofQ_sound : RunParamsK.Sound.{u} RunParamsK.ofQ checkQ := by
  sorry

/-- **(goal, M2; v2 M-1: non-vacuity of `Total`)** today's parameters and tower check satisfy the
totality obligations (P10's totality with `runXK_ofQ`, `checkTowerIntegralK_ofQ`,
`checkTower_ne_failed`). -/
theorem RunParamsK.ofQ_total : RunParamsK.ofQ.Total checkQ := by
  sorry

/-- The `ℚ` answer as one over `K₀ = ℚ` (**v2, L-1:** `invalidTower` kept, `TowerRelation.toK`). -/
def _root_.Risch.RischResult.toK {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → RischResultK T f
  | .integral c h => .integral c.toK ((checkTowerIntegralK_ofQ T f c).trans h)
  | .notElementary => .notElementary
  | .unknown _ => .unknown
  | .invalidTower w => .invalidTower w.toK

/-- **(proved; conservativity of the meaning)** at `K₀ = ℚ`, an answer over `K₀` means in
`ρ.toK` exactly what today's answer means in `ρ`; **v2 (L-1):** `invalidTower` included, through
`isRegularTowerK_rat_iff`. -/
theorem RischResult.toK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L)
    (r : RischResult T f) : r.toK.Holds ρ.toK ↔ r.Holds ρ := by
  cases r with
  | integral c hc => exact Iff.rfl
  | notElementary => exact Iff.rfl
  | unknown _ => exact Iff.rfl
  | invalidTower _ => exact not_congr (isRegularTowerK_rat_iff T)

/-- **S10c (goal, M2). Conservativity at `ℚ`, log towers:** with today's parameters and today's
tower check (`checkQ`), `rischK₀` is `risch`, verdict **and certificate** (`RischResult.toK`), on
every log tower (**v2, L-1:** irregular towers included). With `runXK_ofQ` (proved) and
`checkTowerIntegralK_ofQ` (proved), the remaining work is `risch`'s log-tower dispatch (`runUW`'s
`isLogB` branch, `rischB`). -/
theorem rischK₀_ofQ {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) :
    (risch T f).toK = rischK₀ RunParamsK.ofQ checkQ T f := by
  sorry

/-- **v2 (M-3). F5's structure:** a differential field `L ⊇ C` and algebraically independent
constants `γ`, with images `gen` of the tower's generators `x, t₁, …, tₙ` satisfying the tower's
equations **under `cᵢ ↦ γᵢ`**: any ring map sending `cᵢ ↦ γᵢ` and the generators to `gen` sends
`D(genⱼ)` to `gen ⱼ′`. No map on `QT k` is given (that is what S11 builds): with dependent `γ` there
may be none (`evalQT_none`). **v3 (re-review H-1):** `gen` is algebraically independent over `C`
(`gen_indep`), so with `indep` the family `γ ∪ gen` is algebraically independent over `ℚ` and the
substitution exists (S7 and the universal property of the purely transcendental levels), so `eqns`
is not vacuous. Without it, `gen := 0` satisfied every v2 field vacuously (the reviewer's `degen`,
a permanent negative control in Appendix D: `F5Model_C0_empty`). -/
structure F5Model (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (C L : Type) [Field C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (γ : Fin (k + 1) → C) where
  indep : AlgebraicIndependent ℚ γ
  gen : Fin (n + 1) → L
  gen_indep : AlgebraicIndependent C gen
  eqns : ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
    (∀ j, σ (LvlK.gens n j) = gen j) → ∀ j, σ (T.D (LvlK.gens n j)) = (gen j)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  top : IntermediateField.adjoin C (Set.range gen) = ⊤

/-- **S11 (goal, M4; v2 M-3: F5's transfer, log towers).** Over a model `M` of the tower with
algebraically independent constants `γ`, a `notElementary` over `QT k` holds: the substitution
`σ` (`cᵢ ↦ γᵢ`, generators to `M.gen`) **exists** (S7's `evalQT_exists`, extended through the
tower), and for it `σ f` has no elementary integral. **Proof (v3, re-review H-1):** S7
(`evalQT_exists`, `M.indep`) gives `κ : QT k →+* C` with `cᵢ ↦ γᵢ`; since `M.gen` is algebraically
independent over `C` (`M.gen_indep`), hence over `κ(QT k)`, the universal property of the purely
transcendental levels `QT k(x)(t₁)…(tₙ)` extends `algebraMap C L ∘ κ` to `σ` with generators to
`M.gen`, level by level (each level is a rational function field in one variable over the previous;
its generator is transcendental over the image of the previous level); `M.eqns` makes `σ`
commute with `D` on the generators, hence everywhere, and `M.const`, `M.constants`, `M.top` make
it a `RealizationK T C L`; S10a applies to it (`hP` quantifies over all `(C, L)`, H-2), and to any
other such `σ` likewise (the second conjunct). -/
theorem notElem_transfer_indep (k : ℕ) (P : RunParamsK (QT k))
    (check : {n : ℕ} → (T : TowerK (QT k) n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{0} P check) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (f : LvlK (QT k) n) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (γ : Fin (k + 1) → C) (M : F5Model k T C L γ)
    (h : rischK₀ P check T f = .notElementary) :
    (∃ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) ∧
        ∀ j, σ (LvlK.gens n j) = M.gen j) ∧
      ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
        (∀ j, σ (LvlK.gens n j) = M.gen j) → ¬ HasElementaryIntegralAnyConstants L (σ f) := by
  sorry

/-- **F5's bridge (goal, M4; v3.2, targeted check L-1, the lead 2026-11-18).** Every realization
`ρ` over `QT k` of a regular log tower, at algebraically independent constants (`ρ.κ (cvar k i) =
γ i`), gives an `F5Model` with `gen := ρ ∘ gens`. So S11 applies to **every** realization over
independent constants (F5's transfer as ADR 0026 states it: the consumer discharges only
`AlgebraicIndependent ℚ γ`). **Proof sketch (M4):** `indep := hγ`; `gen j := ρ.ρ (gens j)`.
`gen_indep` is the substantive step (to be named `RealizationK.gens_indep` at M4): regular `T` ⇒
`ρ ∘ gens` algebraically independent over `C`. A log generator algebraic over a differential field
with the same constants lies in it; that would give a new constant of `T` after the **descent**
from `C` to `QT k`: (1) the constants of `Frac (C ⊗_{QT k} K)` are `C`; (2) a `v` in that field
with `Dv ∈ K` can be replaced by one in `K` (trace for the algebraic part of `C`, specialization
for the transcendental part). `eqns`: a ring map out of `LvlK (QT k) n` is fixed by its values on
the `cᵢ` and the generators, so every such `σ` is `ρ.ρ`, which commutes with `D` (`ρ.deriv`).
`const`, `constants` are `ρ`'s; `top` from `ρ.gen` (`ρ`'s image is generated over `C` by the
images of the `cᵢ`, in `C`, and of the generators). `hT` (log) is used only by `gen_indep`'s
sketch, which is the log case; the exp case is S2b's. `IsAlgClosed C` is S11's own hypothesis. -/
theorem F5Model.ofRealizationK (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) (γ : Fin (k + 1) → C)
    (hκ : ∀ i, ρ.κ (cvar k i) = γ i) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ M : F5Model k T C L γ, ∀ j, M.gen j = ρ.ρ (LvlK.gens n j) := by
  sorry

/-- **(proved from S7, `exists_realizationK` and `F5Model.ofRealizationK`; v3.1 goal, v3.2 proved,
the lead 2026-11-18: S11's non-vacuity, item 10)** over every algebraically closed `C` of
characteristic `0` with `k + 1` algebraically independent elements `γ`, every regular log tower
over `QT k` has an `F5Model` over some `L`. S11's hypotheses are therefore satisfiable on every
regular log tower, at the same `(C, γ)` as `exists_realizationK_QT`. Over `C = ℚ̄` there is no
such `γ` (S8's `evalQT_none`), so none is claimed there. `hreg` is necessary (targeted check L-3):
on `ℚ(c)(x)(log x)(log x)` every model gives `σ` (S11's first conjunct), `σ (t₂ − t₁)` is a
constant, so in `C`, contradicting `gen_indep`. `hT` is used only through the bridge. -/
theorem exists_F5Model (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (F5Model k T C L γ) := by
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ hγ
  obtain ⟨L, i1, i2, i3, ρ, hρ⟩ := exists_realizationK T hreg C κ
  obtain ⟨M, -⟩ := F5Model.ofRealizationK k T hT hreg ρ γ (fun i => hρ ▸ hκ i) hγ
  exact ⟨L, i1, i2, i3, ⟨M⟩⟩

end Statements

/-! ## M-1: K1 (`IsQLogForm`) is outside S10 under scope (b)

`runX` (P10) asks no `PLDQ` question and consults no K1 lemma: K1 serves B1's decidedness on exp
levels (S2b). The stage parameter `RunParamsK.stage` and `LI` above have no `IsQLogForm` argument,
and none of S9–S11's hypotheses mention it; `x^c` (`Db = c·x′/x`, `c ∉ ℚ`) is an exp step,
`runXK`'s `.notYetImplemented` branch (S2b). -/

/-- **(proved)** an exp step is outside `runXK` (S2b), whatever the parameters. -/
theorem runXK_exp {K₀' : Type} [Field K₀'] [DecidableEq K₀'] [CharZero K₀']
    (P : RunParamsK K₀') {n : ℕ} (T : TowerK K₀' n) (b : LvlK K₀' n)
    (f : LvlK K₀' (n + 1)) : runXK P (T.snoc (.exp b)) f = .notYetImplemented := rfl

end Risch.S2
```

## Appendix D: `Part2Tests.lean` (Part 2 tests, v3; unchanged in v3.2)

```lean
/-! # ADR 0039 Part 2 tests: D6 sanity tests, the K₀ checker, the intLimFrom path test -/
namespace Risch.S2.T2
open Risch Risch.Run Risch.S2 Risch.P11b Risch.Rde

/-! ## D6d at `ℚ`: `runXK` with today's parameters is `runX` (proved: `runXK_ofQ`; these guards
check the computation, and that `RunResC`'s components are compared, not only kinds) -/

def kindC {K₀ F : Type} [Field K₀] [Field F] : RunResC K₀ F → String
  | .int .. => "int" | .no => "no" | .internalError => "err" | .notYetImplemented => "nyi"

def kindG {F : Type} [Field F] [DecidableEq F] : RunResG F → String
  | .int .. => "int" | .no => "no" | .internalError => "err" | .notYetImplemented => "nyi"

def sameRun {n : ℕ} (a : RunResC ℚ (Lvl n)) (b : RunResG (Lvl n)) : Bool :=
  match a, b with
  | .int v logs roots, .int v' logs' roots' =>
    v == v' && logs == logs' && roots.length == roots'.length
  | .no, .no => true
  | .internalError, .internalError => true
  | .notYetImplemented, .notYetImplemented => true
  | _, _ => false

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0

-- base level: `∫ 1/x = log x` (a log term), `∫ x = x²/2`, `∫ 1/(x²+1)` (a root sum)
#guard sameRun (runXK RunParamsK.ofQ Tower.base (1 / x0)) (runX Tower.base (1 / x0))
#guard sameRun (runXK RunParamsK.ofQ Tower.base x0) (runX Tower.base x0)
#guard sameRun (runXK RunParamsK.ofQ Tower.base (1 / (x0 ^ 2 + 1)))
  (runX Tower.base (1 / (x0 ^ 2 + 1)))
#guard kindC (runXK RunParamsK.ofQ Tower.base (1 / (x0 ^ 2 + 1))) == "int"
-- `ℚ(x)(log x)`: `∫ log x` (int), `∫ 1/log x` (no: li), `∫ 1/(x·log x)` (log log x)
#guard sameRun (runXK RunParamsK.ofQ Tlog t1) (runX Tlog t1)
#guard sameRun (runXK RunParamsK.ofQ Tlog (1 / t1)) (runX Tlog (1 / t1))
#guard kindC (runXK RunParamsK.ofQ Tlog (1 / t1)) == "no"
#guard sameRun (runXK RunParamsK.ofQ Tlog (1 / (u x0 * t1))) (runX Tlog (1 / (u x0 * t1)))
-- `∫ log x/(x+1)` (dilogarithm): the stage passes (a polynomial in `t`), IPP's `LI` answers `no`
#guard sameRun (runXK RunParamsK.ofQ Tlog (u (1 / (x0 + 1)) * t1)) (runX Tlog (u (1 / (x0 + 1)) * t1))
#guard kindC (runXK RunParamsK.ofQ Tlog (u (1 / (x0 + 1)) * t1)) == "no"
-- degenerate input `f = 0`
#guard sameRun (runXK RunParamsK.ofQ Tlog 0) (runX Tlog 0)
-- an exp step: `.notYetImplemented` on both (S2b)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)
#guard kindC (runXK RunParamsK.ofQ Texp t1) == "nyi"

-- a negative control for `sameRun`: different answers are told apart
#guard !sameRun (runXK RunParamsK.ofQ Tower.base x0) (runX Tower.base (2 * x0))

/-! ## D6b over `K₀ = ℚ(c)`: `∫ c/x = c·log x`, checked by `checkTowerIntegralK` -/

abbrev c : QT 0 := cvar 0 0
abbrev B : TowerK (QT 0) 0 := TowerK.base
abbrev X : LvlK (QT 0) 0 := LvlK.x 0
abbrev cc (a : QT 0) : LvlK (QT 0) 0 := LvlK.cst 0 a

def certC (k : QT 0) (v : LvlK (QT 0) 0) : TowerIntegralCertK B (cc c / X) := ⟨v, [(k, X)], []⟩

-- honest: `c/x = D 0 + c·(Dx/x)`
#guard checkTowerIntegralK B (cc c / X) (certC c 0)
-- forgeries: wrong coefficient (`2c`, the rational `1`), a zero coefficient, a wrong `v`
#guard !checkTowerIntegralK B (cc c / X) (certC (2 * c) 0)
#guard !checkTowerIntegralK B (cc c / X) (certC 1 0)
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, X), (0, X)], []⟩
#guard !checkTowerIntegralK B (cc c / X) (certC c X)
-- a log argument `0` (degenerate witness) is rejected
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, 0)], []⟩
-- the equation holds (`c·D0/0 = 0`) but a log argument is `0`: rejected only by `cu.2 ≠ 0`
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, X), (c, 0)], []⟩
-- `∫ c = c·x` (a polynomial part; `c` constant): honest and a forgery
#guard checkTowerIntegralK B (cc c) ⟨cc c * X, [], []⟩
#guard !checkTowerIntegralK B (cc c) ⟨X, [], []⟩

/-! ## The `intLimFrom` path test reaching `c ∉ ℚ` (review M-5)

Over the level `K = ℚ(c)(x)` (`LvlK (QT 0) 0`, `Dx = 1`, `Dc = 0`), `η₀ = 1/x`. The question is
`α = s·η₀ + Dz` with `s ∈ ℤ`. **Stand-in** (checklist item 6; recorded in ADR 0039 §14): the level's
limited integration is not yet over `K₀` (M2), so `liStd` answers `(0, α/η₀)` only when `α/η₀` is a
constant (a checked, correct answer: `α = D 0 + (α/η₀)·η₀`, `D(α/η₀) = 0`). `intLimFrom` then reads
the constant with the lawful reader (D4/S5): for `α = c/x` it reads `none` (`c ∉ ℚ`) and answers
`.no`, correctly (`c ∉ ℤ`). -/

instance : ToRat (LvlK (QT 0) 0) := inferInstanceAs (ToRat (Frac (QT 0)))

def DB : LvlK (QT 0) 0 → LvlK (QT 0) 0 := fun a => (B.D a)

def liStd (α η₀ : LvlK (QT 0) 0) : Option (LIAnswer (LvlK (QT 0) 0) × List Unit) :=
  let s := α / η₀
  if DB s = 0 then some (.sol 0 s, []) else none

def ilKind : Option (IntLimAns (LvlK (QT 0) 0) × List Unit) → String
  | some (.yes m _, _) => s!"yes {m}"
  | some (.no, _) => "no"
  | none => "none"

-- the stand-in's answer is checked: `α = D 0 + s·η₀` and `D s = 0`
#guard (match liStd (cc c / X) (1 / X) with
  | some (.sol b s, _) => decide (cc c / X = DB b + s * (1 / X)) && decide (DB s = 0)
  | _ => false)
-- the reader reaches `none` on `c ∉ ℚ` ...
#guard (ToRat.toRat? (cc c)).isNone
-- ... so `intLimFrom` answers `no` through the `none → .no` exit (completeness, M-2)
#guard ilKind (intLimFrom liStd (cc c / X) (1 / X)) == "no"
-- honest control: `α = 3/x` gives `yes 3`
#guard ilKind (intLimFrom liStd (cc 3 / X) (1 / X)) == "yes 3"
-- `α = (1/2)/x`: read, but not an integer: `no` through the `den ≠ 1` exit
#guard ilKind (intLimFrom liStd (cc (1 / 2) / X) (1 / X)) == "no"
-- `α = x` (not of the form): the stand-in has no answer, `intLimFrom` none
#guard ilKind (intLimFrom liStd X (1 / X)) == "none"

/-! ## M-1: `runXK` leaves exp steps to S2b whatever its parameters (`runXK_exp`): `e^{c·x}` over
`ℚ(c)(x)` (and `x^c = exp(c·log x)` over `ℚ(c)(x)(log x)`, likewise an exp step) is
`.notYetImplemented` -/

abbrev Txc : TowerK (QT 0) 1 := TowerK.base.snoc (.exp (cc c * X))
example (P : RunParamsK (QT 0)) (f : LvlK (QT 0) 1) : runXK P Txc f = .notYetImplemented := rfl


/-! ## v2 (M-2): `dyn`'s level reader (`lvlToConst`; law `lvlToConst_lawful`, goal M1) -/

-- over `ℚ(c)`: `c` is read at level 0 and level 1; `x`, `t` and `c·x` are not constants
#guard lvlToConst (K₀ := QT 0) 0 (cc c) == some c
#guard lvlToConst (K₀ := QT 0) 0 X == none
#guard lvlToConst (K₀ := QT 0) 0 (cc c * X) == none
#guard lvlToConst (K₀ := QT 0) 1 (LvlK.cst 1 c) == some c
#guard lvlToConst (K₀ := QT 0) 1 (LvlK.t 0) == none
-- a constant written as a quotient (`(c·x)/x`) is read after normalization
#guard lvlToConst (K₀ := QT 0) 0 (cc c * X / X) == some c
-- at `ℚ` it is `lvlToRat` (proved: `lvlToConst_ofQ`)
#guard lvlToConst (K₀ := ℚ) 1 (3 : Lvl 1) == some 3
#guard lvlToConst (K₀ := ℚ) 1 (u x0) == none

/-! ## v2 (H-1): a stage's `ok` is checked by the run (review P1, permanent negative controls)

The run recomputes the remainder from `f` and the stage's `(v₀, logs, roots)` (`checkOkK`); a stage
cannot hand IPP a remainder of its choosing. Review P1 (`.ok 0 [] [] ((1/(x+1))·t)` on every input,
which made v1 answer `notElementary` on `∫ D(x)`) is no longer expressible: `LogResC.ok` has no
remainder. Its closest form (`ok 0 [] []` everywhere) and two forgeries are run below. -/

def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- `∫ D(x) = x` at level 1 of `ℚ(x)(log x)`. -/
abbrev fD : Lvl 1 := Tlog.D (LvlK.x 1)
/-- `D(x·log x) = log x + 1`. -/
abbrev fE : Lvl 1 := Tlog.D (LvlK.x 1 * t1)

/-- Review P1's closest form: a stage answering `ok 0 [] []` on every input. -/
def P1 : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun _ _ _ => .ok 0 [] [] }

/-- A forged root sum (`R = 0`): fails `rootOkC`. -/
def badRS : RootSumC ℚ (Lvl 1) := ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩

/-- A stage answering `ok` with the forged root sum. -/
def P1r : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun {n} _ _ _ =>
  match n with
  | 0 => .ok 0 [] [badRS]
  | _ + 1 => .ok 0 [] [] }

/-- A stage answering `ok` with forged logs `(1, x)` and `(−1, x)` (a wrong but harmless split). -/
def P1l : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun {n} _ _ _ =>
  match n with
  | 0 => .ok 0 [(1, LvlK.up (LvlK.x 0)), (-1, LvlK.up (LvlK.x 0))] []
  | _ + 1 => .ok 0 [] [] }

-- honest controls (today's parameters)
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fD) == "integral"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fE) == "integral"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog (u (1 / (x0 + 1)) * t1)) == "notElementary"
-- P1: v1 answered `notElementary` on `∫ D(x)`; v2 recomputes the remainder (`1`) and answers `integral`
#guard kindK (rischK₀ P1 checkQ Tlog fD) == "integral"
#guard kindK (rischK₀ P1 checkQ Tlog fE) == "integral"
-- P1 on `∫ log x/(x+1)`: the remainder is `f` itself, IPP's `no` is sound: `notElementary`
#guard kindK (rischK₀ P1 checkQ Tlog (u (1 / (x0 + 1)) * t1)) == "notElementary"
-- P1 on `∫ 1/log x`: the recomputed remainder `1/t` is not a polynomial: an internal error, never `no`
#guard kindK (rischK₀ P1 checkQ Tlog (1 / t1)) == "unknown"
#guard kindC (runXK P1 Tlog (1 / t1)) == "err"
-- the forged root sum fails `rootOkC`: an internal error, never `no`
#guard kindC (runXK P1r Tlog fD) == "err"
-- the forged logs are checked through the remainder: still a correct, checked `integral`
#guard kindK (rischK₀ P1l checkQ Tlog fD) == "integral"

/-! ## v2 (H-2): `Sound` quantifies over every `(C, L)` (review P2, permanent negative control)

Review P2: an `LI` answering `no` at level 0 only. v1's `Sound` at the top realization's `(C, L)`
was vacuous at level 0, so P2 satisfied it while the run answered `notElementary` on
`∫ (log x + 1) = x·log x`. v2's `LI_no` quantifies over all `(C, L)`; P2 **fails** it
(`not_sound_P2`, proved: `1 = (x)′ + 0·w` in a realization of `ℚ(x)`). -/

def lyingLI : {n : ℕ} → (T : TowerK ℚ n) → LvlK ℚ n → LvlK ℚ n → LIAnswer (LvlK ℚ n)
  | 0, _, _, _ => .no
  | _ + 1, T, lc, w => limitedIntegrateX T lc w

def P2 : RunParamsK ℚ := { RunParamsK.ofQ with LI := fun T lc w => lyingLI T lc w }

-- the run with P2 still answers `notElementary` on `∫ (log x + 1)` (so `Sound` must exclude P2)
#guard kindK (rischK₀ P2 checkQ Tlog fE) == "notElementary"

theorem not_sound_P2 : ¬ RunParamsK.Sound.{0} P2 checkQ := by
  intro hS
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
  apply hS.LI_no Tower.base 1 1 trivial ((isRegularTowerK_rat_iff _).2 IsRegularTower.base) rfl
    (AlgebraicClosure ℚ) L R.toK
  refine ⟨R.ρ (LvlK.x 0), 0, by simp, ?_⟩
  rw [zero_mul, add_zero]
  have h := R.deriv (LvlK.x 0)
  rw [Tower.D_base_x] at h
  exact h

/-! ## v2 (L-1): `invalidTower` kept at `ℚ` (`TowerRelation.toK`, `checkQ`); S10c's evidence -/

/-- `ℚ(x)(log x)(log 2x)`: `log 2x − log x` is a new constant (irregular). -/
theorem x1_ne : (u (2 * x0)) ≠ 0 :=
  (map_ne_zero (LvlK.up (K := ℚ) (n := 0))).mpr (mul_ne_zero two_ne_zero x0_ne)
abbrev Tbad : Tower 2 := Tlog.snoc (.log (u (2 * x0)) x1_ne)

def kindCk {n : ℕ} {T : Tower n} : TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | .failed => "failed"

#guard kindCk (checkQ Tbad) == "relation"
#guard kindCk (checkQ Tlog) == "regular"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tbad (LvlK.t 1)) == "invalidTower"
-- S10c's evidence: `(risch T f).toK` and `rischK₀ ofQ checkQ T f` agree in kind (goal `rischK₀_ofQ`)
#guard kindK (risch Tbad (LvlK.t 1)).toK == kindK (rischK₀ RunParamsK.ofQ checkQ Tbad (LvlK.t 1))
#guard kindK (risch Tlog fD).toK == kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fD)
#guard kindK (risch Tlog (1 / t1)).toK == kindK (rischK₀ RunParamsK.ofQ checkQ Tlog (1 / t1))
#guard kindK (risch Tlog (1 / t1)).toK == "notElementary"
#guard kindK (risch Tower.base (1 / (x0 ^ 2 + 1))).toK ==
  kindK (rischK₀ RunParamsK.ofQ checkQ Tower.base (1 / (x0 ^ 2 + 1)))

/-! ## v3 (re-review L-1, L-3): forged stage logs and `v₀` (permanent negative controls)

The reviewer's forgeries at the log level of `ℚ(x)(log x)` (`cex/Cex2.lean`). A zero log
coefficient or a zero log argument passes `checkOkK` (the remainder is unchanged), so the run answers
`int`, and the certificate check rejects it: `unknown` on an elementary integrand. That is why
`Total.stage_ok` (and `logStageK_dyn_ok`) require nonzero logs. `v₀ = 1/t` leaves a remainder that
is not a polynomial: an internal error on every input, never `no`. -/

abbrev tt : Frac (Lvl 0) := LvlK.t 0

/-- `ofQ` with the level-1 stage replaced by a fixed forged answer (the reviewer's `forge`). -/
def forge (a : LogResC ℚ (Lvl 0)) : RunParamsK ℚ :=
  { RunParamsK.ofQ with stage := fun {n} _ _ _ => match n with
      | 0 => a
      | _ + 1 => .ok 0 [] [] }

/-- the reviewer's elementary (`D x`, `log x + 1`, `1/(x log x)`, `log x`, `1/x`, `0`, `x log x`) and
non-elementary (`1/log x`, `log x/(x+1)`, `log² x/(x+1)`) integrands -/
def elemI : List (Lvl 1) := [fD, fE, 1 / (u x0 * t1), t1, u (1 / x0), 0, u x0 * t1]
def nonelemI : List (Lvl 1) := [1 / t1, u (1 / (x0 + 1)) * t1, u (1 / (x0 + 1)) * t1 ^ 2]

-- zero coefficient `(0, t)`: the run answers `int`, the certificate check rejects it (`unknown`)
#guard kindC (runXK (forge (.ok 0 [(0, tt)] [])) Tlog fD) == "int"
#guard elemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(0, tt)] [])) checkQ Tlog g) == "unknown"
-- zero argument `(1, 0)`: likewise
#guard kindC (runXK (forge (.ok 0 [(1, 0)] [])) Tlog fD) == "int"
#guard elemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(1, 0)] [])) checkQ Tlog g) == "unknown"
-- neither forgery gives a false answer on a non-elementary integrand (never `integral`)
#guard nonelemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(0, tt)] [])) checkQ Tlog g) != "integral"
#guard nonelemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(1, 0)] [])) checkQ Tlog g) != "integral"
-- `v₀ = 1/t`: the remainder is not a polynomial: an internal error on every input, never `no`
#guard (elemI ++ nonelemI).all fun g => kindC (runXK (forge (.ok (1 / tt) [] [])) Tlog g) == "err"
#guard (elemI ++ nonelemI).all fun g =>
  kindK (rischK₀ (forge (.ok (1 / tt) [] [])) checkQ Tlog g) == "unknown"
-- honest control: today's stage on the same integrands is never `unknown` (P10's totality)
#guard (elemI ++ nonelemI).all fun g => kindK (rischK₀ RunParamsK.ofQ checkQ Tlog g) != "unknown"

/-! ## v3 (re-review H-1): the degenerate model `degen` is not an `F5Model` (permanent negative control)

The reviewer's `degen` (`cex/Cex2.lean`): `C0 = \overline{ℚ(X₀)}`, `γ0 = X₀`, `L := C0` with the zero
derivation, over `ℚ(c)(x)(log x)`, and `gen := 0`. It satisfies every field of v2's `F5Model`
(`degen_v2_fields`: `eqns` holds vacuously, no ring map sends `x ↦ 0`), and made S11 forbid every
sound `notElementary` there. v3's `gen_indep` excludes it, and every other model with `L = C0`
(`F5Model_C0_empty`). -/

abbrev C0 := AlgebraicClosure (FractionRing (MvPolynomial (Fin 1) ℚ))

noncomputable def γ0 : Fin 1 → C0 := fun i =>
  algebraMap (FractionRing (MvPolynomial (Fin 1) ℚ)) C0
    (algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.X i))

theorem γ0_indep : AlgebraicIndependent ℚ γ0 := by
  have h := MvPolynomial.algebraicIndependent_X (Fin 1) ℚ
  have hf : Function.Injective (algebraMap (MvPolynomial (Fin 1) ℚ) C0) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin 1) ℚ)
      (FractionRing (MvPolynomial (Fin 1) ℚ)) C0]
    exact (algebraMap (FractionRing (MvPolynomial (Fin 1) ℚ)) C0).injective.comp
      (IsFractionRing.injective (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)))
  have := h.map' (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 1) ℚ) C0) hf
  convert this using 1
  funext i
  simp only [γ0, Function.comp_apply, IsScalarTower.toAlgHom_apply]
  rw [← IsScalarTower.algebraMap_apply]

theorem xQ_ne : (LvlK.x 0 : LvlK (QT 0) 0) ≠ 0 := LvlK.x_ne_zero 0
/-- `ℚ(c)(x)(log x)`. -/
abbrev TlogQ : TowerK (QT 0) 1 := TowerK.base.snoc (.log (LvlK.x 0) xQ_ne)

theorem gens_ne : (LvlK.gens 1 0 : LvlK (QT 0) 1) ≠ 0 := by
  show LvlK.up (LvlK.x 0) ≠ 0
  exact (map_ne_zero _).mpr xQ_ne

open scoped Differential in
/-- **The control is non-vacuous:** `degen`'s data satisfies every field of v2's `F5Model` (`indep`,
`eqns`, `const`, `constants`, `top`), so `gen_indep` is what excludes it. -/
theorem degen_v2_fields :
    letI : Differential C0 := ⟨0⟩
    AlgebraicIndependent ℚ γ0 ∧
    (∀ σ : LvlK (QT 0) 1 →+* C0, (∀ i, σ (LvlK.cst 1 (cvar 0 i)) = algebraMap C0 C0 (γ0 i)) →
      (∀ j, σ (LvlK.gens 1 j) = (0 : Fin 2 → C0) j) →
      ∀ j, σ (TlogQ.D (LvlK.gens 1 j)) = ((0 : Fin 2 → C0) j)′) ∧
    (∀ c : C0, (algebraMap C0 C0 c)′ = 0) ∧ (∀ y : C0, y′ = 0 → y ∈ (algebraMap C0 C0).range) ∧
    IntermediateField.adjoin C0 (Set.range (0 : Fin 2 → C0)) = ⊤ := by
  letI : Differential C0 := ⟨0⟩
  refine ⟨γ0_indep, fun σ _ hg => ?_, fun _ => rfl, fun y _ => ⟨y, rfl⟩, ?_⟩
  · exact absurd (hg 0) ((map_ne_zero σ).mpr gens_ne)
  · rw [eq_top_iff]
    intro y _
    exact IntermediateField.algebraMap_mem _ y

/-- `degen`'s `gen := 0` fails `gen_indep`. -/
theorem degen_not_gen_indep : ¬ AlgebraicIndependent C0 (0 : Fin 2 → C0) :=
  fun h => h.ne_zero 0 rfl

/-- **(permanent negative control, re-review H-1)** no `F5Model` over `C0` with `L = C0` exists
(whatever the derivation): every element of `C0` is algebraic over `C0`, so no `gen` is
algebraically independent. In particular `degen` is not an `F5Model`. -/
theorem F5Model_C0_empty [Differential C0] : IsEmpty (F5Model 0 TlogQ C0 C0 γ0) :=
  ⟨fun M => M.gen_indep.transcendental 0 (by
    simpa using isAlgebraic_algebraMap (R := C0) (A := C0) (M.gen 0))⟩

end Risch.S2.T2
```
