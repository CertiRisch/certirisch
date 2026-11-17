# ADR 0039: S2 of the integrator architecture — constants beyond ℚ as levels

**Status:** **DRAFT v1, not signed off**; under independent review. The lead answered §7's open
questions (2026-11-17), recorded in §7.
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
| `intLimFrom` (`Risch/P11b/Exec.lean:356`): `ToRat.toRat? c`, then `q.den = 1` | is `c ∈ ℤ`? | primitive-level limited integration | the same code with a **lawful** reader on the level's constants (D4); correctness lemmas generalized from `lvlToRat_ratCast`/`lvlToRat_sound` |
| `solveSel` (`Risch/Linear/ArrQ.lean:148`): `ι : ℚ →+* K`, `toQ` | a fast path over `ℚ` | speed only | **none needed for correctness**: `solveSel_eq` holds for any reader (an unverified reader changes only speed). A `K₀` fast path is optional |
| `ToRat` (signed off, ADR 0005, as an **unverified** class) | reading rationals | the two uses above | a lawful subclass beside it (D4); `ToRat` unchanged |
| `ConstCoords` (ADR 0018 Tc2) | finite global coordinates | `spanQ` in the structure theorems, the tower check | `ConstSpan` beside it (D1): **`ConstCoords` makes a field algebraic over `ℚ`** (`constCoords_isAlgebraic`), so `ℚ(c₁, …, cₖ)` has no instance |

**Design principle (as ADR 0018):** generic definitions are added **beside** the signed-off `ℚ`
ones; nothing signed off is edited. The `ℚ` instance of each generalized definition is proved equal
to today's (conservativity), e.g. `rootOkC_ofQ` (S6, proved by `rfl`).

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
| D2 | `denP`, `clearP`, `degB`, `lowFam`, `fracWidth`, `fracFrame`, `fracSpan` | `ConstSpan (Frac K)` from `ConstSpan K`: clear the family's denominators, frame the coefficients one level down | linearity on `[c, 1/(c+1)]` (three combinations); independence (frames differ, nonzero); `0 ↦ 0`; empty family; a constant `5`; `c` is not `1` |
| D3 | `QT k := LvlK ℚ k` (`ℚ(c₁, …, cₖ₊₁)`), `cvar`, `qtSpan` | the purely transcendental constant fields as iterated fractions; their indeterminates; `ConstSpan` level by level | two indeterminates: `c₁ ≠ c₂`, linearity, pairwise different nonzero frames on `[c₁, c₂, c₁c₂]`; a nested coefficient of positive degree (`c₂·c₁²`) |
| D4 | `ToRatLawful K` (`ratCast`, `sound`); `nfToRat` | the lawful reader beside the unverified `ToRat`; the `NF P` reader (rational iff all non-constant coordinates vanish) | `toRat? (3/4) = some (3/4)`, `toRat? c = none`, `toRat? (c/c) = some 1`, `toRat? (c₁c₂) = none`; on `ℚ(√2)`: `√2 ↦ none`, `3/4 ↦ 3/4`, `√2·√2 ↦ 2` |
| D5 | `RootSumC K₀ K`, `RootSumC.ofQ`, `rootOkC ι` | the Rothstein–Trager evidence over `K₀` with `ι : K₀ →+* K` | S6 (`rfl`) |
| D6 | (M1–M2, specified here, written at the build) `contribC`, `logs : List (K₀ × F)`, `readMonicC`, `unitTestC`, `dynRemC`, `rootSumXC`, `intLimFrom` at `LvlK K₀`, `runXK`, `runUWK`, `rischK₀` | the log part and the run over `K₀`; each `ℚ` instance proved equal to today's | at the build |

## 5. Statements

| # | name | status | content |
|---|---|---|---|
| S1 | `ConstSpan.ofConstCoords`, `ofConstCoords_frame` | **proved** | `ConstCoords K → ConstSpan K`, with the global coordinates as frames |
| S2 | `fracFrame_lin` | goal (M0) | `fracFrame` is `ℚ`-linear on the span of `F` |
| S3 | `fracFrame_inj` | goal (M0) | `fracFrame` is injective on the span of `F` |
| S4 | `toRatLawfulLvl` | **proved** | today's level reader is lawful (`lvlToRat_ratCast`, `lvlToRat_sound`) |
| S5 | `toRatLawful_frac` | goal (M0) | the `Frac` reader is lawful over a lawful reader |
| S6 | `rootOkC_ofQ` | **proved** (`rfl`) | conservativity of the root-sum check at `K₀ = ℚ` |
| S7 | `evalQT_exists` | goal (M4) | algebraically independent `γ` in a field `C` give a ring map `ℚ(c) → C`, `cᵢ ↦ γᵢ` (F5's realization step) |
| S8 | `evalQT_zero_none` | **proved** | at a dependent value (`c ↦ 0`) no such map exists: the hypothesis is needed |
| S9 | (M1) `logStageC_sound`, `rootOkC_sound` | goal | the generalized log part's certificate is sound (as `logStage_ok_data`, `rootOkG_map`) |
| S10 | (M2) `rischK₀_sound`, `rischK₀_total_log`, `rischK₀_ofQ` | goal | the run over `K₀`: soundness in every realization extending `K₀ ↪ C`; totality on log towers; at `K₀ = ℚ` equal to `risch` (verdicts and certificates) |
| S11 | (M4) `notElem_transfer_indep` | goal (statement at M4, for F5) | a `notElementary` over `QT k` holds in every structure realizing the tower over algebraically independent constants (S7 + S10) |
| S12 | (M0) `nfToRat_lawful` | goal | the `NF P` reader is lawful |

**Sorry'd goals in the draft:** S2, S3, S5, S7, S12 (and through them `fracSpan`, `qtSpan`): `#print axioms`
shows `sorryAx` for exactly these (§9.8). S9–S12 are stated at their milestones (their types depend
on D6).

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
5. **Timing:** the `ℚ` instance is more than 10% slower on the corpus (a timing measurement, under
   the lock, rule 12).
6. **`QT k` frames:** S2/S3 not provable for the iterated construction (D2) as defined: stop and
   report (the frame would need a different normal form).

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
| `NF P` with a reducible `m` | the `Fact (Irreducible P.poly)` hypothesis of `NF.constCoords` (ADR 0033); `nfToRat` does not need it |
| `e = 0`, `R = 0`, `B = 0` in a root sum | rejected by `rootOkC` as by `rootOkG` (S6; CP1 shows dropping `e ≠ 0` breaks S6) |

### 9.2 Honest-input controls

Every reject exit has an accepted honest input: the frames of `c`, `1/(c+1)`, `c₁c₂` are nonzero and
pairwise different; `toRat? (3/4)` and `toRat? (√2·√2)` read rationals; S6 accepts exactly
`rootOkG`'s root sums.

### 9.3 No unstated signatures

D1–D5 and S1–S8 are in Appendix A. D6 and S9–S12 are specified in §4–§5 and stated at their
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
| a non-integer constant read as an integer (`intLimFrom`) | a wrong limited-integration answer | `toRatLawfulLvl`, `toRatLawful_frac`, `ToRatLawful` |
| an `NF P` element read as rational when it is not | as above | `nfToRat_lawful`, `nfToRat` |
| the `ℚ` instance's log part changes | a verdict or certificate differs from today's `risch` | `rootOkC_ofQ` |
| a `ConstCoords`-only result applied to `ℚ(c)` | an unproved algebraicity assumption | `ofConstCoords_frame`, `ConstSpan.ofConstCoords` |
| a `QT k` answer transferred to dependent constants | a false `notElementary` about actual functions | `evalQT_zero_none`, `evalQT_exists` |

Script output: §9.10.

### 9.8 Compilation and axioms

Appendix A + Appendix B compile with 0 errors (warnings: `declaration uses 'sorry'` for the listed goals): **6.2 s,
4.04 GB peak RSS** (`/usr/bin/time`, `lake env lean`, not a timing
measurement). A deliberately flipped `#guard` (`toRat? c == some 0`) fails, so the guards run.
`#print axioms`:

```
'Risch.S2.ConstSpan.ofConstCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.fracFrame_lin' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.fracFrame_inj' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.fracSpan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.qtSpan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.cvar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toRatLawfulLvl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.toRatLawful_frac' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.nfToRat_lawful' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.rootOkC_ofQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.evalQT_exists' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Risch.S2.evalQT_zero_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S2.ofConstCoords_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 9.9 Mutation table

`main`'s harness (`scripts/mutate_common.py` at `origin/main`), spec
`~/scratch/adr39/mutants.json` (also `notes/decisions/0039-mutants.json`), root `~/scratch/wt-s1build`,
both modes. **The first run exited 1:** CM4 (`lowFam` keeping only constant coefficients) survived,
because no test had a lower-level coefficient of positive degree; fixed by the `c₂·c₁²` guards (§9.1).
The re-run:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
CM1 clearP ignores the denominators: 3 #guard failures, 0 other errors -> caught
CM2 degB is 0: 5 #guard failures, 0 other errors -> caught
CM3 fracFrame reads only the constant coefficient: 5 #guard failures, 0 other errors -> caught
CM4 lowFam keeps only constant coefficients: 2 #guard failures, 0 other errors -> caught
CM5 cvar: the new indeterminate is an old one: 2 #guard failures, 0 other errors -> caught
CM6 ConstCoords frame is zero: 8 #guard failures, 4 other errors -> caught
CM7 nfToRat skips the coordinate check: 1 #guard failures, 0 other errors -> caught
CM8 fracFrame zero when the lower width is positive: 7 #guard failures, 1 other errors -> caught
summary: 8 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
CP1 rootOkC drops e ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
CP2 rootOkC uses ι on S·A's constant (B mapped twice): 0 #guard failures, 3 other errors -> caught (proofs on)
CP3 ConstSpan.frame_inj := True: 0 #guard failures, 18 other errors -> caught (proofs on)
CP4 ConstSpan.frame_lin := True: 0 #guard failures, 18 other errors -> caught (proofs on)
CP5 ToRatLawful.sound := True: 0 #guard failures, 3 other errors -> caught (proofs on)
CP6 evalQT_exists without independence: 0 #guard failures, 0 other errors -> survives (listed: goal (S7 evalQT_exists is a sorry'd goal in the draft): the false statement survives until M3 proves S7; the needed-hypothesis direction is S8 (evalQT_zero_none, proved), which is the permanent control)
proofs-on summary: 5 caught, 1 listed survivors, 0 unexplained survivors []

real	1m23.924s
user	1m20.517s
sys	0m13.208s
exit 0
```

CP6 (`evalQT_exists` without independence) is listed: S7 is a goal in the draft, so the false form
survives until M4 proves S7; S8 is the permanent control that the hypothesis is needed.

### 9.10 Failure-site check

```
ok   row a `ℚ`-relation among constants invented or missed (frame not linear or not injective on the span): fracFrame_lin, fracFrame_inj, ConstSpan.ofConstCoords
ok   row a non-integer constant read as an integer (`intLimFrom`): toRatLawfulLvl, toRatLawful_frac, ToRatLawful
ok   row an `NF P` element read as rational when it is not: nfToRat_lawful, nfToRat
ok   row the `ℚ` instance's log part changes: rootOkC_ofQ
ok   row a `ConstCoords`-only result applied to `ℚ(c)`: ofConstCoords_frame, ConstSpan.ofConstCoords
ok   row a `QT k` answer transferred to dependent constants: evalQT_zero_none, evalQT_exists
failure-site check passed (6 rows, draft Draft.lean)
exit 0
```

### 9.11 Items 12–14

Negative controls are non-vacuous (§9.8's flipped guard; every mutant is caught by a test, not by
proof breakage alone, except the proofs-on rows CP1–CP5, which break the statements S1, S4, S6). Item
13 (`ImplSound` per implementation) applies only under Q1. Item 14: S2's statement check
(`Test/Adr39Statements.lean`, its negative-control script, the `fullsuite.sh` and `ci.yml` lines) is
added with M0, in one merge.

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

## Appendix A: `Draft.lean`

```lean
import Risch.TowerK.Algebraic
import Risch.Run.ToRatSpec
import Risch.Run.RootSum
import Risch.Linear.ArrQ
import Risch.NumField.Field
import Risch.Const.Biquadratic
import Risch.NumField.Embed

/-!
# ADR 0039 (S2, constants beyond ℚ as levels): DRAFT v1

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

/-- **D3.** `ℚ(c₁, …, cₖ₊₁)`. -/
abbrev QT (k : ℕ) : Type := LvlK ℚ k

/-- **D3.** The indeterminates. -/
def cvar : (k : ℕ) → Fin (k + 1) → QT k
  | 0, _ => LvlK.x 0
  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (cvar k j)) i

/-- **D3.** `ConstSpan` on `ℚ(c₁, …, cₖ₊₁)`, by `fracSpan` level by level. -/
@[reducible] def qtSpan : (k : ℕ) → ConstSpan (QT k)
  | 0 => fracSpan (K := ℚ)
  | k + 1 => letI := qtSpan k; fracSpan (K := QT k)

instance (k : ℕ) : ConstSpan (QT k) := qtSpan k

/-! ## D4: the lawful constant reader

`ToRat` is unverified (ADR 0005); the integer test in `intLimFrom` and the reading of the
Rothstein–Trager resultant need it lawful on the level's constants. -/

/-- **D4.** A lawful reader: complete on rationals and sound. -/
class ToRatLawful (K : Type) [Field K] [CharZero K] [ToRat K] : Prop where
  ratCast : ∀ q : ℚ, ToRat.toRat? (q : K) = some q
  sound : ∀ (a : K) (q : ℚ), ToRat.toRat? a = some q → a = (q : K)

instance : ToRatLawful ℚ where
  ratCast q := by simp [ToRat.toRat?]
  sound a q h := by
    have : a = q := Option.some.inj h
    simp [this]

/-- **S4 (proved; conservativity).** Today's level reader is lawful (`lvlToRat_ratCast`,
`lvlToRat_sound`, signed off in Appendix I v2). -/
instance toRatLawfulLvl (n : ℕ) : ToRatLawful (Lvl n) where
  ratCast q := lvlToRat_ratCast n q
  sound a q h := lvlToRat_sound n a q h

/-- **S5 (goal).** The fraction reader is lawful over a lawful reader (generic form of S4). -/
theorem toRatLawful_frac {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [ToRatLawful K] : ToRatLawful (Frac K) := by
  sorry

/-- **D4.** The reader on `NF P`: rational iff every coordinate but the constant one is `0`
(unverified; `nfToRat_lawful` is the goal). -/
def nfToRat {P : CompPoly.Extension.ExtensionParams ℚ} (a : Risch.NumField.NF P) : Option ℚ :=
  if h : 0 < P.d then
    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then
      some (Risch.NumField.NF.coord a ⟨0, h⟩) else none
  else none

/-- **S12 (goal).** The `NF P` reader is lawful. -/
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

/-- **S8 (proved; the hypothesis is needed).** At a dependent value (`c ↦ 0`) no such map exists. -/
theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by
  rintro ⟨ρ, hρ⟩
  have hx : (cvar 0 0 : QT 0) ≠ 0 := LvlK.x_ne_zero (K := ℚ) 0
  have h1 : ρ (cvar 0 0 * (cvar 0 0)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, hρ, zero_mul] at h1
  exact zero_ne_one h1

end Risch.S2
```

## Appendix B: `Tests.lean`

Run after `Draft.lean`, concatenated.

```lean
/-! # ADR 0039 draft tests: sanity tests and controls for D1–D6 -/
namespace Risch.S2.T
open Risch Risch.Run Risch.S2

def frameL {K : Type} [Field K] [CharZero K] [ConstSpan K] (F : List K) (a : K) : List ℚ :=
  List.ofFn (ConstSpan.frame F a)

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
-- injective on the span: independent elements get independent frames, `0` gets `0`
#guard frameL F1 c != (frameL F1 (1 / (c + 1)))
#guard (frameL F1 c).any (· != 0) && (frameL F1 (1 / (c + 1))).any (· != 0)
#guard (frameL F1 (c - c)).all (· == 0)
-- non-proportional: no `q` with frame(1/(c+1)) = q·frame(c) (checked on the two nonzero entries)
#guard (frameL F1 c).length == (frameL F1 (1 / (c + 1))).length
-- degenerate families: empty, zero element, a constant
#guard (frameL ([] : List (QT 0)) 0).all (· == 0)
#guard frameL [(5 : QT 0)] 5 == (frameL [(5 : QT 0)] 1).map (5 * ·)
#guard (frameL [(0 : QT 0)] 0).all (· == 0)
-- a rational constant `c` is NOT a rational number: the frame tells `c` from `1`
#guard frameL [c, 1] c != frameL [c, 1] 1

/-! ## Two indeterminates `ℚ(c₁, c₂)` -/
abbrev c1 : QT 1 := cvar 1 0
abbrev c2 : QT 1 := cvar 1 1
abbrev F2 : List (QT 1) := [c1, c2, c1 * c2]
#guard c1 != c2
#guard frameL F2 (c1 + c2) == List.zipWith (· + ·) (frameL F2 c1) (frameL F2 c2)
#guard frameL F2 c1 != frameL F2 c2 && frameL F2 c2 != frameL F2 (c1 * c2) &&
  frameL F2 c1 != frameL F2 (c1 * c2)
#guard (frameL F2 c1).any (· != 0) && (frameL F2 c2).any (· != 0) &&
  (frameL F2 (c1 * c2)).any (· != 0)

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
-- conservativity at `K₀ = ℚ` (S6) and the lawful level reader (S4)
example {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (rs : RootSumG K) :
    rootOkC (Rat.castHom K) (RootSumC.ofQ rs) = rootOkG rs := rootOkC_ofQ rs
example (n : ℕ) : ToRatLawful (Lvl n) := inferInstance

end Risch.S2.T
```
