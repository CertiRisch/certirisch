# The transcendental core of the Risch formalization, mapped onto "a level K and one step over it"

This was read-only: grep and read only, no files changed, no build run. Every name below was found by grep at the cited line. Where I read only a `variable` line or a header, I say so.

## 0. Summary

- **Executable levels are generic in the constant field `K`.** `LvlK K n` and `TowerK K n` work for any `[Field K] [DecidableEq K] [CharZero K]`.
- **The run, its semantics and every decision headline are ℚ-only.** They use `Lvl n := LvlK ℚ n`, `Tower n := TowerK ℚ n`, `Realization`, `MO C n` and `emb C n`.
- **The math library is already generic** over an abstract differential field `k`: the Monomial/, Rde/, Linear/ files and `Tower/Down.lean`.
- **The step bodies are mostly generic too.** `logStage`, `expLogStage`, `ippLoop3`, `coreG`, `expRounds`, `paramPrimX0` are generic over `K` with `[Differential K] [ToRat K] [FastResultant K]`.
- **The recursion is already written as "step over level + level-below callbacks"** (`stepLogW`, `stepExpR`, `Drv`). Its soundness lemmas take the callbacks' specs as hypotheses. Those specs are stated in the concrete model `MO C n`, not over an abstract `K`.

## 1. Level representation (what a level is)

- **`Frac K`**, `Risch/Tower/Frac.lean:33`: `def Frac : Type := {f : RatFn K // f.IsReduced}`, under `variable {K} [Field K] [DecidableEq K]` (:29).
  - Normal form: `Frac.mk` (:40, `normalizeR`).
  - `Frac.C` (:245), `Frac.X` (:255).
  - The derivation of K(t) with t′ = tp is `Frac.derivation (tp : Poly K) : Derivation ℤ (Frac K) (Frac K)` (:325). It is computable and needs only a *local* `Differential K`.
  - Zero test and equality: `DecidableEq (Frac K)` (:37). Reduced forms are unique, so `=` is semantic (ADR 0005 D3, line ~290).
- **The level abstraction**, `Risch/Tower/Level.lean`:
  ```lean
  structure LevelData where
    carrier : Type
    [field : Field carrier]
    [deq : DecidableEq carrier]
    [charZero : CharZero carrier]
  ```
  - At :33. `levelDataK K : ℕ → LevelData` (:40): level 0 is `Frac K` (that is, K(x)) and level n+1 is `Frac (level n)`.
  - `LvlK K n` (:52); `Lvl n := LvlK ℚ n` (:63).
  - **A level provides only Field, DecidableEq and CharZero.** There is no typeclass for derivative, gcd or normalize. Those come from `Frac`/`RatFn`/`Poly` (CompPoly `CPolynomial`) one level down, plus the tower's derivation passed as a value.
- **Steps and towers:**
  - `StepK` (:88) is `log (u) (hu : u ≠ 0) | exp (b)`.
  - `TowerK` (:93) is `base | snoc T s`.
  - `TowerK.D : TowerK K n → Derivation ℤ (LvlK K n) (LvlK K n)` (:98). It sets K′ = 0 and x′ = 1, then `Frac.derivation (C (T.D u / u))` for a log step or `Frac.derivation (C (T.D b) * X)` for an exp step.
  - The derivation is a value, never a global instance (ADR 0005 D2/D3). Code uses `letI : Differential (Lvl n) := ⟨T.D⟩` locally.
- **Level-crossing helpers:** `LvlK.up` (:69), `LvlK.t` (:77), `LvlK.cst` (`TowerK/Check.lean:26`), and the casts `ofL`/`toL : Lvl (n+1) ↔ Frac (Lvl n)` (`Exp/Driver.lean:119-120`).
- **Not generic:** there are no algebraic steps (`K[y]/(f)`). The algebraic entry points (G0, Hyp, Sqrt, …) are outside this scope and use their own `*Realization` structures.

## 2. Realizations and models (semantics; ℚ-only for towers)

- **`Realization T C L`**, `Tower/Realization.lean:26`, with `T : Tower n` (ℚ only). Fields:
  - `ρ : Lvl n →+* L`
  - `deriv : ∀ a, ρ (T.D a) = (ρ a)′`
  - `const` (C consists of constants)
  - `constants` (every constant of L is in C)
  - `gen : adjoin C (range ρ) = ⊤`
- **Model `MO F n`**, `Tower/ModelOver.lean:43`: iterated `RatFunc`, built through `ModelOverData` (:31). Also `emb F n : Lvl n →+* MO F n` (:48) and `MD : Tower n → Derivation ℤ (MO F n) (MO F n)` (:53).
- **Regularity:**
  - `IsRegularTower T := ∀ a, T.D a = 0 → ∃ q : ℚ, a = q` (`Level.lean:169`).
  - The K version: `IsRegularTowerK T := ∀ a, T.D a = 0 → ∃ c : K, a = LvlK.cst n c` (`TowerK/Check.lean:31`).
  - Witnesses: `TowerRelation` (`Level.lean:173`) and `TowerRelationK` (`TowerK/Check.lean:35`).
- **Non-vacuity:** `exists_realization` (`Realization.lean:272`), via `exists_realization_of_charZero` (:257), uses the model `MO C n` with `MO_constants` (:200).
- **Uniqueness:** `Realization.equivModel` (`Uniqueness.lean:259`) gives `MO C n ≃ₐ[C] L` on a regular tower.
- **Transport:** `transfer_negative` (`Invariance.lean:92`) carries a model-form "not elementary" to every realization.
  - So every "no" lemma of the run is proved in `MO C n` via `emb`, then transported.
  - The positive answer is proved directly for any differential ring hom: `checkTowerIntegral_sound_gen` (`Run/S14.lean:73`).
- **No `RealizationK` exists for `TowerK`.** grep finds only `OrigRealizationK` (G0K) and `HypRealizationK` (HypK). This gap needs new work.
- **ADR 0008 exp/log semantics:** `ExpLog L` (`Build/Expr.lean:88`) has fields `A`, `P`, `E`, `Lg` with the functional equations and `deriv_E`. It exists to pin constants, which realizations cannot do ("constant blindness", ADR 0008 lines 191–225). Non-vacuity there is `e2eModel` (`Build/EndToEnd.lean:298`).

## 3. Top level and headlines (what is provided upward)

- **Entry point:** `risch T f := rischW T f` (`Structure/Switch.lean:41`).
  - `rischW` (`B1/Run.lean`) does `checkTower`, which returns `.regular`, `.relation w` (giving `invalidTower w`) or `.failed`.
  - On `.regular` it calls `rischB`, which is `runUW combFam`. It checks the certificate with `checkTowerIntegral` and maps `.undecided qs` to `unknown (.parametricLogDeriv qs)`.
- **Result type:** `RischResult` (`Run/Risch.lean:38`) is one of `integral (c : TowerIntegralCert T f) (h : check = true)`, `notElementary`, `unknown (r : UnknownReason T)` or `invalidTower (w : TowerRelation T)`.
- **Meaning, `RischResult.Holds ρ`** (`Run/RischSound.lean:417`):

  | Answer | Means |
  |---|---|
  | `integral` | `HasElementaryIntegral L (ρ.ρ f)` |
  | `notElementary` | `¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)` |
  | `invalidTower` | `¬ IsRegularTower T` |
  | `unknown` | `True` |

- **Headlines.** All are in `Structure/Switch.lean` unless noted, and all quantify over `[Field C] [IsAlgClosed C] [CharZero C]` and every `ρ : Realization T C L`.
  - `risch_sound` (:53): `(risch T f).Holds ρ`, on every tower.
  - `risch_ne_internal` (:59).
  - `risch_unknown_sound` (:64): if every cited `q` has `¬ q.Holds`, then not elementary.
  - `risch_ne_unknown_of_logTower` (:71).
  - `risch_correct_logTower` (:77) and `risch_correct` (:89): existence of a realization together with `Holds`, under `hreg`.
  - `Exp.risch_unknown_iff` (:157): elementary ⇔ `runUW trueOracle T f = .int …`.
  - `risch_unknown_local_iff` (:178), and `Exp.risch_cited_undecided` (Switch.lean:137, signature shown at :~141). Every cited question was left `.undecided` by both `expLogDerivX` and `b1At`.
  - `rischW_invalidTower_iff` (`B1/Headlines.lean:129`).
  - `risch_ne_unknown` (`QLog/Headline.lean:288`): never `unknown` on any tower.
- **How `unknown` cites a question:** through `PLDQ T` (`Run/Question.lean:88`).
  - Fields: exp-step index `j`, `b`, `hb : T.stepAt j = .exp b`, a stage-computed `α`, `site`, `bound`, optional `inst`.
  - It is built only by `askAt` and `PLDQ.lift` (rule 9c). Its meaning `PLDQ.Holds` (:102) is `IsExpLogDerivElt (D b) α` in level `j`.
  - Provenance: `runUW_cited` (`P11b/Spec/RunWAll.lean:191`). Each `α` is a stage output, e.g. `ExpND.alphaSD`, `ExpBD.alphaDB`, `ldAlpha0` (`P11b/Exec.lean:484, 524, 611`).

## 4. The recursive run (where "level K + next step" already exists)

`runUW orc` (`P11b/Exec.lean:802`) recurses on the tower and dispatches on its shape to three code paths:

- **Base** (`Lvl 0`): `runX .base` → `baseRun` (`Run/Run.lean:~595`), which is rational integration over ℚ(x).
- **Log step:**
  - If the tower below is all-log: `runX` (P10, `Run/Run.lean:610`, uses `stepRunG`).
  - Otherwise: `stepLogW T' u hu (drvs orc T').li (runUW orc T') f` (Exec.lean:732).
- **Exp step:**
  - If the tower is log-below-exp: `runUcoreWith orc` (`Exp/Driver.lean:593`, P11a, with `stepExpUWith` and `rdeXWith`).
  - Otherwise: `stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f` (Exec.lean:772).

So there are three parallel implementations of the same steps: P10, P11a and P11b. The P11b ones are the most interface-shaped:

- **`stepLogW`** needs `LI : Lvl n → Lvl n → Option (LIAnswer × List PLDQ)`, i.e. limited integration in K. It also needs `down : Lvl n → RunResU T'`, i.e. integration in K.
  - Its stages: `logStage η₀` (Hermite, residue criterion, log part), then the IPP loop `ippLoop3` (Exec.lean:714), then `down a₀`.
- **`stepExpR`** needs `rde : Lvl n → Lvl n → RdeOutX T'`, i.e. the RDE `Dy + f y = g` in K, plus `down`.
  - Its stages: `expLogStage` (`Exp/ExpStep.lean:123`), one RDE per Laurent coefficient (`i·η₀, a i`), then `down (a 0)`.
- **Per-level drivers, `Drv T`** (Exec.lean:617), built by `drvs orc` (:639):
  - `param : BelowP T`, the parametric RDE `Dy + f y = Σ cᵢ gᵢ` (`BelowP` at :428).
  - `li`, limited integration.
  - Built at a log step by `paramPrimX` (:411), using the level below's `li`, `logDeriv3` and `param`. Built at an exp step by `paramExpX` (:564; `sdStage` and `bdStage` ask `orc`) and by `paramExpLI` → `liFromParam` (:624).
  - The RDE is `rdeFromParam` (:757), i.e. the parametric RDE with m = 1.
- **`logDeriv3 orc`** (:579) answers the log-derivative question α = Dz/z. At an exp level it asks `orc` the element-form question α₀ = m·η + Dw/w.
- **`ElemOracleFam`** (`Exp/Driver.lean:290`) is `∀ {j}, Tower j → Lvl j → Lvl j → ExpLogDerivAns (Lvl j)`, the parametric log-derivative oracle (Bronstein §7.3).
  - Its contract is `OracleCorrectAll` (`P11b/Oracle.lean:19`).
  - Implementations: `expFam` (Lemma 7.3.1 heuristic plus `cheapYes`), `b1Fam` (B1) and `combFam` (`B1/Comb.lean:19`).

**Step soundness lemmas already have the "callbacks' specs ⇒ step spec" shape**, but in `MO C n`:

- `stepLogW_sound` (`P11b/Spec/RunW.lean:166`) takes `hLI` (a "no" from LI is correct in `MO C n`) and `hdno`/`hdund` for `down`.
- `stepExpR_sound` (`P11b/Spec/RunWExp.lean:214`) takes `hrno`/`hrund` for `rde` and the same for `down`.
- **The specs:**
  - `BelowSpec` (`P11b/Spec/ExpLevel.lean:29`): `ParamRdeAns.Check`, and `Spans` conditional on the questions.
  - `LiSpec` (`PrimLevel.lean:72`) and `LdSpec` (:151).
  - `RdeSpec` (`Exp/Spec/DriverDefs.lean:65`).
- **Step-construction specs:** `paramPrimX_spec'` (`PrimLevel.lean:251`), `paramExpX_spec` (`ExpLevel.lean:164`), `paramExpLI_spec` (`ExpLI.lean:26`), `liFromParam_spec` (`LiFromParam.lean:21`).
- **Inductions:** `drvs_spec` (`Drvs.lean:~50`), `runUW_sound` (`RunWAll.lean:261`), `runUW_total` (:438).

## 5. Answer types (interface data)

- `ParamRdeAns k m` (`Rde/Param.lean:174`) has a basis `f`, constraint rows `A` and a witness `W`.
  - `Check` (:184) requires `(A l j)′ = 0` plus a linear identity. `Spans` is the completeness side. `ParamRdeAns.sound` holds for any witness that passes.
- `IntLimAns`, `LogDerivAns` (`Rde/Param.lean:135, 146`) and `LIAnswer` (`Run/LimIntX.lean:27`): `sol | no | fail`.
- `RdeOutX T` (`Exp/Driver.lean:45`) and `RunResU T` (:52): `sol/int | no | undecided (List (PLDQ T)) | err`.
- `ExpLogDerivAns` (`Exp/Stages.lean:39`): `yes m z | no | undecided`.
- **Hard-wired to ℚ:**
  - `RunResG.int` and `TowerIntegralCert` have `logs : List (ℚ × F)` (`Run/Run.lean:35`, `Run/S14.lean:35`).
  - `RootSumG.R`, `.u` and `.v` are `Poly ℚ` (`Run/RootSum.lean:59`), so residues are roots of a ℚ-polynomial.
  - `checkTowerIntegral_sound_gen` maps roots via `algebraMap ℚ C`.

## 6. Generic stage library (reusable at any level)

All of these are generic over an abstract differential field `k`/`K`. **I checked only the `variable` lines, not each statement.**

- **`Risch/Monomial/*`:**
  - `{K} [Field K] [Differential K]`, with `η : K[X]`.
  - Hermite (`Hermite.lean`, `HermiteReduce.lean`), residue criterion, `RTSum`, `LogPart`, `Normal` (`ModelNoNewConstants` at `Normal.lean:55`), `Valuation`, `Liouville`, `Converse`, `ElemExtend`, `ExpCriterion`, `Specialize`.
- **`Risch/Rde/*`:** `{k} [Field k] [CharZero k] [Differential k]`. Covers Basic, Spde, NoCancel, NormalDenom, WeakNorm, Param, LimInt, LimIntStages, IPP, SpecialPrim, Liouvillian. `Stage.lean` holds the `Outcome.Sound` and `Outcome.SoundBounded` combinators.
- **`Risch/Linear/*`:**
  - `constantSystem` (Bronstein Lemma 7.1.2, `ConstantSystem.lean:49`, spec `constantSystem_spec` :138) over `[Differential K]`.
  - `solveArr`, `kernelArr` (`Arr.lean`).
  - `solveSel (ι : ℚ →+* K) (toQ)` (`ArrQ.lean:148`) is a ℚ fast path. Its docstring says it gives the same answer as `solveArr` for any reader (`solveSel_eq` :156).
- **`Tower/Down.lean`, generic over `K`:**
  - `hasElemAny_up` (:27) and `hasElemAny_down_log`/`_exp` (:52, :65) over `MonomialExt K η`.
  - Model-specific: `down_iff` (:81).
- **Executable step bodies**, under `{K} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]` (Exec.lean:164):
  - `logStage` (`Run/Run.lean:556`), `expLogStage` (adds `[FastResultant K]`), `ippLoop3`, `coreG` (:279), `expRounds` (:185), `primRounds` (:200), `liReduceExp` (:334), `paramExpLI` (:349), `intLimFrom` (:356), `paramPrimX0` (:371).
- **Constant-field classes:**
  - `ToRat K` (`Run/ToRat.lean:20`, `toRat? : K → Option ℚ`). Its docstring says it is a speed-only reader. **Exception:** `intLimFrom` uses it to decide whether c ∈ ℤ, and a non-rational reading answers `.no`. That is correct only when the constants are ℚ.
  - `FastResultant K` (`Run/FastResultant.lean:33`, lawful resultant).

## 7. B1 / QLog (ADR 0007)

- **B1 is "integrate one level down".**
  - `integrateWith orc T f : IntOut T f` (`B1/Integrate.lean:24`) runs `runUW` with a checked certificate.
  - `b1Core` (`B1/Core.lean:20`) decides α = m·η + Dz/z from the integrals of η and α, with root extraction `nthRootC`.
  - `b1At` (`B1/Recursion.lean:18`) uses strong recursion on the level: levels ≥ j answer `undecided` in `b1Below`.
  - Correctness: `b1Core_correct` (Core.lean), `b1Fam_correct : OracleCorrectAll b1Fam`, `combFam_correct`.
- **Root sums stay `undecided`** in B1 (ADR 0007 A4). `CC_9_3_1` was proved later, as `cc_tower` (`Structure/CC/Tower.lean:361`), stated over an abstract `L ⊇ C` with exp/log generators. **This is a reusable, level-agnostic structure theorem.**
- **QLog:** `IsQLogForm` (`QLog/Basic.lean`) is generic over `k`. K1 (`runUW_qlog_*`, `b1At_qlog`) gives `risch_ne_unknown`.

## 8. Structure / regularity test for a new step (ADR 0006, 0018)

- **ℚ version:** `checkTower` (`Structure/Check.lean:201`) and `stepCheck` (:197).
  - The ℚ-span test `spanQ` (:56) flattens coefficients to ℚ-rows (`flatQ` :50) and runs `solveArr`.
  - Spec: `checkTower_regular_iff` (`Structure/Statements.lean:319`), `checkTower_ne_failed` (:335).
- **K version:** `checkTowerK` and `stepCheckK` (`TowerK/Check.lean:288, 284`) need `class ConstCoords K` (:117).
  ```lean
  class ConstCoords (K : Type) [Field K] where
    dim : ℕ
    coords : K → Fin dim → ℚ
    coords_add : ∀ a b, coords (a + b) = coords a + coords b
    coords_ratMul : ∀ (q : ℚ) (a : K), coords ((q : K) * a) = q • coords a
    coords_eq_zero : ∀ a, coords a = 0 → a = 0
  ```
  - Instances: ℚ and `QF d`.
  - It implies `Algebra.IsAlgebraic ℚ K` (`TowerK/Algebraic.lean`).
  - Spec: `checkTowerK_regular_iff` (`StructureK/Statements.lean:379`), with K4/K5 `logDeriv_isDeriv_iffK` (:313) and `deriv_isLogDerivRadical_iffK` (:331).
- **What it needs from the level below:** the data `T.theta`, `T.rad`, `T.w`, which are recursive descriptors, and exact ℚ-linear algebra on coefficient rows. It does not need Liouville or RDE solving.

## 9. Generic in K vs ℚ-only

- **K-generic (any constant field):**
  - `LvlK`, `TowerK`, `TowerK.D`.
  - `checkTowerK` (with `ConstCoords`) and StructureK K1–K7.
  - BuildK (`buildK`, `Check.lean:471`, `towerModelK`), ADR 0008 over K.
  - M2I `integrateK` (`M2I/Run.lean:42`). This only *checks* a producer's antiderivative G (`integrateK_sound`, `M2I/Sound.lean:47`). It decides nothing negative.
- **ℚ-only:**
  - `Lvl`, `Tower`, `Realization`, `MO`/`emb`/`MD`.
  - `runX`, `runUcoreWith`, `runUW`, `drvs`, `logDeriv3`, `ElemOracleFam`, B1, QLog.
  - `checkTowerIntegral`, `RischResult` and every headline.
  - The base level: `baseRun`, `baseParamX`/`baseParamW` (Exec.lean:119, 152, over `Frac ℚ`), `rdeBase`, `limitedIntegrateX`, `logDerivO`.
  - `integrateRational` (`RatFn ℚ`).

## 10. Mapping to the interface obligations

| Obligation | Existing piece (level K = `Lvl n`, step = `T'.snoc s`) | Spec |
|---|---|---|
| (a) RDE Dy+fy=g in K | `rdeFromParam P` (Exec:757); P11a `rdeXWith orc` (Driver:533); base `rdeBase` | `RdeSpec`; `hrno`/`hrund` of `stepExpR_sound` |
| (b) parametric RDE | `Drv.param : BelowP T`; step builders `paramPrimX`, `paramExpX`, `coreG` | `BelowSpec`, `ParamRdeAns.Check/Spans`; `paramPrimX_spec'`, `paramExpX_spec` |
| (c) limited integration / integration in K | `Drv.li`, `liFromParam`, `paramExpLI`, `limitedIntegrateX`; `down = runUW orc T'`; B1 `integrateWith` | `LiSpec`, `liFromParam_spec`; `runUW_sound`/`_total` |
| (d) log-derivative / parametric log-derivative | `logDeriv3 orc` (α = Dz/z); `ElemOracleFam` (α = m·η + Dz/z): `expFam`, `b1At`, `combFam` | `LdSpec`, `logDeriv3_spec`; `OracleCorrectAll`; citation via `PLDQ`/`askAt` |
| (e) regularity of a new step | `stepCheckK`/`stepCheck` (ℚ-span of `T.w`, `spanQK`); `cc_tower` | `stepCheckK_spec`, `checkTowerK_regular_iff` |
| (f) zero test / normal form | `DecidableEq (Frac K)`, `Frac.mk`/`RatFn.normalize`; `Poly` = CompPoly | uniqueness of reduced forms (`Frac.toRF_injective`) |

## 11. What a generic level interface would reuse vs what must be rewritten

**Reuse as-is (already abstract):**
- The Monomial/, Rde/ and Linear/ math, and `Tower/Down.lean`'s generic lemmas.
- The `Frac`/`RatFn`/`Poly` arithmetic and `Frac.derivation`.
- The step bodies generic over `K` (`logStage`, `expLogStage`, `ippLoop3`, `coreG`, `expRounds`, `primRounds`, `paramPrimX0`, `liReduceExp`, `paramExpLI`), the answer types (`ParamRdeAns`, `LIAnswer`, `LogDerivAns`, `ExpLogDerivAns`), `IsQLogForm`, and `cc_tower`.
- **Template:** the callback structure of `stepLogW`/`stepExpR` and `Drv`/`drvs`, and the hypothesis-shaped soundness lemmas (`stepLogW_sound`, `stepExpR_sound`, `paramPrimX_spec'`, `paramExpX_spec`).

**Must be rewritten or generalized:**
1. **Semantics over an abstract level.** Specs are stated in `MO C n` via `emb C n` and `MD C T`, and regularity is `IsRegularTower` over ℚ. A generic level needs its own model or realization notion: there is no `RealizationK`, no `MO` over `TowerK`, and no `transfer_negative` for K.
2. **Questions are tied to `Tower`.** `PLDQ T`, `RdeOutX T` and `RunResU T` are indexed by `Tower n` with `j : ℕ` prefixes (`T.prefix`, `stepAt`), so citations are tower-index-specific.
3. **ℚ-constants assumptions:**
   - `logs : List (ℚ × F)` and `RootSumG.R : Poly ℚ`.
   - `intLimFrom`'s use of `ToRat` to decide c ∈ ℤ.
   - `solveSel (Rat.castHom _)` in `liFromParam` and `rdeFromParam`.
   - `baseParamX`, `rdeBase` and `baseRun` work only on `Frac ℚ`.
4. **Triple dispatch.** `runUW` splits into the P10/P11a/P11b paths. A single recursion would keep only the P11b-shaped steps. I did not check whether they cover log towers with the same completeness proofs; `runUW_total` and `risch_ne_unknown_of_logTower` currently go through `runX`.
5. **Algebraic steps (`K[y]/(f)`)** have no level representation: `LevelData` has no algebraic carrier, and the algebraic entry points are separate.
6. **Signed-off provenance bodies (CLAUDE.md "Definitions need sign-off")** would be touched by any change: `coreG`, `expRounds`, `primRounds`, `paramPrimX0`, `intLimFrom`, `liFromParam`, `rdeFromParam`, `ippLoop3`, `stepLogW`, `stepExpR`, and ADR 0006 D1–D4.

**Not verified:**
- Exact statement texts of the Rde/ and Monomial/ lemmas (I read only `variable` lines and headers).
- Whether the P11b steps alone give totality on log towers.
- How `solveSel` behaves when the constants are not ℚ, beyond its docstring.
