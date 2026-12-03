# E1b-i remainder and E1b-ii scoping report (read-only sub-agent, 2026-12-03; copied verbatim)

**Scoping report: E1b-i's remainder (S3, B-S5d) and E1b-ii (B-S5e, `isK₀LogForm_not_c1`)**

Read-only. I changed no files and compiled no probes. I read the files under `~/scratch/wt-e1b` (branch `s2b-e1bt3`, HEAD `b8c39000`). Every estimate below is unverified until it compiles. Mathlib names I give without a file citation are unverified too.

## Summary

| statement | needs `hS` (E2)? | route | raw new lines |
|---|---|---|---|
| E1b-S3 `b1TargetK_ofQ` | **No** | pure linear algebra plus existing m-uniqueness | 150–350 |
| `isK₀LogForm_not_c1` | **No** | E1b-K2's generic `exists_k0_residue`, plus `symEval_injective` | 60–150 (scoped at 180–350, lower now) |
| B-S5d `liNonLogK_ofQ` | **Yes, `hS` at `K₀ = ℚ`, `F = rootFinderQ`** | semantic: both sides decide and are sound, so the kinds agree | 120–250, given `hS` |
| B-S5e `rdeDynK_ofQ` | **Yes, the same `hS`** | semantic, plus uniqueness of the RDE solution | 150–300, given `hS` |

None of the four looks false. B-S5d and B-S5e are true exactly when `hS` at ℚ is true, and that is E2's target.

## 1. E1b-S3 `b1TargetK_ofQ`: no `hS`

It is a pure linear-algebra equivalence, as you suspected, plus m-uniqueness.

**(a) At ℚ the basis is `[1]`, so the (B) rows vanish.**
- `selBasisK_spec` (`Risch/S2b/K1/Basis.lean:234`) gives `selBasisK cs = 1 :: rest` with `LinearIndependent ℚ (selBasisK cs).get`.
- In ℚ over ℚ (finrank 1) that forces `rest = []`. The Mathlib name `LinearIndependent.fintype_card_le_finrank` is unverified.
- `rowsB` filters `l ≠ 0` over `Fin 1`, so it is empty.
- `coordsK_spec` (`Basis.lean:279`) with `B = [1]` gives `coords c 0 = c`, which is `hco` for the K side if needed.

**(b) A K-side solution gives a ℚ-side one.**
- `solveArr` returns `.inl x`. Then `rows_sol` (`Target.lean:64`) and `b1RowsK_AB` (`Target.lean:178`) give (A): `D vα − m·D vη = combQK r T.w`, with `m = sol 0`.
- `D_thetaK` (`Risch/BuildK/Model.lean:39`, `T.D (TowerK.theta i) = TowerK.w i`) gives `D(vα − m·vη − combQ r θ) = 0`.
- `IsRegularTower` is by definition "`D a = 0` gives `a ∈ ℚ`" (`Risch/Tower/Level.lean:169`), so the value form holds with a constant `q`.
- `spanQ_spec` completeness then excludes `spanQ … = none`, as `b1_no_of_spanQ_none` does (`Risch/B1/System.lean:167`).

**(c) A ℚ-side solution gives a K-side one.**
- `spanQ` returns `some c`. Differentiate (constants have derivative 0) to get (A) with `m = c 0`.
- `b1RowsK_of_AB` (`Target.lean:234`; (B) is vacuous) shows the rows are satisfiable, so `solveArr` is not `.inr` (`solveArr_inr'`, `Basis.lean:28`).

**(d) Same m.** Convert the K-side solution to value form as in (b), then apply `b1_m_unique` (`System.lean:114`, with `hηr`). Its `hη` comes from `cert_eq` (`System.lean:224`) on `hcη`/`hrη`. The den test and `m.num` are then the same on both sides.

**New lemmas:**
- `selBasisK_ofQ`: 20–40 lines.
- a pin `TowerK.theta T = Tower.theta T` at ℚ, by induction: 10–25 lines. I found none in the repository; `Risch/TowerK/Check.lean:145` and `Risch/Structure/Check.lean:27` have identical bodies.
- two conversion lemmas: 60–120 lines.
- assembly, unfolding `b1TargetK` (`B1K.lean:150`) and `b1Target` (`System.lean:210`): 60–120 lines.
- `checkTowerIntegralK_ofQ` (`Risch/Const/LogK.lean:153`) handles `cη.toK`.

**Risks:** the bookkeeping of `rOfSol` and the `Fin (1 + 1*j)` indices. The two `cst` casts are handled by `cst_eq_cast` (`LogK.lean:148`).

## 2. `isK₀LogForm_not_c1`: no `hS`

The statement is only in the v3.x drafts (`notes/decisions/0051-draft/v3.3/Draft.lean:1715`), not in `e1b/Draft.lean`.

**Route:**
- **Bridge the derivation.** Bridge the scoped `instDifferentialRatFunc` on `RatFunc (FQ 1)` to `Δ (C 1)`, pointwise under `IsK₀LogForm`'s ∃, with `monomialDerivation_one` (`Risch/DifferentialAlgebra/MonomialDerivation.lean:235`) and `ratDeriv_eq_monomialDeriv`. The pattern is at `Risch/Route/BridgeG0K.lean:500`.
- **Apply the residue lemma.** `exists_k0_residue` (`Risch/QLog/Residue.lean:191`, generic over ιK since E1b-K2) with:
  - `k = FQ 1`, `ιK = liftHom 0 1`, `p = X`, `η = C 1`;
  - `a = C c₁`, `d = X`, `p₀ = 0`, `h = 0`.
- **Its side conditions:**
  - `hn`: `𝒟 (C 1) X = 1` (Mathlib `Differential.implicitDeriv_X`, plus `Fact` that `FQ 1`'s derivation is zero);
  - `hpd`: `dvd_refl`;
  - `hsq`: `X` is squarefree;
  - `hh`: the valuation of `0` is at most 1.
- **First conclusion.** It gives `X ∣ C (c₁ − liftHom q)`, so `c₁ = liftHom 0 1 q`.
- **Contradiction.** `symEval_injective 0 1` (`Risch/TB/Absorbed.lean`, after `liftHom` at :126) maps `X 0 ↦ fvar 1 1` (the `h1` step in `toFrac_syms`) and `C q ↦ liftHom q`. So `X 0 = C q` in `MvPolynomial (Fin 1) (FQ 0)`, which is false (by degree).

**Risk:** the ℤ-algebra diamond on `RatFunc` (`Risch/Rational/Derivation.lean:103–118`) when rewriting `x′`. Rewriting pointwise rather than equating instances avoids it.

## 3. B-S5d and B-S5e: they need `hS` at ℚ

**Is there a pin route?** No cheap or safe one. `b1FamK rootFinderQ` runs `runXE (dynOrc …)`, while `b1Fam` runs `runUW`. The producers differ (`dynR` against today's), and so do the drivers:
- `drvsOrcK` (`B1K.lean:52`) at ℚ uses `ExpOps.span ℚ`, whereas `drvsK_ofQ` (`Risch/S2b/ExecPins.lean:153`) pins only `ExpOps.ofQ`. Under `span`, `posIntRootsK` and `posIntRootsQ` may list roots in a different order, and `readMonicK` reads through `lvlToRatK`.
- The local instance `genFastRes` is not `lvlFastRes`. The `res` functions agree only under degree bounds (`Risch/Run/FastResultant.lean:33–40, 245`), so instance equality fails.
- `PF.logTowerB` / `limitedIntegrateXK` replace `isLogB` / `limitedIntegrateX`.

An exact pin `drvsOrcK orc T = drvs orc T` would mean threading an instance-independence argument through every driver layer. My guess is 600–1,500 lines, with a real chance that some pieces are only semantically equal. I do not recommend it.

**The semantic route.** The precedent is `rischK₀E_ofQ` (`Risch/S2b/OfQSound.lean:327`). Write `orc_K := combFamK rootFinderQ = b1FamK rootFinderQ` and `hS(ℚ)` for `∀ orc, OracleCorrectAllK orc → (dynOrc rootFinderQ orc).SoundE.{0} checkTowerS` at `K₀ = ℚ`. Given `hS(ℚ)`:
- **Correct:** `hc : OracleCorrectAllK orc_K` is `b1FamK_correct _ hS` (`K1/B1Correct.lean:218`).
- **Decides:** `DecidesBelowK orc_K j` holds for every `j`, by `b1AtK_k0log _ rootFinderQ_complete hS` (`K1/Joint.lean:312`; `Risch/Roots/Interface.lean:63`). This is how `dyn_total` builds it (`DynK.lean:294`).
- **Answers:** `drvsK_total_k0` (`K1/Total.lean:45`) gives `li = some (r, [])` with `r ≠ fail`, for every `lc` and `w`.
- **Sound `no`:** `hS(ℚ)`, at `orc_K`, has `LI_no` and `rdeE_no` fields. `ofFP`'s `LI` is the one passed in (`Risch/Const/StageK.lean:559`). On non-log towers `liDynOrcK orc_K` unfolds to `liNonLogK rootFinderQ`, and `rdeDynK F` is `rdeDynOrcK (combFamK F)`.

**B-S5d proof.** Today's `a ≠ fail` by `drvs_li_total` with `b1Fam_correct` (`Risch/P11b/Spec/DrvsTotal.lean:180`, `Risch/B1/Recursion.lean:43`).
- **Today `sol`:** `drvs_li_spec` (`Risch/P11b/Spec/Drvs.lean:98`) gives a real `b, c`. A K-side `no` contradicts `hS.LI_no` on a realization from `exists_realizationK` (`Risch/Const/ModelK.lean:387`, through `isRegularTowerK_rat_iff`).
- **Today `no`:** a K-side `sol` (`K1.drvsK_li_sol`, `K1/DrvsTotal.lean:330`) embeds into `MO C n` and contradicts the spec.
- Estimate: 120–250 lines.

**B-S5e proof.**
- **Today `sol y`:** `rdeFromParam_spec` (`Risch/P11b/Spec/RdeFromParam.lean:28`) with `drvs_spec … b1Fam_correct` shows `y` solves. `rdeDynOrcK_ok` (`K1/Total.lean:129`, `j = n+1`) gives not `err`, and a `sol y'` passes `rdeCheckK`. A K-side `no` contradicts `hS.rdeE_no`. For `y' = y`:
  - if `z = y − y' ≠ 0`, then `i·Db = D(z⁻¹)/z⁻¹`, so `Db` is a log-derivative radical;
  - that contradicts `not_radical_of_regular_exp` (`Risch/Exp/Spec/OracleNo.lean:217`).
  - This uniqueness lemma is new, 40–80 lines.
- **Today `no`:** a K-side `sol` contradicts the model spec.
- Estimate: 150–300 lines.

**Can `hS(ℚ)` be proved now from the existing ℚ soundness?** Only partly. Field by field:

| field | status |
|---|---|
| `stage_no` | cheap: `RunParamsK.ofFP_stage_no` (`Risch/Const/StageNoK.lean:60`) does not use its `IsLogTower` argument, so a sibling for every regular tower is about 20–40 lines |
| `LI_no` on log towers | exists: `limitedIntegrateXK_LI_no` (`Risch/Const/LIK.lean:362`) |
| check fields | exist: `checkTowerS_relation` / `checkTowerS_regular` (`Risch/Const/CheckSpanK.lean:515, 520`) |
| `stageE_no` | moderate: the `no` exit is the residue condition. Port `logStageK_no_cond` to `expLogStageK` and reuse `expLogStage_no_gen` (`Risch/Exp/Spec/ExpStepSpec.lean:1244`) with the `MOK` transfer. 80–150 lines, generic in `K₀` |
| **`LI_no` off log towers, and `rdeE_no`** | **the blocker**: these need soundness of the generic drivers `drvsOrcK` (the `K₀` port of `drvs_spec` / `rdeFromParam_spec`). `OfQSound`'s `ofQ_sound` (`OfQSound.lean:82`) covers only today's drivers with today's instances, and no pin connects them. This is E2's main content and is no easier at ℚ |

**Exact missing fact:** for a correct `orc`, the K-side `no` answers of `(drvsOrcK orc T).li` and of `rdeFromParamK` on `(drvsOrcK orc T).param` are sound. Everything else in `hS(ℚ)` is roughly 150–250 lines of existing or near-existing material.

## 4. Options for B-S5d/e, and the proposed order

- **(i), recommended if E1b should close before E2.** Restate B-S5d and B-S5e with `hS(ℚ)` as a hypothesis, following decision (a). This changes signed text, so it needs sign-off and 2 more "without `hS`" perturbations. E2 discharges it once for every `F`, ℚ included.
- **(ii)** Keep the texts and prove them after E2, instantiating its B-S6 at `rootFinderQ`. The lines are the same, but the proofs wait.

**Proposed stages and order:**
1. **E1b-i′, no `hS`:** S3 and `isK₀LogForm_not_c1` (moved forward from E1b-ii), with statement-check additions (signed-text pins, about 4 perturbations, a lemma-map row).
   - Raw 250–600; checkpoint ~250, trigger ~600.
   - S3 first, then `not_c1`.
2. **E1b-ii′:** B-S5d, then B-S5e (the uniqueness lemma first), under option (i) or after E2 under (ii).
   - Raw 300–650 (including 40–100 for statement checks); checkpoint ~300, trigger ~650.
   - Stop trigger: any proof needing a pin of `drvsOrcK` against `drvs` at ℚ.
3. **E2:** `hS` (`dynOrc` `SoundE` for a correct oracle).
   - `stage_no`'s sibling and `stageE_no` are small (about 100–190 together).
   - The bulk is the `K₀` drivers' soundness.

The combined remainder, 550–1,250, is below the old E1b-i trigger (3,500) plus E1b-ii's (1,000). The old E1b-ii line "B-S5e needs K1 over K₀" is now covered by E1b-T3, conditional on `hS`.

One more thing: `dyn_agree` and B-S6 `dyn_sound` are still `sorry` in `e1b/Draft.lean`; they were not in scope here.
