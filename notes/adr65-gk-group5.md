# ADR 0065 stage 1, group 5 (`adr65-gk6`): working notes

## OPT's csimp speed-ups in the generic run (lead, 2026-12-22)

`origin/main` merged into `adr65-gk6` at `357fed0ce` (main `f0e6135cc`, with OPT's `e69a972`): `Risch/GC/C4/LiftFast.lean`
(`@[csimp] liftWN_eq_F : @liftWN = @liftWNF`) and `Risch/GC/C6c/PrinFast.lean` (`@[csimp] prinOfC_eq_F : @prinOfC =
@prinOfCF`). A `@[csimp]` rewrites only code compiled after it is in scope, so every GK module whose compiled
definitions call `prinOfC` or `liftWN` imports both files (`check_gk_imports.py`: 0 forbidden chains):

| module | computable caller | calls |
|---|---|---|
| `Risch/GK/C6c/RatK.lean` | `ratBranchC0K` | `prinOfC` |
| `Risch/GK/C6c5/RatK1.lean` | `ratBranchC1K` | `prinOfC` |
| `Risch/GK/C6c/RBK.lean` | `rbFactorC0K` | `prinOfC` |
| `Risch/GK/C6c5/RBK1.lean` | `rbFactorC1K` | `prinOfC` |
| `Risch/GK/C4/Defs.lean` | `readInfC` | `liftWN` |
| `Risch/GK/C4/ReadRes.lean` | `liftInfC` | `liftWN` |

(Found by `grep -E '\bprinOfC\b|\bliftWN\b' Risch/GK`; the other hits are proofs or docstrings. `liftSuppC`, which the
GK callers also use, is compiled in `Risch/GC/C6c/Defs.lean`, which already imports `LiftFast`.)

**IR check** (compiled code, `Lean.IR.declMapExt`, following `_redArg`, lambdas, specializations and shared helpers):
the four `prinOfC` callers call `prinOfCF` and not `prinOfC`; `readInfC` and `liftInfC` call `liftWNF` and not
`liftWN`. Permanent guard: `Test/Adr65GKCsimpCalls.lean` (modelled on `Test/Adr65C7aCsimpCalls.lean`; controls: a false
claim about the library's IR is rejected, and a caller compiled before its `@[csimp]` is found calling the slow
version); 3 s, peak RSS 5.79 GB. Scratch negative controls (`~/scratch/adr65/s1/g5/csimp/`): a caller of `liftWN`
compiled with only `Risch.GC.C4.Lift` imported, and one of `prinOfC` with only `Risch.GC.C6c.Defs`: the guard fails on
both (the slow call is found); with the fast file imported it passes on both.

**Answers unchanged; times** (`lake env lean`, nice 19, the same machine, before → after the imports): GK 4 → 6 s,
3Fib 13 → 15, Base 15 → 14, Base2 78 → 46, Mixed 83 → 80, Mixed1 146 → 122, Mixed1Ord 152 → 113, Mixed1Q 79 → 50,
Mixed1Sqrt2 125 → 60, Rat 124 → 55, Rat1 109 → 38, Statements 4 → 4; all rc 0. Peak RSS 5.86–6.65 GB.

## Duplication debt: three parallel coefficient maps (lead, 2026-12-22, §28.53)

`Risch.GC.C6c.Ord.FFRed.bcMap` (`Risch/GC/C6c3/FFRed.lean`; the lead's message names it `Risch.GC.C6c3.FFRed.bcMap`, by
file), `Risch.AlgC.M2.bcMapK` (`Risch/AlgC/M2/RB/BCK.lean`) and `Risch.GK.BC.bcMap` (`Risch/GK/BC/BCMap.lean`) are three
maps `FF C → FF C'` along a coefficient map. FFRed's works in any characteristic, the other two in characteristic 0.
FFRed itself needs no restatement: it is already generic over any field map. To clear at stage 3 or during tuning.
Recorded in `notes/adr65-gk-retirement-map.tsv` too.

## Extra internal hypotheses of group 5 and their dischargers (lead's condition, 2026-12-22)

Each one must be discharged at the run by a named lemma. None may appear in a signed statement. All the lemmas that
carry them are internal and unsigned.

| hypothesis | where | discharged at the run by |
|---|---|---|
| `hεK` (the expansion agrees with `ι` on `K`) | `Risch.GK.C6a.res_fin_bc`, `res_inf_bc` | at their call sites: the expansion's constant clause `hε.2.2.2` through `Risch.GK.BC.bcMap_constK` and `iotaBK_const` (`res_fin_coreKK`, `SemResKK2.lean`) |
| `hτ : ∀ k, τ (ι k) = algebraMap K Ck k` | `embRKK` and every `Kᵢ` lemma (`SemEmbK`, `SemTorsKK`, `SemTorsCKK`, `SemResKK`, `SemResKK2`) | `embP_presHom` (at `τ = embP`, a root of `Rᵢ`) |
| `hK : Algebra.IsAlgebraic K K'` (along `φ`) | `reads_transferK`, `readsKK_*`, `Risch.GK.BC.suppFacts_bcSupp`, `listed_bcSupp(_of)` | `isAlgebraic_NF` (`Risch/GK/C6c5/RBK1.lean`) |
| `hS2`, `halg` (S2 over `Kᵢ`, residues algebraic over `K`) | `torsion_of_elementary_CKK_of`, `rbCoreKK_of`, `rbGateKK_of`, `rbPrinKK_of` | `resDivCK_resK` (S2 over `Kᵢ` with the algebraicity, `Risch/GK/C6c/SemResKK5.lean`); discharged in `rbCoreKK`, `rbGateKK`, `rbPrinKK` (same file) |
| `hm : (tp π).Monic`, `[Fact (Irreducible (tp π))]` (the factor `Rᵢ`) | `SemTorsCKK`, `SemRBCore` | `resFactorsC_spec` (`Risch/GK/C6c/RBKExits.lean`) |
| `[Fact (Irreducible (presField w).poly)]` | `Kᵢ` lemmas | `Risch.GK.M2.fact_presField` |
| `[Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]` | `embRKK` and the `Kᵢ` lemmas | `irr_mapC_of_acceptK` (`Risch/GK/C6c5/RatK1.lean`) |
| `[Fact (Irreducible inp.C.toPolyK)]` | throughout | `irr_of_accept` |
| `hone : mc.one.length ≤ inp.C.n` | `rbPrinKK_of`, `rbPrinKK`, `rbAt_ne_notPrinK`, `rbAt1_ne_notPrinK`, `rbBranchC0K_sound`, `rbBranchC1K_sound`, `logBranchC0K_sound`, `logBranchC1K_sound` | `Risch.GC.C6c.absIrrDecide_one_length` (`Risch/GC/C6c/CompOne.lean`, generic over `K`) from the run's `hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ`, in the wrappers `rbBranchC0K_holds`, `logBranchC0K_holds` (`SemRBTail4.lean`, `SemMixedK.lean`), `rbBranchC1K_holds`, `logBranchC1K_holds` (`Risch/GK/C6c5/SemRB1b.lean`), the rational wrappers `ratBranchC0K_holds` (`SemSound.lean`), `ratBranchC1K_holds` (`SemSound1.lean`), `ratBranchC1Ks_holds`, `ratBranchC1Ks_ne_refused` (`BaseSearchK.lean`), `ratBranchC1K_ne_refused` (`SemComp1.lean`), and the dispatch's `logBranchC1K_ne_refused` (`RBK1Total.lean`): all take `hacc` (lead, 2026-12-22: one interface for D-K2's proof). `hone` stays a hypothesis of `rbBranchC1K_ne_refused`, `rbAtC1K_ne_noOrder`, `rbFactorC1K_ne_noOrder` and the `_sound` lemmas, which `logBranchC1K_ne_refused` / the `_holds` wrappers call with `absIrrDecide_one_length`; `logBranchC1K_sound` now calls `ratBranchC1K_sound` at the search's base point directly (no `hone` form of `ratBranchC1Ks_holds` kept) |
| `hnl` (a residue factor nonlinear over `K`) | `rbTail_residueFreeK`, `rbTail1_residueFreeK`, `res_span_CK`, `logBlocks_resK`, `rbBranchC0K_sound`/`_holds`, `rbBranchC1K_sound`/`_holds` | `hnl_of_resRatK` (`Risch/GK/C6c/SemMixedK.lean`) from `resRatC = false` in the dispatch (`logBranchC0K_sound`, `logBranchC1K_sound`); as ℚ's §28.20 (without it S12 is false) |
| `[PresComplete K]` | `logBlocks_resK` (`checkPsiK_sound`), `res_span_CK` (`PresComplete.complete` for the chosen factor's presentation), all of step 4 | a class hypothesis on `K` (S-K6), as in groups 4–5 (`rbAtC0K_ne_noOrder`); not discharged per run |
| `[Differential K]`, `[Fact (∀ c : K, c′ = 0)]` | the semantic lemmas (as `ratBranchC0K_holds_integral`) | removed in the final wrappers by the zero derivation: `ratBranchC0K_holds`, `rbBranchC0K_holds`, `logBranchC0K_holds`, `rbBranchC1K_holds`, `logBranchC1K_holds` |
| `hτ` with `τ = embP` | `hu_core_auxK`, `hu_coreCK`, `hu_coreC1K`, `res_span_CK` (`DOverG (embRKK presHom R τ hτ)`) | `embP_presHom` (`SemRBHolds.lean`) |
