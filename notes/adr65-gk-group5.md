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
