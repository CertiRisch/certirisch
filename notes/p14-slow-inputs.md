# Inputs past the reference run's performance limit (for P14)

The reference run (`risch`, interpreted, nested `Frac` arithmetic) is correct on these inputs but
gives no answer within the stated time. They are recorded for P14 (the fast producer on flat data,
ADR 0005 task table), not as correctness issues: totality is proved, and every answer is checked.

| id | source | input | expected | observed |
|---|---|---|---|---|
| WN-P | P11a status 5 | weak normalization with residues `1` and `1/P`, `P` a product of many small primes | `integral` | correct but the complete root finder must factor an ~800-digit integer |
| C03 | P11a review M-2 (`~/scratch/review-p11a/fuzz/C03.lean`) | `ℚ(x)(L)(θ)`, `L = log x`, `θ = e^{x·L}`: `f = D(3θ + ((xL − 2)/(L² + 2))/θ) − 3·D(θ − 2)/(θ − 2)` | `integral` | no answer in 2400 s; each summand alone answers `integral` in 20–30 s |
| C28 | P11a review M-2 (`~/scratch/review-p11a/fuzz/C28.lean`) | `ℚ(x)(E)(θ)`, `E = eˣ`, `θ = e^{E}`: `f = D((x² − 1)θ + ((x² − 1)/(E − 2))/θ) + 3·D(θ + (x − 2)/(x² − 2))/(θ + (x − 2)/(x² − 2)) + 3θ²` | `notElementary` (the `3θ²` term: `Dw + 2E·w = 3` has no solution in `ℚ(x)(E)`) | no answer in 2400 s |
| M1 | P11b status 2 | `ℚ(x)(eˣ)(log x)(ψ = e^{x·log x})`: `f = (log x + 1)·ψ` | `integral` (`ψ`) | correct; 521 s interpreted, 85 s native |
| M2 | P11b status 2 | same tower: `f = ψ` (`∫ xˣ`) | `notElementary` | correct; 303 s interpreted, 49 s native. Kept as the interpreted path test (`Test/P11bMixed.lean`) |
| M3 | P11b status 2 (`slowtests` `mixed-eex-int`) | `ℚ(x)(eˣ)(log x)(ψ = e^{eˣ})`: `f = eˣ·ψ` | `integral` (`ψ`) | correct; no answer in 1200 s interpreted (stopped by `timeout`); **203 s native**, certificate checked |
| M4 | P11b status 2 | same tower: `f = ψ` (`Ei(eˣ)`) | `notElementary` | correct; 1064 s interpreted |
| M5 | P11b status 2 (`slowtests` `mixed-ex2-int`) | `ℚ(x)(eˣ)(log x)(ψ = e^{x²})`: `f = 2x·ψ` | `integral` (`ψ`) | correct; no answer in 1200 s interpreted; **311 s native** |
| M6 | P11b status 2 (`slowtests` `mixed-ex2-erf`) | same tower: `f = ψ` (erf) | `notElementary` | correct; no answer in 1200 s interpreted; **281 s native** |
| M-C-int | Phase 3 exit review L-4 (`notes/reviews/2026-11-05-phase3-exit.md`; `~/scratch/review-phase3/diff/`) | `ℚ(x)(log x)(ψ = e^{x·log x})(log(ψ + x))`: `f = D(t3·ψ)` | `integral` (`v = ψ·t3`) | correct; **868 s native** (`lake exe expcorpus`; the review's limit was 900 s) |
| S-hexp-logx2 | exp/log corpus (`corpus/explog.json`, Phase 3 exit; SymPy test_risch.py line 297) | `ℚ(x)(log x)(e^{x²})`: SymPy's degree-4 integrand in `e^{x²}` | `notElementary` | correct; 209 s **native** (`lake exe expcorpus`; over the first limit of 120 s) |
| S-issue23948 | exp/log corpus (`corpus/explog.json`, Phase 3 exit; SymPy test_risch.py `test_issue_23948`, log 5 replaced by 2) | `ℚ(x)(log x)(eˣ)(log u)`, `u = −log²x − 2x·log x + eˣ + 2 − x² − x`: SymPy's degree-12 integrand | `integral` (`(x − 3)⁴e^{−2x}·log²u`, checked numerically) | no answer in 600 s **native** (`lake exe expcorpus`; first limit 120 s) |

**Probable cause (C03, C28):** coefficient swell in the combined denominator `θ·(θ − c)` with
coefficients one level down (the class of v0.5 review M-1; "P10c status 16" defers it to P14). Not
profiled further.

**Profile (M1–M6, P11b):** an exp step over the mixed level `ℚ(x)(eˣ)(log x)`.
- `perf` on the interpreted run: the IR interpreter's own overhead dominates (`eval_body`,
  `interpreter::call`, the symbol-cache lookups, `lean_name_eq`). No GMP or big-integer routine is
  among the top samples, so this is not coefficient swell.
- Natively compiled, M1–M2 are about 6× faster. That is still slow: the parametric RDE at
  `Tel`'s log level (about 66–77 s interpreted per coefficient equation), with every operation in
  `Lvl 2 = Frac (Frac (Frac ℚ))` normalized.
- So this is the reference algorithm's known cost (risk D3, nested exact arithmetic), made worse
  by interpretation.
- M5–M6 are in the opt-in compiled runner (`lake exe slowtests`, not in CI) with their expected
  answers.

The Lean texts (verbatim from the review):

```lean
-- C03
def TL : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def T : Tower 2 := TL.snoc (.exp (Lvl.up x * Lvl.t 0))
def X : Lvl 2 := Lvl.up (Lvl.up x)
def L : Lvl 2 := Lvl.up (Lvl.t 0)
def th : Lvl 2 := Lvl.t 1
def f : Lvl 2 := T.D ((3 : Lvl _) * th + ((X * L + -2) / (L ^ 2 + 2)) / th) + (-3 : Lvl _) * T.D (th + (-2 : Lvl _)) / (th + (-2 : Lvl _))

-- C28
def T1 : Tower 1 := T0.snoc (.exp x)
def T : Tower 2 := T1.snoc (.exp (Lvl.t 0))
def X : Lvl 2 := Lvl.up (Lvl.up x)
def E : Lvl 2 := Lvl.up (Lvl.t 0)
def th : Lvl 2 := Lvl.t 1
def f : Lvl 2 := T.D ((1 * (X ^ 2 - 1)) * th + ((X ^ 2 - 1) / (E + -2)) / th) + (3 : Lvl _) * T.D (th + ((X - 2) / (X ^ 2 - 2))) / (th + ((X - 2) / (X ^ 2 - 2))) + (3 : Lvl _) * th ^ 2
```

## K0b timeouts (ADR 0007 open conjecture, 2026-11-08)

The K0b coverage run for ADR 0007's open conjecture (scratch only, `~/scratch/k0b/`) gave no
answer in **600 s native** on 20 of its 165 P11b inputs, in both modes (library `risch` and the
traced copy). They are recorded here for P14, not as correctness issues; the expected answers are
not established except where the integrand is `D(·)` by construction. Notation: `[exp x; log x;
log t2]` is `ℚ(x)(t1 = eˣ)(t2 = log x)(t3 = log t2)`.

Two shapes, both three steps over an exp step:

- **log over log over exp** (12 inputs): `[exp x; log x; log t2]` (`B-ell-0`..`7`) and
  `[exp x; log(t1 + 1); log x]` (`B-ell2-0`..`3`);
- **exp over log over exp, exponent `t1 + t2`** (8 inputs): `[exp x; log x; exp(t1 + t2)]`,
  `[exp x²; log x; exp(t1 + t2)]`, `[exp x; log(x² − 2); exp(t1 + t2)]` and
  `[exp x; log x; exp(t1/(x² − 2) + t2)]`, each with `f = t3·t2` and `f = D(t3·t2)`.

| id | tower | `f` | expected |
|---|---|---|---|
| B-ell-0 | `[exp x; log x; log t2]` | `t3` | — |
| B-ell-1 | same | `t3·t1` | — |
| B-ell-2 | same | `t3/x` | — |
| B-ell-3 | same | `t1·t3/(x·t2)` | — |
| B-ell-4 | same | `t3²/x` | — |
| B-ell-5 | same | `t3/(x² − 2)` | — |
| B-ell-6 | same | `D(t3·t1)` | `integral` |
| B-ell-7 | same | `t1·t2·t3` | — |
| B-ell2-0 | `[exp x; log(t1 + 1); log x]` | `t2·t3` | — |
| B-ell2-1 | same | `t3/(t1 + 1)` | — |
| B-ell2-2 | same | `D(t3·t2)` | `integral` |
| B-ell2-3 | same | `t3·t1` | — |
| B-ele-sum-3 / -5 | `[exp x; log x; exp(t1 + t2)]` | `t3·t2` / `D(t3·t2)` | — / `integral` |
| B-e2l-sum-3 / -5 | `[exp x²; log x; exp(t1 + t2)]` | `t3·t2` / `D(t3·t2)` | — / `integral` |
| B-elq-sum-3 / -5 | `[exp x; log(x² − 2); exp(t1 + t2)]` | `t3·t2` / `D(t3·t2)` | — / `integral` |
| B-ele-tq-3 / -5 | `[exp x; log x; exp(t1/(x² − 2) + t2)]` | `t3·t2` / `D(t3·t2)` | — / `integral` |

Not profiled. Every K0b input on the two log-over-log-over-exp towers timed out; on the four
`exp(t1 + t2)`-type towers, the other integrands (`-0`..`-2`, `-4`, `-6`..`-9`) answered within
the limit. Inputs: `~/scratch/k0b/inputs_b.json`
(generator `make_inputs_b.py`).

**The 12 log-over-log-over-exp inputs: resolved by the tower-levels fix (re-run 2026-11-10).**
They were re-run on `main` at `17dded8`, which includes the levels fix `4f7001e`. Settings: both
modes (library `risch` and the traced copy), 600 s each, 6 jobs, on a quiet machine. Scratch
files: `~/scratch/k0r/` (`run.py`, `out/`, `report.md`). Every input answers, identically in
both modes. No input answers `unknown`.

| id | answer | time (plain / rec) | peak RSS |
|---|---|---|---|
| B-ell-0 | `notElementary` | 58.6 s / 59.3 s | 73–75 MB |
| B-ell-1 | `notElementary` | 66.7 s / 67.0 s | 73–74 MB |
| B-ell-2 | `integral`, `v = t2·t3`, no root sum | 63.7 s / 63.9 s | 75–76 MB |
| B-ell-3 | `notElementary` | 62.1 s / 61.9 s | 76–77 MB |
| B-ell-4 | `integral`, `v = t2·t3² − 2·t2·t3`, no root sum | 123.3 s / 125.1 s | 76–77 MB |
| B-ell-5 | `notElementary` | 65.8 s / 65.8 s | 76 MB |
| B-ell-6 | `integral`, `v = t1·t3` (expected: `D(t3·t1)`) | 73.6 s / 72.6 s | 75–76 MB |
| B-ell-7 | `notElementary` | 461.2 s / 470.3 s | 86 MB |
| B-ell2-0 | `notElementary` | 469.3 s / 475.5 s | 86–87 MB |
| B-ell2-1 | `notElementary` | 68.3 s / 68.6 s | 75–76 MB |
| B-ell2-2 | `integral`, `v = t2·t3` (expected: `D(t3·t2)`) | 73.3 s / 73.0 s | 76–77 MB |
| B-ell2-3 | `notElementary` | 72.6 s / 72.3 s | 76–77 MB |

- **Known answers:** the two inputs built as derivatives (B-ell-6, B-ell2-2) answer `integral`
  with the expected antiderivatives.
- **Agreement:** the answers match the levels record below (4 `integral`, 8 `notElementary`).
  These inputs were run from `inputs_b.json` directly (`D(·)` included), not expanded by hand.
- **Margin:** B-ell-7 and B-ell2-0 take 461–476 s, within 600 s but with little margin.
- **Still open:** the 8 `exp(t1 + t2)`-type timeouts above were not re-run. The levels fix's
  record does not cover them.

## K0d stack overflows (ADR 0007 open conjecture, 2026-11-08)

Separate from the timeouts above: these runs **crash** (stack overflow, exit −6, no answer). Both
modes (library `risch` and the traced copy) crash the same way. Scratch only (`~/scratch/k0d/`,
inputs `inputs.json`, generator `make.py`). `P` is the product of the primes below 2000 (843
digits). The tower `[log(x − 2); exp(x + (1 + P)·t1)]` is the lead's K0d tower, so
`t2 = eˣ·(x − 2)^(1+P)`.

| id | tower | `f` | time to crash (rec / plain) |
|---|---|---|---|
| A0-0 | `[log(x − 2); exp(x + (1 + P)·t1)]` | `t2` | 8.6 s / 8.7 s |
| A0-1 | same | `t2/(x² + 1)` | 12.8 s / 8.9 s |
| A0-2 | same | `t2·t1` | 10.7 s / 8.6 s |
| A0-3 | same | `x·t2` | 9.6 s / 8.7 s |
| A0-4 | same | `t2²` | 11.7 s / 8.6 s |
| A4-0 | A0's tower + `exp(x − t1/t2)` | `t3` | 90.8 s / 79.3 s |
| A4-1 | same | `t3/(x² + 1)` | 111.9 s / 86.5 s |
| A4-2 | same | `x·t3` | 104.2 s / 86.4 s |

**Where (A0-0, backtrace under gdb, `~/scratch/k0d/gdb_A0-0.txt`):** the stack is
`npowRec`, specialized at `Risch.Exp.stripG` and called from `Risch.Exp.strip0`, recursing on
itself; the innermost frames are a GMP big-integer allocation (`lean_nat_big_sub`). `stripG`
(`Risch/Exp/OracleCore.lean`, the logarithmic-derivative test) forms
`z₁ = ∏ gcd(d, a − m·Dd)^m` over the integer residues `m`; here one residue is about `1 + P`, and
`^ m.num` is computed by `npowRec`, one stack frame per unit of the exponent.

The likely fix is to compute the power by repeated squaring, or to avoid forming the power
altogether (the test needs only `z₁′/z₁ = Σ m·g′/g`). **Not fixed:** that is a separate P14
decision. Only A0-0 was backtraced. That the other seven crash in the same place is not checked.

**A second site (2026-11-08, after ADR 0007's option 2).** `elemForm0` (`Risch/Exp/ElemForm0.lean:82`)
forms `z = ∏ fac(n)^n.num` the same way. On `Test/ElemForm0Cex.lean`'s input
(`α = 1 + 1/x + (1+P)/(x−1)`), the full run used to hang in the complete root search (factoring
`P`). With the complete fast finder it now reaches this product and overflows the stack after
about 6 s (`lake env lean`; not backtraced). Not fixed: part of the same P14 decision.

**Decision (lead, 2026-11-08): a resource limit, not fixed.** At both sites the power is part of
the **returned value**, not only an intermediate. `stripG` returns `some (some (z₁, r))` with
`z₁ = ∏ gcd(d, a − n·Dd)ⁿ`, and `elemForm0` returns `.yes m z` with `z = ∏ fac(n)ⁿ`. On these
inputs `z` is `(x − 2)^(1+P)` (or `(x − 1)^(1+P)`), a polynomial of degree about 10^842. So:
- **Repeated squaring can't help.** It removes the deep recursion, but the result has about
  10^842 coefficients, so memory runs out instead of the stack.
- **Skipping the power can't help.** The checks could use `z′/z = Σ n·g′/g`, but `z` is still
  built to be returned.

The code is left unchanged: these inputs exceed the available memory, and every statement is about
values.
- **Possible future design item (option 1, not scheduled): a factored witness.** `stripG`'s result
  and `ExpLogDerivAns.yes` would carry `z` as a list of (factor, exponent) pairs, the checks
  would use `Σ n·g′/g`, and `z` itself would exist only at the spec level. Every value becomes
  representable. But the oracle answer type and the meaning of signed-off oracle statements
  change, so it needs its own ADR and sign-off.
  - **Another case: B1's `b1Target` (2026-11-10; ADR 0007, K1-B restated on option 2).**
    `b1Target` builds `u = logProd …` with the residues as exponents, and `nthRootC` takes its
    `N`-th root.
    - On `α_P = D(t − 1)/(t − 1) + (1 + P)·D(t − 2)/(t − 2)` in `ℚ(x)(eˣ)` (Appendix H's
      `GapCheck`), that is `u = (t − 1)·(t − 2)^(1 + P)`.
    - Evaluating `b1At 1 T1 1 α_P` (and `combFam`) overflows the stack: exit 134 after 7.6 s,
      12.9 GB peak (`~/scratch/k1b/G5.lean`, `G6.lean`).
    - K1-B3 says the answer is `yes 0`. Before option 2 it was `undecided` at once, because
      the root sum stopped B1 before `b1Target`.
    - A factored witness would carry `u` as (factor, exponent) pairs and take roots factor by
      factor.
    - Recorded only. The lead decided "no definition change now" (2026-11-10).
- **Rejected: an exponent cap** (answer `undecided`, or fail, above some `|n|`). It adds exactly
  the kind of `undecided` path that ADR 0007's headline `risch_ne_unknown` must exclude.

## ADR 0008's checker: faster power checks (follow-up, 2026-11-09)

ADR 0008's T2 cost run (S2 status) found `repOf`, the tower checker for expressions, slow on
large rational functions: `S-hexp-logx2` 10.3 s (against `risch`'s 213 s), and five level-3
entries 4–9 s (up to 21% of `risch`'s time on `H-unknown-T4b`). Under T2 as revised (lead,
2026-11-09: over 1 s and over 25% of `risch`'s time) this is not a stop, but faster power checks
in `repOf` are a P14 item. `repOf` is ADR 0008's D4: a change needs sign-off. Raw times:
`~/scratch/adr8/cost/*_t2.jsonl` (not in the repo).

## Tower levels: instances rebuilt on every use (signed off 2026-11-09; ADR 0005 D3 amendment)

**Diagnosis (confirmed in the compiled code).** `Lvl n` is `(levelData n).carrier`, and the
instances `instFieldLvl n` and `instDecidableEqLvl n` call `levelData n`. In the generated C, each
call recomputes `levelData` from level 0 (a linear recursion, with no memoization), and building
`Frac.instField` computes `0 := mk 0` and `1 := mk 1`, normalizing both with a gcd one level
down. So every use of an operation on `Lvl n` first rebuilds the instances, with gcds, at
every level below.

Micro-benchmark (`expcorpus` scratch mode, native, under the gate lock):

| `Lvl m` | `0 = 0` via the instances | 10 additions, cached instance | the same, via the instances |
|---|---|---|---|
| 2 | 14 ms | 140 ms | 310 ms |
| 3 | 0.5 s | 4.95 s | 11.1 s |
| 4 | 17.6 s | 172 s | 383 s |

The rebuild is about half the cost of an operation, and nearly all of a comparison or constant.
What remains, a factor of about 35 per level with the instance cached, is the arithmetic itself
(nested gcd-normalized fractions); this proposal does not change it.

**Fix (signed off by the lead, 2026-11-09, as an amendment to D3's computation, not its meaning;
landed from branch `p14-frac`; prototype `p14-levels` `870ba66`).** The lead asked for
each level's instances to be built once and shared. In pure code without `implemented_by` that
means passing the instances through every signature that uses `Lvl n` (a large refactor of the
signed-off provenance bodies). The prototype makes the rebuild cheap instead. `0`, `1`, `cst`
(so `C` and `up`) and `X` in `Risch/Tower/Frac.lean` are built as `ofP p = ⟨p/1, _⟩` without
normalizing. `p/1` is already reduced (`ofPoly_isReduced`), and `ofP_eq_mk : ofP p = mk (p/1)`
holds by `toRF_injective`, so every value is the same as before. Only the computation changes.
No statement or definition elsewhere changes.

Proofs adjusted:
- `Frac.lean`: `toRF_zero`, `toRF_one`, `toRF_cst`, `toRF_X` (one `rw`/`simp` lemma each).
- `Risch/Exp/Spec/LogLevelDriverSpec.lean`: `hX` was `rfl`, now `(Frac.ofP_eq_mk _).symm`.
- `Risch/Structure/Descent.lean`: three `show`s need `rw [Exp.OracleSpec.ofP_C']` first.
- Rejected: also redefining `Risch.Run.ofP` (`FastResultant.lean`) as `Frac.ofP`. It caused
  `whnf` heartbeat timeouts in `P11b/Body.lean` and `BaseLevelSpec.lean`. That function is unchanged.

With the micro-benchmark on the prototype, "via the instances" equals "cached" at every level
(`Lvl 4`: 173.8 s against 172.7 s), and `0 = 0` takes 0 ms. `scripts/fullsuite.sh` passes on the
prototype (build, axiom audit, lemma map, every `Test/*.lean` with 0 failures, mutation tests).

**Measured gain** (native `expcorpus`, `/usr/bin/time` inside the gate lock; same answers before
and after on every input that answered both times):

| input | before | after |
|---|---|---|
| H-unknown-T4 / -T4b (`risch`) | 43.9 s / 42.6 s | 5.2 s / 5.3 s |
| R-exp-1198 (`risch`) | 73.9 s | 9.2 s |
| H-nested-exp (`risch`) | 79.0 s | 10.2 s |
| R-exp-1161 (`risch`) | 90.7 s | 15.1 s |
| S-hexp-logx2 (`risch`, level 2) | 207 s | 196 s |
| R-log-457 (ADR 0008 builder) | 198 s | 20.6 s |
| R-exp-1239 (builder) | 55.1 s | 7.0 s |
| R-exp-1054 / -1142 (builder) | 82.1 s / 82.6 s | 10.3 s / 10.8 s |
| B-ell-0 / -1 (K0b) | no answer in 600 s | 54.9 s / 61.8 s |
| B-ell-2..5, -7, B-ell2-0, -1, -3 | no answer in 600 s (K0b run) | 57–421 s |
| B-ell-6 (`D(t3·t1)`, expanded by hand) | no answer in 600 s (K0b run) | 68.5 s, `integral`, `v = t1·t3` |
| B-ell2-2 (`D(t3·t2)`, expanded by hand) | no answer in 600 s (K0b run) | 69.3 s, `integral`, `v = t2·t3` |
| S-issue23948 | no answer in 600 s | no answer in 600 s |

Peak memory is unchanged (82–95 MB). With the prototype, all 12 log-over-log-over-exp inputs
answer within 600 s (55–421 s): B-ell-2, -4, -6 and B-ell2-2 `integral`, the other eight
`notElementary`; B-ell-6 and B-ell2-2 give the expected antiderivatives. (Those two are `D(·)`,
which `expcorpus` does not parse, so they were run with the derivative expanded by hand. Only
B-ell-0 and -1 were re-run on the old binary; the other "before" entries are the K0b run's.)
S-hexp-logx2 barely moves: at level 2 the arithmetic dominates. S-issue23948 stays a timeout.
Raw data: `~/scratch/p14lvl/measure.jsonl` (not in the repo).

**Follow-up (P14, not now; lead, 2026-11-09): the per-level arithmetic cost.** With the rebuild
gone, an operation on `Lvl m` still costs about 35× as much as one on `Lvl (m − 1)` (10 additions
of a generator: 140 ms at `Lvl 2`, 4.85 s at `Lvl 3`, 173 s at `Lvl 4`). This is the nested
gcd-normalized arithmetic itself (D3's known cost; ADR 0005 risk 1). It is why S-hexp-logx2
barely moved and S-issue23948 still times out.

## ADR 0017: `integrateExpr`'s interpreted cost keeps routed entries out of `Test/` (follow-up, lead, 2026-11-11)

**Follow-up (P14, not now).** Through `routeExpr2` under `#eval`, 369 of Sq's 1,147 routed corpus
entries take 102–112 s each, against about 16 s for the same front end compiled (`expcorpus xy`):
about 7× compiled. All 369 are `notElementary`, and nearly all are three-root products (350 from
Rubi 1.1.1.3, e.g. `1/(√x·√(1−x)·√(x+1))`). The cost is ADR 0008's `integrateExpr`, which runs
before routing; Sq's own run takes at most 1.6 s. These entries are too slow for `Test/` files
well under 120 s, so they are covered by the run's record (`corpus/ROUTE2_SQ_RESULTS.md`), Sq's
own corpus tests, and a sample of 4 (`Test/Route2SqSlow01–04`, about 100 s each). Four-root
products (8 entries, Rubi 1.1.1.4) exceed 900 s even compiled and are recorded losses. A faster
interpreted (or compiled) front end would bring the 369 into `Test/` and might reach the 8.

## ADR 0018: three slow trig entries, candidates for the compiled routed check (lead, 2026-11-11)

**Candidates for the compiled routed check.** *Update (lead, 2026-11-11): a compiled routed check
is now signed off and being built (the towers session), so these three entries can join it.*
When this was first recorded, none existed (ADR 0014 had decided against one).
Three of ADR 0018's 21 trig entries take over the 300 s default through `integrateK`
interpreted (`lake env lean`, one entry per file, under the lock, re-run once at 900 s), so they
stay in the record only (`corpus/TRIG_RESULTS.md`), not in `Test/`:

| id | integrand (Rubi) | answer | time | sizes `e`+`G` |
|---|---|---|---|---|
| R-exp-1137 | `E^x*Sec[1 - E^x]^3` | integral | 344.5 s | 24+123 |
| R-log-364 | `Log[Cos[x]]*Cos[x]` | integral | 358.8 s | 28+92 |
| R-log-368 | `Log[Sin[x]]*Sin[x]^3` | integral | 613.6 s | 35+139 |

Times are the whole `lake env lean` process, imports included (the other 18 entries take
5.1–56.5 s), so nearly all of it is the run on `e + G`. The producer's `G` is printed with
combined log parts. The other 18 are guarded in `Test/M2ICorpus1–4.lean`.

**The corpus extension (lead, 2026-11-11; ADR 0018 F7).** Of 363 more trig entries within M2-I's
reach (`corpus/TRIG2_RESULTS.md`), 40 are sampled in `Test/M2ITrig01`–`06.lean`. The other 304
under 300 s, the 6 `integral` entries over 300 s (366–631 s, measured 8 at a time without the
lock) and the 10 without an answer within 900 s go to the compiled routed check, extended with a
path filter on the M2-I code. That CI change is to be proposed with measured compiled times after
the gate restructure lands.
