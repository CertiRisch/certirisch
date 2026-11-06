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
