# Inputs past the reference run's performance limit (for P14)

The reference run (`risch`, interpreted, nested `Frac` arithmetic) is correct on these inputs but
gives no answer within the stated time. They are recorded for P14 (the fast producer on flat data,
ADR 0005 task table), not as correctness issues: totality is proved, and every answer is checked.

| id | source | input | expected | observed |
|---|---|---|---|---|
| WN-P | P11a status 5 | weak normalization with residues `1` and `1/P`, `P` a product of many small primes | `integral` | correct but the complete root finder must factor an ~800-digit integer |
| C03 | P11a review M-2 (`~/scratch/review-p11a/fuzz/C03.lean`) | `ℚ(x)(L)(θ)`, `L = log x`, `θ = e^{x·L}`: `f = D(3θ + ((xL − 2)/(L² + 2))/θ) − 3·D(θ − 2)/(θ − 2)` | `integral` | no answer in 2400 s; each summand alone answers `integral` in 20–30 s |
| C28 | P11a review M-2 (`~/scratch/review-p11a/fuzz/C28.lean`) | `ℚ(x)(E)(θ)`, `E = eˣ`, `θ = e^{E}`: `f = D((x² − 1)θ + ((x² − 1)/(E − 2))/θ) + 3·D(θ + (x − 2)/(x² − 2))/(θ + (x − 2)/(x² − 2)) + 3θ²` | `notElementary` (the `3θ²` term: `Dw + 2E·w = 3` has no solution in `ℚ(x)(E)`) | no answer in 2400 s |

**Probable cause (C03, C28):** coefficient swell in the combined denominator `θ·(θ − c)` with
coefficients one level down (the class of v0.5 review M-1; "P10c status 16" defers it to P14). Not
profiled further.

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
