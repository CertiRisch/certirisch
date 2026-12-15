# Known debt 44: where `absIrrDecide`'s time goes, and proposed fixes (scoping, 2026-12-15)

Read-only scoping of known-debt 44 (C1's absolute-irreducibility decision, ADR 0065 §11; update of 2026-12-15:
`absIrrDecide` did not finish in 20 min on §10.9a's nodal quartic). No file under `Risch/` was changed. Every number
below was measured interpreted (`#eval` under `lake env lean`), on `main` at `e869012c` (the C1 code is unchanged
since `f7baf481`). Each run was a light job: `scripts/heavy_run.sh --light scripts/capped.sh 16384 -- lake env lean
-DautoImplicit=false …`, at most two at once in `rischlight.slice` (2 CPUs). Timings from runs that shared the slice
can differ by up to about 1.5× between runs (the nodal quartic's first stacked diagonalization: 1.9 s alone, 2.9–3.2 s
shared). Ratios were always measured inside one process.

Scratch files: `~/scratch/debt44/` (harness `Prof.lean`; drivers `P2b`, `P5`–`P7`, `P9`–`P13`, `Bench.lean`; the
concatenated `runN.lean` that were compiled; output in `live.log`, `cur/results.txt`). The harness copies the body of
`Risch.GC.R2.round` with a timer around each stage and calls the library for everything else (`tables`, `traceT`,
`diagT`, `stopPR`, `stackDiag`, `diag`, `spanBasis`, `trager`, `infElt`, `checkMax`, `checkMaxAt`,
`AC.checkAccept`).

## 1. Summary

- **The 20+ minutes are the (c4′) chain, not Round 2.** `absIrrDecide` builds a chain (`MaxCert.withChain`) at the
  stop of each of its four Round-2 runs. On the finite side `spanBasis` diagonalizes the products `G_a·L_b`
  **exactly** over `ℚ[x]`. Their coefficients explode: on the nodal quartic's level 1 (16×4), the 7th elimination
  step reached 56,930-bit coefficients and took 62 s, still in stage 2 of 4. Without the chain the whole decision
  takes about 19 s.
- **Yet every one of those products is ≡ 0 mod `p`** (`p` = the squarefree discriminant factor, degree 11). Built on
  levels `Iʲ + pΛ`, the chain is complete at level 2 (`k = 2`). Building it takes 2.4 s, and its certificates pass
  the unchanged `checkMaxAt`/`checkAccept`. This is the first fix that known-debt 44 suggests. **It is the one fix
  that is required**: no constant-factor speed-up can match exponential coefficient growth.
- **Constant factors in D1 (`Risch/GC/Diag.lean`) and in CompPoly's division.** `step` recomputes each elimination
  multiplier (a polynomial division) at every entry it touches. Computing each one once gives an identical result
  and is **14×** faster on the stacked diagonalization. CompPoly's `/` (and `%`) is **43×** slower than plain array
  long division, which gives another **~2×** inside D1. Both can be proved-equal `@[csimp]` speed-ups.
- **The `n = 5` curve has a second blow-up**, in Round 2 itself: D1's own elimination over `ℚ[x]`. `diagT` turns
  8-bit trace entries into 2,339-bit transforms, and the stacked diagonalization's `V2` reaches 5,506 bits. The finite
  Round 2 finishes, in about 10 min (round 1 ≈ 295 s, round 2 327 s from a content-free basis; §6), so F3 + F4 alone
  would bring it to roughly a minute (a projection). Removing the growth at its source needs a D1 change (§5, F6(c)).
- **The checker is cheap.** On every curve in §4, `checkAccept` on the route's certificate takes 2–483 ms; the
  finite `checkMax` dominates it.

## 2. Profile of the nodal quartic `y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³` (§10.9a)

`deg Δ = 12`, `deg p = 11`. Steps 1–2: two finite rounds (one enlargement), one round at ∞. Trager: `k = (−2, 0, −2,
−1)`, `h = 1`. Accept step: one finite and one ∞ re-run, each stopping at once (T6).

Without the chain (`~/scratch/debt44/run6.lean`):

| stage | finite, round 1 (enlarge) | finite, round 2 (stop) | at ∞ | accept, finite | accept, ∞ |
|---|---|---|---|---|---|
| `tables` + `traceT` | 7 ms | 56 ms | 9 ms | 7 ms | 6 ms |
| `diagT` (D1 on `T`, 4×4) | 86 ms | 65 ms | 31 ms | 68 ms | 31 ms |
| `Cw` | 163 ms | 224 ms | 87 ms | 126 ms | 86 ms |
| `stopPR` (D1 on `[Φ mod p ; p·I]`, 20×4) | 2,943 ms | 9,420 ms | 105 ms | 1,849 ms | 112 ms |
| `stackDiag` (the **same** diagonalization again) | 3,161 ms | — | — | — | — |
| rest (`diag s3`, new basis, `mdet`, (c2) data) | 12 ms | 1 ms | 0 ms | 1 ms | 0 ms |

Trager: 4 ms (`tragerFuel` 2 ms, `mkSolver` 1 ms). Total without the chain: 16.2 s (Steps 1–2) + 0.24 s + 2.1 s +
0.28 s ≈ **19 s**, of which the stacked diagonalizations are 17.5 s. In an enlarging round the stacked
diagonalization is done twice: `stopPR` computes it and returns `none`, then `stackDiag` recomputes it.

D1 on the stacked matrix, step by step (`run6`), shows the remaining growth: the top block is not reduced mod `p`
during elimination, so the entries of `A` grow to 913 bits and those of `U` (20×20) to 914 bits by step 7.

**The chain** (`run5.lean`, level 1 of the Step-1 finite certificate). The generators `G` have degree ≤ 18 and
140-bit coefficients; the 16 products have degree ≤ 40 and 287 bits. `spanBasis` (D1 on the 16×4 product matrix),
step by step:

| step | stage | time | largest coefficient of `A` | of `U` |
|---|---|---|---|---|
| 1 | 0 | 1.3 s | 305 bits | 472 bits |
| 3 | 0 | 3.0 s | 285 bits | 481 bits |
| 5 | 1 | 0.9 s | 2,395 bits | 590 bits |
| 6 | 1 | 19.6 s | 44,638 bits | 40,609 bits |
| 7 | 1 | 62.0 s | 56,930 bits | 50,361 bits |

The run was stopped after step 7. The same chain is built again on the accept step's re-run (the Step-1 chain is
discarded: `absIrrDecide` keeps only `B` from Steps 1–2). Both are in the 20+ minutes. All 16 products reduced mod
`p` are 0, and the stacked `[prods mod p ; p·I]` diagonalizes in 4 steps of 7–41 ms.

## 3. Measurements behind each fix

**F1, the chain on `Iʲ + pΛ`** (`P10.lean`, `P11.lean`). Producer only, in scratch (`mkChainP`). Level `j + 1` is a
basis of `span(products mod p) + pΛ` (`spanBasis` on the products reduced mod `p`, stacked on `p·I`). The witness
of a product `v` is `coords(v mod p) + Σᵢ (v div p)ᵢ · coords(p·eᵢ)`, polynomial because `v` lies in the new level.
It is still a valid chain: `G·(Iʲ + pΛ) ⊆ Iʲ⁺¹ + pΛ`, and `Iᵏ + pΛ = pΛ` once `Iᵏ ⊆ pΛ`. The checker is unchanged:
each certificate was passed to the library's `checkMaxAt`.

| curve | certificate | chain time | `k` | `checkMaxAt` | controls rejected |
|---|---|---|---|---|---|
| nodal quartic | Step 1, finite | 2,391 ms | 2 | true | 4 of 4 |
| | Step 2, ∞ | 3 ms | 1 | true | 2 of 4 (see below) |
| | accept, finite | 1,637 ms | 2 | true | 4 of 4 |
| | accept, ∞ | 4 ms | 1 | true | 2 of 4 |
| cuspidal quartic | Step 1, finite | 1,956 ms | 2 | true | 4 of 4 |
| | accept, finite | 1,394 ms | 2 | true | 4 of 4 |
| | both ∞ | 3 ms | 1 | true | 2 of 4 |

The four negative controls: the certificate without its chain (the producer's `k = n`, `ch = []`); the last level
dropped; every witness zeroed; every level reduced mod `p`. At ∞ the generators are already ≡ 0 mod `t`, so `k = 1`:
there are no levels or witnesses, and the last two controls change nothing there (vacuous, as expected; rule 9's
non-vacuity applies to the finite rows). End to end, the four runs with the mod-p chain, the checks and the controls
take **16.9 s** on the nodal quartic and **12.7 s** on the cuspidal quartic. Before: more than 20 min on the nodal
quartic; more than 15 min on the cuspidal quartic (debt 44), and the library still times out at 240 s on the
cuspidal quartic today (§4).

**F3, D1's multipliers computed once** (`P7.lean`). `stepM` is `Risch.Diag.step` with `cr`/`cc` computed once per
row and column into arrays; everything else is copied unchanged. On the stop round's stacked matrix, `step` and
`stepM` ran side by side on the same states for 16 steps. Every step's output was equal (`aU`, `aA`, `aV`, `aVi`
compared with `==`: 16 of 16 `true`). Total: `step` **5,684 ms**, `stepM` **406 ms** (14×). The cause:
`matA (rowElim (toM U1) kr cr)` evaluates `cr r` (a polynomial division) for each of the `m` entries of row `r` of
`U` and each of its `n` entries of `A`, so `m(m + n)` divisions where `m` suffice (`m = 20`, `n = 4`: 480 against
20), and likewise for `cc` on `V`, `A` and `Vi`.

**F4, fast division** (`Bench.lean`, `P9.lean`). Over 200 divisions of a degree-33 polynomial with ~200-bit
coefficients by the degree-11 `p` (results compared: equal): CompPoly `/` **2,205 ms**, array long division
**51 ms** (43×); CompPoly `%` 2,107 ms; a multiplication of the same sizes 147 ms. CompPoly's
`divModByMonicAux.go` subtracts `C lc * (q * X.pow k)` by general multiplication at every step, and `X.pow k` is
itself repeated multiplication. Inside D1 (`stepMF` = `stepM` with array division for the multipliers, outputs
equal at every step): **406 → 195 ms** (2.1×). The project already has a partial fix, proved equal:
`CompPoly.CPolynomial.divR` and `divR_eq` (`Risch/Rational/FastDiv.lean`), which replace the multiplication by
`subScaledShift` but still accumulate the quotient as `e + C c * X ^ k`. Its speed was not measured here.

## 4. The certificate route on a spread of curves (the lead's request, 2026-12-15)

"Route" = `absIrrDecide`'s steps exactly as in the library (Steps 0–4, the library's `round2`, `trager`, `infElt`;
`P12.lean`'s `route`), with F1's mod-p chain in place of `withChain`, then the signed checkers on the accept
certificate: `checkMax` (finite), `checkMaxAt` (∞), `AC.checkAccept` (both plus the δ relations). Two negative
controls per curve: `checkAccept` with the finite chain removed, and with every δ shifted by 1. **On every curve
all three checks passed and both controls were rejected.** "Library" = the unchanged `absIrrDecide`, one process
per curve, 240 s limit (`cur/results.txt`). Times in ms.

| curve | n | deg Δ / deg p | δ | `k` fin/∞ | Steps 1–2 + Trager | accept re-runs | chains | **producer** | `checkMax` | `checkMaxAt` ∞ | **`checkAccept`** | library `absIrrDecide` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| cusp `y² = x³` | 2 | 3 / 1 | 0,1 | 2/2 | 18 | 51 | 4 | **73** | 1 | 1 | **2** | 73 |
| `y² = x²(x−1)²(x+1)(x+2)` (two nodes) | 2 | 6 / 4 | 0,1 | 2/1 | 32 | 52 | 5 | **89** | 2 | 1 | **3** | 102 |
| `y³ = x²(x−1)²(x−2)` (two singular points) | 3 | 10 / 3 | 0,2,2 | 3/3 | 115 | 71 | 42 | **228** | 6 | 4 | **45** | 389 |
| `y⁴ + y³ − x³ + x⁴` (ordinary triple point) | 4 | 12 / 6 | 0,1,1,1 | 3/1 | 2,008 | 520 | 590 | **3,118** | 111 | 45 | **121** | 23,701 |
| `y⁴ + xy³ + y² − x⁴` (tacnode) | 4 | 12 / 9 | 0,1,2,1 | 2/1 | 7,969 | 1,342 | 941 | **10,252** | 201 | 17 | **219** | 15,716 |
| cuspidal quartic `y⁴ + x³y + x⁴ + y² − x³` | 4 | 12 / 10 | 0,2,2,1 | 2/1 | 11,346 | 1,560 | 2,008 | **14,914** | 326 | 60 | **356** | > 240 s |
| nodal quartic (§10.9a) | 4 | 12 / 11 | 0,2,2,1 | 2/1 | 16,224 | 2,408 | 2,697 | **21,329** | 429 | 78 | **483** | > 20 min (C5b) |
| `(y² − x³)² − x⁷` (high multiplicity) | 4 | 21 / 2 | 0,1,1,1 | 2/4 | 1,298 | 174 | 200 | **1,672** | 18 | 16 | **68** | 2,593 |
| `y⁵ = x²(x−1)³` | 5 | 20 / 2 | 0,1,1,1,1 | 5/1 | 1,180 | 303 | 514 | **1,997** | 78 | 16 | **101** | 3,733 |
| `y⁶ = x³(x−1)²` | 6 | 25 / 2 | 0,1,1,1,2,1 | 3/6 | 2,827 | 602 | 1,728 | **5,157** | 142 | 126 | **232** | 10,553 |
| `n = 5` nodal (§10.9a.1) | 5 | 20 / 19 | — | — | finite Round 2 alone ≈ 10 min (§6); rest not run | | | **not finished** | | | | > 60 min (debt 44) |

How the cost scales:

- **The checker** grows with `n` and with the size of the certificate's entries, and stays small: at most 0.5 s on
  every curve that finished. It is about `checkMax` (finite) plus `checkMaxAt` at ∞ plus the δ relations; the
  remainder (up to 0.1 s on `y⁶`) is those relations and the second evaluation of the chain products in
  `checkAccept`. The chain keeps (c4′) at `(k − 1)·n²` products (`k ≤ 5` on these curves).
- **The producer** with F1 is dominated by the stacked diagonalizations, whose matrix is `(n² + n) × n` with entries
  of degree below `deg p`. So its cost follows `deg p` more than `n`: the four quartics with `deg p` = 6, 9, 10, 11
  take 3.1, 10.3, 14.9, 21.3 s, while `y⁶` (`deg p = 2`) takes 5.2 s. F3 and F4 apply directly to that part (§5).
- **Small `deg p` with large `n`** (cyclic covers, the high-multiplicity quartic) is already fast in the library;
  the library's exact chain hurts when `deg p` is large (the quartics with `deg p ≥ 9`: today the library is 1.5×
  to over 50× slower than the route (tacnode 1.5×, cuspidal quartic over 16×, nodal quartic over 50×); the triple
  point, 7.6×).
- **`n = 5` with `deg p = 19`** stays slow with F1 alone: its time is in Round 2's diagonalizations (about 10 min for
  the finite side; §6). F3 + F4 apply to exactly that part; F6(c) attacks the growth itself.

## 5. Proposed fixes, with size estimates

Sizes are new or changed Lean lines, proofs included, estimated from the code they touch. None touches a checker,
a signed statement or the certificate format. Every fix below changes files under `Risch/GC/`, owned by the
general-curves session: this note only proposes them.

| fix | kind | what changes | measured effect | est. size |
|---|---|---|---|---|
| **F1** chain on `Iʲ + pΛ` | algorithmic, producer | `ChainProd.lean`: `spanBasis` on `[products mod p ; p·I]`, witnesses as in §3. `ChainSpec.lean` (474 lines; `lev_span`, `stopP_of_H`, `checkChain_lev`, `withChain_checkChain`): each level lies in `span(products of j + 1 generators) + pΛ`; (H) then gives a last level divisible by `p` | nodal quartic: chain > 20 min → 4 s; cuspidal quartic > 15 min → 3.4 s | **150–300** |
| **F3** D1 multipliers once | `@[csimp]` (`step = stepM`) or a direct edit of `step` with its lemmas re-checked | `Diag.lean`: `cr`, `cc` as arrays; equality by `funext` and array extensionality | stacked D1 14× (5,684 → 406 ms), identical output | **40–100** |
| **F4** fast division | `@[csimp]` on `CPolynomial.div` and `CPolynomial.mod` (global: compiled callers compiled after the import) | an array long division proved equal to `divModByMonicAux` (`modR_eq_mod` and `divR_eq` already cover part of it), in a module imported before `Risch/GC/Defs.lean` | division 43×; D1 after F3 a further 2.1× | **150–300** |
| **F2** no chain in Steps 1–2 | producer | `absIrrDecide`/`hdim`: Steps 1–2 call a `round2` without `withChain` (their certificates are discarded); a lemma that the basis is the same (`withChain_fields`) | removes the Step-1 chain (2.4 s of the 4 s with F1) | **40–80** |
| **F5** stacked D1 once per round | producer refactor | `round`: one diagonalization shared by the stop test and the enlargement; rewrite lemmas for `R2EnlargeMain.lean` (22 uses), `R2Spec.lean`, `R2Stop.lean` | nodal quartic: −3 s of 19 s today | **30–80** |
| **F6** coefficient growth in Round 2 (`n = 5`) | algorithmic, producer | (a) remove the rational content of each new basis element (a unit scaling: same order); (c) inside D1, divide each row of `U`/`A` and each column of `V` (with the matching row of `Vi`) by its rational content after each step (unit scalings keep `diag_spec`'s invariants); (b) or keep the stacked elimination reduced mod `p` (only `Ψ mod p` is needed when stopping; the enlargement needs `V2` only mod `g2ᵢ`) | §6: (a) alone shrinks the basis (5,459 → 3 bits) but not D1's own growth (round 2: `diagT` 8,104 bits, `stopPR` 321 s); (c) and (b) not measured | (a) **40–100**; (c) **100–250**; (b) **400–900** |
| **F7** compiled run | tooling | a `lake exe` for class C runs | not measured: it needs C objects for all of Mathlib, not a light job; it cannot fix F1's growth | — |
| **F8** untrusted external producer + checked certificate | trust and provenance | an oracle (e.g. the PARI prototype, 28 s on `n = 5`) whose certificate `checkAccept` re-checks | — | not recommended (below) |

**On F8 (rule 9c).** `checkAccept` already re-checks `absIrrDecide`'s certificate, so soundness would survive an
external producer. Two things would not:

- **Completeness.** `absIrrDecide_complete` (pinned in `Test/Adr65Statements.lean`) is about the deterministic
  procedure. With an oracle it would need the ∀-choice form plus a verified fallback.
- **Provenance.** C5a's `goodRedC` cites "the acceptance certificate that C1's `absIrrDecide` returns" (ADR 0065
  §17.6, rule 9c: "computed by `absIrrDecide` and checked"). An external certificate would be a producer's
  choice that later stages depend on.

F1 + F3 bring the quartics to seconds without either change.

**Recommendation.** F1 and F3 first (**190–400 lines**), then F2, F4, F5 as convenient. Projected from the
measurements (not measured end to end): with F1 + F3 the nodal quartic takes about 3–4 s interpreted, since the
stacked diagonalizations (17.5 s) shrink about 14× and the chain to well under a second; adding F4 gives about 2 s.
For the `n = 5` curve: F1 + F3 + F4 + F5 should bring it from over an hour to minutes (about 29× on its 10 min of
stacked diagonalizations, a projection), and F6(c) is the candidate for seconds; neither was measured end to end.

**Effects on tests.** F1 changes the chain part (`k`, `ch`, `chW`) of every finite certificate that `absIrrDecide`
returns, so the certificates C5a reduces mod `ℓ` change too (`Test/Adr65C5a.lean` pins which primes are good:
`!good 2 Ccusp`, `!good 7 Cbad7`, …). The new levels have small coefficients (25 bits against thousands), so bad
primes from the chain should only disappear, but this was not measured. Any changed expectation is recorded in the
ADR (rule 14). `Test/Adr65ChainSpec.lean` pins `(MC0.withChain 2).k == 2` and its stopping behaviour; it would need
re-checking. F3, F4 and F5 are proved equal or are refactors: no output changes.

## 6. Open measurements, and F6(a) on the `n = 5` curve

`P13.lean` (one process, alone in the light slice except for the end of another run): round 1 of the finite Round 2
on `Y⁵ + x⁴Y + 2x⁵ + (Y² − x²)(3 + Y) − 4x³`, then Round 2 resumed from the new basis with each element's rational
content removed.

| stage | time | largest coefficient |
|---|---|---|
| round 1: `diagT` | 653 ms | 2,339 bits (input 8 bits) |
| round 1: `Cw` | 3,823 ms | 4,655 bits |
| round 1: `stopPR` (30×5 stacked D1, returns `none`) | 147,132 ms | — |
| round 1: `stackDiag` (the same D1 again) | 143,229 ms | `V2`: 5,506 bits |
| new basis `B′` | 0 ms | 5,459 bits, all of it the rational content of one element (the other four: 2 bits) |
| `B′` with contents removed | — | 3 bits |
| round 2 (stops): `diagT` | 1,095 ms | 8,104 bits |
| round 2: `Cw` | 5,225 ms | 15,743 bits |
| round 2: `stopPR` | 321,004 ms | `Ψ`, `R`: 10,443 bits |
| round 2 total | 327,486 ms | |

F6(a) removes the growth that passes between rounds, but D1 regrows it within the round from 3-bit input. F6(c)
(content normalization inside D1) or (b) is what would remove it; neither was measured. The ∞ run, the accept
re-runs and the chain were not run on this curve.

Not measured:

- F4's `divR` route (already proved equal), against array division;
- any compiled timing (F7);
- F1 + F3 + F4 end to end in one implementation (§5's projections combine separately measured ratios).
