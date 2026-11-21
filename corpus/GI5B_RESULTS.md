# ADR 0043 (GI5b): root terms from Rubi's answers, measured through `routeExpr6`

The lead's task (2026-11-21): an untrusted producer of GI5b's root terms on top of ADR 0045's stage P,
measured through Lean. Producer: `scripts/gc/prod5b.py` with `rt_front.py`, `rt_roots.py` and
`P5bHelpers.lean` (README there). Per-entry results: `corpus/gi5b_results.json`.

**Summary.** The entries are the 275 that R1's stage P run produced but that the GC runs refused for lack
of log terms (196 with irrational residues: GI5b; 79 with rational residues: GI5a;
`corpus/GC_ROUTE_RESULTS.md`). With both producers, `routeExpr6` answers **232: 198 `integral` (all
Rubi elementary) and 34 `notElementary` (all Rubi special); 0 disagreements with Rubi**. Every one of
the 198 Rubi-elementary entries is answered. **112 are new against `main`**: 77 GI5b `integral`, 32 GI5b
`notElementary`, 3 GI5a `integral`. The other 43 are all Rubi special:
- 22 come back as the report (`logPartUnproved`): the root terms pass `checkRoot`, but Rubi's
  special part (EllipticPi, third kind) keeps residues, so the remainder isn't residue-free;
- 13 have no log term in Rubi's answer;
- 8 are refused by the front end (nested constant radicals in Rubi's log terms).

Among the previous scratch run's 118 complete entries (Python level, `~/scratch/gi5b-producer/REPORT.md`):
- 77 are among these 275, and all 77 are now `integral` through Lean;
- 36 are on 10 curves where stage P finds no rational place (e.g. `w⁴ = 3x² − 1`), the "higher-degree
  base place" follow-up;
- 5 have several radicands, which `toXY` doesn't take.

## Update (2026-11-21): the 36 on curves with no rational place, through ADR 0032 amendment B

ADR 0032 amendment B (branch `adr32b-build`) lets `checkCurveG` take an Eisenstein witness in place
of a rational place, and stage P emits one. The 36 entries above that stage P could not certify
(10 curves with no rational place) were run through the amended library (L-2 of the amendment's
review): `prod5b.py --reach <the 36> --jobs 6 --secs 2400 --mem-gb 8` (work directory
`~/scratch/adr32b/reach/`). Per-entry results: `corpus/gi5b_amendB36_results.json`.
- **36 of 36 produced; all 36 `integral` through `routeExpr6`** (20 `integral/0/2`, 8
  `integral/1/1`, 4 `integral/1/3`, 2 `integral/0/4`, 2 `integral/0/1`); **0 disagreements with
  Rubi** (all elementary). None is answered on `main` before the amendment. Two pairs are duplicate
  integrands in Rubi's suite (1.1.2.4:1674/1696, 1706/1729): 34 distinct integrands.
- Producer 1,200 s wall (median 9.3 s per entry, max 892 s); Lean 6 batch files, at most 118 s and
  5,114 MB.
- **Producer fixes this needed** (`rt_roots.py`, `prod5b.py`): a PARI/GP stack-size warning is no
  longer a refusal (`gp_errors`); `parisizemax` is sized below the address-space cap gp inherits
  (`gp_args`); gp runs single-threaded (`nbthreads=1`: 32 threads' stacks exceeded the cap); gp's
  timeout follows the producer's per-entry limit (`--secs`); `--mem-gb` sets the worker cap. Each
  has a control in `prod5b.py --selftest`. Single-threaded gp is slower on the hardest entries
  (1.1.2.3:497: 752 s alone).

## Method
1. Rubi's log terms (log, atan, atanh, acot, acoth, asin, asinh) become pairs `(κ, u)`. Averaging
   over `Gal(K0~/ℚ)` gives `R = minpoly κ` and `u` over `ℚ(κ)`, or its norm from `K0` with `e = [K0:ℚ]`.
   PARI/GP computes `u⁻¹ mod R` and the remainder `g₁`; terms whose trace is 0 are skipped.
2. The front end's curve is mapped onto stage P's curve by `y = ±r(x)·wᵏ`. The sign is fixed by
   requiring stage P's integrand exactly.
3. Coordinates go in stage P's integral basis. A linear `R` becomes a GI5a log term.
4. `prodP.produce` is run twice on one support: once for the integrand (GI5a's base certificate) and
   once for `g₁` (its Hermite and `L(D∞)` witnesses).
5. In Lean, `run6b` assembles the `GCert5b` as ADR 0043's `mk5b` does, and `routeExpr6` answers.
   No entry needed a fibre beyond `T`'s and the integrand's. 71 of the `integral` answers have a
   nonzero remainder, which ADR 0032's linear system integrates.

## Commands
```
~/venvs/risch/bin/python -I scripts/gc/prod5b.py --selftest            # rc 0 (below)
nice -n 19 ~/venvs/risch/bin/python -I scripts/gc/prod5b.py --reach ~/scratch/prodP/gi5b/ids275.json \
    --out ~/scratch/prodP/gi5b/reach275.json --jobs 10                 # EXIT 0
    Counter({'produced': 254, 'refused': 21}); times: producer 38 s; Lean 355 s
~/venvs/risch/bin/python -I scripts/gc/prodP.py --selftest             # still passes after the produce() hook
```
Lean: `lake env lean` at nice 19 under `scripts/proclimit.py`: 43 batch files, at most 80 s and
5,113 MB each. No gate lock (a correctness run).

The first run (`reach275_run1.json`) had 11 Rubi-elementary refusals: "no map y → ζ r wᵏ" on
`(1 − x³)^{2/3}`. The cause was a bug in the producer's `nth_root`, which didn't cancel before
factoring. It is fixed, and the run above is the clean re-run.

## Results (`corpus/gi5b_results.json`)

| residues | Rubi | routeExpr6 | entries |
|---|---|---|---|
| irrational | elementary | `integral` (GI5b) | 121 |
| irrational | special | `notElementary` (GI5b) | 32 |
| irrational | special | report (`logPartUnproved`) | 22 |
| irrational | special | producer refused | 21 |
| rational | elementary | `integral` (GI5a) | 77 |
| rational | special | `notElementary` (GI5a) | 2 |
| total | | | 275 |

## Self-test (`prod5b.py --selftest`)
- 6 honest cases: GI5b with GI5a log terms (889), root terms only (1.1.3.4:900, via `y = w²`), GI5b
  `notElementary` (1.3.2:184), GI5a alone `integral` and `notElementary` (1.1.3.2:1331, 1.3.2:182),
  mixed (1.2.2.4:336).
- 12 forgeries, each refused by the intended check:
  - a root term dropped;
  - `e` doubled;
  - `2u'`;
  - `R(2z)` with a valid Bézout pair;
  - `e = 0`;
  - `u = u' = 0`;
  - a forged remainder Hermite part;
  - a GI5a coefficient doubled;
  - `notElementary` without its root term;
  - `notElementary` with `e` doubled;
  - a GI5a coefficient negated;
  - the mixed case's log term dropped.
- 1 invariance check: `rw2` is read only on a refusal, so swapping it leaves the answer unchanged.

Output: `selftest passed: 6 honest cases, 13 controls as expected` (Lean rc 0, 65 s, 5,005 MB).
