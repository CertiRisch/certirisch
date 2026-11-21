# ADR 0045 (R1): `routeExpr6`'s reach on Rubi's algebraic suite, measured through Lean

Stage P of ADR 0045's build (the lead's answer 3, 2026-11-20). The producer is
`scripts/gc/prodP.py`, with its Lean helper `scripts/gc/PHelpers.lean` and ADR 0033's
`scripts/gc/zcert.py`; the entries are `corpus/gc_route_entries.json` (the reach triage's
genus ≥ 1 rows, `~/scratch/scope-gc-answers/reach/`); the per-entry results are
`corpus/gc_route_results.json`. Everything below the line is the stage P run's record
(`~/scratch/adr45/stageP/REACH_P.md`, made in scratch before the files moved here; its paths are
the scratch paths of that run).

**Summary.** Of 1,654 genus ≥ 1 entries, 914 reach `routeExpr6`'s route (`toXY` gives route
`g0`), and `routeExpr5` with empty producers gives the `rootOverLog` report on all 914. The
producer certifies 690. `routeExpr6` answers **415: 91 `integral` (all Rubi-elementary) and 324
`notElementary` (all Rubi-special), 0 disagreements**. 4 of them (1.1.3.2:3077, 3078;
1.3.2:1598, 1599) have no producer on `main`; the other 411 are answered by other routes on
`main`, and GC-S2 keeps those answers.

**Known limit (the lead's T8 ruling, 2026-11-21: a scope limit of `checkCurveG`, not of R1).**
223 entries on 96 curves are refused because the curve has no rational place that the producer
could find, and ADR 0032's `checkCurveG` requires one (the exact-constant-field condition, ADR 0029
D-S11/D-S12). Of the 96 curves, 38 have no real point (so certainly no rational place). The 223
are 151 residue-free Rubi-special entries (`notElementary` candidates), 71 with irrational
residues, and 1 residue-free elementary entry (1.1.3.2:1236).

**Named follow-up: ADRs 0029/0032 amendment "higher-degree base place".** Allow `checkCurveG`'s
base place to have degree > 1 (the constant field still exactly `ℚ`), so these 96 curves pass. It
would reach up to 223 entries (151 `notElementary` candidates).

**Re-measure later (the lead, 2026-11-21).** 275 produced entries are refused by the GC runs for
lack of log terms or root terms: 196 by GI5b (irrational residues) and 79 by GI5a (rational
residues). Re-measure them when the other session's GI5b root-term producer lands. Also: 1
timeout (1.2.1.2:1153, `w⁶ = x² + 1`, `maxcert.py`'s `k` search).

**Update (2026-11-21): ADR 0032 amendment B, re-measured through the amended library (L-2).** The
follow-up above was built as ADR 0032 amendment B: `checkCurveG` accepts an Eisenstein witness in
place of a rational place, and `prodP.py` emits one when it finds no rational place (branch
`adr32b-build`). The full run was repeated on the build (`prodP.py --reach --jobs 6`, Lean with the
amended library; work directory `~/scratch/adr32b/reach/`); `corpus/gc_route_results.json` is now
that run's table (same columns).
- **Conservativity:** on the 690 entries produced before, **0 answers changed** (324
  `notElementary`, 91 `integral`, 275 reports).
- **The 223 with no rational place:** all produced now. **151 `notElementary`** (all
  Rubi-special), **1 `integral`** (1.1.3.2:1236, Rubi-elementary), and 71 reports (residues need
  root terms). The 152 answers are all answered on `main` already (Hyp, ADR 0011: 110; Sup, ADR
  0019: 42) and agree with them: a cross-check between routes.
- **Disagreements with Rubi: 0** (567 agree; 347 have no verdict).
- The timeout (1.2.1.2:1153) is unchanged. Producer median 0.26 s per entry (max 300 s, the
  timeout); producer 348 s and Lean 606 s wall; Lean batch files at most 92 s and 5,070 MB.
- The tables below are the earlier run's, kept as its record.

---

## What was built

- `prodP.py` (1,277 Python lines, T8's limit 1,500): the untrusted producer for `wⁿ = T(x)`.
  From an ADR 0008 expression (the corpus's sympy text through `make_expcorpus.sugar_tree`, as the
  route runners do) it computes `toXY`'s problem (n, a = P/Q; checked against Lean's own `toXY`
  printout before producing), `T = P·Q^{n−1}`, and emits Lean data:
  - `GCStored`: GI1's form `num/den` of the integrand (the sugar tree evaluated in
    `ℚ(x)[w]/(wⁿ − T)` with `y = w/Q`), Eisenstein's witness (π = product of the simple factors of
    T, Bézout pairs by `gcdex`);
  - `GCert`: G1's basis and maximality certificate (`maxcert.py`, with `prod.py`'s
    `bezout_pair` fix applied to the Smith pairs), the local basis and certificate at infinity
    (`prod.py`'s `local_basis`/`local_cert`), G1's irreducibility certificate (Rabin, rational
    coefficients reduced mod q as `redQ` does);
  - the support, computed: fibres over every prime factor of T and of the integrand's
    denominator, and the fibre of `C.atInf` over `t`. Places over π of multiplicity k:
    `g = gcd(n, k)` residual factors of `Z^g − U(α)` over `ℚ(α)` (sympy's algebraic-field
    factorization), ramification `e = n/g`, residue field `ℚ(θ)` with θ a primitive element of
    `ℚ(α)[Z]/φ` (linear algebra), `x = α + c·t^e` with `c` chosen so that the leading coefficient
    lies in `ℚ(θ)`, the `y`-expansion by the n-th root recurrence, `M = N + (n−1)k'`, `z0`, `dinv`
    in closed form; uniformizer `w^b π^a`, residue generator `w^e/π^{k'} + c·x`, separating
    elements `φᵢ(w^e/π^{k'})`; irreducibility of π and μ by Rabin, or ADR 0033's `ZCert`
    (`~/scratch/adr33/py/zcert.py`, read-only) when no prime keeps them irreducible (e.g. `x⁴ + 1`);
    a listed degree-1 place (A), searched among the places and, if none, over `x = p/q` (height
    ≤ 100) with `T(x)` a rational n-th power;
  - the cover witness (`−f/lc + (y/(n·lc))·f_y = T/lc`), the derivative matrix (exact derivative
    of each basis element, expressed in the basis), Trager's Hermite reduction on G1's basis, and
    `D∞` and the `L(D∞)` certificate (`rr.py`'s Hess producer at the places over infinity, built
    from the same expansions).
- `PHelpers.lean` (243 lines, untrusted Lean producers, copied into every generated file):
  ADR 0035/0043/0045's test producers (`qProd5`, `qFin`, `solveLin5`, `mkRW`, `finishG`, `only5`,
  `kind6`, …, copied from `~/scratch/adr45/Tests.lean`), and new: `invQ`/`fillL` (the left
  inverses of the `L(D∞)` certificate, by inverting the checker's own band matrices `psiFin`,
  `psiInf` for the `D∞` the run computes), `mkNil` (`Gᵏ = D₁·Q`), `finishP`, `run6` (the routed
  answer: `routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cert))` on the desugared expression,
  with a diagnosis line when the answer is the report), `run6f` (negative controls), `run5`
  (`routeExpr5`'s answer where the producer refused), `probe` (pass 1).
- `tables.py` (bookkeeping), `mkreport.sh` (this file).

## Commands run (in `~/scratch/adr45/stageP/`)

```
~/venvs/risch/bin/python -I prodP.py --selftest > selftest.out        # exit 0 (below)
~/venvs/risch/bin/python -I p1.py                                      # pass 1: toXY on all 1,654 genus>=1 rows
    pass1 chunk 0..4: rc 0, 3-8 s each, ~4.1 GB
    Counter({'g0': 914, 'none': 734, 'no sugar': 6})                   # 6 = 1.2.1.2:1111-1116 (I in the integrand)
/usr/bin/time -v nice -n 19 ~/venvs/risch/bin/python -I p4.py > reach_run2.log   # the reach run (reach() in prodP.py)
~/venvs/risch/bin/python -I tables.py reach/reach.json --rows          # the tables below
~/venvs/risch/bin/python -I prodP.py --entry 1.1.3.2:3077 -o E3077.lean; lake env lean E3077.lean
    e1_1_3_2_3077	gc gi5a integral/0
~/venvs/risch/bin/python -I prodP.py --expr "x**2/(1 - x**3)**(1/3)" -o Edd.lean; lake env lean Edd.lean
    e0	gc gi5a integral/0
```
Every Lean run: `nice -n 19 lake env lean FILE` from the worktree, under `scripts/proclimit.py`
(time limit 600 s per batch file, session RSS limit 6,144 MB). The producer: 12 worker processes,
`nice -n 19`, 300 s and a 4 GB address-space limit per entry. No gate lock was taken (a
correctness run).

**The 4 hand-made cases, reproduced automatically** (`T4.lean`, and again in the self-test and in
the reach run): Rubi 1.1.3.2:3077, 3078, 1.3.2:1598, 1599 all `gc gi5a integral/0` through
`routeExpr6` with the empty `pr0`, `pr20`, `prF0`. The producer's data differ from the hand-made
ones in inessential ways (e.g. over `x − 1` on 1598's curve the residue field is `ℚ(√8)`, not
`ℚ(√2)`; the Hermite part of 3077 is `−(3/8)·b₁/x³` plus a later step, not the hand-written
`−3(x² + 1)/(8x³)·b₁`); the checks accept both.

## Totals (final run, `reach_run2.log`)

- Candidates: **914** genus ≥ 1 rows whose expression `toXY` sends to route `g0` (Lean's pass 1).
- `routeExpr5` with empty producers: the `rootOverLog` report on **all 914** (so `routeExpr6`
  acts on each).
- Producer: **690 produced**, **223 refused** (no degree-1 place found), **1 timeout**
  (1.2.1.2:1153, `w⁶ = x² + 1`: `maxcert.py`'s `certificate()` spends > 300 s in its search for
  `k` with `I^k ⊆ pO`, a loop over `nᵏ` products).
- `routeExpr6`: **91 `integral`** (all Rubi elementary) and **324 `notElementary`** (all Rubi
  special): **415 answers, 0 disagreements with Rubi's kind**. Every answer is GI5a's pass-through
  of ADR 0032's run (`gc gi5a …/0`); no GI5b answer (no root terms are produced by stage P).
  - Of these, 411 are entries answered on `main` by other routes (re-derived here through the GC
    route with empty lower producers) and **4 are not answered on `main`**: exactly 1.1.3.2:3077,
    3078, 1.3.2:1598, 1599, as ADR 0045 §9 says.
- The other 499 give `routeExpr5`'s report back: 275 produced but refused by the GC runs (196
  irrational residues: GI5b `logPartUnproved`; 79 rational residues: GI5a `logPartUnproved`),
  every one with `checkSrcGC`, `checkDegGC` and `checkCurveG` passing; and the 224 not produced.
- All 690 produced curves passed `checkCurveG` (places, fibres, maximality, cover, a rational place)
  and Eisenstein's check; no candidate lacked a simple root of T (T3 not triggered).
- Timings: producer median 0.38 s per entry, max 300 s (the timeout), 959 s CPU in all (333 s
  wall with 12 workers); Lean 73 batch files (69 of 10 produced entries, 4 of `routeExpr5`-only
  entries), max 83 s per file, 1,678 s in all (475 s wall with 4 in parallel); peak session RSS
  (lake + lean) 5,072 MB, under the 6,144 MB cap. The self-test file: 43 s, 4,963 MB (final run).

## Refusals, and a possible T8 for the lead

- **No degree-1 place (223 entries, 96 curves).** ADR 0032's `checkCurveG` needs a listed place of
  residue degree 1 (the exact constant field, ADR 0029 D-S11/D-S12). On these curves none of the
  listed places is rational and no `x = p/q` of height ≤ 100 has `T(x)` a rational n-th power; 38
  of the entries are on curves with no real point (even n, `T < 0` on ℝ), so they provably have no
  rational place, and most of the rest look like everywhere-locally-insoluble twists (e.g.
  `w⁴ = 3x² − 1`, `w² = (3 − 2x²)(x² + 1)`). The place witnesses themselves are not the obstacle;
  ADR 0032's constant-field condition is. Whether this counts as T8 ("cannot certify a measured
  curve's places with ADR 0029's checks") is the lead's call; I did not stop on it, since every
  place the producer emitted was certified, but I report it here as the largest gap (by the
  triage: 151 residue-free and Rubi special, which would otherwise be `notElementary`
  candidates; 71 with irrational residues; 1 residue-free and Rubi elementary, 1.1.3.2:1236
  `x⁷√(5 + 3x⁴)`).
- **Timeout (1):** 1.2.1.2:1153 (n = 6), in `maxcert.py` (on `main`, not changed).

## What the first full run found, and was fixed (`reach_run1.log`, `reach/reach_run1.json`)

- 2 residue-free polynomial-times-radical integrands (1.1.3.2:838 `x⁸(1 − x³)^{6/5}`,
  1.3.2:1158) were refused (`residueCheckFailed`): the expansions at infinity were too short for
  the remainder's pole (`D∞` = 63, 51). The producer now lengthens them by `3·max D∞`; both are
  `integral` in the final run.
- 2 entries (1.3.2:1154, 1160) failed `maxcert.py`'s mirror check (a dropped Smith pair: the known
  non-monic-gcd issue, fixed in `prod.py`'s `bezout_pair` but not in `maxcert.certificate`); the
  producer now applies `bezout_pair`; both then stop at "no degree-1 place".
- The final run's answers are otherwise those of the first: 413 → 415 answers, 0 disagreements in
  both.
- The self-test's first version had a vacuous control (2h with h = 0 on `dd`); the self-test
  reported it as not refused, and it was replaced by a forged remainder 2r.

## Self-test (rules 9, 9b)

8 honest cases (the 4 hand cases; P8 `(1 + x⁴)^{−1/3}` notElementary, the Picard curve through a
`ZCert`; `x²/(1 − x³)^{1/3}` integral with `D∞ = (2, 2)`, through `L(D∞)` and the linear system;
`1/√(x³ + 1)` notElementary; a rational-residue control that must give the report) and 19 negative
controls, each beside its honest twin, each required to give `base rootOverLog` **and** to be
refused by the intended check (the diagnosis line names it): wrong stored numerator, den, another
entry's stored part (`checkSrcGC`); Eisenstein forgeries, including the adversarial M11/M14 shapes
(`checkDegGC`); forged Hermite part, remainder, a non-squarefree remainder claimed, a forged
derivative matrix (`hermiteRejected`); a dropped bad fibre with the cover adjusted, a dropped place
at infinity, an expansion coefficient off, a forged separating element, the rational place pointed
at a degree-2 place (`notCurve`); `L(D∞)` with a basis element dropped (`boundRejected`); a forged
inconsistency vector on an integrable input and a forged zero solution on a non-integrable one
(`linRejected`); another entry's certificate (`sourceMismatch`).

### `--selftest` (`selftest.out`, verbatim)

```
honest r3077: gc gi5a integral/0
honest r3078: gc gi5a integral/0
honest r1598: gc gi5a integral/0
honest r1599: gc gi5a integral/0
honest p8: gc gi5a notElementary/0
honest dd: gc gi5a integral/0
honest ell: gc gi5a notElementary/0
honest ex1: base rootOverLog  [src true deg true curve true run gi5a unproved [[0], [0], [3, -3]] [0]]
negative control 0 (stored numerator 2w (3077)): base rootOverLog | src false deg true curve true run gi5a base Risch.GCInt.GRefuse.sourceMismatch -> refused as expected
negative control 1 (stored den x^4 (3077)): base rootOverLog | src false deg true curve true run gi5a base Risch.GCInt.GRefuse.sourceMismatch -> refused as expected
negative control 2 (3078's stored part on 3077): base rootOverLog | src false deg true curve true run gi5a base Risch.GCInt.GRefuse.sourceMismatch -> refused as expected
negative control 3 (Eisenstein: U off (3077)): base rootOverLog | src true deg false curve true run gi5a integral/0 -> refused as expected
negative control 4 (Eisenstein: pi = (x^2-1)^2, coprime pair valid, not squarefree (1598; 9b)): base rootOverLog | src true deg false curve true run gi5a integral/0 -> refused as expected
negative control 5 (Eisenstein: pi = x + 5, U = 1, both Bezout pairs valid (9b)): base rootOverLog | src true deg false curve true run gi5a integral/0 -> refused as expected
negative control 6 (forged Hermite part 2h (3077)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.hermiteRejected -> refused as expected
negative control 7 (forged remainder 2r (dd: h = 0, r nonzero)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.hermiteRejected -> refused as expected
negative control 8 (remainder with a non-squarefree denominator claimed (9b: g itself as r, h = 0)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.hermiteRejected -> refused as expected
negative control 9 (forged derivative matrix M11 + 1 (3077)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.hermiteRejected -> refused as expected
negative control 10 (a bad fibre dropped, cover adjusted (3077; 9b)): base rootOverLog | src true deg true curve false run gi5a base Risch.GCInt.GRefuse.notCurve -> refused as expected
negative control 11 (a place over infinity dropped (3077)): base rootOverLog | src true deg true curve false run gi5a base Risch.GCInt.GRefuse.notCurve -> refused as expected
negative control 12 (a place's y-expansion coefficient off (1598)): base rootOverLog | src true deg true curve false run gi5a base Risch.GCInt.GRefuse.notCurve -> refused as expected
negative control 13 (a forged separating element at infinity (3077)): base rootOverLog | src true deg true curve false run gi5a base Risch.GCInt.GRefuse.notCurve -> refused as expected
negative control 14 (the rational place pointed at a degree-2 place (3077)): base rootOverLog | src true deg true curve false run gi5a base Risch.GCInt.GRefuse.notCurve -> refused as expected
negative control 15 (L(D_inf) with d_0 lowered (dd: a basis element dropped; 9b)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.boundRejected -> refused as expected
negative control 16 (a forged inconsistency vector on an integrable input (dd)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.linRejected -> refused as expected
negative control 17 (a forged zero solution on a non-integrable input (p8; 9b: claim integral)): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.linRejected -> refused as expected
negative control 18 (3078's certificate on 3077's input): base rootOverLog | src true deg true curve true run gi5a base Risch.GCInt.GRefuse.sourceMismatch -> refused as expected
Lean: rc 0, 43 s, peak 4963 MB; 0 error lines
selftest passed: 8 honest cases as expected, 19 negative controls refused by the intended check
```

### The reach run (`reach_run2.log`, summary lines verbatim)

```
pass 1: 1654 rows, 914 with toXY route g0
times: pass 1 cached or 0 s; producer 333 s; Lean 475 s
Counter({'produced': 690, 'refused': 223, 'timeout': 1})
Counter({'base rootOverLog': 499, 'gc gi5a notElementary/0': 324, 'gc gi5a integral/0': 91})
Counter({'-': 499, 'yes': 415})
EXIT 0
```

## Tables (`tables.py reach/reach.json`, verbatim)

Producer outcome (all toXY-g0 candidates)

| producer | entries |
|---|---|
| produced | 690 |
| refused: no rational place | 223 |
| timeout | 1 |
| total | 914 |

routeExpr6's answer vs Rubi

| routeExpr6 | Rubi | agrees with Rubi | entries |
|---|---|---|---|
| gc gi5a notElementary/0 | special | yes | 324 |
| base rootOverLog | special | - | 261 |
| base rootOverLog | elementary | - | 238 |
| gc gi5a integral/0 | elementary | yes | 91 |
| total |  |  | 914 |

routeExpr5 with empty producers

| routeExpr5 (empty producers) | entries |
|---|---|
| rootOverLog | 914 |
| total | 914 |

Produced but routeExpr6 gave the report back: the GC run's refusal

| GC run's refusal | residues (triage) | entries |
|---|---|---|
| unproved (GI5b: irrational residues) | irrational residues | 196 |
| gi5a unproved (rational residues) | rational residues | 79 |
| total |  | 275 |

Full cross

| class | answered on main | residues (triage) | Rubi | routeExpr6 | entries |
|---|---|---|---|---|---|
| hyperelliptic | True | residue-free | special | gc gi5a notElementary/0 | 301 |
| hyperelliptic | True | residue-free | special | base rootOverLog | 109 |
| superelliptic | False | irrational residues | elementary | base rootOverLog | 91 |
| hyperelliptic | True | rational residues | elementary | base rootOverLog | 74 |
| hyperelliptic | True | residue-free | elementary | gc gi5a integral/0 | 72 |
| hyperelliptic | False | irrational residues | special | base rootOverLog | 58 |
| hyperelliptic | True | irrational residues | elementary | base rootOverLog | 45 |
| superelliptic | True | residue-free | special | base rootOverLog | 42 |
| superelliptic | False | irrational residues | special | base rootOverLog | 42 |
| hyperelliptic | False | irrational residues | elementary | base rootOverLog | 24 |
| superelliptic | True | residue-free | special | gc gi5a notElementary/0 | 23 |
| superelliptic | True | residue-free | elementary | gc gi5a integral/0 | 15 |
| hyperelliptic | True | irrational residues | special | base rootOverLog | 8 |
| hyperelliptic | False | rational residues | elementary | base rootOverLog | 3 |
| superelliptic | False | residue-free | elementary | gc gi5a integral/0 | 2 |
| hyperelliptic | True | rational residues | special | base rootOverLog | 2 |
| hyperelliptic | False | residue-free | elementary | gc gi5a integral/0 | 2 |
| hyperelliptic | True | residue-free | elementary | base rootOverLog | 1 |
| total |  |  |  |  | 914 |

No rational place: 223 entries; 38 of them on curves with no real point (even n, T < 0 on R), so provably no rational place.
Curves without a found rational place (n, T's radicand): 96

Disagreements with Rubi: 0

Producer seconds per entry: median 0.38, max 300.0, total 959; worker peak RSS max 57 MB
Lean batches: 73; seconds max 83, total 1678; session peak RSS max 5072 MB

| id | class | n | Rubi | residues (triage) | producer | routeExpr5 | routeExpr6 | agrees |
|---|---|---|---|---|---|---|---|---|
| 1.1.2.2:938 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.2.2:1179 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1180 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1181 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1182 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1183 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1184 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1185 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1187 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1188 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1189 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1190 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1191 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1192 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1193 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1196 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1197 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1198 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1199 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1200 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1201 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1202 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1204 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1205 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1206 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1207 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1208 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1209 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1210 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1213 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1214 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1215 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1216 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1217 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1218 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1219 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1221 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1222 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1223 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1224 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1225 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1226 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1227 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1230 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1231 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1232 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1233 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1234 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1235 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1236 | superelliptic | 4 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.2.2:1238 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1239 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1240 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1241 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1242 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1243 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.2:1244 | superelliptic | 4 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.3:241 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:244 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:247 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:248 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:271 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:275 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.3:496 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.3:497 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.3:514 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.3:515 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.3:528 | superelliptic | 4 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1592 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1593 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1594 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1595 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1596 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1597 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1599 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1600 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1601 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1602 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1603 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1606 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1607 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1608 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1609 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1610 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1611 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1612 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1614 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1615 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1616 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1617 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1618 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.2.4:1633 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1634 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1635 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1636 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1637 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1638 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1640 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1641 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1642 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1643 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1644 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1651 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1652 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1653 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1654 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1655 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1656 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1658 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1659 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1660 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1661 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1662 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1673 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1674 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1687 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1688 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1689 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1690 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1691 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1692 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1694 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1695 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1696 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1697 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1698 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1699 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1706 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1707 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1720 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1721 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1722 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1723 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1724 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1725 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1727 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1728 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1729 | superelliptic | 4 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1730 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1731 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.2.4:1732 | superelliptic | 4 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.3.2:698 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:699 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:700 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:701 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:702 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:703 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:704 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:705 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:707 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:708 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:709 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:710 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:711 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:713 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:714 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:715 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:716 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:717 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:720 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:721 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:722 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:723 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:724 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:725 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:726 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:727 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:729 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:730 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:731 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:732 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:733 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:735 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:736 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:737 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:738 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:739 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:742 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:743 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:744 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:745 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:746 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:747 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:748 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:749 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:751 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:752 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:753 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:754 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:755 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:757 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:758 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:759 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:760 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:761 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:764 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:765 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:766 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:767 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:768 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:769 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:770 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:771 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:773 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:774 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:775 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:776 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:777 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:779 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:780 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:781 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:782 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:783 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:838 | superelliptic | 5 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:889 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:899 | superelliptic | 4 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1232 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1233 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1236 | hyperelliptic | 2 | elementary | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.3.2:1237 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1238 | hyperelliptic | 2 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.1.3.2:1239 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1240 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1241 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1328 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1329 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1330 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1331 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1332 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1334 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1335 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1336 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1337 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1338 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1340 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1341 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1342 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1343 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1344 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1346 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1347 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1348 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1349 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1350 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1353 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1354 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1355 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1356 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1357 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1359 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1360 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1361 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1362 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1363 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1365 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1366 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1367 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1368 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1369 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1370 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1372 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1373 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1374 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1375 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1376 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1377 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1380 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1383 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1384 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1385 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1386 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1387 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1389 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1390 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1391 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1392 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1393 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1395 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1396 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1397 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1398 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1399 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1401 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1402 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1403 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1404 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1405 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1408 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1409 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1410 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1411 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1412 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1414 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1415 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1416 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1417 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1418 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1420 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1421 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1422 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1423 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1424 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1425 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1427 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1428 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1429 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1430 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1431 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1432 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1435 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1438 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1439 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1440 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1441 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1442 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1443 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1444 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1445 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1447 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1448 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1449 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1450 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1451 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1452 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1455 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1456 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:1459 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:1461 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1462 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1463 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1465 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1466 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1467 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1470 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:1482 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1485 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:1486 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2085 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2087 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2094 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2095 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2096 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2097 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2098 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2099 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2100 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2102 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2103 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2104 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2105 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2106 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2107 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2109 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2110 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2111 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2113 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2114 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2115 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2117 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2118 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2119 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2121 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2122 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2123 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2126 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2127 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2128 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2129 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2130 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2131 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2132 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2134 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2135 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2136 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2137 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2138 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2140 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2141 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2142 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2143 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2145 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2146 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2147 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2148 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2150 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2151 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2152 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2153 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2155 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2156 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2157 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2327 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2328 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2329 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2330 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2333 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2340 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2341 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2342 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2343 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2344 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2345 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2346 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2347 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2348 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:2349 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2351 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2352 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2353 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2354 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2355 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2356 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2358 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2359 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2360 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2361 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2362 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2363 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2364 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2365 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2366 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2367 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.1.3.2:2425 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.2:2426 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:2481 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.1.3.2:3077 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.2:3078 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.3:255 | superelliptic | 4 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:423 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:875 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:876 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:877 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:878 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:879 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:880 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:881 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:883 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:884 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:885 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:886 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:887 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:888 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:890 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:891 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:892 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:893 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:894 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:897 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:898 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:899 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:900 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:901 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:902 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:904 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:905 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:906 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:907 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:909 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:910 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:911 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:912 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.4:1496 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.1.3.8:550 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.1.3.8:1229 | superelliptic | 4 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1103 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:1104 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:1105 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:1106 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1107 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1108 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1127 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1130 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:1153 | superelliptic | 6 | special | irrational residues | timeout | rootOverLog | base rootOverLog | - |
| 1.2.1.2:2252 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.1.2:3825 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3826 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3827 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3828 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:3829 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:3830 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:3833 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3834 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3835 | superelliptic | 3 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.1.2:3836 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:3837 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.2:3838 | superelliptic | 3 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.1.6:363 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.1.6:364 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.1.6:365 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.1.6:366 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.2.2:64 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:65 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:66 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:67 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:68 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:69 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:70 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:71 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:72 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:73 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:74 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:77 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:78 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:79 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:80 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:81 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:82 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:83 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:84 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:85 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:86 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:87 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:88 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:89 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:90 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:91 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:94 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:95 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:96 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:97 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:98 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:99 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:100 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:101 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:102 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:103 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:104 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:107 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:108 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:109 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:110 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:111 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:112 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:113 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:114 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:115 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:116 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:117 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:118 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:119 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:122 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:123 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:124 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:125 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:126 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:127 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:128 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:129 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:130 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:131 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:132 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:133 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:136 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:137 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:138 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:139 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:140 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:141 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:142 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:143 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:144 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:145 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:146 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:147 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:148 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:149 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:150 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:151 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:152 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:155 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:156 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:157 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:158 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:159 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:160 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:161 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:162 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:163 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:164 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:165 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:166 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:167 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:170 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:171 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:172 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:173 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:174 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:175 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:176 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:177 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:178 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:179 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:180 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:181 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:184 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:185 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:186 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:187 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:188 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:189 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:190 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:191 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:192 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:193 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:194 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:195 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:196 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:197 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.2:1332 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:1447 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.2:1450 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:251 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:252 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:253 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:255 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:256 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:257 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:517 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:518 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:519 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:520 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:521 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:522 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:523 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:530 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:531 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:532 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:533 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:534 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:535 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:538 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:539 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:540 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:541 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:542 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:543 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:637 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:638 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:639 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:640 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:642 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:643 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:646 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:647 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:648 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:649 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:650 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:659 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:660 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:661 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:662 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:663 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:664 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:665 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:668 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:669 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:670 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:671 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:672 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:673 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:675 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:676 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:687 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:688 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:689 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:690 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:691 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:692 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:693 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:694 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:697 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:698 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:699 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:700 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:701 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:702 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:703 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:704 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:711 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:712 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:713 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:714 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:715 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:716 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:717 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:720 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:721 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:722 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:723 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:724 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:725 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:726 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:727 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:728 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.3:739 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:740 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:741 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:742 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:743 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:744 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:745 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:746 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:749 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:750 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:751 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:752 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:753 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:754 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:756 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:763 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:764 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:765 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:766 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:767 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:768 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:769 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:772 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:773 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:774 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:775 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:776 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:777 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.3:778 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:779 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.3:780 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:40 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:41 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:42 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:43 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:44 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:45 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:46 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:48 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:49 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:50 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:51 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:52 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:55 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:56 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:57 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:58 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:59 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:60 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:61 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:63 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:64 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:65 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:66 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:67 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:74 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:75 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:76 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:77 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:78 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:79 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:80 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:82 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:83 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:84 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:85 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:86 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:89 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:90 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:91 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:92 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.2.4:93 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:94 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:96 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:97 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:98 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:99 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:100 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:280 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:281 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:282 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:283 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:284 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:285 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:286 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:287 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:288 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:290 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:291 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:292 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:293 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:294 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:297 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:298 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:299 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:300 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:301 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:302 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:303 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:305 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:306 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:307 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:308 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:309 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:310 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:332 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:333 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:334 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:335 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:336 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:337 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:338 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:339 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:341 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:342 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:343 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:344 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:345 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:348 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:349 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.2.4:350 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.2.2.4:351 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:352 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:354 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:355 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:356 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:357 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:358 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:474 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:475 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:476 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:477 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:479 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:480 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.4:481 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.4:482 | hyperelliptic | 2 | special | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.2.2.4:611 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:612 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:613 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:624 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:625 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:626 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:639 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:640 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:641 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:642 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.4:643 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.2.7:72 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.2.2.7:118 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.4.2:249 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.4.2:250 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.4.2:251 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.4.2:254 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.4.2:255 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.4.2:256 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.2.4.2:271 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.2.4.2:272 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:44 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:45 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:46 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:47 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:143 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:144 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:145 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:146 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:181 | hyperelliptic | 2 | special | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:182 | hyperelliptic | 2 | special | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:183 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:184 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:311 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:312 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:313 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:314 | hyperelliptic | 2 | special | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:422 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:423 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:424 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:425 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:1001 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1002 | superelliptic | 4 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1003 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1004 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1151 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1153 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:1154 | hyperelliptic | 2 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.3.2:1155 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:1158 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1159 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:1160 | hyperelliptic | 2 | elementary | irrational residues | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.3.2:1332 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1333 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1334 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1335 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1336 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1339 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1340 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1341 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1342 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1343 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1400 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1401 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1409 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1410 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1418 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.3.2:1419 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.3.2:1420 | hyperelliptic | 2 | special | residue-free | refused (no rational place) | rootOverLog | base rootOverLog | - |
| 1.3.2:1424 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1425 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1494 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:1495 | hyperelliptic | 2 | elementary | rational residues | produced | rootOverLog | base rootOverLog (gi5a unproved (rational residues)) | - |
| 1.3.2:1594 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1595 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1598 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1599 | hyperelliptic | 2 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1691 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1725 | superelliptic | 3 | elementary | residue-free | produced | rootOverLog | gc gi5a integral/0 | yes |
| 1.3.2:1811 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1812 | hyperelliptic | 2 | special | residue-free | produced | rootOverLog | gc gi5a notElementary/0 | yes |
| 1.3.2:1874 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:1877 | superelliptic | 3 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
| 1.3.2:1880 | hyperelliptic | 2 | elementary | irrational residues | produced | rootOverLog | base rootOverLog (unproved (GI5b: irrational residues)) | - |
