# S2b-P: can an x-free exp inside a log's argument reach known debt 27's fallback? (sub-agent probes, 2026-12-07)

- **Asked by:** the lead, 2026-12-07: "In the background, probe a few in-scope inputs with an x-free
  exp inside a log's argument (e.g. log(x·e²), log((x+1)·e)·exp(x)) with the re-basing fallback
  traced; if any reaches it, stop and report."
- **Who:** a sub-agent of the S2b-P session (read-only; scratch files in `~/scratch/s2bp/logarg/`).
- **Provenance:** the report below is the sub-agent's `SubagentHandback` message, saved with
  `scripts/extract_subagent_report.py <transcript> -o ~/scratch/review-logarg/REPORT.md` and copied
  unchanged; `--compare` output recorded at the end.

---

## Verdict
**No.** None of the 38 in-scope probes with an x-free exp inside an x-dependent log's argument reached the re-basing fallback (debt 27). The question stays open beyond this sample: these probes are not a proof.

All 38 inputs were in scope by the syntactic checks. Each had `sfIn=true` and `xfeInXLog=true`, with `xfeInXExp=false` and `logInExp=false`. All 38 also had `FALLBACK=false`, `ledgerFreeB=true` both in the trace and in `(towerBuilderFQ k).build`, and only E entries in the ledger. In every final pass, the rerun with `charged := []` returned `go`, with no `rescaleE` request at all. No input was refused, no file errored, and no file hit the 600 s timeout.

**Positive control (K0).** I ran C′ from debt27 through my copy of the driver. It still gives `uncharged rerun: rescaleE p=15 upd=[(4, 2)] FALLBACK=true` with `ledgerFreeB=false`, so the detector works. My syntactic check flags C′ as `xfeInXExp=true`, which puts it out of scope.

## Table
Notation: `e` is exp(1); `ee` is e·e in FQ 0; `c` is the parameter c₀ in FQ 1. Every row has sfIn=true, in scope, FALLBACK=no and ledgerFreeB=true. "Ledger" is the build's ledger kinds and length.

| id | input | charged | ediv | splitAt | ledger | loop / build ms |
|---|---|---|---|---|---|---|
| A1 | log(x·e·e) | [] | [] | [] | E 1 | 64 / 52 |
| A2 | log(x·exp 2) | [] | [] | [] | E 1 | 54 / 50 |
| A3 | log(x·e·e)·exp x | [] | [] | [] | E 1 | 4834 / 3261 |
| A4 | log(x·e·e)+exp x | [] | [] | [] | E 1 | 3637 / 3675 |
| A5 | log((x+1)·e)·exp x | [] | [] | [] | E 1 | 3265 / 3238 |
| A6 | exp(2e)·log(xe)·log(x·e·e^e)·exp(ee/2)·exp(e) | [(1,9)] | [(4,2)] | [] | EEE 3 | 1215 / 915 |
| A7 | exp(e)·exp(2e)·log(xe)·log(x·e·e^e)·exp(ee/2) | [] | [] | [] | EEE 3 | 882 / 624 |
| A8 | exp(2e)·log(x·eˣ·e)·log(x·e·e^{ee})·exp(ee/2)·exp(e) | [(1,19),(1,21)] | [(13,2),(4,2)] | [] | EEE 3 | 140551 / 115144 |
| B1 | exp(e/2)·log(x·e^e)·exp x | [] | [] | [] | EE 2 | 3267 / 3232 |
| B2 | exp(2e)·exp x·log(x·eˣ·e)·exp(ee/2)·exp(e) | [(1,17)] | [(4,2)] | [] | EEE 3 | 42367 / 33039 |
| B3 | exp(e)·log(x·eˣ·e)·log(x·e·e^{ee})·exp(2e)·exp(ee/2) | [(1,21)] | [(11,2)] | [] | EEE 3 | 111646 / 86905 |
| B4 | exp(2e)·exp(e)·exp(ee/2)·exp(e/2)·log(x·eˣ·e)·log(x·e^{2e}·e^{ee}) | [(1,5),(1,13)] | [(4,4)] | [] | EEE 3 | 46918 / 31444 |
| B5 | log(x·e^e·e^{ee})·exp(e/2)·exp(ee/2)·exp x | [(1,11),(1,14)] | [(3,2),(6,2)] | [] | EEE 3 | 4194 / 4091 |
| B6 | exp(2e)·log(x·e^e)·log(x·e^e·e^{ee})·exp(ee/2)·exp(e) | [(1,6),(1,17)] | [(4,2),(11,2)] | [] | EEE 3 | 1588 / 1286 |
| B7 | exp(e)·exp(2e)·log(x·e^e)·log(x·e^e·e^{ee})·exp(ee/2)·exp x | [(1,18)] | [(12,2)] | [] | EEE 3 | 4978 / 4651 |
| B8 | log(x·e^{e/2})·log(x·e^e)·log(x·e^{2e})·exp x | [] | [] | [] | EE 2 | 5296 / 4858 |
| D1 | FQ1 exp(2e)·log(xe)·log(x·e·e^c)·exp(c/2)·exp(e) | [(1,16),(1,18)] | [(10,2),(4,2)] | [] | EEE 3 | 2424 / 2128 |
| D2 | FQ1 exp(c/2)·log(x·e^c)·exp x | [] | [] | [] | E 1 | 3245 / 3290 |
| D3 | FQ1 exp(c/2)·exp(c/3)·log(x·e^c)·exp x | [(1,6)] | [(3,3)] | [] | E 1 | 3339 / 3208 |
| D4 | FQ1 log(x·e^{c/2})·log(x·e^{c/3})·log(x·e^c)·exp x | [(1,9)] | [(4,3)] | [] | E 1 | 5234 / 4805 |
| D5 | FQ1 exp(e)·exp(2e)·log(xe)·log(x·e^c)·exp(c/2)·exp x | [(1,18)] | [(12,2)] | [] | EEE 3 | 4959 / 4728 |
| D6 | FQ1 exp(2e)·exp(e/2)·log(xe)·log(x·e^{e+c})·exp(c/2)·exp(e) | [(1,7),(1,20)] | [(4,4),(15,2)] | [] | EEE 3 | 1913 / 1497 |
| D7 | exp(2e)·log(x·e^{e+ee})·exp(ee/2)·exp(e) | [(1,14)] | [(4,4),(8,2)] | [] | EEE 3 | 755 / 556 |
| D8 | exp(1/2)·exp(1/3)·log(xe)·exp x | [(1,3)] | [(1,3)] | [] | E 1 | 3308 / 3258 |
| D9 | log(x·e^{1/2})·log(x·e^{1/3})·log(xe)·exp(x²) | [(1,6)] | [(2,3)] | [] | E 1 | 5359 / 4782 |
| E1 | exp(2e)·log(xe)·log(x·e^{e+ee})·exp(ee/2)·exp(e) (C′ mirror) | [(1,17)] | [(4,4),(11,2)] | [] | EEE 3 | 1795 / 1447 |
| E2 | E1 with ·exp x | [(1,19)] | [(4,4),(13,2)] | [] | EEE 3 | 96365 / 73089 |
| E3 | exp(e)·exp(2e)·log(xe)·log(x·e^{e+ee})·exp(ee/2) (exp(e) first) | [(1,19)] | [(2,2),(13,2)] | [] | EEE 3 | 1568 / 1274 |
| E4 | FQ1 exp(2e)·log(xe)·log(x·e^{e+c})·exp(c/2)·exp(e) (C mirror) | [(1,17)] | [(4,4),(11,2)] | [] | EEE 3 | 1814 / 1432 |
| E5 | FQ1 exp(2e)·exp x·log(x·e^{e+c})·exp(c/2)·exp(e/2) | [(1,16)] | [(4,4),(10,2)] | [] | EEE 3 | 39038 / 30031 |
| G1 | FQ1 log(x·e·e^c)·exp(x+1/2+c/3) | [] | [] | [] | EE 2 | 4108 / 3429 |
| G2 | FQ1 log(x·e^{1+c})·log(x·e^{1/2})·exp(x+c/2) | [] | [] | [] | EE 2 | 7633 / 4030 |
| G3 | FQ1 exp(c/2)·log(x·e^{1+c})·exp(x+1/2)·exp(e) | [] | [] | [] | EEE 3 | 30299 / 21806 |
| G4 | log(xe)·exp(x+1/2)·exp(1/3) | [(1,10)] | [(2,3)] | [] | E 1 | 27691 / 21981 |
| G5 | exp(x+1/2)·log(xe)·exp(x+1/3)·exp(1/5) | [(1,11),(1,14)] | [(5,30)] | [] | E 1 | 64327 / 49700 |
| G6 | FQ1 exp(x+c/2)·log(x·e^c·e)·exp(x+(1+c)/3)·exp((1+c)/2) | [(1,17),(1,20)] | [(6,6),(9,6)] | [] | EE 2 | 69811 / 58560 |
| G7 | FQ1 log(x·e^c)·exp(2c)·exp(x+c)·exp(x+c+1)·exp(1/2)·exp(c) | [(1,17)] | [(14,2)] | [] | EE 2 | 56062 / 44238 |
| G8 | FQ1 exp(2c)·exp(x+c)·exp(x+c+1)·exp(1/2)·log(x·e^c) | [(1,13),(1,15)] | [(10,2),(3,2)] | [] | EE 2 | 4358 / 3794 |
| K0 | control: C′ from debt27 (out of scope, xfeInXExp=true) | [(1,15),(1,17)] | [(11,2),(4,2)] | [] | EEEE 4 | 2341 / 2074, **FALLBACK=true**, ledgerFreeB=false |

No smallest example to give, since none reached the fallback.

## Code reading (not proved)
- In `Risch/TB/Builder.lean`, `rescaleE` is produced only in the `.exp` branch, at about lines 393–425. It fires when an exp position's constant part `Q` is a fractional combination of ledger entries.
- The `.log` branch (about lines 427–470, and `logRw`) never produces `rescaleE`. A log's constant goes through `logConstAnn`.
- So an x-free exp inside a log argument acts only as an x-free exp position in its own right, just as it would standing alone in the product. Its constant never flows into another exp's `Q`.
- In C′, by contrast, the position re-based twice (p=15) is the x-dependent `exp(x+e+e²)`, whose `Q` contains the re-based entries.
- In the probes, only the exps of constants (`exp(2e)`, `exp(e²/2)`, `exp(1/3)` and so on) and the x-dependent exps with rational or parameter constants (G-series) were ever charged. Each was charged once.

## Not checked
- No proof or exhaustive search, and no randomized generation; the inputs are 38 hand-chosen ones.
- Nested x-free towers deeper than `exp(e^{e²})` inside a log argument.
- Logs of x-free logs inside log arguments.
- `zpow`, `inv` or `neg` around the log arguments.
- FQ k with k ≥ 2.
- Log arguments that are not products, such as `log(x + e)`.
- Inputs combining x-free exps in log arguments with x-dependent exps that carry several parameters and rationals beyond G1–G8.

My syntactic predicates (`Syn.xfeInXLog`, `xfeInXExp`, `logInExp`) are my own reimplementation. The worktree has no `expArgHasXFreeExp`, so I could not compare against it. In my versions, "x-free exp" means an `.exp a` subterm with `xFreeE` true, and "x-dependent" means the argument is not `xFreeE`.

## Files
All under `/home/claude/scratch/s2bp/logarg/`:
- **Prelude and driver:** `Pre.lean.txt`, `Drive.lean.txt` (LOG points at this directory), `Syn.lean.txt` (the syntactic checks plus `run`, which calls `drive` and `drive2`), `Defs.lean.txt`.
- **Tails:** `A.tail`, `B.tail`, `B.tail1`, `B2.tail`–`B4.tail`, `D.tail`, `E.tail`, `G.tail`, `K.tail`.
- **Lean files:** `PA.lean`, `PB1.lean`–`PB4.lean`, `PD.lean`, `PE.lean`, `PG.lean`, `PK.lean`, each with a matching `.out` holding Lean's output.
- **Full trace log:** `/home/claude/scratch/s2bp/logarg/log.txt`

I ran each file from `~/scratch/wt-s2bc` with `timeout 600 systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 lake env lean <file>`, one Lean process at a time. All exited 0, with peak memory about 4.8 GB per process; the longest file was PG at 485 s. No repo files were edited.

---

## Resolutions

- **No fallback found** in 38 in-scope inputs; the positive control C′ still reaches it. Not a
  proof: S2b-P2's free-ledger lemma must prove the fallback unreachable on the narrowed `S2bInR`,
  which includes x-free exps inside log arguments. The code reading (`rescaleE` is produced only in
  the exp step, and a log's constant never flows into another exp's constant part) is the starting
  point for that lemma.
- **Measurement noted for known debt 23:** several inputs take 30–140 s through the builder (A8,
  B3, E2), all in scope.
- **`--compare`:** `notes/reviews/2026-12-07-s2bp-logarg-probes.md lines 13-92: identical to the
  agent's final message (80 lines)`, exit 0.
