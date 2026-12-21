# Rubi entries CertiRisch answers with proof and FriCAS does not: 20 entries (2026-12-20)

Documentation only: an untrusted side check that records outputs, and claims nothing beyond them. It selects from the
full cross-check `notes/findings/2026-12-fricas-algebraic-crosscheck.md` (2026-12-14; §3 there), and confirms it on
2026-12-20.

## Result

On Rubi's algebraic test suite (3,655 entries with a radical), **20 entries** (18 distinct integrands: 1.1.2.3:241 =
1.1.2.4:1601 and 1.1.2.3:497 = 1.1.2.4:1642) have the following outcome:
- CertiRisch has a recorded `integral` answer from a Lean run with a soundness theorem.
- **FriCAS 1.3.11 gives no answer:** on every entry it exhausted 16 GB of memory.

FriCAS returned **no error, no unevaluated integral and no wrong result** on any of the 20. In all 20 outputs FriCAS
echoes the integrand and is then killed at the memory cap. None of the 20 reached the 30-minute limit.

Examples:
- **1.1.2.3:241**, `∫ dx / ((1 − x²)^{1/3} (x² + 3))`:
  - FriCAS: memory cap at 8 GB in the first pass; 16 GB exhausted after 61 s in the rerun.
  - CertiRisch: the routed run `routeExpr6` answers `integral`, with GI5b's producer, which takes its root terms
    from Rubi's answer (see Setup). The tool has no such producer and stops at C7a's time budget.
- **1.1.2.3:496**, `∫ dx / ((3x² + 2)^{1/4} (3x² + 4))`:
  - FriCAS: 60 s timeout in the first pass; 16 GB exhausted after 72 s in the rerun.
  - CertiRisch: `integral` from `routeExpr6` and from milestone 3's `integrateM3`.
- **1.2.1.2:1127**, `∫ dx / ((1 − x²)^{1/3} (3 − x))`:
  - FriCAS: 16 GB exhausted after 83 s.
  - The `certirisch` tool prints an antiderivative and its check, in 1.8 s.

## Setup

**FriCAS** 1.3.11, built with gcl 2.7.1 (banner timestamp 2025-05-14 17:20:17 UTC; Debian package 1.3.11-4, still
the installed version on 2026-12-20).
- It was run as `fricas -nosman`, computing `integrate(f, x)` on one entry at a time, as a light job under
  `scripts/capped.sh`.
- The machine was an AMD Ryzen AI MAX+ 395 with 128 GB of RAM.
- First pass: 60 s and 8 GB per entry. Rerun: 30 min and 16 GB per entry (2026-12-14).
- Verbatim outputs are in `~/scratch/fricas-alg/rerun20/NNNN.out` (not committed). Each one ends with `capped.sh`'s
  line `KILLED: memory cap 16384 MB reached (oom_kill 1, exit 137)`.

This is a statement about FriCAS 1.3.11 under these limits on this machine only.

**CertiRisch, library records** (on `main`). Each record is a compiled run of a Lean function, together with that
function's soundness theorem:
- `corpus/gi5b_results.json` and `corpus/gi5b_amendB36_results.json` hold the routed run `routeExpr6`
  (`routeExpr6_sound`, `Risch/GCRoute/Sound.lean`; ADR 0043). Its recorded verdict is `gc integral` on all 17 such
  entries. Those runs used GI5b's untrusted producer `scripts/gc/prod5b.py` (`corpus/GI5B_RESULTS.md`), which builds
  the root terms from Rubi's answers. The witnesses are checked, so the records are proofs. But the producers the tool
  passes to `routeExpr6` (`routedProducers`, `Tool/Run.lean`) find none of them. On all 20 entries, with the tool's
  producers, `routeExpr6`'s verdict is `none` in 6–30 ms (probe of 2026-12-21, `~/scratch/routekeep/Probe20.lean`).
- `corpus/g0f_results.json` holds three nested-radical entries: certificate produced, `checkG0F` passed, ADR 0031.
- Five entries also have milestone 3's `integrateM3` answer (ADR 0060 S6b).

**CertiRisch, the `certirisch` tool, rerun 2026-12-20.** This used the Preview.2 build (branch `pv2-cache`, merged to
main as `3debea5`), with `--json --time-limit 300`, as a light job. Scripts and outputs are in
`~/scratch/fricas-gap/`. The tool reaches fewer of these entries than the library:
- 3 print a formula that passed its check.
- 12 are `integral` proved in Lean but not printed: the formula is a root sum, or no printed form passed DispCheck
  and the round trip. The tool shows "Not answered.", with the "Proved in Lean" note.
- 2 stop at C7a's time budget (225 s of 300 s), both on the same integrand. `routeExpr6` answered it in 1.5 s only
  with GI5b's producer, which reads Rubi's answer; with the tool's producers it has no verdict, so the input goes to
  C7a. (Corrected 2026-12-21: an earlier version of this line suggested the tool discards a routed answer. It does
  not: `Tool/Run.lean` reports a routed `integral` before trying C7a.)
- 3 nested radicals are not supported by the tool ("roots need the algebraic integrator"). The library's G0-F route
  answers them.

## The 20 entries

| Rubi entry | integrand | FriCAS 1.3.11 (first pass; rerun) | CertiRisch library record (`integral`) | `certirisch` tool (Preview.2) |
|---|---|---|---|---|
| 1.1.2.3:241 | `1/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 61 s | `routeExpr6` | time limit (C7a budget 225 s) |
| 1.1.2.3:244 | `1/((3 - x^2)*(x^2 + 1)^(1/3))` | 8 GB cap; 16 GB exhausted after 72 s | `routeExpr6` | `integral` proved, not printed |
| 1.1.2.3:247 | `(3 - x)/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 85 s | `routeExpr6` | `integral` proved, not printed |
| 1.1.2.3:248 | `(x + 3)/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 73 s | `routeExpr6` | `integral` proved, not printed |
| 1.1.2.3:271 | `1/((x^2 + 1)^(1/3)*(x^2 + 9))` | 8 GB cap; 16 GB exhausted after 59 s | `routeExpr6` | `integral` proved, not printed |
| 1.1.2.3:275 | `1/((1 - x^2)^(1/3)*(9 - x^2))` | 8 GB cap; 16 GB exhausted after 146 s | `routeExpr6` | `integral`, formula printed |
| 1.1.2.3:496 | `1/((3*x^2 + 2)^(1/4)*(3*x^2 + 4))` | 60 s timeout; 16 GB exhausted after 72 s | `routeExpr6` + `integrateM3` | `integral` proved, not printed |
| 1.1.2.3:497 | `1/((2 - 3*x^2)^(1/4)*(4 - 3*x^2))` | 60 s timeout; 16 GB exhausted after 66 s | `routeExpr6` + `integrateM3` | `integral` proved, not printed |
| 1.1.2.4:1601 | `1/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` | time limit (C7a budget 225 s) |
| 1.1.2.4:1642 | `1/((2 - 3*x^2)^(1/4)*(4 - 3*x^2))` | 8 GB cap; 16 GB exhausted after 66 s | `routeExpr6` + `integrateM3` | `integral` proved, not printed |
| 1.1.3.8:1229 | `(x^3 + 1)/((1 - x^4)*(x^4 + 1)^(1/4))` | 8 GB cap; 16 GB exhausted after 53 s | `routeExpr6` + `integrateM3` | `integral` proved, not printed |
| 1.2.1.2:1106 | `1/((3*x + 2)*(27*x^2 + 4)^(1/3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` | `integral` proved, not printed |
| 1.2.1.2:1127 | `1/((1 - x^2)^(1/3)*(3 - x))` | 8 GB cap; 16 GB exhausted after 83 s | `routeExpr6` | `integral`, formula printed |
| 1.2.1.2:1130 | `1/((1 - x^2)^(1/3)*(x + 3))` | 8 GB cap; 16 GB exhausted after 73 s | `routeExpr6` | `integral`, formula printed |
| 1.2.1.2:3828 | `1/((3*x + 2)*(27*x^2 - 54*x + 52)^(1/3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` | `integral` proved, not printed |
| 1.2.1.2:3836 | `1/((3*x + 2)*(27*x^2 + 54*x + 28)^(1/3))` | 8 GB cap; 16 GB exhausted after 58 s | `routeExpr6` | `integral` proved, not printed |
| 1.3.2:1237 | `sqrt(-sqrt(x) + x - 1)/(sqrt(x)*(x - 1))` | 8 GB cap; 16 GB exhausted after 66 s | g0f, `checkG0F` passed | not supported (nested radical) |
| 1.3.2:1240 | `(2*sqrt(x + 1) + 1)/(x*sqrt(x + 1)*sqrt(x + sqrt(x + 1)))` | 8 GB cap; 16 GB exhausted after 59 s | g0f, `checkG0F` passed | not supported (nested radical) |
| 1.3.2:1832 | `sqrt(-x^2 + x*sqrt(x^2 - 1) + 1)` | 8 GB cap; 16 GB exhausted after 59 s | g0f, `checkG0F` passed | not supported (nested radical) |
| 1.3.2:1877 | `(1 - x^2)/((1 - x^3)^(2/3)*(x^2 - x + 1))` | 8 GB cap; 16 GB exhausted after 55 s | `routeExpr6` + `integrateM3` | `integral` proved, not printed |
