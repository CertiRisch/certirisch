# 20 Rubi entries on which FriCAS 1.3.11 ran out of memory, and what CertiRisch has on them (2026-12-20)

Documentation only: an untrusted side check that records outputs, and claims nothing beyond them. It selects from the
full cross-check `notes/findings/2026-12-fricas-algebraic-crosscheck.md` (2026-12-14; §3 there), and confirms it on
2026-12-20. Revised 2026-12-21: where each CertiRisch answer comes from (below), and a correction about the tool.

## Result

On Rubi's algebraic test suite (3,655 entries with a radical), these are the **20 entries** (18 distinct integrands:
1.1.2.3:241 = 1.1.2.4:1601 and 1.1.2.3:497 = 1.1.2.4:1642) where CertiRisch has a recorded `integral` and FriCAS gave
no closed form.
- **FriCAS 1.3.11 gives no answer:** on every entry it exhausted 16 GB of memory. It returned **no error, no
  unevaluated integral and no wrong result** on any of the 20. In all 20 outputs FriCAS echoes the integrand and is then
  killed at the memory cap. None reached the 30-minute limit.
- **Where CertiRisch's answers come from.** Two kinds of answer are recorded, and they must not be confused
  (`notes/research/producer-provenance.md` defines them):
  - **Found by CertiRisch from the integrand alone, on 18 of the 20 entries** (17 integrands):
    - the `certirisch` tool, through C7a's runs, on 15 entries (3 printed with their check, 12 proved but not
      printed);
    - the library's G0-F route on the 3 nested-radical entries;
    - milestone 3's `integrateM3` on 5 entries, which the tool also answers.
  - **Checked certificates whose root terms come from Rubi's answer: 17 entries** (the `routeExpr6` records of GI5b,
    ADR 0043). GI5b's producer reads Rubi's antiderivative and builds the certificate's root terms from it; Lean then
    checks the certificate. So these records prove that the integral is elementary, but **CertiRisch did not find
    these answers: Rubi did.** They are no evidence that CertiRisch integrates anything FriCAS cannot.
  - **On one integrand (2 entries), 1.1.2.3:241 = 1.1.2.4:1601, the only answer is GI5b's.** The tool stops there at
    C7a's time budget.

This compares recorded outputs on these 20 entries only. It is not a claim that CertiRisch is stronger than FriCAS:
on the same suite FriCAS gave a closed form on 219 entries where CertiRisch has no answer (cross-check §4).

Examples:
- **1.2.1.2:1127**, `∫ dx / ((1 − x²)^{1/3} (3 − x))`:
  - FriCAS: 16 GB exhausted after 83 s.
  - The `certirisch` tool prints an antiderivative and its check, in 1.8 s (C7a).
- **1.1.2.3:496**, `∫ dx / ((3x² + 2)^{1/4} (3x² + 4))`:
  - FriCAS: 60 s timeout in the first pass; 16 GB exhausted after 72 s in the rerun.
  - CertiRisch: `integral` from milestone 3's `integrateM3`; the tool proves it in 17 s but does not print it.
- **1.1.2.3:241**, `∫ dx / ((1 − x²)^{1/3} (x² + 3))`:
  - FriCAS: memory cap at 8 GB in the first pass; 16 GB exhausted after 61 s in the rerun.
  - CertiRisch: only GI5b's checked certificate, built from Rubi's answer. The tool stops at C7a's time budget.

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
  (`routeExpr6_sound`, `Risch/GCRoute/Sound.lean`; ADR 0043). Its recorded verdict is `gc integral` on 17 of the
  entries. **These are hint-assisted:** the runs used GI5b's untrusted producer `scripts/gc/prod5b.py`
  (`corpus/GI5B_RESULTS.md`), which builds the root terms from Rubi's answers. The witnesses are checked, so the
  records are proofs, but the answer is Rubi's. The producers the tool passes to `routeExpr6` (`routedProducers`,
  `Tool/Run.lean`) find none of them: on all 20 entries, with the tool's producers, `routeExpr6`'s verdict is `none`
  in 6–30 ms (probe of 2026-12-21, `~/scratch/routekeep/Probe20.lean`).
- `corpus/g0f_results.json` holds the three nested-radical entries: certificate produced from the integrand,
  `checkG0F` passed, ADR 0031 (hint-free).
- Five entries have milestone 3's `integrateM3` answer (ADR 0060 S6b; hint-free).

**CertiRisch, the `certirisch` tool, rerun 2026-12-20.** This used the Preview.2 build (branch `pv2-cache`, merged to
main as `3debea5`), with `--json --time-limit 300`, as a light job. Scripts and outputs are in
`~/scratch/fricas-gap/`. The tool has no hints: it runs on the integrand alone.
- 3 print a formula that passed its check (C7a).
- 12 are `integral` proved in Lean but not printed (C7a): the formula is a root sum, or no printed form passed
  DispCheck and the round trip. The tool shows "Not answered.", with the "Proved in Lean" note.
- 2 stop at C7a's time budget (225 s of 300 s), both on the same integrand. `routeExpr6` answered it in 1.5 s only
  with GI5b's producer, which reads Rubi's answer; with the tool's producers it has no verdict, so the input goes to
  C7a. (Corrected 2026-12-21: an earlier version of this line suggested the tool discards a routed answer. It does
  not: `Tool/Run.lean` reports a routed `integral` before trying C7a.)
- 3 nested radicals are not supported by the tool ("roots need the algebraic integrator"). The library's G0-F route
  answers them.

## The 20 entries

| Rubi entry | integrand | FriCAS 1.3.11 (first pass; rerun) | CertiRisch library record (`integral`; own = hint-free, Rubi = root terms from Rubi's answer) | `certirisch` tool (Preview.2; hint-free) |
|---|---|---|---|---|
| 1.1.2.3:241 | `1/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 61 s | `routeExpr6` (Rubi) | time limit (C7a budget 225 s) |
| 1.1.2.3:244 | `1/((3 - x^2)*(x^2 + 1)^(1/3))` | 8 GB cap; 16 GB exhausted after 72 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.3:247 | `(3 - x)/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 85 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.3:248 | `(x + 3)/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 73 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.3:271 | `1/((x^2 + 1)^(1/3)*(x^2 + 9))` | 8 GB cap; 16 GB exhausted after 59 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.3:275 | `1/((1 - x^2)^(1/3)*(9 - x^2))` | 8 GB cap; 16 GB exhausted after 146 s | `routeExpr6` (Rubi) | `integral`, formula printed (C7a) |
| 1.1.2.3:496 | `1/((3*x^2 + 2)^(1/4)*(3*x^2 + 4))` | 60 s timeout; 16 GB exhausted after 72 s | `integrateM3` (own); `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.3:497 | `1/((2 - 3*x^2)^(1/4)*(4 - 3*x^2))` | 60 s timeout; 16 GB exhausted after 66 s | `integrateM3` (own); `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.2.4:1601 | `1/((1 - x^2)^(1/3)*(x^2 + 3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` (Rubi) | time limit (C7a budget 225 s) |
| 1.1.2.4:1642 | `1/((2 - 3*x^2)^(1/4)*(4 - 3*x^2))` | 8 GB cap; 16 GB exhausted after 66 s | `integrateM3` (own); `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.1.3.8:1229 | `(x^3 + 1)/((1 - x^4)*(x^4 + 1)^(1/4))` | 8 GB cap; 16 GB exhausted after 53 s | `integrateM3` (own); `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.2.1.2:1106 | `1/((3*x + 2)*(27*x^2 + 4)^(1/3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.2.1.2:1127 | `1/((1 - x^2)^(1/3)*(3 - x))` | 8 GB cap; 16 GB exhausted after 83 s | `routeExpr6` (Rubi) | `integral`, formula printed (C7a) |
| 1.2.1.2:1130 | `1/((1 - x^2)^(1/3)*(x + 3))` | 8 GB cap; 16 GB exhausted after 73 s | `routeExpr6` (Rubi) | `integral`, formula printed (C7a) |
| 1.2.1.2:3828 | `1/((3*x + 2)*(27*x^2 - 54*x + 52)^(1/3))` | 8 GB cap; 16 GB exhausted after 52 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.2.1.2:3836 | `1/((3*x + 2)*(27*x^2 + 54*x + 28)^(1/3))` | 8 GB cap; 16 GB exhausted after 58 s | `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |
| 1.3.2:1237 | `sqrt(-sqrt(x) + x - 1)/(sqrt(x)*(x - 1))` | 8 GB cap; 16 GB exhausted after 66 s | g0f, `checkG0F` passed (own) | not supported (nested radical) |
| 1.3.2:1240 | `(2*sqrt(x + 1) + 1)/(x*sqrt(x + 1)*sqrt(x + sqrt(x + 1)))` | 8 GB cap; 16 GB exhausted after 59 s | g0f, `checkG0F` passed (own) | not supported (nested radical) |
| 1.3.2:1832 | `sqrt(-x^2 + x*sqrt(x^2 - 1) + 1)` | 8 GB cap; 16 GB exhausted after 59 s | g0f, `checkG0F` passed (own) | not supported (nested radical) |
| 1.3.2:1877 | `(1 - x^2)/((1 - x^3)^(2/3)*(x^2 - x + 1))` | 8 GB cap; 16 GB exhausted after 55 s | `integrateM3` (own); `routeExpr6` (Rubi) | `integral` proved, not printed (C7a) |

## FriCAS's documented limitation, and where FriCAS 1.3.11 runs out of memory (2026-12-21)

The lead's questions (2026-12-21): does FriCAS itself document these entries as unsupported, and does it reach that
limitation at all? Untrusted side check, no Lean. Scripts, inputs and outputs are in `~/scratch/fricas-trager/` (not
committed).

**What FriCAS says. On these 20 runs, FriCAS 1.3.11 printed no limitation message.** Each output is the integrand's
echo, then the memory-cap kill. Two FriCAS statements bear on the class these entries fall in:
- **The wiki page** <https://wiki.fricas.org/RischImplementationStatus>, read 2026-12-21. The page shows its last edit
  on 2022-06-28. It says: "in the purely algebraic case there are restrictions on the Trager resultant", "in general
  FriCAS can only handle resultants having a single nonlinear factor, this factor being moreover required to possess a
  nonzero coefficient in front of the second highest power of the indeterminate (the so called trace-0 case is
  excluded)". It also says: "In the case of hitting an unimplemented part of the Risch algorithm, FriCAS signals an
  error."
- **FriCAS 1.3.11's source**, `/usr/share/fricas/src/algebra/intalg.spad` (Debian package 1.3.11-4):
  - `FAIL2 ==> error "integrate: implementation incomplete (residue poly has multiple non-linear factors)"` (line 164);
  - `FAIL4 ==> error "integrate: implementation incomplete (trace 0)"` (line 166).
  - These are raised in `palglogint` (lines 427, 437, 464, 473).
  - The same function already handles some cases the page excludes: a cubic factor `z³ + c` (`do_root`, line 419),
    and even trace-0 factors, through `handle_multiples` (line 323).

**The Trager resultant, as FriCAS forms it.** That is `doubleResultant` (`intalg.spad` lines 42–48): for `h = A/D` on
`F(x, y) = 0`, take `g = gcd(D, D′)` and `d = D/g`; then `R(z) = res_x(pp_x(res_y(A − z·g·d′, F)), d)`, with the power of
`z` removed.
- **FriCAS's own value**, from tracing `DoubleResultantPackage.doubleResultant` on every integrand.
- **Recomputed in PARI/GP** from the same formula on the non-nested integrands, on the curve `yⁿ = u` with `h` written
  as the integrand. FriCAS uses this representation, unchanged: the traced argument for 1106 is `y²/((3x + 2)(27x² + 4))`.
  The two agree on all 15. PARI factored them over ℚ.

| entries | R(z), as FriCAS returned it | factors over ℚ (nonlinear in bold) | the page's limitation |
|---|---|---|---|
| 1.1.2.3:241 = 1.1.2.4:1601 | z⁶ + 1/27648 | **27648z⁶ + 1** (trace 0) | covered: trace 0 |
| 1.1.2.3:244 | z⁶ − 1/27648 | **27648z⁶ − 1** (trace 0) | covered: trace 0 |
| 1.1.2.3:247 | z⁶ − z³/2 + 1/16 | (**4z³ − 1**)² (trace 0) | covered: trace 0 |
| 1.1.2.3:248 | z⁶ + z³/2 + 1/16 | (**4z³ + 1**)² (trace 0) | covered: trace 0 |
| 1.1.2.3:271 | z⁶ + 1/2985984 | **144z² + 1**, **20736z⁴ − 144z² + 1** (both trace 0) | covered: two nonlinear factors |
| 1.1.2.3:275 | z⁶ − 1/2985984 | 12z − 1, 12z + 1, **144z² ∓ 12z + 1** (trace ≠ 0) | covered: two nonlinear factors |
| 1.1.2.3:496 | z⁸ + z⁴/2304 + 1/21233664 | (**4608z⁴ + 1**)² (trace 0) | covered: trace 0 |
| 1.1.2.3:497 = 1.1.2.4:1642 | the same | (**4608z⁴ + 1**)² (trace 0) | covered: trace 0 |
| 1.1.3.8:1229 | z¹² − z⁸/64 − 7z⁴/16384 − 1/524288 | **32z⁴ − 1**, (**128z⁴ + 1**)² (trace 0) | covered: two nonlinear factors |
| 1.2.1.2:1106 | z³ − 1/432 | **432z³ − 1** (trace 0) | covered: trace 0 (but `do_root` handles it) |
| 1.2.1.2:3828 | z³ − 1/2700 | **2700z³ − 1** (trace 0) | covered: trace 0 (but `do_root` handles it) |
| 1.2.1.2:3836 | z³ − 1/108 | **108z³ − 1** (trace 0) | covered: trace 0 (but `do_root` handles it) |
| 1.2.1.2:1127 | z³ − 1/8 | 2z − 1, **4z² + 2z + 1** (trace ≠ 0) | **not covered** |
| 1.2.1.2:1130 | z³ + 1/8 | 2z + 1, **4z² − 2z + 1** (trace ≠ 0) | **not covered** |
| 1.3.2:1877 | z⁶ − z³/2 + 1/16 | (**4z³ − 1**)² (trace 0) | covered: trace 0 |
| 1.3.2:1237 (nested) | z⁸ − 2z⁶ + 2z² − 1 | (z − 1)³, (z + 1)³, **z² + 1** (trace 0) | covered: trace 0 |
| 1.3.2:1240 (nested) | z⁴ − 8z² − 9 | z − 3, z + 3, **z² + 1** (trace 0) | covered: trace 0 |
| 1.3.2:1832 (nested) | z² + 9/32 | **32z² + 9** (trace 0) | covered: trace 0 |

(The nested entries' resultants are FriCAS's own, on its tower; PARI only factored them.) These classes agree with the
cross-check's classes from CertiRisch's residue polynomials (`notes/findings/2026-12-fricas-algebraic-crosscheck.md`
§6).

**Where FriCAS spends its time and memory.** Each run was traced and interrupted with SIGINT at 15 s, so that FriCAS
flushes its output; the cap runs reach 6 GB at about 30–38 s. (Killed at the cap, FriCAS loses its last buffered
lines: a first trace of 1106 seemed to stop inside `doubleResultant`, which was wrong.) On all 18 integrands:
- `doubleResultant` returns at once with the polynomial above;
- its factors go on to the divisor tests in `palglogint`: `classify_divisors` → `handle_multiples` → `torsionIfCan`, or
  `do_root` → `torsionIfCan` (`pfo.spad` line 378);
- `possibleOrder` returns an order bound n (1, 2 or 3; reduction modulo primes);
- FriCAS then tests whether n times the divisor is principal (`generator reduce(n·d)`, `FiniteDivisor.generator`).
- **17 of the 18 were inside that test when interrupted.** 1229 was still in `possibleOrder` at 15 s.
- 1106 interrupted at 25 s, and 241 at 15 s with a 12 GB cap: still inside `FiniteDivisor.generator`.

**Reading.**
- *FriCAS's own statements:* the page's limitation and the `FAIL2`/`FAIL4` messages.
- *Our inference:*
  - which entries the limitation covers: the resultants are FriCAS's own, and the factorizations are PARI's. It covers
    16 of the 18 integrands (18 of the 20 entries). It does not cover 1127 and 1130, where FriCAS also ran out of
    memory.
  - **that the limitation is not what stopped FriCAS.** In 1.3.11's code, the divisor and torsion tests run before
    the checks that raise `FAIL2` and `FAIL4`. On these entries FriCAS never gets past them: it spends its memory
    testing whether a divisor is principal. For 1106, 3828 and 3836 its code has a path for the class (`do_root`), and
    that path is the one that runs out of memory.
- CertiRisch's slowest step on 1.1.2.3:241 is the same kind of test: the principal tests, about 131 s of C7a's run
  (known debt `2026-12-19-c7a-pseudoelliptic-time`).
