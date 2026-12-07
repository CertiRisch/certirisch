# S2b-P: is known debt 27's re-basing fallback reachable in `S2bInR` without a split? (sub-agent spike, 2026-12-07)

- **Asked by:** the lead, 2026-12-07 (ADR 0051 S2b-P, decision (3)): "Settle the debt 27 question now,
  in parallel with P1, timeboxed to half a day: read bstep's re-basing branch and run traced
  exp-constant probes (positions charged twice)."
- **Who:** a sub-agent of the S2b-P session (read-only; scratch files in `~/scratch/s2bp/debt27/`).
- **Provenance:** the report below is the sub-agent's `SubagentHandback` message, saved with
  `scripts/extract_subagent_report.py <transcript> -o ~/scratch/review-debt27/REPORT.md` and copied
  unchanged; `--compare` output recorded at the end.

---

## Verdict: the fallback can be reached in S2bInR without a split (confidence high)

The traced runs reach it on inputs that pass `sfIn`, have no log anywhere, and show no split and no tower rescale (`splitAt=[]`, `scale=[]`). `InTransClass` is argued below by hand, not machine-checked.

**Smallest example found** (over `FQ 0`, `e = exp(1)`), called C′ below:

`exp(2e) · exp(x+e) · exp(x + e + e·e) · exp((e·e)/2) · exp(e)`

The same run happens with `+` in place of `·`, and over `FQ 1` with `e·e` replaced by the parameter c₀ (variant C).

**Trace of C′.** The exp/log positions are 2 (`exp 1`), 4 (`exp(2e)`), 7 (g = `exp(x+e)`), 11 (P = `exp(x+e+e²)`), 15 (r = `exp(e²/2)`) and 17 (s = `exp e`).
- **Pass 1:** at g, `try1` fails because q_g = e = ½·(2e) is not in the ℤ-span of the ledger, so g uses q = 0. P creates the new entry a = e². At r, Q = e²/2 is fractional, so the run requests `rescaleE` at 15 and charges `(1,15)`; `ediv=[(11,2)]`.
- **Pass 2:** at s, Q = e = ½·(2e), so it charges `(1,17)`; `ediv=[(11,2),(4,2)]`.
- **Pass 3:** the entry at 4 is now e, so `try1` succeeds at g with q = e, and θ_g drops from x+e to x. P's Q becomes e²+e, so its entry becomes (e²+e)/2. At r, e²/2 = a_P − ½·a_4 is fractional again, and `(1,15)` is already charged, so the run takes `newE`. The run finishes `go` with 4 exp entries (EEEE) and `ledgerFreeB=false`. `(towerBuilderFQ 0).build` returns ok, with ledger length 4 and `ledgerFreeB=false`.

**How the fallback was detected.** `charged` is read in `bstep` only at line 418. So rerunning the final pass (`bpass`) with `charged := []` and seeing it return `rescaleE` at an already-charged p shows exactly that the fallback was taken. On C′ the rerun returns `rescaleE p=15 upd=[(4,2)]`. On every other probe the rerun returns `go`, which serves as the negative control.

## Code argument (`Risch/TB/Builder.lean` in ~/scratch/wt-s2bc, `Risch/TB/Check.lean`)

**Without a flip, the fallback cannot happen.**
- In `loopA`'s passes `rn.shift` is `[]`, so `shK` is 0. Without splits there is no log combination (`cv`/`lc` stay `[]`).
- At an exp position in span, `Q = c_p − Σ kⱼ·(constant part of θⱼ)` (lines 389–391). A genE sets θ_g = (v_g − q_g)/d (`visitC`, Check.lean 522–529). Q does not depend on d.
- `mergeE` (lines 531–532) multiplies divisors. So once p is fixed, the lattice of exp exponents only gets finer, and p's coordinates stay integral.
- If every Q_p is the same in every pass, a second request at p is therefore impossible.

**The mechanism (a "flip").** Q_p can change between passes:
- The genE constant `q` (line 351) is the argument's symbol part, read through the mirror, which takes the symbols as 0. It is nonzero when an x-dependent exp's argument contains an x-free exp (sfIn allows this: P + C = S).
- `try1` (line 352) needs q in the ℤ-span of the ledger. A later `rescaleE` refines the ledger, so `try1` can start succeeding in a later pass and change θ_g by q_g.
- That shifts the Q of every later position that uses θ_g. Entries created by newE at x-dependent positions (lines 393–407) then change too: a_e becomes (Q_e + k·q_g)/d_e.
- The result is that the lattice is no longer a refinement of the previous one, so an already-fixed p (here r) can become fractional again. The `rescaleE`/charged test (lines 416–424) then sends it to `newE`.

**Other findings.**
- In `InTransClass`, tower rescales (d > 1) cannot happen: a fractional coordinate on an exp generator gives a value that is algebraic of degree ≥ 2 over F. Probe B shows this case outside the class.
- When d = 1, the flip alone keeps the Q of positions that use θ_g integral. The fallback needs the changed newE entry from an x-dependent position, as in C′.
- The controls agree with this: no fallback when s comes before g, without s, or without r.

## Probe table

Every probe has no log, so no log appears in any exp argument. `splitAt=[]` in every probe. Times are the loop / the build.

| probe | sfIn | charged | ediv | ledger | ledgerFreeB | fallback | time ms |
|---|---|---|---|---|---|---|---|
| B: exp(2e)·exp(x+e)·exp(x/2+e/2+1/3)·exp(e) — not in InTransClass (the third exp is algebraic over the earlier ones) | true | (0,15),(1,15),(1,17) | (2,3),(4,2); scale (7,2) | EEE (3) | false | yes | 3355 / 3251 |
| C (FQ 1): exp(2e)·exp(x+e)·exp(x+e+c)·exp(c/2)·exp(e) | true | (1,15),(1,17) | (11,2),(4,2) | EEEE (4) | false | **yes** | 3485 / 3081 |
| C′ (FQ 0, c := e·e) | true | same as C | same as C | 4 | false | **yes** | 3216 / 2936 |
| C′ as a sum | true | same as C | same as C | 4 | false | **yes** | 3812 / 3242 |
| control: s before g | true | (1,5),(1,17) | (4,4),(13,2) | 3 | true | no | 2413 / 1859 |
| control: no s | true | (1,15) | (11,2) | 3 | true | no | 2598 / 1913 |
| control: no r | true | (1,13) | (4,2) | 3 | true | no | 2365 / 1944 |
| exp(1/2)exp(1/3)exp(x²) | true | (1,3) | (1,3) | 1 | true | no | 317 / 221 |
| exp(c/2)exp(c/3)exp(x) (FQ 1) | true | (1,6) | (3,3) | 1 | true | no | 287 / 229 |
| exp(1/2)+exp(1/4)+exp(1/8)+exp(x) | true | (1,3),(1,6) | (1,4) | 1 | true | no | 327 / 262 |
| exp(1/6)exp(1/10)exp(1/15)exp(x²) | true | (1,3) | (1,5) | 1 | true | no | 278 / 263 |
| exp(e/2)exp(x) | true | – | – | 2 | true | no | 248 / 200 |
| exp(x+1/2)exp(1/3) | true | – | – | 1 | true | no | 595 / 425 |
| exp(1/3)exp(x+1/2)exp(x) | true | (1,7) | (1,2) | 1 | true | no | 1507 / 1193 |
| exp(1/2)exp(x+1/3)+exp(x+1/4)exp(1/6) | true | (1,9) | (1,6) | 1 | true | no | 2450 / 1637 |
| exp(e/2)exp(e/3)exp(x+e) | true | (1,7) | (4,3) | 2 | true | no | 317 / 239 |
| exp(x²+1/2)exp(x²+1/3)exp(1/5)exp(x²+1/7) | true | (1,10),(1,13) | (7,35) | 1 | true | no | 4320 / 3607 |

## What a fix or a scope narrowing would need

**Narrowing the scope.** Excluding x-free exp subterms (symbol sources) from the arguments of x-dependent exps removes the flip. By the argument above, this makes the fallback unreachable when there are no splits. This is a hand argument, not a proof.

**Fixing the code.** Debt 27's suggested fix, a charge bound computed from the input, would also have to cover:
- the genE `try1`/`try2` flip;
- the resulting non-monotone change of newE entries from x-dependent positions.

Alternatively, `bstep` could always try `try1` against a ledger made stable first, or record q_g as a charged choice.

## Not checked

- `InTransClass` for C/C′: argued by hand (every constant lies in ℂ ⊂ F; e^{x+e} is transcendental over ℂ(x); the rest are constant multiples of it), not checked in Lean.
- Whether the run's final answer (`integrateC`) is affected beyond `ledgerFreeB=false`.
- Whether an example with fewer than 6 exp subterms exists.
- Whether a flip can arise in any other way.

## Files

All in /home/claude/scratch/s2bp/debt27/:
- Probe files: PB.lean, PC.lean, PR.lean, PV.lean. Each is Pre.lean.txt + Drive.lean.txt + the matching *.tail.
- Lean outputs: PB.out, PC.out, PR.out, PV.out.
- Trace log: log.txt.
- PB.lean also printed one harmless error from an extra `open ... Builder` line; the line was removed for the later files.

No repo files were changed. Each file was run from ~/scratch/wt-s2bc with `timeout 600 systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 lake env lean <file>`, one at a time, about 25–40 s each.

---

## Resolutions

- **The verdict was confirmed by the main session** (`~/scratch/s2bp/c27.lean`, `c27.log`): on C′
  over `FQ 0`, `sfIn = true`, no log in an exp argument, the builder succeeds with no witness
  generator and no descent, a 4-entry ledger with `ledgerFreeB = false`, `freeE` with `ptFuel 64`
  false, and `integrateE` answers `refused notFree` with `ptNone` and `ptFuel 64`. `InTransClass`
  holds by `ChainTrans`'s definition (an algebraic exp must lie in the field generated so far,
  which contains `ℂ`; checked by hand, not in Lean). So C-S2 is false on `S2bInR` over the builder
  as it is.
- **The lead's decision (2026-12-07): option 3.** Narrow `S2bInR` with "no x-free exp inside an
  x-dependent exp's argument" (after measuring the corpus entries excluded, with and without a
  front-end normalization `exp(a + b) → exp(a)·exp(b)` for x-free `b`); the free-ledger lemma in
  S2b-P2 proves the fallback unreachable under the narrowed scope; fix debt 27 later (an ADR 0055
  amendment) to widen it back. C′ becomes a permanent guard; known debt 27's text gains this
  in-scope mechanism.
- **Extraction:** the first attempt failed ("unknown entry type 'data-flow-records'");
  `extract_subagent_report.py` now accepts that entry type in exactly the shape seen (trust base,
  for sign-off), and the extraction above used it.
- **`--compare`:** `notes/reviews/2026-12-07-s2bp-debt27-spike.md lines 13-98: identical to the
  agent's final message (86 lines)`, exit 0.
