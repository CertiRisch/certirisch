# ADR 0031, amendment R: routing G0-F into the user-facing run

- **Status:** **signed off by the lead (2026-11-16) as draft v3.** v1 was reviewed
  (`notes/reviews/2026-11-16-adr31R.md`: one High, two Medium) and v2 re-reviewed
  (`notes/reviews/2026-11-16-adr31Rv2.md`: one Medium); v3 resolves the re-review with tests and
  text only (Appendix A is unchanged since v2, checked byte for byte), and the lead's instruction
  was to record the sign-off if no statement changed. Build: stages RF-1 and RF-2 (§5).
- **Branch:** `adr31-routing` (`~/scratch/wt-adr31r`, from `main` `68b352b`, which contains ADR
  0031's build `3f77395` and ADR 0028 amendment R's `routeExpr4`). Lean draft:
  `~/scratch/adr31r/Draft.lean` (Appendix A), tests `~/scratch/adr31r/Tests.lean` (Appendix B).
  **Both compiled in that worktree** (`lake build` green; Appendix A then B: no error, 8.9 s,
  3.9 GB).
- **Ids:** `RF1`–`RF14`, with `RF2b` and `RF8a` new in v2 (distinct from ADR 0031's S1–S10 and
  amendment R's RR1–RR14).
- **The lead's instruction (2026-11-15):** "draft the routing amendment wiring runG0F into the
  user-facing router, after ADR 0028's amendment R has landed (build on routeExpr4), with checklist
  item 11's producer-path conservativity guard. Stop for my review brief."

## The lead's answers (2026-11-16), recorded as the review started

1. **Q1, the order:** keep `routeExpr4` first (conservative by construction). But measure the 25
   entries over 300 s through the **compiled** `routecheck` (the 300 s limit is the interpreted
   runner's) and record how many finish; if most do not, report, and the order is revisited with
   that data. *Result: §4a.*
2. **Q2:** a separate `prF` argument, yes.
3. **Q3:** an amendment of ADR 0031, yes.
4. **Q4:** `routeExpr5` becomes user-facing after review, as amendment R.

## Changes in v2 (the review of v1; the lead's instructions, 2026-11-16)

- **H-1 (an allowlist trigger).** v1 asked G0-F wherever `routeExpr4` had no verdict, which
  includes ADR 0008's checked `undefined` report: `√(x − x)` and `√0`, with a certificate passing
  `checkG0F` (`cU1`), were answered `g0f integral`. v2 asks G0-F **only where `routeExpr4`'s answer
  is a report of kind `rootOverLog`** (RF2b `rootOverLog4`, the kind every measured G0-F answer
  replaces, §4). Every other report kind, `unknown` with its cited questions, `invalidTower`,
  `failed` and every verdict keep `routeExpr4`'s answer: the lemma RF8a
  `routeExpr5_base_of_not_rootOverLog`, cited in failure-site row 8. Appendix B: `#guard`s on
  `√(x−x)` and `√0` with `cU1` (both `undefined`, no verdict; they fail on v1's draft, checked);
  `reach_kind.py` records the report kind; mutants M13 (allowlist dropped) and M14 (widened to
  `undefined`), both caught; stop trigger T6.
- **M-1 (item 11 per producer route).** A guard on ADR 0017's Sq route with an **honest** G0-F
  certificate beside it (`√(1 − x)·√(x + 1)`: `checkG0F` true, `runG0F` `integral`, `routeExpr5`
  keeps `sq`), mutant MS caught. Every other route is shown to have no such input (§3.10's table:
  G0K, the Hyp routes, `sub`), measured on every recorded `integral` answer in `Test/`. The
  normalized-Hyp guards are kept as regression guards, with the reason they cannot catch an
  override; the review's MB, MC are in the spec as argued equivalent (genus `≥ 1`).
- **M-2 (non-vacuity on the 44).** ADR 0030's `modelCheck` with its canonical certificate accepts
  none of the 71 (it covers single quadratic radicals; controls accepted). Recorded in RF14's
  docstring with the named follow-up **NV-G0F**, and §1's wording fixed. The syntactic `a`/`−a`
  refusal was considered and not adopted (§1).
- **L-1** compiled per-entry `routeExpr4` times for the 25 (§4a); **L-2** the report kind
  recorded (§4); **L-3** the mixed-index guard (`√x + x^{1/4}`: nodes `[2, 4]`), the review's MG
  caught; **N-1** the forgeries made permanent (cross-input, empty, zero, `0·X`; and the accepted
  trailing-zero and duplicated-factor variants); **N-2** RF-1's statement check covers RF1–RF5
  (with RF2b) verbatim, RF4's quantifier included; the estimate is 800–1,100 Lean lines.

## Changes in v3 (the re-review of v2; the lead's instructions, 2026-11-16)

- **M-1′ (item 11 on every producer route).** v2 argued that the Hyp routes' curves have genus
  `≥ 1`, so G0-F could never answer there. That fails when the radical's coefficient is zero: the
  integrand then lies in `ℚ(x)` and G0-F certifies it (`F = w − A`). Appendix B now has, for each of
  ADR 0024's normalized Hyp (the re-review's `eZn2`, verbatim), ADR 0017's HypB and HypK, and ADR
  0012's G0K, a guard on `√P − √P` (or `√a − √a`) answered through the route's producer, with
  `checkG0F` true on G0-F's certificate, G0-F answering when the producer is absent, and
  `routeExpr5` keeping the route. MB and MC are no longer argued equivalent (both caught), and MHB,
  MHK, MGK are added (all caught). §3.10's argument is now "no input whose integrand lies outside
  `ℚ(x)`". The normalized-Hyp guards' docstring says which guard catches an override.
- **L-1′** the draft and tests are 819 lines (v2's were 743, not "517"); the estimate is 950–1,200.
- **N-1′** T6 is described as a check of RF8a in the routed run.
- **NV-G0F** accepted by the lead as a stated gap: every routed `g0f` answer's user-facing statement
  (RF11–RF14) is, for now, conditional on a model that is not yet proved to exist. Recorded in the
  open follow-ups (§7) with a plan.

## Summary

- **Decision:** a new run `routeExpr5` calls amendment R's `routeExpr4` first and acts **only
  where `routeExpr4`'s answer is ADR 0008's `rootOverLog` report** (v2). There it translates `e`
  (`toG0F`, computed from `e` alone); on an input in G0-F's class it runs ADR 0031's `runG0F` with
  G0-F's producer, and returns its answer unless `runG0F` refuses. `routeExpr4` and everything
  below it are unchanged (amendment R's pattern).
- **Definitions for sign-off:** RF1 `toG0F` (the translation `Expr → G0FInput`, with `trF`,
  `nodeOf`, `zp`), RF2 `Routed5`, RF2b `rootOverLog4` (the allowlist), RF3 `routeExpr5`, RF4
  `Routed5.Holds`, RF5 `Routed5.verdict`.
- **Statements, all proved in the draft** (standard axioms; `#print axioms` on RF8, RF8a, RF9,
  RF10, RF11, RF12, RF14): RF6 conservativity, RF7 no answer lost or flipped (same producers), RF8
  the fall-backs, **RF8a the allowlist**, RF9 provenance (rule 9c), **RF10 the bridge** (the
  router's meaning gives a realization of `toG0F e`), RF11 soundness, RF12–RF13 W8b/W8c's forms,
  RF14 no flip across any producers (G0-F's included), with a model `hmod` (not discharged on the
  corpus: follow-up NV-G0F).
- **Reach (checklist item 9, through Lean):** `routeExpr5` answers **44 of the 71** genus-0
  entries `integral` (all through `g0f`, each replacing a `rootOverLog` report); 25 run over the
  interpreted runners' 300 s inside `routeExpr4` (ADR 0008's `integrateExpr`), 2 have no
  certificate (1714, 3982). Before: 0 of 71. **Compiled** (the lead's Q1): **16 of the 25 finish** within 1,800 s per entry (755–1,114 s; `routeExpr4` verdict `none` on every one); 9 do not (680, 1212–1215, 1218, 1219, 1221, 1833). §4a.
- **Cost:** stage RF-1 (definitions and statements verbatim, statement check with its negative
  control, `Test/` file) and RF-2 (producer wiring from `toG0F`'s input, routed runner and
  `routecheck` family, results, README, build log); caps 1.5 + 1.5 days, **950–1,200 Lean lines**
  (the draft is 517 lines; tests 302 lines, 819 together, 69 `#guard`s) + Python 250–400.

## 1. Context and decision

ADR 0031 built `runG0F` standalone; its routing was deferred to "a follow-up amendment" (the lead's
answer 2, 2026-11-15). The 71 genus-0 entries are reports through every routed entry point today
(the spike's check: 46 `report rootOverLog`, 25 over the 300 s limit in `integrateExpr`).

- **A new run, not an edit of `routeExpr4`:** `routeExpr4`'s RR1–RR14 are signed off; a wrapper
  keeps them and states its own conservativity (RF6–RF8a), as amendment R did for `routeExpr3`.
- **The trigger is an allowlist (v2, review H-1):** G0-F may replace only a `rootOverLog` report,
  ADR 0008's "a root over a log tower: not handled" diagnosis, the kind every measured G0-F answer
  replaces (§4). Any other `routeExpr4` answer is kept (RF8a): an `undefined` report (a proved
  diagnosis that `e` is defined in no structure; v1 overwrote it), the other report kinds,
  `unknown` with its cited questions, `invalidTower`, `failed`, and every verdict. A `rootOverLog`
  report has no verdict (`verdict_of_rootOverLog4`), so RF6 is a corollary.
- **The translation (RF1) is syntactic.** `exp(c·log a)` (the sugar's radical, `radNode?`'s form)
  with `den c ≥ 2` becomes `root i ^ num c`, node `i` keyed by **the radicand as written** and
  `den c` (the lead's answer 1: node identity is syntactic, normalization later with a checked
  witness); `den c = 1` is an integer power; `x`, rationals, `+`, `·`, `−`, `⁻¹` and integer
  powers translate as themselves; **every other `exp` or `log` is refused**, and so is an input
  with no radical (rational integrands are v1's, through `routeExpr4`). Inner radicals become
  nodes before the node whose radicand contains them, so `checkG0F`'s `refs ≤ i` holds by
  construction. `r¹` is written `r` and `r⁻¹` `r⁻¹`, as the producer writes them.
- **The meaning on `g0f` (RF4)** is stated in the router's terms: the integrand `e` read in `S` at
  `X` has an elementary integral, and every realization of `toG0F e` that reads `x` as `X` and the
  integrand as `e`'s value satisfies ADR 0031's D7. RF10 shows such a realization exists whenever
  `e` is defined in `S`: node `i` with key `(a, q)` is `E((1/q)·Lg a)`, a `q`-th root of `a`
  (`(1/q)·Lg a ∈ A` by Bézout from `c·Lg a ∈ A` and `Lg a ∈ A`, amendment R's `inv_den_mem`). **So
  the quantifier is never vacuous on a defined input; but that any structure defines `e` is not
  proved for the 44** (v2, review M-2). `ExpLog`'s `P` is torsion-free, so an input such as
  `x^{1/3}·(−x)^{1/3}` is defined in no structure; there RF11–RF14 say nothing, and `routeExpr5`
  can answer `g0f integral` (true of G0-F's own meaning, which reads every root). ADR 0030's
  `modelCheck` with its canonical certificate, the existing model route, accepts single quadratic
  radicals only and none of the 71 (`modelCheck e (canonCert e) = false` on all 71; `true` on the
  controls `x·√(x+1)` and `eHi`). The model for G0-F's class is the named follow-up **NV-G0F**,
  stated in RF14's docstring. **The syntactic refusal of `a`/`−a` radicand pairs** (review M-2(c))
  was considered and not adopted: the sugar writes `1 − x` and `x − 1` as unrelated terms, so it
  would catch `x`/`−x` only, and it would add a definition to sign off for a partial guard; NV-G0F
  is the fix. None of the 44 has radicands whose ratio is a negative constant (checked by eye by
  the reviewer and by us; not a proof).
- **Producers (rule 9c):** `routeExpr5` takes `routeExpr4`'s producers and **one more,
  `prF : G0FInput → Option G0FCert`** (the lead's answer 2; G0-F's certificates: witnesses,
  checked by `checkG0F`). The input `prF` sees is `toG0F e`, computed from `e` (RF9). A producer
  can only make `runG0F` refuse (no certificate, or a rejected one), which gives `routeExpr4`'s
  answer back (RF8); it cannot choose the input, and any passing certificate gives `integral`
  (S7), so the verdict does not depend on which one (RF14 with `hmod`).

## 2. Definitions and statements (Lean text: Appendix A)

| id | name | content | status |
|---|---|---|---|
| RF1 | `toG0F` (`trF`, `nodeOf`, `zp`) | the syntactic translation `Expr → Option G0FInput` | for sign-off |
| RF2 | `Routed5` | `base (r : Routed4 e)` or `g0f (inp) (r : G0FResult inp)` | for sign-off |
| RF2b | `rootOverLog4` | `routeExpr4`'s answer is ADR 0008's report of kind `rootOverLog` (v2) | for sign-off |
| RF3 | `routeExpr5` | `routeExpr4` first; only on a `rootOverLog` report, `toG0F e` then `runG0F prF`; no translation or a refusal gives `routeExpr4`'s answer back | for sign-off |
| RF4 | `Routed5.Holds` | `routeExpr4`'s meaning on `base`; on `g0f`, `HasElementaryIntegral L (e.eval S X)` and D7 in every realization reading `X` and `e`'s value | for sign-off |
| RF5 | `Routed5.verdict` | `routeExpr4`'s on `base`; `integral` / none on `g0f` | for sign-off |
| RF6 | `routeExpr5_base_of_verdict` | conservativity | proved |
| RF7 | `routeExpr5_verdict_of` | no answer lost, no flip (same producers) | proved |
| RF8 | `routeExpr5_base_of_none`, `routeExpr5_base_of_refused` | the fall-backs | proved |
| RF8a | `routeExpr5_base_of_not_rootOverLog` | the allowlist: any other `routeExpr4` answer is kept (v2) | proved |
| RF9 | `routeExpr5_g0f` | provenance: after a `rootOverLog` report (no verdict), `inp = toG0F e`, `r = runG0F prF inp`, an `integral` with the producer's checked certificate | proved |
| RF10 | `exists_reads` | the bridge: a realization of `toG0F e` reading `X` and `e`'s value, under E2E's hypotheses | proved |
| RF11 | `routeExpr5_sound` | every answer holds (RF4) under E2E's hypotheses | proved |
| RF12 | `routeExpr5_integral` | a `true` verdict is an elementary integral (W8b's form) | proved |
| RF13 | `verdict5_false_holds` | a `false` verdict that holds excludes one (W8c's form; `g0f` is never `false`) | proved |
| RF14 | `routed5_no_flip` | no `true`/`false` pair from two runs, any producers (G0-F's included), with `hmod` (W8d's form; `hmod` on the corpus: NV-G0F) | proved |

Helpers (proved, not for sign-off): `verdict_of_rootOverLog4`, `rOf`, `WF`, `getD_of_prefix`,
`evalL_zp`, `rad_value`, `nodeOf_spec`, `trF_spec` (the translation reads `e`: the invariant
behind RF10), `base_eq`.

## 3. Pre-sign-off checklist (CLAUDE.md), re-run on draft v3

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `pr`, `pr2` | `routeExpr4` (passed through unchanged) | witnesses (ADR 0014/0017's producers) |
| `prF` | `runG0F` | witness: G0-F's certificate, checked by `checkG0F` (ADR 0031 D4) |
| `e` | `routeExpr5`, `routeExpr4`, `toG0F` | problem data |
| the G0-F input `inp` | `runG0F` | computed from `e` by `toG0F` (RF1); RF9 states it |
| the allowlist's report kind | `routeExpr5` | computed from `e` by `routeExpr4` (ADR 0008's checked report) |

No problem data is supplied.

### 2. Degenerate settings (machine-checked in Appendix B unless stated)

| setting | outcome | check |
|---|---|---|
| `routeExpr4` answers `undefined` and a certificate passes (`√(x−x)`, `√0` with `cU1`) (v2, H-1) | `routeExpr4`'s `undefined` report kept, no verdict | `#guard`s; RF8a |
| `routeExpr4` has a verdict through a producer, and G0-F would answer too: ADR 0014's G0 (`x·√(x+1)`), ADR 0017's Sq (`√(1−x)·√(x+1)`, v2 M-1) | `routeExpr4`'s answer **and route** kept | `#guard`s with `checkG0F` true beside them (item 11); RF6, RF7 |
| `routeExpr4` has a producer-backed verdict through ADR 0024's normalized Hyp route (`eHn`, `eHi`) | kept, verdict and route; G0-F could not answer (the integrand lies outside `ℚ(x)` on a genus-1 curve) | `#guard`s (regression); RF6, RF7 |
| a zero radical coefficient answered through a producer route (`√P − √P` on normalized Hyp, HypB, HypK; `√a − √a` on G0K) (v3, M-1′) | the route kept; G0-F certifies the input and answers when the route's producer is absent | `#guard`s; RF6, RF7 |
| no certificate (`prF = none`) | `routeExpr4`'s answer | `#guard`; RF8 |
| forgeries near the honest certificate (`X + 1`, `W + 1`, `F`'s constant term `+ 1`) | refused, `routeExpr4`'s answer | `#guard`s; RF8 (item 12) |
| cross-input certificates (`cA` on `x·√(x+2)`, on `√(x+1)`); degenerate ones (empty, a zero factor, `0·X`) (v2, N-1) | refused | `#guard`s |
| harmless variants of the honest certificate (trailing zeros in `F` and the coordinate; a duplicated factor) | accepted (the same curve and map) | `#guard`s |
| no translation (`e = x`; `exp`, `log`, `exp(c·u)` with `u` not a log) | `routeExpr4`'s answer | `#guard`s; RF8 |
| no radical (a rational integrand; `exp(2·log x)`, `exp(0·log x)`) | no input | `#guard`s |
| the same radical twice; another index on the same radicand, in both orders (v2, L-3); the same radicand written differently | one node; two nodes `[2, 3]`, `[2, 4]`; two nodes (syntactic) | `#guard`s |
| nested radicals | the inner node first, named by the outer base | `#guard` |
| negative exponents `−3/2`, `−1/2` | an inverse | `#guard`s |
| an input defined in no structure but reported `rootOverLog` (`x^{1/3}·(−x)^{1/3}`) | answered `g0f integral` (G0-F's meaning); RF11–RF14 do not apply | stated (M-2; NV-G0F) |
| characteristic `p`, zero derivation, constant inputs | inherited: RF11's hypotheses are E2E's; RF10 needs `X′ = 1` (so `X` is transcendental, `exists_base`) | RF10, RF11 |

### 3. Honest-input controls

- The `g0f` exit: `x·√(x+1)` with empty `pr`, `pr2` is answered `g0f integral` (`routeExpr4`
  reports `rootOverLog` there, `#guard`); in the corpus, every entry with a certificate whose
  `routeExpr4` run returns is answered (§4).
- The fall-backs: `e = x` (answered by `integrateExpr`) keeps its `integral`.

### 4. No unstated signatures

Every definition has a stated role and every claim a statement (RF6–RF14).

### 5. Path coverage

`routeExpr5` has four exits: `base` when `routeExpr4`'s answer is not a `rootOverLog` report (RF8a,
with RF6 for verdicts), `base` after no translation (RF8), `base` after a refusal (RF8), and `g0f`
(RF9–RF11). End-to-end on the target class: `x·√(x+1)` flows through `routeExpr4` (a `rootOverLog`
report), `toG0F`, `runG0F` with the producer's certificate, to a `g0f integral` (Appendix B); the
corpus run does the same on 44 entries (§4).

### 6. Stand-ins

None. The certificates in Appendix B are the producer's output for exactly `toG0F e` (witnesses).

### 7. Failure-site table

| failure site | what goes wrong | excluded by |
|---|---|---|
| a `routeExpr4` verdict replaced by a G0-F answer | an answer lost or flipped | `routeExpr5_base_of_verdict`, `routeExpr5_verdict_of` |
| a producer-backed `routeExpr4` answer dropped or rerouted (checklist item 11) | a producer's answer lost | `routeExpr5_base_of_verdict`; Appendix B's item-11 guards (G0, Sq, with honest certificates) |
| a `runG0F` refusal surfacing as the run's answer | a report lost | `routeExpr5_base_of_refused`, `routeExpr5_g0f` |
| an input `toG0F` cannot translate reaching `runG0F` | an answer about another problem | `routeExpr5_base_of_none`, `routeExpr5_g0f` |
| a G0-F answer on an input not computed from `e`, or with an unchecked certificate | rule 9c | `routeExpr5_g0f` |
| a translation that does not mean `e` (wrong node, wrong power, a dropped subterm) | unsound | `trF_spec`, `exists_reads` |
| a realization quantifier that is empty, so the `g0f` meaning holds vacuously on a defined input | a vacuous claim | `exists_reads` |
| a no-verdict answer with content (an `undefined` or other report kind, cited questions, `invalidTower`) overwritten (v2, H-1) | a diagnosis lost | `routeExpr5_base_of_not_rootOverLog`; Appendix B's guards on the two undefined reports; stop triggers T4, T6 |
| a wrong G0-F answer reaching the user | unsound | `routeExpr5_sound` |
| two runs disagreeing (any producers) | a flip across runs | `routed5_no_flip` |

`python3 scripts/check_failure_sites.py <this file> --section "7. Failure-site table" --draft
~/scratch/adr31r/Draft.lean`: 10 rows ok, "failure-site check passed", exit 0.

### 8. Mutation table (shared harness `scripts/mutate_common.py`, spec `notes/decisions/0031R-mutants.json`)

`python3 scripts/mutate_common.py notes/decisions/0031R-mutants.json --root .` (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 conservativity dropped: G0-F asked on every answer: 10 #guard failures, 0 other errors -> caught
M2 a refusal answered as g0f: 10 #guard failures, 0 other errors -> caught
M13 allowlist dropped: any no-verdict answer replaced (v2, review H-1): 4 #guard failures, 0 other errors -> caught
M14 allowlist widened to undefined reports (v2, review H-1): 4 #guard failures, 0 other errors -> caught
MA G0-F asked after a true verdict (review): 6 #guard failures, 0 other errors -> caught
MB G0-F asked after a normalized-Hyp integral (review): 1 #guard failures, 0 other errors -> caught
MC G0-F asked after any normalized-Hyp answer (review): 1 #guard failures, 0 other errors -> caught
MD G0-F asked after an ADR 0014 G0 answer (review): 1 #guard failures, 0 other errors -> caught
MS G0-F asked after an Sq answer (v2, review M-1): 1 #guard failures, 0 other errors -> caught
MG node key: radicand only when q = 4 (review L-3): 1 #guard failures, 0 other errors -> caught
M3 no node reuse: 7 #guard failures, 0 other errors -> caught
M4 node key without q: 2 #guard failures, 0 other errors -> caught
M5 integer power made a node: 2 #guard failures, 2 other errors -> caught
M6 negative power not inverted: 1 #guard failures, 0 other errors -> caught
M7 no-node guard dropped: 4 #guard failures, 0 other errors -> caught
M8 other exp/log forms accepted: 2 #guard failures, 25 other errors -> caught
M9 g0f verdict false: 1 #guard failures, 0 other errors -> caught
M10 new node's index q fixed to 2: 2 #guard failures, 0 other errors -> caught
M11 radical numerator dropped: 2 #guard failures, 2 other errors -> caught
M12 r^-1 read as r: 1 #guard failures, 0 other errors -> caught
MHB G0-F asked after a HypB answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
MHK G0-F asked after a HypK answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
MGK G0-F asked after a G0K answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
summary: 23 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
```

v1: M12 survived the first run (no test used the exponent `−1/q`); a guard was added. v2 added
M13, M14 (H-1), the review's MA–MD and MG, and MS (M-1); MB, MC were then argued equivalent, which
the re-review refuted (M-1′). v3 adds the zero-coefficient guards, which catch MB, MC and the new
MHB, MHK, MGK; nothing is argued equivalent. The review's MF (RF4's meaning weakened to `True`) is not in the
spec: no `#guard` can see a `Prop`; RF-1's verbatim statement check pins RF4 (N-2). Proved lemmas
are `sorry`'d (rule 3), except `trF_spec`, a term-mode recursion the harness cannot `sorry`;
mutants that break it show as "other errors", never as caught.

### 9. Corpus reach, through the Lean entry point

See §4 and §4a.

### 10. Item 11 per producer route (v2, review M-1; v3, re-review M-1′)

**The argument (v3):** a route can have an input on which G0-F could also answer only where the
integrand lies in G0-F's reach. For the routes below, **no input whose integrand lies outside
`ℚ(x)`** has a passing certificate (the curve has genus `≥ 1`, or is a conic without a rational
point); inside `ℚ(x)` (a zero radical coefficient) every route can answer and G0-F certifies, so
each route has a guard there.

| route | guard: the route answers through its producer, G0-F's certificate passes (`#guard checkG0F`), `routeExpr5` keeps the route | outside `ℚ(x)` | measured |
|---|---|---|---|
| ADR 0014 G0 | `x·√(x+1)` (MD caught) | genus 0 over ℚ: G0-F certifies (the guard itself) | – |
| ADR 0017 Sq | `√(1−x)·√(x+1)` (`Test/Route2Sq01.lean`, Rubi 1661; MS caught) | genus 0: G0-F certifies (the guard itself) | 40 of the first 40 recorded `integral` inputs certified |
| ADR 0024 normalized Hyp | `√aN − √aN` (the re-review's `eZn2`; MB, MC caught) | none: `checkCurve` needs `P` squarefree of degree `≥ 3`, genus `≥ 1` (invariant under constant extension) | `eHn`, `eHi` refused |
| ADR 0017 HypB | `√(x³+1) − √(x³+1)` (MHB caught) | none: genus `≥ 1`, as above | 0 of 74 certified |
| ADR 0017 HypK | the same input, over `ℚ(√2)` (MHK caught) | none: genus `≥ 1`, as above | 0 of 45 certified |
| ADR 0012/0017 G0K | `√a − √a`, `a = −4x² − 9`, over `ℚ(i)` (MGK caught) | none: a conic without a rational point has no ℚ-parametrization, so no certificate passes (S3/S4 would give `ℚ(x, w) ≅ ℚ(s)`) | 0 of 122 certified |
| ADR 0010 `sub` | none needed: its problems live over an `exp`/`log` atom `θ₀`, which `toG0F` refuses | – | 0 of the 50 recorded `sub`/`g0` inputs in `Test/RouteCorpus*` translate |

Measurement (`~/scratch/adr31r/m1_scan.py`, `m1_cert.py`, `m1_cert_rest.py`): `toG0F e` printed by
Lean for every recorded routed `integral` guard in `Test/`, then the producer (120 s, 6 GB per
entry); the zero-coefficient guards were built by hand (`~/scratch/adr31r/m1b/`). For a `false`
verdict no guard can catch an override: G0-F is sound, so there is no passing certificate there
(review M-1).

### 11. Non-vacuous negative controls (item 12)

The forgeries differ from a passing certificate in one field each, and the honest one passes
(`#guard checkG0F inpA cA`); `cU1` passes `checkG0F` on the `undefined` inputs, so the H-1 guards
test the allowlist, not a refusal. The empty and zero certificates are degenerate inputs (rule 9b),
not counted as item-12 controls.

## 4. Corpus reach (checklist item 9)

**The measurement** (`~/scratch/adr31r/reach.py`, through Lean, under the gate lock):
1. Each of the 71 genus-0 entries (`corpus/g0f_entries.json`): its sympy text from
   `corpus/hyp_results.json`, through ADR 0008's sugar (`make_expcorpus.sugar_tree`), parsed in
   Lean (a copy of `Scripts/ExpCorpus`'s `parseSugar`, then `Risch.Build.desugar`): the router's
   own `e`.
2. Lean prints `toG0F e` for every entry (no integration): **71 of 71 translate**.
3. The producer (`scripts/g0f_producer.py`'s algebra and parametrization) certifies **exactly the
   printed input**, one child process per entry under `proclimit` (600 s, 6 GB): 68 produced; 1833
   refused (out of scope), 1714 over 600 s, 3982 over 6 GB (as ADR 0031's own run).
4. One Lean file per entry under `proclimit` (300 s, the routed runners' limit; 6 GB), 4 at a time:
   `routeExpr4`'s verdict and `routeExpr5`'s answer, with empty `pr`, `pr2` and the certificate.

**Result:**

| outcome | entries |
|---|---|
| `g0f integral` (`routeExpr4`: no verdict, a `report`) | **44** |
| over 300 s inside `routeExpr4` (ADR 0008's `integrateExpr`) | 25 (24 with a certificate, and 1833) |
| `base report` (no certificate: 1714, 3982) | 2 |

- **The 44 are exactly the entries the spike's router check saw return** (46 `report rootOverLog`
  in its run, minus 1714 and 3982); the 25 are exactly its 25 over 300 s: 680; 1212–1215, 1218, 1219, 1221;
  1371–1379 and 1386–1392; 1833.
- **What each `g0f` answer replaces** (`reach_kind.py`, a second pass over the 44; v2 records the
  report kind, review L-2; run without the lock at `nice 19`): **44 of 44 a `report` of kind
  `rootOverLog`**, so v2's allowlist (RF2b) keeps all 44; none replaces an `unknown`,
  `invalidTower`, `undefined` or `failed` answer.
- **Times** (correctness of the classification depends on them, so the run took the lock): per
  answered entry 4.8–160.9 s (median 78 s) wall, of which `routeExpr4` 37 s median (78 s max) and
  `routeExpr5`'s own call the same again (the measured draft recomputed `routeExpr4`; v1's final draft
  binds it once with `let`, which changes no value; the times are from before that, review L-1); peak 4,767 MB.
- **Producers:** the run used empty `pr`, `pr2`. The spike's check ran the same 71 through
  `routeExpr2` with every applicable producer: 0 verdicts; ADR 0024's normalized route and G0X
  (`routeExpr3`, `routeExpr4`) do not apply to them (no `toXY` problem; no exponential). A real
  producer could only add `routeExpr4` verdicts, which RF6 keeps.
- **Before this amendment:** 0 of the 71 answered through any routed entry point.

## 4a. The 25 over 300 s, compiled (the lead's Q1, review L-1)

**The measurement** (`~/scratch/adr31r/mk_chunk.py`, `compiled25.py`): a `routecheck` chunk, in the
scratch worktree only (never committed; removed after), with one check per entry computing only
`routeExpr4 pr0 pr20 e`'s verdict, compiled; each entry run alone (`routecheck --only G5:<line>`)
under `proclimit` (1,800 s, six times the interpreted runners' 300 s; 6 GB). Control:
`routecheck --only R4:R-log-225` passes. **A correctness run** (does it finish, what does it answer):
the first 20 entries ran under the gate lock, the last 5 without it at `nice 19` (the lead,
2026-11-16: such runs never take the lock), so the times are indicative, not measurements.

| entry | compiled `routeExpr4` | seconds | answer |
|---|---|---|---|
| 680 | over 1,800 s | 1,800.1 | – |
| 1212 | over 1,800 s | 1,800.2 | – |
| 1213 | over 1,800 s | 1,800.1 | – |
| 1214 | over 1,800 s | 1,800.2 | – |
| 1215 | over 1,800 s | 1,800.1 | – |
| 1218 | over 1,800 s | 1,800.2 | – |
| 1219 | over 1,800 s | 1,800.2 | – |
| 1221 | over 1,800 s | 1,800.2 | – |
| 1371 | finishes | 1,028.8 | v4 none |
| 1372 | finishes | 1,026.4 | v4 none |
| 1373 | finishes | 755.5 | v4 none |
| 1374 | finishes | 757.8 | v4 none |
| 1375 | finishes | 1,026.7 | v4 none |
| 1376 | finishes | 1,100.0 | v4 none |
| 1377 | finishes | 1,106.8 | v4 none |
| 1378 | finishes | 1,104.7 | v4 none |
| 1379 | finishes | 1,113.6 | v4 none |
| 1386 | finishes | 1,106.9 | v4 none |
| 1387 | finishes | 1,026.9 | v4 none |
| 1388 | finishes | 756.2 | v4 none |
| 1389 | finishes | 757.0 | v4 none |
| 1390 | finishes | 1,038.7 | v4 none |
| 1391 | finishes | 1,041.4 | v4 none |
| 1392 | finishes | 1,030.4 | v4 none |
| 1833 | over 1,800 s | 1,800.2 | – |

- **16 of 25 finish** (755–1,114 s, peak 86 MB), all with no verdict: each is one of the 24 that
  G0-F certifies, so with a runner limit above ~19 minutes `routeExpr5` would reach **up to 60 of
  71** (44 + 16), subject to the report kind on the 16 (not measured here; RF-2's runner records it
  and stop trigger T4 applies).
- **9 do not finish in 30 minutes** (680, 1212–1215, 1218, 1219, 1221; and 1833, out of scope).
- **For the lead's Q1 revisit:** most finish compiled, so by the lead's rule the order stands. The
  cost is the runner's limit: RF-2's `R5` family needs a per-entry limit of about 20 minutes for
  these 16 (amendment R's `R4` entries take seconds).

## 5. Stages, caps and stop triggers (*our guesses*)

| stage | content | cap |
|---|---|---|
| RF-1 | RF1–RF5 (with RF2b) verbatim in `Risch/G0F/Route.lean`; RF6–RF14 and helpers; `Test/Adr31RStatements.lean`, which restates **RF1–RF5 and RF2b verbatim** (RF4's quantifier included: the review's MF is caught only there, N-2) with RF6–RF14, and its negative control; `Test/G0FRouteChecks.lean` (Appendix B) | 1.5 days |
| RF-2 | the producer from `toG0F`'s printed input (`scripts/g0f_producer.py`), the routed runner (`R5` family of `routecheck`, as amendment R's `R4`, with a per-entry limit that admits the compiled times of §4a), `corpus/route5_results.json`, README, build log | 1.5 days |

**Estimate:** 950–1,200 Lean lines (v1 said 600–900, v2 800–1,100; the draft and tests are already
517 lines; tests 302 lines, 819 together, 69 `#guard`s, and `Test/Adr31Statements.lean` was 198 lines, `Test/Adr28RStatements.lean` 184).

Stop triggers:
- T1: a forgery passes (a `g0f` answer with a rejected certificate, or on an input not `toG0F e`);
- T2: a definition change needed after sign-off;
- T3: a `Test/` file over 300 s or 6 GB;
- T4: a `g0f` answer replacing anything but a `rootOverLog` report, or a `routeExpr4` verdict
  changed, in the routed run (the report kind read by the runner; v2, L-2);
- T5: routed reach below 44 on the same machine and limits;
- **T6 (v2, H-1; v3, re-review N-1′):** a `g0f` answer on an input whose `routeExpr4` answer is an
  `undefined` report. RF8a makes this impossible by construction; T6 is its check in the routed run.

## 6. Questions for the lead

Answered (2026-11-16; above). Q1's revisit, on §4a's data: most of the 25 finish compiled, so the
order stands (the lead's rule), and RF-2's runner gets a per-entry limit of about 20 minutes (the
lead, 2026-11-16).

## 7. Open follow-ups

- **NV-G0F: a model for G0-F's class (accepted by the lead, 2026-11-16, as a stated gap).** Every
  routed `g0f` answer's user-facing statement (RF11–RF14) assumes a structure in which `e` is
  defined; that one exists is not proved for any of the 44 (§1; RF14's docstring). Plan, either:
  - **extend ADR 0030's model checker** beyond single square roots: `modelCheck`'s visit
    annotations for several radicals and higher indices (its root symbols already carry relations
    `(N, k)`), with a canonical certificate for `toG0F`'s class, so that `modelCheck e (canonCert
    e) = true` on the 44 and ADR 0030's L2 gives `hmod`; or
  - **a G0-F model theorem**: from S10's realization (`exists_g0fRealization`, the nodes adjoined
    as splitting fields) build an `ExpLog` structure (`E`, `Lg` on the radicands' subgroup) in which
    `e` is defined, on a checkable condition (e.g. the radicands multiplicatively independent modulo
    constants and positive in an ordering), and discharge `hmod` from it.
  Until then, `g0f` answers are reported with this condition.
- **Normalization of radicands** with a checked witness (the lead's answer 1 to ADR 0031).
- **The 9 entries that do not finish** compiled in 30 minutes (§4a): ADR 0008's `integrateExpr`
  cost, not G0-F's.

## 8. Build log (RF-1, RF-2; branch `adr31r-build`, 2026-11-16)

- **RF-1.** `Risch/G0F/Route.lean` is Appendix A verbatim (521 lines: the draft's 517 plus its
  imports), imported from `Risch.lean`; every statement proved, standard axioms only
  (`check_axioms.sh`). `Test/G0FRouteChecks.lean` is Appendix B: **69** `#guard`s, 15.3 s,
  4.0 GB (the commit `adr31r-build`'s RF-1 message says 59 in error; it is pushed and left
  as is). `Test/Adr31RStatements.lean` (278 lines, 3.8 s) restates RF6–RF14 and RF8a verbatim
  with `type_of%` rfl and `#same_binders`, and pins RF1–RF5 and RF2b (RF4's quantifier included)
  by `rfl`; its negative control `scripts/test_adr31R_statements.py` (2 positive controls, 17
  negative, all pass) is not yet a `fullsuite.sh` step (trust base: awaits the lead's sign-off).
  Lemma map: `RISCH-0031-1`. Lean lines: 521 + 307 + 278 = **1,106**, inside §5's 950–1,200.
- **RF-2.** `scripts/g0f_producer.py`/`g0f_produce_one.py --input` certify exactly `toG0F e` as
  Lean prints it. `scripts/run_route5_corpus.py` (no gate lock, `nice 19`, 6 jobs, per-entry
  limit 1,200 s; `--selftest`: 6 negative controls rejected) runs each of the 71 entries alone
  through the compiled `routecheck` (`R5:<id>`). Result (`corpus/ROUTE5_RESULTS.md`):
  **51 of 71 `g0f integral`**, 2 `base report rootOverLog` (the producer found no certificate:
  out of memory on 3982, over its 600 s on 1714; `runG0F` then refuses and RF8 gives
  `routeExpr4`'s report), **18 over 1,200 s** (`routeExpr4`'s cost, before G0-F runs). No stop
  trigger fired: every `g0f` answer replaced a `rootOverLog` report (T4, T6), none was a refusal
  or lacked a certificate (T1), reach 51 ≥ 44 (T5).
  - Of §4a's 25 slow entries, 7 finish here (929–1,199 s). §4a had 16 finishing in 755–1,114 s;
    9 of those 16 ran over 1,200 s here, under the load of 6 concurrent runs at `nice 19` on a
    shared machine. The times are indicative; a quieter run would likely answer more of the 16.
  - `routecheck` gains the R5 family for the **46 entries that finish within 600 s** (all under
    25 s here); the 7 slow `g0f` answers are checked by the runner only (CI's step has a
    30-minute limit). `--prefix R5:` passed every one; `--wrong` failed every one. The Sq, R3 and
    R4 families are unchanged (369, 4, 260).
- **NV-G0F** (§7) still holds: every `g0f` answer's user-facing statement is conditional on an
  unproved model, and the README says so.

## Appendix A: the draft (`Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0031 amendment R (draft): routing G0-F into the user-facing run

Appendix A of `notes/decisions/0031-amendment-R-routing.md` (draft). Ids `RF1`–`RF14`.

* RF1 `toG0F`: the syntactic translation `Expr → G0FInput` (definition for sign-off).
* RF2–RF5: `Routed5`, `routeExpr5` (`routeExpr4` first; only where it has no verdict, `toG0F`,
  then `runG0F prF`; a refusal gives `routeExpr4`'s answer back), its meaning and verdict.
* RF6–RF14: statements.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F.Route

open Risch Risch.Build Risch.NLM Risch.G0F Risch.Route
open scoped Differential

universe u

/-! ## RF1: the translation -/

/-- The translation's state: each node's key (the radicand as written in `e`, and `q`), and the
nodes so far. -/
abbrev TrS := List (Expr × ℕ) × List Node

/-- `r^k` for an integer `k`: `r` for `k = 1`, `r⁻¹` for `k = −1`, else `r^k` or `(r^|k|)⁻¹`. -/
def zp (r : RExpr) (k : ℤ) : RExpr :=
  if k = 1 then r else if k = -1 then .inv r
  else if 0 ≤ k then .pow r k.toNat else .inv (.pow r k.natAbs)

/-- The node for radicand `a` (translated as `b`) and index `q`: an existing node with the same
key, or a new one appended. **Syntactic identity** (the lead's answer 1, 2026-11-15). -/
def nodeOf (a : Expr) (b : RExpr) (q : ℕ) : StateT TrS Option ℕ := fun s =>
  match s.1.findIdx? (· == (a, q)) with
  | some i => some (i, s)
  | none => some (s.1.length, (s.1 ++ [(a, q)], s.2 ++ [⟨b, q⟩]))

/-- **RF1a.** The term translation: `x`, rationals, `+`, `·`, `−`, `⁻¹`, integer powers; the
radical `exp(c·log a)` (`radNode?`'s form) as `root i ^ num c` with node `(a, den c)` when
`den c ≥ 2`, as `a ^ num c` when `den c = 1`. Every other `exp` or `log` is refused. -/
def trF : Expr → StateT TrS Option RExpr
  | .x => pure .x
  | .rat q => pure (.rat q)
  | .add a b => do let u ← trF a; let v ← trF b; pure (.add u v)
  | .mul a b => do let u ← trF a; let v ← trF b; pure (.mul u v)
  | .neg a => do let u ← trF a; pure (.neg u)
  | .inv a => do let u ← trF a; pure (.inv u)
  | .zpow a k => do let u ← trF a; pure (zp u k)
  | .exp (.mul (.rat c) (.log a)) => do
    let u ← trF a
    if c.den = 1 then pure (zp u c.num)
    else do
      let i ← nodeOf a u c.den
      pure (zp (.root i) c.num)
  | _ => failure

/-- **RF1. `toG0F`**: `e` as a G0-F input, computed from `e` alone (rule 9c); `none` outside the
class, or when `e` has no radical (rational integrands are v1's, through `routeExpr4`). -/
def toG0F (e : Expr) : Option G0FInput :=
  match (trF e).run ([], []) with
  | some (f, (_, ns)) => if ns.isEmpty then none else some ⟨ns, f⟩
  | none => none

/-! ## RF2–RF5: the run -/

/-- **RF2.** The answer of the extended run: `routeExpr4`'s (`base`), or `runG0F`'s on `toG0F e`. -/
inductive Routed5 (e : Expr) where
  | base (r : Routed4 e)
  | g0f (inp : G0FInput) (r : G0FResult inp)

/-- G0-F's producer (untrusted; its certificates are checked by `checkG0F`). -/
abbrev ProducerF := G0FInput → Option G0FCert

/-- **RF2b (v2, review H-1). The allowlist**: `routeExpr4`'s answer is ADR 0008's checked
report of kind `rootOverLog` (the kind every measured G0-F answer replaces). Only such an answer
may be replaced; every other report kind (`undefined` above all: a proved diagnosis that `e` is
defined nowhere), `unknown` with its cited questions, `invalidTower`, `ran` and every routed answer
is kept. -/
def rootOverLog4 {e : Expr} : Routed4 e → Bool
  | .base (.base (.base (.direct (.report _ o _)))) => decide (o.kind = .rootOverLog)
  | _ => false

/-- **RF3. The run.** `routeExpr4` first; only where its answer is a `rootOverLog` report (RF2b),
`toG0F e` and then `runG0F prF`; no translation or a refusal gives `routeExpr4`'s answer back.
`routeExpr4` is evaluated once (`let`), so a `base` exit does not recompute it. -/
def routeExpr5 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr) : Routed5 e :=
  let r4 := routeExpr4 pr pr2 e
  if rootOverLog4 r4 then
    match toG0F e with
    | none => .base r4
    | some inp =>
      match runG0F prF inp with
      | .refused _ => .base r4
      | r => .g0f inp r
  else .base r4

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **RF4. The meaning**: `routeExpr4`'s on `base`; on `g0f`, the integrand has an elementary
integral, and every realization of `inp` that reads `x` as `X` and the integrand as `e`'s value
satisfies ADR 0031's D7 (the run's certificate holds there). -/
def Routed5.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed5 e → Prop
  | .base r => r.Holds C S X
  | .g0f inp r => HasElementaryIntegral L (e.eval S X) ∧
      ∀ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X → R.srcVal = e.eval S X → r.Holds R

end Meaning

/-- **RF5. The verdict.** -/
def Routed5.verdict {e : Expr} : Routed5 e → Option Bool
  | .base r => r.verdict
  | .g0f _ (.integral ..) => some true
  | .g0f _ (.refused _) => none

/-! ## RF6–RF9: where it acts -/

/-- A `rootOverLog` report has no verdict. -/
lemma verdict_of_rootOverLog4 {e : Expr} (r : Routed4 e) (h : rootOverLog4 r = true) :
    r.verdict = none := by
  unfold rootOverLog4 at h
  split at h
  · rfl
  · cases h

/-- **RF8a (v2, review H-1: the allowlist).** Unless `routeExpr4`'s answer is a `rootOverLog`
report, the extended run is `routeExpr4`'s answer: an `undefined` report, `unknown` with its cited
questions, `invalidTower` and every verdict are kept. -/
theorem routeExpr5_base_of_not_rootOverLog (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (h : rootOverLog4 (routeExpr4 pr pr2 e) = false) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; rw [h]; rfl

/-- **RF6 (conservativity).** Where `routeExpr4` has a verdict, the extended run is its answer. -/
theorem routeExpr5_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {b : Bool} (h : (routeExpr4 pr pr2 e).verdict = some b) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  apply routeExpr5_base_of_not_rootOverLog
  cases hr : rootOverLog4 (routeExpr4 pr pr2 e)
  · rfl
  · rw [verdict_of_rootOverLog4 _ hr] at h; cases h

/-- **RF7 (no answer lost, no flip; same producers).** -/
theorem routeExpr5_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (b : Bool) (h : (routeExpr4 pr pr2 e).verdict = some b) :
    (routeExpr5 pr pr2 prF e).verdict = some b := by
  rw [routeExpr5_base_of_verdict pr pr2 prF e h]; exact h

/-- **RF8 (the fall-backs).** No translation, or a refusal of `runG0F`: `routeExpr4`'s answer. -/
theorem routeExpr5_base_of_none (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (ht : toG0F e = none) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; split <;> simp only [ht]

theorem routeExpr5_base_of_refused (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {inp : G0FInput} (ht : toG0F e = some inp) {why : RefuseReason}
    (hr : runG0F prF inp = .refused why) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; split <;> simp only [ht, hr]

/-- **RF9 (provenance, rule 9c).** A `g0f` answer comes after `routeExpr4` answered a
`rootOverLog` report (RF2b; so no verdict), its input is `toG0F e` (computed from `e` alone), its result is `runG0F prF` on it, and it is an
`integral` whose certificate is the producer's, checked. -/
theorem routeExpr5_g0f (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (inp : G0FInput) (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r) :
    rootOverLog4 (routeExpr4 pr pr2 e) = true ∧ (routeExpr4 pr pr2 e).verdict = none ∧
      toG0F e = some inp ∧ r = runG0F prF inp ∧
      ∃ c hc ics, r = .integral c hc ics ∧ prF inp = some c := by
  unfold routeExpr5 at h
  dsimp only at h
  split at h
  · rename_i hl
    have hv := verdict_of_rootOverLog4 _ hl
    split at h
    · cases h
    · rename_i inp' ht
      split at h
      · cases h
      · rename_i r' hr'
        cases h
        refine ⟨hl, hv, ht, rfl, ?_⟩
        cases hrun : runG0F prF inp with
        | refused w => exact absurd hrun (hr' w)
        | integral c hc ics =>
          exact ⟨c, hc, ics, rfl, (runG0F_integral_eq prF inp hrun).1⟩
  · cases h


/-! ## RF10: the bridge (the router's meaning gives a realization of `toG0F e`) -/

section Bridge

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)

/-- The roots read off `S`: node `i` with key `(a, q)` is `E((1/q)·Lg a)`. -/
noncomputable def rOf (ks : List (Expr × ℕ)) (i : ℕ) : L :=
  S.E ((((ks.getD i (.x, 1)).2 : ℚ)⁻¹ : L) * S.Lg ((ks.getD i (.x, 1)).1.eval S X))

/-- A well-formed state: keys and nodes aligned; each key's radicand defined with value in `P`,
`q ≥ 2`; each node's base reads its radicand's value under every extension of the keys. -/
def WF (s : TrS) : Prop :=
  s.1.length = s.2.length ∧ ∀ i < s.1.length,
    (s.2.getD i default).q = (s.1.getD i (.x, 1)).2 ∧ 2 ≤ (s.1.getD i (.x, 1)).2 ∧
    (s.1.getD i (.x, 1)).1.Defined S X ∧ (s.1.getD i (.x, 1)).1.eval S X ∈ S.P ∧
    (((s.1.getD i (.x, 1)).2 : ℚ)⁻¹ : L) * S.Lg ((s.1.getD i (.x, 1)).1.eval S X) ∈ S.A ∧
    ∀ ks, s.1 <+: ks → (s.2.getD i default).base.evalL X (rOf S X ks) =
      (s.1.getD i (.x, 1)).1.eval S X

lemma getD_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length)
    (d : α) : l₁.getD i d = l₂.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalL_zp (x : L) (r : ℕ → L) (u : RExpr) (k : ℤ) :
    (zp u k).evalL x r = u.evalL x r ^ k := by
  unfold zp
  split
  · rename_i hk; subst hk; simp
  · split
    · rename_i _ hk; subst hk; simp [RExpr.evalL]
    · split
      · rename_i hk; simp only [RExpr.evalL]
        rw [← zpow_natCast, Int.toNat_of_nonneg hk]
      · rename_i hk; simp only [RExpr.evalL]
        rw [← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (by omega), neg_neg]

/-- The value of a radical node: with `c·Lg a ∈ A` and `a ∈ P`, `E(c·Lg a) = (E((1/den c)·Lg a))^{num c}`
and `E((1/q)·Lg a)^q = a` (Bézout: `(1/den c)·Lg a ∈ A`). -/
lemma rad_value [CharZero L] {a : L} (ha : a ∈ S.P) {c : ℚ} (hc : (c : L) * S.Lg a ∈ S.A) :
    ((c.den : ℚ)⁻¹ : L) * S.Lg a ∈ S.A ∧
    S.E ((c : L) * S.Lg a) = S.E (((c.den : ℚ)⁻¹ : L) * S.Lg a) ^ c.num ∧
    S.E (((c.den : ℚ)⁻¹ : L) * S.Lg a) ^ (c.den : ℤ) = a := by
  have hLg : S.Lg a ∈ S.A := S.Lg_mem a ha
  have hB : ((c.den : ℚ))⁻¹ ∈ ratSub S (S.Lg a) :=
    inv_den_mem _ ((mem_ratSub S).mpr hc) ((mem_ratSub S).mpr (by simpa using hLg))
  have hmem : ((((c.den : ℚ))⁻¹ : ℚ) : L) * S.Lg a ∈ S.A := (mem_ratSub S).mp hB
  have hden : ((c.den : ℚ) : L) ≠ 0 := by exact_mod_cast c.den_nz
  refine ⟨by exact_mod_cast hmem, ?_, ?_⟩
  · rw [← E_zsmul S (by exact_mod_cast hmem)]
    congr 1
    rw [← mul_assoc]; congr 1
    conv_lhs => rw [← Rat.num_div_den c]
    push_cast; ring
  · rw [← E_zsmul S (by exact_mod_cast hmem), ← mul_assoc]
    have : ((c.den : ℤ) : L) * (((c.den : ℚ))⁻¹ : L) = 1 := by
      push_cast; exact mul_inv_cancel₀ (by exact_mod_cast c.den_nz)
    rw [this, one_mul, S.E_Lg a ha]

/-- `nodeOf`: an existing key's index, or a new node appended. -/
lemma nodeOf_spec {a : Expr} {b : RExpr} {q : ℕ} {s s' : TrS} {i : ℕ}
    (h : nodeOf a b q s = some (i, s')) :
    (s' = s ∧ i < s.1.length ∧ s.1.getD i (.x, 1) = (a, q)) ∨
    (s' = (s.1 ++ [(a, q)], s.2 ++ [⟨b, q⟩]) ∧ i = s.1.length) := by
  unfold nodeOf at h
  split at h
  · rename_i j hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    refine ⟨rfl, hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    simpa using hget
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right; exact ⟨rfl, rfl⟩

variable [CharZero L]

/-- **The translation reads `e`.** From a well-formed state, `trF e` gives a well-formed state
extending it, and a term that evaluates (under every extension of the keys) to `e`'s value. -/
theorem trF_spec : ∀ (e : Expr) (s : TrS) (u : RExpr) (s' : TrS), trF e s = some (u, s') →
    WF S X s → e.Defined S X →
    WF S X s' ∧ s.1 <+: s'.1 ∧ s.2 <+: s'.2 ∧
      ∀ ks, s'.1 <+: ks → u.evalL X (rOf S X ks) = e.eval S X
  | .x, s, u, s', h, hs, _ => by
    simp only [trF, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, List.prefix_refl _, List.prefix_refl _, fun _ _ => rfl⟩
  | .rat q, s, u, s', h, hs, _ => by
    simp only [trF, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, List.prefix_refl _, List.prefix_refl _, fun _ _ => rfl⟩
  | .add a b, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, ⟨ub, s2⟩, h2, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    obtain ⟨w2, p2, q2, e2⟩ := trF_spec b s1 ub s2 h2 w1 hd.2
    refine ⟨w2, p1.trans p2, q1.trans q2, fun ks hk => ?_⟩
    simp only [RExpr.evalL, Expr.eval]
    rw [e1 ks (p2.trans hk), e2 ks hk]
  | .mul a b, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, ⟨ub, s2⟩, h2, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    obtain ⟨w2, p2, q2, e2⟩ := trF_spec b s1 ub s2 h2 w1 hd.2
    refine ⟨w2, p1.trans p2, q1.trans q2, fun ks hk => ?_⟩
    simp only [RExpr.evalL, Expr.eval]
    rw [e1 ks (p2.trans hk), e2 ks hk]
  | .neg a, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd
    exact ⟨w1, p1, q1, fun ks hk => by simp only [RExpr.evalL, Expr.eval]; rw [e1 ks hk]⟩
  | .inv a, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    exact ⟨w1, p1, q1, fun ks hk => by simp only [RExpr.evalL, Expr.eval]; rw [e1 ks hk]⟩
  | .zpow a k, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    exact ⟨w1, p1, q1, fun ks hk => by rw [evalL_zp, e1 ks hk]; rfl⟩
  | .exp e₀, s, u, s', h, hs, hd => by
    cases e₀ with
    | mul b₀ d₀ =>
      cases b₀ with
      | rat c =>
        cases d₀ with
        | log a =>
          obtain ⟨⟨-, hda, haP⟩, hcA⟩ := hd
          simp only [Expr.eval] at hcA haP ⊢
          obtain ⟨hmem, hval, hpow⟩ := rad_value S haP hcA
          simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
          obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
          obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hda
          split at h3
          · -- `den c = 1`: an integer power
            rename_i hden
            simp only [Option.some.injEq, Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            refine ⟨w1, p1, q1, fun ks hk => ?_⟩
            rw [evalL_zp, e1 ks hk, hval]
            congr 1
            simp only [hden, Nat.cast_one, inv_one, Rat.cast_one, one_mul, Int.cast_one, zpow_one] at hpow ⊢
            exact hpow.symm
          · -- a radical node
            rename_i hden
            simp only [StateT.bind, bind, Option.bind_eq_some_iff] at h3
            obtain ⟨⟨i, s2⟩, hn, h4⟩ := h3
            simp only [StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at h4
            obtain ⟨rfl, rfl⟩ := h4
            have hroot : ∀ ks, s2.1 <+: ks → i < s2.1.length → s2.1.getD i (.x, 1) = (a, c.den) →
                (zp (.root i) c.num).evalL X (rOf S X ks) = S.E ((c : L) * S.Lg (a.eval S X)) := by
              intro ks hk hi hget
              rw [evalL_zp, hval]
              simp only [RExpr.evalL, rOf]
              rw [← getD_of_prefix hk hi, hget]
            rcases nodeOf_spec hn with ⟨rfl, hi, hget⟩ | ⟨rfl, rfl⟩
            · exact ⟨w1, p1, q1, fun ks hk => hroot ks hk hi hget⟩
            · have hlen : s1.1.length < (s1.1 ++ [(a, c.den)]).length := by simp
              have hget : (s1.1 ++ [(a, c.den)]).getD s1.1.length (.x, 1) = (a, c.den) := by simp
              refine ⟨⟨by simp [w1.1], fun j hj => ?_⟩, p1.trans (List.prefix_append _ _),
                q1.trans (List.prefix_append _ _), fun ks hk => hroot ks hk hlen hget⟩
              simp only [List.length_append, List.length_singleton] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · obtain ⟨hq, h2, hD, hP, hA, hb⟩ := w1.2 j hj
                have hj2 : j < s1.2.length := w1.1 ▸ hj
                rw [← getD_of_prefix (List.prefix_append _ _) hj, ← getD_of_prefix (List.prefix_append _ _) hj2]
                exact ⟨hq, h2, hD, hP, hA, fun ks hk => hb ks ((List.prefix_append _ _).trans hk)⟩
              · have hj2 : s1.2.length = s1.1.length := w1.1.symm
                rw [hget]
                have hn2 : (s1.2 ++ [(⟨ua, c.den⟩ : Node)]).getD s1.1.length default = ⟨ua, c.den⟩ := by
                  rw [← hj2]; simp
                rw [hn2]
                refine ⟨rfl, ?_, hda, haP, by simpa using hmem, fun ks hk => e1 ks ((List.prefix_append _ _).trans hk)⟩
                have := c.den_nz; omega
        | _ => simp [trF, failure, StateT.failure] at h
      | _ => simp [trF, failure, StateT.failure] at h
    | _ => simp [trF, failure, StateT.failure] at h
  | .log _, _, _, _, h, _, _ => by simp [trF, failure, StateT.failure] at h

/-- **RF10 (the bridge).** Under E2E's hypotheses, an input in G0-F's class read in `S` at `X`
gives a realization of `toG0F e` reading `x` as `X` and the integrand as `e`'s value: node `i`
with key `(a, q)` is `E((1/q)·Lg a)`, a `q`-th root of `a` (Bézout). -/
theorem exists_reads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hX : X′ = 1) {e : Expr}
    {inp : G0FInput} (ht : toG0F e = some inp) (hdef : e.Defined S X) :
    ∃ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X ∧ R.srcVal = e.eval S X := by
  unfold toG0F at ht
  split at ht
  · rename_i f ks ns hr
    split at ht
    · cases ht
    simp only [Option.some.injEq] at ht
    subst ht
    have hs0 : WF S X ([], []) := ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    obtain ⟨w, -, -, hf⟩ := trF_spec S X e ([], []) f (ks, ns) hr hs0 hdef
    obtain ⟨φ, -, hφ⟩ := exists_base X hX
    refine ⟨⟨φ, by rw [hφ, hX], rOf S X ks, ?_, hconst, hC⟩, hφ, ?_⟩
    · intro i hi
      have hi' : i < ks.length := w.1 ▸ hi
      obtain ⟨hq, h2, -, hP, hA, hb⟩ := w.2 i hi'
      simp only at hq h2 hb ⊢
      rw [hq, hφ, hb ks (List.prefix_refl _)]
      simp only [rOf]
      rw [← E_nsmul S hA, ← mul_assoc]
      have : (((ks.getD i (.x, 1)).2 : ℕ) : L) * ((((ks.getD i (.x, 1)).2 : ℚ))⁻¹ : L) = 1 := by
        push_cast; exact mul_inv_cancel₀ (by exact_mod_cast (by omega : (ks.getD i (.x, 1)).2 ≠ 0))
      rw [this, one_mul, S.E_Lg _ hP]
    · show f.evalL (φ (Lvl.x 0)) (rOf S X ks) = e.eval S X
      rw [hφ]; exact hf ks (List.prefix_refl _)
  · cases ht

end Bridge

/-! ## RF11–RF14: soundness -/

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

lemma base_eq {pr : Producers} {pr2 : Producers2} {prF : ProducerF} {e : Expr} {r : Routed4 e}
    (h : routeExpr5 pr pr2 prF e = .base r) : r = routeExpr4 pr pr2 e := by
  unfold routeExpr5 at h
  dsimp only at h
  split at h
  · split at h
    · injection h with h; exact h.symm
    · split at h
      · injection h with h; exact h.symm
      · cases h
  · injection h with h; exact h.symm

/-- **RF11 (soundness).** Under E2E's hypotheses every answer holds (RF4): amendment R's RR9 on
`base`; ADR 0031's S5 and S6 on `g0f`, through the bridge (RF10). -/
theorem routeExpr5_sound (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr5 pr pr2 prF e).Holds C S X := by
  generalize hr : routeExpr5 pr pr2 prF e = r
  cases r with
  | base r =>
    rw [base_eq hr]
    exact routeExpr4_sound pr pr2 e hconst hC S X hX hgen hdef
  | g0f inp r =>
    obtain ⟨-, -, ht, rfl, c, hc, ics, hrun, -⟩ := routeExpr5_g0f pr pr2 prF e inp _ hr
    haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
    obtain ⟨R, -, hRs⟩ := exists_reads S X hconst hC hX ht hdef
    exact ⟨hRs ▸ runG0F_hasElementaryIntegral prF inp R hrun,
      fun R' _ _ => runG0F_sound prF inp R'⟩

/-- **RF12 (W8b's form).** A `true` verdict is an elementary integral (any constants). -/
theorem routeExpr5_integral (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr5 pr pr2 prF e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have hH := routeExpr5_sound pr pr2 prF e hconst hC S X hX hgen hdef
  generalize hr : routeExpr5 pr pr2 prF e = r at h hH
  cases r with
  | base r =>
    rw [base_eq hr] at h
    exact routeExpr4_integral pr pr2 e hconst hC S X hX hgen hdef h
  | g0f inp r => exact hH.1.anyConstants

/-- **RF13 (W8c's form).** A `false` verdict that holds means no elementary integral (a `g0f`
answer is never `false`: ADR 0031's S7). -/
theorem verdict5_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed5 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict4_false_holds r h hH
  | g0f inp r =>
    cases r with
    | integral c hc ics => simp [Routed5.verdict] at h
    | refused w => simp [Routed5.verdict] at h

end Sound

/-- **RF14 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers, G0-F's
included) on one `e` with a model of E2E's hypotheses.

**Its `hmod` is not discharged on G0-F's corpus (v2, review M-2).** ADR 0030's `modelCheck` with
its canonical certificate accepts single quadratic radicals only, and accepts none of the 71
genus-0 entries (checked: `modelCheck e (canonCert e) = false` on all 71; `true` on the controls
`x·√(x+1)` and `eHi`). Inputs in `toG0F`'s class can be defined in no structure (`P` is
torsion-free: `x^{1/3}·(−x)^{1/3}`), and then RF11–RF14 say nothing about them. **Named follow-up
NV-G0F:** a model certificate for G0-F's class (ADR 0030's checker, multi-radical visits), which
would discharge `hmod` on the answered entries. -/
theorem routed5_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) (prF prF' : ProducerF) :
    ¬ ((routeExpr5 pr pr2 prF e).verdict = some true ∧
      (routeExpr5 pr' pr2' prF' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict5_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr5_sound pr' pr2' prF' e hconst hC S X hX hgen hdef)
    (routeExpr5_integral pr pr2 prF e hconst hC S X hX hgen hdef h₁)

end Risch.G0F.Route
```

## Appendix B: the tests (`Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! ## Appendix B: tests (draft v3), compiled appended to Appendix A -/

namespace Risch.G0F.Route.Tests

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.Hyp CompPoly

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none

/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- The route an answer took. -/
def kind5 {e : Expr} : Routed5 e → String
  | .base (.base (.base (.base (.direct (.report ..))))) => "base report"
  | .base (.base (.base (.base (.g0 ..)))) => "base g0"
  | .base (.base (.hyp _ _ _ _ _ (.integral ..))) => "base norm hyp integral"
  | .base (.base (.hyp _ _ _ _ _ (.notElementary ..))) => "base norm hyp notElementary"
  | .base _ => "base other"
  | .g0f _ (.integral ..) => "g0f integral"
  | .g0f _ (.refused _) => "g0f refused"

/-- The kind of ADR 0008's report under `routeExpr5`'s `base` (v2, review H-1), `-` otherwise. -/
def repKind {e : Expr} : Routed5 e → String
  | .base (.base (.base (.base (.direct (.report _ o _))))) =>
    match o.kind with
    | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
    | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"
  | _ => "-"

/-! ### The translation (RF1) -/

/-- `x·√(x+1)` (the spike's control `ctl:g0-a`). -/
def eA : Expr := .mul .x (rpow (.add .x (.rat 1)) (1/2))
#guard reprStr (toG0F eA) ==
  reprStr (some (⟨[⟨.add .x (.rat 1), 2⟩], .mul .x (.root 0)⟩ : G0FInput))
-- one node per (radicand as written, q): the same radical twice, and another index on the same radicand
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (3/2)))).map (·.nodes.length)) = some 1
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (1/3)))).map (·.nodes.length)) = some 2
-- a radicand written differently is another node (syntactic identity, the lead's answer 1)
#guard ((toG0F (.add (rpow (.add .x (.rat 1)) (1/2)) (rpow (.add (.rat 1) .x) (1/2)))).map
  (·.nodes.length)) = some 2
-- nested: the inner node comes first, and the outer base names it
#guard reprStr (toG0F (rpow (.add .x (rpow .x (1/2))) (1/3))) ==
  reprStr (some (⟨[⟨.x, 2⟩, ⟨.add .x (.root 0), 3⟩], .root 1⟩ : G0FInput))
-- v2 (review L-3): the same radicand under index 2, then 4: two nodes, the second with q = 4
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (1/4)))).map fun i => i.nodes.map (·.q)) = some [2, 4]
-- negative exponent: an inverse
#guard reprStr (toG0F (rpow .x (-3/2))) ==
  reprStr (some (⟨[⟨.x, 2⟩], .inv (.pow (.root 0) 3)⟩ : G0FInput))
-- exponent −1/q: the inverse of the root
#guard reprStr (toG0F (rpow .x (-1/2))) ==
  reprStr (some (⟨[⟨.x, 2⟩], .inv (.root 0)⟩ : G0FInput))
-- degenerate: an integer power `exp(2·log x)` is no node; with no node at all, no input
#guard (toG0F (rpow .x 2)).isNone
#guard (toG0F (rpow .x 0)).isNone
#guard (toG0F (.inv (.add .x (.rat 1)))).isNone
-- outside the class: exp, log, exp(c·u) with u not a log, a non-rational coefficient
#guard (toG0F (.mul (.exp .x) (rpow .x (1/2)))).isNone
#guard (toG0F (.mul (.log .x) (rpow .x (1/2)))).isNone
#guard (toG0F (.exp (.mul (.rat (1/2)) .x))).isNone
#guard (toG0F (.exp (.mul .x (.log .x)))).isNone

/-! ### The run: the end-to-end path, the fall-backs, and conservativity (checklist item 11) -/

/-- G0-F's certificate for `toG0F eA` (from scripts/g0f_producer.py; untrusted, checked). -/
def cA : G0FCert := ⟨[], [⟨[(qq 0 (-1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0) ^ 2), (qq 0 (0)), (qq 0 (1))],
  [(qq 0 (0)), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], (qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)),
  (qq 0 (1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0))⟩]⟩
def prFA : ProducerF := fun _ => some cA
def inpA : G0FInput := (toG0F eA).getD default
#guard checkG0F inpA cA
#guard (runG0F prFA inpA).tag == "integral"

-- the end-to-end path: routeExpr4 has no verdict (ADR 0008's report), so routeExpr5 answers through g0f
#guard (routeExpr4 pr0 pr20 eA).verdict = none
#guard kind5 (routeExpr5 pr0 pr20 prFA eA) = "g0f integral"
#guard (routeExpr5 pr0 pr20 prFA eA).verdict = some true
-- the fall-backs: no certificate, or a forgery near the honest one, gives routeExpr4's answer back
#guard kind5 (routeExpr5 pr0 pr20 prF0 eA) = "base report"
def cAbadX : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with X := fa.X + 1 }⟩
def cAbadW : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with W := fa.W + 1 }⟩
def cAbadF : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with F := (fa.F.headD 0 + 1) :: fa.F.tail }⟩
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadX) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadW) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadF) eA) = "base report"
-- no translation: routeExpr4's answer (honest input `x`, answered by integrateExpr)
#guard (toG0F .x).isNone
#guard (routeExpr5 pr0 pr20 prFA .x).verdict = some true
#guard kind5 (routeExpr5 pr0 pr20 prFA .x) = "base other"

-- the end-to-end example's report is the one the allowlist admits (RF2b)
#guard repKind (routeExpr5 pr0 pr20 prF0 eA) = "rootOverLog"

/-! ### v2, review H-1: the allowlist keeps an `undefined` report (RF8a)

`√(x − x)` and `√0`: ADR 0008 reports `undefined` (proved: `e` is defined in no structure), and a
certificate passing `checkG0F` exists (`F = w` twice: `w²` annihilates the root of `0`). v1 answered
`g0f integral` here. -/
def eU1 : Expr := rpow (.add .x (.neg .x)) (1/2)
def eU3 : Expr := rpow (.rat 0) (1/2)
def fW : Factor := ⟨[0, 1], [Lvl.x 0], Lvl.x 0, 0⟩
def cU1 : G0FCert := ⟨[], [fW, fW]⟩
#guard checkG0F ((toG0F eU1).getD default) cU1
#guard checkG0F ((toG0F eU3).getD default) cU1
#guard repKind (routeExpr5 pr0 pr20 (fun _ => some cU1) eU1) = "undefined"
#guard (routeExpr5 pr0 pr20 (fun _ => some cU1) eU1).verdict = none
#guard repKind (routeExpr5 pr0 pr20 (fun _ => some cU1) eU3) = "undefined"
#guard (routeExpr5 pr0 pr20 (fun _ => some cU1) eU3).verdict = none

/-! ### v2, review N-1: permanent forgeries and degenerate certificates (rule 9b) -/
-- cross-input: `cA` (for `x·√(x+1)`) offered for `x·√(x+2)` and for `√(x+1)`
def eA2 : Expr := .mul .x (rpow (.add .x (.rat 2)) (1/2))
def eA3 : Expr := rpow (.add .x (.rat 1)) (1/2)
#guard kind5 (routeExpr5 pr0 pr20 prFA eA2) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 prFA eA3) = "base report"
-- degenerate: the empty certificate, a zero factor, `X` scaled by 0
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨[], []⟩) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨[], [⟨[0], [0], 0, 0⟩]⟩) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors.map fun fa => { fa with X := 0 * fa.X }⟩) eA) = "base report"
-- accepted, correctly (the same curve and map): trailing zeros in `F` and the coordinate, a duplicated factor
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors.map fun fa =>
  { fa with F := fa.F ++ [0], coord := fa.coord ++ [0] }⟩) eA) = "g0f integral"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors ++ cA.factors⟩) eA) = "g0f integral"

/-- **Checklist item 11.** ADR 0014's G0 producer for `eA` (the spike's control, generated by
scripts/run_route_corpus.py): `routeExpr4` answers `eA` through it, and G0-F would answer too
(`prFA`, above); `routeExpr5` keeps routeExpr4's answer and route. -/
def prA : Producers :=
  ⟨fun _ => some (⟨[(qq 0 (0)), (qq 0 (1))], 1, (Tower.base.snoc (logS ((qq 0 (1) * (tl 0) ^ 2)))),
    (qq 1 (1) * (tl 1) ^ 3) + (qq 1 (-1) * (tl 1))⟩, ⟨(qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)),
    (qq 0 (1) * (tl 0))⟩), fun _ => none, fun _ => none⟩
#guard (routeExpr4 prA pr20 eA).verdict = some true
#guard kind5 (routeExpr5 prA pr20 prFA eA) = "base g0"
#guard (routeExpr5 prA pr20 prFA eA).verdict = some true

/-- Checklist item 11, ADR 0024's normalized Hyp route (amendment R's review M-1 inputs). Both are
in G0-F's translation class and `routeExpr5` keeps the producer-backed answers. These two cannot
catch an override (v3, re-review M-1′): their integrands have a nonzero radical coefficient, so they
lie outside `ℚ(x)` on a genus-1 curve and no certificate passes `checkG0F` on them. The override
guard for this route is `eZn2` below (a zero radical coefficient: the integrand lies in `ℚ(x)`, and
G0-F certifies it). -/
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
def eHn : Expr := .mul .x (rpow aN (1/2))
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * (Lvl.x 0) ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (rpow aN (-1/2))
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * (Lvl.x 0) ^ 2) / ((2 : Lvl 0) * (Lvl.x 0) ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * (Lvl.x 0) ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
def prHi : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩
#guard (toG0F eHn).isSome
#guard (toG0F eHi).isSome
#guard (routeExpr5 prHn pr20 prFA eHn).verdict = some false
#guard kind5 (routeExpr5 prHn pr20 prFA eHn) = "base norm hyp notElementary"
#guard (routeExpr5 prHi pr20 prFA eHi).verdict = some true
#guard kind5 (routeExpr5 prHi pr20 prFA eHi) = "base norm hyp integral"

end Risch.G0F.Route.Tests

/-! ### v3, re-review M-1′: item 11 on the Hyp, HypB, HypK and G0K routes

A route answers through its producer on an input whose integrand lies in `ℚ(x)` (the radical's
coefficient is zero: `√P − √P`), so G0-F has a passing certificate too (`F = w`, `W = 0`). Each
guard shows the certificate passes, that G0-F answers when the route's producer is absent (so the
guard can see an override), and that `routeExpr5` keeps the route. The re-review's `eZn2` (ADR
0024's normalized Hyp route; its `lean/ExtraGuard.lean`, verbatim apart from names) and the same
pattern for ADR 0017's HypB, HypK (over `ℚ(√2)`) and G0K (over `ℚ(i)`, the parametrization of
`Test/Route2G0k01.lean`'s entry 620, with the zero integrand's integral `0`). -/

namespace Risch.G0F.Route.TestsZ

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.G0F.Route.Tests Risch.Hyp Risch.G0K Risch.HypK CompPoly

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare ((2) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

/-- The route under `routeExpr5`. -/
def via {e : Expr} : Routed5 e → String
  | .base (.base (.hyp ..)) => "base norm hyp"
  | .base (.base (.base (.g0k ..))) => "base g0k"
  | .base (.base (.base (.hypB ..))) => "base hypB"
  | .base (.base (.base (.hypK ..))) => "base hypK"
  | .base _ => "base other"
  | .g0f _ _ => "g0f"

/-- G0-F's certificate for an integrand in `ℚ(x)` equal to `0`: `F = w`, `X = s`, `W = 0`. -/
def cFz : G0FCert := ⟨[], [⟨[0, 1], [Lvl.x 0], Lvl.x 0, 0⟩]⟩
def prFz : ProducerF := fun _ => some cFz

-- ADR 0024's normalized Hyp route (the re-review's guard)
def eZn2 : Expr := .add (rpow aN (1/2)) (.neg (rpow aN (1/2)))
def prZn : Producers := ⟨fun _ => none, fun _ => none,
  fun _ => some (⟨0, 0⟩, ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, .sol 0⟩)⟩
#guard checkG0F ((toG0F eZn2).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eZn2) = "g0f"
#guard (routeExpr5 prZn pr20 prFz eZn2).verdict = some true
#guard kind5 (routeExpr5 prZn pr20 prFz eZn2) = "base norm hyp integral"

-- ADR 0017's HypB and HypK on `√P − √P`, `P = x³ + 1` (Bézout `1`, `−x/3`)
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
def eP : Expr := .add (rpow P3 (1/2)) (.neg (rpow P3 (1/2)))
def pr2B : Producers2 := ⟨fun _ => none,
  fun _ => some (⟨0, 0⟩, some ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, .sol 0⟩,
    ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, []⟩),
  fun _ => none, fun _ => none⟩
def pr2K : Producers2 := ⟨fun _ => none, fun _ => none,
  fun _ => some (⟨0, 0⟩, { d := 2, c := (⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, []⟩ : HypLogCertK (QF 2)) }),
  fun _ => none⟩
#guard checkG0F ((toG0F eP).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eP) = "g0f"
#guard via (routeExpr5 pr0 pr2B prFz eP) = "base hypB"
#guard (routeExpr5 pr0 pr2B prFz eP).verdict = some true
#guard via (routeExpr5 pr0 pr2K prFz eP) = "base hypK"
#guard (routeExpr5 pr0 pr2K prFz eP).verdict = some true

-- ADR 0012/0017's G0K on `√a − √a`, `a = −4x² − 9` (no rational point; over `ℚ(i)`)
def aG : Expr := .add (.mul (.rat (-4)) (.zpow .x 2)) (.mul (.rat (-1)) (.rat 9))
def eG : Expr := .add (rpow aG (1/2)) (.neg (rpow aG (1/2)))
def gkW : G0KWitness (QF (-1)) := ⟨((cc (⟨(0 : ℚ), (1/4 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(0 : ℚ), (9/4 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)), ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-9/2 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)), some { v := (show Frac (QF (-1)) from ((cc (⟨(-1/57344 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 14 + cc (⟨(-27/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 12 + cc (⟨(-27/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 10 + cc (⟨(3645/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 8 + cc (⟨(-32805/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 6 + cc (⟨(19683/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(1594323/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(4782969/57344 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 7))).1, logs := [] }⟩
def gkS0 : G0KStored (-1) := ⟨[(cc (⟨(0 : ℚ), (-2 : ℚ)⟩ : QF (-1)) * tt), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)))], 0⟩
def pr2G : Producers2 :=
  ⟨fun _ => some { d := (-1), s := gkS0, w := ⟨gkW.X, gkW.Y, some ⟨0, []⟩⟩ }, fun _ => none,
    fun _ => none, fun _ => none⟩
#guard checkG0F ((toG0F eG).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eG) = "g0f"
#guard via (routeExpr5 pr0 pr2G prFz eG) = "base g0k"
#guard (routeExpr5 pr0 pr2G prFz eG).verdict = some true

end Risch.G0F.Route.TestsZ


/-! ### v2, review M-1: checklist item 11 on ADR 0017's Sq route, with an honest G0-F certificate

`√(1 − x)·√(x + 1)` (Rubi `1.1.1.2 (a+b x)^m (c+d x)^n.m:1661`; `Test/Route2Sq01.lean`'s entry, its
producers verbatim): `routeExpr2` answers `sq integral` through ADR 0016's producer; G0-F's producer
certifies `toG0F e` too (`cF`, from `scripts/g0f_producer.py` on the printed input), so G0-F **could**
answer, and `routeExpr5` keeps the Sq route. Routes with no such input: ADR 0012's G0K (conics
without a rational point: no ℚ-parametrization; G0K's producer refuses a conic where it finds a
point), the Hyp routes HypB, HypK and ADR 0024's normalized ones (genus `≥ 1`), and ADR 0010's
`sub` (its problems live over an `exp`/`log` atom, which `toG0F` refuses). Measured on every
recorded `integral` answer in `Test/`: Sq 40 of 40 tried certified; G0K 0 of 122, HypB 0 of 74,
HypK 0 of 45; `sub`, `g0` in `Test/RouteCorpus*` 0 of 50 translated. -/

namespace Risch.G0F.Route.TestsSq

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt
open Risch.Route CompPoly Risch.G0F Risch.G0F.Route

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
local notation "X" => Lvl.x 0

def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

def via5 {e : Expr} : Routed5 e → String
  | .base (.base (.base (.sq ..))) => "base sq"
  | .base _ => "base other"
  | .g0f _ _ => "g0f"

-- sq:1.1.1.2 (a+b x)^m (c+d x)^n.m:1661: `sqrt(1 - x)*sqrt(x + 1)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x))))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1)))))))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def sqIn : SqInput := ⟨[((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((1 : Lvl 0) * X ^ 1 + (1 : Lvl 0))], (.mul (.y 0) (.y 1)), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), ((1 : Lvl 0))]⟩

def sqC : SqCert := ⟨⟨[(((0 : Lvl 0)), ((-1 : Lvl 0))), (((0 : Lvl 0)), ((1 : Lvl 0)))], [((((1 : Lvl 0)) / ((2 : Lvl 0))), (((1 : Lvl 0)) / ((2 : Lvl 0))))]⟩, [.zero, .zero, .zero, (g0c sqIn 3 (((-2 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) (((-1 : Lvl 0) * X ^ 2 + (1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) [(((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1))])], none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), ((1 : Lvl 0))]⟩, sqC)⟩

def cF : G0FCert := ⟨[], [⟨[(qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)), (qq 0 (0)), (qq 0 (1))], [((qq 0 (-1))) / ((qq 0 (1) * (tl 0))), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], ((qq 0 (-2) * (tl 0))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))), ((qq 0 (-1) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1)))⟩]⟩

#guard (routeExpr4 pr pr2 e).verdict = some true
#guard checkG0F ((toG0F e).getD default) cF
#guard (runG0F (fun _ => some cF) ((toG0F e).getD default)).tag == "integral"
#guard via5 (routeExpr5 pr pr2 (fun _ => some cF) e) = "base sq"
#guard (routeExpr5 pr pr2 (fun _ => some cF) e).verdict = some true

end Risch.G0F.Route.TestsSq
```

## Appendix C: commands

Run from a worktree of `main` (`lake build` first):

- Draft and tests: `cat ~/scratch/adr31r/Draft.lean ~/scratch/adr31r/Tests.lean > All.lean; lake env lean All.lean` (no error).
- Mutation: `python3 scripts/mutate_common.py notes/decisions/0031R-mutants.json --root .` (exit 0).
- Failure sites: `python3 scripts/check_failure_sites.py notes/decisions/0031-amendment-R-routing.md --section "7. Failure-site table" --draft ~/scratch/adr31r/Draft.lean`.
- Reach: `flock ~/scratch/ci-local/lock timeout 10800 ~/venvs/risch/bin/python -I ~/scratch/adr31r/reach.py <worktree> --secs 300 --jobs 4` (results `~/scratch/adr31r/reach_results.json`), then `reach_kind.py <worktree>` (`reach_kind.json`).

## Mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0031R-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr31r/Draft.lean`), whose `import
Risch` redeclared it.

- **Draft:** `Risch/G0F/Route.lean`. It holds all 23 patterns (each once) and the 17 helpers.
- **Tests:** `Test/G0FRouteChecks.lean`, which holds exactly the scratch tests' 69 `#guard`s. Its
  `import Risch` is narrowed to `import Risch.G0F.Route`, the draft file, so the harness drops the
  import.
  - **Equivalence check:** the same messages and the same 98 constants with the same hashes. Peak
    memory went from 4507 MB to 3391 MB.
  - **Negative control:** the same check with `eA`'s radicand changed from `x + 1` to `x + 2`
    reports the two versions not equivalent.
- **Rule 12** sorries 17 library proofs in the executable phase. It keeps `trF_spec`
  (equation-style) and lists it.
- **Result:** this run used main's harness (e2727aa7), at nice 19, in 3 min. It matches the table
  recorded at sign-off mutant for mutant: 23 caught, exit 0, with no survivors, timeouts, or stale
  or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0031R-mutants.json --strict-listings
proofs sorried (rule 12): 17; kept: ['trF_spec (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (8.2 s)
M1 conservativity dropped: G0-F asked on every answer: 10 #guard failures, 0 other errors -> caught
M2 a refusal answered as g0f: 10 #guard failures, 0 other errors -> caught
M13 allowlist dropped: any no-verdict answer replaced (v2, review H-1): 4 #guard failures, 0 other errors -> caught
M14 allowlist widened to undefined reports (v2, review H-1): 4 #guard failures, 0 other errors -> caught
MA G0-F asked after a true verdict (review): 6 #guard failures, 0 other errors -> caught
MB G0-F asked after a normalized-Hyp integral (review): 1 #guard failures, 0 other errors -> caught
MC G0-F asked after any normalized-Hyp answer (review): 1 #guard failures, 0 other errors -> caught
MD G0-F asked after an ADR 0014 G0 answer (review): 1 #guard failures, 0 other errors -> caught
MS G0-F asked after an Sq answer (v2, review M-1): 1 #guard failures, 0 other errors -> caught
MG node key: radicand only when q = 4 (review L-3): 1 #guard failures, 0 other errors -> caught
M3 no node reuse: 7 #guard failures, 0 other errors -> caught
M4 node key without q: 2 #guard failures, 0 other errors -> caught
M5 integer power made a node: 2 #guard failures, 2 other errors -> caught
M6 negative power not inverted: 1 #guard failures, 0 other errors -> caught
M7 no-node guard dropped: 4 #guard failures, 0 other errors -> caught
M8 other exp/log forms accepted: 2 #guard failures, 25 other errors -> caught
M9 g0f verdict false: 1 #guard failures, 0 other errors -> caught
M10 new node's index q fixed to 2: 2 #guard failures, 0 other errors -> caught
M11 radical numerator dropped: 2 #guard failures, 2 other errors -> caught
M12 r^-1 read as r: 1 #guard failures, 0 other errors -> caught
MHB G0-F asked after a HypB answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
MHK G0-F asked after a HypK answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
MGK G0-F asked after a G0K answer (re-review M-1′): 1 #guard failures, 0 other errors -> caught
summary: 23 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
