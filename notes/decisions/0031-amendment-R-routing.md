# ADR 0031, amendment R: routing G0-F into the user-facing run

- **Status:** **draft v1 (2026-11-16), for the lead's review brief.** Nothing signed off. Build:
  stages RF-1 and RF-2 (§5).
- **Branch:** `adr31-routing` (`~/scratch/wt-adr31r`, from `main` `68b352b`, which contains ADR
  0031's build `3f77395` and ADR 0028 amendment R's `routeExpr4`). Lean draft:
  `~/scratch/adr31r/Draft.lean` (Appendix A), tests `~/scratch/adr31r/Tests.lean` (Appendix B).
  **Both compiled in that worktree** (`lake build` green; Appendix A then B: no error, 5.2 s,
  4.0 GB).
- **Ids:** `RF1`–`RF14` (distinct from ADR 0031's S1–S10 and amendment R's RR1–RR14).
- **The lead's instruction (2026-11-15):** "draft the routing amendment wiring runG0F into the
  user-facing router, after ADR 0028's amendment R has landed (build on routeExpr4), with checklist
  item 11's producer-path conservativity guard. Stop for my review brief."

## The lead's answers (2026-11-16), recorded as the review starts

1. **Q1, the order:** keep `routeExpr4` first (conservative by construction). But measure the 25
   entries over 300 s through the **compiled** `routecheck` (the 300 s limit is the interpreted
   runner's) and record how many finish; if most do not, report, and the order is revisited with
   that data. *Result: §4a (pending at this commit).*
2. **Q2:** a separate `prF` argument, yes.
3. **Q3:** an amendment of ADR 0031, yes.
4. **Q4:** `routeExpr5` becomes user-facing after review, as amendment R.

## Summary

- **Decision:** a new run `routeExpr5` calls amendment R's `routeExpr4` first and acts **only
  where `routeExpr4` has no verdict**. There it translates `e` (`toG0F`, computed from `e` alone);
  on an input in G0-F's class it runs ADR 0031's `runG0F` with G0-F's producer, and returns its
  answer unless `runG0F` refuses. `routeExpr4` and everything below it are unchanged (amendment R's
  pattern).
- **Definitions for sign-off:** RF1 `toG0F` (the translation `Expr → G0FInput`, with `trF`,
  `nodeOf`, `zp`), RF2 `Routed5`, RF3 `routeExpr5`, RF4 `Routed5.Holds`, RF5 `Routed5.verdict`.
- **Statements, all proved in the draft** (standard axioms; `#print axioms` on RF8, RF9, RF10,
  RF11, RF12, RF14): RF6 conservativity, RF7 no answer lost or flipped (same producers), RF8 the two
  fall-backs, RF9 provenance (rule 9c), **RF10 the bridge** (the router's meaning gives a
  realization of `toG0F e`: the new ingredient), RF11 soundness, RF12–RF13 W8b/W8c's forms, RF14
  no flip across any producers (G0-F's included), with a model `hmod`.
- **Reach (checklist item 9, through Lean):** `routeExpr5` answers **44 of the 71** genus-0 entries `integral` (all through `g0f`, each replacing a `report`); 25 run over the routed runners' 300 s inside `routeExpr4` (ADR 0008's `integrateExpr`), 2 have no certificate (1714, 3982). Before: 0 of 71.
- **The central question for the lead (§6, Q1): the order.** `routeExpr5` asks `routeExpr4`
  first, so G0-F answers only after ADR 0008's `integrateExpr` has returned. On 24 of
  G0-F's 68 entries it does not return within the runners' 300 s. Running G0-F first on its class
  would reach them, but conservativity would then rest on soundness (RF14's `hmod`) instead of
  holding by construction, and checklist item 11 would need a different guard.
- **Cost:** stage RF-1 (definitions and statements verbatim, statement check with its negative
  control, `Test/` file) and RF-2 (producer wiring from `toG0F`'s input, routed runner and
  `routecheck` family, results, README, build log); caps 1 + 1.5 days, 600–900 Lean lines (the
  draft is 481 lines; tests 120 lines, 35 `#guard`s) + Python 250–400.

## 1. Context and decision

ADR 0031 built `runG0F` standalone; its routing was deferred to "a follow-up amendment" (the lead's
answer 2, 2026-11-15). The 71 genus-0 entries are reports through every routed entry point today
(the spike's check: 46 `report rootOverLog`, 25 over the 300 s limit in `integrateExpr`).

- **A new run, not an edit of `routeExpr4`:** `routeExpr4`'s RR1–RR14 are signed off; a wrapper
  keeps them and states its own conservativity (RF6–RF8), as amendment R did for `routeExpr3`.
- **The trigger, "no verdict"**, as amendment R's. `runG0F` refuses only for want of a passing
  certificate (ADR 0031 S7: a passing certificate is always `integral`), so asking it wherever
  `routeExpr4` has no verdict loses no verdict. **Which no-verdict answers it may replace is
  measured:** every `g0f` answer in the corpus run replaces a `report` (§4; Appendix B checks it on
  the end-to-end example).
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
  `e` is defined: node `i` with key `(a, q)` is `E((1/q)·Lg a)`, a `q`-th root of `a` (`(1/q)·Lg a
  ∈ A` by Bézout from `c·Lg a ∈ A` and `Lg a ∈ A`, amendment R's `inv_den_mem`). So the
  realization quantifier is never vacuous on a defined input, and the user-facing claim
  (`HasElementaryIntegral` of `e`'s value) does not depend on it.
- **Producers (rule 9c):** `routeExpr5` takes `routeExpr4`'s producers and **one more,
  `prF : G0FInput → Option G0FCert`** (G0-F's certificates: witnesses, checked by `checkG0F`).
  The input `prF` sees is `toG0F e`, computed from `e` (RF9). A producer can only make `runG0F`
  refuse (no certificate, or a rejected one), which gives `routeExpr4`'s answer back (RF8); it
  cannot choose the input, and any passing certificate gives `integral` (S7), so the verdict does
  not depend on which one (RF14 with `hmod`).

## 2. Definitions and statements (Lean text: Appendix A)

| id | name | content | status |
|---|---|---|---|
| RF1 | `toG0F` (`trF`, `nodeOf`, `zp`) | the syntactic translation `Expr → Option G0FInput` | for sign-off |
| RF2 | `Routed5` | `base (r : Routed4 e)` or `g0f (inp) (r : G0FResult inp)` | for sign-off |
| RF3 | `routeExpr5` | `routeExpr4` first; only on no verdict, `toG0F e` then `runG0F prF`; no translation or a refusal gives `routeExpr4`'s answer back | for sign-off |
| RF4 | `Routed5.Holds` | `routeExpr4`'s meaning on `base`; on `g0f`, `HasElementaryIntegral L (e.eval S X)` and D7 in every realization reading `X` and `e`'s value | for sign-off |
| RF5 | `Routed5.verdict` | `routeExpr4`'s on `base`; `integral` / none on `g0f` | for sign-off |
| RF6 | `routeExpr5_base_of_verdict` | conservativity | proved |
| RF7 | `routeExpr5_verdict_of` | no answer lost, no flip (same producers) | proved |
| RF8 | `routeExpr5_base_of_none`, `routeExpr5_base_of_refused` | the fall-backs | proved |
| RF9 | `routeExpr5_g0f` | provenance: after no verdict, `inp = toG0F e`, `r = runG0F prF inp`, an `integral` with the producer's checked certificate | proved |
| RF10 | `exists_reads` | the bridge: a realization of `toG0F e` reading `X` and `e`'s value, under E2E's hypotheses | proved |
| RF11 | `routeExpr5_sound` | every answer holds (RF4) under E2E's hypotheses | proved |
| RF12 | `routeExpr5_integral` | a `true` verdict is an elementary integral (W8b's form) | proved |
| RF13 | `verdict5_false_holds` | a `false` verdict that holds excludes one (W8c's form; `g0f` is never `false`) | proved |
| RF14 | `routed5_no_flip` | no `true`/`false` pair from two runs, any producers (G0-F's included), with `hmod` (W8d's form) | proved |

Helpers (proved, not for sign-off): `rOf`, `WF`, `getD_of_prefix`, `evalL_zp`, `rad_value`,
`nodeOf_spec`, `trF_spec` (the translation reads `e`: the invariant behind RF10), `base_eq`.

## 3. Pre-sign-off checklist (CLAUDE.md), on draft v1

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `pr`, `pr2` | `routeExpr4` (passed through unchanged) | witnesses (ADR 0014/0017's producers) |
| `prF` | `runG0F` | witness: G0-F's certificate, checked by `checkG0F` (ADR 0031 D4) |
| `e` | `routeExpr5`, `routeExpr4`, `toG0F` | problem data |
| the G0-F input `inp` | `runG0F` | computed from `e` by `toG0F` (RF1); RF9 states it |

No problem data is supplied.

### 2. Degenerate settings (machine-checked in Appendix B unless stated)

| setting | outcome | check |
|---|---|---|
| `routeExpr4` has a verdict through a producer, and G0-F would answer too (`x·√(x+1)`, ADR 0014's G0 producer) | `routeExpr4`'s answer **and route** kept | `#guard`s (checklist item 11); RF6, RF7 |
| `routeExpr4` has a producer-backed verdict through ADR 0024's normalized Hyp route (`eHn`, `eHi`; both in `toG0F`'s class) | kept, verdict and route | `#guard`s; RF6, RF7 |
| no certificate (`prF = none`) | `routeExpr4`'s answer | `#guard`; RF8 |
| forgeries near the honest certificate (`X + 1`, `W + 1`, `F`'s constant term `+ 1`) | refused, `routeExpr4`'s answer | `#guard`s; RF8 (checklist item 12) |
| no translation (`e = x`; `exp`, `log`, `exp(c·u)` with `u` not a log) | `routeExpr4`'s answer | `#guard`s; RF8 |
| no radical (a rational integrand; `exp(2·log x)`, `exp(0·log x)`) | no input | `#guard`s |
| the same radical twice; another index on the same radicand; the same radicand written differently | one node; two nodes; two nodes (syntactic) | `#guard`s |
| nested radicals | the inner node first, named by the outer base | `#guard` |
| negative exponents `−3/2`, `−1/2` | an inverse | `#guard`s |
| a zero radicand `exp(c·log 0)` | translated, but never defined (`0 ∉ P`), so RF10/RF11 never apply to it; `runG0F` decides alone | stated (`Expr.Defined`) |
| characteristic `p`, zero derivation, constant inputs | inherited: RF11's hypotheses are E2E's; RF10 needs `X′ = 1` (so `X` is transcendental, `exists_base`) | RF10, RF11 |

### 3. Honest-input controls

- The `g0f` exit: `x·√(x+1)` with empty `pr`, `pr2` is answered `g0f integral` (`routeExpr4` has
  no verdict there); in the corpus, every entry with a certificate whose `routeExpr4` run returns
  is answered (§4).
- The fall-backs: `e = x` (answered by `integrateExpr`) keeps its `integral`.

### 4. No unstated signatures

Every definition has a stated role and every claim a statement (RF6–RF14).

### 5. Path coverage

`routeExpr5` has four exits: `base` after a verdict (RF6), `base` after no translation (RF8),
`base` after a refusal (RF8), and `g0f` (RF9–RF11). End-to-end on the target class: `x·√(x+1)`
flows through `routeExpr4` (a report), `toG0F`, `runG0F` with the producer's certificate, to a
`g0f integral` (Appendix B); the corpus run does the same on 44 entries (§4).

### 6. Stand-ins

None. The certificate in Appendix B is the producer's output for exactly `toG0F e` (a witness).

### 7. Failure-site table

| failure site | what goes wrong | excluded by |
|---|---|---|
| a `routeExpr4` verdict replaced by a G0-F answer | an answer lost or flipped | `routeExpr5_base_of_verdict`, `routeExpr5_verdict_of` |
| a producer-backed `routeExpr4` answer dropped or rerouted (checklist item 11) | a producer's answer lost | `routeExpr5_base_of_verdict`; Appendix B's item-11 guards |
| a `runG0F` refusal surfacing as the run's answer | a report lost | `routeExpr5_base_of_refused`, `routeExpr5_g0f` |
| an input `toG0F` cannot translate reaching `runG0F` | an answer about another problem | `routeExpr5_base_of_none`, `routeExpr5_g0f` |
| a G0-F answer on an input not computed from `e`, or with an unchecked certificate | rule 9c | `routeExpr5_g0f` |
| a translation that does not mean `e` (wrong node, wrong power, a dropped subterm) | unsound | `trF_spec`, `exists_reads` |
| a realization quantifier that is empty, so the `g0f` meaning holds vacuously | a vacuous claim | `exists_reads` |
| a no-verdict answer with content (cited questions, `invalidTower`, `undefined`) overwritten | a diagnosis lost | `routeExpr5_g0f` (only where `routeExpr4` has no verdict); §4's measurement; stop trigger 4 |
| a wrong G0-F answer reaching the user | unsound | `routeExpr5_sound` |
| two runs disagreeing (any producers) | a flip across runs | `routed5_no_flip` |

`python3 scripts/check_failure_sites.py <this file> --section "7. Failure-site table" --draft
~/scratch/adr31r/Draft.lean`: 10 rows ok, "failure-site check passed", exit 0.

### 8. Mutation table (shared harness `scripts/mutate_common.py`, spec `notes/decisions/0031R-mutants.json`)

`python3 scripts/mutate_common.py notes/decisions/0031R-mutants.json --root .` (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 conservativity dropped: G0-F asked even after a verdict: 1 #guard failures, 0 other errors -> caught
M2 a refusal answered as g0f: 4 #guard failures, 0 other errors -> caught
M3 no node reuse: 1 #guard failures, 0 other errors -> caught
M4 node key without q: 1 #guard failures, 0 other errors -> caught
M5 integer power made a node: 2 #guard failures, 2 other errors -> caught
M6 negative power not inverted: 1 #guard failures, 0 other errors -> caught
M7 no-node guard dropped: 4 #guard failures, 0 other errors -> caught
M8 other exp/log forms accepted: 2 #guard failures, 25 other errors -> caught
M9 g0f verdict false: 1 #guard failures, 0 other errors -> caught
M10 new node's index q fixed to 2: 1 #guard failures, 0 other errors -> caught
M11 radical numerator dropped: 2 #guard failures, 2 other errors -> caught
M12 r^-1 read as r: 1 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
```

M12 survived the first run (no test used the exponent `−1/q`); the guard `toG0F (x^{−1/2})` was
added. Proved lemmas are `sorry`'d (rule 3), except `trF_spec`, a term-mode recursion the harness
cannot `sorry`; mutants that break it show as "other errors", never as caught.

### 9. Corpus reach, through the Lean entry point

See §4.

### 10–12. Item 11 (routing conservativity through a producer): the `x·√(x+1)` guards (ADR 0014's
G0 producer answers, G0-F would answer, `routeExpr5` keeps the G0 route) and the normalized-Hyp
guards. Item 12 (non-vacuous negative controls): the forged certificates differ from the honest
one in one field each, and the honest one passes (`#guard checkG0F inpA cA`).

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
- **What each `g0f` answer replaces** (`reach_kind.py`, a second pass over the 44): **44 of 44 a
  `report`**; none replaces an `unknown`, `invalidTower`, `undefined` or `failed` answer.
- **Times** (correctness of the classification depends on them, so the run took the lock): per
  answered entry 4.8–160.9 s (median 78 s) wall, of which `routeExpr4` 37 s median (78 s max) and
  `routeExpr5`'s own call the same again (it recomputes `routeExpr4`; the draft now binds it once
  with `let`, which changes no value); peak 4,767 MB.
- **Producers:** the run used empty `pr`, `pr2`. The spike's check ran the same 71 through
  `routeExpr2` with every applicable producer: 0 verdicts; ADR 0024's normalized route and G0X
  (`routeExpr3`, `routeExpr4`) do not apply to them (no `toXY` problem; no exponential). A real
  producer could only add `routeExpr4` verdicts, which RF6 keeps.
- **Before this amendment:** 0 of the 71 answered through any routed entry point.

## 5. Stages, caps and stop triggers (*our guesses*)

| stage | content | cap |
|---|---|---|
| RF-1 | RF1–RF5 verbatim in `Risch/G0F/Route.lean`; RF6–RF14 and helpers; `Test/Adr31RStatements.lean` with its negative control; `Test/G0FRouteChecks.lean` (Appendix B) | 1 day |
| RF-2 | the producer from `toG0F`'s printed input (`scripts/g0f_producer.py`), the routed runner (`R5` family of `routecheck`, as amendment R's `R4`), `corpus/route5_results.json`, README, build log | 1.5 days |

Stop triggers:
- T1: a forgery passes (a `g0f` answer with a rejected certificate, or on an input not `toG0F e`);
- T2: a definition change needed after sign-off;
- T3: a `Test/` file over 300 s or 6 GB;
- T4: a `g0f` answer replacing anything but a report, or a `routeExpr4` verdict changed, in the
  routed run;
- T5: routed reach below the measured 44 (§4) on the same machine and limits.

## 6. Questions for the lead

1. **The order (the reach question).** Keep `routeExpr4` first (conservative by construction;
   reach 44 within the 300 s limit), or run G0-F first on its class (reach up to 68; then
   conservativity holds through soundness, RF14 with `hmod`, not by construction, and item 11
   needs a guard that a producer-backed answer is never replaced by a different route's answer of
   the same verdict)? *Our recommendation:* keep `routeExpr4` first, as drafted, and treat the
   24 as `integrateExpr`'s cost (a P14-style item), not G0-F's.
2. **A new producer argument.** `routeExpr5` takes `prF` beside `pr`, `pr2`. Alternatively a
   `Producers3` structure. *Ours:* the separate argument (no change to signed-off structures).
3. **Amendment or new ADR number:** an amendment of ADR 0031 (as amendment R of ADR 0028).
4. **The user-facing default:** whether `routeExpr5` becomes the run the user-facing entry points
   call, as amendment R left for its own build stage.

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

/-- **RF3. The run.** `routeExpr4` first; only where it has no verdict, `toG0F e` and then
`runG0F prF`; no translation or a refusal gives `routeExpr4`'s answer back. `routeExpr4` is
evaluated once (`let`), so a `base` exit does not recompute it. -/
def routeExpr5 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr) : Routed5 e :=
  let r4 := routeExpr4 pr pr2 e
  match r4.verdict with
  | some _ => .base r4
  | none =>
    match toG0F e with
    | none => .base r4
    | some inp =>
      match runG0F prF inp with
      | .refused _ => .base r4
      | r => .g0f inp r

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

/-- **RF6 (conservativity).** Where `routeExpr4` has a verdict, the extended run is its answer. -/
theorem routeExpr5_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {b : Bool} (h : (routeExpr4 pr pr2 e).verdict = some b) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; rw [h]

/-- **RF7 (no answer lost, no flip; same producers).** -/
theorem routeExpr5_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (b : Bool) (h : (routeExpr4 pr pr2 e).verdict = some b) :
    (routeExpr5 pr pr2 prF e).verdict = some b := by
  rw [routeExpr5_base_of_verdict pr pr2 prF e h]; exact h

/-- **RF8 (the fall-backs).** No verdict, and either no translation or a refusal of `runG0F`:
`routeExpr4`'s answer. -/
theorem routeExpr5_base_of_none (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (h : (routeExpr4 pr pr2 e).verdict = none) (ht : toG0F e = none) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; rw [h]; simp only; rw [ht]

theorem routeExpr5_base_of_refused (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (h : (routeExpr4 pr pr2 e).verdict = none) {inp : G0FInput}
    (ht : toG0F e = some inp) {why : RefuseReason} (hr : runG0F prF inp = .refused why) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; rw [h]; simp only; rw [ht]; simp only; rw [hr]

/-- **RF9 (provenance, rule 9c).** A `g0f` answer comes after `routeExpr4` had no verdict, its
input is `toG0F e` (computed from `e` alone), its result is `runG0F prF` on it, and it is an
`integral` whose certificate is the producer's, checked. -/
theorem routeExpr5_g0f (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (inp : G0FInput) (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r) :
    (routeExpr4 pr pr2 e).verdict = none ∧ toG0F e = some inp ∧ r = runG0F prF inp ∧
      ∃ c hc ics, r = .integral c hc ics ∧ prF inp = some c := by
  unfold routeExpr5 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hv
    split at h
    · cases h
    · rename_i inp' ht
      split at h
      · cases h
      · rename_i r' hr'
        cases h
        refine ⟨hv, ht, rfl, ?_⟩
        cases hrun : runG0F prF inp with
        | refused w => exact absurd hrun (hr' w)
        | integral c hc ics =>
          exact ⟨c, hc, ics, rfl, (runG0F_integral_eq prF inp hrun).1⟩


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
  · injection h with h; exact h.symm
  · split at h
    · injection h with h; exact h.symm
    · split at h
      · injection h with h; exact h.symm
      · cases h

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
    obtain ⟨-, ht, rfl, c, hc, ics, hrun, -⟩ := routeExpr5_g0f pr pr2 prF e inp _ hr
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
included) on one `e` with a model of E2E's hypotheses. -/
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
/-! ## Appendix B: tests (draft v1), compiled appended to Appendix A -/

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

/-- Checklist item 11, ADR 0024's normalized Hyp route (amendment R's review M-1 inputs): both
are in G0-F's translation class, and `routeExpr5` keeps the producer-backed answers. -/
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
```

## Appendix C: commands

Run from a worktree of `main` (`lake build` first):

- Draft and tests: `cat ~/scratch/adr31r/Draft.lean ~/scratch/adr31r/Tests.lean > All.lean; lake env lean All.lean` (no error).
- Mutation: `python3 scripts/mutate_common.py notes/decisions/0031R-mutants.json --root .` (exit 0).
- Failure sites: `python3 scripts/check_failure_sites.py notes/decisions/0031-amendment-R-routing.md --section "7. Failure-site table" --draft ~/scratch/adr31r/Draft.lean`.
- Reach: `flock ~/scratch/ci-local/lock timeout 10800 ~/venvs/risch/bin/python -I ~/scratch/adr31r/reach.py <worktree> --secs 300 --jobs 4` (results `~/scratch/adr31r/reach_results.json`), then `reach_kind.py <worktree>` (`reach_kind.json`).
