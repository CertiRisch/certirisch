# Review note: ADR 0053 draft v2, the targeted re-review (2026-11-22)

This is the targeted re-review of ADR 0053 draft v2 (`0a25769a`, branch `adr53-tanpull`), asked
for by the lead after the review of draft v1 (`notes/reviews/2026-11-22-adr53.md`). It ran as a
top-level session briefed by the lead. For a top-level review, REPORT.md is the canonical copy
(CLAUDE.md rule 10). `~/scratch/review-adr53v2/REPORT.md` is copied below verbatim, between the two
`---` separators. The provenance check, the lead's decision and the resolutions follow the copy.

---
# Targeted re-review: ADR 0053 draft v2 (the tan-pullback stage over `K(t)`), for sign-off

**Reviewer:** an independent review session. I did not write ADR 0053. I reviewed draft v1
(`notes/reviews/2026-11-22-adr53.md`, H-1, M-1, L-1–L-5); this is the targeted re-review the lead
asked for. **Read-only:** no repo file changed.

**Scope (the brief):**
- the changed definitions, with TP-S5 and TP-S8a/b;
- H-1: `ratioTo` refuses a zero ratio; the guards in both term orders, over `FQ 1` and on `sin 0`;
  mutant M19;
- M-1:
  - `TanRefuse` (`outOfClass`, `undefined`), with `Meaning` taking the scope;
  - `toTan : … → Except`, with the class check first;
  - TP-S8a/b, `inTanClass?` with TP-S9, and TP-S10 against ADR 0052's `CompleteOn`;
- L-2: `deriv_C` as the lemma TP-S0c;
- whether the four equivalent mutants (M6, M9b, M11, M23) really are equivalent;
- re-running the compile (57 guards), the mutation table (20 + 4, `--strict-listings`) and the
  failure-site check (18 rows), with `inTanClass?_iff` checked by hand.

**Commit:** `0a25769a` (branch `adr53-tanpull`). It is checked out in a detached worktree,
`~/scratch/wt-review-adr53v2`, which I removed at the end. I used `--force`: its only extra content was the ignored `.lake` (copied build, packages symlink), and `git status --short` was empty.
- **Build:** the author's worktree `~/scratch/wt-adr53` is at the same commit (`git rev-parse`).
  - Its `.lake/build` was copied in, not symlinked; `.lake/packages` is a symlink to the shared
    checkout's.
  - `lake build Risch speccorpus`: exit 0, 9,676 jobs, all replayed.
- **Memory cap:** every Lean compile ran under `systemd-run --user --scope -q -p MemoryMax=16G -p
  MemorySwapMax=0`. The scopes that wrapped several processes (the mutation harness, the reach
  sample) added `-p OOMPolicy=continue`.
- **Scratch:** `~/scratch/review-adr53v2/`.
- **Read:**
  - in ADR 0053 v2: § "Changes in v2", the Summary, Context, the decisions, the definition and
    statement tables, the checklist (§1–§14), the reach section, the stages and stop triggers, and
    Appendix A's definitions and statements in full;
  - the diff `cfc8a5cd..0a25769a` of `Risch/TanP/Defs.lean` and `Scripts/SpecCorpus.lean`;
  - in ADR 0052 (`origin/main`): A-D3, A-D6 (`CompleteOn`) and rules R1–R2.

## Commands run and their output

### The draft files

- Appendix A = `~/scratch/adr53/Draft.lean`; Appendix B = `TestsBody.lean`.
- `notes/decisions/0053-mutants.json` = `~/scratch/adr53/mutants.json` (`cmp`: identical).
- `Draft.lean`'s definitions part is identical to the branch's `Risch/TanP/Defs.lean`. I diffed
  the `namespace Risch.TanP` blocks: the draft only adds the statements after line 351.

### The draft and tests, with my probes and `#print axioms` (`probe/Full2.lean`)

- **Result:** exit 0, 0 errors.
  - All 57 `#guard`s pass.
  - There are 18 `declaration uses 'sorry'` warnings, one per statement.
  - 3 min 43 s, 4.4 GB maximum RSS.
  - The author's figures for the same compile: 53 s, 4.2 GB. The time here includes my probes'
    evaluations.
- **Axioms:**
  - `tanRun`, `toTan`, `front` and `inTanClass?`: `[propext, Classical.choice, Quot.sound]`;
  - TP-S5, TP-S8a, TP-S8b, TP-S9 and TP-S10: the same plus `sorryAx`;
  - TP-S0c: `[propext, sorryAx, Quot.sound]`.

### Failure sites

I ran `origin/main`'s `check_failure_sites.py <ADR> --section "7. Failure-site table" --draft
Draft.lean --root <worktree>`.
- **Result: 18 rows `ok`, exit 0**, identical to the ADR's §7 output.
- **Negative control:** `TrigFns.deriv_C` renamed to `TrigFns.deriv_CZZ` gives `FAIL row `cos`'s
  derivative law fails in a model: … undeclared: TrigFns.deriv_CZZ`, exit 1.
- **The `?` gap, confirmed (L-2 below):**
  - The table cites three names containing `?`: `inTanClass?_iff` twice and `ratOf?_spec` once.
  - Forged names `inTanClass?_iffZZ` and `ratOf?_specZZ`, put in place of the real ones, still
    **pass (exit 0)**.
  - **Checked by hand:** `grep -n "^theorem <name> "` on `Draft.lean` finds `inTanClass?_iff` at
    line 595 and `ratOf?_spec` at line 438. Both rows that cite `inTanClass?_iff` also cite a
    checked name.

### Mutation

`origin/main`'s harness (`mutate_common.py` at `479d6305`, the same as the branch's; `proclimit.py`
from `origin/main`), on a copy of the spec, its draft and its tests. The results are under
"Mutation" below.

### Reach

**The record, tallied by me** (`~/scratch/adr53/reach/`):
- `t_entries.json` is byte-identical to `t_entries_v1.json` (`cmp`).
- No translated tree has a trig argument without `x`. I scanned all 5,972 trees, counting every
  `sin`/`cos`/`tan`/`cot`/`sec`/`csc` argument.
- `t6` (`tanpc`): 5,972 × `inTanClass? true`.
- `t5` (`tanp`, v1's 4,542 answered): 4,477 `integral (q = 1)`, 40 `integral (q = 1/2)` and 25
  timeouts.
- `t7`: exactly those 25 ids, all `integral (q = 1)`, at most 60.4 s.

All of these agree with the ADR.

**Re-run by me** (`reach/sample.py`; seed 5322; this worktree's compiled `speccorpus`; 60 s and
6 GB per entry; 4 at a time; no lock; `nice -n 19`; inside the 16 GB scope):
- `tanp` on 60 entries v1 answered and 6 it timed out on: **66 of 66 agree** with v1 (60
  `integral (q = 1)`, 6 timeouts).
- `tanpc` on 100 random entries: **100 × `inTanClass? true`**.

### My probes (`probe/Probe.lean`, `Probe2.lean`, `Mono.lean`)

All were appended to the draft and its tests; each compile gave exit 0.

**R1, zero multiples (H-1).** Every input below is refused `outOfClass`, with `inTanClass? =
false`:
- v1's three counterexamples: `sin x + sin(0·x)`, `sin(0·x) + sin x` and `sin x · cos(x − x)`;
- a zero multiple under an inverse: `sin x / (2 + sin(0·x))`;
- `sin(x/2) + cos(0·(x/2))`;
- a zero multiple beside `cos x`: `cos x + sin(2x − 2x)⁻¹`;
- `sin x + sin(0·(x + 1))`;
- over `FQ 1`, `sin(ax) + sin((a − a)x)` in both orders (a zero multiple that is not
  syntactically `0`).

Honest neighbours answer `integral`:
- `sin x + sin((a/a)x)`;
- `sin x + sin(x + (b − b))`.

**R2, a generated test of TP-S9 and TP-S8a, both sides:**
- **In-class inputs.** 600 random trees, each a rational expression in `sin`/`cos` of
  `r·(αx + β)`:
  - `r` ranges over 7 nonzero rationals, and `(α, β)` over 4 forms;
  - the affine forms appear in 5 syntactic variants (`r·(αx+β)`, `(αx+β)·r`, a negated form, an
    `inv`-scaled slope, …);
  - the operations include `add`, `mul`, `neg`, `inv`, and `zpow` with exponents −2 to 3;
  - the sum always contains `sin(1·θ)`.

  Result: **592 answered (`.ok`), 8 `undefined`, every one with `inTanClass? = true`; 0 refused
  `outOfClass`.**
- **Out-of-class perturbations.** Each tree got one added node outside the class, placed first or
  last independently of its kind:
  - a zero multiple `sin(0·θ)`;
  - another shift;
  - a bare `x`;
  - `sin(x·x)`;
  - a constant argument;
  - a nested trig node.

  Result: **all 600 refused `outOfClass`, with `inTanClass? = false`.**
- **Controls (rule 9):** the same perturbation tally, run through two deliberately wrong class
  checks, flags exactly the inputs it should:
  - **v1's `ratioTo`** (no `r ≠ 0`) accepts **50**. Those are exactly the zero multiples placed
    last: placed first, v1 already refused them at `a₀ = 0`.

    My first run of this generator had placement and kind coupled, so every zero multiple came
    first. This control caught it (0 flagged), and I decoupled the two.
  - **A class check without `bareX`** accepts the **100** bare-`x` inputs.

**R3, numerically:**
- For 300 generated in-class trees, 297 were answered. On those, `f(x)` (Lean `Float`) agrees
  with `g(t)·t′` at `t = tan(θ₀/2)` to a maximum relative error of **7.9·10⁻¹⁴**, over 6 rational
  sample points each.
- **Negative control:** the problem computed for `e`, compared against `2e`, gives an error of
  0.5.
- **TP-S8b's honesty:** for all 3 `undefined` cases, some inverted subterm is **identically zero**
  (|value| ≤ 10⁻⁹ at all three sample points). No `undefined` refusal had every inverted subterm
  nonzero.

**R4, `TanCompleteOn` is not monotone in the scope (L-1 below).** The following is proved:

```lean
not_mono : ¬ TanCompleteOn (fun e => InTanClass e ∧ e ≠ eU) tanRun
```

- Here `eU = 1/(sin² x + cos² x − 1)`.
- Axioms: `[propext, Classical.choice, Quot.sound]` plus the `native_decide` axiom of
  `tU : toTan eU = .error .undefined`.

## Findings

No High or Medium findings. There are three Low findings.

### L-1 (Low). `TanRefuse.Meaning`'s `undefined` mentions the scope, so `TanCompleteOn` is not monotone in `S`

**TD7 says:**

```lean
TanRefuse.Meaning S e .undefined := S e ∧ ¬ TanValid e
```

**How this differs from ADR 0052.**
- In ADR 0052's A-D3, only the scope reason mentions `S`: `.outOfScope ↦ ¬ S inp`.
- The other reasons (`invalidCurve`, `reducible`, `zeroDenominator`) are facts about the input
  alone.
- So ADR 0052's `CompleteOn` is monotone: for `S' ⊆ S`, `CompleteOn S run → CompleteOn S' run`.
  `total` gets weaker, and `.outOfScope` gets easier to justify.

**Here that fails.**
- `tanRun` refuses `eU = 1/(sin² + cos² − 1)` with `.undefined`.
- For any scope `S' ⊆ InTanClass` that leaves `eU` out, that refusal's meaning (`S' eU ∧ …`) is
  false.
- So `TanCompleteOn S' tanRun` is false, although TP-S10 claims it for the larger `InTanClass`.
  `not_mono` proves this for `S' = InTanClass ∧ e ≠ eU`.

**What is not affected.**
- TP-S10 itself is true as stated (see the answers below).
- With `S = InTanClass`, the meaning is exactly the one my v1 review suggested
  (`.undefined ↦ InTanClass e ∧ defined in no model`). The draft generalized `InTanClass` to the
  parameter `S`, and the non-monotonicity comes from that step.
- It matters only if a later ADR composes this stage under a scope other than `InTanClass`, for
  example a router that restricts the route to a subclass.

**Fix, (a) recommended.**
- **(a)** `.undefined ↦ ¬ TanValid e`, without `S`, as A-D3 does for its reasons other than the
  scope reason. TP-S8b keeps its exact iff (`… ↔ InTanClass e ∧ ¬ TanValid e`), so nothing
  is lost.
- **(b)** `.undefined ↦ InTanClass e ∧ ¬ TanValid e`, with the class fixed rather than `S`.

Either is a one-line change to TD7. The TP-S10 plan is unchanged.

### L-2 (Low; the checker, reported). Two names with `?` are skipped, not one, and the gap can hide a forged name

**The ADR's description** (§7) covers `inTanClass?_iff`:
- the row "the class is not decidable on the input alone" also cites `toTan_outOfClass_iff`;
- `inTanClass?_iff`'s declaration is checked by hand.

**What it misses:**
- Row 4 ("a ratio is irrational or the shifts disagree") cites `ratOf?_spec`, which is skipped the
  same way. The checker's output for that row lists only `inTanClass_of_toTan`.
- More importantly, the gap accepts names that do not exist. With `inTanClass?_iffZZ` and
  `ratOf?_specZZ` forged into the table, the check still passes with exit 0. A row whose only
  citation contains `?` fails as "names no theorem", so the gap only hides extra citations, never a
  row's only one.

**Status today:**
- Both real names exist (by hand: lines 595 and 438).
- Every row also cites a name without `?`.
- So the table is correct today.

**Recommendations:**
- Mention row 4 in §7's note.
- Pass the `IDENT` fix (allow `?` and `!`) to the lead as a trust-base change, together with a
  self-test row for a forged `?`-name.

### L-3 (Low; information). `TanCompleteOn.sound` omits ADR 0052's `[CharZero L]`, harmlessly; TP-S0c is right

**`sound`'s binders.** ADR 0052's `CompleteOn.sound` binds `[CharZero L]` explicitly.
`TanCompleteOn.sound`, and TP-S3, bind only `[Algebra C L]` with `[CharZero C]`.
- That is enough: `L` is a field, so `algebraMap C L` is injective, and `L` has characteristic 0.
- TP-S0c (`deriv_C`), now a lemma, needs characteristic 0 (`2 ≠ 0`, twice). TP-S3's proof
  therefore derives the instance before it uses TP-S0b or TP-S0c, which is about one line.
- **Optional:** add `[CharZero L]` to `sound`, to match A-D6's shape.

**TP-S0c's statement and plan are right.** This is the argument of my v1 L-2:
- **Case `C a ≠ 0`:** differentiating `S² + C² = 1` gives `2C·(C′ + a′S) = 0`, so
  `C′ = −a′S`.
- **Case `C a = 0`:** then `S a² = 1`, so `C(2a) = −1` and `S(2a) = 0`, with `2a ∈ A`. Hence
  `0 = (S(2a))′ = −2a′`, so `a′ = 0`, and `(C a)′ = 0′ = 0 = −a′·S a`.
- Dropping `deriv_C` from `TrigFns` changes no model in characteristic 0. TP-S7's construction only
  gets easier.

## Answers to the brief's questions

### 1. H-1: fixed

- **TD3.** `ratioTo` checks `r ≠ 0 ∧ a = r·a₀ ∧ b = r·b₀`. So no form with a zero ratio passes
  `front`, in any position, and the run agrees with TD8's `r ≠ 0`.
- **Both orders.** In front, the zero multiple has `a₀ = 0` and `ratioTo` gives `r = 0`. In any
  later position, `r = 0` again.
- **The guards** (G29–G33, G40) cover:
  - `sin x + sin(0·x)` and its reverse;
  - `sin x · cos(x − x)`;
  - `sin(ax) + cos(0·x)` over `FQ 1`;
  - `ratioTo 1 0 (0, 0) = none`;
  - `sin 0` (G-`sin 0` with `front = none`);
  - the honest `sin x + sin 2x`.

  I confirmed them, and R1 and R2 add deeper positions, both orders, zero multiples that are not
  syntactically `0` over `FQ 1`, and 50 generated zero multiples in last position (all refused).
- **M19** (removing `r ≠ 0`) is caught by 5 guards.
- **The reach is unchanged:** the trees are identical, and none has an `x`-free trig argument.

### 2. M-1: done; TP-S5, TP-S8a, TP-S8b and TP-S9 are true

**The new definitions.**
- `toTan`:
  - `front = none` or `bareX e` gives `.error .outOfClass`;
  - otherwise `pull = none` gives `.error .undefined`;
  - otherwise `.ok`.
- `inTanClass? e = (front e).isSome && !bareX e`.

**When `front` succeeds and `bareX e` is false, `pull` can fail only at an inverse, or a negative
power, of `0` in `K(t)`.** Its other failure points are unreachable:
- the `.x` case (`bareX` traverses the same constructors as `pull`, and neither enters trig
  arguments);
- `mult`'s `linT`/`ratioTo` (the same readers on the same arguments `front` accepted);
- `m.den = 1` (TP-S1c).

So `undefined` means only "an inverse of `0`", as the docstring says.

**TP-S9** (`inTanClass?_iff`) is true.
- **(⇒)** Take `α = q·a₀` and `β = q·b₀`, so `α ≠ 0` (characteristic 0, `q > 0`, `a₀ ≠ 0`).
  - Each node's multiple `r/q` is nonzero, and `Affine` holds by TP-S1b.
  - `RatTrig` follows by induction, since `¬ bareX` excludes the `.x` case.
  - `trigArgs ≠ []` because `head?` succeeded.
- **(⇐)**
  - `RatTrig`'s `sin`/`cos` arguments are `Affine`, so they contain no trig node, and `trigArgs`
    holds exactly the node arguments, all read by `linT` (TP-S1b).
  - The first form is `r₀·(α, β)` with `r₀ ≠ 0`, so `a₀ ≠ 0`.
  - Each ratio is `rᵢ/r₀ ≠ 0`, found by `ratOf?` (TP-S1a) and matching in both coordinates.
  - `qgcd > 0`.
  - `RatTrig` has no `.x` constructor, so `¬ bareX`.
- R2 tests both directions, with controls.

**TP-S5** (`toTan = .ok ⇒ InTanClass`) holds: `.ok` passes `front` and `¬ bareX`, so
`inTanClass? e`, and TP-S9 applies. v1's counterexample is refused now.

**TP-S8a** (`outOfClass ↔ ¬ InTanClass`) is true: `toTan` gives `outOfClass` exactly when
`inTanClass? e = false`, and TP-S9 applies.

**TP-S8b** (`undefined ↔ InTanClass ∧ ¬ TanValid`, given `K ↪ ℂ`) is true, given TP-S6 and
TP-S7.
- **(⇒)**
  - The class check passed, so `InTanClass` holds.
  - A germ model in which `e` is defined is one of TP-S6's models (`const_deriv`, `X_deriv`,
    `M z₀` of characteristic 0, any `TrigFns`). It would give `.ok`.
  - TP-S6's `φ` is injective in every such model: `θ₀′ = σ(q·a₀) ≠ 0`, so `t′ ≠ 0` (TP-S0b), so
    `t` is transcendental over the constants. `pull`'s zero `v` is therefore a zero subterm value,
    which `Defined` (conjunctive at `mul`, `inv` and `zpow`) excludes.
- **(⇐)** `toTan` is not `outOfClass` (TP-S8a). If it were `.ok`, TP-S7 at `hK`'s `κ` would give
  `TanValid`.
- The plan has the directions as the review asked (v1 L-1).
- R3 checks the honesty numerically: every `undefined` had an identically zero inverted subterm.

### 3. TP-S10 matches ADR 0052's `CompleteOn`

**The fields line up with A-D6.**

| A-D6 field | `TanCompleteOn` | proved by |
|---|---|---|
| `sound` | TP-S3's realizations (`κ : K →+* C`, `C` algebraically closed of characteristic 0, `TrigFns`, `X′ = 1`), under `e.Defined` | TP-S3 |
| `total` | `TanValid e → S e → ∀ why, run e ≠ .refused why` | TP-S6, then TP-S4 |
| `refused_of_invalid` | as in A-D6 | a computed problem is valid by TP-S7, so `¬ TanValid` forces a refusal |
| `refused_meaning` | `why.Meaning S e`, with `Meaning` taking `S` as A-D3 does | TP-S8a, TP-S8b |

- `Valid` is "defined in some germ model". This is the realization-side notion that ADR 0052's
  `inp.Valid` plays for curves.
- `hK : Nonempty (K →+* ℂ)` is needed: without an embedding, `TanValid` is empty, and
  `refused_of_invalid` would force every input to be refused.
- `ℚ`, `FQ k` (TP-S7b with `evalFQ_exists`), `QF d` and `NF P` all embed.

**The proof plan in TP-S10's docstring is sound.**

**Rules R1–R2.**
- `S = InTanClass` is syntactic and mentions no run, producer or oracle (R1).
- It contains valid inputs that the run answers. The guards exhibit `integral` on `sin x`,
  `sin x·cos x`, `1/(2 + cos x)`, `sin(ax + b)` over `FQ 1`, …, and their validity is TP-S7.
- The class has no `notElementary` (TP-S4), so R2 (b) asks only for `integral`.
- No `@[implemented_by]` or `@[extern]` (R2 (a)).
- The `ConstSpan` instances are computable and exercised through the interface by the `FQ 1`
  guards (R2 (c)).

**Differences from A-D6.** `[CharZero L]` is omitted harmlessly (L-3). `undefined`'s meaning
mentions `S` (L-1), which breaks the monotonicity A-D6 has but leaves TP-S10 true.

### 4. The four equivalent mutants are genuinely equivalent

I checked each against the code.
- **M6** (`mult` drops `m.den = 1`).
  - `mult` is called only by `pull`, only from `toTan`, after `front` succeeded.
  - Each node's ratio is one of `front`'s `rs`: `trigArgs` lists every node argument, and `pull`
    never enters an argument.
  - `rs` is nonempty, with every entry nonzero, so TP-S1c gives `r/q ∈ ℤ`.
  - The reason now cites the nonzero ratios.
- **M9b** (`pull` reads `.x` as `t`). `pull`'s `.x` case is reached only for an `x` outside every
  trig node. Then `bareX e = true`, and `toTan` refuses before `pull` runs. M9 (which mutates
  `bareX`) and M22 (which drops the check) are caught, so the reason does not rest on an untested
  check.
- **M11** (`front` without `a₀ = 0`).
  - With `a₀ = 0`, every ratio is `ratOf?(a/0) = ratOf? 0 = some 0`, which `ratioTo` refuses.
  - The forms list contains the first form, so `mapM` fails.
  - The guards on `sin 0` and `sin 2` exercise this. The reason's location is corrected (v1 L-5).
- **M23** (`front` without `q = 0`).
  - `qgcd` of a nonempty list of nonzero rationals is positive: the `Nat.gcd` fold from `0`
    becomes the first `|num| > 0` and stays positive, and the `lcm` of the denominators is at
    least 1.
  - So the check never fires.

### 5. TP-S0c: true (L-3)

### 6. The re-runs reproduce

| check | ADR | here |
|---|---|---|
| compile | 57 guards, 18 `sorry`, exit 0 | the same |
| mutation | 20 caught + 4 equivalent, `--strict-listings`, exit 0 | the same, row by row (below) |
| failure sites | 18 rows `ok`, exit 0 | the same, with `?`-names checked by hand (L-2) |
| reach | 4,542 `integral`, `inTanClass?` true on all 5,972 | reproduced from the records, and on a re-run sample |

## Mutation

Command:

```
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 -u mainscripts/mutate_common.py mut/mutants.json \
  --root ~/scratch/wt-review-adr53v2 --timeout 900 --memory-max 12288 --strict-listings
```

It used `origin/main`'s harness (`479d6305`) and its `proclimit.py`. It took 23 m 58 s, alongside my probe compiles, and exited **0** (`mutants.out`).
- **BASE:** `BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (52.6 s, peak 4875 MB)`.
- **Caught (number of `#guard` failures):** M1 (7), M2 (4), M3 (1), M4 (1), M5 (3), M7 (1), M8 (1), M9 (3), M10 (1), M12 (28), M13 (3), M14 (11), M15 (1), M16 (1), M17 (9), M18 (2), M19 (5), M20 (2), M21 (1), M22 (2). Every row matches the ADR's §8 table.
- **M6, M9b, M11 and M23:** survive, listed equivalent with the ADR's reasons. All four are genuinely equivalent (answer 4).
- **Summary:** 20 caught, 4 equivalent, 0 required, 0 unexplained survivors, 0 stale listings, 0 timeouts, 0 memory; exit 0. This is identical to the ADR's.
- **Proofs-on mode:** none, since every statement is `sorry`. The ADR leaves the meanings' negative controls (`TanValid`, `TanRefuse.Meaning`, `TanCompleteOn`) to the build's statement check, which is acceptable for a draft. That check should include a perturbation of `Meaning`, such as `.undefined ↦ True`, and of `TanCompleteOn` (a field dropped), as ADR 0052's P5/P6/P10/P11 do.

## Verdict

**v1's blocking findings are resolved.**
- **H-1:** `ratioTo` refuses a zero ratio. The run agrees with TD8 in every order, and
  **TP-S5 is now true**. Guards, a failure-site row, M19 and the generated test R2 back it.
- **M-1:** typed refusals, the class check first, and `undefined` meaning only an inverse of `0`.
  - **TP-S8a and TP-S8b are true**, and so is TP-S9 (`inTanClass?` decides the class on the input
    alone).
  - **TP-S10 matches ADR 0052's `CompleteOn`** field for field, and satisfies R1–R2.

**The rest:**
- TP-S0c (L-2's lemma) is true.
- All four equivalent mutants are genuinely equivalent.
- The compile, mutation and failure-site re-runs and the reach reproduce.

**The three Low findings:**
- **L-1:** a one-line TD7 change, worth making before sign-off since TD7 is being signed off. It is
  not a correctness defect in any stated claim.
- **L-2:** a checker gap, already reported by the author, with one more instance and a forgery
  control. It is a trust-base change for the lead.
- **L-3:** information.

**ADR 0053 draft v2 is ready for sign-off.** L-1's one-line TD7 change is recommended first,
or recorded as a decision.
---

## Provenance

- **The reviewer was a top-level session,** `f3832cfe-bc51-4235-a292-c7e4acc6a022` (project
  `-home-claude-risch`; the session that also reviewed draft v1). It is not a sub-agent: none of
  the transcript's 2,969 records has `isSidechain` set.
- **Checked by script** (`~/scratch/adr53/prov2/prov53v2.py`), run as
  `python3 prov53v2.py ~/.claude/projects/-home-claude-risch/f3832cfe-bc51-4235-a292-c7e4acc6a022.jsonl`.
  It replays the reviewer's three writes of REPORT.md in order (a `Write`; a heredoc Python that
  fills the `MUTATION_RESULT` placeholder from the reviewer's `mutants.out`, replayed on a copy of
  that file; a `sed -i`) and compares the result with the file. Output:

  ```
2026-11-22T12:08:45.206Z Write /home/claude/scratch/review-adr53v2/REPORT.md
2026-11-22T12:09:56.323Z Bash cd ~/scratch/review-adr53v2 && python3 - <<'EOF' import re r=open('REPORT.md').read() m=open('mutant
2026-11-22T12:10:02.607Z Bash cd ~/scratch/review-adr53v2 && sed -i 's|which I removed at the end.|which I removed at the end. I u
writes: 3
replayed == file: True
final write's `cat REPORT.md` output contains the file: True
  ```

  The replay equals REPORT.md. The session's final chat message is a summary (2,275 characters),
  not the report; it says the full text was printed by the last command, and the output of that
  command (`… && cat REPORT.md`, the third write above) contains REPORT.md in full.

## The lead's decision (2026-11-22), verbatim

> ADR 0053 re-review: copy ~/scratch/review-adr53v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check. Signed off, with L-1
> fixed: .undefined ↦ ¬ TanValid e (no scope), so TanCompleteOn is
> monotone in S; add not_mono's fixed counterpart as a test. L-3: note
> that [CharZero L] is derivable in TanCompleteOn.sound. L-2 is with
> the main session (check_failure_sites.py and ?-names, including
> ratOf?_spec). Record the sign-off, merge the ADR docs-only under the
> lock, and build the tan-pullback stage under its stop triggers
> (trigger 1 at 9,000; the corpus trigger), stopping for trust-base
> sign-off before the gate. Carry on with the tower-builder
> measurements in parallel if they aren't done.

## Resolutions (ADR 0053 v3, signed off)

- **L-1:** fixed as directed. TD7: `TanRefuse.Meaning S e .undefined := ¬ TanValid e` (no scope;
  `outOfClass ↦ ¬ S e` unchanged). TP-S8b and TP-S10 are unchanged. The fixed counterpart of the
  re-review's `not_mono` is in Appendix B: `TanCompleteOn.mono` (for `S' ⊆ S`,
  `TanCompleteOn S run → TanCompleteOn S' run`), proved, no `sorry`; and, for the re-review's
  `eU = 1/(sin² x + cos² x − 1)` and its scope `InTanClass e ∧ e ≠ eU`, the meaning of `eU`'s
  `undefined` refusal is `¬ TanValid eU` by `Iff.rfl`, with a guard that `tanRun eU` refuses
  `undefined`.
- **L-2:** with the main session (the lead): `check_failure_sites.py` and names containing `?`,
  including `ratOf?_spec`. Not changed here (trust base). The ADR's §7 note now names both skipped
  names (`inTanClass?_iff`, rows 1 and the class row; `ratOf?_spec`, row 4) and the re-review's
  forgery result, and records the hand checks (`grep -n "^theorem <name>"` on v3's `Draft.lean`: lines 598 and 441).
- **L-3:** noted in TD9's docstring: `sound` binds no `[CharZero L]`; it is derivable
  (`algebraMap C L` injective, `C` of characteristic 0).
- **Checklist re-run on v3:** draft and tests 0 errors, 18 `sorry` (the statements), 58 `#guard`s
  pass, `TanCompleteOn.mono` proved, exit 0; failure-site check 18 rows `ok`, exit 0; mutation
  (strict, the same spec) 20 caught, 4 equivalent, exit 0 (one more failing guard for M1, M7, M12
  and M20: the new `eU` guard). Details: ADR 0053 § "Changes in v3", §8, § "Commands run".

