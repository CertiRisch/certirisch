# ADR 0051: S2b, exp towers over a constant field `K₀` (over `FQ k` first)

**Status:** **Signed off (the lead, 2026-12-01): v3.4** (C-S2 over the builder with ADR 0055 amendments F and S′, C-S9c its named dependency; the `notFree` half its own later ADR). Build in stage order (S2b-F, S2b-A, S2b-E, S2b-M, S2b-R, S2b-W, S2b-C, S2b-P with S′, S2b-S), each stage gated with its trigger and a checkpoint, stopping for trust-base sign-off before each gate. **v3.4 (2026-12-01): the lead's decisions on the v3.3 re-review, v3.11.** Amendment F is signed off and merged (`fb4695fb`). Amendment S′ is built in form (a) on `adr55-amendSp`: amendment S's fuel-64 search, then `Nat.find` over C-S9c, which is now stated in ADR 0055 (a `sorry` until S2b-P; S′ lands with it). The lead's conservativity guard holds (`log 2·log(c₀+1)·log 5·x` through `integrateC`: gen `integral`), and so does the perturbation (first stage dropped). V-2: `gE` and `gF` are answered with every proposer (refusal → answer), and M40's honest guard is retired (caught by `lgDep`'s forgeries and `repZ`). V-3: known debt 33. Draft: 29 `sorry`s, 185 guards, NegCD 26/26, mutations 45 caught + 3 required, library mutants 4/4. Earlier, **v3.3 (2026-11-30): the lead's decisions on the v3.2 re-review, v3.10; stopped for the re-review.** Amendment S is merged (`d7121d5f`). R-1: ADR 0055 amendment F (`adr55-amendF`) bounds `expVecs`' coprime-base fuel by the size (`Nat.log 2 (Π ns) + 1`) and makes `pointsFor` lazy (R-7, same answers, proved); a trust-base change awaiting sign-off, known debt 32 until it lands; the sweep found no other count-bound fuel with size-growing work besides the known `searchFuel`. R-2: a per-entry search (`outSpanAt` or `relAt` per entry, soundness by `indep_of_prefixes`), C-S9c restated for every `(bs, κ)` with nonzero entries and a lawful representative; S′ re-estimated 120–260. R-3: a lawful representative on C-S2 (`exists_lawfulRep`). R-4: v3.9's premise corrected; M40's honest guard is `gF` (under amendment F `log 2·log(2¹⁴⁰)·e^{x²}` is re-based, an R-1 guard). R-5: one list of re-typed bodies. R-6: B-S5e at the call shape. Earlier, **v3.2 (2026-11-30): the lead's second decision, v3.9; stopped for the re-review.** ADR 0055 amendment S is built on `adr55-amendS`: the builder's `logRel` and `logIndep` also try a searched point. It is not merged: its statement-check change is a trust-base change and needs the lead's sign-off. Against it, every measured in-scope input is answered (0 non-free ledgers, v3 had 2), and `gD`, `gD2` and `gD3` are guards. C-S2 is still not presented for sign-off as is: the constructed `gE` defeats the builder's 64-point fuel, so C-S2 is offered together with amendment S′ (`Nat.find` over C-S9c). S2b-P reuses K0-P1 (Schur); the total is re-estimated at 10,030–23,730. Earlier, **v3.1 (2026-11-30): the lead's decision on the scope failure (option A, made complete), v3.8; stopped for the re-review.** The point search is built (soundness proved for any proposer; termination and completeness are S2b-P's goals, the termination argument corrected in v3.8 item 2); v3.3's two inputs and the `log(((c₀−3)(c₀−7)+1)·eˣ)` case are guards, answered. **A third in-scope failure** (`log 2·log(c₀+1)·log(2c₀+2)·e^{x²}`: ADR 0055's `logRel` misses a relation) keeps C-S2 off sign-off; its fix is an ADR 0055 amendment, the lead's call (v3.8 item 5). Earlier, **v3 (2026-11-30): the lead's split after the v2 re-review.** S2b without the full `notFree` half: the headline C-S2 on the re-derived input-only scope `S2bInR` (no exp's argument mentions a log), measured against ADR 0055's builder (v3.3), signed off only if its proof obligation holds. **It does not hold: C-S2 fails on two measured in-scope inputs** (`log 2·log(c₀+1)·e^{x²}`, `log 4·log(c₀+1)·e^{x²}`: a false "not free" from `ledgerFreeB`'s two fixed points), so C-S2 is stated but not presented for sign-off; options A–C in v3.3; soundness on every input for any parameters and proposers (C-S7); the `notFree` half's completeness is its own ADR, built last. C-S2F withdrawn (re-review N-3). Per-stage triggers (v3.5). Reserved in `RESERVED.md` (`f6a7c1a7`).

**Requested by the lead (2026-11-21):** "draft S2b (exp towers over K₀, now over FQ k), since its
parametric reach is the largest remaining: the ~14,000 entries the reach report counted."

**Inputs:** ADR 0039 §13 (S2b named) and its status note `notes/2026-11-19-adr39-status.md`
("Deferred"); the stage comparison `~/scratch/stage-compare/REPORT.md` (S2b's content, estimate,
risks); the reach report `~/scratch/rubi-explog/REPORT.md` (untrusted classification of 51,837 Rubi
entries); ADR 0044 (the parametric front end, which refuses exp steps: "an exp step (S2b)");
ADR 0047 (`FQ k`, on `main` since `e32213b`); ADR 0044 amendment A (draft: P-S9 over `FQ k`).

## Summary

1. **What S2b is.** ADR 0039's run over a `ConstSpan` constant field `K₀`, `rischK₀`, handles log
   towers only; exp steps answer `notYetImplemented` there. S2b extends it to exp (and mixed)
   towers: P11a/P11b's exp path over `K₀` (`runUW`'s exp dispatch, the exp oracles and their
   integrality lemma, B1, K1 `IsQLogForm` over `K₀`, `intLimFrom`'s path), the model and
   realizations at exp steps, and ADR 0044's front end without its exp refusal.
2. **Its reach is parametric** (the reach report, untrusted upper bounds):
   - **exp/log with parameters: 4,460** (1,711 with an elementary Rubi answer);
   - **trig/hyperbolic with symbolic arguments: 9,775** (7,183 elementary), e.g. `Sin[a + b x]`;
   - parameter-free: at most 58 new verdicts.
3. **The trig part needs `i`.** `sin(a + bx)` as exponentials needs `e^{i(a+bx)}`: constants
   `ℚ(i)(c)`, which `FQ k` (over `ℤ`) is not. Two routes: `FQ k` over `ℤ[i]` (or ADR 0039's O0c,
   explicit algebraic constants), or a tan pullback over `ℚ(c)(t)` that reduces it to rational
   functions over `FQ k` (S2's level, no exp run). **Decision 3.**
4. **Estimate** (the stage comparison's structural estimate, before this ADR's own measurement):
   6,100–13,300 raw in place, 16,200–30,200 as copies beside; a 2× composition factor on the
   dispatch soundness raises the upper bounds to about 15,000 and 32,000. **Decision 1.**

## A reach spike first (checklist item 9; the stage comparison's risk 3)

ADR 0022's lesson: measure through the Lean entry points before signing an estimate. S2b's run does
not exist, but **its front half does**: ADR 0044's `integrateP buildS` builds and checks the tower
(`repOfS`: ADR 0018's walk, then `checkTowerS`) and refuses exp towers only after that check
("an exp step (S2b)"). So, through Lean, over `FQ k`, compiled, no lock:
- **R1:** select the parametric exp/log entries (the 4,460; `run_paramcorpus.py`'s selection with
  exp steps admitted) and write them as `ExprK` trees;
- **R2:** run `integrateP buildS` over `FQ k` and count the entries that reach the exp refusal
  (a regular, checked exp/log tower over `FQ k`): **the upper bound on S2b's reach that its front
  half admits**, with the tower sizes (`n`, the number of exp steps) and the time to the refusal;
- **R3:** for the trig part, the same with the tan pullback's precondition (every exp argument
  `i·q·x`) counted, to size decision 3.

Untrusted parts (the selection, the trees) as in ADR 0044's runner. Estimate: a scratch day, plus
`speccorpus`'s mode reused (the refusal is already an answer string).

## Decisions for the lead

1. **In place or copies.** P11b's ten provenance bodies are signed off (CLAUDE.md), so in place
   means signing off their types generalized to `K₀` (the `ℚ` instance pinned `rfl`-equal to
   today's bodies by the statement check), as ADR 0044's P-C0 did for ADR 0018. Copies beside avoid
   that and cost about 2.5×. **Recommended: in place** (the lead inclined to it, ADR 0039 status
   note).
2. **The field.** `ConstSpan`-generic (`FQ k`, and `QF d`/`NF P` through `ConstCoords`), as
   `rischK₀` is today. **Recommended: generic**, with `FQ k` the measured instance.
3. **The trig part (9,775).** (a) `FQ k` over `ℤ[i]` (Gaussian integers; the same proofs with
   `MvPolynomial … ℤ[i]` meanings) so trig rewrites to exp over `ℚ(i)(c)`; (b) O0c (explicit
   algebraic constants, deferred from ADR 0039 M3, 1,000–1,400 raw); (c) a separate, smaller stage:
   the tan pullback over `ℚ(c)(t)` to S2's level, no exp run. **Recommended: decide after R3**; (c)
   looks cheapest if the pullback's precondition holds for most of the 9,775.
4. **The exp integrality lemma over `K₀`** (the stage comparison's risk 2): over `FQ k` a
   non-integer coefficient of the monic resultant is read by `ConstSpan`'s frame; new mathematics,
   small. In scope (no alternative).
5. **The run order:** R1–R3 first, then the Lean draft with the estimate re-based on R2.

## Stop triggers (proposed)

1. The running total passes the in-place upper bound (15,000 raw with the composition factor).
2. R2 admits fewer than 1,000 of the 4,460 exp/log entries (S2b's front half refuses most): stop and
   report before drafting.
3. Any disagreement with Rubi's kind of answer (rule 14).
4. Any signed-off body or statement edited beyond decision 1's sign-off.

## The lead's decisions (2026-11-21)

"S2b: go with R1–R3 first (the measured upper bound through integrateP over FQ k; R3 sizing the
tan-pullback precondition). Decisions: (1) in place, approved in principle, with the ℚ instance
proved rfl-equal to today's P11b bodies, pinned by the statement check, the generalized bodies
reviewed; (2) generic over any ConstSpan field, FQ k the measured instance; (3) the trig part
decided after R3, with option (c) (a separate tan-pullback stage over ℚ(c)(t), no exp run) weighed
seriously. Your stop triggers agreed. Report R1–R3, then the S2b Lean draft."

## R1–R3 results (2026-11-21)

Measured in scratch (`~/scratch/s2b-reach/`, correctness mode, no lock, nice 19, 16 GB cap per
compile); the R2 numbers come from the compiled Lean entry point (`speccorpus paramff`, i.e.
`integrateP` with the `buildS` producer over `FQ k`), not from a prototype (checklist item 9).

- **R1 (the entries).** Of the reach report's 4,460 parametric exp-tower entries, 4,446 were
  written as `ExprK` trees over `FQ k` (1–16 parameters; `F^g` became `exp(g·log F)` with
  `log F` a fresh parameter, a symbolic power `bᵐ` became `exp(m·log b)`); 14 were rejected by
  the scratch writer (8 log, 3 power, 3 head forms).
- **R2 (through `integrateP` over `FQ k`, 120 s per entry).**

  | outcome | entries | Rubi-elementary | of which `S-A` / `S-E` |
  |---|---:|---:|---|
  | tower checked, refused only at "an exp step (S2b)" (**S2b's admitted set**) | 2,032 | 725 | 1,335 / 697 |
  | "no representation offered" (the untrusted producer `decideS` found no tower) | 1,929 | 845 | 365 / 1,564 |
  | timeout (120 s) | 485 | 131 | 294 / 191 |

  Peak RSS ≤ 120 MB throughout; the admitted entries' median time is 0.3 s. Stop trigger 2
  (fewer than 1,000 admitted) is not hit. The 1,929 producer refusals are mostly symbolic powers
  of sums (1,266, e.g. `x^(2n−1)·(a+b·xⁿ)`) and exp/log mixtures (448); the producer, not the
  checker, is what fails there, so by §G.4 they are a producer-completeness item for S2b (the
  Lean reference producer), not a measured limit of the checked path. The timeouts are mostly
  symbolic powers of sums with six or more parameters.
- **R3 (the tan-pullback precondition).** Of 9,775 parametric trig/hyperbolic entries, 6,585
  (6,546 Rubi-elementary) are one-form pullbacks: a single affine argument, `x` only inside the
  trig functions, integer powers (6,572 trig, 13 hyperbolic). Excluded: non-integer powers 1,380,
  `x` outside the trig functions 1,065, nonlinear argument 661, several affine forms 82, no trig
  head 2. This sizes option (c) (a separate tan-pullback stage over ℚ(c)(t), no exp run).

**Upper bound.** S2b's checked path admits 2,032 entries today; a complete Lean producer could
raise that by up to 1,929, and the 485 timeouts are undetermined. These are upper bounds: S2b
answers an admitted entry only if its exp step is decided.

Scripts and data: `~/scratch/s2b-reach/` (`r1.py` → `s2b_entries.json`, `r2.py` →
`r2_results.json`, `r3.py` → `r3_results.json`); R2 ran `wt-adr47b`'s compiled `speccorpus`
(`main`'s ADR 0047 code). No stop trigger fired: 2,032 ≥ 1,000 admitted; no Rubi comparison
applies yet (no exp step is answered).

## The lead's decisions on R1–R3 (2026-11-21), verbatim

> Decision 3: option (c), first: a separate tan-pullback stage over ℚ(c)(t) (6,585 entries;
> reusing S2's log-tower run and the trig route's pullback), with its completeness under the
> precondition stated. The 1,929 producer failures: a separate stage before S2b: a complete Lean
> tower builder (the Risch structure theorems deciding algebraic independence of exp/log terms,
> symbolic powers as exp of log), serving every front end. Order: tan-pullback stage, tower
> builder, then S2b.

So S2b (this ADR) comes third, after the tan-pullback stage and the tower builder; each has its own
ADR. S2b's trig part is the tan-pullback stage's, and its admitted set will be re-measured once
the tower builder replaces `buildS`.

## v1 (2026-11-29): the Lean draft

**Requested by the lead (2026-11-29), verbatim:**

> After ADR 0055 is marked complete: next is S2b (ADR 0051), exp towers
> over K₀ and with parameters, the counterpart of ADRs 0039/0044 for
> exponentials, consuming the tower builder's certificates. Draft ADR
> 0051's next version from where it stands: fold in the S2b integrality
> spike (logIndepFQ and the split into SF and independence-hypothesis
> cases, with the dumToRat reader fix, known-debt), the tower builder's
> actual interface (towerBuilderFQ, the withW/notFree exits and their
> answer-level limitations, known-debt §26), and a headline in
> CompleteOn form for exp towers. Lean texts for every new statement,
> the full checklist with the degenerate-settings rows run mechanically
> (transcendental constants, call-site generality, ring maps needing
> K-linearity), estimate and stop triggers; stop for my review brief.

**Files** (`notes/decisions/0051-draft/v1/`, copied from `~/scratch/adr51/v1/`):

- `Draft.lean` (711 lines): Parts A, B and C, with every definition and statement. It compiles
  against `main` (`dd4aaca4`, plus TB-S9's branch, which adds only `Risch/TB/Instance.lean`)
  under the 16 GB scope. It has 14 `sorry`s, all of them goals named below.
- `TestsA_body.lean`, `TestsB_body.lean`, `TestsC_body.lean` (205 lines): 70 `#guard`s (29, 27, 14)
  appended to the draft. Every guard passes. (Commit `c05b084a`'s message says 83: wrong; 70 is the
  count, `grep -c '^#guard'`.) The negative control appends false guards, and each fails with "did
  not evaluate to `true`" (`NegA.lean` and `NegB.lean` in scratch).
- `mutants.json` and `mutants.out`: the shared harness (item 8).

**Where S2b plugs in.** On `main` there are two exits that S2b answers:

- ADR 0044's `integrateP` refuses "an exp step (S2b)" after a checked `buildS` tower. R2 counted
  2,032 entries there.
- ADR 0055's `integrateC` answers `toS2b` for a checked builder tower with an exp step. ADR 0055's
  reach run counted 1,549 built entries there, all with an exp step.

`RunParamsK`, `runXK`, `rischK₀`, `integrateP`, `integrateC` and TB-D6–D8 are all unchanged.
S2b adds a run beside them (`runXE`, `rischK₀E`, `integrateE`) and proves it conservative on what
they already answer (B-S4, C-S3).

### v1.1 What changed since v0.2

1. **The tower builder exists** (ADR 0055 complete once TB-S9 merges). S2b consumes it **only
   through the interface `TowerBuilderFQ k`**:
   - `build` and `checked` (the certificate passes `repOfC`);
   - `complete` (on `sfIn` inputs in the class, `build` returns a certificate);
   - `refused_meaning` (TB-S6);
   - `ledger_free` (TB-S10).

   `integrateE` takes any `B : TowerBuilderFQ k`, and the headline holds for every such `B`, so for
   `towerBuilderFQ k` (TB-S9).
2. **The integrality spike is folded in** (Part A; `0055-draft/s2b-int/SPIKE.md`):
   - N1: the lawful reader `spanToRat`, which fixes `dumToRat` (known-debt §11);
   - N2: Lemma II, proved, and the executable `noPosIntRootK`;
   - N3: Lemma IV, proved;
   - N4: the completeness of the weak normalizer over `K₀`, stated as a field of `TotalE`
     (`rdeE_ok`).

   The SF / independence-hypothesis split is v1.4.
3. **The exp run over `K₀`** follows ADR 0039's template (Part B):
   - components as parameters (`RunParamsE` extends `RunParamsK` with `stageE`, `rdeE`);
   - every component answer is checked by the run (`checkOkEK`, `rdeCheckK`);
   - the obligations are concrete propositions (`SoundE`, `TotalE`), discharged by the `K₀`
     instance `RunParamsE.dyn`.

   P11b's ten provenance bodies are not edited. The exp path's helpers they call are re-typed in
   place (decision 1) and used as `dyn`'s components; their `ℚ` instance is pinned (B-S5).
4. **The headline is in `CompleteOn` form** (Part C, `ExpCompleteOn`, C-S2), with one stated
   deviation from A-D6 (decision 3 below).

### v1.2 Decisions for the lead

**Decision W (the builder's claim-nothing exits; the main decision).** Under ADR 0052's rule R1
the scope must be a predicate on the input alone. Two of the builder's exits claim nothing on
inputs inside any such scope:

- **`withW`:** a certificate with a witness generator. It arises when a log's argument splits into
  several new pieces over the coprime base (`bstep`, the multi-piece branch). CE2,
  `exp(½·log x²)`, is `sfIn` and in the class, and its certificate has a witness (ADR 0055
  guards N1 and V3′).
- **`notFree`:** no descent, and a ledger not certified free. Example: `x + e^{½ log 2}` (V6′,
  `sfIn`). The re-basing fallback also produces it: `notes/known-debt.md` § 27, "The tower
  builder's re-basing fallback gives a non-free ledger (answer-level limitation for S2b)". The lead
  wrote §26; it was renumbered 27 at the merge with main, ADR 0055 § "Recorded, as the lead asked".

No predicate on the input alone is known to exclude either exit. So the headline C-S2 (`total` on
`S2bIn`) is false unless S2b answers them. Measured on ADR 0055's 158-entry sample (item 9): no
certificate with a witness, and no non-free ledger.

- **(a) S2b answers them (recommended).**
  - `withW`: the review's route (ADR 0055 § "Moved to a later ADR", item 1). Realize each witness
    generator `log u` in a log-closed extension `L' ⊇ L` where `φ(u) ∈ S.P`. Run there. Transfer
    `integral` down trivially, and `notElementary` by Liouville over `L'`.
  - `notFree`: run over `K' = FQ(k+J)` with the symbols generic.
    - **`integral` transfers under any reading consistent with the ledger.** An equality maps
      under every differential homomorphism. `CertInA` gives the domain facts. **(Corrected 2026-12-03, S2b-C's spike:** this holds only for a reading that is a homomorphism on the certificate's data, i.e. `κ'` on `FQ(k+J)`; v2's subring specialization `ψ` is not, and the parts' certificates need not lie in its domain. `integral` answers carry `κ'`, conditional on independence; see "S2b-C: the spike and the lead's decisions".)
    - **`notElementary` does not transfer from a non-free ledger as it stands.** The integrand is
      `Σ σ-monomial · fᵢ`. A relation among the symbols can make a non-elementary generic
      combination elementary after specialization.
    - So option (a) needs a **one-day spike** before the build, for the `notElementary` side on
      `sfIn` inputs. There, TB-S8a puts every tower generator over `K₀`, so the symbols enter only
      as constant coefficients of the top.
    - The plan: decide by **re-running over `K₀`** with the relation substituted, which keeps the
      answer unconditional. If the spike finds no route, that half falls back to (c).
  - Estimate: +1,300–3,200 raw (v1.6).
- **(b) A narrower scope that provably excludes both exits.** I know of no such input predicate
  that does not mirror the builder (R1 forbids "a scope defined through the run").
- **(c) Keep both as refusals** (`RefuseE.witness`, `.notFree`), with the weaker headline C-S2c:
  `total` allows exactly these two named exits. Cheaper, but the result is not `CompleteOn`.
  Because its exceptions are defined through the builder, it is the R1 problem in another form.

**Decision K1 (a new definition needing sign-off).** On exp towers `IsQLogForm` (K1-D1, signed off
2026-11-08) has `ℚ` coefficients. Over `K₀`, `x^c = exp(c·log x)` with `c ∉ ℚ` is not of ℚ-log
form. K1 serves B1's decidedness (never `undecided`), which here is `TotalE.rdeE_ok` (`rdeE` never
`err` where today's run would be `undecided`).

- **Proposed:** `IsK₀LogForm α := α = Dc + Σ cᵢ·Dhᵢ/hᵢ` with `cᵢ ∈ K₀`. It is a new definition
  that a signed-off statement depends on, so it needs sign-off (CLAUDE.md).
- The residue argument moves from "residues in `ℚ`" to "residues in `K₀`". It needs only that the
  residues are constants (spike §6).
- B1's `b1Target` solves with `spanQ`. Over `K₀` it needs `spanQS` (ADR 0039's span over
  `ConstSpan`).
- Its Lean text is given at S2b-4 with its sanity tests, as for every definition (the definitions
  rule). v1 asks only for the decision to generalize K1 rather than leave exp towers over `K₀`
  `undecided`.

**Decision 3 (the stated deviation from A-D6).** `ExpCompleteOn` has no `refused_of_invalid`.
- An input that is formally defined but defined in no `cS r` at real parameter values builds. An
  example is `log(−1 − x²)`: TB-S6's `undefined` is claimed only when the builder meets a `0`.
- Its answers are about no function: `sound` assumes `Defined`.
- Alternative: add a validity pre-check to S2b's run, deciding `ValidC` before running. That is a
  decision procedure for definedness in `cS r` at some real point. I know of none that is
  executable over `FQ k`.
- Recommended: the deviation, recorded in C-D8's docstring.

**Decision 4 (scope).** `S2bIn := InTransClass ∧ sfIn`. ADR 0055 left the conditional
(independence-hypothesis) class to a later ADR. S2b follows: off `sfIn`, `integrateE`'s answers are
still sound (`sound` has no scope), but `total` makes no claim there. Recommended: as stated.

**Decision 5 (conservativity at `ℚ`: by kind, not `rfl`).**
- Today's `runUW` has two exp drivers: `runUcoreWith` on `isLogBelowExpB` towers, `stepExpR`
  elsewhere. `runXE` has one exp step (`stepExpK`, `stepExpR`'s shape).
- So `rischK₀E` at `ℚ` is not `rfl`-equal to `risch`. B-S5 instead proves that it answers the same
  kind on every `ℚ` tower; today's `risch` never answers `unknown` (`risch_ne_unknown`).
- Decision 1's `rfl` pin applies to the re-typed bodies that become `dyn`'s components. **(Amended
  in v3.10, R-5: the authoritative list is v3.10 item 6's table.** This list named `stripG`,
  `candG`, `intOfG` and `intLimFrom`, which are not re-typed.) The statement check pins each one's
  `ℚ` instance against today's text.
- Recommended: as stated.

### v1.3 The tower builder's interface, as S2b uses it

| field | S2b's use |
|---|---|
| `build`, `checked` | `integrateE.fromBuilder` calls `B.build`; `checked` excludes `RefuseE.unchecked` on every certificate (C-S2's `total`) |
| `complete` | on `S2bIn ∧ ValidC` inputs `B.build` gives a certificate (C-S2's `total`) |
| `refused_meaning` | `RefuseE.builder w` means `w.Meaning e₀` (C-D7, C-S2's `refused_meaning`) |
| `ledger_free` | `ranGen` only with a certified-free ledger (C-D3), as TB-D6 |

The builder's limits, and what S2b inherits:

| exit | when | S2b |
|---|---|---|
| `withW` | a multi-piece log split (CE2) | decision W |
| `notFree` | no descent and a non-free ledger (V6′; re-basing fallback, known-debt § 27) | decision W |
| `outOfScope` (`"fuel"`, `"repeat"`, `"not sfIn"`, `"undefined after a witness generator"`) | never on in-class `sfIn` inputs: TB-S8 (`buildFQ_complete`, as merged) excludes every refusal there with no exception (TB-S12, `loopA_no_repeat`, `bpass_undef_cls`); v3's exponent bound `maxEDiv` is no longer in the code (checked: no occurrence in `Risch/TB/`) | none: C-S2's `total` uses `TowerBuilderFQ`'s `complete` as is |
| `rootOverLog` | out of the class (TB-S6) | outside `S2bIn` |
| `undefined` | `¬ValidC` (TB-S6) | outside `ValidC` |

### v1.4 The integrality spike, folded in (Part A)

| item | Lean | status |
|---|---|---|
| N1: the reader | `spanToRat` (A-D1), `spanToRatInst`, `spanToRat_lawful` (A-S1) | def; A-S1 goal (spike: 80–150 lines) |
| N2: Lemma II | `fam`, `coordPoly`, `eval_eq_zero_iff`, `ne_zero_iff`, `noPosIntRoot_iff` (A-S2) | **proved** (the spike's proof, moved into the draft) |
| N2: the test | `coordPolys`, `noPosIntRootK` (A-D2), `noPosIntRootK_iff` (A-S3), `noPosIntRootK_ofQ` (A-S3b) | defs; goals |
| N3: Lemma IV | `NoPosIntRootEvK`, `.Check` (A-D3), `.sound` (A-S4), `.ofQ` (A-S4b) | **proved** (no hypothesis on the constants; only an injective `ι`) |
| N4: completeness over `K₀` | ~~`TotalE.rdeE_ok`~~ **corrected 2026-12-02 (E1b-T1/T2):** not used by `TotalE` (`stageE_ok` and `rdeE_ok` need only the witness `q ≠ 0`); N4 serves the soundness of a `no` (`SoundE`, E2) (the weak normalizer's witness `r₀ ∈ K₀[z]` exists for squarefree `r` when `Const(level) = K₀`) | goal, for E2 |

**`dumToRat` (known-debt §11).**
- `dyn`'s exp components read rationals with `spanToRat`, lifted to levels by
  `fracToConst_lawful`/`toRatLawful_frac`.
- `dumToRat` stays only where it is today, as an unused section instance on the log path.
- At S2b-1 the debt entry is marked resolved on the exp path, and a guard asserts the fix: TestsA
  shows `dumToRat` reads nothing and `spanToRat` reads `3/2`, `c₀ − c₀ + 2`, `c₀/c₀`.

**The SF / independence-hypothesis split (spike §4) is unchanged.**
- Everything in Part A is formal over `K₀ = FQ(k+J)`. None of it mentions the ledger symbols'
  realized values.
- On `S2bIn` (`sfIn`) inputs:
  - with a descent (`ranAbs`), the run is over `FQ k`, and the answers are unconditional at real
    parameter values (C-S1);
  - without one (`ranGen`), the symbols are generic parameters. Their `notElementary` needs the
    ledger free, which `ledgerFreeB` certifies (TB-S10, through `logIndepFQ_sound`, TB-S10a).
- The independence hypothesis (`IndepRun`) case is outside `S2bIn` (decision 4), as in ADR 0055.
- S2b adds no new hypothesis and no new class of conditional answer. `logIndepFQ`'s role is
  unchanged: it is the check behind `ledgerFreeB`.

### v1.5 The statements (every new one, with its Lean text in `Draft.lean`)

| id | Lean | kind | status |
|---|---|---|---|
| A-D1 | `spanToRat`, `spanToRatInst` | def | written |
| A-S1 | `spanToRat_lawful` | theorem | goal |
| A-S2 | `eval_eq_zero_iff`, `ne_zero_iff`, `noPosIntRoot_iff` | theorem | **proved** |
| A-D2 | `coeffFam`, `coordPolys`, `noPosIntRootK` | def | written |
| A-S3, A-S3b | `noPosIntRootK_iff`, `noPosIntRootK_ofQ` | theorem | goals |
| A-D3 | `NoPosIntRootEvK`, `NoPosIntRootEvK.Check` | structure, def | written |
| A-S4, A-S4b | `NoPosIntRootEvK.sound`, `NoPosIntRootEvK.ofQ` | theorem | **proved** |
| B-D1–B-D4 | `ExpResC`, `remEK`, `checkOkEK`, `RdeAnsK`, `rdeCheckK`, `stepExpK` | def | written |
| B-D5–B-D7 | `RunParamsE`, `runXE`, `rischK₀E` | def | written |
| B-S1 | `RunParamsE.SoundE` | structure (obligations) | written |
| B-S2 | `rischK₀E_sound` | theorem | goal |
| B-S1′ | `RunParamsE.TotalE` | structure (obligations) | written |
| B-S3 | `rischK₀E_total` | theorem | goal |
| B-S4, B-S4′ | `runXE_log`, `rischK₀E_log` | theorem | goal; B-S4′ **proved** from B-S4 |
| B-D8 | `RunParamsE.dyn` | def | type only; body at S2b-4 |
| B-S6, B-S7 | `RunParamsE.dyn_sound`, `RunParamsE.dyn_total` | theorem | goals (S2b's mathematics) |
| B-S5 | `rischK₀E_ofQ` (with `kindK`, `kindQ`) | theorem | goal |
| B-S9 | `realizationK_exists_exp` | theorem | **proved** (`exists_realizationK`) |
| C-D1–C-D3 | `RefuseE`, `ResultE`, `integrateE` | def | written |
| C-D4, C-D5 | `ResultE.Holds`, `ResultE.Hyp`, `ResultE.Decided` | def | written |
| C-D6, C-D7 | `S2bIn`, `RefuseE.Meaning` | def | written |
| C-D8 | `ExpCompleteOn` | structure | written |
| C-S1 | `hyp_real` | theorem | goal |
| C-S2 | `integrateE_completeOn` (the headline) | theorem | goal (decision W (a)) |
| C-S2c | `integrateE_total_except` | theorem | goal (decision W (c)) |
| C-S3 | `integrateE_conservative` | theorem | goal |

A-D1–A-D3, B-D1–B-D8 and C-D1–C-D8 are new definitions that C-S2 depends on, so they need sign-off
(CLAUDE.md). Under decision K1, `IsK₀LogForm` joins them at S2b-4.

### v1.6 Estimate (raw lines, net new; churn of in-place re-typing counted where proofs change)

| stage | content | raw |
|---|---|---|
| S2b-1 | Part A: A-S1, A-S3, A-S3b (Lemma II and Lemma IV done, 160 lines) | 170–380 |
| S2b-2 | Part B's framework: B-S2 (the exp level's `no` on the model, beside `RunNoK`'s 237 lines), B-S3, B-S4 | 850–1,620 |
| S2b-3 | `RunParamsE.ofQ`, its `SoundE`/`TotalE` from today's `ℚ` specs (`Tower n = TowerK ℚ n`, so mostly reuse), B-S5 | 300–800 |
| S2b-4 | `dyn`: the exp path re-typed in place (executables about 1,000 `Tower`-typed lines; the specs `SoundE`/`TotalE` need, out of `Exp/Spec`'s 6,657 and `P11b/Spec`'s 5,823 `Tower`-typed lines), N4; K1 over `K₀` (500–1,500); B1 over `K₀` (300–800) | 1,600–4,300 |
| S2b-5 | Part C: C-S1 (reusing TB-S7's `Real3` machinery), C-S2 `sound`/`total`/`refused_meaning`, C-S3 | 1,110–2,350 |
| S2b-6 | decision W (a): the witness extension and transfer; the `notFree` integral side, and the `notElementary` side after its spike | 1,300–3,200 |
| S2b-7 | statement check and negative control, tests, the corpus runner mode, lemma-map rows | 600–1,200 |
| **total** | **with W (a)** | **5,930–13,850** |
| | with W (c) (no S2b-6) | 4,630–10,650 |

The 2× composition factor (ADR 0036 §12.13) applies to B-S2, B-S3 and C-S2's `total`/`sound`. It
adds 1,150–2,550, giving **7,080–16,400** with W (a). v0's structural estimate was 6,100–13,300
raw (15,000 with the factor). The difference is S2b-6, which v0 did not have.

### v1.7 Stop triggers (proposed)

1. **Total:** the running raw total passes 14,000 with W (a), or 11,000 with W (c). Checkpoint
   after S2b-2: re-estimate S2b-3 to S2b-7 from S2b-2's actuals, and stop if the projection's upper
   bound passes the trigger.
2. **K1:** K1 over `K₀` passes 1,500 raw (new mathematics, the largest single risk).
3. **Answers:** any disagreement with Rubi's kind of answer (rule 14), or any kind change against
   today's `ℚ` run (B-S5) or against ADR 0044/0055's answers on log towers (C-S3).
4. **Signed-off text:** any signed-off body or statement edited beyond decision 1:
   - `RunParamsK`, `runXK`, `rischK₀`, `integrateP`, `integrateC` and TB-D6–D8 stay as they are;
   - P11b's provenance bodies are not edited;
   - the re-typed helpers are pinned at `ℚ` (B-S5).
5. **Reach (item 9):** at S2b-4's end, measured through compiled `integrateE` (correctness mode, no
   lock): fewer than 500 decided answers on the admitted sets. Those are R2's 2,032 plus ADR 0055's
   1,549 built entries. Stop and report before S2b-5.
6. **Speed:** on log towers `integrateE` is more than 10% slower than `integrateP`/`integrateC`,
   because conservativity should cost nothing there. Or the median compiled time on the admitted
   sets passes 10 s.
7. **Decision W (a)'s spike:** if the one-day spike finds no route for `notElementary` on non-free
   ledgers, that half falls back to (c). Report before S2b-6.

### v1.8 Pre-sign-off checklist

**1. Rule 9c table.**

| stage | input | kind |
|---|---|---|
| `integrateE` | `e₀` | problem data |
| | `B` | trusted only through its proved fields |
| | `rep` | untrusted; every use is checked by `rep?`, ADR 0055 H4 |
| | `buildS`'s certificate | witness, checked by `repOfS` |
| | `B.build`'s certificate | witness, checked by `repOfC` |
| | tower, top, ledger, descent | computed by the checker from `e₀` and the certificate |
| `stepExpK` | `stage`'s `v₀`, `logs`, `roots` | witnesses: the run recomputes the remainder (`remEK`) and checks `rootOkC` and Laurent form (`checkOkEK`) |
| | `s`, `aᵢ` | computed by the run from `f` and the witnesses |
| | `fc = i·Db`, `g = aᵢ` | computed by the run |
| | `rde`'s `sol y` | witness, checked by `rdeCheckK` |
| | `rde`'s and `stage`'s `no` | answers trusted only through `SoundE` (proved for `dyn`, B-S6) |
| `runXE`, `rischK₀E` | `T`, `f` | computed upstream; the tower is checked (`checkTowerS`); `int` is checked by `checkTowerIntegralK` |
| `noPosIntRootK` | `g` | computed by the run (the resultant) |
| | frame, coordinate polynomials | computed from `g` |
| `NoPosIntRootEvK` | `r₀`, `A`, `B` | witnesses (A-S4 holds for any) |
| | `r` | computed from `f` |
| `spanToRat` | `c` | computed |

No problem data is supplied anywhere.

**2. Degenerate settings: each row's evidence is a `#guard`, a proved statement, or a stated
reason.**

| setting | evidence |
|---|---|
| **transcendental constants** (the lead's row 1) | TestsA: `spanToRat c₀ = none`, `c₀ + 1`, `1/c₀`; `noPosIntRootK (z − c₀) = true`, the spike's counterexample, now a permanent guard; `(z − c₀)(z − 2)` false; `(z − c₀)(z − c₀ − 1)` true; dependent coefficients `1 + c₀z − z²/4` true. TestsB: `∫ c₀·eˣ`, `∫ e^{c₀x}` with honest `sol`s accepted and forged ones refused. TestsC: `∫ 1/(x − c₀)`, `∫ c₀/(x·log x)`; `exp(c₀x)` a regular tower; `∫ c₀·e^{c₀x}` end to end |
| **call-site generality** (the lead's row 2) | (i) `SoundE.rdeE_no` and `TotalE.rdeE_ok` are stated at the run's call shape only (`fc = i·Db`, `i ≠ 0`). TestsB's call-shape guard shows the RDE is never asked at `i = 0`: a stub that errs at `fc = 0` still gives `int` on `1 + t`. `laurentEntryX`'s support excludes `0`, so the filter mutant M8 was equivalent and the filter was removed. (ii) The statements more general than their uses hold in general: A-S4 for any `r` (not only squarefree), proved; `noPosIntRootK_iff` for any `g`, guarded on `0`, constants, repeated factors and trailing zeros; `stepExpK` on `η₀` constant (`2`, `c₀`), guarded, although a regular tower's `η₀ = Db` is never constant. (iii) `rischK₀E_total` assumes `check T = .regular ⇒ regular`, like `rischK₀_total_log` |
| **ring maps needing `K`-linearity** (the lead's row 3) | (i) Lemma IV needs only an injective ring hom `ι`, no `K₀`-linearity: **proved** (A-S4), since a positive integer is a `ℕ`-cast and every ring hom preserves it. (ii) Lemma II uses the frame's `ℚ`-linearity only (`frame_lin` with `ℚ` coefficients, evaluation at rational `q`). The frame is not `K₀`-linear, and nothing uses it so. The adversarial frame `QZ` (width 2, `frame x = (0, x)`), a lawful `ConstSpan`, is guarded (M2). (iii) Realizations must be `K₀`-linear through `κ` (`RealizationK.cst`), and B-S2 quantifies over those only. A specialization of `K' = FQ(k+J)` is not a ring hom on all of `K'` (`1/(σ − s)`), so `Hyp` keeps ADR 0055's `CertInA` (`ψ` on the subring `ι(K₀)[σ]`; ADR 0055 M2) unchanged in C-D4 |
| characteristic `p` | every Part A and B signature carries `[CharZero K₀]`, and `ConstSpan` requires `CharZero`. In characteristic `p` the integer `p` is `0`, so "no positive integer root" is meaningless. Stated reason |
| zero derivation / degenerate tower | TestsB: `exp(2)` and `exp(c₀)` (`Db = 0`) give `relation` from `checkTowerS`; `exp(x)`, `exp(c₀x)` are `regular` |
| zero and constant inputs | TestsB: `f = 0` asks nothing and answers `int`. TestsA: `g = 0` and `g = [0]` false; `g = 5`, `g = c₀` true; `spanToRat 0 = some 0` |
| repeated factors | TestsA: `(z − 2)²` false |
| degenerate witnesses | TestsB: a zero `sol`, a wrong `sol` (`2`, `1`, a constant for `x − 1`), a zero root sum (`R = 0`), a forged `v₀ = 1/(t+1)`, a forged log, an RDE `err`: each is an internal error, never an answer |
| non-canonical encodings | TestsA: `spanToRat (c₀ − c₀ + 2) = some 2`, `c₀/c₀`; a trailing zero coefficient |
| against each statement's own hypotheses | `SoundE`/`TotalE` are stated on every regular tower. `stepExpK`'s checks are stated in the run, not assumed: `rischK₀E_sound` takes no hypothesis on a stage's `ok`, as ADR 0039 v2 H-1 |

**3. Honest-input controls.**

| reject exit | honest input it passes |
|---|---|
| `spanToRat = none` | `3/2`, `−7`, `0` are read |
| `noPosIntRootK = false` | `z − c₀`, `z + 2`, `z − 1/2`, `z` are accepted |
| `stepExpK` internal error on a forged answer | the honest `sol`s (`1`, `1/2`, `c₀`, `1/c₀`, `x − 1`, `−1`) give `int`, the exact antiderivative where guarded (`eˣ`, `−t⁻¹`) |
| the RDE's `no` | `∫ eˣ` with an honest `sol` is not `no` |
| `checkTowerS` `relation` on `exp(c)` | `exp(x)`, `exp(c₀x)` are `regular` |
| `RefuseE.witness`/`notFree` | decision W |

**4. No unstated signatures.** Every stage and component has a statement (v1.5).
- The components' obligations are `SoundE`/`TotalE` (concrete propositions), and `dyn`'s are
  B-S6/B-S7.
- `RunParamsE.dyn`'s body is the one unstated text. Its type is given, and its components are named
  (B-D8's docstring). It is written at S2b-4 against B-S6/B-S7.

**5. Path coverage.** `integrateE`'s branches all land in stated statements:
- `buildS` gives a tower: `viaP` with `rischK₀E`. On log towers this is C-S3; on exp towers B-S2,
  B-S3.
- `buildS` gives none, or `repOfS` fails: `fromBuilder`, whose branches are:
  - a refusal: `RefuseE.builder`, by TB-S6 through `refused_meaning`;
  - an unchecked certificate: `unchecked`, excluded by `B.checked`;
  - a certificate with a witness: `withW`, decision W;
  - a descent: `ranAbs` with `rischK₀E` over `FQ k`;
  - no descent and a non-free ledger: `notFree`, decision W;
  - otherwise `ranGen` with `rischK₀E` over `FQ(k+J)`.

`runXE`: base (`baseRunK`), log (`stepRunK`), exp (`stepExpK`). `stepExpK`: stage `no`/`err`/`ok`,
the check, each RDE answer, `down`'s four answers. Each is covered by B-S2/B-S3's case analysis.

**End-to-end path tests** (TestsC), on real exp-tower examples through `rischK₀E` with stand-in
components (item 6):
- `∫ eˣ`: `integral`, checked by `checkTowerIntegralK`;
- `∫ c₀·e^{c₀x}`: `integral`;
- `∫ e^{x²}`: `unknown` with the stub's wrong `sol`, and `notElementary` with a `no` component.

**6. Stand-ins (recorded).** All Part B and C tests use stub components in place of `dyn`'s:
- TestsB: `stepExpK`'s `stage`, `rde` and `down`;
- TestsC: `PE` (exp components `err`), `PEs` (the stage claims nothing; the RDE answers `g/fc`),
  `PEn` (the RDE answers `no`).

At S2b-4 every one is re-run with `RunParamsE.dyn`'s components, and S2b-4 is not signed off until
that is done. TestsC's log-tower guards already use `PD`, the real components.

**7. Failure-site table.**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound` (the run's `checkOkEK`), `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound` (`rdeCheckK` in `stepExpK`) |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`; the spike's counterexample) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`, field check_relation), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| a certificate's specialization undefined at real parameter values | `hyp_real` |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn` (decision W (a)), `integrateE_total_except` (option (c)) |
| a non-free ledger | `integrateE_completeOn`, `integrateE_total_except` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (`sound` assumes `Defined`; decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers (ADR 0044/0055 answers) | `rischK₀E_log`, `integrateE_conservative` |
| no realization exists | `realizationK_exists_exp` |

Command and output (item 7):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md \
    --section "v1.8 Pre-sign-off checklist" --draft notes/decisions/0051-draft/v1/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`; the spike's counterexample): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row a certificate's specialization undefined at real parameter values: hyp_real
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, integrateE_total_except
ok   row a non-free ledger: integrateE_completeOn, integrateE_total_except
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn, sound, Defined
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers (ADR 0044/0055 answers): rischK₀E_log, integrateE_conservative
ok   row no realization exists: realizationK_exists_exp
failure-site check passed (17 rows, draft notes/decisions/0051-draft/v1/Draft.lean)
exit 0
```

**8. Mutation table** (the shared harness; spec `0051-draft/v1/mutants.json`):

```
$ python3 scripts/mutate_common.py mutants.json --strict-listings   (in 0051-draft/v1, --root a built main)
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (21.8 s, peak 5393 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 2 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 2 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 4 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 1 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 3 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 6 #guard failures, 0 other errors -> caught
summary: 17 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

- M8 ("the RDE also at `i = 0`") survived the first run. It was equivalent, because
  `laurentEntryX`'s support excludes `0`. The draft's redundant filter was removed and the mutant
  dropped.
- The first run's other survivors each became a guard:
  - M2: the adversarial frame `QZ`;
  - M5: `z`, `z·(z − c₀)`;
  - M6: `1 + c₀z − z²/4`;
  - M7: a zero root sum;
  - M17: the end-to-end exp path tests.

**9. Corpus reach through the Lean entry points.** v1 claims no answered reach. Its sets come from
Lean runs:
- R2's 2,032, through compiled `integrateP` over `FQ k`;
- ADR 0055's builder runs, its 158-entry sample (156 SF): no witness certificate and no non-free
  ledger, item 9 there.

S2b's decided count is measured through compiled `integrateE` at S2b-4 (stop trigger 5). Every
measurement in this version is an upper bound.

**10. Non-vacuity.** B-S2's answers quantify over realizations over `K₀`. B-S9
(`realizationK_exists_exp`, **proved**) gives one for every regular tower, exp steps included, over
any embedding `κ`. C-S2's `sound` quantifies over structures where `e₀` is `Defined`. ADR 0040's
`cS r` at real parameter values is one for every `ValidC` input (`ValidC`'s definition).

**11. Routing conservativity** (TestsC, through ADR 0044's producer path, `PD`):
- on level 0 and on a log tower, `rischK₀E` answers as `rischK₀ PD`: `∫ c₀x`, `∫ 1/(x − c₀)`,
  `∫ log x` (`integral`), `∫ 1/log x` (`notElementary`), `∫ c₀/(x log x)`, `∫ 1/x` at level 1;
- on an exp tower, today's run gives `unknown` (`notYetImplemented`), and the stub run claims
  nothing either.

The statements: B-S4/B-S4′ and C-S3.

### The lead's decisions on v1 (2026-11-29), verbatim

> ADR 0051 decisions: W: route (a), the witness-extension route,
> pending its one-day spike on the notElementary side for non-free
> ledgers; run the spike now and report before v2; (c) only if the
> spike shows (a) infeasible. K1: IsK₀LogForm approved in principle,
> for the review. 3: no refused_of_invalid field (such inputs are
> outside InTransClass). 4: sfIn only. 5: conservativity at ℚ by
> answer kind. Record these in the ADR. The review of v1 starts now;
> the W spike's result feeds v2.

**Recorded:**

| decision | outcome | effect on the draft |
|---|---|---|
| W | **route (a)**, pending a one-day spike on the `notElementary` side for non-free ledgers; (c) only if the spike shows (a) infeasible | the spike runs now and its report comes before v2. C-S2 stays the headline; C-S2c remains only as the fallback |
| K1 | **`IsK₀LogForm` approved in principle, for the review** | its Lean text and sanity tests are due at S2b-4. Its sign-off as a definition follows the review |
| 3 | **no `refused_of_invalid` field** | the lead's reason: such inputs are outside `InTransClass` (which requires `Defined` in some `cS r` at real parameter values), so they are outside the scope. C-D8's docstring takes this reason at v2 |
| 4 | **`sfIn` only** | `S2bIn` as drafted |
| 5 | **conservativity at `ℚ` by answer kind** | B-S5 as drafted |

v1 is frozen for its review. Changes go into v2.

## The W spike (2026-11-29): `notElementary` on non-free ledgers

**Question (the lead's decision W).** Route (a) answers the builder's `notFree` exit. Its `integral`
side transfers; the open part was the `notElementary` side. Is it feasible, or does the spike show
(a) infeasible, so that (c) is needed?

**Answer: feasible.** The `notElementary` side reduces to known mathematics with Mathlib support:
relation reduction, then a Kummer decomposition, then Galois descent through
`isLiouville_of_finiteDimensional`. The spike also found **a flaw in v1's C-S1** (below), which
v2 must fix whatever the decision.

Scratch: `~/scratch/adr51/wspike/`, copied to `0051-draft/wspike/`. `Probe.lean` runs ADR 0055's
`integrateC`, compiled from `main`. `Names.lean` `#check`s the Mathlib names. Timebox: one day;
used about two hours.

### W-1. Where `notFree` comes from (probes through `integrateC`, all `sfIn`)

| input | exit | descent | ledger free | the true answer |
|---|---|---|---|---|
| `x + e^{½ log 2}` (`x + √2`, V6) | `notFree` | no | no (2 entries) | integral |
| `(e^{½ log 2}² − 2)·e^{x²}` (`= 0`) | `notFree` | no | no | integral (`∫0`) |
| `e^{½ log 2}·e^{x²}` (`√2·e^{x²}`) | `notFree` | no | no | notElementary |
| `x·log 2` | `gen integral` | no | yes | integral |
| `log 2·e^{x²}` | `toS2b` | no | yes | notElementary |
| `(log 4 − 2 log 2)·e^{x²}` (`= 0`) | `toS2b` | **yes** | yes | integral |
| `(log 2·log 3 + x)·x` | `gen integral` | no | yes (2 log entries) | integral |
| `e^{2 log 2}·e^{x²}` (`4e^{x²}`) | `toS2b` | yes | yes | notElementary |
| `e^{c₀}·e^{x²}` | `toS2b` | no | yes | notElementary |
| `e^{x + c₀} + eˣ` | `toS2b` | no | yes | integral |

- **Multiplicative relations among log arguments** (`log 4 = 2 log 2`) are found and absorbed by
  the builder (`logRel`): a descent, so `ranAbs`. They never reach `notFree`.
- **`notFree` comes from a ℚ-linear relation among the ledger's exponents** that exponentiates to an
  **algebraic** constant: `E(½·log 2) = 2^{1/2}`. The exponent `a = ½·σ_{log 2}` is a rational
  multiple of a log entry's exponent, so `σ₂² = 2`. The re-basing fallback's non-free ledgers
  (known-debt § 27) are the same kind, with an integer relation (`E(γ) = E(γ/2)²`), which a
  monomial substitution removes.
- `ledgerFreeB` can also be false because `indepAt`'s two points certify nothing. No such input
  is known.

### W-2. The route for `notFree` (the `notElementary` side)

The relations come from the ledger. The run computes them, with `spanQS` on the ledger's exponents
in `K'`, as a witness that is checked: exponentiate and compare. Then:

1. **Integer relations** (`E(a) = E(b)^m`): substitute the monomial. The ledger becomes free with
   one symbol fewer; run `ranGen` on it.
2. **Radical relations** `σ_j^p = β` (`p` prime, `β ∈ K₀(σ_free)`, `β` not a `p`-th power).
   - Write the top as `f = Σ_{i<p} α^i fᵢ` with `fᵢ` over `K₀(σ_free)`: reduce `σ_j^p ↦ β`, and
     rationalize denominators with the norm, a resultant in `σ_j`.
   - **Claim: `f` has an elementary integral iff every `fᵢ` does.**
     - (⇐) `f` is a constant combination of the `fᵢ`.
     - (⇒) Let `F₀` be the formal level field over `K₀(σ_free)`, and `F₀(ζ_p, α)` the extension by
       `α` with `α^p = β`.
       - Its automorphisms over `F₀(ζ)` (`α ↦ ζ^k α`) commute with the derivation, since a
         derivation extends uniquely to an algebraic extension in characteristic 0.
       - So an elementary integral of `f` gives one of each conjugate. Then
         `fᵢ = (1/p)·α^{−i}·Σ_k ζ^{−ik}·τ_k(f)` has one over `F₀(ζ, α)`.
       - It descends to `F₀`, because `F₀(ζ, α)/F₀` is finite-dimensional: Mathlib's
         `isLiouville_of_finiteDimensional` (checked).
   - Composite `p`: one prime at a time, a tower of such steps.
   - The `fᵢ` are run by `rischK₀E` over `K₀(σ_free)`:
     - `integral` iff every `fᵢ` is integral, assembled as `Σ αⁱ vᵢ`;
     - `notElementary` iff some `fᵢ` is.
3. **Irreducibility certificate** (`β` not a `p`-th power in `K₀(σ_free)`). Evaluate `β` at a
   rational point where its numerator and denominator are nonzero, and check that the value is not
   a `p`-th power in `ℚ`.
   - It is sound: if `b^p = β`, write `b = n/d`. Coprimality gives `d^p ∼ den β`, so `d` is
     nonzero at the point, and the value is a `p`-th power.
   - Mathlib gives irreducibility from it: `X_pow_sub_C_irreducible_of_prime` (checked).
   - Without a certificate the run answers `integral` only (step 2's ⇐) and refuses `notFree`
     otherwise. No such input is known.
4. **The formal model.** The algebraic constant needs a field only in the proofs:
   `AdjoinRoot (X^p − C β)` over `K₀(σ_free)`, whose `Field` instance is
   `AdjoinRoot.instField` (checked). The run computes over `K₀(σ_free)` only. No new
   `ConstSpan` field is needed.

On W-1's rows:

| input | decomposition | answer |
|---|---|---|
| `x + √2` | `f₀ = x`, `f₁ = 1` | integral |
| `(√2² − 2)·e^{x²}` | `f = 0` | integral |
| `√2·e^{x²}` | `f₁ = e^{x²}` | notElementary |

All three are now decided.

**Estimate for the `notFree` half** (raw lines):

| piece | raw |
|---|---|
| relation extraction and its check | 150–300 |
| monomial substitution | 200–500 |
| the decomposition, executable | 400–900 |
| its exactness, the `integral` side | 200–400 |
| the conjugation and descent proof, the `notElementary` side | 600–1,500 |
| **total** | **1,550–3,600** |

v1 had 300–700 for this half, covering the `integral` side only. With the witness route
(1,000–2,500, not part of this spike), decision W (a) is **2,550–6,100**, against v1's
1,300–3,200. **The total rises to 7,180–16,750 raw**, above v1's proposed trigger of 14,000 at
the upper end. The trigger is for the lead to set at v2.

### W-3. A flaw in v1: C-S1 (`hyp_real`) is false on `ranGen`

`ranGen`'s hypothesis is ADR 0055's TB-D7 `ResultC.Hyp`, unchanged in C-D4: a ring hom
`κ' : FQ(k+J) →+* C` extending `κ`, consistent with the ledger. A ring hom from the field
`FQ(k+J)` is injective, so **`Hyp` holds iff the symbols' values are algebraically independent over
`κ(FQ k)`**.

- `x·log 2` (`gen integral`, `sfIn`) at a real `κ` with `κ(c₀) = log 2`, which is transcendental
  and so allowed: no `κ'` exists, `Hyp` fails, and the answer claims nothing there. C-S1 says `Hyp`
  holds at every real `κ`: false.
- `(log 2·log 3 + x)·x`: `Hyp` needs `log 2` and `log 3` algebraically independent. That is open
  (Schanuel).

So **on `sfIn` inputs without a descent the answers are conditional**, and the condition is an
independence hypothesis. That is what ADR 0055's "the symbols as generic parameters" means. v1 said
the answers on `S2bIn` were unconditional in ADR 0040's model; that is true for `viaP` and `ranAbs`
only.

**Fix for v2** (an amendment of `ResultE.Hyp`, C-D4; ADR 0055's `ResultC` is unchanged):

- **`integral` on `ranGen` becomes unconditional.**
  - Its hypothesis becomes the subring form already in `CertInA`: `ψ` on `ι(K₀)[σ]`, a polynomial
    evaluation, which exists for any values, consistent with the ledger.
  - Equalities transfer under every such `ψ`.
  - C-S1 then holds for every `integral` answer and for `ranAbs`/`viaP`. Cost: 150–400.
- **`notElementary` on `ranGen` stays conditional.**
  - Its stated hypothesis can be narrowed from "algebraically independent" to an explicit condition
    computed by the run: the specialization avoids the zero set of the polynomial that witnessed
    non-elementarity. For `log 2·e^{x²}` that set is `log 2 = 0`, false unconditionally.
  - That is a refinement for a later ADR, not needed for (a). v2 states the condition as
    TB-D7's independence and records the refinement.

### W-4. Recommendation

**Route (a) is feasible** for the `notElementary` side on non-free ledgers, by W-2, with no new
constant field. So (c) is not needed. v2 will:

1. take W-2 into Part C:
   - the relation's check;
   - the decomposition `kummerSplit`;
   - the statements: the exactness `kummerSplit_eq` and the descent `kummer_elem_iff`;
   - the irreducibility certificate;
2. amend C-D4 and C-S1 as in W-3;
3. re-estimate with W-2's figures, and propose triggers.

This waits for the v1 review's findings.

### The lead's decision on the W spike (2026-11-29), verbatim

> Decision W: route (a) confirmed by the spike; (c) is not needed.
> For v2, after the v1 review's findings: fix C-S1 (integral answers
> unconditional via CertInA's hypothesis form; notElementary on ranGen
> stated conditional on independence, the Schanuel boundary, with
> narrowing recorded for a later ADR); fold in the notFree route (the
> ledger relation computed and checked, whole-number relations
> substituted, the split f = Σ αⁱ fᵢ for σ^p = β, irreducibility via
> X_pow_sub_C_irreducible_of_prime with a rational-point certificate).
> Replace the single 14,000 trigger with per-stage triggers from each
> stage's own estimate (framework, Part A integrality, the exp run, the
> notFree half last), each stage gated, with checkpoints. v2 waits for
> the review.

**v2's work list** (after the v1 review's findings):

1. **C-S1 fixed.**
   - `integral` answers become unconditional through `CertInA`'s subring hypothesis form.
   - `notElementary` on `ranGen` is stated as conditional on independence (the Schanuel
     boundary).
   - Narrowing that condition is recorded as a later ADR's.
2. **The `notFree` route folded into Part C** (W-2):
   - the ledger relation, computed and checked;
   - whole-number relations substituted;
   - the split `f = Σ αⁱ fᵢ` for `σ^p = β`;
   - irreducibility by `X_pow_sub_C_irreducible_of_prime`, with a rational-point certificate.
3. **Per-stage triggers**, each from that stage's own estimate. Every stage is gated, with
   checkpoints. The order: the framework, Part A's integrality, the exp run, the `notFree` half
   last. They replace v1.7's single total trigger.
4. **The review's findings resolved**, each in a resolutions table.

Decision C-S2c (option (c)'s weaker headline) is withdrawn at v2.

## v2 (2026-11-29): every v1 review finding and the W spike folded in

**Inputs:**
- the v1 review, `notes/reviews/2026-11-29-adr51v1.md`, with REPORT.md verbatim and its provenance
  checked;
- the lead's decisions on it, verbatim there;
- the W spike (above) and the lead's decision on it;
- the lead's instruction on the fallback headline: "Don't withdraw a fallback headline: per the
  review's H-3, keep one stated in v2 (e.g. C-S2 on an explicit, input-only sub-scope excluding
  ledger symbols with algebraic relations, if statable), to be signed off only if route (a)'s build
  fails, and say so." That reverses this ADR's line "C-S2c … is withdrawn at v2" (`6c14d753`).

**Files** (`notes/decisions/0051-draft/v2/`):
- **`Draft.lean`** (1220 lines). It compiles against `main` plus TB-S9, the same base as v1
  (`9942eb4a` has no `Risch/` difference), under the 16 GB scope. It has 22 `sorry`s, all
  of them goals or component bodies named below.
- **`Tests{A,B,C,D}_body.lean`**: 109 `#guard`s, every one passing.
- **The negative controls:**
  - `NegCD_body.lean` appends 7 false guards to TestsC and TestsD, and all 7 fail with "did not
    evaluate to `true`", the only errors (`negcd.out`; review L-1).
  - v1's NegA/NegB still apply: Parts A and B's tested code is unchanged, apart from B-D4's dropped
    filter (v1, M8).
- **`mutants.json`, `mutants.out`**: item 8.
- **`fs.out`**: item 7.

### v2.1 Resolutions of the review's findings

| finding | resolution in v2 | where |
|---|---|---|
| **H-1** mixed towers: `PD`'s LI fails on exp levels; B-S7 vs C-S3 | (i) `dyn`'s LI is explicit: `liDyn` is `limitedIntegrateXK` on log towers and `liNonLogK` elsewhere (B-D8a/b: P11b's `drvs.li` re-typed, with `limIntExpX` at an exp top, and `liFromParam`/`paramPrimX` at a log top above an exp level, where `paramAnsK` answers `none`). (ii) B-S4 and C-S3 are restated with **agreement on log towers** (`AgreeOnLog`, B-D5′), not `toRunParamsK = PD`; `dyn_agree` is **proved**. (iii) The mixed-tower generalization of ADR 0039's `IsLogTower`-only lemmas is its own stage, S2b-M, with its own trigger (v2.4). (iv) A failure-site row (item 7). (v) Mixed-tower end-to-end tests on `x, eˣ, log x` (TestsC): with v1's `PD` LI, `∫ log x` is `unknown` (CE1, kept as a control); with the stand-in `liStub` (item 6), `∫ log x` and `∫ (eˣ + log x)` are `integral` and `∫ 1/log x` is `notElementary` | B-D5′, B-D8a–b, `AgreeOnLog`, `runXE_log`, `rischK₀E_log`, `dyn_agree`, `integrateE_conservative`; TestsC § H-1 |
| **H-2** B-S5 vacuous; no pin | (i) **`RunParamsE.ofQ` is concrete** (B-D9): today's bodies, with LI `(drvs combFam T).li` and `rdeFromParam (drvs combFam T).param` (cited questions are `fail`/`err`). (ii) B-S5 is stated for it **with no hypothesis** (`rischK₀E_ofQ`); `ofQ_sound`, `ofQ_total` and `ofQ_agree` are its goals. (iii) **Guarded** against today's `risch` on `ℚ` towers (TestsC § H-2): `eˣ`, `x·eˣ` (`integral`), `e^{x²}` (`notElementary`), and on `x, eˣ, log x`: `log x` (`integral`), `1/log x` (`notElementary`), `eˣ + log x` (`integral`). Every kind is the same, and every value is stated. (iv) **The pins** (B-D10, v2.3's table): the re-typed bodies take their readers from `ExpOps`, today's at `ℚ` (`ExpOps.ofQ`). `WeakNormEvXG.check_ofQ` is written and **proved by `rfl`** (`B-S5c`). The table gives every other body's pin and its kind (`rfl`, or equality through `.toC`). (v) Trigger 3's `ℚ` half is a measured kind comparison of `rischK₀E ofQ` against `risch` on the `ℚ` corpora at S2b-F (v2.4) | B-D9, B-D10, `RunParamsE.ofQ`, `rischK₀E_ofQ`, `WeakNormEvXG.check_ofQ`; TestsC § H-2 |
| **H-3** option (a) has no text; `notFree`'s hard case; no fallback | (i) **Route (a) in Lean.** `ResultE` gains `ranAbsW`, `ranGenW` (witness certificates, run) and `ranRel` (a checked radical relation and split). `integrateE` runs them. `Hyp`/`Holds` are given for each: `WitExt` (a log-closed extension), `LedgerInA`/`InSpec` (subring specializations). (ii) **The spike's `notFree` route:** the relation certificate and its check (C-D9: `p` prime, `p·a_j = Σ nᵢaᵢ`, `β` computed by the run and free of `σ_j`); the split certificate and its check (C-D10); the irreducibility certificate (C-D11: a rational point where `β` is no `p`-th power); and their statements C-S4 (the relation holds under every consistent specialization) and C-S5 (Kummer descent, `kummer_elem_iff`). **Whole-number relations:** C-D15 `zeroLogs` with C-S6 `expLog_eq_one`, **proved** (`E(a) = 1 ⇒ a = 0`). This was found on CE2 under the merged builder, whose witness certificate carries a `log 1` entry (v2.2). (iii) **`eZ` and `eS` are permanent guards** (TestsD): through `towerBuilderFQ`, `eZ` gives `rel integral` (v1's generic run would claim a false `notElementary`), `eS` gives `rel notElementary`, and the fallback run refuses both. Also `e₄ = (σ³ − 4)·e^{x²}` with `σ = e^{⅔ log 2}` gives `rel integral`, and a forging proposer is refused. (iv) **C-S1 is fixed:** `integral` answers need only the subring specialization (unconditional); `notElementary` on `ranGen`/`ranGenW`/`ranRel` keeps `κ'` on `FQ(k+J)`, the Schanuel boundary, with narrowing left to a later ADR. (v) **A stated fallback headline**, C-S2F (v2.5) | C-D1–C-D3, C-D4a–c, C-D9–C-D15, C-S1, C-S2, C-S2F, C-S4–C-S6; TestsD |
| **M-1** `integrateE` unguardable; no Part C mutant | `integrateE` takes its run parameters `P`, its relation proposer `rel` and `kummer` as arguments (C-D3). TestsD runs it through `towerBuilderFQ` (TB-S9) with stub `P`s (`PS`, `PSn`) and a stub proposer (`relS`): it goes through ADR 0044's producer (log and exp towers), `ranRel` (`eZ`, `eS`, `e₄`), the fallback's refusal, and `notFree`. Part C has 17 mutants (M19–M35), including `hasW` (M19, M20; required by C-S2 until S2b-N, item 8) | C-D3; TestsD; item 8 |
| **M-2** `IsK₀LogForm`: no Lean text | `IsK₀LogForm ι α` (along `ι : K₀ →+* k`) is written. **Proved:** its pin at `ℚ` (`isK₀LogForm_ofQ`: the iff with K1-D1 along `algebraMap ℚ k`), and sanity facts (`c₀·Dx/x`, a derivative). The review's other tests are for the `.ld` decision, which S2b-E writes: `c₀·x′/x` answers `no`; `(c₀ − c₀ + ½)·x′/x` answers yes (non-canonical); `1/log x` is not in the form (non-vacuity). They are listed as S2b-E's guards (v2.4), and the mixed-tower question is S2b-M's | § K1 of `Draft.lean` |
| **L-1** no negative control for TestsC | NegCD: 7 false guards over TestsC/TestsD, all fail | `negcd.out` |
| **L-2** failure-site rows | Rows added: "a log step above an exp step", "`notFree` with an algebraic relation that kills the generic top" and "a witness ledger with `log 1`". The witness and `notFree` rows now cite route (a)'s statements | item 7 |
| **L-3** estimate and triggers | Per-stage estimates and triggers (v2.4), with S2b-M for H-1 and S2b-N last | v2.4 |
| **L-4** `viaP` on exp towers | Named: ADR 0044's `repOfS_sound` (P-S4) holds on any checked tower, exp steps included, and gives the embedding `φ` with `φ o.top = e.eval`. So `viaP`'s `sound` on exp towers is `integrateP_sound`'s argument with `rischK₀E_sound` in place of `rischK₀_sound`, with no new realization lemma. Recorded in C-D4's docstring | C-D4 |

### v2.2 What else changed

1. **`integrateE`'s order (route (a)):**
   - ADR 0044's producer first (`viaP`, now on exp towers too);
   - then the builder; a descent gives `ranAbs` or `ranAbsW`;
   - without a descent, a free ledger gives `ranGen` or `ranGenW`;
   - otherwise the relation route: `ranRel` if a candidate passes all three checks, else `notFree`.

   The proposer offers candidates, and the run checks each and takes the first that passes.
2. **CE2 under the merged builder** (probe `0051-draft/wspike/ProbeCE2.lean`): `withW`, no
   descent, and a ledger `[logK σ₀ c=1 b=1, expK σ₁ a∉K₀]`, which is not free because `b = 1`. So
   under route (a) a witness certificate needs the whole-number substitution `σ₀ ↦ 0` (C-D15, C-S6)
   before the witness route.
   - The draft's run refuses it (`refused notFree`). TestsD records this as a stand-in guard that
     becomes `absW`/`genW` at S2b-N.
   - Every witness certificate probed (`x + CE2`, `x + e^{⅓ log x³}`) has such an entry. So no draft
     input reaches `ranGenW`/`ranAbsW` yet, and M19/M20 are listed as required by C-S2 (item 8),
     to be re-checked at S2b-N.
3. **The fallback headline** (v2.5) replaces v1's C-S2c.

### v2.3 The re-typed bodies and their `ℚ` pins (H-2)

**(v3.10, R-5) Superseded by v3.10 item 6's table, the one authoritative list.**

A body re-typed in place takes `ExpOps K₀ K`. `ExpOps.ofQ K` is today's readers:
`ToRat.toRat?`, `readMonic`, `noPosIntRootX` and `toK K`. `ExpOps.span` is Part A's.

| body (today) | re-typed | pin at `ℚ` | kind |
|---|---|---|---|
| `WeakNormEvX`, `.check` (`Exp/PolyStages`) | `WeakNormEvXG K₀ K`, `.check ops` | `WeakNormEvXG.check_ofQ` | **`rfl`, proved in the draft** |
| `weakNormEvForG`, `weakNormWitG` | `ops` for `readMonic`, `r₀ : Poly K₀` | `weakNormEvForGK (ExpOps.ofQ K) … = ⟨fields of weakNormEvForG …⟩` | `rfl` (same text, readers from `ops`) |
| `logPartT`, `expLogStage` (`Exp/ExpStep`) | `expLogStageK ι fp` (B-D8c), residues in `K₀`, `RootSumC` | `expLogStageK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f = (expLogStage η₀ (fun R => [R]) f).toC` | equality through `.toC`, proved as ADR 0039's `ofFP_ofQ` |
| `b1Target` (`B1/System`) | `b1TargetK` with `spanQS` | `b1TargetK (T : Tower j) … = b1Target T …` | `rfl` if `spanQS` at `ℚ` is `spanQ`, else proved (`spanQS_ofQ`) |
| `drvs`, `paramExpX`, `paramExpX0`, `expND`, `sdStage`, `bdStage`, `ordNum`, `logDeriv3`, `liFromParam`, `limIntExpX`, `rdeFromParam` (`P11b/Exec`; **v3.10, R-5:** `stepExpR` dropped, as v3.4 said; the authoritative list is v3.10 item 6), `rdeExp`, `derivExp` (`Exp/Driver`) | `TowerK K₀`, readers from `ops` | `@drvsK ℚ … (ExpOps.ofQ _) T = drvs combFam T`, and likewise for each | **`rfl`**: `Tower n` is `TowerK ℚ n` by `abbrev`, and the text is the same |
| `intOfG`, `stripG`, `candG`, `intLimFrom`, `coreG` (generic in `K`) | unchanged; on levels over `K₀` the instance `ToRat (LvlK K₀ n)` is `toConst` then `spanToRat` | none needed: the body is not re-typed | the instance's lawfulness: A-S1 with `lvlToConst_lawful` |

The statement check (S2b-S) pins each `rfl` row by an `example … := rfl` against a frozen copy of
today's text, kept in the check file, as decision 1 said. The `.toC` rows are pinned by their
proved equalities.

### v2.4 Estimate, per stage, with triggers (the lead: per-stage triggers, each stage gated, checkpoints)

Each stage merges through the gate. Its trigger is the upper end of its own estimate (raw lines,
net new). At each stage's checkpoint (when its running total passes the lower end), re-estimate the
rest of the stage, and stop if the projection passes the trigger.

| order | stage | content | raw | trigger |
|---|---|---|---|---|
| 1 | **S2b-F** framework | Part B's definitions (drafted); B-S2, B-S3, B-S4; `RunParamsE.ofQ`, `ofQ_agree`, B-S5a/b, B-S5 (the `ℚ` pin of the run); the measured `ℚ` kind comparison (trigger 3) | 1,150–2,420 | 2,420 |
| 2 | **S2b-A** Part A integrality | A-S1, A-S3, A-S3b; `ExpOps.span`'s lawfulness on levels | 170–380 | 380 |
| 3 | **S2b-M** mixed towers (H-1) | ADR 0039's `IsLogTower`-only component lemmas generalized (`logStageK_dyn_ok`, `paramAnsK_spec`, `ofFP_stage_no`, `Sound`/`Total`'s log fields), 400–1,000; `liNonLogK`'s body and its `SoundE`/`TotalE` fields over `K₀`, 600–1,500 | 1,000–2,500 | 2,500 |
| 4 | **S2b-E** the exp run | `expLogStageK`, `rdeDynK`, N4, B1 over `K₀` (`b1TargetK`), K1 over `K₀` (`IsK₀LogForm`'s `.ld` with M-2's guards), the re-typed drivers and their pins; B-S6, B-S7 | 1,600–4,300 | 4,300; K1 alone 1,500 |
| 5 | **S2b-C** front end and headline | C-S1 (with the fix), C-S2's `sound`/`total`/`refused_meaning` (except routes W and N), C-S3; ADR 0052 R2(b)'s guards through `towerBuilderFQ` | 1,260–2,750 | 2,750 |
| 6 | **S2b-W** the witness route | `WitExt`'s construction (a log-closed extension), the transfers down (Liouville) | 1,000–2,500 | 2,500 |
| 7 | **S2b-N** the `notFree` half (last) | `relDyn` (relations by `spanQS`, the split by reduction and norms), C-D15's executable substitution, C-S4, C-S5 (descent through `isLiouville_of_finiteDimensional`), C-S6 done | 1,550–3,600 | 3,600 |
| — | **S2b-S** statement check, corpus, tests | across stages; at S2b-C, the corpus runner mode and stop trigger 5's measurement | 600–1,200 | 1,200 |
| | **total** | | **8,330–19,650** | |

v2 is higher than v1 (5,930–13,850) because of S2b-M (H-1), the spike's `notFree` half, and
C-S1's fix. The 2× composition factor would apply to B-S2, B-S3 and C-S2. It is shown in no
trigger, since the triggers are per stage.

**The other stop triggers stand from v1.7:**
- 3: answers, with its `ℚ` half now B-S5 plus the measured comparison;
- 4: signed-off text;
- 5: reach, measured at S2b-C's end;
- 6: speed.

v1's triggers 1 and 7 are replaced: trigger 1 by the per-stage triggers above, and trigger 7 by the
spike's result and the fallback.

### v2.5 The fallback headline (the lead's instruction)

**C-S2F (`integrateE_completeOn_fallback`)** is `ExpCompleteOn S2bInF` for the run without the
radical split (`kummer := false`).
- `S2bInF := S2bIn ∧ expLogInt`. `expLogInt` (C-D14) is an input-only predicate: every exp's
  argument carries its logs with integer coefficients only (`n·log u`, or a log-free term).
- That excludes every radical relation (`E(q·log b)`, `q ∉ ℤ`), so no ledger symbol can meet an
  algebraic relation. Its proof obligation beyond C-S2's is exactly that: on `S2bInF` no
  certificate's ledger has a radical relation.
- **It is signed off only if route (a)'s `notFree` half (S2b-N) fails at build.**
- **If route (a)'s witness half (S2b-W) fails, no input-only sub-scope excluding witness generators
  is known**: they come from multi-piece log splits, in pure log inputs too. That case comes back
  to the lead.

### v2.6 Statements (new or changed in v2; the rest as v1.5)

| id | Lean | status |
|---|---|---|
| B-D5′ | `AgreeOnLog` | def |
| B-S4, B-S4′ | `runXE_log`, `rischK₀E_log` (with agreement) | goal; B-S4′ proved from B-S4 |
| B-D8a–d | `liNonLogK`, `liDyn`, `expLogStageK`, `rdeDynK` | `liDyn` written; the others' bodies at S2b-M/S2b-E |
| B-D8 | `RunParamsE.dyn` (explicit) | def |
| — | `dyn_agree` | **proved** |
| B-D9 | `RunParamsE.ofQ`, `LogResE.toC` | defs (computable, guarded) |
| B-S5, B-S5a, B-S5b | `rischK₀E_ofQ` (no hypothesis), `ofQ_sound`, `ofQ_total`, `ofQ_agree` | goals |
| B-D10, B-S5c | `ExpOps`, `.ofQ`, `.span`, `WeakNormEvXG`, `.check`; `WeakNormEvXG.check_ofQ` | defs; pin **proved** (`rfl`) |
| C-D1–C-D3 | `RefuseE`, `ResultE` (with `ranAbsW`, `ranGenW`, `ranRel`), `integrateE` (with `P`, `rel`, `kummer`) | defs |
| C-D4a–c | `LedgerInA`, `InSpec`, `WitExt` | defs |
| C-D4, C-D5 | `ResultE.Holds`, `ResultE.Hyp` (C-S1's fix), `ResultE.Decided` | defs |
| C-D9–C-D12 | `RelCert` (`.beta`, `.check`), `SplitCert` (`.check`), `irrCheck`, `RelProp` | defs |
| C-D13 | `relDyn` | type only; body at S2b-N |
| C-D14 | `intLogArg`, `expLogInt`, `S2bInF` | defs |
| C-D15 | `zeroLogs` | def |
| C-S1 | `hyp_real` (fixed) | goal |
| C-S2, C-S2F | `integrateE_completeOn`, `integrateE_completeOn_fallback` | goals |
| C-S3 | `integrateE_conservative` (with agreement) | goal |
| C-S4, C-S5 | `relCert_sound`, `kummer_elem_iff` | goals |
| C-S6 | `expLog_eq_one` | **proved** |
| K1 | `IsK₀LogForm`; `isK₀LogForm_ofQ`, `isK₀LogForm_logDeriv`, `isK₀LogForm_deriv` | def; **proved** |

### v2.7 Checklist re-run (items whose evidence changed)

**2. Degenerate settings, new rows.**

| setting | evidence |
|---|---|
| **mixed tower** (log above exp), call-site generality of the log components | TestsC § H-1, on `x, eˣ, log x`: `PD`'s LI gives `unknown` (CE1); `liStub` decides `log x`, `eˣ + log x` and `1/log x` |
| **algebraic constants** (transcendental-constant row's counterpart) | TestsD: `eZ` (`(√2² − 2)·e^{x²}`, value 0) gives `integral`; `eS` gives `notElementary`; `e₄` (`σ³ = 4`) gives `integral`; `isPowQ`/`irrCheck` on `2, 4, −8, −4, 9/4, 2/9`, `8` (square), `2` (cube) |
| **degenerate witnesses** (rule 9b) | a forging proposer whose exponents are tripled, so its `β = 8` passes the irreducibility and split checks: refused `notFree`. Witness ledgers with `log 1` (`zeroLogs`) |
| **ring maps needing `K`-linearity** | C-S1's fix: `integral` answers are now stated through `ψ` on the subring `ι(K₀)[σ]` (polynomial evaluation, any values). Only `notElementary` uses `κ'` on the whole field, the review's independence boundary |

**3. Honest-input controls** (new exits):
- `notFree`: `eZ`, `eS` and `e₄` are not refused when a relation passes;
- the fallback's `notFree`: the same inputs are answered by route (a);
- the relation check: `relS`'s honest candidate passes it.

**5. Path coverage.** `integrateE`'s new branches each have a statement:
- `ranAbsW`/`ranGenW`: C-S2 with `WitExt` (S2b-W);
- `ranRel`: C-S4, C-S5;
- `notFree`: C-D7's meaning and C-S2F.

End to end through `towerBuilderFQ`: `log x`, `1/log x`, `eˣ` (`viaP`), `eZ`, `eS`, `e₄` (`ranRel`).
The mixed tower is in TestsC.

**6. Stand-ins (recorded):**
- the stub run parameters `PS`/`PSn`/`PEm`;
- `liStub`/`liS`, for `liNonLogK`;
- the stub proposer `relS`, for `relDyn`;
- the CE2 guard (`refused notFree` until C-D15's substitution).

Each is re-run with the real components at its stage (S2b-M, S2b-E, S2b-N), and no stage is signed
off before that.

**7. Failure-site table (v2).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| **a log step above an exp step: the log components fail (H-1)** | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's specialization undefined at real parameter values | `hyp_real` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_completeOn` (`sound` takes `Hyp`) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn` (route (a): the answers `ResultE` runs, and their hypothesis `WitExt`) |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_completeOn` |
| **`notFree` with an algebraic relation that kills the generic top (`eZ`)** | `relCert_sound`, `kummer_elem_iff`, `integrateE_completeOn` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff` |
| route (a)'s `notFree` half fails at build | `integrateE_completeOn_fallback` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative` |
| no realization exists | `realizationK_exists_exp` |

Command and output:

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md \
    --section "v2.7 Checklist re-run" --draft notes/decisions/0051-draft/v2/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row **a log step above an exp step: the log components fail (H-1)**: RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_completeOn, sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_completeOn
ok   row **`notFree` with an algebraic relation that kills the generic top (`eZ`)**: relCert_sound, kummer_elem_iff, integrateE_completeOn
ok   row a forged relation or split: relCert_sound, kummer_elem_iff
ok   row route (a)'s `notFree` half fails at build: integrateE_completeOn_fallback
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative
ok   row no realization exists: realizationK_exists_exp
failure-site check passed (23 rows, draft notes/decisions/0051-draft/v2/Draft.lean)
exit 0
```

**8. Mutation table (v2).**

```
$ python3 scripts/mutate_common.py mutants.json --strict-listings   (in 0051-draft/v2, --root a built main)
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (74.2 s, peak 5502 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 4 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 16 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 15 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by integrateE_completeOn: a witness certificate's answer needs WitExt (ResultE.Hyp's ranGenW case): ADR 0055 v2 review H3, multi-piece splits are unrealizable in L. No draft input reaches ranGenW until C-D15's substitution (S2b-N))
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by integrateE_completeOn: as M19, ranAbsW's case)
M21 integrateE: ledgerFreeB negated: 10 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 1 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 2 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 1 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 9 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
summary: 31 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

- The first v2 run had three unexplained survivors. M35 (`ofQ`'s exp stage given `b` for
  `Db`) is caught by B-S5's new guards with a log part at the exp level: `eˣ/(eˣ + 1)` and
  `1/(eˣ + 1)`, both `integral` and agreeing with `risch`. M27 (parts not checked free of `σ_j`) is
  caught by a guard that re-reads the chosen split (`relPartsFree`). M33 is listed as required by
  `ofQ_sound` (above).
- M19, M20 and M33 are required by statements. Each listing is a debt: at its stage (S2b-N for
  M19/M20, S2b-F for M33), remove the conjunct, confirm the named proof fails, and record it.

```
```

**10.** As v1: `realizationK_exists_exp`.

**11.** TestsC: routing conservativity (v1's guards) and B-S5's guards against today's `risch`.
TestsD: `integrateE` through ADR 0044's producer on log towers (`log x`, `1/log x`).

**Stop for the re-review** (the lead).


## v3 (2026-11-30): the lead's split; the re-review's findings

**Inputs:**
- the v2 re-review, `notes/reviews/2026-11-30-adr51v2.md`, with REPORT.md verbatim and its
  provenance checked;
- the lead's decision on it, verbatim there. In short:
  - **split:** v3 is S2b without the full `notFree` half. Its headline is on an input-only scope
    re-derived per N-3, excluding every input whose builder ledger can be non-free, verified against
    the builder on the families and on `e14`, `e16`, `e6`, `e23` and `eD` before it is stated, and
    signed off only if it holds;
  - **the `notFree` half becomes its own ADR, built last:** N-2's iterated relation steps and
    composite exponents;
  - **in v3 regardless** (soundness covers every input): N-1, N-4, N-5, N-6, N-8;
  - also: the CE2 hook in `integrateE`'s body, H-2's pins, trigger 4, S2b-E's order, M19/M20's
    listing, N-7, and M-2's non-membership fact.

**Files** (`notes/decisions/0051-draft/v3/`):
- **`Draft.lean`** (1,382 lines). It compiles against `main` plus TB-S9, the same base as
  v1/v2, under the 16 GB scope. It has 28 `sorry`s, all of them goals or deferred
  component bodies named below.
- **`Tests{A,B,C,D}_body.lean`**: 144 `#guard`s, every one passing.
- **`NegCD_body.lean`, `negcd.out`**: 13 false guards appended to the passing base; all 13 fail with "did not evaluate to `true`", and there are no other errors (`rc=1`, 108 s, peak 4.9 GB).
- **`mutants.json`, `mutants.out`**: item 8.
- **`fs.out`**: item 7.
- **`scope/ProbeS_body.lean`, `scope/probe.txt`, `scope/summary.txt`**: the scope's measurement
  (v3.3).

### v3.1 Resolutions of the re-review's findings

| finding | resolution in v3 | where |
|---|---|---|
| **N-1** `ranRel` unsound when the tower mentions `σ_j` (`eC`) | **C-D16 `towerFreeOfVar`**: every step's datum (a log's argument, an exp's argument) must be free of `σ_j`. The derivation of `FQ m` is zero (the symbols are constants), so the generators' derivatives are then free of `σ_j` too. `integrateE`'s relation route takes a candidate only if this check passes. **`eC` is a permanent guard**: v3 refuses `notFree` with `PS` and with `PSn` (v2 answered `rel notElementary`, a false claim about `1/x`). There is a direct guard that `eC`'s tower fails the check. Mutants M36 and M38 are caught. A failure-site row is added | C-D16, C-D3; TestsD § v3 |
| **N-2** one relation step is not enough (`e14`, `e16`, `e6`, `e23`) | **The split (the lead):** iterated relation steps and composite exponents go to the `notFree` ADR, built last. **In v3** the run takes a relation candidate only if **the ledger without `σ_j`'s entry is certified free** (`ledgerFreeB`), the review's interim fix. So `e6` and `e23` are refused `notFree` with `relS` and with the review's honest `relH`. v2 answered `rel notElementary` on `e6`, whose value is `0`, under an unsatisfiable hypothesis. `e14` and `e16` are refused (no prime relation). All four are permanent guards; mutant M37 is caught. **Non-vacuity** (checklist item 10): C-S8 `hyp_nonvacuous` is stated for every conditional `notElementary` answer (`ranGen`, `ranGenW`, `ranRel`), with a failure-site row. C-S2 is no longer stated on `S2bIn` (v3.3) | C-D3, C-S8; TestsD |
| **N-3** C-S2F is false (`eD`) | **C-S2F is withdrawn**, replaced by the split's headline on a re-derived scope `S2bInR` (v3.3): no exp's argument mentions a log. `eD` is outside it, and it is a permanent guard (`refused notFree`). **The scope was measured against the builder before being stated, and it does not hold:** two in-scope inputs, `log 2·log(c₀+1)·e^{x²}` and `log 4·log(c₀+1)·e^{x²}`, get a ledger that is free but not certified free (ADR 0055's two fixed evaluation points), so they are refused. **C-S2 is not presented for sign-off**; v3.3 gives the cause and three fixes for the lead | C-D14, C-S2; v3.3 |
| **N-4** `κ'` not tied to the reading | `ranRel`'s `Hyp` now has **one** `s` and **one** `ψ`: `CertInA … s`, `LedgerInAψ … s … ψ` (C-D4a, now naming `ψ`) and `InSpec … ψ`. For a `notElementary` part, `κ'` must also **equal `s` on every symbol but `σ_j`**, so it cannot read another branch (`σ₀ = log 2 + 2πi`) than the one `e₀.eval` uses | C-D4a, C-D4 (`Hyp`) |
| **N-5** `relCert_sound`'s `hE` too strong | `hE` is now assumed **only on `j`'s entry and the entries with `nᵢ ≠ 0`**, in `LedgerInAψ`'s two-case form (an absolute entry's `E(2a) = b²`). So C-S2's proof discharges it from `LedgerInAψ` whatever absolute entries the ledger has. The check keeps absolute entries out of the relation (X2's guard below) | C-S4 |
| **N-6** soundness stated only for `relDyn`/`dyn` | **C-S7 `integrateE_sound`**: for every `P` with `∀ m, (P m).SoundE checkTowerS`, every relation proposer, every zero-log rebuild, either `kummer`, every builder and representative, `ExpSound (integrateE …)`: `Hyp → Holds` on every input. `ExpSound` (C-D8a) is the `sound` field of `ExpCompleteOn`, so C-S2's `sound` is C-S7 at `dyn` (B-S6) | C-D8a, C-S7 |
| **N-7** builder-route conservativity unstated | **C-S3b `integrateE_conservative_builder`**: where `integrateC` (over the instance builder) answers `ranAbs` or `ranGen`, `integrateE` answers the same kind, for any `P` agreeing with `PD` on log towers at every `FQ m`. The zero-log hook runs only where `integrateC` answers `notFree`, so it cannot change those answers. **Guards:** the review's four builder-route inputs (`x·log 2`, `(log 2·log 3 + x)·x`, `log 2/x`, `1/(log 2·log x)`) give the same kind through both runs | C-S3b; TestsD § N-7 |
| **N-8** eight of the nine checks unguarded | **An adversarial guard per check**, each a forgery that passes every other check (rule 9b), plus an honest control. Through `integrateE`: X1 `p = 4` on `e14`; X3 a trailing `0` on `ns` (a non-canonical encoding); X7 one part too many; X9 `σ = e^{½ log 4}` on `(σ − 2)·e^{x²}` (value `0`; the builder's ledger is `[log 4, e^{½σ₀}]`, measured), with the honest split `f₀ = −2t`, `f₁ = t` and `β = 4`, a square, so `X² − 4` is reducible: only irreducibility refuses it (`forgeRed`, refused with `PS` and `PSn`). A first version of this guard used `relS`, which has no valid split there, and so did not reach the irreducibility check; the first mutation run showed X9 surviving, and `forgeRed` replaced it. Direct, on ledgers the builder cannot give: X2 an absolute log entry in the relation (with its control `abs = false` passing); X4 `β = σ₁ + 2`, mentioning `σ_j`; X5 `g = 1/(t + σ₁)`, whose level denominator mentions `σ_j` (with its control `g = 1/(t + 1)` passing); X8 a zero value at `p = 0`, the only case where `isPowQ` does not already refuse `0`. **All nine reviewer mutants are caught** (item 8) | TestsD § N-8; item 8 |
| **CE2 deferral** (no hook in the body) | **The hook is in `integrateE`'s body** (C-D15′ `ZeroRebuild`, untrusted like `rel`). Where a certificate would otherwise go to the relation route and its ledger has zero log entries (`log 1`; `σᵢ = 0` by C-S6), the run asks `zr` for a certificate of the same input without them, and **re-checks it with ADR 0055's checker** (`repOfC`). It uses the new certificate only if it passes and has no zero entry, so soundness holds for any `zr` (C-S7). The headline's `zrDyn` is S2b-W's: the builder re-run with the substitution. A `sorry`-bodied call in the body would block every guard (`#guard` refuses terms that depend on `sorry`, checked), so the hook is a parameter. **Guards:** CE2 with `zrSame` (the builder's own certificate again) and with `zrForge` (another input's certificate) is still refused `notFree`; off the zero-log path `zrForge` changes nothing (`log 2·e^{x²}`, `eZ`). The CE2 guard stays a stand-in until S2b-W | C-D15′, C-D3; TestsD § hook |
| **M19/M20** listed against the wrong statement | Listed against **C-S1 `hyp_real`**, with the reason: a rerouted witness certificate's `CertInA` in `L` itself is false, while `hyp_real` claims it at real values | `mutants.json` |
| **H-1** S2b-M's scoping | **S2b-E is ordered before S2b-M.** `liNonLogK`'s body and its `TotalE` field move to S2b-E, since they need B1/K1 over `K₀`. S2b-M's trigger now measures only the generalization of the `IsLogTower`-only lemmas (v3.5). The review's `PD.stage` above the exp level is noted: `dyn.stage := PD.stage` needs proofs only | v3.5; B-D8a |
| **H-2** `liNonLogK`, `rdeDynK` unpinned | **Pins stated** (v3.4): B-S5d `liNonLogK_ofQ` (wherever today's `li` answers without a cited question, `liNonLogK` gives the same answer) and B-S5e `rdeDynK_ofQ` (wherever today's `rdeFromParam` answers `sol y` or `no`, `rdeDynK` gives the same). These are equalities through the conversion `ofQ` reads, not `rfl`. v2's "by `rfl`" docstring is corrected | B-S5d, B-S5e |
| **Trigger 4** vs v2.3's re-typing | **`stepExpR` is dropped** from the re-typed list (`runXE` uses `stepExpK`). **`liFromParam` and `rdeFromParam`** are re-typed in place. They are signed-off P11b provenance bodies, so their re-typed text needs sign-off as provenance bodies, and trigger 4 is reworded (v3.4) | v3.4 |
| **M-1** weak control guard | The kind is pinned: `log 2·e^{x²}` gives `gen notElementary` with `PSn` and `gen unknown` with `PS` | TestsD |
| **M-2** no non-membership fact | **Stated:** `isK₀LogForm_not_c1`. At `K₀ = FQ 0 = ℚ(c₀)`, `k' = ℚ(c₀, c₁)(x)` with the project's `d/dx` (`Risch/Rational/Derivation.lean`), `c₁/x` is not in `K₀`-log form, while `c₀/x` is (`isK₀LogForm_logDeriv`). The proof is by residues at `0`, from `Risch/Rational/Residue.lean` (`residue_deriv_eq_zero`, `residue_eq_zero_of_eval_ne_zero`, `residue_div_X_sub_C`) plus two new lemmas (additivity, the log-derivative's residue). **It is a goal in the draft, not proved**; its proof is S2b-E's first item (v3.5) | § K1 |
| **L-2** rows | Added: "the tower mentions the related symbol" (N-1), "a composite radical or a second radical relation" (N-2), "an input with a radical relation in the scope" (N-3), "a conditional answer's hypothesis is unsatisfiable" (N-2b, item 10), and "a forged zero-log rebuild". The rows that cited C-S2F now cite the split's statements | item 7 |
| **L-3** S2b-N's estimate | S2b-N leaves v3 (the `notFree` ADR). v3 keeps the relation route's soundness and checks (S2b-R, v3.5) | v3.5 |

### v3.2 The split: what stays, what moves

**Stays in v3 (S2b):**
- the whole run, `ranRel` included, with every check (N-1, N-2's interim check, N-8);
- **soundness on every input** (C-S7, for any parameters meeting B-S1 and any proposers);
- the zero-log hook (C-D15′);
- **completeness on the re-derived scope `S2bInR`** (C-S2, v3.3; **as stated it fails on two
  measured inputs, v3.3, so it waits for the lead's choice of fix**), stated over **ADR 0055's builder
  `towerBuilderFQ k`**. v2's C-S2 quantified over every builder meeting the interface. v3's proof
  obligation (no non-free ledger and no witness in scope) is a property of the instance, not of
  the interface: a builder that never re-bases would give non-free ledgers in scope. Soundness
  (C-S7) stays stated for every builder.

**Moves to the `notFree` ADR (built last; it reserves its own number when drafted):**
- completeness of the relation route on `S2bIn`: iterated relation steps (re-running the relation
  step on the parts until the remaining ledger is free), composite exponents (chains of prime steps
  with ledger entries for the intermediate radicals, or a prime-power `RelCert` with its own descent
  statement), `relDyn`'s body;
- the proofs of C-S4 (`relCert_sound`) and C-S5 (`kummer_elem_iff`). Their **statements stay in
  v3**, since C-S7's proof on the `ranRel` branch uses them;
- the guards `e14` and `e16` (composite), and `e6`/`e23` (two radicals), as that ADR's targets.

**Withdrawn:** C-S2F (`integrateE_completeOn_fallback`), shown false by N-3, and its scope
`S2bInF`/`expLogInt`/`intLogArg`. The lead's split replaces it.

**One consequence for C-S7's proof:** `ranRel`'s soundness needs C-S4 and C-S5 proved. If the
`notFree` ADR is built after S2b's sign-off, either C-S4 and C-S5 are proved in S2b (stage S2b-R,
v3.5), or `ranRel` stays behind `kummer := false` in the headline's run until they are. The draft
takes the first: S2b-R, 900–2,000 raw lines.

### v3.3 The re-derived scope (N-3), measured against the builder before it is stated

**The scope (C-D14).** `S2bInR e₀ := S2bIn e₀ ∧ expArgHasLog e₀ = false`: no exp's argument
mentions a log, a predicate on the input alone (R1).

**Why this predicate.** Every non-free ledger found has an exp entry whose exponent is a
fractional multiple of a log symbol, directly or in a combination:
- `e^{q·log b}` with `q ∉ ℤ` (`e14`, `e16`, `eS`, `eZ`, `e₄`, `e6`, `e23`);
- `e^{log b + c₀}` beside `e^{c₀/2}` (`eD`);
- CE2's witness ledger, from `e^{½·log x²}`;
- known-debt §27's re-basing example, `exp(log(e·x²) + γ) + exp(γ/2) + exp(½·log(e·x²))`.

The builder adds a log symbol to an exp entry's exponent only through a log in that exp's argument.
Without one, the exp entries' exponents are log-free constants. The builder re-bases their rational
relations (`e^{c₀}`, `e^{c₀/2}`: one entry, free; the review's P2), so no exp entry meets a log
symbol.

**The measurement** (`scope/ProbeS_body.lean`; draft-stage sampling, as the memory rule on draft
measurements says). The builder `towerBuilderFQ 0` and the checker were run, interpreted, on
593 inputs in five probes (`scope/probe{,2,3,4,5}.txt`; `scope/summary.txt` is
`summarize.py`'s output on each):
- the guards `e14`, `e16`, `e6`, `e23`, `eD`, `eC`, `eZ`, `eS`, `e₄`, CE2, a `k = 0` analogue of
  known-debt §27, and the builder-route guards;
- generated families: 13 constants (`log 2`, `log 4`, `log 1`, `log(−1)`, `log c₀`, `log 2c₀`,
  `log(c₀ + 1)`, `e`, `e^{½}`, `e⁰`, `e^{c₀}`, `e^{c₀/2}`, `e^{½ log 2}`) times or plus 14
  `x`-terms (`x`, `1/x`, `log x`, `log x²`, `log(x² + x)`, `eˣ`, `e^{x²}`, `e^{x/2}`, `e^{x + c₀}`,
  `e^{x + log 2}`, `e^{½ log x²}`, `e^{⅓ log x³}`, `eˣ log x`, `e^{x + c₀/2}`); every pair of
  constants times `e^{x²}`; every pair of `x`-terms summed;
- targeted inputs for the argument below (`scope/ProbeS2_body.lean`, `ProbeS5_body.lean`):
  dependent constant logs (`log 2·log 3·log 6`), logs of exp constants beside fractional exps (the
  known-debt §27 pattern without a log inside an exp), and logs of exps outside exp arguments
  (`log(eˣ) + e^{x/2}`, `log(2eˣ)·e^{x/2}`, …).

For each input it records: `sfIn`; the scope; whether ADR 0044's producer answers (`viaP`); and
otherwise the builder's certificate (witness generator, descent, `ledgerFreeB`, the ledger).

**Results.**

| | in scope (`S2bInR`) | out of scope (`sfIn`, an exp's argument has a log) |
|---|---|---|
| answered by ADR 0044's producer (`viaP`) | 95 | 2 |
| builder: descent | 14 | 13 |
| builder: no descent, ledger certified free | 282 | 18 |
| builder: **no descent, ledger not certified free** | **2** | 51 |
| builder: **witness certificate** | **0** | 73 |
| builder refused (`undefined`, every one a `log(−1)` input) | 34 | 7 |
| **total** | **427** | **164** |

Two more inputs are not `sfIn` (`eC`, `log(eˣ + 1)·e^{x/2}`). Probes 3 and 4 re-ran two families in
parallel and agree with probe 1 on all 442 of their inputs.

1. **Out of scope, as intended.** Every witness certificate and every non-free ledger outside the
   scope comes from an exp's argument containing a log: the guards, CE2, the §27 analogue, and the
   families' `e^{½ log x²}`, `e^{⅓ log x³}`, `e^{x + log 2}`, `e^{½ log 2}` terms.
2. **In scope, two inputs fail:** `log 2·log(c₀+1)·e^{x²}` and `log 4·log(c₀+1)·e^{x²}`. They
   give no descent, and the ledger `[log 2, log(c₀+1)]` is **not certified free**, so the run
   refuses them `notFree` and C-S2's `total` is false on them.
   - **Cause:** ADR 0055's ledger-freedom check certifies the log entries' independence by
     evaluation at **two fixed points**, `FQOps.points = [c ↦ 3 + 2i, c ↦ 7 + 5i]`
     (`Risch/TB/Interface.lean:286`). At both points `c₀ + 1` is a power of 2 (`4`, `8`), so
     `log 2` and `log(c₀+1)` are never certified independent, although they are.
   - So this is a **false "not free"**, not a relation. The ledger is free (`LedgerFree` holds),
     and the input is in the class.
   - **No input-only syntactic scope avoids it while keeping constant logs.** For any fixed finite
     point list there are inputs whose single constant log is uncertified, e.g.
     `log(((c₀−3)(c₀−7)+1)·eˣ)`, whose argument's constant factor is `1` at both points. Log
     entries also come from logs outside exps with constant factors (`log(2eˣ)`, measured).
3. **In scope and refused by the builder:** only inputs with `log(−1)` (34 inputs),
   refused `undefined`. That is ADR 0055's TB-D8 meaning (`¬ ValidC`), outside C-S2's `total`.
4. Everything else in scope has a descent, a certified-free ledger, or is answered by ADR 0044's
   producer.

**So `S2bInR` does not hold as stated, and C-S2 is not presented for sign-off** (the lead: "signed
only if it holds"). Its Lean text stays in the draft and its docstring says so. The two inputs are
recorded in `scope/probe3.txt`; they become guards with the fix. The fix is the lead's decision:

- **(A, recommended) S2b's own freeness check with witness points.** The run accepts, besides
  `ledgerFreeB`, a ledger certified free at **points proposed by an untrusted proposer**
  (witnesses, rule 9c), checked by ADR 0055's `indepAt`. Soundness is `logIndepFQ_sound`'s
  argument at any point, a small refactor of `Risch/TB/Indep.lean:299` into a lemma that takes
  the point. C-S2's obligation then needs a **specialization lemma**: log entries' arguments that
  are multiplicatively independent modulo `±1` in `FQ k` stay so at some rational point. It is
  true by a Hilbert-irreducibility-type argument, but not yet proved; it would be S2b-C's.
  Estimate +300–800 raw (+150 for the hook and guards, the lemma's proof the rest).
- **(B) An exact check, no points:** independence decided by a coprime base of the arguments'
  numerators and denominators over `ℚ[c]`, plus their rational contents' prime factorizations.
  Complete by unique factorization, with no specialization lemma; larger, +800–1,800 raw.
- **(C) A narrower scope with no constant logs at all.** Not input-only-expressible exactly, since
  logs with constant factors (`log(2eˣ)`, `log(2x + 2)`) give log entries. It would exclude the
  builder route's own guards (`x·log 2`).

Either (A) or (B) also removes the false "not free" from ADR 0055's `integrateC`, which uses the
same check. That is ADR 0055's answer-level limitation; recording it in `notes/known-debt.md` is
the lead's call.

### v3.4 The pins (H-2) and trigger 4, reworded

v2.3's table, changed:
- **`stepExpR` is dropped** from the re-typed bodies (`runXE` uses `stepExpK`; the review);
- **new rows:**

| body | pin at `ℚ` | kind |
|---|---|---|
| `liNonLogK` (B-D8a; new over `K₀`, built on the re-typed `drvs`, `liFromParam`, `paramPrimX`, `limIntExpX`) | B-S5d `liNonLogK_ofQ`: on a non-log `ℚ` tower, wherever `(drvs combFam T).li lc w = some (a, [])`, `liNonLogK T lc w = a` | equality through `ofQ`'s conversion (`some (a, []) ↦ a`), on today's decided answers; elsewhere the `K₀` body may decide |
| `rdeDynK` (B-D8d; new over `K₀`, built on the re-typed `rdeFromParam`) | B-S5e `rdeDynK_ofQ`: wherever today's `rdeFromParam (drvs combFam T).param fc g` is `sol y` or `no`, `rdeDynK T b fc g` is the same | equality through `ofQ`'s conversion (`RdeAnsK` has no `undecided`); where today's is `undecided`, `rdeDynK` decides (`TotalE.rdeE_ok`) |

**Trigger 4 (signed-off text), reworded:**
- `RunParamsK`, `runXK`, `rischK₀`, `integrateP`, `integrateC` and TB-D6–D8 stay as they are.
- Of P11b's signed-off provenance bodies, **only `liFromParam` and `rdeFromParam` are re-typed in
  place** (`TowerK K₀`, readers from `ExpOps`). The text is otherwise unchanged, each has an `rfl`
  pin at `ℚ`, and **the re-typed text comes to the lead for sign-off as provenance bodies** before
  its stage merges. No other provenance body (`coreG`, `expRounds`, `primRounds`, `paramPrimX0`,
  `intLimFrom`, `ippLoop3`, `stepLogW`, `stepExpR`) is edited.
- The re-typed helpers are pinned at `ℚ` (B-S5, B-S5c–e).

Any other edit to signed-off text stops the stage.

### v3.5 Estimate, per stage, with triggers (re-estimated)

Each stage merges through the gate. Its trigger is the upper end of its own estimate (raw lines,
net new). At each stage's checkpoint (when its running total passes the lower end), re-estimate the
rest of the stage, and stop if the projection passes the trigger.

| order | stage | content | raw | trigger |
|---|---|---|---|---|
| 1 | **S2b-F** framework | as v2: Part B's definitions, B-S2–B-S4, `ofQ`, B-S5 and B-S5a–c, the measured `ℚ` comparison; ~~+ B-S5d/e's statements' proofs at decided answers~~ (moved to S2b-E with `liNonLogK`, `rdeDynK`: the lead, 2026-12-01) | 1,300–2,700 | ~~2,700~~ **3,200** (the stage's single raise, the lead 2026-12-01) |
| 2 | **S2b-A** Part A integrality | as v2 | 170–380 | 380 |
| 3 | **S2b-E** the exp run (**now before S2b-M**) | as v2 (`expLogStageK`, `rdeDynK`, N4, B1 over `K₀`, K1 over `K₀`, the re-typed drivers and pins; B-S6, B-S7's exp fields); **+ `liNonLogK`'s body and its `SoundE`/`TotalE` fields** (moved from S2b-M, 600–1,500); **+ `isK₀LogForm_not_c1`** (residue lemmas, 100–250); **+ B-S5d/e's proofs** (`liNonLogK_ofQ`, `rdeDynK_ofQ`, with their bodies; moved from S2b-F, the lead 2026-12-01) | 2,300–6,050 | 6,050; K1 alone 1,750 (incl. the non-membership proof) |
| 4 | **S2b-M** mixed towers | **only** the generalization of ADR 0039's `IsLogTower`-only lemmas (`logStageK_dyn_ok`, `paramAnsK_spec`, `ofFP_stage_no`, `Sound`/`Total`'s log fields) to mixed towers; `dyn.stage := PD.stage` above exp levels (proofs only; the review's P1/P2) | 400–1,000 | 1,000 |
| 5 | **S2b-R** the relation route's soundness | C-S4 (`relCert_sound`, with N-5's `hE`), C-S5 (`kummer_elem_iff`; the review: immediate for `HasElementaryIntegralAnyConstants` since `ElementaryTower` admits algebraic steps), C-D16's lemma (a `σ_j`-free tower gives a differential subfield), the remaining-ledger check's use; C-S7's `ranRel` branch | 900–2,000 | 2,000 |
| 6 | **S2b-W** the witness route | as v2 (`WitExt`'s construction, the transfers down); **+ `zrDyn`** (the builder re-run with `σᵢ ↦ 0`, 300–700), re-running the CE2 stand-in guard | 1,300–3,200 | 3,200 |
| 7 | **S2b-C** front end and headline | C-S1, C-S2 on `S2bInR`, C-S3, **C-S3b**, **C-S7** (assembly), **C-S8** (non-vacuity: a model where a free ledger's symbols are independent; 200–600); ADR 0052 R2(b)'s guards | 1,700–3,750 | 3,750 |
| — | **S2b-S** statement check, corpus, tests | as v2, plus v3's guards | 650–1,300 | 1,300 |
| | **total** | | **8,720–20,380** | |

**Out of S2b (the lead's split):** the `notFree` ADR, v2's S2b-N without C-S4/C-S5's proofs, plus
N-2's iterated steps and composite exponents. Its estimate is that ADR's own.

**Why the total moved** (v2: 8,330–19,650). S2b-N's 1,550–3,600 left. S2b-R (900–2,000), the
hook in S2b-W (+300–700), C-S3b/C-S7/C-S8 in S2b-C (+440–1,000), `liNonLogK` and the residue
lemmas in S2b-E (+700–1,750), and the pins in S2b-F came in. S2b-M lost `liNonLogK`. The 2×
composition factor would apply to B-S2, B-S3, C-S2 and C-S7; it is in no trigger.

**C-S8's risk.** Its proof needs an exp-log structure where a free ledger's symbols are
algebraically independent (at real values that is Schanuel-hard, the review's boundary). If no such
model can be built within S2b-C's trigger, checklist item 10's row for conditional answers comes
back to the lead as a stated limitation, before S2b-C merges.

**The other stop triggers stand from v1.7/v2.4:** 3 (answers), 4 (signed-off text, reworded
above), 5 (reach, now measured on `S2bInR` at S2b-C's end), 6 (speed).

### v3.6 Statements (new or changed in v3; the rest as v2.6)

| id | Lean | status |
|---|---|---|
| B-D8a | `liNonLogK` (docstring corrected; body at S2b-E) | type only |
| B-S5d, B-S5e | `liNonLogK_ofQ`, `rdeDynK_ofQ` | goals |
| C-D3 | `integrateE` (with `zr`; `relRoute`, `runCert`; N-1, N-2 checks) | def |
| C-D4a | `LedgerInAψ` (new, names `ψ`), `LedgerInA` (`∃ ψ`) | defs |
| C-D4 | `ResultE.Hyp`'s `ranRel` case (one `s`, one `ψ`, `κ'` equal to `s` off `σ_j`) | def |
| C-D8, C-D8a | `ExpCompleteOn` (`sound : ExpSound run`), `ExpSound` | defs |
| C-D14 | `expArgHasLog`, `S2bInR` | defs |
| C-D15′, C-D15″ | `ZeroRebuild`, `zrNone`; `zrDyn` | defs; `zrDyn` type only (S2b-W) |
| C-D16 | `towerFreeOfVar` | def |
| — | `runE` (the headline's run), `kindN`, `ResultE.kind` | defs |
| C-S1 | `hyp_real` (over `runE`) | goal |
| C-S2 | `integrateE_completeOn` on `S2bInR`, **over ADR 0055's builder `towerBuilderFQ k`** (v2: every builder meeting the interface) | goal |
| C-S2F | — | **withdrawn** (N-3) |
| C-S3b | `integrateE_conservative_builder` | goal |
| C-S4 | `relCert_sound` (N-5's `hE`) | goal |
| C-S7 | `integrateE_sound` (any `P` with `SoundE`, any `rel`, `zr`, `kummer`) | goal |
| C-S8 | `hyp_nonvacuous` | goal |
| K1 | `isK₀LogForm_not_c1` | goal |

### v3.7 Checklist re-run (items whose evidence changed)

**2. Degenerate settings, new rows** (each machine-checked in TestsD):

| setting | evidence |
|---|---|
| the tower mentions the related symbol (`eC`) | refused with `PS`, `PSn`; `towerFreeOfVar` false on its tower; control `eS` still answered |
| composite radicals (`e14`, `e16`) | refused `notFree`; X1's `p = 4` forgery refused |
| two radical relations (`e6`, `e23`), with an honest proposer (`relH`) | refused `notFree`; control `eS` with `relH` still answered |
| integer log coefficient with a fractional log-free exponent (`eD`) | outside `S2bInR`; refused `notFree` |
| degenerate witnesses (rule 9b) | X1–X9's forgeries (v3.1), each with its honest control where one exists |
| a forged zero-log rebuild | CE2 with `zrSame`/`zrForge` refused; `zrForge` off the zero-log path changes nothing |
| a reducible radical (`β = 4`) | `(e^{½ log 4} − 2)·e^{x²}` refused with `PS` and `PSn` |

**3. Honest-input controls:** `eS`, `eZ` and `e₄` are still answered through the relation route
(the new checks do not refuse honest radicals); `relS`'s candidates pass X3's and X7's checks;
X2's and X5's controls pass the checks directly.

**5. Path coverage.** v3's new branches each have a statement:
- the zero-log hook: C-S7 (any `zr`), C-S3b (conservativity), C-S2 via S2b-W's `zrDyn`;
- the new refusals (`towerFreeOfVar`, the remaining ledger): C-D7's `notFree` meaning, which is
  claimed only on `S2bInR` (C-S2's `refused_meaning`), where measurement v3.3 found no non-free
  ledger.

**6. Stand-ins (recorded):** as v2, plus `zrNone`, `zrSame` and `zrForge` for `zrDyn` (the CE2
guard stays `refused notFree` until S2b-W). v2's `relS` stand-in for `relDyn` now serves only the
relation route's soundness guards; its completeness is the `notFree` ADR's.

**7. Failure-site table (v3).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| a log step above an exp step: the log components fail (H-1) | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's specialization undefined at real parameter values | `hyp_real` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_sound` (`Hyp` assumed) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn`, `ResultE` (route (a)'s witness answers), `WitExt` |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_sound` (any `ZeroRebuild`), `integrateE_completeOn` |
| a forged zero-log rebuild | `integrateE_sound`, `integrateE_conservative_builder` |
| `notFree` with an algebraic relation that kills the generic top (`eZ`) | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| **the tower mentions the related symbol (`eC`, N-1)** | `towerFreeOfVar`, `kummer_elem_iff`, `integrateE_sound` |
| **a composite radical or a second radical relation (`e14`, `e6`, N-2)** | `integrateE_sound` (refused: the remaining ledger's check), `integrateE_completeOn` (outside `S2bInR`) |
| **an input with a radical relation in the scope (`eD`, N-3)** | `S2bInR`, `integrateE_completeOn` |
| **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)** | `hyp_nonvacuous` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| an absolute log entry in a relation (N-5) | `relCert_sound` |
| `κ'` reads another branch than `e₀.eval` (N-4) | `integrateE_sound`, `ResultE.Hyp` (its relation case ties κ′ to the values off σⱼ), `LedgerInAψ` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative`, `integrateE_conservative_builder` |
| no realization exists | `realizationK_exists_exp`, `hyp_nonvacuous` |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "v3.7 Checklist re-run" --draft notes/decisions/0051-draft/v3/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row a log step above an exp step: the log components fail (H-1): RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ, liNonLogK_ofQ, rdeDynK_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_sound, ZeroRebuild, integrateE_completeOn
ok   row a forged zero-log rebuild: integrateE_sound, integrateE_conservative_builder
ok   row `notFree` with an algebraic relation that kills the generic top (`eZ`): relCert_sound, kummer_elem_iff, integrateE_sound
ok   row **the tower mentions the related symbol (`eC`, N-1)**: towerFreeOfVar, kummer_elem_iff, integrateE_sound
ok   row **a composite radical or a second radical relation (`e14`, `e6`, N-2)**: integrateE_sound, integrateE_completeOn, S2bInR
ok   row **an input with a radical relation in the scope (`eD`, N-3)**: S2bInR, integrateE_completeOn
ok   row **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)**: hyp_nonvacuous
ok   row a forged relation or split: relCert_sound, kummer_elem_iff, integrateE_sound
ok   row an absolute log entry in a relation (N-5): relCert_sound
ok   row `κ'` reads another branch than `e₀.eval` (N-4): integrateE_sound, ResultE.Hyp, LedgerInAψ
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative, integrateE_conservative_builder
ok   row no realization exists: realizationK_exists_exp, hyp_nonvacuous
failure-site check passed (29 rows, draft notes/decisions/0051-draft/v3/Draft.lean)
exit 0
```

**8. Mutation table (v3).** M19/M20 are listed against `hyp_real`; X1–X9 are the review's nine;
M36–M38 are v3's new checks.

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/v3/mutants.json --strict-listings --root <TB-S9 worktree>
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (89.1 s, peak 5522 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 8 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 21 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 16 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: (v3, re-review: listed against C-S1, not C-S2) a rerouted witness certificate becomes ranGen, whose integral hypothesis CertInA in L itself is false (multi-piece splits are unrealizable in L, ADR 0055 v2 H3), while hyp_real claims it at real values; C-S2's sound and total survive it. No draft input reaches ranGenW yet (every witness certificate probed carries log 1): the guard waits for S2b-W's zero-log rebuild)
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: as M19, ranAbsW's case (hyp_real claims ranAbs's hypothesis at real values))
M21 integrateE: ledgerFreeB negated: 35 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 3 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 4 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 5 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 13 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
X1 RelCert.check: p not required prime: 1 #guard failures, 0 other errors -> caught
X2 RelCert.check: absolute log entries allowed: 1 #guard failures, 0 other errors -> caught
X3 RelCert.check: ns length unchecked: 1 #guard failures, 0 other errors -> caught
X4 RelCert.check: beta's freeness of sigma_j unchecked: 1 #guard failures, 0 other errors -> caught
X5 SplitCert.check: g's denominators unchecked: 1 #guard failures, 0 other errors -> caught
X6 SplitCert.check: g's coefficient denominators unchecked: 4 #guard failures, 0 other errors -> caught
X7 SplitCert.check: number of parts unchecked: 1 #guard failures, 0 other errors -> caught
X8 irrCheck: zero value accepted: 1 #guard failures, 0 other errors -> caught
X9 integrateE: irreducibility unchecked: 2 #guard failures, 0 other errors -> caught
M36 integrateE: tower freeness of sigma_j unchecked (N-1): 2 #guard failures, 0 other errors -> caught
M37 integrateE: remaining ledger's freeness unchecked (N-2): 3 #guard failures, 0 other errors -> caught
M38 towerFreeOfVar: exp steps unchecked: 3 #guard failures, 0 other errors -> caught
summary: 43 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**9. Corpus reach.** v3.3's measurement is an upper bound on the scope, not a decided count;
S2b-C measures the decided count on `S2bInR` through compiled `integrateE` (trigger 5).

**10.** `realizationK_exists_exp` (proved) for the towers; C-S8 `hyp_nonvacuous` (goal) for the
conditional answers.

**11.** TestsC as v2. TestsD: through ADR 0044's producer (`log x`, `1/log x`), and **C-S3b's
builder-route guards** (four inputs, both runs).

### v3.8 The lead's decision on the scope failure (2026-11-30): option A, made complete

**The decision, verbatim:**

> Decision on the scope failure: option A, made complete: the points
> come from a search whose termination is proved (bad points lie on a
> proper algebraic subset; along a suitable line in parameter space all
> but finitely many integer points work), each point re-checked by
> indepAt, plus the specialization lemma (independence at a point
> implies generic independence). Re-estimate it within S2b-C or as its
> own line; add the two failing inputs and the log(((c₀−3)(c₀−7)+1)·eˣ)
> case as guards. C-S8's Schanuel risk accepted as stated. Merge main
> into adr51-s2b first; then stop for the re-review.

**Done first:** main merged into `adr51-s2b` (`450d05a6`; `docs_only.sh origin/main HEAD` prints
`docs-only`). Main's changes since the draft's base (ADR 0055's TB-S9 worktree) are in
`Risch/AlgC/M2/` and `Risch.lean` only, none of them imported by the draft, so the draft is
compiled against the same base.

**Files** (`notes/decisions/0051-draft/v3.1/`; v3's stay in `v3/`): `Draft.lean` (1,617
lines, 30 `sorry`s: v3's 28 and C-S9c, C-S9d), `Tests{A,B,C,D}_body.lean` (157
`#guard`s, all passing), `NegCD_body.lean` and `negcd.out` (17 false guards appended to the passing base; all 17 fail with "did not evaluate to `true`", no other errors (`rc=1`, 126 s, peak 4.9 GB)), `mutants.json`,
`mutants.out`, `fs.out`, `assemble.sh`, and `probe6_body.lean`/`probe6.out` (item 5's measurement).

#### 1. What was built (C-D17, C-S9)

| | name | status |
|---|---|---|
| C-D17a | `PtProp`: a point proposer, untrusted like `rel` and `zr`; `ptNone` proposes nothing | def |
| C-D17b | `ptEnum`: every finitely supported point of `ℤ^ℕ`, by iterated `Nat.unpair` and `zz : ℕ → ℤ` (onto) | def |
| C-D17c | `decAt`: a point **decides** a list if at it every prefix's next entry is certified independent (`indepAt`) or given a relation that `relAt`'s exact `npowB` check (in `FQ m`, not at the point) accepts | def |
| C-D17d | `ptFuel F` (the guards' search: the first of `F` enumerated points that decides) and `ptDyn` (the headline's: `Nat.find` over C-S9c, so it terminates by a proof) | defs |
| C-D17e/f | `ledgerFreeAt` (ADR 0055's `ledgerFreeB` with each log prefix certified by `indepAt` at some given point) and `freeE := ledgerFreeB ∨ ledgerFreeAt (pp …)` | defs |
| C-S9a | `indepAt_sound`: TB-S10a at **any** point (its proof only uses the certifying point) | **proved** |
| C-S9b, b′ | `ledgerFreeAt_sound`, `freeE_sound`: for every representative, every point list, every proposer | **proved** |
| C-S9c | `exists_decPt`: for nonzero entries with checked representatives, some enumerated point decides the list (the search terminates) | goal (S2b-P) |
| C-S9d | `freeE_complete`: a `LedgerFree` ledger (nonzero arguments, checked representatives) is certified by `freeE rep ptDyn` | goal (S2b-P) |

`integrateE` takes the proposer `pp` after `zr` and uses `freeE` in **both** freedom checks: the
`ranGen`/`ranGenW` test and the relation route's remaining-ledger test (N-2). `runE` passes
`ptDyn`. C-S7 (`integrateE_sound`) is stated for every `pp`; `freeE_sound` is its new case. The
lead's "independence at a point implies generic independence" is C-S9a, the soundness direction.
Completeness needs the converse, existence, which is C-S9c/d.

#### 2. The termination argument, corrected

**"All but finitely many integer points on a line work" does not hold.** For the ledger
`[log 2, log(c₀+1)]`, every `c₀ = ±2ⁿ − 1` is bad, since `c₀ + 1` is then `±` a power of `2`. On the
line `c₀ = t`, that is infinitely many integer points (guarded: `indepAt` fails at
`c₀ ∈ {3, 7, 15, 31, 63, −3, −5, −9}` and passes at `c₀ = 2`). The bad points for multiplicative
independence form a thin set, not an algebraic one.

**What holds instead, and is the plan for C-S9c:** termination follows from the **existence** of
one good point, not from a finite set of exceptions.
1. The entries generate a subgroup of `FQ m^× / ±1`, free of finite rank: write each entry as a
   rational content times a product of irreducible factors in `ℤ[c]` (Mathlib:
   `MvPolynomial.uniqueFactorizationMonoid`, checked).
2. At a point where the specialization is **injective** on that subgroup, every prefix is decided:
   an independent entry stays independent, and a dependent entry's span coefficients at the point
   are its generic relation, which `relAt`'s exact check accepts.
3. **One variable.** For pairwise non-associate irreducible `P₁ … P_r ∈ ℤ[t]` and finitely many
   content primes, choose for each `j` a prime `q_j` dividing a value of `P_j`, outside the
   content primes and the pairwise resultants' and discriminants' primes (Schur: a nonconstant
   integer polynomial's values have infinitely many prime divisors). Pick a residue with
   `v_{q_j}(P_j(t)) = 1` (one Hensel step), and combine the residues by CRT. At such `t`, a relation
   among the values has zero `q_j`-valuation for every `j`. So its `P_j`-exponents vanish, and what
   is left is a relation among the contents, which holds generically.
4. **Several variables.** Restrict to a line `c = a + t·b`. On all lines outside a proper algebraic
   subset, the irreducible factors restrict to nonconstant, pairwise coprime polynomials (resultants
   nonzero, leading forms nonvanishing). **This is where the lead's "proper algebraic subset" is
   right: for lines, not for points.** An integer line outside it exists (`MvPolynomial.funext`,
   checked), and step 3 applies on it.
5. `ptEnum` is onto the finitely supported integer points, so `Nat.find` reaches the point.

**Not in Mathlib (checked on the pin):** Schur's theorem in general (only the cyclotomic case,
`Mathlib/NumberTheory/PrimesCongruentOne.lean`), so S2b-P proves it. **A further obligation:**
ADR 0055's `expVecs` bounds its coprime-base refinement by `8n² + 8` steps, a count bound, while the
steps needed grow with the values' size. C-S9c must either show the fuel suffices at the chosen
point or use S2b's own `indepAt` with fuel from `Nat.log 2` of the values' product (its soundness
is C-S9a's proof unchanged).

#### 3. Guards (TestsD § v3.1), measured

| input | `ptNone` (v3) | `ptFuel 64`, `PSn` | `ptFuel 64`, `PS` |
|---|---|---|---|
| `gA = log 2·log(c₀+1)·e^{x²}` | refused `notFree` | gen `notElementary` | gen `unknown` |
| `gB = log 4·log(c₀+1)·e^{x²}` | refused `notFree` | gen `notElementary` | gen `unknown` |
| `gC = log(((c₀−3)(c₀−7)+1)·eˣ)` | refused `notFree` | gen `integral` | gen `integral` |

The kinds match M-1's control (`log 2·e^{x²}`). None flips between `integral` and `notElementary`
(rule 14): each was a refusal before. **Adversarial (rule 9b):** `ptMany`, a proposer of 200
enumerated points, leaves every non-free guard's answer unchanged (`e14`, `e16`, `e6`, `e23`, `eD`,
`eZ`, `eS`, `eC`), because every point is re-checked by `indepAt`. The search also decides
dependent lists (`[2, 4]` by `relAt`), and with no fuel it proposes nothing. New mutants:
M39 (`freeE` ignores the proposer) and M40 (`ledgerFreeAt` accepts a point without `indepAt`).

#### 4. Re-estimate: S2b-P, its own line

S2b-P exceeds S2b-C's trigger on its own, so it is a separate stage. It depends only on ADR 0055's
code, so it can be built at any point before S2b-C.

| part | content | raw |
|---|---|---|
| P1 | point-general soundness (C-S9a, C-S9b, b′) | done in the draft (proved, ~130 lines) |
| P2 | `ptEnum` onto, `ptDyn` by `Nat.find`, C-S9d from C-S9c | 100–250 |
| P3 | the bridge from `decAt`'s computation to the mathematics: `evalAt`, `expVecs` (and its fuel, or S2b's own fuel), `spanQS` both ways | 300–800 |
| P4 | the subgroup's structure: `FQ m` into the fraction field of `ℤ[c]`, contents and irreducible factors | 300–700 |
| P5 | one variable: Schur's theorem, a valuation-1 prime avoiding finitely many, CRT, injectivity | 450–1,050 |
| P6 | several variables: a good integer line (resultants, `funext`) | 300–800 |
| | **S2b-P** | **1,450–3,600** (trigger 3,600) |

**Total:** v3.5's 8,720–20,380 plus S2b-P gives **10,170–23,980**, before item 5's amendment.
v3.3's figure for A (+300–800) assumed the lemma was a small step. The correction in item 2 is
why it grew. B's figure (+800–1,800) was not re-derived; its multivariate coprimality
certificates have the same kind of risk.

#### 5. A third in-scope failure, measured (`probe6`), not fixed by the search

`gD = log 2·log(c₀+1)·log(2c₀+2)·e^{x²}` is in `S2bInR`, and the run refuses it `notFree` with
`ptNone` and with `ptFuel 64`. The same happens for `·x` in place of `e^{x²}`, and for
`log(2c₀+2) + log 2·x + log(c₀+1)·x²`. Its ledger keeps all three log entries and **is dependent**
(`2c₀ + 2 = 2·(c₀ + 1)`), so no freedom check may pass it. The cause is ADR 0055's `logRel`, which
looks for the relation at the same two fixed points. At `c₀ = 3` and `c₀ = 7` the values `2, 4, 8`
and `2, 8, 16` have extra relations, so the candidate is not the generic one and the builder's
exact check rejects it (guarded). With `3` in place of `2`, the builder finds the relation and the
ledger is free (`gen integral`). At a point the search finds, `relAt` gives the true relation
`(1, [1, 1])` (guarded). v3.3's probes had no dependent logs whose arguments mention `c₀`.

So **C-S2 still does not hold on `S2bInR`**, and it is still not presented for sign-off. The fix
is the lead's call, because it changes ADR 0055's signed-off code:
- **(i, recommended) An ADR 0055 amendment:** `opsFQ`'s `logRel` and `logIndep` also try the
  decided point (C-S9c). The builder then rebases `log(2c₀+2)` onto `log 2 + log(c₀+1)`, and its
  ledger is free.
  - Only the definition (`Risch/TB/Interface.lean:394–395`) mentions the fixed points; no ADR 0055
    proof does (checked by grep).
  - Its soundness is unchanged: `relAt`'s candidates are checked exactly, and C-S9a covers
    `logIndep`.
  - C-S9c serves both the builder and S2b's check, so S2b's `freeE` then adds nothing in scope.
    It stays in S2b as a guard.
  - Until C-S9c is proved, the builder can use `ptFuel` (sound, not complete), because `Nat.find`
    over a `sorry` cannot merge.
  - Estimate +150–400, including re-running ADR 0055's tests and mutants, and a record of any
    changed answers (rule 14).
- **(ii)** Leave dependent ledgers to the `notFree` ADR and restate the scope semantically ("the
  builder's ledger is free"). That is not input-only (R1).

With (i), the total is **10,320–24,380**.

#### 6. Checklist re-run (v3.1)

**2./3.** The rows and controls of item 3 above: `gA`, `gB` and `gC` with `ptNone` (refused) and
`ptFuel` (answered); `ptMany` on the non-free guards; the bad points; `ptFuel 0`.

**6. Stand-ins:** `ptFuel 64` for `ptDyn` (with `zrNone` for `zrDyn`, as v3). It is re-run with the
computed `ptDyn` once C-S9c is proved.

**7. Failure-site table (v3.1).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| a log step above an exp step: the log components fail (H-1) | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's specialization undefined at real parameter values | `hyp_real` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_sound` (`Hyp` assumed) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn`, `ResultE` (route (a)'s witness answers), `WitExt` |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_sound` (any `ZeroRebuild`), `integrateE_completeOn` |
| a forged zero-log rebuild | `integrateE_sound`, `integrateE_conservative_builder` |
| `notFree` with an algebraic relation that kills the generic top (`eZ`) | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| **the tower mentions the related symbol (`eC`, N-1)** | `towerFreeOfVar`, `kummer_elem_iff`, `integrateE_sound` |
| **a composite radical or a second radical relation (`e14`, `e6`, N-2)** | `integrateE_sound` (refused: the remaining ledger's check), `integrateE_completeOn` (outside `S2bInR`) |
| **an input with a radical relation in the scope (`eD`, N-3)** | `S2bInR`, `integrateE_completeOn` |
| **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)** | `hyp_nonvacuous` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| an absolute log entry in a relation (N-5) | `relCert_sound` |
| `κ'` reads another branch than `e₀.eval` (N-4) | `integrateE_sound`, `ResultE.Hyp` (its relation case ties κ′ to the values off σⱼ), `LedgerInAψ` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative`, `integrateE_conservative_builder` |
| no realization exists | `realizationK_exists_exp`, `hyp_nonvacuous` |
| **a proposer's point certifies a dependent ledger (v3.8)** | `indepAt_sound`, `ledgerFreeAt_sound`, `freeE_sound` |
| **the point search does not terminate (v3.8)** | `exists_decPt` |
| **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)** | `freeE_complete`, `exists_decPt` |
| **a dependent ledger whose relation the builder misses (`gD`; v3.8, open)** | `integrateE_completeOn` (falsified on the input gD, a test input; item 5's decision) |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "v3.8 The lead's decision on the scope failure" --draft notes/decisions/0051-draft/v3.1/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row a log step above an exp step: the log components fail (H-1): RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ, liNonLogK_ofQ, rdeDynK_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_sound, ZeroRebuild, integrateE_completeOn
ok   row a forged zero-log rebuild: integrateE_sound, integrateE_conservative_builder
ok   row `notFree` with an algebraic relation that kills the generic top (`eZ`): relCert_sound, kummer_elem_iff, integrateE_sound
ok   row **the tower mentions the related symbol (`eC`, N-1)**: towerFreeOfVar, kummer_elem_iff, integrateE_sound
ok   row **a composite radical or a second radical relation (`e14`, `e6`, N-2)**: integrateE_sound, integrateE_completeOn, S2bInR
ok   row **an input with a radical relation in the scope (`eD`, N-3)**: S2bInR, integrateE_completeOn
ok   row **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)**: hyp_nonvacuous
ok   row a forged relation or split: relCert_sound, kummer_elem_iff, integrateE_sound
ok   row an absolute log entry in a relation (N-5): relCert_sound
ok   row `κ'` reads another branch than `e₀.eval` (N-4): integrateE_sound, ResultE.Hyp, LedgerInAψ
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative, integrateE_conservative_builder
ok   row no realization exists: realizationK_exists_exp, hyp_nonvacuous
ok   row **a proposer's point certifies a dependent ledger (v3.8)**: indepAt_sound, ledgerFreeAt_sound, freeE_sound
ok   row **the point search does not terminate (v3.8)**: exists_decPt
ok   row **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)**: freeE_complete, exists_decPt
ok   row **a dependent ledger whose relation the builder misses (`gD`; v3.8, open)**: integrateE_completeOn
failure-site check passed (33 rows, draft notes/decisions/0051-draft/v3.1/Draft.lean)
exit 0
```

**8. Mutation table (v3.1).** v3's 46 mutants and M39, M40.

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/v3.1/mutants.json --strict-listings --root <TB-S9 worktree>
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (105.4 s, peak 5523 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 10 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 24 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 16 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: (v3, re-review: listed against C-S1, not C-S2) a rerouted witness certificate becomes ranGen, whose integral hypothesis CertInA in L itself is false (multi-piece splits are unrealizable in L, ADR 0055 v2 H3), while hyp_real claims it at real values; C-S2's sound and total survive it. No draft input reaches ranGenW yet (every witness certificate probed carries log 1): the guard waits for S2b-W's zero-log rebuild)
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: as M19, ranAbsW's case (hyp_real claims ranAbs's hypothesis at real values))
M21 integrateE: freeE negated (v3.1: was ledgerFreeB): 41 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 3 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 4 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 5 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 13 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
X1 RelCert.check: p not required prime: 1 #guard failures, 0 other errors -> caught
X2 RelCert.check: absolute log entries allowed: 1 #guard failures, 0 other errors -> caught
X3 RelCert.check: ns length unchecked: 1 #guard failures, 0 other errors -> caught
X4 RelCert.check: beta's freeness of sigma_j unchecked: 1 #guard failures, 0 other errors -> caught
X5 SplitCert.check: g's denominators unchecked: 1 #guard failures, 0 other errors -> caught
X6 SplitCert.check: g's coefficient denominators unchecked: 4 #guard failures, 0 other errors -> caught
X7 SplitCert.check: number of parts unchecked: 1 #guard failures, 0 other errors -> caught
X8 irrCheck: zero value accepted: 1 #guard failures, 0 other errors -> caught
X9 integrateE: irreducibility unchecked: 2 #guard failures, 0 other errors -> caught
M36 integrateE: tower freeness of sigma_j unchecked (N-1): 3 #guard failures, 0 other errors -> caught
M37 integrateE: remaining ledger's freeness unchecked (N-2): 4 #guard failures, 0 other errors -> caught
M38 towerFreeOfVar: exp steps unchecked: 4 #guard failures, 0 other errors -> caught
M39 freeE: the proposer's points ignored (v3.1): 3 #guard failures, 0 other errors -> caught
M40 ledgerFreeAt: points accepted without indepAt (v3.1): 1 #guard failures, 0 other errors -> caught
summary: 45 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Stop for the re-review** (the lead). Open for the lead: item 5's choice.

### v3.9 The lead's second decision (2026-11-30): ADR 0055 amendment S; S2b-P on K0-P1

**The decision, verbatim:**

> Decision: amend ADR 0055 (Interface.lean's relation/independence
> definition) so the builder also uses the searched point, record it as
> an ADR 0055 amendment (no TB proof depends on the fixed points;
> confirm by rebuilding and re-running ADR 0055's statement check), and
> add the log 2·log(c₀+1)·log(2c₀+2) inputs as guards. Keep the scope
> input-only (reject "the builder's ledger is free"). For S2b-P's
> existence of a good point, check Risch/NumField/Schur.lean's K0-P1
> (Schur: a nonconstant integer polynomial has prime divisors past any
> bound) before proving anything new. Push v3.x; then the re-review
> starts.

#### 1. ADR 0055 amendment S (branch `adr55-amendS`, `4a544032` code, `8e53aafb` the ADR record)

- **The change.** `opsFQ`'s `logRel` and `logIndep` read `pointsFor := points ++ searchPt`, where
  `searchPt` is the first of 64 enumerated integer points that decides `κ` against `bs`
  (`indepAt`, or a `relAt` relation, which is checked exactly). The fixed points stay first.
  `zz`, `ptComp` and `ptEnum` move into `FQOps`. The draft's copies stay in `Risch.S2b` for now;
  S2b-P will use the `FQOps` ones.
- **No TB proof depends on the fixed points, confirmed:**
  - only `Interface.lean`'s two fields mention them (grep);
  - `lake build`: rc 0, 5,319 jobs, every TB module rebuilt with no proof change;
  - `Test/Adr55Build1.lean` and `Test/Adr55WitSign.lean`: rc 0, no expectation changed;
  - **ADR 0055's statement check:** `Test/Adr55Statements.lean` compiles, and
    `scripts/test_adr55_statements.py` passes ("60 perturbed copies rejected by Lean; 10 perturbed
    texts rejected by the text check; the refuse-everything builder rejected at complete only;
    63 compiles", rc 0).
- **Trust base, for the lead's sign-off.** The statement check pins every `Interface.lean`
  definition, so it gains six pinned copies (`zz`, `ptComp`, `ptEnum`, `searchFuel`, `searchPt`,
  `pointsFor`) and `opsFQ_C`'s new text. Its negative control gains two perturbations: `searchPt`
  without the relation test, and `pointsFor` without the fixed points. Both are rejected (58 → 60).
- **Not merged.** It is code, so it goes through the gate after sign-off. ADR 0051's draft now
  compiles against `adr55-amendS` (main plus amendment S), and every v3.1 count below is against it.

#### 2. Guards (TestsD), against the amended builder

| input | v3.1 (`ptNone`, fixed points) | amendment S (`ptNone`, `PSn`) | `PS` |
|---|---|---|---|
| `gA = log 2·log(c₀+1)·e^{x²}` | refused `notFree` | gen `notElementary` | gen `unknown` |
| `gB = log 4·log(c₀+1)·e^{x²}` | refused `notFree` | gen `notElementary` | gen `unknown` |
| `gC = log(((c₀−3)(c₀−7)+1)·eˣ)` | refused `notFree` | gen `integral` | gen `integral` |
| **`gD = log 2·log(c₀+1)·log(2c₀+2)·e^{x²}`** | refused `notFree` | gen `notElementary` | gen `unknown` |
| **`gD2 = log 2·log(c₀+1)·log(2c₀+2)·x`** | refused `notFree` | gen `integral` | gen `integral` |
| **`gD3 = log(2c₀+2) + log 2·x + log(c₀+1)·x²`** | refused `notFree` | gen `integral` | gen `integral` |
| `gE = log 2·log(1 + Π_{t∈{−4…4,7}}(c₀−t))·e^{x²}` | refused `notFree` | refused `notFree` | — |

None flips between `integral` and `notElementary` (rule 14). Each was a refusal.
- `gE` is built to defeat any 64-point search: its argument is `1` at both fixed points and at
  every `c₀` the first 64 enumerated points take (`−4 … 3`, guarded). S2b's `ptFuel 64` refuses it
  too, and a proposer's point `c₀ = 5` answers it (gen `notElementary`). So M39 has a guard: with
  the builder searching, S2b's proposer adds something only past the builder's fuel.
- The fixed points' failure stays guarded directly: `indepAt` fails at both for `[2, c₀+1]`, and
  `relAt` fails at both for `2c₀ + 2` against `[2, c₀+1]`.
- The negative controls gain `runP ptNone gD == "refused notFree"` (v3.1's answer) and
  `runP (ptAt [ptC 5]) gE == "refused notFree"`.
- **M40 lost its guard under amendment S, and has a new one (rule 9b).** M40 is `ledgerFreeAt`
  accepting a proposer's points without `indepAt`. The first mutation run against
  `adr55-amendS` had 44 caught, 3 required and M40 an unexplained survivor (exit 1). v3.1 caught it
  through `gD`. Now the builder finds `gD`'s relation itself and emits a ledger that is free, so
  no honest ledger reaches `freeE` while still dependent in its logs. **(Corrected in v3.10, R-4: false.** Over amendment S's builder the in-scope `log 2·log(2¹⁴⁰)·e^{x²}` gives the dependent ledger `[log 2, log 2¹⁴⁰]` (R-1's fuel), and under M40 a false `notElementary`. Under amendment F the honest guard is `gF`; see v3.10 item 5.) (The `ptMany` guards on
  e14…eC are dependent in their exp part, which the unmutated second conjunct still refuses.)
  The new guard is a forged ledger, built by hand: `lgDep` = `log 2`, `log(c₀+1)`, `log(2c₀+2)`.
  With 200 offered points it is refused by `ledgerFreeAt` and by `freeE repT ptMany`. Its honest
  control: the first two entries are certified free at `c₀ = 2` and not at `c₀ = 3`.
  `freeE_sound` holds for every ledger, so a hand-built one is a fair input. Item 5's table is the
  run after this guard.

#### 3. The scope stays input-only; S2bInR re-measured against the amended builder

The scope is `S2bInR` (no exp's argument mentions a log), unchanged. The lead rejected "the
builder's ledger is free". C-S2's completeness on it now rests on the builder's search deciding
every log entry. With the fuel of 64 that is not complete (`gE`), so the headline needs
**amendment S′**: `searchPt` by `Nat.find` over C-S9c (`exists_decPt`) in place of the fuel. S′
is made once C-S9c is proved, because a `sorry` cannot merge. C-S9c then serves the builder (S′)
and S2b's `freeE` alike.

**The measurement, re-run against the amended builder.** These are v3.3's five probes on the same
593 inputs, split for parallelism (`t/scope31/`, copied to `v3.2/scope31/`; `summary.txt` is
`summarize.py`'s output):

| | in scope (`S2bInR`) | out of scope |
|---|---|---|
| answered by ADR 0044's producer (`viaP`) | 95 | 2 |
| builder: descent | 14 | 13 |
| builder: no descent, ledger certified free | **284** (v3: 282) | 20 (v3: 18) |
| builder: **no descent, ledger not certified free** | **0** (v3: 2) | 49 (v3: 51) |
| builder: **witness certificate** | **0** | 73 |
| builder refused (`undefined`: every one a `log(−1)` input) | 34 | 7 |
| **total** | **427** | **164** (and 2 not `sfIn`) |

**In scope, every input is answered by the producer, has a descent, or has a certified-free
ledger, except the 34 `log(−1)` inputs.** Those are ADR 0055's `undefined` (`¬ ValidC`), outside
C-S2's `total`, as in v3.3. v3.3's two failures (`gA`, `gB`) are now certified free. The four
other changes are out of scope (two non-free ledgers became free). Together with the guards
`gC`, `gD`, `gD2` and `gD3` (item 2), **C-S2 holds on every measured input.** What remains of its
proof obligation is C-S9c (S2b-P) and amendment S′, which closes the fuel gap that `gE` shows.
That gap is not reached by any measured input, only by the constructed one.

**C-S2's status.**
- **Over the builder as amended now (S, fuel 64), C-S2 is false.** `gE` is in `S2bInR`, and the
  builder refuses it `notFree`.
- **Over the builder after amendment S′** (the search by `Nat.find` over C-S9c), every measured
  input and every guard satisfies it, and its remaining proof obligation is C-S9c.
- **So it goes to the lead in that form:** C-S2's text unchanged (it names `towerBuilderFQ k`,
  which S′ changes), signed off only together with S′, with C-S9c (S2b-P) its named dependency.
  Whether to sign it in that form is the lead's call. Until then its docstring says "not
  presented for sign-off" and gives these reasons.

#### 4. S2b-P on K0-P1 (checked, before proving anything new)

`Risch/NumField/Schur.lean` (ADR 0058 part A, on `main`): **K0-P1 `exists_prime_gt_dvd_eval`**, "a
nonconstant `F ∈ ℤ[X]` has a value divisible by a prime past any bound", is **proved**. v3.8 item
2's step 3 uses exactly this, so S2b-P does not prove Schur's theorem. Because the bound is
arbitrary, the prime can also be chosen past the content primes, the resultants' and the
discriminants' primes in one step. The valuation-1 step is one Taylor step (`F(m + p) ≡ F(m) +
p·F'(m) mod p²`, with `p ∤ F'(m)` since `p` is past the discriminant's primes), not Hensel lifting.
`Risch/NumField/Hensel*.lean` lift factorizations, which S2b-P does not need.

**S2b-P re-estimated** (v3.8 item 4's parts):

| part | v3.8 | v3.9 | why |
|---|---|---|---|
| P1 point-general soundness | done | done | |
| P2 enumeration, `ptDyn`, C-S9d from C-S9c | 100–250 | 100–250 | |
| P3 the bridge from `decAt`'s computation | 300–800 | 300–800 | |
| P4 the subgroup's structure | 300–700 | 300–700 | |
| P5 one variable | 450–1,050 | **260–650** | K0-P1 reused; avoiding primes is K0-P1's bound; the valuation-1 step is one Taylor step |
| P6 several variables | 300–800 | 300–800 | |
| **S2b-P** | 1,450–3,600 | **1,260–3,200** (trigger 3,200) | |
| amendment S′ (ADR 0055) | — | **50–150** | `searchPt` by `Nat.find`, its pin and perturbation |

**Total:** v3.5's 8,720–20,380, plus S2b-P, plus S′, gives **10,030–23,730**. Amendment S itself
is built (about 60 lines of code and 40 of pins).

#### 5. Checklist (v3.2: the files in `notes/decisions/0051-draft/v3.2/`, against `adr55-amendS`)

`Draft.lean` (1,617 lines, 30 `sorry`s), `Tests{A,B,C,D}_body.lean` (166 `#guard`s, all
passing), `NegCD_body.lean`/`negcd.out` (18 false guards, each reported "did not evaluate", 0 other errors), `mutants.json`/`mutants.out`, `fs.out`,
`scope31/` (item 3's probes and summary).

**11. Routing conservativity.** Amendment S changes the builder's answers only where the fixed
points failed. Every ADR 0055 test passes unchanged, and so do S2b's builder-route guards (C-S3b,
`bc`: the same kind through `integrateC` and `integrateE`).

**7. Failure-site table (v3.2).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| a log step above an exp step: the log components fail (H-1) | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's specialization undefined at real parameter values | `hyp_real` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_sound` (`Hyp` assumed) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn`, `ResultE` (route (a)'s witness answers), `WitExt` |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_sound` (any `ZeroRebuild`), `integrateE_completeOn` |
| a forged zero-log rebuild | `integrateE_sound`, `integrateE_conservative_builder` |
| `notFree` with an algebraic relation that kills the generic top (`eZ`) | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| **the tower mentions the related symbol (`eC`, N-1)** | `towerFreeOfVar`, `kummer_elem_iff`, `integrateE_sound` |
| **a composite radical or a second radical relation (`e14`, `e6`, N-2)** | `integrateE_sound` (refused: the remaining ledger's check), `integrateE_completeOn` (outside `S2bInR`) |
| **an input with a radical relation in the scope (`eD`, N-3)** | `S2bInR`, `integrateE_completeOn` |
| **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)** | `hyp_nonvacuous` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| an absolute log entry in a relation (N-5) | `relCert_sound` |
| `κ'` reads another branch than `e₀.eval` (N-4) | `integrateE_sound`, `ResultE.Hyp` (its relation case ties κ′ to the values off σⱼ), `LedgerInAψ` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative`, `integrateE_conservative_builder` |
| no realization exists | `realizationK_exists_exp`, `hyp_nonvacuous` |
| **a proposer's point certifies a dependent ledger (v3.8; forged ledger guard v3.9)** | `indepAt_sound`, `ledgerFreeAt_sound`, `freeE_sound` |
| **the point search does not terminate (v3.8)** | `exists_decPt` |
| **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)** | `freeE_complete`, `exists_decPt` |
| **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)** | `integrateE_completeOn` (over the builder after amendment S′; gD, gD2 and gD3 are guards), `exists_decPt` |
| **the builder's point search runs out of fuel (`gE`; v3.9)** | `exists_decPt` (amendment S′'s search by Nat.find), `integrateE_completeOn` (false over the fuel-64 builder, gE a guard; offered with S′) |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "v3.9 The lead's second decision" --draft notes/decisions/0051-draft/v3.2/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row a log step above an exp step: the log components fail (H-1): RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ, liNonLogK_ofQ, rdeDynK_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_sound, ZeroRebuild, integrateE_completeOn
ok   row a forged zero-log rebuild: integrateE_sound, integrateE_conservative_builder
ok   row `notFree` with an algebraic relation that kills the generic top (`eZ`): relCert_sound, kummer_elem_iff, integrateE_sound
ok   row **the tower mentions the related symbol (`eC`, N-1)**: towerFreeOfVar, kummer_elem_iff, integrateE_sound
ok   row **a composite radical or a second radical relation (`e14`, `e6`, N-2)**: integrateE_sound, integrateE_completeOn, S2bInR
ok   row **an input with a radical relation in the scope (`eD`, N-3)**: S2bInR, integrateE_completeOn
ok   row **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)**: hyp_nonvacuous
ok   row a forged relation or split: relCert_sound, kummer_elem_iff, integrateE_sound
ok   row an absolute log entry in a relation (N-5): relCert_sound
ok   row `κ'` reads another branch than `e₀.eval` (N-4): integrateE_sound, ResultE.Hyp, LedgerInAψ
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative, integrateE_conservative_builder
ok   row no realization exists: realizationK_exists_exp, hyp_nonvacuous
ok   row **a proposer's point certifies a dependent ledger (v3.8; forged ledger guard v3.9)**: indepAt_sound, ledgerFreeAt_sound, freeE_sound
ok   row **the point search does not terminate (v3.8)**: exists_decPt
ok   row **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)**: freeE_complete, exists_decPt
ok   row **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)**: integrateE_completeOn, exists_decPt
ok   row **the builder's point search runs out of fuel (`gE`; v3.9)**: exists_decPt, integrateE_completeOn
failure-site check passed (34 rows, draft notes/decisions/0051-draft/v3.2/Draft.lean)
rc=0
```

**8. Mutation table (v3.2).**

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/v3.2/mutants.json --strict-listings --root <adr55-amendS worktree>
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (110.1 s, peak 5525 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 13 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 27 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 16 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: (v3, re-review: listed against C-S1, not C-S2) a rerouted witness certificate becomes ranGen, whose integral hypothesis CertInA in L itself is false (multi-piece splits are unrealizable in L, ADR 0055 v2 H3), while hyp_real claims it at real values; C-S2's sound and total survive it. No draft input reaches ranGenW yet (every witness certificate probed carries log 1): the guard waits for S2b-W's zero-log rebuild)
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: as M19, ranAbsW's case (hyp_real claims ranAbs's hypothesis at real values))
M21 integrateE: freeE negated (v3.1: was ledgerFreeB): 44 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 3 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 4 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 5 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 13 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
X1 RelCert.check: p not required prime: 1 #guard failures, 0 other errors -> caught
X2 RelCert.check: absolute log entries allowed: 1 #guard failures, 0 other errors -> caught
X3 RelCert.check: ns length unchecked: 1 #guard failures, 0 other errors -> caught
X4 RelCert.check: beta's freeness of sigma_j unchecked: 1 #guard failures, 0 other errors -> caught
X5 SplitCert.check: g's denominators unchecked: 1 #guard failures, 0 other errors -> caught
X6 SplitCert.check: g's coefficient denominators unchecked: 4 #guard failures, 0 other errors -> caught
X7 SplitCert.check: number of parts unchecked: 1 #guard failures, 0 other errors -> caught
X8 irrCheck: zero value accepted: 1 #guard failures, 0 other errors -> caught
X9 integrateE: irreducibility unchecked: 2 #guard failures, 0 other errors -> caught
M36 integrateE: tower freeness of sigma_j unchecked (N-1): 3 #guard failures, 0 other errors -> caught
M37 integrateE: remaining ledger's freeness unchecked (N-2): 4 #guard failures, 0 other errors -> caught
M38 towerFreeOfVar: exp steps unchecked: 4 #guard failures, 0 other errors -> caught
M39 freeE: the proposer's points ignored (v3.1): 1 #guard failures, 0 other errors -> caught
M40 ledgerFreeAt: points accepted without indepAt (v3.1): 3 #guard failures, 0 other errors -> caught
summary: 45 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Stop for the re-review** (the lead: "Push v3.x; then the re-review starts").

### v3.10 The lead's decisions on the v3.2 re-review (2026-11-30): v3.3

**The decision, verbatim:**

> Signed off: ADR 0055 amendment S's statement check; gate
> adr55-amendS now. For ADR 0051 v3.3: R-1 an ADR 0055 amendment bounding
> cbase's fuel in expVecs by Nat.log 2 (Π ns) + 1 (trust base: expVecs
> is pinned), with log 2·log 6¹⁴⁰·e^{x²} and log 2·log 2¹⁴⁰·e^{x²} as
> guards, lgF as C-S9d's guard, a perturbation in ADR 0055's statement
> check, and known-debt until it lands; also sweep Risch/TB and the S2b
> draft for other fuels bounded by a count where the work grows with
> size, and report them together. R-2 a per-entry stop condition for the
> search (κ outside the ℚ-span of bs's vectors at the point, or relAt),
> C-S9c restated for every (bs, κ) with nonzero entries and a lawful
> representative, C-S9d by induction over prefixes, S′'s estimate
> redone. R-3 a lawful-representative hypothesis on C-S2. R-4 add
> log 2·log(2¹⁴⁰)·e^{x²} as M40's honest guard and correct v3.9's
> premise. R-5 one authoritative list of re-typed bodies. R-6 restrict
> B-S5e to the call shape. R-7 make pointsFor lazy (same answers).
> Remove the reviewer's three worktrees. Push; stop for a re-review.

The review is `notes/reviews/2026-11-30-adr51v3.md` (copied verbatim, provenance checked, the
reviewer's three worktrees removed).

#### 1. Amendment S: gated

Gated with `scripts/ci_local/gate_merge.sh adr55-amendS`: local CI passed on the merge `04aa4a06` (0h40m36s, record `notes/ci-runs/04aa4a065c218830de3220249b41ea2aee35f4f1.md`), pushed to main as `d7121d5f` (rc 0).

#### 2. R-1: ADR 0055 amendment F (`adr55-amendF`; `50fadf61` code, `4159985c` the ADR record)

- **The change.** `expVecs` builds its coprime base with `cbase (Nat.log 2 ns.prod + 1) ns`. Each
  successful refinement step divides the list's product by `g ≥ 2`, so the fuel always suffices;
  where the old fuel sufficed, the result is the same.
- **Guards.** In ADR 0055's `Test/Adr55Build1.lean`: `expVecs [2, 6¹⁴⁰]` and `[2, 2¹⁴⁰]` are `some`;
  the old count-bound fuel does not reach a coprime base of `[2, 6¹⁴⁰]`; `log 2·log 6¹⁴⁰·e^{x²}` has
  two log entries, certified free; `log 2·log 2¹⁴⁰·e^{x²}` is re-based to one. In this draft
  (TestsD): `f140` and `d140` (those inputs) answer gen `notElementary` with `ptNone` and `ptMany`,
  `log 2·log 6¹⁴⁰·x` gen `integral`; **`lgF = [log 2, log 6¹⁴⁰]` is certified by `freeE` (C-S9d's
  guard)**. The negative controls gain v3.2's answer (`runP ptNone f140 == "refused notFree"`) and
  `!freeE repT ptMany 0 2 lgF`.
- **Checks** (ADR 0055 § "Amendment F"): `lake build` 5,319 jobs, rc 0; `Adr55Build1` and
  `Adr55WitSign` rc 0; the statement check with **one perturbation for R-1** (the fuel a count
  again) and one for R-7: "62 perturbed copies rejected by Lean; … 65 compiles", rc 0.
- **Trust base, for the lead's sign-off:** `expVecs_C` and `opsFQ_C`'s new texts and the two
  perturbations. Not merged: code, through the gate after sign-off.
- **Known debt** until it lands: `notes/known-debt.md` entry 32, merged documentation-only to main as `87dc6de1`.
- **The sweep** (`Risch/TB` and this draft; the table is in ADR 0055 § "Amendment F"). Bounded by a
  count where the work grows with size: **`cbase` (R-1, fixed)** and **`searchFuel` 64** (known:
  `gE`, `gF`; S′). The others are size-bound (`multB`, `npowBGo`, the rescaling search's
  `List.range q`, the draft's `natRootExact`), count-bound with count-bound work proved sufficient
  (`fuelOf`, TB-S12), or the guards' own (`ptFuel`). Beneath `Risch/TB` but outside the sweep:
  `Risch/FF`'s gcd fuel is the constant 4096; exhaustion means "no simplification", which nothing
  needs (ADR 0047), so it costs canonical forms, not answers.

#### 3. R-2: the search decides per entry

- **C-D17c′ `outSpanAt rep pt bs κ`**: at the point every value of `bs ++ [κ]` is defined and
  nonzero, the exponent vectors exist, and `κ`'s vector is outside the `ℚ`-span of `bs`'s. It says
  nothing about `bs`'s own independence.
- **C-S9a′ `outSpanAt_sound` (proved):** in every relation `(Π (bs ++ [κ])ᵢ^{mᵢ})² = 1`, `κ`'s
  exponent is `0`. (Its proof is TB-S10a's up to the vanishing combination, then
  `last_zero_of_not_span`, proved.)
- **`indep_of_prefixes` (proved):** if every entry's exponent vanishes in every relation among the
  entries up to it, the list is independent (downward induction on the index).
- **C-D17e `ledgerFreeAt`, per entry:** each log entry certified by `outSpanAt` against the entries
  before it, at some offered point. **C-S9b `ledgerFreeAt_sound` re-proved** from C-S9a′ and
  `indep_of_prefixes`; C-S9b′ `freeE_sound` unchanged. v3.1's C-S9a (`indepAt_sound`) is no longer
  used and is removed.
- **C-D17c `decEntry rep pt bs κ := outSpanAt … || (relAt …).isSome`**, the stop condition.
  `ptFuel F` and `ptDyn` propose one point per entry: the first that decides it against the entries
  before it.
- **C-S9c `exists_decPt`, restated (goal; S2b-P):** for **every** `bs` and `κ` whose entries are
  nonzero with checked representatives (`rep? b` is `some`, which a call site can decide), some
  enumerated point decides `κ` against `bs`, whatever `bs`'s own dependence. **The lead's form**,
  for a lawful representative and nonzero entries, is `exists_decPt_lawful`, proved from it. Proof
  plan: at a point where the specialization is defined and injective on the group `bs ++ [κ]`
  generates modulo `±1`, either `κ` is generically independent of `bs`, and then its vector is
  outside their span there; or some `κ^N = ±Π bᵢ^{mᵢ}`, and then any span coefficients at the
  point are a generic relation, which `relAt`'s exact check accepts. It needs amendment F (with
  the count-bound fuel, `[2, 6¹⁴⁰]` was decided at no point).
- **C-S9d `freeE_complete`, by induction over prefixes (goal; plan):** for a free ledger and each
  entry `i`, C-S9c gives `ptDyn`'s point for it. There `relAt` cannot pass its exact check (that
  would be a relation among a free ledger's entries), so `outSpanAt` holds, and `ledgerFreeAt`
  accepts; its soundness is the induction (`indep_of_prefixes`). The exp half is `spanQS_none_iff`.
- **Guards:** the review's three lists (`[2, 4, 3]`, `[−1, 2]`, `[2, 2c₀+2, c₀+1, 3]`) have every
  entry decided within 64 points; for `3` against `[2, 4]`, `indepAt` is false and `relAt` `none`,
  but `decEntry` holds (and its negation is a negative control). `bs3`'s last entry is decided by
  `relAt`'s `(1, [1, 1])`.
- **New mutants:** M41 (`outSpanAt` without its span test), M42 (`decEntry` without `relAt`), M43
  (`decEntry` with v3.1's whole-prefix `indepAt`); M40 now mutates `outSpanAt` in `ledgerFreeAt`.
- **S′'s estimate, redone.** The review's call-site problem (S′'s `Nat.find` needs an existence
  proof its call site can discharge) is gone: C-S9c now holds for every `(bs, κ)` under a
  hypothesis the builder can decide (`∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? b).isSome`), so S′ is
  `searchPt rep bs κ := if h : … then some (ptEnum (Nat.find (exists_decPt … h))) else none`,
  with the builder's state untouched. But C-S9c's proof must then be importable by
  `Interface.lean`: S′ splits the point layer (`rep?`, `evalAt`, `expVecs`, `indepAt`, `relAt`,
  `outSpanAt`, `decEntry`, `ptEnum`) into its own `Risch/TB` module, below S2b-P's proof of C-S9c,
  below `opsFQ`, and moves their pins in the statement check. `logIndep` stays whole-list
  (TB-S10a untouched). **S′: 120–260** (v3.9: 50–150): the module split and pin moves 60–120,
  `searchPt` by `Nat.find` with its decided hypothesis 30–60, pins and perturbations 30–80. It
  lands after S2b-P proves C-S9c (no `sorry` on `main`).

#### 4. R-3: C-S2 for a lawful representative

`integrateE_completeOn` takes `hrep : ∀ {n} (x : FQ n), FQ.mk (rep x) = x`. `exists_lawfulRep`
(proved, `Quotient.out`) shows the hypothesis is satisfiable. Guard: with `repZ` (a representative
that never checks) `outSpanAt` certifies nothing, and the in-scope `gA` is refused `notFree` with
`ptNone` and `ptMany`.

#### 5. R-4: v3.9's premise corrected; M40's honest guard

- **v3.9 item 2 said no honest ledger reaches `freeE` while dependent in its logs. That was false**
  (corrected there): over amendment S's builder, the in-scope `log 2·log(2¹⁴⁰)·e^{x²}` gave the
  dependent ledger `[log 2, log 2¹⁴⁰]`, and under M40 a false `notElementary` (the review's
  `ce/M40.out`).
- **The lead's input is in the tests (`d140`), but it is no longer M40's guard.** This draft compiles
  against amendment F, needed for `lgF` (C-S9d's guard). Under F, `log 2·log(2¹⁴⁰)·e^{x²}` is
  re-based to one entry (`ledLogsFree d140 == some (1, true)`), so it no longer reaches `freeE`
  dependent, as the review predicted ("It stops being one once R-1 is fixed"). It is R-1's guard.
- **M40's honest guard is `gF`.** It uses `gE`'s construction with a dependent value:
  `f = 2 + Π_{t∈{−4…4,7}}(c₀ − t)` is `2` at both fixed points and at all 64 searched points. So
  `relAt` never sees `2f = 2·f` exactly, because at each point `2, 2, 4` has other relations. Then
  `gF = log 2·log f·log(2f)·e^{x²}` (in scope) keeps a dependent ledger
  (`ledLogsFree gF == some (3, false)`). It is refused `notFree` with `ptNone`, `ptFuel 64` and
  `ptMany`. Its negation, `runP ptMany gF != "refused notFree"`, is a negative control. `gF` stays
  reachable until S′; `lgDep` stays.

#### 6. R-5: one authoritative list of re-typed bodies

This table supersedes decision 5's list, v2.3's table and v3.4's changes, which are amended in
place to point here. The statement check (S2b-S) pins each `rfl` row.

| body (today) | where | what happens | pin at `ℚ` |
|---|---|---|---|
| `WeakNormEvX`, `.check` | `Exp/PolyStages` | re-typed: `WeakNormEvXG K₀ K`, `.check ops` | `WeakNormEvXG.check_ofQ`, `rfl` (proved) |
| `weakNormEvForG`, `weakNormWitG` | `Exp/PolyStages` | re-typed: readers from `ops`, `r₀ : Poly K₀` | `rfl` |
| `drvs`, `paramExpX`, `paramExpX0`, `expND`, `sdStage`, `bdStage`, `ordNum`, `logDeriv3`, `limIntExpX` | `P11b/Exec` | re-typed: `TowerK K₀`, readers from `ops` | `rfl` |
| **`liFromParam`, `rdeFromParam`** | `P11b/Exec` | re-typed, as above; **signed-off provenance bodies: the re-typed text comes to the lead for sign-off** | `rfl` |
| `rdeExp`, `derivExp` | `Exp/Driver` | re-typed, as above | `rfl` |
| `logPartT`, `expLogStage` | `Exp/ExpStep` | replaced over `K₀` by `expLogStageK ι fp` (residues in `K₀`) | equality through `.toC` (as ADR 0039's `ofFP_ofQ`) |
| `b1Target` | `B1/System` | replaced over `K₀` by `b1TargetK` (`spanQS`) | `rfl` if `spanQS` at `ℚ` is `spanQ`, else proved |
| — (new) `liNonLogK` | this draft | new over `K₀`, on the re-typed `drvs`, `liFromParam`, `limIntExpX` | B-S5d `liNonLogK_ofQ` (today's decided answers) |
| — (new) `rdeDynK` | this draft | new over `K₀`, on the re-typed `rdeFromParam` | B-S5e `rdeDynK_ofQ` (at the call shape, R-6) |
| `intOfG`, `stripG`, `candG`, `paramPrimX` (generic in `K`) | `Exp/…`, `P11b/Exec` | **not re-typed**; over `K₀` the instance `ToRat (LvlK K₀ n)` | none (the instance's lawfulness, A-S1) |
| `coreG`, `expRounds`, `primRounds`, `paramPrimX0`, `intLimFrom`, `ippLoop3`, `stepLogW`, **`stepExpR`** | `P11b/Exec` | **not edited** (signed-off provenance bodies; `runXE` uses `stepExpK`, not `stepExpR`) | none |

Any other edit to signed-off text stops the stage (trigger 4, v3.4).

#### 7. R-6: B-S5e at the call shape

`rdeDynK_ofQ` is stated for `fc = i·Db` with `i ≠ 0` only (`stepExpK`'s call, as in `SoundE.rdeE_no`
and `TotalE.rdeE_ok`), so `rdeDynK`'s body may read `b`.

#### 8. R-7: the search lazy

In amendment F: `logRel` tries the fixed points before the search (`Option.orElse`), and
`logIndep` uses `||`, which short-circuits. `logRel_eq_pointsFor` and `logIndep_eq_pointsFor`
(proved) give amendment S's answers. The statement check pins the lazy text and rejects it
without the search.

#### 9. Estimates

| part | v3.9 | v3.10 | why |
|---|---|---|---|
| P1 point-general soundness | done | done (re-proved per entry: C-S9a′, `indep_of_prefixes`, C-S9b; ~150 lines) | R-2 |
| P2 enumeration, `ptDyn`, C-S9d from C-S9c | 100–250 | 120–280 | per entry; C-S9d through `relAt`'s exact check |
| P3 the bridge from `decEntry`'s computation | 300–800 | 400–950 | + `cbase`'s fuel suffices (amendment F's argument, proved) |
| P4–P6 | 900–2,150 | 900–2,150 | |
| **S2b-P** | 1,260–3,200 | **1,380–3,550** (trigger 3,550) | |
| amendment S′ | 50–150 | **120–260** | item 3 |
| amendment F (built) | — | done (~40 lines of code, 30 of pins and guards) | |

**Total:** 10,030–23,730 becomes **10,220–24,190**.

#### 10. Checklist (v3.3: the files in `notes/decisions/0051-draft/v3.3/`, against `adr55-amendF`)

`Draft.lean` (1,720 lines, 30 `sorry`s), `Tests{A,B,C,D}_body.lean` (181 `#guard`s, all
passing), `NegCD_body.lean`/`negcd.out` (all 22 false guards fail with "did not evaluate", 0 other errors), `mutants.json`/`mutants.out`, `fs.out`.

**2. Degenerate settings of the new statements** (✓ machine-checked guard; ✓p by proof):

| statement | setting | result |
|---|---|---|
| C-S9a′ `outSpanAt_sound` | `bs = []`: `2` certified; `−1` (torsion, vector `0`) never; a zero value never; `1/c₀` not at `c₀ = 0`, certified at `c₀ = 2` | ✓ |
| | a representative that does not check (`repZ`) | ✓ certifies nothing (a refusal) |
| `indep_of_prefixes` | the empty list | ✓p (vacuous) |
| C-S9c `exists_decPt` | `[]` (proposes nothing); torsion `[−1, 2]` (`relAt`); a dependent prefix (`[2, 4, 3]`, `[2, 2c₀+2, c₀+1, 3]`); a constant entry of high multiplicity (`lgF`, under amendment F) | ✓ |
| `exists_decPt_lawful` | its hypothesis satisfiable | ✓p (`exists_lawfulRep`) |
| C-S9b `ledgerFreeAt_sound` | a forged dependent ledger (`lgDep`), 200 points; an honest dependent one (`gF`) | ✓ refused |
| C-S2 (R-3) | a representative that does not check | ✓ excluded by `hrep`; `repZ` refuses `gA` (guard) |
| B-S5e (R-6) | `i = 0`; `b` arbitrary | excluded (as `rdeE_no`); allowed at the call shape |

**7. Failure-site table (v3.3).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| a log step above an exp step: the log components fail (H-1) | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's specialization undefined at real parameter values | `hyp_real` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_sound` (`Hyp` assumed) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn`, `ResultE` (route (a)'s witness answers), `WitExt` |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_sound` (any `ZeroRebuild`), `integrateE_completeOn` |
| a forged zero-log rebuild | `integrateE_sound`, `integrateE_conservative_builder` |
| `notFree` with an algebraic relation that kills the generic top (`eZ`) | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| **the tower mentions the related symbol (`eC`, N-1)** | `towerFreeOfVar`, `kummer_elem_iff`, `integrateE_sound` |
| **a composite radical or a second radical relation (`e14`, `e6`, N-2)** | `integrateE_sound` (refused: the remaining ledger's check), `integrateE_completeOn` (outside `S2bInR`) |
| **an input with a radical relation in the scope (`eD`, N-3)** | `S2bInR`, `integrateE_completeOn` |
| **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)** | `hyp_nonvacuous` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| an absolute log entry in a relation (N-5) | `relCert_sound` |
| `κ'` reads another branch than `e₀.eval` (N-4) | `integrateE_sound`, `ResultE.Hyp` (its relation case ties κ′ to the values off σⱼ), `LedgerInAψ` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative`, `integrateE_conservative_builder` |
| no realization exists | `realizationK_exists_exp`, `hyp_nonvacuous` |
| **a proposer's point certifies a dependent ledger (v3.8; v3.10: per entry; guards lgDep and gF)** | `outSpanAt_sound`, `indep_of_prefixes`, `ledgerFreeAt_sound`, `freeE_sound` |
| **the point search does not terminate (v3.8; v3.10: a dependent prefix, R-2)** | `exists_decPt` (per entry, for every list), `exists_decPt_lawful` |
| **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)** | `freeE_complete`, `exists_decPt` |
| **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)** | `integrateE_completeOn` (over the builder after amendment S′; gD, gD2 and gD3 are guards), `exists_decPt` |
| **the builder's point search runs out of fuel (`gE`, `gF`; v3.9, v3.10)** | `exists_decPt` (amendment S′'s search by Nat.find), `integrateE_completeOn` (false over the fuel-64 builder, gE and gF guards; offered with S′) |
| **a constant entry of high multiplicity exhausts `expVecs`' fuel (v3.10, R-1)** | `integrateE_completeOn` (over the builder with ADR 0055 amendment F; f140 and d140 are guards), `freeE_complete` (lgF its guard), `exists_decPt` |
| **a representative that does not check (v3.10, R-3)** | `integrateE_completeOn` (a lawful representative assumed), `exists_lawfulRep` (one exists) |
| **a pin over arguments the call never passes (v3.10, R-6)** | `rdeDynK_ofQ` (at the call shape i·Db with i ≠ 0) |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "v3.10 The lead's decisions on the v3.2 re-review" --draft notes/decisions/0051-draft/v3.3/Draft.lean
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row a log step above an exp step: the log components fail (H-1): RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ, liNonLogK_ofQ, rdeDynK_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_sound, ZeroRebuild, integrateE_completeOn
ok   row a forged zero-log rebuild: integrateE_sound, integrateE_conservative_builder
ok   row `notFree` with an algebraic relation that kills the generic top (`eZ`): relCert_sound, kummer_elem_iff, integrateE_sound
ok   row **the tower mentions the related symbol (`eC`, N-1)**: towerFreeOfVar, kummer_elem_iff, integrateE_sound
ok   row **a composite radical or a second radical relation (`e14`, `e6`, N-2)**: integrateE_sound, integrateE_completeOn, S2bInR
ok   row **an input with a radical relation in the scope (`eD`, N-3)**: S2bInR, integrateE_completeOn
ok   row **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)**: hyp_nonvacuous
ok   row a forged relation or split: relCert_sound, kummer_elem_iff, integrateE_sound
ok   row an absolute log entry in a relation (N-5): relCert_sound
ok   row `κ'` reads another branch than `e₀.eval` (N-4): integrateE_sound, ResultE.Hyp, LedgerInAψ
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative, integrateE_conservative_builder
ok   row no realization exists: realizationK_exists_exp, hyp_nonvacuous
ok   row **a proposer's point certifies a dependent ledger (v3.8; v3.10: per entry; guards lgDep and gF)**: outSpanAt_sound, indep_of_prefixes, ledgerFreeAt_sound, freeE_sound
ok   row **the point search does not terminate (v3.8; v3.10: a dependent prefix, R-2)**: exists_decPt, exists_decPt_lawful
ok   row **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)**: freeE_complete, exists_decPt
ok   row **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)**: integrateE_completeOn, exists_decPt
ok   row **the builder's point search runs out of fuel (`gE`, `gF`; v3.9, v3.10)**: exists_decPt, integrateE_completeOn
ok   row **a constant entry of high multiplicity exhausts `expVecs`' fuel (v3.10, R-1)**: integrateE_completeOn, freeE_complete, exists_decPt
ok   row **a representative that does not check (v3.10, R-3)**: integrateE_completeOn, exists_lawfulRep
ok   row **a pin over arguments the call never passes (v3.10, R-6)**: rdeDynK_ofQ
failure-site check passed (37 rows, draft notes/decisions/0051-draft/v3.3/Draft.lean)
(exit 0)
```

**8. Mutation table (v3.3).**

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/v3.3/mutants.json --strict-listings --root <adr55-amendF worktree>
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (116.7 s, peak 5543 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 14 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 28 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 16 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: (v3, re-review: listed against C-S1, not C-S2) a rerouted witness certificate becomes ranGen, whose integral hypothesis CertInA in L itself is false (multi-piece splits are unrealizable in L, ADR 0055 v2 H3), while hyp_real claims it at real values; C-S2's sound and total survive it. No draft input reaches ranGenW yet (every witness certificate probed carries log 1): the guard waits for S2b-W's zero-log rebuild)
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: as M19, ranAbsW's case (hyp_real claims ranAbs's hypothesis at real values))
M21 integrateE: freeE negated (v3.1: was ledgerFreeB): 48 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 3 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 4 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 5 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 13 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
X1 RelCert.check: p not required prime: 1 #guard failures, 0 other errors -> caught
X2 RelCert.check: absolute log entries allowed: 1 #guard failures, 0 other errors -> caught
X3 RelCert.check: ns length unchecked: 1 #guard failures, 0 other errors -> caught
X4 RelCert.check: beta's freeness of sigma_j unchecked: 1 #guard failures, 0 other errors -> caught
X5 SplitCert.check: g's denominators unchecked: 1 #guard failures, 0 other errors -> caught
X6 SplitCert.check: g's coefficient denominators unchecked: 4 #guard failures, 0 other errors -> caught
X7 SplitCert.check: number of parts unchecked: 1 #guard failures, 0 other errors -> caught
X8 irrCheck: zero value accepted: 1 #guard failures, 0 other errors -> caught
X9 integrateE: irreducibility unchecked: 2 #guard failures, 0 other errors -> caught
M36 integrateE: tower freeness of sigma_j unchecked (N-1): 3 #guard failures, 0 other errors -> caught
M37 integrateE: remaining ledger's freeness unchecked (N-2): 4 #guard failures, 0 other errors -> caught
M38 towerFreeOfVar: exp steps unchecked: 4 #guard failures, 0 other errors -> caught
M39 freeE: the proposer's points ignored (v3.1): 1 #guard failures, 0 other errors -> caught
M40 ledgerFreeAt: points accepted without outSpanAt (v3.1; v3.3 per entry): 6 #guard failures, 0 other errors -> caught
M41 outSpanAt: the span test dropped (v3.3, R-2): 7 #guard failures, 0 other errors -> caught
M42 decEntry: relAt ignored (v3.3, R-2): 4 #guard failures, 0 other errors -> caught
M43 decEntry: v3.1's whole-prefix indepAt (v3.3, R-2): 2 #guard failures, 0 other errors -> caught
summary: 48 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Stop for the re-review** (the lead: "Push; stop for a re-review").

### v3.11 The lead's decisions on the v3.3 re-review (2026-12-01): v3.4

**The decision, verbatim:**

> Signed off: ADR 0055 amendment F (expVecs' fuel Nat.log 2 (Π ns) + 1;
> the lazy logRel/logIndep with their answers-unchanged lemmas; the
> statement check's perturbations). Gate adr55-amendF. Copy the review
> (~/scratch/review-adr51v4/REPORT.md) into notes/reviews/ with the
> provenance check; remove the reviewer's five worktrees. Then amendment
> S′ as an ADR 0055 amendment in form (a): amendment S's fuel-64
> whole-list search first, then Nat.find over C-S9c (per entry), with
> log 2·log(c₀+1)·log 5·x through integrateC as a conservativity guard
> and a statement-check perturbation dropping the first stage. V-2:
> record the three base guards changing at S′ (refusal → answer), and
> retire M40's honest guard then (lgDep's forgeries suffice, rule 9b),
> re-running the harness. V-3: record in known debt that integrateC
> refuses log 2·log(c₀+1)·log 3·e^{x²} (only S2b's ptDyn answers it),
> with fix (b), a per-entry logIndep in the builder, as the possible
> remedy. Then ADR 0051 v3.4 offering C-S2 with S′, for a short
> confirmation.

The review is `notes/reviews/2026-12-01-adr51v4.md`. It is copied verbatim, with its provenance
checked (the replay of the reviewer's four writes equals `REPORT.md`, and a perturbed copy does not).
The reviewer's five worktrees are removed. The two S′ simulations (`sp`, `sp2`) were kept as diffs
first, in `~/scratch/adr51/spprime/`.

#### 1. Amendment F: signed off and gated

`gate_merge.sh adr55-amendF` passed local CI on the merge `5a2fa49d` (0 h 41 m 34 s; record
`notes/ci-runs/5a2fa49d3837af4f0dc89591c64fc56b43ea0f44.md`). It was pushed to main as `fb4695fb`
(rc 0). The sign-off is recorded in ADR 0055 (`506983e0`). Known-debt entry 32 is marked resolved,
in the same documentation-only merge as entry 33 (`bd33df0c`).

#### 2. V-1: ADR 0055 amendment S′ in form (a) (`adr55-amendSp`: `2fa12867`, `f2a91a4d`)

ADR 0055's section "Amendment S′" has the whole record. In brief:
- **The change.** `searchPt` keeps amendment S's fuel-64 whole-list search first. If that finds
  nothing, and C-S9c's hypotheses hold (decided), it takes
  `ptEnum (Nat.find (exists_decPt rep bs κ h))`.
- **Where the pieces live.** The point layer moves verbatim to `Risch/TB/Point.lean`, with
  `outSpanAt` and `decEntry` added from this ADR. C-S9c (`exists_decPt`) is stated in
  `Risch/TB/PointExists.lean`, below `Interface.lean`.
- **C-S9c is a `sorry` there.** Its proof is S2b-P, and **amendment S′ lands on `main` only with
  it.**
- **The lead's conservativity guard** (`Test/Adr55Build1.lean`): `integrateC` on
  `log 2·log(c₀+1)·log 5·x` is gen `integral`. So are the re-review's other two V-1 inputs: `…·log 7·x`
  is gen `integral` and `…·log 5·e^{x²}` is `toS2b`. Each has three log entries, certified free.
- **The lead's perturbation** (the first stage dropped) is in the statement check, among six new
  ones: 68 perturbed copies rejected, 71 compiles, rc 0. It is also checked as a behaviour, as a
  library mutant (item 6): with the first stage dropped, the conservativity guards fail.
- **Executable.** `#guard`s evaluate through `Nat.find` over the `sorry`'d C-S9c, because proofs are
  erased. A false guard through it fails, as a control (`~/scratch/adr51/spprime/T.lean`).
- **Rule 14.** No `integral`/`notElementary` flip. `gE` and `gF` change from a refusal to an answer.

#### 3. V-2: the three base guards, and M40's honest guard retired

| guard (`TestsD_body.lean`) | v3.3 (amendment F) | v3.4 (S′) |
|---|---|---|
| `gE` with `ptNone` and `ptFuel 64` | `refused notFree` | gen `notElementary` (and `ledLogsFree gE == some (2, true)`, new) |
| `ledLogsFree gF` | `some (3, false)` | `some (2, true)` (`2fT = 2·fT` found, re-based) |
| `gF` with `ptNone`, `ptFuel 64`, `ptMany` | `refused notFree` | gen `notElementary` |

- **The answers are right.** `gE` and `gF` are each a nonzero constant times `e^{x²}`, so they are
  not elementary. These are refusal-to-answer changes (rule 14: no flip). The old answers are
  NegCD's false guards now (item 8).
- **M40's honest guard is retired** (the lead). Over S′, no honest input reaches `freeE` with a
  dependent ledger (if C-S9c holds). M40 (points accepted without `outSpanAt`) is caught by `lgDep`'s
  forgeries (rule 9b). In the harness re-run M40 fails 4 guards (before: 6). Applied by hand
  (`~/scratch/adr51/v34/M40.lean`), they are `lgDep`'s three and the `repZ` guard (a representative
  that never checks, also adversarial). No honest-input guard is among them.
- v3.3's NegCD guard `runP ptMany gF != "refused notFree"` would now evaluate to `true`. It is
  replaced by v3.3's three answers as false guards.

#### 4. V-3: known debt 33

`notes/known-debt.md` entry 33 (`bd33df0c`, on main): `integrateC` refuses
`log 2·log(c₀+1)·log 3·e^{x²}`. Only S2b's per-entry points answer it.
- **Why.** The builder's `logIndep` is whole-list. Amendment S's 64 points take
  `c₀ ∈ {−4, …, 3}`, where `[2, c₀+1, 3]` is dependent or has a unit value. S′'s point is `c₀ = 0`,
  where `1`'s vector is `0`.
- **The possible remedy:** fix (b), a per-entry `logIndep`, with TB-S10a re-proved from the
  builder's invariant.
- **Guards:** `runC v3i == "notFree"`, `runP ptNone v3i == "refused notFree"`, and
  `runP (ptFuel 64) v3i == "gen notElementary"`. The last is the run C-S2 makes, with `ptDyn` in
  place of `ptFuel 64`.

#### 5. C-S2 offered with S′ (for the lead's short confirmation)

**C-S2** `integrateE_completeOn (rep) (hrep : ∀ {n} (x : FQ n), FQ.mk (rep x) = x) : ExpCompleteOn
S2bInR (runE (towerBuilderFQ k) rep)`. Its statement is unchanged since v3.3. `towerBuilderFQ` is now
ADR 0055's builder with amendments F (on main) and S′ (on `adr55-amendSp`).

**Named dependency: C-S9c** (`exists_decPt`), now stated in ADR 0055 (`Risch/TB/PointExists.lean`),
since S′'s builder uses it. Its proof is S2b-P (1,380–3,550). S′ and C-S2's proof land after it.

**What changed since v3.3.**
- The fuel-64 gap is closed in the builder itself. `gE` and `gF` are answered with every proposer,
  `ptNone` included.
- Over S′, C-S2's run (`ptDyn`) answers every probe the re-review ran (its §3 table). These are
  `gA`–`gF`, `gD2`, `gD3`, the V-1 and V-3 inputs, `f140`, `d140` and `f140x`. The draft's guards
  check them with `ptNone`, `ptFuel 64` or `ptMany` standing in for `ptDyn`.
- C-S2 is the headline over `S2bInR` for a lawful representative. It holds for every builder field
  `S2bInR` reaches, because `freeE` re-checks the builder's ledger per entry at `ptDyn`'s points
  (C-S9d, `freeE_complete`).
- Soundness (C-S7) holds for every builder, unchanged.

**Open goals** (the draft's 29 `sorry`s: v3.10's 30 less `exists_decPt`, which moved to ADR 0055).
None is new. Besides C-S9c in ADR 0055, they are:
- **the headlines:** `integrateE_completeOn` (C-S2), `integrateE_sound` (C-S7), `hyp_real`,
  `hyp_nonvacuous` (C-S8), `integrateE_conservative` and `integrateE_conservative_builder`;
- **C-S9d:** `freeE_complete`;
- **the run parameters:** `RunParamsE.dyn_sound`, `RunParamsE.dyn_total`, `RunParamsE.ofQ_sound`,
  `RunParamsE.ofQ_total`, `ofQ_agree`, `runXE_log`;
- **the stage:** `rischK₀E_sound`, `rischK₀E_total`, `rischK₀E_ofQ`, `noPosIntRootK_iff`,
  `noPosIntRootK_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ`, `spanToRat_lawful`, `isK₀LogForm_not_c1`;
- **relations:** `relCert_sound`, `kummer_elem_iff`;
- **the dynamic definitions:** `expLogStageK`, `liNonLogK`, `rdeDynK`, `relDyn`, `zrDyn`.

#### 6. The draft (v3.4: `notes/decisions/0051-draft/v3.4/`, compiled against `adr55-amendSp`)

- **One copy of each moved definition.** `outSpanAt` (C-D17c′), `zz`, `ptComp`, `ptEnum` (C-D17b) and
  `decEntry` (C-D17c) are ADR 0055's now, in `Risch/TB/Point.lean`, and C-S9c is in `PointExists.lean`.
  The draft uses them through `export` aliases. Its own copies are deleted, so there is one copy of
  each. `ptFuel`, `ptDyn`, `ledgerFreeAt`, `freeE` and the proved lemmas stay in the draft.
- **M41–M43 move with their definitions.** The harness mutates only the draft's text, so they are
  run as library mutants instead (`~/scratch/adr51/spprime/libmut2.py`). Each is applied to the
  library in a detached worktree at the S′ commit and rebuilt, then the v3.4 draft with its tests and
  `Test/Adr55Build1.lean` are compiled. The lead's "first stage dropped" is run the same way. Output:

  ```
  M41L outSpanAt: the span test dropped: draft: 9 #guard failures, 1 other errors, rc=1; Build1: 3 #guard failures, 0 other errors, rc=1; Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  M42L decEntry: relAt ignored: draft: 0 #guard failures, 0 other errors, rc=124 (TIMEOUT); Build1: 0 #guard failures, 0 other errors, rc=124 (TIMEOUT); Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  M43L decEntry: the whole-list indepAt: draft: 3 #guard failures, 0 other errors, rc=1; Build1: 1 #guard failures, 0 other errors, rc=1; Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  S1L searchPt: the first stage dropped (S′ as first designed; V-1): draft: 1 #guard failures, 0 other errors, rc=1; Build1: 3 #guard failures, 0 other errors, rc=1; Point: 0 #guard failures, 0 other errors, rc=0 -> caught
  restored clean
  (exit 0)
  ```

  M42L (`decEntry` without `relAt`) makes the builder's `Nat.find` diverge on a dependent entry, since
  `outSpanAt` never holds there. So a file that calls the builder reports nothing before its timeout:
  the draft and `Adr55Build1` both time out. The stop-condition guards are therefore in their own
  file, `Test/Adr55Point.lean`, which imports only the point layer and catches it. M41L's one "other
  error" in the draft is a proof the mutant breaks (line 854); it is not counted, and 9 guards fail.
- **The tests.** The three V-2 guards are updated, and the V-1 and V-3 guards are added
  (`v1a`, `v3i`).

#### 7. Estimates

S′ is built at about 265 lines besides the moved ones, at the top of its estimate of 120–260 (ADR
0055's section counts them; the extra test file is most of the excess). C-S9c's proof stays in S2b-P
(1,380–3,550). The total, 10,220–24,190, moves by at most 5 lines; nothing was re-scoped.

#### 8. Checklist (v3.4: the files in `notes/decisions/0051-draft/v3.4/`, against `adr55-amendSp`)

`Draft.lean` (1,691 lines, 29 `sorry`s). `Tests{A,B,C,D}_body.lean` (185 `#guard`s, all passing).
`NegCD_body.lean`/`negcd.out`: all 26 false guards fail with "did not evaluate", 0 other errors. Then
`mutants.json`/`mutants.out`, `libmut.out` and `fs.out`.

**2. Degenerate settings of S′** (✓ machine-checked guard):

| statement / definition | setting | result |
|---|---|---|
| `searchPt`'s second stage | a zero entry in `bs`; `κ = 0`; a representative that never checks (`repZ`) | ✓ `none`: C-S9c's hypothesis fails, and `Nat.find` is not reached |
| | `bs = []` | ✓ a point (honest control) |
| | a dependent prefix (`[2, 4]` against `3`) | ✓ decided per entry at `ptEnum 0`, where the whole-list `indepAt` fails |
| | a dependent entry (`4` against `[2]`) | ✓ never `outSpanAt` at 200 points; decided by `relAt` |
| | the first stage finds nothing (`log fE` against `[2]`) | ✓ the second stage's point is `c₀ = −5` |
| C-S2 over S′ | the V-1 inputs (S′ alone would lose them) | ✓ answered as under amendment S |
| | the V-3 input | ✓ answered by S2b's per-entry points; `integrateC` refuses it (known debt 33) |

**7. Failure-site table (v3.4).**

| failure site | excluded by |
|---|---|
| a forged stage `ok` (wrong `v₀`, logs, root sums) | `rischK₀E_sound`, `checkOkEK`, `rischK₀E_total` |
| a forged RDE `sol` | `rischK₀E_sound`, `rdeCheckK`, `stepExpK` |
| a wrong RDE or stage `no` | `RunParamsE.dyn_sound` |
| a log step above an exp step: the log components fail (H-1) | `RunParamsE.dyn_total`, `liDyn`, `dyn_agree` |
| the component errs where today's run is `undecided` (B1 over `K₀`) | `RunParamsE.dyn_total` |
| a residue that is a parameter (`z − c₁`) | `noPosIntRootK_iff`, `RunParamsE.dyn_total` |
| the reader reads a non-rational, or misses a rational | `spanToRat_lawful` |
| a forged weak-normality witness `r₀` | `NoPosIntRootEvK.sound` |
| the re-typed bodies change today's `ℚ` answers | `WeakNormEvXG.check_ofQ`, `rischK₀E_ofQ`, `liNonLogK_ofQ`, `rdeDynK_ofQ` |
| an exp of a constant (`Db = 0`) | `rischK₀E_sound` (its obligation `RunParamsE.SoundE`), `realizationK_exists_exp` |
| the run `unknown` on a regular tower | `rischK₀E_total` |
| an `integral` answer's certificate unreadable at real parameter values (S2b-C spike: 1/((x − σ₀)(x − c₀)), σ₀ = log 2, at κ c₀ = log 2; corrected 2026-12-03, the row cited `hyp_real`, whose `Hyp` contained no specialization of the answer) | `integrateE_sound` (`Hyp` carries κ' for every ranGen, ranGenW and ranRel answer), `hyp_nonvacuous` |
| a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`) | `hyp_real` (excluded from its claim), `integrateE_sound` (`Hyp` assumed) |
| the builder refuses an in-scope valid input | `integrateE_completeOn` (the interface `TowerBuilderFQ`, field complete) |
| a witness certificate | `integrateE_completeOn`, `ResultE` (route (a)'s witness answers), `WitExt` |
| a witness ledger with `log 1` (CE2 under the merged builder) | `expLog_eq_one`, `integrateE_sound` (any `ZeroRebuild`), `integrateE_completeOn` |
| a forged zero-log rebuild | `integrateE_sound`, `integrateE_conservative_builder` |
| `notFree` with an algebraic relation that kills the generic top (`eZ`) | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| **the tower mentions the related symbol (`eC`, N-1)** | `towerFreeOfVar`, `kummer_elem_iff`, `integrateE_sound` |
| **a composite radical or a second radical relation (`e14`, `e6`, N-2)** | `integrateE_sound` (refused: the remaining ledger's check), `integrateE_completeOn` (outside `S2bInR`) |
| **an input with a radical relation in the scope (`eD`, N-3)** | `S2bInR`, `integrateE_completeOn` |
| **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)** | `hyp_nonvacuous` |
| a forged relation or split | `relCert_sound`, `kummer_elem_iff`, `integrateE_sound` |
| an absolute log entry in a relation (N-5) | `relCert_sound` (proved in `Risch/S2b/RelSound.lean`, S2b-R; no longer in the draft), `integrateE_sound` (C-S7, whose relation-route branch consumes it) |
| `κ'` reads another branch than `e₀.eval` (N-4) | `integrateE_sound`, `ResultE.Hyp` (its relation case ties κ′ to the values off σⱼ), `LedgerInAψ` |
| an input defined formally but nowhere in `cS r` | `integrateE_completeOn` (decision 3) |
| a kind change at `ℚ` (rule 14) | `rischK₀E_ofQ` |
| a kind change on log towers | `rischK₀E_log`, `integrateE_conservative`, `integrateE_conservative_builder` |
| no realization exists | `realizationK_exists_exp`, `hyp_nonvacuous` |
| **a proposer's point certifies a dependent ledger (v3.8; v3.10: per entry; v3.11: guard lgDep, gF answered under S′)** | `outSpanAt_sound`, `indep_of_prefixes`, `ledgerFreeAt_sound`, `freeE_sound` |
| **the point search does not terminate (v3.8; v3.10: a dependent prefix, R-2)** | `exists_decPt` (per entry, for every list), `exists_decPt_lawful` |
| **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)** | `freeE_complete`, `exists_decPt` |
| **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)** | `integrateE_completeOn` (over the builder after amendment S′; gD, gD2 and gD3 are guards), `exists_decPt` |
| **the builder's point search runs out of fuel (`gE`, `gF`; v3.9, v3.10; v3.11: closed by ADR 0055 amendment S′)** | `exists_decPt` (S′'s second stage, Nat.find over it; ADR 0055's PointExists.lean), `integrateE_completeOn` (over the builder with S′; gE and gF answered with every proposer, guards) |
| **a constant entry of high multiplicity exhausts `expVecs`' fuel (v3.10, R-1)** | `integrateE_completeOn` (over the builder with ADR 0055 amendment F; f140 and d140 are guards), `freeE_complete` (lgF its guard), `exists_decPt` |
| **a representative that does not check (v3.10, R-3)** | `integrateE_completeOn` (a lawful representative assumed), `exists_lawfulRep` (one exists) |
| **a pin over arguments the call never passes (v3.10, R-6)** | `rdeDynK_ofQ` (at the call shape i·Db with i ≠ 0) |
| **S′'s second stage loses amendment S's certifications (v3.11, V-1)** | `integrateE_conservative` (C-S3b: over the same builder), `integrateE_completeOn` (over S′ in form (a); the conservativity guard v1a through integrateC and runP) |
| **an in-scope input the builder leaves uncertified although S2b answers it (v3.11, V-3; known debt 33)** | `freeE_complete` (S2b's per-entry check certifies it; v3i a guard), `integrateE_completeOn` |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "v3.11 The lead's decisions on the v3.3 re-review" --draft notes/decisions/0051-draft/v3.4/Draft.lean --root ~/scratch/wt-adr55amSp
ok   row a forged stage `ok` (wrong `v₀`, logs, root sums): rischK₀E_sound, checkOkEK, rischK₀E_total
ok   row a forged RDE `sol`: rischK₀E_sound, rdeCheckK, stepExpK
ok   row a wrong RDE or stage `no`: RunParamsE.dyn_sound
ok   row a log step above an exp step: the log components fail (H-1): RunParamsE.dyn_total, liDyn, dyn_agree
ok   row the component errs where today's run is `undecided` (B1 over `K₀`): RunParamsE.dyn_total
ok   row a residue that is a parameter (`z − c₁`): noPosIntRootK_iff, RunParamsE.dyn_total
ok   row the reader reads a non-rational, or misses a rational: spanToRat_lawful
ok   row a forged weak-normality witness `r₀`: NoPosIntRootEvK.sound
ok   row the re-typed bodies change today's `ℚ` answers: WeakNormEvXG.check_ofQ, rischK₀E_ofQ, liNonLogK_ofQ, rdeDynK_ofQ
ok   row an exp of a constant (`Db = 0`): rischK₀E_sound, RunParamsE.SoundE, realizationK_exists_exp
ok   row the run `unknown` on a regular tower: rischK₀E_total
ok   row an `integral` answer's specialization undefined at real parameter values: hyp_real
ok   row a `notElementary` on `ranGen` at values not independent (`x·log 2` at `κ(c₀) = log 2`): hyp_real, integrateE_sound, Hyp
ok   row the builder refuses an in-scope valid input: integrateE_completeOn, TowerBuilderFQ
ok   row a witness certificate: integrateE_completeOn, ResultE, WitExt
ok   row a witness ledger with `log 1` (CE2 under the merged builder): expLog_eq_one, integrateE_sound, ZeroRebuild, integrateE_completeOn
ok   row a forged zero-log rebuild: integrateE_sound, integrateE_conservative_builder
ok   row `notFree` with an algebraic relation that kills the generic top (`eZ`): relCert_sound, kummer_elem_iff, integrateE_sound
ok   row **the tower mentions the related symbol (`eC`, N-1)**: towerFreeOfVar, kummer_elem_iff, integrateE_sound
ok   row **a composite radical or a second radical relation (`e14`, `e6`, N-2)**: integrateE_sound, integrateE_completeOn, S2bInR
ok   row **an input with a radical relation in the scope (`eD`, N-3)**: S2bInR, integrateE_completeOn
ok   row **a conditional answer's hypothesis is unsatisfiable (`e6`, N-2b)**: hyp_nonvacuous
ok   row a forged relation or split: relCert_sound, kummer_elem_iff, integrateE_sound
ok   row an absolute log entry in a relation (N-5): relCert_sound
ok   row `κ'` reads another branch than `e₀.eval` (N-4): integrateE_sound, ResultE.Hyp, LedgerInAψ
ok   row an input defined formally but nowhere in `cS r`: integrateE_completeOn
ok   row a kind change at `ℚ` (rule 14): rischK₀E_ofQ
ok   row a kind change on log towers: rischK₀E_log, integrateE_conservative, integrateE_conservative_builder
ok   row no realization exists: realizationK_exists_exp, hyp_nonvacuous
ok   row **a proposer's point certifies a dependent ledger (v3.8; v3.10: per entry; v3.11: guard lgDep, gF answered under S′)**: outSpanAt_sound, indep_of_prefixes, ledgerFreeAt_sound, freeE_sound
ok   row **the point search does not terminate (v3.8; v3.10: a dependent prefix, R-2)**: exists_decPt, exists_decPt_lawful
ok   row **a free ledger is not certified free (`gA`, `gB`, `gC`; v3.8)**: freeE_complete, exists_decPt
ok   row **a dependent ledger whose relation the builder misses (`gD`, `gD2`, `gD3`; v3.9: ADR 0055 amendment S)**: integrateE_completeOn, exists_decPt
ok   row **the builder's point search runs out of fuel (`gE`, `gF`; v3.9, v3.10; v3.11: closed by ADR 0055 amendment S′)**: exists_decPt, integrateE_completeOn
ok   row **a constant entry of high multiplicity exhausts `expVecs`' fuel (v3.10, R-1)**: integrateE_completeOn, freeE_complete, exists_decPt
ok   row **a representative that does not check (v3.10, R-3)**: integrateE_completeOn, exists_lawfulRep
ok   row **a pin over arguments the call never passes (v3.10, R-6)**: rdeDynK_ofQ
ok   row **S′'s second stage loses amendment S's certifications (v3.11, V-1)**: integrateE_conservative, integrateE_completeOn
ok   row **an in-scope input the builder leaves uncertified although S2b answers it (v3.11, V-3; known debt 33)**: freeE_complete, integrateE_completeOn
failure-site check passed (39 rows, draft notes/decisions/0051-draft/v3.4/Draft.lean)
(exit 0)
```

`--root` is the S′ worktree: `exists_decPt` is declared there (`Risch/TB/PointExists.lean`), not in the
draft. Control: without `--root` (this branch's `Risch/`, which has no S′), five rows fail with
"undeclared: exists_decPt", exit 1.

**8. Mutation table (v3.4).** M41–M43 are removed from the spec (item 6). M40's row is now caught by
`lgDep` alone (V-2).

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/v3.4/mutants.json --strict-listings --root <adr55-amendSp worktree>
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (146.3 s, peak 5523 MB)
M1 spanToRat accepts without comparing vectors: 3 #guard failures, 0 other errors -> caught
M2 spanToRat reads at any coordinate: 1 #guard failures, 0 other errors -> caught
M3 noPosIntRootK: all-zero coordinates accepted: 2 #guard failures, 0 other errors -> caught
M4 noPosIntRootK: some n instead of every n: 5 #guard failures, 0 other errors -> caught
M5 noPosIntRootK: tests n = 0.. instead of 1..: 2 #guard failures, 0 other errors -> caught
M6 noPosIntRootK: every coordinate nonzero instead of some: 1 #guard failures, 0 other errors -> caught
M7 checkOkEK: root sums unchecked: 1 #guard failures, 0 other errors -> caught
M9 stepExpK: sol unchecked: 5 #guard failures, 0 other errors -> caught
M10 stepExpK: err ignored: 1 #guard failures, 0 other errors -> caught
M11 stepExpK: an RDE no ignored: 17 #guard failures, 0 other errors -> caught
M12 stepExpK: stage no read as an error: 1 #guard failures, 0 other errors -> caught
M13 remEK: v₀ not subtracted: 1 #guard failures, 0 other errors -> caught
M14 rdeCheckK drops Dy: 3 #guard failures, 0 other errors -> caught
M15 stepExpK: wrong power of t: 9 #guard failures, 0 other errors -> caught
M16 remEK: logs not subtracted: 3 #guard failures, 0 other errors -> caught
M17 runXE: an exp step runs as notYetImplemented: 31 #guard failures, 0 other errors -> caught
M18 runXE: a log step skips the stage: 16 #guard failures, 0 other errors -> caught
M19 integrateE: hasW ignored (no descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: (v3, re-review: listed against C-S1, not C-S2) a rerouted witness certificate becomes ranGen, whose integral hypothesis CertInA in L itself is false (multi-piece splits are unrealizable in L, ADR 0055 v2 H3), while hyp_real claims it at real values; C-S2's sound and total survive it. No draft input reaches ranGenW yet (every witness certificate probed carries log 1): the guard waits for S2b-W's zero-log rebuild)
M20 integrateE: hasW ignored (descent): 0 #guard failures, 0 other errors -> survives (required by hyp_real: as M19, ranAbsW's case (hyp_real claims ranAbs's hypothesis at real values))
M21 integrateE: freeE negated (v3.1: was ledgerFreeB): 51 #guard failures, 0 other errors -> caught
M22 integrateE: ADR 0044's producer skipped: 3 #guard failures, 0 other errors -> caught
M23 integrateE: kummer flag ignored: 2 #guard failures, 0 other errors -> caught
M24 integrateE: relation unchecked: 3 #guard failures, 0 other errors -> caught
M25 irrCheck: p-th powers accepted: 4 #guard failures, 0 other errors -> caught
M26 integrateE: split unchecked: 5 #guard failures, 0 other errors -> caught
M27 SplitCert.check: parts not checked free of σ_j: 1 #guard failures, 0 other errors -> caught
M28 isPowQ: negative numerators with p even: 1 #guard failures, 0 other errors -> caught
M29 natRootExact: v ≤ a counts as exact: 13 #guard failures, 0 other errors -> caught
M30 RelCert.beta: exponents dropped: 1 #guard failures, 0 other errors -> caught
M31 zeroLogs: b = 2 instead of 1: 2 #guard failures, 0 other errors -> caught
M32 ofQ: RDE no read as err: 1 #guard failures, 0 other errors -> caught
M33 ofQ: LI with questions read as an answer: 0 #guard failures, 0 other errors -> survives (required by RunParamsE.ofQ_sound: SoundE.LI_no: today's li answers a conditional `no` with cited questions (P11b decision 7), true only when no question is cited; no ℚ example in the tests cites one (risch_ne_unknown: B1 decides them), so the conjunct is reachable only through LI_no's proof)
M34 RelCert.check: identity side drops the coefficients: 2 #guard failures, 0 other errors -> caught
M35 ofQ: exp stage of a constant b instead of Db: 2 #guard failures, 0 other errors -> caught
X1 RelCert.check: p not required prime: 1 #guard failures, 0 other errors -> caught
X2 RelCert.check: absolute log entries allowed: 1 #guard failures, 0 other errors -> caught
X3 RelCert.check: ns length unchecked: 1 #guard failures, 0 other errors -> caught
X4 RelCert.check: beta's freeness of sigma_j unchecked: 1 #guard failures, 0 other errors -> caught
X5 SplitCert.check: g's denominators unchecked: 1 #guard failures, 0 other errors -> caught
X6 SplitCert.check: g's coefficient denominators unchecked: 4 #guard failures, 0 other errors -> caught
X7 SplitCert.check: number of parts unchecked: 1 #guard failures, 0 other errors -> caught
X8 irrCheck: zero value accepted: 1 #guard failures, 0 other errors -> caught
X9 integrateE: irreducibility unchecked: 2 #guard failures, 0 other errors -> caught
M36 integrateE: tower freeness of sigma_j unchecked (N-1): 3 #guard failures, 0 other errors -> caught
M37 integrateE: remaining ledger's freeness unchecked (N-2): 4 #guard failures, 0 other errors -> caught
M38 towerFreeOfVar: exp steps unchecked: 4 #guard failures, 0 other errors -> caught
M39 freeE: the proposer's points ignored (v3.1): 1 #guard failures, 0 other errors -> caught
M40 ledgerFreeAt: points accepted without outSpanAt (v3.1; v3.3 per entry): 4 #guard failures, 0 other errors -> caught
summary: 45 caught, 0 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Stop for the lead's short confirmation** of C-S2 offered with S′ (the lead: "Then ADR 0051 v3.4
offering C-S2 with S′, for a short confirmation"). Also for sign-off: amendment S′'s trust-base
change (ADR 0055: the pins, the new statement `exists_decPt` and the six perturbations). It lands on
`main` with S2b-P's proof of C-S9c.

### Sign-off (2026-12-01)

**The lead's sign-off, verbatim:**

> Signed off: ADR 0051 v3.4 (C-S2 offered over the builder with
> amendments F and S′, C-S9c its named dependency; the notFree half its
> own later ADR), and ADR 0055 amendment S′'s trust-base changes (form
> (a); the statement check with 68 perturbations including the
> first-stage drop; exists_decPt pinned; Test/Adr55Point.lean). S′
> merges only together with S2b-P's proof of C-S9c. Merge ADR 0051
> docs-only under the lock. Then build S2b in stage order (S2b-F,
> S2b-A, S2b-E, S2b-M, S2b-R, S2b-W, S2b-C, S2b-P with S′, S2b-S), each
> stage gated with its trigger and a checkpoint, stopping for trust-base
> sign-off before each gate.

### Build: S2b-F checkpoint (2026-12-01)

At the checkpoint (1,298 lines: Part B's definitions; B-S2, B-S3, B-S4, B-S4′ proved) the rest of the
stage was re-estimated at 770–1,850 (projection 2,070–3,150, against the trigger 2,700). B-S5 is
proved semantically, not by simulation: `risch_ne_unknown` holds on every `ℚ` tower, and both runs
are sound and total.

**The lead's decision, verbatim:**

> Continue S2b-F; trigger raised to 3,200 lines as this stage's single
> raise (stop and reassess if crossed). Move B-S5d and B-S5e's proofs to
> S2b-E with their bodies (liNonLogK, rdeDynK); record the change in
> the v3.5 table. Remaining: ofQ_agree, B-S5a ofQ_sound, B-S5b
> ofQ_total, B-S5 rischK₀E_ofQ (via both runs' soundness and totality
> with risch_ne_unknown), imports, tests and the measured ℚ comparison;
> then stop for trust-base sign-off (S2b-S's Part B pins and Part B's
> definitions) before the gate.

### Build: S2b-F complete, stopped for trust-base sign-off (2026-12-01)

Branch `s2b-f` (worktree `~/scratch/wt-s2bf`), from main `bd33df0c` with main merged. **2,549 lines**
(`git diff --stat` from the merge base: 13 files), against the trigger 3,200 (the stage's single raise).

**Proved** (no `sorry` in `Risch/S2b`; each headline depends on `propext`, `Classical.choice`, `Quot.sound`):

| statement | module | how |
|---|---|---|
| B-S2 `rischK₀E_sound` | `Sound.lean` | ADR 0039's model argument with the exp case: `exp_step_no` over `K₀` (`not_isLogDerivRadical_embK`, `checkOkEK_elem`, `stepExpK_no_model`, through the generic `expPoly_no`, `expPoly_a0_of_eq_deriv`), `runXE_no_model` |
| B-S3 `rischK₀E_total` | `Total.lean` | `runXE_int_or_no_aux` with the exp case (`stepExpR_int_check` over `K₀`: `checkOkEK_eq`, `stepExpK_int`, `stepExpK_cases`, `stepExpK_int_check`) |
| B-S4 `runXE_log`, B-S4′ | `Log.lean` | induction on log towers |
| `ofQ_agree` | `OfQSound.lean` | today's `li` on log towers is `limitedIntegrateX` with no question (`drvs`'s definition) |
| B-S5a `RunParamsE.ofQ_sound` | `OfQSound.lean` | today's specs (`logStage_no`, `drvs_li_spec`, `expLogStage_no`, `rdeFromParam_spec`, `combFam_correct`) on every regular tower, transferred to every realization (`transfer_negativeK`, `LI_no_transfer`, new `rde_no_transfer`) |
| B-S5b `RunParamsE.ofQ_total` | `OfQSound.lean` | `logStage_ne_err_any`, `expLogStage_ne_err_any` (`checkOkEK_ofQ`), `drvs_li_total` with ADR 0036's `S1.drvs_li_nil`, and `S1.rdeFromParam_qlog` at the ℚ-log coefficient `i·Db` |
| B-S5 `rischK₀E_ofQ` | `OfQSound.lean` | semantic: same check on irregular towers; on regular ones both runs are total (B-S3 with B-S5b; `risch_ne_unknown`) and sound (B-S2 with B-S5a; `risch_sound`) in an existing realization |
| B-S5c, B-S9 | `Ops.lean`, `Run.lean` | as drafted (`rfl`; `exists_realizationK`) |

Two statements were put in the signed text exactly, for the pins: `runXE_log` (the induction moved to
`runXE_log_aux`) and `RunParamsE.ofQ_sound` (`SoundE.{0}`, as signed; the proof works at any universe).
B-S5d/e moved to S2b-E (the lead).

**Checks.**
- `lake build Risch`: 5,382 jobs, rc 0; `check_imports.py`: passed (1,378 files).
- `Test/S2bF.lean` (Part B's draft tests, `TestsB` and `TestsC` moved): 55 guards, rc 0, 64.6 s, peak
  4.7 GB. Negative control (scratch `~/scratch/adr51/s2bf/NegCD.lean`): 5 false guards, each "did not
  evaluate", no other error.
- **The measured `ℚ` comparison (trigger 3)**: `kindK (rischK₀E ofQ checkQ T f)` against
  `kindQ (risch T f)`, interpreted, one process per entry (300 s, 16 GB, 4 at a time; scratch
  `~/scratch/adr51/s2bf/cmp/`): `corpus/rational.json` 50/50 the same; `corpus/explog.json` 171 the
  same, 0 different, 2 inconclusive (timeouts: `S-hexp-logx2`, `S-issue23948`; today's compiled runner
  took 213 s and timed out at 600 s on them). No answer changed.

**For trust-base sign-off (the lead: "S2b-S's Part B pins and Part B's definitions"):**
- Part B's definitions, moved verbatim from the signed draft: `Risch/S2b/Run.lean` (B-D1–B-D7, the
  obligations `SoundE`/`TotalE`, `AgreeOnLog`), `OfQ.lean` (B-D9), `Ops.lean` (B-D10 without
  `ExpOps.span`, which needs Part A and comes with S2b-A).
- `Test/S2bStatements.lean`: 10 theorems in the signed draft's text (`type_of%` `rfl`,
  `#same_binders`), 13 definitions (`rfl`; `pin_def` for `runXE`), 7 inductives and structures
  (`#same_inductive`). `scripts/test_s2b_statements.py`: "S2bStatements negative control passed (2
  positive, 22 negative controls)", rc 0. Wired into `scripts/fullsuite.sh` and `ci.yml`.
- `notes/lemma-map.md`: row RISCH-0051-1 names the ten statements (`check_lemma_map.py --text-only`
  passed: 344 proved rows). Without it, pre-flight failed on the new statement file; the first run of
  `test_gate_merge.sh` and `test_preflight.sh` (11 and 4 cases) failed for that reason.
- After the `ci.yml` change: `test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`,
  `test_preflight.sh` all "all cases ok" (rc 0); `preflight.sh` passed.

**The lead's sign-off (2026-12-01), verbatim:**

> Signed off: Part B's definitions in Risch/S2b/{Run,OfQ,Ops}.lean
> (moved verbatim from the signed draft); Test/S2bStatements.lean's
> Part B pins and scripts/test_s2b_statements.py (22 perturbations
> rejected, 2 honest accepted); the fullsuite.sh/ci.yml lines and
> lemma-map row RISCH-0051-1. Gate s2b-f, then start S2b-A under its
> trigger and checkpoint.

### Build: S2b-A stopped at its trigger (2026-12-01)

Branch `s2b-a` (from `s2b-f`), `815f4592`. Part A is in `Risch/S2b/Int.lean`, with no `sorry`: A-S1
`spanToRat_lawful`, A-S3 `noPosIntRootK_iff`, A-S3b `noPosIntRootK_ofQ` proved (with Lemma II and A-S4
as drafted); `ExpOps.span` (B-D10, deferred from S2b-F) added to `Ops.lean`. **The running total, 452
lines (`git diff --stat` from `s2b-f`), crosses the trigger 380.** About 225 of them are the draft's
Part A text moved verbatim (definitions, Lemma II's proofs, A-S4); the new proofs are A-S1 about 95
(`frame_pair`, `frame_pair_inj`, `frame_one_ne`), A-S3 about 125 (`natRoot_le_cauchyBound`,
`coeffFam_eq`, `coordPolys_toPoly`), A-S3b 5, `ExpOps.span` 7. The checkpoint (170) was passed when
the draft's text was moved in, without the re-estimate it calls for (a slip). Remaining: Part A's tests
(the draft's `TestsA`, ~80 lines), Part A's pins in `Test/S2bStatements.lean` and perturbations
(~140), a lemma-map row: projected total ~670–720.

**The lead's decision (2026-12-01), verbatim:**

> Counting rule for all S2b stages: text moved verbatim from the signed
> draft does not count toward a stage's trigger or checkpoint; record
> each stage's moved-text line count separately at its start, so the
> checkpoint and trigger measure new lines only. Re-state every
> remaining stage's trigger on that basis in the v3.5 table. S2b-A:
> trigger 500 new lines; continue to Part A's draft tests, its pins with
> perturbations, and the lemma-map row; stop for trust-base sign-off
> before its gate.

### v3.5 restated: triggers and checkpoints in new lines (the lead's counting rule, 2026-12-01)

This table supersedes v3.5's trigger and checkpoint columns. Each stage's estimate is kept, and the
estimated moved draft text (from `notes/decisions/0051-draft/v3.4/`, by section) is taken off both its
checkpoint (the lower end) and its trigger. The exact moved-text count is recorded at each stage's
start; if it differs from the estimate here, the stage's record states both.

| stage | moved draft text (estimate; sections) | checkpoint, new lines | trigger, new lines |
|---|---|---|---|
| S2b-F (done) | ~465 (Part B: `ExpStep`, `Tower`, `Real`, B-D9, `Ops`) | — | — (single raise to 3,200 counted raw; merged `c6940f03`) |
| **S2b-A** | **225** (Part A, measured: `Int.lean` as moved) | — (passed) | **500** (the lead) |
| S2b-E | ~130 (section `Dyn`, B-S5d/e's statements, section `K1`) | 2,170 | 5,920 (K1 alone 1,750); **split 2026-12-01 into E1 and E2 (below)** |
| ~~S2b-E1 (4,000 / 7,100)~~ | narrowed 2026-12-01 (below) | — | — |
| **S2b-E1** (narrowed, the lead 2026-12-01): `liNonLogOrcK` with `paramPrimXK`, the B1 system's proofs | ~25 (B-S5d's statement; 5 used) | **2,700** | **3,550** (estimate 2,700–3,550, which includes the 1,499 built) |
| **(dependency) the root-finder ADR** (`RootSystem`; `FQ k` by specialization, Hensel lifting and reconstruction; outside S2b) | — | its own | its own (scoped: 2,250–4,400) |
| **S2b-E1b** (after the root-finder ADR): B1 over `K₀`'s bodies, the producer's roots, `rdeDynK` with B-S5e, `liNonLogK` with B-S5d, K1 over `K₀` | ~110 (section `Dyn`, section `K1`) | set at its start (provisional 3,250–5,600) | set at its start |
| **S2b-E2** (B-S6, B-S7) | — | estimate and trigger made when E1b lands | — |
| S2b-M | 0 | 400 | 1,000 |
| S2b-R | ~140 (section `Rel`, `relCert_sound`, `kummer_elem_iff`) | 760 | 1,860 |
| S2b-W | ~40 (`zeroLogs`, `ZeroRebuild`, `zrDyn`, `WitExt`) | 1,260 | 3,160 |
| S2b-C | ~725 (the `Risch.TB` block, C-D17, C-D1–C-D3, `Meaning`, C-S1–C-S8) | 975 | 3,025 |
| ~~S2b-P (with S′) (1,380 / 3,550)~~ | split 2026-12-07 into P1 and P2 (below); C-S2 moved here from S2b-C (2026-12-03) | — | — |
| **S2b-P1** (the lead 2026-12-07): merge amendment S′, C-S9c `exists_decPt`, `ptDyn`, C-S9d `freeE_complete` | 0 (S′'s ~265 lines built on `adr55-amendSp`, counted as moved) | 1,620–3,780; checkpoint ~1,200 (after P3, P4) | **4,000** |
| **S2b-P2** (the lead 2026-12-07): the witness-certificate lemma (on `S2bInR` no certificate has a witness generator), the free-ledger lemma, the placeholder bodies of `relDyn` and `zrDyn`, C-S2 | — | 1,360–3,280; checkpoint ~1,000 (after the witness lemma) | **3,300** |
| S2b-S | ~520 (the draft's `TestsD` and `NegCD`) | 130 | 780 |

### Build: S2b-A complete, stopped for trust-base sign-off (2026-12-01)

Branch `s2b-a`, `213bb05a`. **Moved draft text: 305 lines** (Part A, 226: 221 still verbatim, 5 replaced
by the proved goals' bodies and docstrings; the draft's `TestsA`, 79). **New lines: 474** (779 in all,
`git diff --stat` of `Risch`, `Test`, `scripts` from the merge base), against the trigger 500.

**Proved** (no `sorry` in `Risch/S2b`; each depends on `propext`, `Classical.choice`, `Quot.sound`):
- **A-S1 `spanToRat_lawful`**: the frame of `[1, c]` is linear and injective on `a + b·c`
  (`frame_pair`, `frame_pair_inj`), and `frame [1, c] 1` is nonzero somewhere (`frame_one_ne`);
- **A-S3 `noPosIntRootK_iff`**: the executable coordinate polynomials are Lemma II's
  (`coeffFam_eq`, `coordPolys_toPoly`), and past the search a natural root of the found `g₀ ≠ 0` is at
  most its Cauchy bound (`natRoot_le_cauchyBound`, from `natRoot_lt_sumBound`);
- **A-S3b `noPosIntRootK_ofQ`**: both tests decide the same condition (A-S3, `noPosIntRootX_iff`).
`ExpOps.span` (B-D10, deferred from S2b-F) is in `Ops.lean`.

**Checks.** `lake build Risch` 5,383 jobs rc 0; `check_imports.py` passed (1,379 files);
`preflight.sh` passed. `Test/S2bA.lean`: 29 guards, rc 0, 2.6 s, peak 4.5 GB; negative control 3 false
guards, each "did not evaluate" (scratch `~/scratch/adr51/s2ba/NegCD.lean`).

**For trust-base sign-off:** Part A's definitions in `Risch/S2b/Int.lean` (moved verbatim) and
`ExpOps.span`; Part A's pins in `Test/S2bStatements.lean` (8 theorems in the signed text, 9 definitions
by `rfl`, `NoPosIntRootEvK` by `#same_inductive`, and `ExpOps.span`); 8 new perturbations in
`scripts/test_s2b_statements.py` ("S2bStatements negative control passed (2 positive, 30 negative
controls)", rc 0); lemma-map row RISCH-0051-2.

**The lead's sign-off (2026-12-01), verbatim:**

> Signed off: Part A's definitions in Risch/S2b/Int.lean (moved
> verbatim) and ExpOps.span; Part A's pins in Test/S2bStatements.lean
> (8 theorems, 9 definitions, the witness structure, ExpOps.span); the
> 8 new perturbations in scripts/test_s2b_statements.py (30 in all);
> lemma-map row RISCH-0051-2. Gate s2b-a, then start S2b-E (record its
> moved-text count at the start; trigger 5,920 new lines, checkpoint as
> in the v3.5 table).

### Build: S2b-E started (2026-12-01)

Branch `s2b-e` (worktree `~/scratch/wt-s2be`), from `s2b-a`. **Moved draft text, measured at the start:
134 lines** (section `Dyn`, 65: B-D8a–d, `RunParamsE.dyn`, `dyn_agree`, B-S6, B-S7; B-S5d/e's
statements, 24; section `K1` (M-2), 45). The estimate in the restated v3.5 table was ~130. Checkpoint
2,170 new lines, trigger 5,920 (K1 alone 1,750), as restated. The re-typed bodies follow v3.10 item 6
(R-5); `liFromParam`'s and `rdeFromParam`'s re-typed text comes to the lead for sign-off, and any other
edit to signed-off text stops the stage (trigger 4).

**Stopped before code (trigger 4's territory): the in-place re-type reaches signed-off text.**
Re-typing `drvs`, `paramExpX`, `paramExpX0`, `expND`, `sdStage`, `bdStage`, `ordNum`, `logDeriv3`,
`limIntExpX`, `liFromParam`, `rdeFromParam`, `rdeExp`, `derivExp`, `weakNormEvForG`, `weakNormWitG`
(v3.10 item 6) changes their signatures: about 900 references in up to 29 files, among them two signed-off
statement checks stated over these bodies, `Test/P11bStatements.lean` (ADR 0005's P11b statements, e.g.
`(drvs orc T).param f M g`) and `Test/Adr7Statements.lean` (`rdeExp T' b0 (orc T') …`); `liFromParam`
and `rdeFromParam` are P11b provenance bodies (CLAUDE.md's sign-off list). Options for the lead:
(a) generic bodies (`drvsK` … over `TowerK K₀` with `ExpOps`), today's names kept as their `ℚ`
specializations (`drvs orc T := drvsK (ExpOps.ofQ _) orc T`), so every signed-off statement keeps its
text and the existing `rfl` pins hold definitionally; proofs that unfold today's names by equation lemmas
may need repair (the cost to measure first, in a scratch spike); (b) parallel `K₀` copies with proved
`ℚ` pins, no signed-off text touched (duplicated code: known debt 30's pattern).

**The lead's decision (2026-12-01), verbatim:**

> Decision: option (a): generic bodies (drvsK and the rest over TowerK
> K₀ with ExpOps), today's names kept as their ℚ specializations
> (e.g. drvs orc T := drvsK (ExpOps.ofQ _) orc T), so every signed-off
> statement keeps its text. First a scratch spike on liFromParam and
> rdeFromParam: confirm Test/P11bStatements.lean and
> Test/Adr7Statements.lean still compile unchanged and their rfl pins
> hold, and count the proofs needing repair (equation-lemma unfolding).
> Report before touching the library; if the repairs look widespread,
> stop so we can reconsider. The re-typed liFromParam and rdeFromParam
> come for sign-off as provenance bodies either way.

**The spike (2026-12-01, scratch worktree `~/scratch/wt-spike-e`, detached at `s2b-e`; not committed).**
`liFromParamK` and `rdeFromParamK` over any field `K` (`[CharZero K]`, the rational reader `rd` a
parameter, since `ExpOps` lives above `P11b`), with today's `liFromParam ans := liFromParamK
ToRat.toRat? ans` and `rdeFromParam P f g := rdeFromParamK ToRat.toRat? P f g`; `RdeOutX T` became an
abbreviation of a generic `RdeOutG (Lvl n) (PLDQ T)` (same four constructors). Results:
- `lake build Risch`: 5,383 jobs, rc 0, after **9 proof repairs in 7 files, each one token**: 8 sites
  that `unfold liFromParam`/`rdeFromParam` now also unfold the generic name, and 1 `RdeOutX.sol.injEq`
  became `RdeOutG.sol.injEq`. Diff: 9 files, 35 insertions, 22 deletions.
- **Unchanged and compiling (rc 0, 0 errors):** `Test/P11bStatements.lean`, `Test/Adr7Statements.lean`,
  and the other test files that use these names (`P11bDegenerate`, `P11bMixed`, `S2bStatements`,
  `SpdeFuel`, `SpecTowerC`, `SpecTowerRdeExp`, `SpecTowerSteps`).
- `scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive, 52 negative
  controls, each failing at its intended lines; location check self-test)", rc 0.

**S2b-A merged** through the gate (`ee396fcf`, merge `e0fd7b15`, record
`notes/ci-runs/e0fd7b1528c63ce704f45cddc2298562c22d8a1a.md`, 2026-12-01).

**The lead's decision and sign-off (2026-12-01), verbatim:**

> Approved: apply option (a)'s pattern in the library on s2b-e, family
> by family (liFromParam/rdeFromParam first, then drvs and the rest of
> the 15), checking after each that the signed statement checks compile
> unchanged and their negative controls pass; stop if a family's
> repairs turn out widespread (beyond unfold sites and constructor-lemma
> names). Signed off now: the re-typed liFromParam and rdeFromParam
> (provenance bodies, as their ℚ specializations of liFromParamK /
> rdeFromParamK) and RdeOutX as an abbreviation for RdeOutG. Record
> both in the ADR. Continue S2b-E under its trigger and checkpoint.

**Signed-off provenance bodies (the re-typed text):**

```lean
def liFromParam {n : ℕ} {Q : Type} (ans : Option (ParamRdeAns (Lvl n) 2 × List Q)) :
    Option (LIAnswer (Lvl n) × List Q) :=
  liFromParamK ToRat.toRat? ans

def rdeFromParam {T : Tower n} (P : BelowP T) (f g : Lvl n) : RdeOutX T :=
  rdeFromParamK ToRat.toRat? P f g

abbrev RdeOutX {n : ℕ} (T : Tower n) := RdeOutG (Lvl n) (PLDQ T)
```

`liFromParamK` and `rdeFromParamK` are today's bodies over any field `K` (`[Field K] [DecidableEq K]
[CharZero K]`), with `Rat.castHom K` and the reader `rd` for `Rat.castHom (Lvl n)` and `ToRat.toRat?`.

### Family 2 spike (2026-12-01): stopped, repairs leave the approved kinds

The lead approved a scratch spike of family 2 (`~/scratch/wt-spike-e`, detached at `s2b-e`, uncommitted).
**Done:** generic `TowerK.prefix`/`lastStep`/`stepAt`, `PLDQK`, `askAtK`, `PLDQK.lift` (`PLDQ` an
abbreviation; the `inst` field's text and docstring unchanged); `ElemOracleFamK` (`ElemOracleFam` an
abbreviation); generic `ofLK`/`toLK`/`stripLK`/`strip0K`/`logDerivOK` (with instance families
`∀ n, ToRat (LvlK K₀ n)`, `∀ n, FastResultant (LvlK K₀ n)`); generic base level (`boundBaseParamK`, its
integer test through the reader, `baseParamXK`, `baseParamWK`); `BelowPK`, `ExpNDK`, `ExpBDK`, `DrvK` and the
bodies `expNDK`, `sdStageK`, `expBDK`, `bdStageK`, `paramExpX0K`, `paramExpXK`, `logDeriv3K`, `ldAlpha0K`,
`drvsK` (with the log-tower test and the log-tower `LI` as parameters, so `drvs` stays today's body),
`limIntExpXK`; today's names their `ℚ` specializations or abbreviations. `Risch/P11b/Exec.lean` builds.
**Repairs so far** (`~/scratch/adr51/spikeE/fam2-repairs.txt`): about 80 unfold/simp-list sites (the
approved kind); 4 lemmas in `Question.lean` proved for `TowerK` with the `Tower` versions as corollaries;
about 20 proof-local `have`s restated with the generic names (`stripLK`, `strip0K`, `toLK`, `logDerivOK`);
`ExpND.nb`/`n0`/`alphaSD` and `ExpBD.alphaDB` not re-declared (20 explicit uses renamed; the signed
statements use dot notation); one companion lemma `askAtK_holds`.
**Why stopped (the lead's stop condition):** the generic types leak into proofs. A question produced by a
generic body has type `PLDQK …`, so `q.Holds` finds no `PLDQK.Holds`, and lemmas about `PLDQ.lift`/`askAt`
(`lift_holds`, `askAt_holds`, `good_lift`, …) no longer match `PLDQK.lift`/`askAtK`
(`Risch/P11b/Spec/ExpLevel.lean`, 5 errors; 126 files use the question lemmas, and the modules behind
`ExpLevel` are not yet built). The fix is a generic `PLDQK.Holds` (with `PLDQ.Holds`, signed text, made
its specialization or kept beside it) and companion lemmas for the question API, beyond unfold sites and
constructor-lemma names. The library does not build yet, so the signed checks were not compiled.

**The lead's decision (2026-12-01), verbatim:**

> Decision: option (c). Keep the generic types (PLDQ, ElemOracleFam,
> BelowP, Drv, ExpND, ExpBD as abbreviations of generic ones;
> baseParamW generic), but write the generic bodies (drvsK and the rest)
> alongside today's rather than as their specializations, leaving
> today's bodies untouched; prove the ℚ pins (drvsK … = drvs, etc.) by
> induction. Finish the spike in this form and report: the repair count
> and kind; P11bStatements, Adr7Statements and S2bStatements compiling
> unchanged; the P11b, ADR 0007 and S2b negative controls passing.
> Then PLDQ's and ElemOracleFam's new form come for my sign-off before
> the library. Record the ~250 duplicated lines in known debt.

### Family 2 spike in option (c) form (2026-12-01): the result

`~/scratch/wt-spike-e` (detached at `s2b-e`, uncommitted). Today's bodies untouched (the earlier spike's
27 repaired files restored); generic bodies alongside; types generic; `ℚ` pins proved
(`~/scratch/adr51/spikeE/PinsV.lean`, 141 lines).

**One deviation from the decision's literal form, found by the spike.** With `BelowP T' := BelowPK T'`
and `Drv T := DrvK T` (abbreviations of differently named generic types), the generic name leaks into
proofs: `coreG` infers its question type through `BelowP`, so questions come out as `PLDQK T'` and
`q.Holds`, `lift_holds` no longer apply (`Risch/P11b/Spec/ExpLevel.lean`, 3 errors, with today's bodies
untouched; that form is kept in `~/scratch/adr51/spikeE/formc_literal/`). **Instead `PLDQ`, `BelowP` and
`Drv` are made generic under their own names** (`K₀` implicit, inferred from the tower), so at `ℚ` the
same constant appears and nothing new surfaces. `ExpND`, `ExpBD` (no tower to infer `K₀` from) are
abbreviations `ExpNDK ℚ n m`, `ExpBDK ℚ n m`; `ElemOracleFam := ElemOracleFamK ℚ`; the generic lift is
`PLDQ.liftK` and the generic question builder `askAtK` (today's `PLDQ.lift` and `askAt` keep their text).
`Tower.prefix`/`lastStep`/`stepAt` are abbreviations of `TowerK`'s (`PLDQ`'s `hb` field needs it).

**Repairs: 5, all of the approved kind.** In `Risch/Run/Question.lean`, four lemmas about
`prefix`/`stepAt` are proved for `TowerK`, with the `Tower` versions as one-line corollaries (their
statements unchanged); in `Test/LvlKBridge.lean`, `TowerK.prefix` added to two `simp` lists. No other
library or test file changes.

**`PLDQ`'s signed `inst` field keeps its meaning.** The field's text is the same with `Lvl j` read as
`LvlK K₀ j` (`Lvl j` is `LvlK ℚ j` by definition), docstring unchanged; at `K₀ = ℚ` `PLDQ T` is the
same structure as before field by field.

**Checks** (the spike, against `s2b-e`): `lake build Risch` 5,383 jobs rc 0. Unchanged and compiling (rc 0,
0 errors): `Test/P11bStatements.lean`, `Test/Adr7Statements.lean`, `Test/S2bStatements.lean`, and the 27
other tests that use the touched names (`Adr6Statements`, `ExitStatements`, `UnknownIff`,
`UnknownIffExample`, `LocalIffPositive*`, `P11b*`, `SpecTower*`, `Question`, `QLogControls`, …);
`Test/LvlKBridge.lean` rc 0 after its repair. Negative controls: `test_adr7_statements.py` (52, rc 0),
`test_s2b_statements.py` (30, rc 0), `check_lemma_map.py --text-only` (P11b's, passed). The pins depend
on `propext`, `Classical.choice`, `Quot.sound`; the non-recursive ones by `rfl` or case analysis on a
`match`'s discriminant, `logDerivOK_ofQ`, `logDeriv3K_ofQ`, `drvsK_ofQ` by induction on the tower.

**Duplicated code:** about 300 lines (the generic bodies and helpers beside today's: `Exec.lean` +313,
`Driver.lean` +54, `Question.lean` generic builders), recorded in `notes/known-debt.md`.

**The lead's sign-off (2026-12-01), verbatim:**

> Signed off: (1) PLDQ made generic in place (K₀ implicit, inferred
> from the tower; at ℚ field for field the signed structure, inst's text
> and docstring unchanged); (2) ElemOracleFam := ElemOracleFamK ℚ;
> (3) BelowP and Drv generic under their own names (the deviation, to
> stop the leak through coreG); (4) Tower.prefix/lastStep/stepAt as
> abbreviations of TowerK's. Before the library, also run P11b's own
> statement-check negative control if it has one. Then apply the
> spike to s2b-e, re-run the signed checks and negative controls in the
> library, record in the ADR, and continue S2b-E under its trigger and
> checkpoint.

**P11b's own negative control:** there is none. `Test/P11bStatements.lean` has no `scripts/test_*`
script; the only script that reads it is `check_lemma_map.py` (its signed-off statements), which passed
on the spike.

**Family 2 applied to `s2b-e` (2026-12-01).** The spike's patch (option (c) as signed off) applied, plus
`Risch/S2b/ExecPins.lean` (the ℚ pins, 147 lines; imported from `Risch.lean` after `Risch.S2b.Int`).
`lake build Risch`: 5,384 jobs, rc 0. `scripts/check_imports.py`: passed. Re-run in the library
(`famcheck.sh`, every test file that uses a touched name): 32 files compile, 0 errors, rc 0, among them
`Test/P11bStatements.lean`, `Test/Adr7Statements.lean`, `Test/S2bStatements.lean` unchanged; the one
test file changed is `Test/LvlKBridge.lean` (`TowerK.prefix` added to two `simp` lists, as in the spike).
Negative controls: `test_adr7_statements.py` passed (3 positive, 52 negative, each failing at its
intended lines), `test_s2b_statements.py` passed (2 positive, 30 negative), `check_lemma_map.py
--text-only` passed (345 proved rows, 1055 signed-off statements). **Stage count:** 610 new lines
(`git diff --shortstat` of `Risch`, `Test`, `scripts` from the merge base `ee396fcf`, families 1–2; no
moved draft text among them yet), against the checkpoint 2,170 and the trigger 5,920.

**B-D8c built (2026-12-01): `expLogStageK`** (`Risch/S2b/ExpStageK.lean`; the draft's signature and
docstring moved, 5 lines; body new). Today's `expLogStage` with `ℚ ↦ K₀`, written beside it, as ADR
0039's `logStageK` is beside `logStageBH`: the exp derivation `tp = η₀·t` needs `tp`-variants of ADR
0039's producers (`rootSumOfSTK`, `rootSumsBTK`, `rootSumFTK`, `logPartBTK`, `logPartFTK`; today's
`rootSumOfST`, `rootSumsBT`, `rootSumFT`, `logPartT`), written beside them; no signed-off body is
edited. Its `ok` is returned only when the run's check `checkOkEK` (B-D2) passes; the resultant is
`rtResultantM`. **The pin, proved:** `expLogStageK_ofQ : expLogStageK (Rat.castHom K)
(FactorProducer.ofQ K) η₀ f = (expLogStage η₀ (fun R => [R]) f).toC` (v3.10 item 6's "equality
through `.toC`"), with `rootSumOfSTK_ofQ`, `rootSumsBTK_ofQ`, `rootSumFTK_ofQ`, `logPartBTK_ofQ`,
`logPartFTK_ofQ`, `expLogTailK_ofQ`; axioms `propext`, `Classical.choice`, `Quot.sound`
(`#print axioms`). **Tests** (`Test/S2bE.lean`, 19 guards, 123 s, peak RSS 4.2 GB): over `K₀ = ℚ(c)`
on `t = eˣ`, honest `ok`s re-checked by `checkOkEK` (`c·eˣ`, `eˣ/(eˣ + c)`, the root sum
`eˣ/(e²ˣ − c)` over `ℚ(c)`, `eˣ + e⁻ˣ`, `f = 0`), the residue exit's `no` (`1/(eˣ + x)`);
adversarial producers: a reader that reads nothing (`err`, also on the polynomial `c·eˣ`: the log part
reads every resultant, as today's `readMonic`), explicit roots that are not roots (`2`, `c`: `err`),
a false factorization (replaced by `[rest]`: the honest answer), an honest explicit root (`1`:
accepted, a log); over `ℚ`, today's producer against today's stage. **Mutants** (the module mutated,
the pins dropped, the guards re-run): M1 (the tail skips `checkOkEK`) fails 2 guards (the forged
roots), M2 (no residue exit) fails 3 (the `no`s). **Stage count:** 1,000 new lines (1,005 inserted
from `ee396fcf`, 5 moved), against the checkpoint 2,170.

**For the lead (no stop; recorded at the next report): `rdeExp` and `derivExp` in v3.10 item 6's
list.** (Corrected below: an earlier version of this paragraph said the weak-normality pair needed no
re-typing because it is generic over the field. That was wrong: item 6 re-types it to `r₀ : Poly K₀`,
and over `K₀` today's reader misses roots; see the stop below.) `rdeExp` and `derivExp` feed only today's `rdeX`/`derivX` recursion (`Exp/Driver`); nothing
on `RunParamsE.dyn`'s path reaches them (`stageE` is `expLogStageK`, `rdeE` is `rdeDynK` through
`rdeFromParamK`/`drvsK`, `LI` is `liDyn`), and `derivExpK` would call `expLogStageK`, whose pin is
through `.toC`, not item 6's `rfl`. I defer them to the stage's end. Options there: write them (about
120 lines of generic code nothing calls, with their pins), or drop them from item 6's list as not on
the `K₀` path.

**`weakNormEvForGK` built (2026-12-01)** (`Risch/S2b/WeakNormK.lean`, 57 lines): today's
`weakNormEvForG` with `readMonic ↦ ops.readMonic`, its witness a `WeakNormEvXG K₀ K`; pins
`weakNormEvForGK_ofQ` (`rfl`, field for field, item 6's row) and `weakNormEvForGK_check_ofQ` (the
re-typed check of the re-typed witness is today's, through B-S5c); axioms `propext`,
`Classical.choice`, `Quot.sound`. `lake build Risch` 5,386 jobs, rc 0; `check_imports.py` passed.
**Stage count:** 1,057 new lines (1,062 inserted from `ee396fcf`, 5 moved), against the checkpoint
2,170.

**Stopped (trigger 4): `weakNormWitG`'s re-type needs a root finder over `K₀` that `ExpOps` (B-D10,
signed off and merged) does not have.** Item 6's row says `weakNormWitG` is re-typed as "same text,
readers from `ops`", `r₀ : Poly K₀`. Its text finds `q`'s exponents as the positive integer roots of
`r₀` with `Poly.fastRationalRoots`, then `Poly.rationalRoots` on the deflated rest, both on
`Poly ℚ`. Over `K₀`, `r₀ ∈ K₀[z]` and no field of `ExpOps` (`toRat?` on `K`, `readMonic`, `posInt`
a `Bool`, `liftP`) yields its roots, so the "same text" does not typecheck. Keeping today's `ℚ` reader
on `LvlK K₀ n` (family 2's `paramExpXK` as written) is sound but not complete. For `K₀ = ℚ(c)` and
`r₀ = (z − c)(z − 2)`, the read fails, `r₀` becomes `1`, and `q = 1` misses the root `2`. The final
witness then fails `noPosIntRootK`, so `rdeDynK` errs where N4 (`TotalE.rdeE_ok`) says it decides.
The draft has no `weakNormWitGK`, so this was not caught at sign-off. Options:

- **(a) one new field of `ExpOps`** (an edit to B-D10), `posIntRoots : Poly K₀ → List ℚ`:
  - at `ExpOps.ofQ`, today's computation (fast roots, then `rationalRoots` on the deflated rest,
    filtered to positive integers), so `weakNormWitGK (ExpOps.ofQ K) = weakNormWitG` stays `rfl`
    and B-S5c is unchanged;
  - at `ExpOps.span`, the `n ≥ 1` below the Cauchy bound of the first nonzero coordinate polynomial
    at which every coordinate polynomial vanishes (`coordPolys`, as `noPosIntRootK`). It is
    complete by the argument of A-S3 (`noPosIntRootK_iff`): a positive integer root of `r₀` is a
    common root of its coordinate polynomials, below that bound.
  - `paramExpXK` and `drvsK` then take `ops` (a family over the levels), as item 6's table says
    (`@drvsK ℚ … (ExpOps.ofQ _) T`). Their pins are re-proved; the signed checks are unaffected
    (today's bodies are untouched).
- **(b) no new field:** `weakNormWitGK` takes `[ConstSpan K₀]` and computes the roots from
  `coordPolys` itself. It is no longer `ops`-generic, and its `ℚ` pin is a proof
  (`ConstSpan ℚ`'s frame against today's root finder), not `rfl`.

I recommend (a): it keeps item 6's "same text, readers from `ops`" and the `rfl` pin.

**The lead's decision (2026-12-01), verbatim:**

> Signed off: amend B-D10 to add ExpOps.posIntRoots : Poly K₀ → List ℚ,
> with a stated lawfulness condition (it returns exactly the positive
> integer roots, both directions), assumed by SoundE/TotalE where the
> weak normalizer uses it, and proved for both instances (ℚ by rfl;
> the ConstSpan instance by the noPosIntRootK_iff argument). Then
> weakNormWitGK generic in ops, paramExpXK and drvsK taking ops as item
> 6's table writes them, pins re-proved; the guard: (z − c)(z − 2) over
> ℚ(c) now finds the root 2. Drop rdeExp and derivExp from item 6's
> list (nothing on S2b's path calls them). Record both in the ADR;
> continue S2b-E.

**v3.10 item 6, amended (2026-12-01):** `rdeExp` and `derivExp` are dropped from the list (nothing on
`RunParamsE.dyn`'s path calls them); the `weakNormEvForG`/`weakNormWitG` row now reads "`ops` for
`readMonic` and `posIntRoots`, `r₀ : Poly K₀`".

**B-D10 amended and built (2026-12-01).**
- `ExpOps` gains `posIntRoots : Poly K₀ → List ℚ`. At `ExpOps.ofQ` it is `posIntRootsQ`, today's text
  from `weakNormWitG` (fast roots, then `rationalRoots` on the deflated rest, filtered to positive
  integers; `posIntRootsQ = nsOf` by `rfl`). At `ExpOps.span` it is `posIntRootsK`: below the Cauchy
  bound of the first nonzero coordinate polynomial, the `n ≥ 1` at which every coordinate
  polynomial vanishes.
- **The lawfulness condition** `ExpOps.PosIntRootsLawful ops`: **sound**, every listed `q` is a
  positive integer root; **complete**, every positive integer root is listed, for `g` with
  `g(0) ≠ 0`. **The precondition `g(0) ≠ 0` is mine, for the lead to confirm.** Today's only
  completeness proof for the `ℚ` finder (`mem_allRoots`/`mem_nsOf`) needs it. A finder cannot list
  every root of `g = 0` in any case. The weak normalizer's `r₀` satisfies it: today's
  `weak_norm` totality proof uses `mem_nsOf` with it.
- **Proved for both instances:** `ExpOps.ofQ_lawful` (the instance is today's text by `rfl`; its
  lawfulness from `mem_fastRationalRoots`, `mem_rationalRoots`, `deflateRoots_spec` and
  `mem_nsOf`) and `ExpOps.span_lawful` (A-S3's argument, stated as `coordPolys_root_iff` and
  `coordPolys_ne_zero_iff`, then `natRoot_le_cauchyBound`), in `Risch/S2b/PosIntRoots.lean`.
- **Where it is assumed:** `SoundE`'s and `TotalE`'s statements are unchanged. They are properties
  of `RunParamsE`, not of `ops`, and soundness needs no lawfulness: `q` is used only through
  `viaWeak`, sound for any `q`, and the final witness is checked. The condition is a hypothesis of
  the weak normalizer's completeness lemmas, used in B-S7 (`TotalE.rdeE_ok`, N4). There `dyn`'s
  `ops` is `ExpOps.span`, so it is discharged by `ExpOps.span_lawful`.
- **Layering (text moved, not changed):** `ExpOps`, `posIntRootsQ`, `ExpOps.ofQ`,
  `PosIntRootsLawful`, `WeakNormEvXG` with its check and B-S5c, and the re-typed weak normalizer
  move to `Risch/S2b/OpsCore.lean`, which imports only `Risch.Exp.PolyStages`. That lets
  `Risch/P11b/Exec.lean`'s generic bodies take `ops`. `ExpOps.span` and `posIntRootsK` stay in
  `Ops.lean`.

**The weak normalizer over `K₀`.**
- `weakNormWitGK ops` (today's text with `ops.posIntRoots`) and `weakNormWitK ops`.
- Pins: `weakNormWitGK_ofQ` (the same `q`, the same witness field for field). It is proved through
  today's `weakNormWitG_eq`, not `rfl`, because today's side is a projection of an `if`.
  `weakNormWitGK_fst_ofQ` and `weakNormWitK_fst_ofQ` follow.
- `paramExpXK` takes `ops : ExpOps K₀ (LvlK K₀ n)`.
- `baseParamWK` and `belowBaseK` take `ops0 : ExpOps K₀ K₀`: the base level's weak normalizer has
  the same reader problem, and it is on `drvsK`'s path.
- `drvsK` takes `ops0` and `ops : ∀ n, ExpOps K₀ (LvlK K₀ n)`.
- The pins are re-proved at `ExpOps.ofQ ℚ` and `fun n => ExpOps.ofQ (Lvl n)`: `baseParamWK_ofQ`,
  `belowBaseK_ofQ`, `paramExpXK_ofQ`, `drvsK_ofQ`.
- Axioms (`#print axioms`): `propext`, `Classical.choice`, `Quot.sound` for all of them, and for
  `ExpOps.ofQ_lawful`, `ExpOps.span_lawful`.

**The guard** (`Test/S2bE.lean`, 11 new guards):
- `posIntRootsK ((z − c)(z − 2)) = [2]` over `ℚ(c)`; `(z − c)(z − c − 1)`: none; rational roots;
  `posIntRootsQ` today's.
- End to end, the base level's weak normalizer over `ℚ(c)(x)` on `f = c/x + 2/(x − 1)`
  (`r₀ = (z − c)(z − 2)`): `q = (x − 1)²`, and the final witness passes `WeakNormEvXG.check`. Also
  residue `1` (`q = x − 1`), residue `c` alone (`q = 1`), and residue `2` at `x = c`
  (`q = (x − c)²`).
- Controls: a finder listing nothing (the effect of today's `ℚ` reader, which reads `r₀` as `1`)
  and a forged root `3` both give `q = 1`, and the final witness fails the check.
- The file runs in 125 s, peak RSS 4.2 GB.

**Trust base (for the gate's sign-off).**
- `Test/S2bStatements.lean`, edited by hand to the generator's patterns. The amendment's text is
  not in the v3.4 draft that `gen.py` reads.
  - `ExpOps_C` gains the field; `ExpOps_ofQ_C` and `ExpOps_span_C` gain the finders.
  - New pins: `posIntRootsQ_C` and `posIntRootsK_C` (`rfl`), `ExpOps_PosIntRootsLawful_C`
    (`#same_inductive`), and the statements `ExpOps.ofQ_lawful` and `ExpOps.span_lawful`
    (`type_of%` `rfl`, `#same_binders`).
- `scripts/test_s2b_statements.py`: two perturbations updated to the new constructor text, nine
  added. The nine are: the field removed; each instance's finder replaced; today's slow finder
  dropped; the span search from 0; lawfulness without completeness; completeness without its
  precondition; and each lawfulness theorem weakened. Result: passed, 2 positive and 39 negative
  controls (rc 0).
- `notes/lemma-map.md`: row RISCH-0051-3.

**Checks.**
- `lake build Risch`: 5,388 jobs, rc 0. `scripts/check_imports.py`: passed (1,384 files).
- Every test file that uses a touched name (`famcheck.sh`) compiles with 0 errors, rc 0: 14 files,
  among them `Test/P11bStatements.lean` and `Test/Adr7Statements.lean`, unchanged, and
  `Test/S2bStatements.lean` as above.
- `test_adr7_statements.py`: passed (52 negative controls). `test_s2b_statements.py`: passed (39).
  `check_lemma_map.py --text-only`: passed (346 proved rows).
- **Stage count:** 1,499 new lines. That is 1,553 inserted from `ee396fcf`, less 5 moved from the
  draft and 49 relocated from `Ops.lean` into `OpsCore.lean`. The checkpoint is 2,170.

**A finding for the lead (no stop): `paramPrimX`'s weak normalizer at log levels.** `drvsK`'s log
case calls today's `paramPrimX`, which is generic in `K` and weak-normalizes with today's `ℚ`
reader (`weakNormWitG`). It is not on item 6's list. Over `K₀` it has the gap fixed above for the
exp and base levels: sound, but it can miss a positive integer residue with a non-rational
companion. It is reached by `liNonLogK` at a log level above an exp level (LimitedIntegrate there
goes through `paramPrimX`). So `liNonLogK`'s `TotalE` field will need a `paramPrimXK` taking `ops`
too, written beside today's with an `rfl`-style pin. I will do it with `liNonLogK` unless the lead
says otherwise.

**The lead's decision (2026-12-01), verbatim:**

> Confirmed: posIntRoots' lawfulness with completeness for g(0) ≠ 0 and
> unconditional soundness; add a stated lemma that the weak
> normalizer's r₀ has nonzero constant term, used in B-S7's proof.
> paramPrimXK taking ops, written together with liNonLogK: approved.
> Before the gate: update the statement generator's source to include
> the B-D10 amendment, and check that regenerating
> Test/S2bStatements.lean reproduces the hand-edited file byte for byte.
> The trust-base items (the pins, the 39-control script, lemma-map row
> RISCH-0051-3) come for sign-off at the gate. Continue with rdeDynK.

**The stated lemma (B-S7's, N4): the weak normalizer's `r₀` has a nonzero constant term.** It is
added to B-S7's goals, and proved there with the `K₀` form of today's `Good`. Today's proof is
`Good.eval_zero`: a root `0` of `r₀` would make `a` and `d₁` not coprime, against `Good.cop`. The
fields it uses (`cop`, `res`, `rsc`) do not involve the reader. The reader enters only through
`r₀ = monic(gk.g)` read into `K₀`; a failed read gives `r₀ = 1`.

```lean
theorem weakNormEvForGK_r0_eval_zero [FastResultant K] (ι : K₀ →+* K) (ops : ExpOps K₀ K)
    (hlift : ops.liftP = CompPoly.CPolynomial.mapRingHom ι)
    (hread : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →
      ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R)
    (tp : Poly K) (split : Poly K → SplitEvX K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0
```

Its use is `ExpOps.PosIntRootsLawful.complete`'s precondition for `dyn`'s `ExpOps.span`, in
`TotalE.rdeE_ok`.

**The statement generator updated; regeneration is byte-identical (2026-12-01).** The generator
`~/scratch/adr51/s2bf/stmt/gen.py` (outside the repository; its previous version is kept as
`gen.py.s2ba`) now:
- reads the worktree `wt-s2be`, and B-D10's definitions from `OpsCore.lean`;
- reads the amendment's signed theorem statements from the new
  `notes/decisions/0051-draft/v3.4/AmendD10.lean`, beside the v3.4 draft it already reads;
- emits the amendment's section (the comment, the `posIntRootsQ`/`posIntRootsK` pins, the
  `PosIntRootsLawful` structure, the two theorems) after the definitions, and the `PosIntRoots`
  import.

`python3 gen.py <out>; cmp <out> Test/S2bStatements.lean`: byte-identical (755 lines).
Negative control: with `ExpOps.ofQ_lawful` weakened in `AmendD10.lean` (`∨ True`), the regenerated
file differs; with the source restored, it is byte-identical again.

The generator is not in the repository, so the check cannot be repeated from a checkout. I propose
committing it as `scripts/gen_s2b_statements.py` (a trust-base script), with the gate's sign-off
items.

**Stopped before `rdeDynK`'s body (2026-12-01): B1 over `K₀` needs design the signed ADR does not
fix.** `rdeDynK` is today's `rdeFromParam (drvs combFam T).param` over `K₀`, so it needs
`combFam`'s `K₀` form. Today `combFam` is `expFam` (the Lemma 7.3.1 heuristic) falling back to
`b1Fam`. `b1At j` integrates `η` and `α` with **a whole run**, `integrateWith (b1Below j)`
(`runUW`, today's P11b run over `ℚ`), then uses `b1Target` (`spanQ`) and `nthRootC` (roots up to a
`ℚ*` constant). The ADR names only `b1TargetK` with `spanQS` (which exists) and budgets B1 over
`K₀` at 300–800 lines. It does not fix:

- which run integrates over `K₀`;
- `expFam`'s role over `K₀`;
- `nthRootC` over `K₀` (up to a `K₀*` constant; the same construction works).

**The constraint:** B-S5e (`rdeDynK_ofQ`, signed) holds on every tower, with no regularity
hypothesis. So at `ℚ`, `rdeDynK`'s oracle must reproduce `combFam`'s answers wherever they lead to
`sol`/`no`, irregular towers included.

**Options:**
- **(A) A faithful re-type.**
  - **The bodies:** `combFamK := expFamK` then `b1FamK`, with `b1FamK` integrating by `runUWK`
    (today's `runUW` and its steps written beside today's, as families 1–2), and B1's bodies over
    `K₀`.
  - **What it buys:** at `ℚ` everything is today's by pins, so B-S5e holds as signed, by
    `drvsK_ofQ`-style induction.
  - **Cost:** `runUW`'s steps include P11b provenance bodies (`stepLogW`, `stepExpR`, `coreG`),
    so their generic copies come for sign-off as provenance bodies. B-S7 needs `combFamK` correct
    over `K₀`. Today's `b1Fam_correct` rests on `runUW`'s soundness and totality specs (P11b/Spec,
    thousands of lines), which would have to be re-typed over `K₀`. That is far beyond the
    trigger.
- **(B) B1 over `K₀` through S2b's own run.**
  - **The bodies:**
    - `integrateWithK orc` is `runXE (RunParamsE.dynOrc orc)`'s checked certificate.
      `RunParamsE.dynOrc` is a new `RunParamsE` whose `rdeE` uses the oracle `orc`; `dyn` keeps its
      signed text, with `rdeDynK := rdeDynOrcK combFamK`.
    - `b1AtK j` by recursion on the level, as today, with `b1CoreK`, `b1TargetK` (`spanQS`) and
      `nthRootCK` (`K₀*`).
    - `combFamK := b1FamK`, optionally with `expFamK` first as a pinned fast path.
  - **Proofs:**
    - `b1FamK`'s correctness by strong induction on the level, from B-S2 (soundness for any
      parameters meeting `SoundE`) and B-S3, with `TotalE` for `dynOrc (b1BelowK j)` below `j`.
    - B1's algebra (`System`, `RootComplete`, `NoRoot`) re-typed over `K₀`.
  - **What it costs B-S5e:** it can no longer be proved by pins, since at `ℚ` the integrating run is
    not `runUW`. **B-S5e would need `IsRegularTower T`** (a change to a signed statement). It is then
    proved by correctness: on a regular tower at `fc = i·Db`, `i ≠ 0`, the solution is unique. A
    `sol` from today's run is correct and `rdeDynK` decides (`TotalE.rdeE_ok`), so it is the same
    `sol`. Today's `no` is correct, so `rdeDynK`'s checked answer cannot be `sol`.
  - **Estimate:** B1 over `K₀` 1,000–1,400 lines (today's B1 is 1,544 with headlines; the parts B-S7
    needs, about 1,050), against the ADR's 300–800.
- **(C)** As (B) but with B-S5e kept as signed, restricted to towers where today's answer is
  regular, which amounts to (B)'s hypothesis.

I recommend (B), with B-S5e taking `IsRegularTower T`.

**Projection (an early warning before the checkpoint at 2,170):**

| part | new lines |
|---|---|
| done | 1,499 |
| B1 over `K₀` and `rdeDynK` | 1,000–1,400 |
| `liNonLogK` with `paramPrimXK` | 600–1,500 |
| K1 over `K₀` | up to 1,750 |
| N4, B-S6, B-S7 (`SoundE`/`TotalE` over `K₀`), B-S5d/e, `isK₀LogForm_not_c1` | not yet estimated; the ADR's S2b-4 row puts the specs at a fraction of `Exp/Spec`'s 6,657 and `P11b/Spec`'s 5,823 `Tower`-typed lines |

The upper end passes the trigger 5,920 before B-S7 is counted, so the full re-estimate at the
checkpoint is likely to propose a split.

**The lead's decision (2026-12-01), verbatim:**

> Decision (B): B1 over K₀ on S2b's own run (integrateWithK via runXE
> under RunParamsE.dynOrc orc; b1AtK by level, correct from B-S2, B-S3
> and strong induction); dyn's signed text unchanged. Signed off: B-S5e
> gains IsRegularTower T (the run calls rdeDynK only on checked regular
> towers), proved via uniqueness at fc = i·Db, i ≠ 0. Split S2b-E now:
> S2b-E1 = B1 over K₀, rdeDynK, liNonLogK with paramPrimXK, K1 over K₀
> (its own statement check and gate; trigger from its estimate, with
> the moved-text rule); S2b-E2 = B-S6/B-S7 (estimate and trigger made
> when E1 lands). Record the split in the v3.5 table. At the gate,
> commit gen.py as scripts/gen_s2b_statements.py with the other
> trust-base items.

**B-S5e as amended** (signed): `rdeDynK_ofQ` gains `(hreg : IsRegularTower T)` after `T`. Its signed
text is in `notes/decisions/0051-draft/v3.4/AmendBS5e.lean`, which supersedes the v3.4 draft's
statement and is read by the statement-check generator.

**The split (recorded in the restated v3.5 table).**
- **S2b-E1, on branch `s2b-e`, has its own statement check and gate.** It contains:
  - what is built: families 1–2, `expLogStageK`, the B-D10 amendment;
  - B1 over `K₀` (`RunParamsE.dynOrc`, `integrateWithK`, `b1CoreK`, `b1TargetK`, `nthRootCK`,
    `b1AtK`, `b1FamK`, `combFamK`) and `b1FamK`'s correctness;
  - `rdeDynK` with B-S5e (amended);
  - `liNonLogK` with `paramPrimXK` and B-S5d;
  - K1 over `K₀` with `isK₀LogForm_not_c1`;
  - the statement check's additions, with `gen.py` committed as `scripts/gen_s2b_statements.py` at
    the gate; the tests.
- **E1's estimate, in new lines (the moved-text rule):**

  | part | new lines |
  |---|---|
  | built | 1,499 |
  | B1 over `K₀` and `rdeDynK` | 1,000–1,400 |
  | `liNonLogK` and `paramPrimXK` | 600–1,500 |
  | K1 over `K₀` | 500–1,750 |
  | `isK₀LogForm_not_c1` | 100–250 |
  | B-S5e's proof | 50–150 |
  | the statement check and its controls | 150–300 |
  | tests | 100–250 |
  | **total** | **4,000–7,100** |

  Checkpoint 4,000 (the lower end), trigger 7,100 (the upper end).
- **S2b-E2: B-S6, B-S7** (`SoundE`/`TotalE` for `dyn`, with N4 and the stated lemma
  `weakNormEvForGK_r0_eval_zero`). Its estimate and trigger are made when E1 lands.

**Stopped at the start of B1 over `K₀` (2026-12-01): today's B1 argument does not carry over to `K₀`
by re-typing.** Decision (B)'s plan (integrateWithK through `runXE (dynOrc orc)`, `b1AtK` by level)
stands. The B1 core it feeds, `b1Core`/`b1Target` with its proofs `b1_system`,
`b1_no_of_spanQ_none`, `b1_no_of_m_not_int`, depends on facts that hold over `ℚ` and fail over
`K₀`:

1. **Certificates over `K₀` have no explicit logs.**
   - `b1Core` answers `undecided` when either certificate has root sums (`cη.roots ≠ []`).
   - Over `K₀`, `dyn`'s stages use `FactorProducer.dyn`, whose `roots` is `fun _ => []` (Q4: no
     root finder over `K₀`). So every log term of the run's certificates is a root sum, including
     degree-1 ones (`z − r`, `r ∈ K₀`).
   - `b1CoreK` as a re-type would be `undecided` on almost every input, and `rdeDynK` would err
     where `TotalE.rdeE_ok` says it decides.
   - Today over `ℚ`, `fastRationalRoots` turns rational residues into logs, and root sums are only
     the irreducible factors of degree ≥ 2.
   - The repair is to read degree-1 root sums as logs. It is a definitional choice in `b1CoreK`'s
     input.
2. **Log coefficients over `K₀` are in `K₀`, not `ℚ`.**
   - Today, `b1_system` turns `α = mη + Dz/z` into the `ℚ`-system
     `vα − m·vη + Σ rᵢθᵢ = q` through `radical_of_sumLogs`, which clears *rational* coefficients
     into a radical, then `structure_radical`.
   - Over `ℚ(c)`, `η`'s and `α`'s certificates carry `K₀` coefficients (`c·log u`), and this step
     has no counterpart.
   - A `K₀` form must split the coefficients along a `ℚ`-basis of their span (`ConstSpan`'s
     frame). It must then show that the components outside the rational one cancel separately
     (an independence argument of the kind K1 over `K₀` needs for `IsK₀LogForm`). That is new
     mathematics, not a re-type.
3. **The constant offset is in `K₀`.**
   - `b1Target`'s family ends in `1`, so `spanQ` absorbs a rational constant `q`, which the
     structure theorem over `ℚ` supplies. Over `K₀` the offset is a constant of the level, any
     element of `K₀`, and `spanQS` with `ℚ` coefficients cannot represent a non-rational one.
   - A derivative form (`spanQS` on `D` of the family without `1`, against `D vα`) removes the
     offset. It changes `b1TargetK` from item 6's "`b1Target` with `spanQS`, pin `rfl`" to a pin
     proved where the solution is unique.

**Options:**
- **(B1) A timeboxed spike on B1 over `K₀`'s mathematics, before any body.** It would cover the
  `K₀` system (items 2–3), its soundness and completeness on paper and then in a scratch file, and
  the degree-1 reading (item 1). It is to be reported with an estimate, and could be done together
  with K1 over `K₀`, whose independence argument it shares.
- **(B2) B1 over `K₀` only where the certificates' log coefficients are rational**, `undecided`
  (so `rdeDynK` errs) elsewhere. `TotalE.rdeE_ok` is then false over `K₀` with non-rational
  residues, so B-S7 would need a hypothesis (a signed-statement change), and C-S2's completeness
  would shrink accordingly.

I recommend (B1), timeboxed, together with K1 over `K₀`'s independence argument.

**The lead's decision (2026-12-01), verbatim:**

> Decision (B1): a spike timeboxed to one working day, on paper then a
> scratch file, covering B1 over K₀'s new mathematics together with K1
> over K₀'s independence argument: (1) degree-1 root sums read as logs
> (b1CoreK's definitional choice); (2) K₀ log coefficients: split along
> a ℚ-basis of their span and prove the non-rational parts cancel
> separately (the structure theorem over K₀); (3) the constant offset in
> K₀ via a derivative form, with b1TargetK's pin proved where the
> solution is unique. Report: the argument for each, whether it holds,
> Lean dependencies, and an estimate; stop before writing bodies. B2
> (weakening B-S7) is not chosen.

**Spike result (2026-12-01, within the timebox; `~/scratch/adr51/b1k/SPIKE.md`, scratch files
`rs.lean` and `SystemK.lean`).**

- **(1) does not hold as specified.**
  - Over `ℚ(c)`, `dyn` leaves a split `R` as one root sum: residues `1, −2` and `c, 1` give one
    root sum of degree 2 each, measured. So degree-1 reading is insufficient.
  - B1 and K1 over `K₀` need the roots in `K₀` of split polynomials, the factorizer ADR 0039
    deferred (Q4).
  - A cheap partial step finds the rational roots through the coordinate polynomials. A full
    finder for `FQ k` is specialization, Hensel lifting and rational reconstruction: 1,500–3,000
    lines, best as its own ADR.
- **(2) holds in a corrected form.**
  - The non-rational parts do *not* cancel separately on regular towers: over
    `K₀(x)(eˣ)(e^{cx})`, `Dt₂/t₂ − c·Dt₁/t₁ = 0`. They cancel **modulo the tower's `wᵢ`**.
  - The exact system is (A) `D vα − m·D vη = Σ_l γ_l·Σᵢ r_{l,i}wᵢ`; (B) for `l ≠ 0`, the `γ_l`
    component plus `Σᵢ r_{l,i}wᵢ` vanishes; (C) the rational component plus `Σᵢ r_{0,i}wᵢ` is
    `Dz/z`. It holds by `cc_tower` with a general `γ` (in the library; K3 uses `γ = (1)`).
  - Sufficiency is proved in scratch (`b1_systemK_suff`, `sumLogsK_split`). Necessity and the
    uniqueness of `m` and `r` are argued on paper. Every statement elaborates against the library.
- **(3) holds.**
  - (A) is the derivative form, equivalent to "`∈ K₀`" since `ker D = K₀` on regular towers.
  - `b1TargetK`'s pin at `ℚ` holds under uniqueness (regular `T`, `η` not a radical).
- **Estimate.** B1 over `K₀` without the full root finder: 1,700–2,850 new lines. E1's projection:
  5,700–9,200 before the root finder, against the trigger 7,100.
- **Options:** (R1) a root-finder ADR before E1's B1 part; (R2) E1 for `K₀` with a root-finder
  instance, `FQ k` after (R1); (R3) reorder E1 (`liNonLogK`/`paramPrimXK` and the B1 system's
  proofs first) while (R1) is scoped.

**The lead's decision (2026-12-01), verbatim:**

> Decision: (R3) + (R1). Narrow S2b-E1 to what needs no root finder:
> liNonLogK with paramPrimXK, and the B1 system's proofs (sufficiency
> and splitting lemmas; necessity via cc_tower with general γ;
> uniqueness of m and r); re-estimate it and set its trigger from that
> estimate (moved-text rule). Move B1 over K₀'s bodies and K1 over K₀
> into a new stage after the root-finder ADR. Scope that ADR now,
> read-only: roots in ℚ(c₁…cₖ) of polynomials over it by
> specialization, Hensel lifting and reconstruction, with completeness;
> a class for other K₀; which multivariate pieces are new relative to
> F1; an estimate. Record the reordering and the new dependency in the
> v3.5 table.

**The reordering (recorded in the restated v3.5 table).** The order is S2b-E1 (narrowed), then
**the root-finder ADR**, then S2b-E1b, then S2b-E2, then S2b-M onwards as before.

**S2b-E1 (narrowed)** is the part that needs no root finder:
- **`liNonLogOrcK orc`**: limited integration on non-log towers, generic in the oracle family `orc`,
  with `paramPrimXK` taking `ops` (approved). Its pin is at `ℚ`, for any oracle:
  `liNonLogOrcK orc T` is today's `(drvs orc T).li`, read as B-S5d reads it. `liNonLogK` itself
  (`liNonLogOrcK combFamK`) and B-S5d as stated move to E1b, since `combFamK` is B1 over `K₀`.
- **The B1 system over `K₀`:**
  - `sumLogsK_split` and `b1_systemK_suff` (proved in the spike);
  - `b1_systemK`, necessity, by `cc_tower` with a general `γ`;
  - the uniqueness of `m` (`η` not a radical) and of `r` (`w_linIndep`).

**E1's re-estimate** (new lines; moved text excluded):

| part | lines |
|---|---|
| built | 1,499 |
| `paramPrimXK`, `liNonLogOrcK` and their pins | 300–550 |
| the B1 system's proofs | 475–825 |
| the statement check's additions with their controls, and `gen.py` committed as `scripts/gen_s2b_statements.py` (about 250 lines) | 350–450 |
| tests | 100–200 |
| **total** | **2,700–3,550** |

Checkpoint 2,700, trigger 3,550.

**S2b-E1b (after the root-finder ADR)** is provisionally estimated at 3,250–5,600; its estimate and
trigger are set at its start. It contains:
- B1 over `K₀`'s bodies: `b1TargetK` and its pin under uniqueness, `nthRootCK`, `b1CoreK`, `b1AtK`,
  `integrateWithK`, `RunParamsE.dynOrc`, `combFamK`, and `b1FamK`'s correctness;
- the producer's roots (an ADR 0039 amendment, from the root-finder ADR);
- `rdeDynK` with B-S5e (amended), and `liNonLogK` with B-S5d;
- K1 over `K₀` (`IsK₀LogForm`'s `.ld`, `isK₀LogForm_not_c1`).

**The new dependency: the root-finder ADR (scoped read-only;
`~/scratch/adr51/rootfinder/SCOPE.md`).**
- **The class `RootSystem K`** has roots with soundness and completeness. Its instances:
  - `ℚ`: today's finder;
  - `NF P`: derived from F2's `FactorSystem`;
  - `FQ k`: new.
- **The algorithm for `FQ k`:**
  1. clear denominators to a primitive `R̃ ∈ ℤ[c][z]`;
  2. find a lucky integer point (`lc·disc ≠ 0`; Schwartz–Zippel, in Mathlib);
  3. find the specialization's rational roots (today's complete finder);
  4. Newton-lift each simple root modulo `I^N` with `N = D + 1`, where `D` is a total-degree bound
     for `lc·ρ` from the rational root theorem in the UFD `ℤ[c]` (Mathlib's `den_dvd_of_is_root`,
     `num_dvd_of_is_root`);
  5. truncate, and verify in `FQ k`.

  Completeness follows from Hensel uniqueness modulo `I^N`: Mathlib has no
  `HenselianLocalRing (PowerSeries ℚ)` instance (checked), so it is proved here. Truncation
  determines a degree-bounded polynomial.
- **New relative to F1** (univariate factorization over `ℚ`): the multivariate lifting,
  reconstruction, lucky point and degree bound, and `SP` evaluation and truncated arithmetic.
  F1's p-adic Hensel lifting serves as a pattern only. The root finder needs no Berlekamp and no
  recombination.
- **Estimate:** 2,250–4,400 new lines, 6–10 working days. This revises the spike's 1,500–3,000.
- **It amends ADR 0039's D6c/Q4:** `FactorProducer.dyn` uses `RootSystem.roots`, and `ofQ` is
  unchanged.

**The lead's decision (2026-12-01), verbatim:**

> Approved: the narrowed S2b-E1 (checkpoint 2,700, trigger 3,550 new
> lines) and the order E1 → root-finder ADR → E1b → E2 → S2b-M onward.
> Reserve the root-finder ADR's number on main now (rule 14b). Continue
> E1 with paramPrimXK and liNonLogOrcK, then the B1 system's proofs,
> the statement check with gen.py committed, and tests; stop for
> trust-base sign-off before E1's gate. When the root-finder ADR starts,
> spike the lifting implementation first (one variable at a time vs.
> multivariate truncation vs. Kronecker) before drafting.

**The root-finder ADR is ADR 0059**, reserved on `main` (`358483f1`), in a documentation-only merge
under the gate lock (`docs_only.sh`: `docs-only`).

### Build: S2b-E1 complete, stopped for trust-base sign-off (2026-12-01)

Branch `s2b-e`. **New lines: 2,557**: 2,611 inserted from `ee396fcf`, less 5 moved from the draft
and 49 relocated from `Ops.lean`. Checkpoint 2,700, trigger 3,550: inside both.

**Built** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` by `#print axioms`):
- **`paramPrimXK`** (`P11b/Exec`, beside today's `paramPrimX`): the weak normalizer through `ops`.
  `drvsK`'s log case uses it. Pins: `paramPrimXK_ofQ`, and `drvsK_ofQ` re-proved.
- **`liNonLogOrcK`** (`Risch/S2b/LiNonLog.lean`): the drivers' limited integration, generic in the
  oracle, the readers and `liLog`. Its pin at `ℚ`, for any oracle, is `liNonLogOrcK_ofQ` (with
  `logTowerB_eq_isLogB`). `liNonLogK` and B-S5d remain E1b's.
- **The B1 system over `K₀`** (`Risch/S2b/B1System.lean`, 484 lines; no `ConstCoords`, so the
  results hold over `FQ k`):
  - `sumLogsK_split`;
  - `radicalK_of_ratLogs` (`radical_of_sumLogs` over `K`);
  - `ccW` (`cc_tower`'s step derivative is `wᵢ`);
  - `w_linIndep`;
  - **`b1_systemK`** (necessity, by `cc_tower` with a general `γ`);
  - **`b1_systemK_suff`**;
  - **`b1_systemK_m_unique`**;
  - **`b1_systemK_r_unique`**.
- **ADR 0018's support lemmas** (`Risch/StructureK/Statements.lean`, under the heading "Support (not
  signed off)"): `omit [ConstCoords K] in` on `TowerK.D_theta`, `TowerK.rad_spec`, `combQK_snoc`,
  `D_combQK`, `combQK_neg`, `logDeriv_radProdK` and `radProdK_denL_spec`. Their proofs never used the
  instance; it was included by the section. No statement check pins them, and no caller passes it
  positionally. The signed K1–K7 are untouched.

**Tests:** `Test/S2bE1.lean`, 4 guards, 115 s, peak RSS 4.1 GB.
- `liNonLogOrcK` over `ℚ(c)` on `t = eˣ`:
  - `c·eˣ + c`: `sol` with the constant `k = c ∈ K₀`, re-checked;
  - `eˣ/x`: `no` (Ei);
  - a control: the check rejects a forged solution and accepts the honest one.
- The probe also answered `c·eˣ`, `eˣ + 1` and `x·eˣ` with re-checked `sol`s. They are left out of
  the file, at about 50 s each.

**The statement check and its generator:**
- **`scripts/gen_s2b_statements.py`** (new, the lead's request): `gen.py`, made relative to the
  repository. It handles statements of definitions by pattern matching (`w_linIndep`), and gains
  per-theorem proof overrides for E1's `m`/`r` uniqueness (data arguments of one type).
- `Test/S2bStatements.lean` is regenerated by it, **byte-identical on a fresh run**. Next to the
  previous file, the only differences are the two imports, the "Generated by" line and the E1
  section:
  - the definitions `sumLogsK`, `compLogs`, `liNonLogOrcK`, `paramPrimXK` pinned by `rfl`;
  - E1's seven theorems in the text of `notes/decisions/0051-draft/v3.4/E1.lean`.
- `scripts/test_s2b_statements.py`: 8 new perturbations. Result: passed, 2 positive and 47 negative
  controls (rc 0).
- `notes/lemma-map.md`: row RISCH-0051-4.

**Checks:**
- `lake build Risch`: 5,390 jobs, rc 0.
- `check_imports.py`: passed (1,386 files).
- `preflight.sh`: passed.
- Every test file using the touched names (`drvs`, `paramPrimX`, `liNonLog`, `belowBase`,
  `paramExpX`) compiles with 0 errors, 14 files, among them `Test/P11bStatements.lean` and
  `Test/Adr7Statements.lean`, unchanged.
- `test_adr7_statements.py`: passed (52).
- `check_lemma_map.py --text-only`: passed (347 proved rows).

**For trust-base sign-off before E1's gate:**
- `Test/S2bStatements.lean`: the B-D10 amendment's pins, and E1's pins and statements (E1's seven
  theorems are for sign-off as statements);
- `scripts/test_s2b_statements.py` (47 controls);
- `scripts/gen_s2b_statements.py` (new);
- the lemma-map rows RISCH-0051-3 and RISCH-0051-4;
- also noted: the `omit` on ADR 0018's unsigned support lemmas.

**The lead's sign-off (2026-12-01), verbatim:**

> Signed off: Test/S2bStatements.lean (the B-D10 amendment's pins, E1's
> four definition pins, and E1's seven new statements in
> notes/decisions/0051-draft/v3.4/E1.lean), scripts/test_s2b_statements.py
> (2 positive, 47 negative), scripts/gen_s2b_statements.py, lemma-map
> rows RISCH-0051-3 and RISCH-0051-4; noted: the omit on ADR 0018's
> unsigned support lemmas. Condition: before the gate, run the
> degenerate-settings rows (including the zero-multiplier row) on E1's
> seven new statements and record them in the build note; stop if any
> fails. Then gate s2b-e1, and start ADR 0059 with the lifting-
> implementation spike first.

**Degenerate settings of E1's seven statements** (checklist item 2; `Test/S2bE1Degen.lean`, machine
checked over `K = ℚ`, 2.5 s). **Every row holds; none failed.**

| setting | statements | result |
|---|---|---|
| **zero multiplier `m = 0`**, empty logs, `z = 1`, `s = 0`, `n = 0` | `b1_systemK_suff` | holds: the conclusion `0 = 0·0 + D1/1` (machine) |
| **zero multiplier `m = 0`** at `α = Dx/x` (`Lα = [(1, x)]`), `η = 1 = Dx`, `z = x` | `b1_systemK` | the hypotheses are satisfiable and it yields `r` (non-vacuity; machine) |
| `η = 0` | `b1_systemK_m_unique` | `hηr` is needed: without it `m = 0` and `m' = 1` both solve (A) and (B) (machine); `hηr` excludes `η = 0`, since `1·0 = D1/1` (machine) |
| an irregular tower, `ℚ(x)(log 1)` (`w = (0)`) | `w_linIndep`, `b1_systemK_r_unique` | the regularity hypothesis is needed: `combQK ![1] w = 0` with `![1] ≠ 0` (machine), and the tower is not regular (machine) |
| a degenerate basis (`γ` containing `0`) | `b1_systemK`, `b1_systemK_r_unique` (`hγ`) | excluded: such a family is not `ℚ`-independent (machine) |
| repeated factors (`[(1, x), (1, x)]`, `z = x²`) | `sumLogsK_split`, `b1_systemK_suff` | holds (machine) |
| constant and zero inputs (`lc`, `w`) | `liNonLogOrcK_ofQ` | holds for all inputs, the statement being universal (proved); the executable case is in `Test/S2bE1.lean` |
| characteristic `p` | all seven | excluded by `[CharZero K]` |
| the zero derivation | all seven | not representable: a `TowerK`'s derivation is `d/dx` on the base, extended by its steps |

**Negative controls for the file:** with the zero-multiplier row made false (`… + 1`), the copy
fails; with the irregular-tower row claiming regularity, it fails (one error each, scratch copies in
`~/scratch/adr51/degneg/`).

### Rule 9d on S2b's entry points (the lead, 2026-12-01)

> Separately: apply rule 9d to S2b's entry points (rischK₀E, integrateE):
> identify any non-canonical input forms and guard them, or record why none
> exist.

**`rischK₀E P check T f`** (B-D7). Its inputs' non-canonical forms, and their guards
(`Test/S2b9dUnreduced.lean`, branch `s2b-9d`):

| form | exists? | guard |
|---|---|---|
| `f` with an unreduced numerator or denominator (rule 9d's `num.length > C.n` case) | **no, by type**: `f : LvlK K₀ n` is a `Frac` (`{f : RatFn _ // f.IsReduced}`, monic denominator, coprime numerator; reduced representatives are unique, `Frac.toRF_injective`), and every constructor normalizes (`Frac.mk`) | none possible |
| a constant of `K₀ = FQ k` given as an unreduced pair (`2c₀/2` for `c₀`) | yes, but **not observable in `Risch/`**: `FQ k` is a quotient, and `rischK₀E` takes no representative (ADR 0055's `FQRep` is the builder's argument, not the run's), so its answers are equal by `congrArg` | `answer_pair_eq` (proved), and four `#guard`s running the compiled run on both pairs (`c₀/x`, `1/(x − c₀)`, `1/(x² − c₀)`, and `c₀/x` on a padded tower) |
| the tower padded with a generator `f` does not use (`f` lifted by `Frac.C` into `T.snoc s`, `s` regular) | **yes**: the same function in a larger field, and the form a builder can produce. The answer's kind must not change (both towers regular; B-S5 and `risch_correct`) | over `ℚ` (`RunParamsE.ofQ`, concrete): `1/x` padded by `eˣ`; `x·eˣ` padded by `log x`; `log x` and `1/log x` padded by `eˣ`; `e^{x²}` padded by `log x`; `1/(eˣ + 1)` padded by `log x` (integral and notElementary answers, padding above and beside). Over `FQ 0` (`PD` with stub exp components): `c₀/x` padded by `log x`. Control: padding by a dependent generator (`e^{2x}` over `eˣ`) is a different input, refused as `invalidTower` |

Every guard holds (`lake env lean Test/S2b9dUnreduced.lean`, exit 0, about 20 s). **Negative
controls:** a copy comparing the padded `e^{x²}` with `x·eˣ`'s answer fails at that guard; a copy
claiming `c₀u/x` is `notElementary` fails at that guard (`~/scratch/s2b9d/neg1.lean`, `neg2.lean`).

**`integrateE`** (C-D3) is not written yet: it is S2b-C's. Its input is an expression `e₀`, with many
non-canonical forms (unreduced rational coefficients, an `FQ` constant as an unreduced expression,
`exp(log u)`, a generator the builder adds and `f` does not use). **Its rule-9d guard is an
obligation of S2b-C**, recorded here (the signed v3.5 table is unchanged; S2b-C's build note carries it): at least one `#guard` per form above
comparing `integrateE` on the unreduced expression with its reduced form.

### S2b-E1b: the lead's decisions and the E1b-i draft (2026-12-02), stopped for sign-off

**Scoping (2026-12-02, read-only; reported to the lead).** E1b estimated at about 3,800–7,900
lines, against the provisional 3,250–5,600. Four findings: E1's `hco` is unsatisfiable over
`FQ k`; the generic signatures had no root finder; B-S5d is not provable by pins under decision
(B); `b1FamK`'s correctness needs B-S6 (E2).

**The lead's decisions (2026-12-02), verbatim:**

> Decisions for S2b-E1b: (1) restrict hco in sumLogsK_split,
> b1_systemK, b1_systemK_suff, b1_systemK_m_unique to the logs'
> coefficients (signed off); first machine-check the vacuity over FQ k
> as a permanent guard. (2) Add a RootFinder parameter to
> RunParamsE.dyn, rdeDynK, liNonLogK and B-S7's dyn_total, with B-S7
> taking RepLawful (or completeness) (signed off). (3) Weaken B-S5d to
> agreement of answer kinds on regular towers (as decision 5); no
> expFamK fast path. (4) State b1FamK's correctness in E1b conditional
> on ∀ orc, OracleCorrectAllK orc → (dynOrc orc).SoundE, discharged in
> E2. Split E1b: E1b-i (B1 over K₀'s bodies, rdeDynK, liNonLogK,
> B-S5d/e) and E1b-ii (K1 over K₀), each with its own estimate,
> checkpoint and trigger (moved-text rule). Before building, draft Lean
> texts for b1TargetK, nthRootCK, b1CoreK, b1AtK, integrateWithK,
> RunParamsE.dynOrc, combFamK, b1FamK and OracleCorrectAllK, with the
> amended statements and degenerate-settings rows; stop for my
> sign-off.

**(1) The vacuity, machine-checked** (`Test/S2bHcoVacuous.lean`, `4e2fa5c0`). `hco_vacuous`: for every
`s`, `γ : Fin (s + 1) → FQ 0` and `co`, `¬ ∀ c, c = ∑ l, (co c l : FQ 0) * γ l`.
- `c₀` is transcendental over `ℚ`, through F-S5's evaluation at an algebraically independent real.
- So the powers `c₀⁰, …, c₀^{s+1}` are `ℚ`-independent, and they cannot lie in the span of `s + 1`
  vectors.
- It stays as a permanent guard.

**The draft** (`notes/decisions/0051-draft/e1b/`: `Draft.lean`, `Tests.lean`, `assemble.sh`).

- **Status:** compiled against `s2b-e1b` (`4e2fa5c0`, main `f46a5a6e` with ADR 0059): no errors, 14
  `sorry` statements. Every definition is real code.
- **Guards:** 10, all passing, about 17 s for the whole file. Negative controls: two wrong guards
  fail ("did not evaluate to `true`").

**Part 1, the amended system statements (decision 1).** `sumLogsK_split`, `b1_systemK`,
`b1_systemK_suff` and `b1_systemK_m_unique` take `hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l`
(`∀ p ∈ ls` for `sumLogsK_split`). The proofs use `hco` only on the logs' coefficients, so each is a
local change to the merged proofs, and `b1_systemK_r_unique` is unchanged.

**Part 2, the definitions (for sign-off):**

| | definition | what it is |
|---|---|---|
| E1b-D1 | `lvlToRatK` | the level reader `ToRat (LvlK K₀ n)`: `lvlToConst`, then `spanToRat` (as `ExpOps.span` reads) |
| E1b-D2 | `OracleCorrectAllK` | `OracleCorrectAll` over `K₀` (regular `TowerK`, `IsRegularTowerK`) |
| — | `drvsOrcK` | `drvsK` with `ExpOps.span` and ADR 0039's log LI, for an oracle |
| E1b-D3 | `rdeDynOrcK` | `rdeFromParamK` on `drvsOrcK orc`'s `param`; a cited question reads `err` |
| E1b-D4 | `liDynOrcK` | ADR 0039's LI on log towers, `liNonLogOrcK orc` elsewhere |
| E1b-D5 | `RunParamsE.dynOrc F orc` | B1's run (decision (B)): `RunParamsK.ofFP` with `dynR` and the finder `F` at the base and log stages; `expLogStageK` with `dynR F` at exp stages; `liDynOrcK orc`; `rdeDynOrcK orc` |
| E1b-D6 | `IntOutK`, `integrateWithK F orc` | `runXE (dynOrc F orc)`, the certificate checked by `checkTowerIntegralK` |
| E1b-D7 | `selBasisK`, `coordsK`, `b1RowsK`, `b1TargetK` | the `K₀` system (A)+(B) in derivative form, solved over `ℚ`; detailed below |
| E1b-D8 | `nthRootCK` | `nthRootC` over `K₀`, with the leading coefficient absorbed by `c ∈ K₀*` at level `0` |
| E1b-D9 | `b1CoreK` | `b1Core` with `b1TargetK`, `nthRootCK`, `IntOutK` |
| E1b-D10 | `b1AtK F`, `b1BelowK F` | `b1At`'s strong recursion on the level |
| E1b-D11 | `b1FamK F` | B1 at every level |
| E1b-D12 | `combFamK F := b1FamK F` | no `expFamK` (decision 3) |
| B-D8a/b/d, B-D8 (amended) | `liNonLogK F`, `liDyn F`, `rdeDynK F`, `RunParamsE.dyn F` | with the finder (decision 2). `dyn` keeps `PD` on log components and `dyn`'s producer at exp stages, so `dyn_agree` keeps its signed text; only B1's internal runs use `dynR` |

`b1TargetK`, in detail:
- `selBasisK` chooses a `ℚ`-basis of the coefficients' span starting with `1`, greedily over the
  frame vectors of `1 :: cs`.
- `coordsK` finds coordinates by `solveArr` on frame vectors.
- (A) and, for each `l ≠ 0`, (B) are flattened by `flatQS` and stacked into one system over `ℚ`. Its
  unknowns are `m` and `r_{l,i}`.
- It answers `none` if there is no solution or `m ∉ ℤ`.
- Otherwise it answers `some (m, N, u)`, where `u = Π radᵢ^{N r₀ᵢ}` times the logs' arguments to
  `N` times their rational components. (C)'s left side, times `N`, is `Du/u`.

**Part 3, the statements (`sorry`; for sign-off):**
- **E1b-S1 `b1TargetK_none`:** a `none` is a correct no, on root-sum-free checked certificates, a
  regular tower, and `η` not a radical.
- **E1b-S2 `b1TargetK_some`:** a solution gives `m' = m`, `0 < N`, `u ≠ 0` and `z^N = c·u` with
  `c ∈ K₀*`, so `nthRootCK`'s `none` is a no.
- **E1b-S3 `b1TargetK_ofQ`:** the pin at `ℚ` under uniqueness, `none` together and the same `m`.
- **E1b-S4, S5:** `nthRootCK_sound`, `nthRootCK_complete`.
- **E1b-S6 `b1CoreK_correct`:** for any finder and an oracle correct below whose run is `SoundE`.
- **E1b-S7 `b1FamK_correct` (decision 4):** `(∀ orc, OracleCorrectAllK orc → (dynOrc F orc).SoundE)
  → OracleCorrectAllK (b1FamK F)`, for any finder. An incomplete one leaves root sums, so more
  `undecided`.
- **B-S5d (decision 3):** `liKind (liNonLogK rootFinderQ T lc w) = liKind a` on regular non-log
  `ℚ` towers, wherever today's `li` answers `some (a, [])`.
- **B-S5e:** as amended 2026-12-01, with `rdeDynK rootFinderQ`.
- **B-S7:** `(RunParamsE.dyn F).TotalE checkTowerS` for a complete `F`. Its `FQ k` form,
  `dyn_total_FQ`, takes `RepLawful rep` through ADR 0059's R-S14 (proved from B-S7 in the draft).

**Degenerate settings (machine-checked where noted; `Tests.lean`):**

| setting | statement | result |
|---|---|---|
| `α = 0` | `b1CoreK`, E1b-S6 | `yes 0` (`z = 1`) (guard) |
| no logs (`cs = []`, basis `[1]`, `s = 0`) | E1b-D7, E1b-S1/S2 | `α = 2·η` gives `yes 2`; `α = η/2` gives `no` (`m ∉ ℤ`) (guards) |
| a rational non-integer log coefficient (`α = ½·Dx/x`) | E1b-S2, S5 | `no` (`z` would be `√x`) (guard) |
| **a `K₀` log coefficient (`α = c₀·Dx/x` over `ℚ(c₀)`)**, and its honest twin (`Dx/x + 2`) | decision 1, (B) for `l ≠ 0` | `no`, and `yes 2` (guards). The `no` is the new mathematics: (B) at the `c₀` component has no solution |
| a `K₀` constant `η` (`η = c₀`, `α = 2c₀`; `α = c₀/2`) | E1b-D7 | `yes 2`, and `no` (guards) |
| `hco` over `FQ k` (the old form) | decision 1 | unsatisfiable (`hco_vacuous`, guard) |
| an incomplete finder (the empty one) | E1b-S6, S7 | correctness holds for any finder (stated). Explicit logs are replaced by root sums, so `undecided` (by reading; a guard is for the build) |
| an unlawful representative | B-S7's `FQ k` form | `RepLawful` assumed (as C-S2); soundness unaffected (ADR 0059 R-S6) |
| the zero derivation | E1b-S6/S7 | the base stage uses `selfConst` and `dynR` as ADR 0059's Part P; the B1 questions are on `TowerK` with `d/dx` |
| characteristic `p` | all | `CharZero K₀` throughout |

**Questions for the lead (Q-E1b-1, Q-E1b-2):**
- **Q-E1b-1, B-S5d by kind.** Kind agreement needs `liNonLogK rootFinderQ` to answer (not `fail`)
  wherever today's `drvs combFam` answers. Today's `combFam` asks `expFam` first. Where only `expFam`
  decides (`b1Fam` undecided, e.g. certificates with root sums of irrational residues), `b1FamK`
  over `ℚ` is undecided too, and the kinds can differ (`fail` against `sol`/`no`).
  - Options: (a) state B-S5d where today's `drvs b1Fam` (not `combFam`) answers; (b) keep it as
    written and find out at the build whether any such call exists (a stop if one does).
  - I recommend (a).
- **Q-E1b-2, B-S5e's proof needs K1.** As amended (2026-12-01), B-S5e needs `rdeDynK` to *decide*
  where today's does. That is `rdeE_ok`'s content, K1 over `K₀` at `ℚ`, so its proof lands in E1b-ii.
  I recommend moving B-S5e's proof to E1b-ii; its text and body stay in E1b-i.

**Estimates (new lines; moved text excluded):**

| stage | content | lines | checkpoint | trigger |
|---|---|---|---|---|
| **E1b-i** | decision 1's amendment (50–100); `b1TargetK` with E1b-S1–S3 (400–750); `nthRootCK` with E1b-S4/S5 (250–500); `b1CoreK`, `b1AtK`, `integrateWithK`, `dynOrc`, `combFamK`, E1b-S6/S7 (450–850); `dynR` wiring and its guards (100–300); `rdeDynK`, `liNonLogK` bodies and B-S5d (by kind) (200–500); the statement check, its controls and tests (300–600) | **1,750–3,600** | 1,800 | **3,600** |
| **E1b-ii** | K1 over `K₀` (`IsK₀LogForm`'s `.ld`, the run-level K1 over `drvsK`/`runXE`, the `expLogStageK` roots analogue; 1,800–3,600); `isK₀LogForm_not_c1` with the residue lemmas (180–350); B-S5e's proof (Q-E1b-2; 100–250); the statement check's additions and tests (200–400) | **2,280–4,600** | 2,300 | **4,600** |

The total is 4,030–8,200, as scoped. E1b-i's estimate excludes B-S6 (decision 4, E2's).

**The lead's decisions on Q-E1b-1 and Q-E1b-2 (2026-12-02), verbatim:**

> decisions Q-E1b-1 (a) and Q-E1b-2 (proof in E1b-ii)
> recorded. A short targeted review of the E1b draft is starting; the
> definitions and statements are signed off after its report. Then build
> E1b-i (checkpoint 1,800, trigger 3,600 new lines).

Recorded in the draft:
- **B-S5d (Q-E1b-1 (a)):** its hypothesis now reads today's drivers with B1 alone,
  `(drvs b1Fam T).li lc w = some (a, [])`, in place of `drvs combFam`.
- **B-S5e (Q-E1b-2):** its docstring now says the text and body are E1b-i's and the proof is
  E1b-ii's.

The review started on the draft at `b94c483e`; these two edits come after it.

### S2b-E1b: the review folded in (2026-12-02); E1b-i signed off

The review is `notes/reviews/2026-12-02-adr51-e1b.md`, with its provenance check: the replay equals
the report, and a perturbed copy does not. It found no counterexample. The lead's decisions are
quoted verbatim there. Folded in (`notes/decisions/0051-draft/e1b/`):

| finding | change |
|---|---|
| **M-1** | **E1b-i's opening item:** state and prove that every question the run asks at a call shape has root-sum-free certificates under a complete finder, log-above-exp questions from `logDeriv3K` first. **Failure-site row:** "a call-shape B1 question whose certificate needs a root sum", excluded by that lemma. **Stop trigger T-E1b-1:** if the lemma fails, stop; decision 3 reopens (`expFamK` as a decider). P1 and P6 stay as honest controls (guards): irrational residues give `undecided` from B1 over `K₀`, while `expFam` answers `no`. |
| **M-2** | B-S5d is stated against `drvs b1Fam` (Q-E1b-1 (a)). **B-S5e is moved to `drvs b1Fam` too.** |
| **M-3** | **`dyn_agree` and B-S6 `dyn_sound` restated for every finder** (signed off): `AgreeOnLog (RunParamsE.dyn F) PD` and `(RunParamsE.dyn F).SoundE.{u} checkTowerS`. `Test/S2bStatements.lean`'s four `hco` sections change in the same merge. |
| **L-1** | `liKind` returns an inductive `LIKind` (`sol`, `no`, `fail`; E1b-D13), and B-S5d's docstring is on the theorem (signed off). |
| **L-2** | B-S5e takes `IsRegularTower (T.snoc (.exp b))` in place of `IsRegularTower T` (signed off). |
| **L-3, L-4** | These are permanent guards in `Tests.lean`: P1, P2, P4, P6, W1–W7 (rule 9c: non-canonical checked certificates; W7 is the empty finder) and R1. The negative controls are `NegTail.lean` (`assemble.sh neg`); its 4 guards each fail. |
| **N-1** | `b1RowsK`'s dead `idx` is removed. |

**The draft now:** 16 `sorry` statements (with `dyn_agree` and B-S6 restated), no errors, all guards
passing (about 18 s), and the 4 negative controls failing. **E1b-i's definitions and statements are
signed off.** The build is next (checkpoint 1,800, trigger 3,600 new lines).

### E1b-i, opening item (M-1): probe and proposed statement (2026-12-02; for sign-off)

**Probe** (scratch `~/scratch/e1b-m1/`, not committed). Drivers run with the constant-`undecided` oracle to list the first-round questions, then with `b1FamK rootFinderQ`.
- **Inputs:** 56 call-shape inputs on 13 towers over ℚ and ℚ(c₀), at levels 1 and 2, with planted irrational data such as 1/(x²−2) and t − 1/(x²−2). 9 more level-2 inputs hit the 900 s per-file limit, and 3 inputs off the call shape were excluded.
- **Questions examined:** about 107 (pSpecialDenom, pDegreeBound, logDeriv3K).
- **Results:** no certificate of α or η had a root sum, and none returned `.other`. B1 was never `undecided` (75 `no`, 11 `yes`). The cited count under `b1FamK` was 0 every time.
- **Classifier controls:** asked directly, α = 1/(x²−2) gives ROOTS=1 and `undecided`, and α = 2x/(x²−2) gives roots = [].
- **Limit:** later rounds are covered only through the zero cited count.
- **K₀, not ℚ:** on ℚ(c₀)(x)(log x)(x^{c₀}) the αs carry c₀-coefficient logs. The form needed is `IsK₀LogForm`, not K1's ℚ-log form.

**Argument.** Every α the drivers ask is in `IsK₀LogForm` at its level. This is the K₀ port of K1's `drvs_qlog`, with the descent through the t⁰ coefficient. At a primitive level, the log coefficient comes from v's top coefficient, which is a constant, so it lies in K₀ on a regular tower. For α in that form, the residues lie in K₀, so a complete finder leaves no root sum.

**Proposed statements (new; need sign-off).** `PLDQ.K0Log`, `DrvQK orc T` (param, li and logDeriv3K questions are in K₀-log form, for any oracle), `drvsK_k0log`, and `b1AtK_k0log (F) (hF : F.Complete) … (hα : IsK₀LogForm …) : b1FamK F T (T.D b) α ≠ .undecided`. The last is proved jointly with "`integrateWithK` returns `.int` with roots = []", by strong induction on the level. Over K₀ a cited question becomes `err` and then `internalError` (`stepExpK`), so totality and decidedness cannot be proved separately as they were over ℚ.

**Scope and cost.** This lemma is K1 over K₀, which is E1b-ii's planned content, moved forward.
- **Estimate:** a port of the reusable ~3,000 of `Risch/QLog`'s 4,634 lines, at 1,600–2,800 new lines, or 3,200–5,600 after doubling.
- **Against the triggers:** this alone reaches E1b-i's 3,600 trigger. It also exceeds E1b-ii's K1 share (1,800–3,600).
- **Cheaper route:** generalize QLog's model lemmas in place over a coefficient map ι, pinned at ℚ by `isK₀LogForm_ofQ`. That edits signed-off K1 code.
- **Main risks:** residues in K₀ combined with ADR 0059's `restK_spec`, and the joint induction.

### The lead's decisions on M-1 (2026-12-02), verbatim

> Decisions on M-1: (1) Signed off: DrvQK / drvsK_k0log and
> b1AtK_k0log (hF : F.Complete), proved jointly by induction on the
> level; run the degenerate-settings rows (including zero multipliers)
> on them and record them in the build note. (2) New stage E1b-K (K1
> over K₀: the K₀-log closure, B1 decided, and totality, jointly),
> first, with its own estimate, checkpoint and trigger (moved-text
> rule); E1b-i's remainder and E1b-ii re-estimated without it; record
> the order in the v3.5 table. (3) Generalize Risch/QLog in place over a
> coefficient map, today's ℚ statements kept verbatim as instances;
> first a one-file spike (statement checks unchanged, ADR 0007's and
> S2b's negative controls passing, repairs of the approved kinds only);
> if the generic types leak into proofs, fall back to a K₀ copy recorded
> as known debt.

### v3.5 (amended 2026-12-02): S2b-E's E1b split into E1b-K, E1b-i, E1b-ii

These rows replace S2b-E1b's E1b-i and E1b-ii rows. They are built in this order, each with its own checkpoint and trigger. The count is raw new lines, with moved text excluded. Churn from re-typing `Risch/QLog` in place counts only where a proof changes.

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 1 | **E1b-K** (K1 over `K₀`) | `IsK₀LogForm`'s algebra in `Risch/QLog/Basic` and the ℚ pins (100–200)<br>`Risch/QLog`'s model lemmas generalized over `ι` (Exp parts 2, 5, 6, 8, 9; Param's α lemmas), with today's statements kept as instances (500–1,000)<br>the log descent with `K₀` constants on `IsRegularTowerK` (150–350)<br>`drvsK_k0log` over the re-typed drivers (`coreG_b0`, `viaWeak`, `DrvQK`) (450–1,000)<br>residues in `K₀` with a complete finder (`restK_spec`): roots = [] on the form (300–700)<br>the joint induction: `b1AtK_k0log`, `integrateWithK` returns `.int`, totality (350–800)<br>degenerate rows and guards (100–250)<br>the statement check's additions (100–200) | **2,050–4,500** | 2,050 | **4,500** |
| 2 | **E1b-i** (remainder) | as before, without decision 1's amendment (done, `1b48b513`): `b1TargetK`, `nthRootCK`, `b1CoreK`/`b1AtK`/`integrateWithK`/`dynOrc`/`combFamK`, E1b-S6/S7, `dynR` wiring, the `rdeDynK`/`liNonLogK` bodies with B-S5d, the statement check | **1,700–3,500** | 1,700 | **3,500** |
| 3 | **E1b-ii** (without K1) | `isK₀LogForm_not_c1` with the residue lemmas (180–350); B-S5e's proof (100–250); the statement check's additions and tests (200–400) | **480–1,000** | 480 | **1,000** |

The total is 4,230–9,000, against 4,030–8,200 as scoped. The difference is the joint induction, which the ℚ K1 did not need because `runUW` had an `undecided` constructor. If the spike falls back to a `K₀` copy, E1b-K is re-estimated before it continues: about +1,000–1,800 lines, recorded as known debt.

### E1b-K build note (2026-12-02)

#### 1. The spike (decision 3): `Risch/QLog` generalized in place (`9d61c40f`)

- **What changed:** `Risch/QLog/Basic.lean` gains `IsK₀LogForm` (M-2's text) with its algebra:
  - `add`, `zsmul`, `neg`, `sub`, `deriv`, `logDeriv`, `logDeriv_int`;
  - `smul` under `∀ c, (ι c)′ = 0`;
  - `map` along a differential hom, with coefficient map `φ ∘ ι`, and `comap`;
  - the pins `isK₀LogForm_ofQ` and `isK₀LogForm_ofQ'`.
- **The spike file, `Risch/QLog/Exp.lean`:** its model cores are now generic over `ι` (`ev0_logDerivK`, `ev0_k0log`, `lc_ratio_k0log`, `RatQK`/`PolQK`, `ratQK_step`, `polQK_term`, `k0log_beta`). Today's `ev0_logDeriv`, `ev0_qlog`, `lc_ratio_qlog`, `ratQ_step`, `polQ_term`, `qlog_beta`, `RatQ` and `PolQ` keep their statements verbatim (diffed against `HEAD`). Each is now a proof of two to four lines at `ι = algebraMap ℚ k`.
- **Checks:**
  - `lake build` is green.
  - `Test/Adr7Statements.lean`, `Test/S2bStatements.lean`, `Test/QLogControls.lean` and `Test/QLogHeadline.lean` compile.
  - `test_adr7_statements.py` passes (3 positive, 52 negative), and so does `test_s2b_statements.py` (2 positive, 47 negative).
  - The new declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **Repairs:** no file downstream of `Exp` changed, so none were needed.
- **Verdict:** the generic types do not leak into the ℚ proofs, and generalizing in place stands, so there is no fallback and no known debt.
- **Caveat, which affects the estimate rather than the route:** Exp's bridges (Parts 3, 7, 10), `Param` and `Drv` are written against P11a's ℚ types (`Tower`, `Lvl`, `rdeExp`), not the re-typed `K₀` drivers (`drvsK`, `paramExpXK`, `ExpNDK`). Only the model cores carry over. The bridges to the `K₀` drivers are new code under `drvsK_k0log`'s line (450–1,000), which is checked at the checkpoint.
- **Lines so far:** +266/−51 raw.

#### 2. The signed statements in the draft

`Draft.lean` Part 4 contains:
- `PLDQ.K0Log` and `DrvQK`;
- `drvsK_k0log` (`sorry`, to be proved);
- `b1AtK_k0log (hF : F.Complete)` (`sorry`, to be proved).

The texts are as signed, with `IsK₀LogForm (LvlK.cst n)` from `Risch.QLog`. The draft now has 19 `sorry`s.

#### 3. Degenerate-settings rows on `drvsK_k0log` and `b1AtK_k0log`

The tests are in `Tests.lean` § K1K, all passing (21.8 s). The negative controls are in `NegTail.lean`; all 7 fail at their intended lines (4 earlier, 3 new).

| row | setting | result | evidence |
|---|---|---|---|
| K-1 | zero multiplier `i = 0` (`f = 0`, in form as `D0`) and nonzero `f`, level 1 over ℚ, `Dt = t` | `f = 0` with `g = 1/(t−2)` asks nothing. `f = 0` with `g = t/(t+x)²` asks 2 questions, and both are root-free and decided. `f = Dx` and `f = 1` each ask 2, all root-free and decided | `#guard rowQ …`; negative control: "`f = 0` asks nothing" fails |
| K-2 | coefficient outside ℚ: `ℚ(c₀)(x)(e^{c₀x})`, `f = 0` and `f = Db` | `(0, ok)` and `(2, ok)` | `#guard` |
| K-3 | `α = 0`; `η = 0` (`Db = 0`); a repeated factor (`2/(x−1)`, `z = (x−1)²`); two logs (`1/x + 2/(x−1)`) | all decided (`yes 0`) | `#guard` |
| K-4 | `hF` is needed: the empty finder on the in-form `1/x + 2/(x−1)` | `undecided` | `#guard`; W7; negative control: "`yes 0`" fails |
| K-5 | `hα` is needed: `1/(x²−2)` is not in the form (residues `±1/(2√2)`) | `undecided`; its honest twin `2x/(x²−2)` gives `yes 0` | `#guard` |
| K-6 | over ℚ(c₀): `α = 0`, `η = 0`, `c₀/x` (a `K₀` residue), mixed, `α = η = c₀` | `yes 0`, `yes 0`, `no`, `no`, `yes 1` | `#guard` |
| K-7 | the zero derivation | only `0` is in the form | `k0log_zero_derivation` (proved) |
| K-8 | characteristic `p` | excluded by the type: `PLDQ`, `TowerK` and the drivers take `[CharZero K₀]` | stated reason (a typeclass) |
| K-9 | irregular tower | `hreg` is needed by the primitive-level descent: the top coefficient of `v` must be a constant, so in `K₀`. The probe's off-shape towers (`e^{log x}`, `e^{x+log(eˣ+1)}`) are rejected by `checkTowerS` | stated reason; the probe |
| K-10 | degenerate witnesses: driver output `none`, or an empty `qs` | the statements are vacuous there (`∀ q ∈ []`). `param = none` is B-S7's other content | stated reason |
| K-11 | `qOK` under an incomplete finder | `rowQ (RootFinder.empty ℚ) … = (2, true)` fails, so `qOK` detects a root sum or an `undecided` | negative control |

#### 4. Blocker: `b1AtK_k0log`, as signed, depends on E2's soundness (2026-12-02; for the lead)

**Built so far, with no `sorry`:** `Risch/S2b/K1/{Spec,Front,Param,Levels}.lean` (`97d6ba05`, `d1886fc3`).
- The drivers' questions over `K₀`.
- Regularity at a level: `hnc_of_regularK` and `not_radical_of_regular_expK`.
- The front end's facts.
- K1-L5 and K1-L6 over `K₀`.
- The exp-level constant descent.
- The log-level descent with `K₀` constants (`k0log_log_descent`).

`drvsK_k0log` is unaffected by the blocker below. It waits only on the in-place generalization of `QLog/Param` and `QLog/Drv` (`alphaSD_k0log_model`, `coreG_qsK`, `viaWeak_qsK`, `paramPrimX0_qsK`).

**The blocker.** The ℚ K1-B3 (`b1At_qlog`) goes through `integrateWith_qlog`. That lemma excludes the run's `no` on `η = Db`, a derivative, by soundness: `runUW_no` with `OracleCorrectAll`, together with `b1Below_correct`. Over `K₀` the same step needs two things:
- `integrateWithK F (b1BelowK F j) T (T.D b)` is never `.no`. That needs `(RunParamsE.dynOrc F orc).SoundE` for a correct `orc`, which is E2's B-S6 (decision 4).
- `b1BelowK` is correct, which is E1b-S7 `b1FamK_correct`. Decision 4 makes that conditional on the same `SoundE`.

The signed `b1AtK_k0log (hF : F.Complete)` has no such hypothesis, so it cannot be proved in E1b-K as stated. B-S7 `dyn_total`, signed and unconditional, inherits the same dependency: its `rdeE_ok` needs B1 decided on every asked question. The proof also uses E1b-i items: E1b-S2 (`b1TargetK`'s `some`), E1b-S4 (`nthRootCK_sound`) and E1b-S7.

**Options:**
- **(a), recommended.** Give `b1AtK_k0log` the hypothesis decision 4 gives `b1FamK_correct`: `hS : ∀ orc, OracleCorrectAllK orc → (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS`. Give B-S7 `dyn_total` the same `hS`. E2 discharges `hS` once. B1's spec items E1b-S2, S4 and S7 move into E1b-K ahead of the joint induction. This moves lines between stages and changes no estimate total.
- **(b)** Keep both texts and reorder: E2's B-S6 for `dynOrc` comes before E1b-K's B1 part.
- **(c)** Avoid soundness: prove directly that the run on a `K₀`-log-form input never answers `no`, which is a completeness argument for every stage. This is new mathematics, not estimated, and likely larger than (a) or (b).

### The lead's decision on the E1b-K blocker (2026-12-02), verbatim

> Decision (a), signed off: b1AtK_k0log and B-S7 dyn_total take
> hS : ∀ orc, OracleCorrectAllK orc →
> (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS, discharged once by
> E2's B-S6 for these and b1FamK_correct. Move b1TargetK's some-spec,
> nthRootCK_sound and b1FamK_correct into E1b-K ahead of the joint
> induction. Record in the v3.5 table that the run's totality over K₀ is
> established only when E2 discharges hS. Update the statement check
> for the amended texts. Continue E1b-K; re-estimate at its checkpoint,
> including Exp's bridges and Drv's driver section as new K₀ code.

**Done in the draft:**
- `b1AtK_k0log`, `RunParamsE.dyn_total` and `RunParamsE.dyn_total_FQ` take `hS`. `dyn_total_FQ` takes it at `FQ k` and passes it through.
- `All.lean` compiles. Every remaining warning is a `sorry`.

**Statement check:** no E1b statement is in `Test/S2bStatements.lean` yet, because the check pins repository declarations and these exist only in the draft. Their entries (`PLDQ.K0Log`, `DrvQK`, `drvsK_k0log`, `b1AtK_k0log`, and B-S7 as amended) are added to `scripts/gen_s2b_statements.py` as each lands in `Risch/`. The generator reads the amended text from `0051-draft/e1b/Draft.lean`, as it already does for decision 1's four. They come to the lead for trust-base sign-off before E1b-K's gate.

### v3.5 (amended again, 2026-12-02): decision (a)

| order | stage | change |
|---|---|---|
| 1 | **E1b-K** | Now also contains E1b-S2 (`b1TargetK_some`), E1b-S4 (`nthRootCK_sound`) and E1b-S7 (`b1FamK_correct`, conditional on `hS`), moved from E1b-i ahead of the joint induction (about 450–850 lines). These are counted at E1b-K's checkpoint, together with Exp's bridges and Drv's driver section as new `K₀` code. |
| 2 | **E1b-i** | Loses those three items (about −450 to −850 lines). |
| — | **the run's totality over `K₀`** | **Established only when E2 discharges `hS`** (B-S6 for `dynOrc` with a correct oracle). Until then, B-S7 `dyn_total`, `b1AtK_k0log` and `b1FamK_correct` are conditional on `hS`, and so is every totality claim built on them (C-S7, the headline's totality). |

#### 5. E1b-K checkpoint (2026-12-02): re-estimate; stop trigger reached

**Done, all with no `sorry`. Axioms are only `propext`, `Classical.choice` and `Quot.sound`.**

| item | where | commit |
|---|---|---|
| `Risch/QLog` generalized in place: Basic, Exp, Param, and Drv's `Core`. ℚ statements are verbatim, now proved as instances. ADR 0007's negative controls pass (52) and so do S2b's (47) | `Risch/QLog/*` | `9d61c40f`, `83c31b6d`, `61ebd32c` |
| B1's definitions E1b-D1–D12 (moved text) | `Risch/S2b/B1K.lean` | `e3a2a5fa` |
| The K₀ support: the questions, regularity, the front end, K1-L4–L6, both descents | `Risch/S2b/K1/{Spec,Front,Param,Levels}.lean` | `97d6ba05`, `d1886fc3`, `fe60470d` |
| **E1b-K-S1 `drvsK_k0log`** (signed text, with `DrvQK`) | `Risch/S2b/K1/Drv.lean` | `9d01a0bc` |
| **E1b-S4 `nthRootCK_sound`** | `Risch/S2b/K1/B1Spec.lean` | `e76888c2` |
| **E1b-S2 `b1TargetK_some`**, with the basis lemmas | `Risch/S2b/K1/{Basis,Target}.lean` | `8de818c0`, `3ba8670f` |

**Raw count.** 2,685 lines added and 153 deleted since the spike's base, counting `Risch/` and the draft's guards. Excluding the 222 moved lines of `B1K.lean`, that is **2,463 new lines**, past the checkpoint of 2,050.

**What remains, re-estimated, with Exp's bridges and Drv's driver section counted as new `K₀` code (done above, inside the 2,463):**

| item | raw |
|---|---|
| E1b-S7 `b1FamK_correct`. It needs E1b-S6 `b1CoreK_correct`, whose `no` exits need E1b-S1 `b1TargetK_none` and E1b-S5 `nthRootCK_complete`. **These three are not in decision (a)'s list but S7 depends on them** | 450–1,000 |
| `Stages`' model lemmas generalized in place (`logStage_ok_qlog`, `expLogStage_ok_qlog`, `qlog_ippNextX`, `qlog_laurent_coeff0`), and their bridges to `logStageK`/`expLogStageK` and the IPP loop | 300–600 |
| Residues in `K₀` with a complete finder (`restK_spec`, `DynLikeR`), so roots = [] on the form. This is the main risk | 300–700 |
| The run-level root-sum-free lemma over `runXE (dynOrc F orc)` | 150–350 |
| The joint induction: `b1AtK_k0log`, `integrateWithK` returning `.int`, and the run's totality pieces | 300–700 |
| Statement-check additions and their tests | 150–300 |
| **remaining** | **1,650–3,650** |

**Projection:** 2,463 + (1,650–3,650) = **4,100–6,100**, against E1b-K's trigger of **4,500**. The projection passes the trigger, so **I stopped here for the lead**.

### The lead's decisions at E1b-K's checkpoint (2026-12-02), verbatim

> Decisions: (1) move S6 b1CoreK_correct, S1 b1TargetK_none and S5
> nthRootCK_complete into E1b-K alongside S2, S4, S7. (2) Split: E1b-K1
> = what's built (drvsK_k0log with DrvQK, b1TargetK_some with the
> selBasisK/coordsK specs, nthRootCK_sound, QLog Basic/Exp/Param/Drv
> generalized in place, B1K moved verbatim); bring its statement-check
> additions for sign-off, then gate it. E1b-K2 = residues in K₀ under a
> complete finder first (the main risk; stop if it fails, since decision
> 3 would reopen), then the run-level no-root-sum lemma, Stages
> generalized with its bridges, S1/S5/S6/S7, and the joint induction;
> trigger 3,650 raw new lines, checkpoint at ~1,800 (moved-text rule).
> Record in the v3.5 table.

### v3.5 (amended, 2026-12-02): E1b-K split

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 1a | **E1b-K1** (built) | `drvsK_k0log` with `DrvQK`; `b1TargetK_some` with the `selBasisK`/`coordsK` specs; `nthRootCK_sound`; `Risch/QLog` Basic, Exp, Param and Drv generalized in place; `B1K` moved verbatim | **2,463** (actual) | — | — |
| 1b | **E1b-K2** | (i) residues in `K₀` under a complete finder, first: **if it fails, stop, and decision 3 reopens**; (ii) the run-level no-root-sum lemma; (iii) `Stages` generalized, with its bridges; (iv) E1b-S1, S5, S6, S7; (v) the joint induction (`b1AtK_k0log`, `integrateWithK`'s `.int`, totality conditional on `hS`) | 1,650–3,650 | ~1,800 | **3,650** |
| 2 | **E1b-i** | as before, without E1b-S1, S2, S4, S5, S6, S7 | re-estimated at its start | | |
| 3 | **E1b-ii** | as before | 480–1,000 | 480 | 1,000 |

The run's totality over `K₀` is established only when E2 discharges `hS` (decision (a)).

### E1b-K1: statement-check additions (for the lead's sign-off; trust base)

**1. `scripts/gen_s2b_statements.py`** gains a section for E1b-K1 in `Test/S2bStatements.lean`.

*Theorems*, in their signed text, read from the new `notes/decisions/0051-draft/e1b/SignedK1.lean`: `drvsK_k0log`, `nthRootCK_sound`, `b1TargetK_some`.
- `SignedK1.lean` is a verbatim, uncompiled copy from the draft at `9fd5f588`. The draft dropped each text when its proof landed in `Risch/`.
- Each theorem is pinned by `type_of%` `rfl` and `#same_binders`.

*Definitions*, as repository copies:
- pinned by `rfl`: `IsK₀LogForm`, `PLDQ.K0Log`, `DrvQK`, and E1b-D1–D12 from `Risch/S2b/B1K.lean` other than those listed next;
- pinned by `pin_def`: `nthRootCK` and `b1AtK`, which are recursive;
- pinned by `#same_inductive`: `IntOutK`.

Two side changes:
- `block()` now also accepts a leading attribute, which `lvlToRatK`'s `@[instance_reducible]` needs.
- Copies drop the `termination_by` line, since a copy's call to the original name is not recursive.

**2. `scripts/test_s2b_statements.py`** gains 10 perturbations:
- `drvsK_k0log` without regularity;
- `nthRootCK_sound` without `c ≠ 0`;
- `b1TargetK_some` without the root-sum-free certificates;
- `b1TargetK_some` without `m' = m`;
- `IsK₀LogForm` with coefficients not through `ι`;
- `PLDQ.K0Log` body replaced by `True`;
- `DrvQK` without its LimitedIntegrate conjunct;
- `b1CoreK` ignoring root sums;
- `b1AtK` without the level bound;
- `selBasisK` not starting from `1`.

**Run:** "S2bStatements negative control passed (2 positive, 57 negative controls)", rc 0, 3 m 49 s.

**Checked before pinning:**
- `B1K`'s 18 definitions and `IntOutK` are **identical** to the signed draft's text at `9fd5f588`, by a block-by-block comparison.
- `DrvQK`, `drvsK_k0log` and `PLDQ.K0Log`'s text equals the draft's.

**One binder difference, for the lead.** `PLDQ.K0Log` sits in a section with only `{K₀} [Field] [DecidableEq] [CharZero]`. In the draft it sat under the draft's `variable … [ConstSpan K₀]`, so Lean's auto-included instance would have given it an unused `[ConstSpan K₀]` binder; the body is the same. The repository version also takes no extra `ToRat`/`FastResultant` binders.

**`IsK₀LogForm`** is pinned as the repository's text. It equals v3.3 M-2's (`notes/decisions/0051-draft/v3.3/Draft.lean`), except that the field is named `k`, not `k'`, and the universe is `Type*`, not `Type`.

### The lead's sign-off of E1b-K1's trust-base additions (2026-12-02), verbatim

> Signed off: the E1b-K1 additions to gen_s2b_statements.py and
> Test/S2bStatements.lean (drvsK_k0log, nthRootCK_sound,
> b1TargetK_some pinned in signed text; IsK₀LogForm, PLDQ.K0Log, DrvQK,
> E1b-D1–D12, nthRootCK, b1AtK, IntOutK pinned; the extractor's
> attribute and termination_by handling), notes/decisions/0051-draft/
> e1b/SignedK1.lean (header naming its source commit 9fd5f588),
> test_s2b_statements.py's 10 new perturbations (57 negative controls),
> lemma-map row RISCH-0051-5, and PLDQ.K0Log without the unused
> [ConstSpan K₀] binder. Gate s2b-e1b, then E1b-K2, residues in K₀ under
> a complete finder first.

### E1b-K2 build note (2026-12-02): items (i)–(iv) done; stopped before (v)

**Done on `s2b-e1bk2`.** Everything below has no `sorry`. Axioms are only `propext`, `Classical.choice` and `Quot.sound`. The draft compiles, and its 7/7 negative controls fail.

| item | content | commit |
|---|---|---|
| (i) residues in `K₀`, complete finder | `QLog/Residue` generalized in place: `exists_k0_residue(_fin)`, `monoRTResultant_monic_k0`, `residue_criterion_k0`, `stage_resultant_k0`. The 13 ℚ statements are unchanged (diffed); 5 are now instances. `K1/Residue`: `rest_natDegree_zero`, `logStageK_dynR_roots_nil`, `stageR_ne`, `read_data`, `expLogStageK_dynR_roots_nil`. **The stop condition did not fire.** | `7845e224` |
| (ii) run level | `runXE_dynOrc_roots_nil`: any oracle, complete `F`, regular tower | `9a749b9c` |
| (iii) `Stages` | `k0log_laurent_coeff0(_model)` generic. The 12 statements are unchanged. Remainder lemmas for the K₀ stages and the IPP loop | `9a749b9c` |
| (iv) E1b-S1, S5, S6, S7 | `b1TargetK_none` (`cfa63199`), `nthRootCK_complete`, `b1CoreK_correct`, `b1FamK_correct` (on `hS`), with `notElemK_exit` and `noRootK_no`. All are signed texts, diffed | `1edea492` |

**Raw count:** 1,069 new lines, below the checkpoint (~1,800).

**Stopped before (v), the joint induction: a scope finding.** `b1AtK_k0log` must show that `integrateWithK F (b1BelowK F j)` returns `.int` on `K₀`-log-form inputs. That needs `runXE (dynOrc …)` to be **total away from cited questions**, which means:
- the exp stage `expLogStageK` with `dynR` never errs and its `ok` passes `checkOkEK`. This is the `K₀` port of `ExpStepSpec`'s totality (1,404 lines over ℚ). ADR 0059 ported only the log stage;
- the parametric drivers over `K₀` never return `none`, and LimitedIntegrate does not fail. This is the `K₀` port of P11b's totality chain (`BaseTotal`, `LogDeriv3Total`, `ExpTotal`, `ExpLI`, `LiReduce`, `PrimLevel`, `ParamTotal`, `DrvsTotal`, and parts of `CoreChain` and `QsCore`: 2,612 lines over ℚ, excluding what they import).

None of this exists over `K₀`. It is B-S7 `dyn_total`'s non-oracle content, which was planned for E1b-i. The estimate is about 2,500–5,500 raw lines (a port, with the generic layers reused) plus 300–700 for the joint induction itself. That is far past E1b-K2's 3,650 trigger.

**Options:**
- **(a)** Give `b1AtK_k0log` (and the joint induction) a hypothesis that the run is total away from cited questions. This is a new definition, needing sign-off. A later stage that ports the totality would discharge it.
- **(b), recommended.** Close E1b-K2 at items (i)–(iv) and gate it. Then a new stage **E1b-T** ports the run's totality over `K₀` (exp stage, drivers, LimitedIntegrate), then does the joint induction (`b1AtK_k0log`), then B-S7 `dyn_total`. Its estimate would be set after a read-only scoping pass. This needs no new definition and no deferred hypothesis, and the joint induction sits after its prerequisites.
- **(c)** Raise E1b-K2's trigger to cover everything.

### The lead's decision at E1b-K2 (2026-12-02), verbatim

> Decision (b): close E1b-K2 at items (i)–(iv). Draft its statement-check
> additions (E1b-S1 b1TargetK_none, S5 nthRootCK_complete, S6
> b1CoreK_correct, S7 b1FamK_correct, in signed text, with
> perturbations and lemma-map rows) and bring them for sign-off, then
> gate s2b-e1bk2 after the E1b-K1 gate. Then open stage E1b-T: first a
> read-only scoping pass (the exp stage with dynR never erring and its
> ok passing the check; the parametric drivers and LimitedIntegrate over
> K₀ never failing; then the joint induction b1AtK_k0log with
> integrateWithK returning .int, then B-S7), assessing for each ℚ proof
> whether it generalizes in place, as QLog did, or needs a K₀ copy;
> estimate and trigger from that. Record in the v3.5 table.

### v3.5 (amended, 2026-12-02): E1b-K2 closed, E1b-T added

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 1a | E1b-K1 | as before (built; gate running) | 2,463 | — | — |
| 1b | **E1b-K2** (closed) | (i) residues in `K₀` under a complete finder; (ii) the run-level no-root-sum lemma; (iii) `Stages`; (iv) E1b-S1, S5, S6, S7 | **1,069** (actual) | — | — |
| 1c | **E1b-T** (new) | the run's totality over `K₀` away from cited questions: the exp stage with `dynR` never errs and its `ok` passes `checkOkEK`; the parametric drivers and LimitedIntegrate never fail. Then the joint induction (`b1AtK_k0log`, `integrateWithK` returning `.int`), then B-S7 `dyn_total` | **set by its read-only scoping pass** (generalize in place or `K₀` copy, per ℚ proof) | after scoping | after scoping |
| 2 | E1b-i | as before, without B-S7, which moves to E1b-T | re-estimated at its start | | |
| 3 | E1b-ii | as before | 480–1,000 | 480 | 1,000 |

### E1b-K2: statement-check additions (for the lead's sign-off; trust base)

1. **`notes/decisions/0051-draft/e1b/SignedK2.lean`** (new): the signed texts of E1b-S1, S5, S6 and S7, verbatim from the draft at `9fd5f588`. The repository statements were compared with them and are identical.
2. **`scripts/gen_s2b_statements.py`:**
   - It pins the four theorems from `SignedK2.lean` by `type_of%` `rfl` and `#same_binders`, and imports `Risch.S2b.K1.B1Correct`.
   - **An extractor fix.** `stmt()` cut a statement at the first top-level `:=`, which for S1 and S6 is the `letI … := ⟨T.D⟩` that opens the conclusion. It now skips a `:=` on a line containing `letI `. Regenerating changed only S1's and S6's sections; every other section is identical (diffed).
3. **`scripts/test_s2b_statements.py`** gains 5 perturbations:
   - `b1TargetK_none` without `hηr`;
   - `nthRootCK_complete` without `u ≠ 0`;
   - `b1CoreK_correct` without `hS`;
   - `b1CoreK_correct` with its `no` branch weakened to `True`;
   - `b1FamK_correct` without `hS`.

   **Run:** "passed (2 positive, 62 negative controls)".
4. **`notes/lemma-map.md`:** row RISCH-0051-6.

### E1b-T: scoping result and proposal (2026-12-02; for the lead)

The read-only scoping report is copied verbatim in `notes/decisions/0051-draft/e1b/E1bT-scoping.md`. `extract_subagent_report.py --compare` printed "lines 3-237: identical to the agent's final message (235 lines)".

**Estimate:** **2,570–5,120** raw new lines, generalizing in place where possible. With `K₀` copies instead it is 3,020–5,720.

**Findings that need the lead:**
1. **A new stated lemma, for sign-off (checklist item 4).** `TotalE.rdeE_ok` and `LI_ne_fail` cannot hold for `dynOrc` with an arbitrary oracle: `rdeDynOrcK` reads `undecided` as `err`, and `liNonLogOrcK` reads any cited question as `fail`. "Total away from cited questions" needs its own statement. The proposed form: if `orc` is correct and decides every `K₀`-log question `(T', T'.D b, α)` at levels `< j`, then on towers of level `≤ j` the drivers return `some (_, [])`, and `runXE (dynOrc F orc)` answers `int` or `no`. It would be drafted, with degenerate-settings rows, before any building.
2. **A missing lemma, `b1TargetK_some_spec`.** It is the unconditional "some" spec: `0 < N`, `u ≠ 0`, `Du/u = N(α − mη)`, from sufficiency. The joint induction needs it to exclude `b1CoreK`'s final-check `undecided`, as ℚ's `b1Target_some_spec` did. It is a lemma, not a signed statement; estimate 120–250.
3. **N4 is probably not needed for totality.** The drivers' totality uses only `q ≠ 0` from the weak normalizer. N4 and `posIntRootsK`'s completeness matter for soundness (E2's `hS`). ADR 0051 line 314 and `Run.lean`'s `TotalE` docstring place N4 under `rdeE_ok`. If the port confirms the finding, that wording is corrected: a docstring only, no statement changes. This is unverified until the code compiles.
4. **B-S7 needs the exp stage's totality for `dyn` as well as `dynR`.** So it is proved once for any `DynLikeR` producer and any `f`, not by the `K₀`-log shortcut.
5. **`logStageK_dyn_ok` is pinned with an unused `IsLogTower` hypothesis** (ADR 0039). B-S7's `stage_ok` on non-log regular towers therefore needs a sibling lemma. The pinned text is unchanged.

**Proposed split** (moved-text rule; each with its own checkpoint and trigger):

| stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|
| **E1b-T1** | the exp stage's totality for any `DynLikeR` producer, generalizing the `K₀` log-stage chain over `tp` in place (stop and fall back to a copy, about +450–600, if pinned ADR 0039 statements break); the log-stage siblings on every regular tower | 760–1,550 | ~760 | 1,550 |
| **E1b-T2** | first the "away from cited questions" lemma, drafted and signed off; then the drivers' totality over `K₀` (base, `logDeriv3K`, exp front, `paramX`, `drvsK_total`), LimitedIntegrate, the empty-question-list lemma, and the level-bounded `runXE_int_or_no` | 1,040–2,000 | ~1,200 | 2,350 |
| **E1b-T3** | `b1TargetK_some_spec`, `b1CoreK_ne_undecided`, `integrateWithK_k0log`, `b1AtK_k0log`, B-S7 `dyn_total`, degenerate rows, statement checks | 770–1,570 | ~600 | 1,250 |

**Alternative:** one stage, checkpoint ~2,600, trigger 5,100.

### The lead's decisions on E1b-K2's check and E1b-T (2026-12-02), verbatim

> Signed off: E1b-K2's statement-check additions (e3b23823); gate
> s2b-e1bk2. Approved: split E1b-T into T1 (exp stage's totality for any
> DynLikeR producer by generalizing the K₀ log-stage chain over tp in
> place, falling back to a copy if pinned ADR 0039 statements break;
> log-stage siblings on all regular towers; checkpoint ~760, trigger
> 1,550), T2 (the new level-bounded totality statement drafted with
> degenerate-settings rows and signed off first; then the drivers,
> LimitedIntegrate, no cited questions, runXE_int_or_no; checkpoint
> ~1,200, trigger 2,350), T3 (b1TargetK_some_spec, b1CoreK_ne_undecided,
> integrateWithK_k0log, b1AtK_k0log, B-S7, degenerate rows, statement
> checks; checkpoint ~600, trigger 1,250). Confirm the N4 finding when
> the port compiles and correct the wording then. Record the stages in
> the v3.5 table; start T1.

### v3.5 (amended, 2026-12-02): E1b-T split

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 1c-1 | **E1b-T1** | the exp stage's totality for any `DynLikeR` producer, by generalizing the `K₀` log-stage chain over `tp` in place (falling back to a copy if pinned ADR 0039 statements break); log-stage siblings on all regular towers | 760–1,550 | ~760 | **1,550** |
| 1c-2 | **E1b-T2** | the new level-bounded totality statement, drafted with degenerate-settings rows and signed off first; then the drivers, LimitedIntegrate, no cited questions, `runXE_int_or_no` | 1,040–2,000 | ~1,200 | **2,350** |
| 1c-3 | **E1b-T3** | `b1TargetK_some_spec`, `b1CoreK_ne_undecided`, `integrateWithK_k0log`, `b1AtK_k0log`, B-S7, degenerate rows, statement checks | 770–1,570 | ~600 | **1,250** |

The N4 finding is to be confirmed when the port compiles; the wording is corrected then.

### E1b-T2's statement, drafted for sign-off (2026-12-02)

`Draft.lean` Part 5 (`sorry`) contains:
- **E1b-T-D1** `DecidesBelowK orc j`: `orc` is never `undecided` on a `K₀`-log-form question `(T', T'.D b, α)` at a regular `T'` of level `< j`.
- **E1b-T-S1** `drvsK_total_k0 orc (hc : OracleCorrectAllK orc) j (hdec : DecidesBelowK orc j) (hn : n ≤ j) T (hreg)`:
  - the parametric RDE, on a `K₀`-log-form coefficient, returns `some (a, [])`;
  - LimitedIntegrate returns `some (r, [])` with `r ≠ .fail`.
- **E1b-T-S2** `runXE_dynOrc_int_or_no F orc hc j hdec (hn : n ≤ j) T hreg f`: `runXE (RunParamsE.dynOrc F orc) T f` is `.int …` or `.no`, for any finder.

`b1BelowK F j` meets `DecidesBelowK _ j` once `b1AtK_k0log` holds below `j`, which is the joint induction (T3). `hc` comes from `b1FamK_correct` (on `hS`).

**Degenerate-settings rows.** The tests are in `Tests.lean` § T2. `All.lean` compiles with 0 errors, and the negative controls give 9 `Expression` failures: the previous 7 plus 2 new.

| row | setting | result | evidence |
|---|---|---|---|
| T-1 | honest controls: the run at level 1 with the `undecided` oracle (no question is asked at level 1, since the coefficient RDE runs at the base); `f = 0`; the base (`j = 0`) | `int`/`no` throughout | `#guard runS …` |
| T-2 | `hdec` is needed: the `undecided` oracle at a level-1 call shape | 2 cited questions | `#guard parS orcU …`; negative control "`qs=0`" fails |
| T-3 | `hc` is needed: an incorrect oracle (`yes 1 1` everywhere) | the drivers return `none`, so `rdeDynOrcK` gives `err` | `#guard parS orcBad …` (two inputs); negative control fails |
| T-4 | honest twin: B1 | nothing cited | `#guard` |
| T-5 | the base level, `j = 0` (`hdec` vacuous) | nothing cited | `#guard` |
| T-6 | `n > j` | excluded by `hn`. `b1BelowK F j` is `undecided` at levels `≥ j` by definition, so the statement would be false there | stated reason (the definition) |
| T-7 | irregular tower | excluded by `hreg`. The stages' totality uses the model's constants (`MOK_constants`, `hnc_of_regularK`) | stated reason |
| T-8 | characteristic `p`, zero derivation | `[CharZero K₀]` in the types; `TowerK`'s base has `Dx = 1` | stated reason |
| T-9 | an incomplete finder | allowed: totality holds for any `DynLikeR` producer. Completeness matters only for root sums (E1b-K2) | the T1 statement takes any `F` |
| T-10 | run-level controls at level 2, where questions first reach the run | not machine-checked: level-2 runs took up to 15 minutes in the M-1 probe. The run statement's two hypotheses are exercised at the driver level (T-2, T-3), and the run reads cited or failed drivers as `err` (`rdeDynOrcK`, `B1K.lean`) | stated reason |

### E1b-T1 build note (2026-12-02): done under the trigger

**Raw count:** about **890** new lines (968 added, of which about 80 are 7 `tp` definitions moved verbatim from `S2b/ExpStageK.lean` to `Const/StageTK.lean`). The trigger was 1,550. Commits `ccf007f7`, `a67877dc`, `8107b96c` (sub-agent), merged as `72dad666`.

**Results:**
- **Exp-stage totality** for any `DynLikeR` producer (`expLogStageK_ok_genR`) and in tower form (`expLogStageK_ok_towerR`). Its corollaries `expLogStageK_dynR_ok` (`dynOrc`'s stage) and `expLogStageK_dyn_ok` (`RunParamsE.dyn`'s stage) are exactly the content of `TotalE.stageE_ok`.
- **The log-stage siblings on every regular tower:**
  - `logStageK_ok_towerR`, `logStageK_dyn_ok_reg`, `logStageK_dynR_ok`;
  - `logStageK0_dynR_ok`, which is `stage0_ok` for `dynOrc`.
  - The pinned `logStageK_dyn_ok` is untouched.
- **Generalized in place; no piece fell back to a copy.** `DynSpecK` (13 statements), `TotalK` (3) and `TotalR` (7) gained `tp` versions; the originals are now instances at `tp = C η₀`. Bridges: `rootSumsBK_eq_T` and the others in `StageTK`.
- **The Laurent remainder** (`remTK_sub_mem_range_genR`) was the main risk; it went in place too.
- **No pre-existing statement changed:** DynSpecK 34, TotalK 25, TotalR 13, ExpStageK 7, all diffed against `origin/s2b-e1bt1`.

**Checks:**
- `lake build` green (5,488 jobs), on the sub-agent's branch and again after the merge here.
- `check_imports` passes.
- `Test/Adr39Statements.lean`, `Adr59Statements.lean`, `S2bStatements.lean` and `Adr7Statements.lean` compile.
- Negative controls pass for each: ADR 0039 (2 positive, 126 negative), ADR 0059 (2, 16), S2b (2, 62), ADR 0007 (3, 52).
- Axioms are only `propext`, `Classical.choice`, `Quot.sound` (re-checked here for the three corollaries).

**N4.** The exp stage's totality uses no N4, no `posIntRootsK` and no weak normalizer. So the wording that puts N4 inside `stageE_ok` (`Run.lean`'s `TotalE` docstring; ADR line 314) is wrong for `stageE_ok`. The `rdeE_ok` half of the finding is T2's to confirm. Both corrections will be made together when T2's driver port compiles, as the lead asked.

### The lead's sign-off of T2's statement (2026-12-02), verbatim

> E1b-T1: noted done (exp stage total for any DynLikeR producer; log-
> stage siblings on all regular towers; generalized in place, 79
> statements unchanged); gate it after s2b-e1bk2 lands. Signed off: T2's
> statement (DecidesBelowK, drvsK_total_k0, runXE_dynOrc_int_or_no) with
> rows T-1 to T-10, provided one row machine-checks non-vacuity (an
> oracle satisfying DecidesBelowK at some level on a real tower); add it
> if missing. Then build T2; correct the N4 wording for both stageE_ok
> and rdeE_ok when the driver port compiles.

**Row T-11 (non-vacuity), added and machine-checked** in `Tests.lean` § T2. The classical oracle `orcClassical` answers `yes` with a chosen witness when `α = m·η + Dz/z` holds, and `no` otherwise.
- `orcClassical_correct : OracleCorrectAllK orcClassical`;
- `orcClassical_decides j : DecidesBelowK orcClassical j`, at every level, proved;
- on a real tower, `orcClassical TQ (TQ.D xQ) (1/xQ) ≠ .undecided` follows from `orcClassical_decides 1`, with regularity `IsRegularTowerK.base` and `1/x` in `K₀`-log form.

Both hypotheses of `drvsK_total_k0` and `runXE_dynOrc_int_or_no` are therefore satisfiable together. The draft compiles, and the negative controls still fail (9/9).

### E1b-T2 build note (2026-12-02): done under the trigger

**Raw count:** 1,519 new lines, 22 deleted, in `Risch/`; about 27 of them are the moved signed text. The checkpoint re-estimate after commit 2 was about 1,450, under the 2,350 trigger.

**Commits** (sub-agent, branch `s2b-e1bt2-work`, here `s2b-e1bt2`): `46a0c917`, `7cabadd8`, `be48c4a5`, `3897c522`, `58355e0d`.

**Signed statements proved verbatim** in `Risch/S2b/K1/Total.lean`: `DecidesBelowK`, `drvsK_total_k0`, `runXE_dynOrc_int_or_no`. They were removed from the draft.

**Supporting files:**
- `K1/BaseTotal`, `K1/ExpParamTotal`, `K1/DrvsTotal` (`drvsK_total_gen`) and `K1/DrvsNil` (`drvsK_nil_gen`, the cites-nothing lemma) are `K₀` copies: the ℚ lemmas are stated over `Tower`/`drvs`. Each level serves as its own model.
- `runXE_int_or_no_aux` is generalized in place to a level-bounded `runXE_int_or_no_le`; its own statement is kept verbatim as an instance.
- Generic structural `sol` lemmas.
- No pinned statement and no P11b file changed.

**Checks:**
- Full `lake build` green (5,493 jobs); `check_imports` passes.
- Statement checks ADR 0039, 0059, S2b and 0007 compile, and their negative controls pass (126, 16, 62, 52).
- The draft compiles; 9/9 negative controls fail.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.
- Statement diffs: the moved statements and `Total.lean`'s pre-existing declarations are identical to the base.

**N4, confirmed.** A dependency walk over every constant reachable from `drvsK_total_k0` and `runXE_dynOrc_int_or_no` (38,691 constants) finds:
- not reached: `posIntRootsK_complete`, `posIntRootsK_sound`, `ExpOps.span_lawful`;
- reached: only `weakNormWitGK_fst_ne_zero`, which holds for any `ops`.

T1 had found the same for `stageE_ok`. The wording is now corrected in both places, as the lead asked: `Run.lean`'s `TotalE` docstring (wording only; docstrings are not compared by the statement check) and the N4 table row above. The older sections that attribute N4 to `rdeE_ok` (around lines 3180, 3236, 3314) are kept as history; this note supersedes them.

### E1b-T2: statement-check additions (for the lead's sign-off; trust base)

1. **`notes/decisions/0051-draft/e1b/SignedT2.lean`** (new): verbatim, uncompiled copies of `DecidesBelowK`, `drvsK_total_k0` and `runXE_dynOrc_int_or_no` from the draft at `1b5df203`. They are identical to the repository's text.
2. **`scripts/gen_s2b_statements.py`:**
   - pins `DecidesBelowK` (a repository copy, `rfl`);
   - pins the two theorems in signed text (`type_of%` `rfl`, `#same_binders`);
   - imports `Risch.S2b.K1.Total`.

   The regenerated file only adds lines: nothing earlier changed, apart from one header comment.
3. **`scripts/test_s2b_statements.py`** gains 6 perturbations:
   - `DecidesBelowK` with `i ≤ j`;
   - `drvsK_total_k0` without `hdec`, and without `hc`;
   - `drvsK_total_k0` allowing cited questions;
   - `runXE_dynOrc_int_or_no` without `hn`;
   - `runXE_dynOrc_int_or_no` with `int` only.

   **Run:** "passed (2 positive, 68 negative controls)".
4. **`notes/lemma-map.md`:** row RISCH-0051-7.

### The lead's sign-off of E1b-T2's statement-check additions (2026-12-02), verbatim

> Signed off: E1b-T2's statement-check additions (43a34d62:
> SignedT2.lean from 1b5df203, the generator's pins, the 6
> perturbations, lemma-map row RISCH-0051-7). Before gating
> s2b-e1bt2: confirm the machine-checked non-vacuity row for
> DecidesBelowK (an oracle satisfying it at some level on a real tower)
> is among T-1 to T-10; if not, add it first. Then gate s2b-e1bt2 after
> T1 lands.

**Answer.** The row was not among T-1 to T-10. It was added as **T-11** at `1b5df203`, after the first draft of the rows: `orcClassical` correct and deciding at every level, plus a real-tower instance. But it lived only in the draft's `Tests.lean`, which the gate does not compile. It is now also a **permanent test**, `Test/S2bT2NonVacuity.lean`. That file proves `orcClassical_correct`, `orcClassical_decides j`, the instance on `ℚ(x)` (`TowerK.base`, `η = Dx = 1`, `α = 1/x`, regular by `IsRegularTowerK.base`), and `t2_hyps_nonvacuous j : OracleCorrectAllK orcClassical ∧ DecidesBelowK orcClassical j`. It compiles with no errors, and `run_tests.py` picks it up at the gate.
### E1b-T3 build note (2026-12-02): done under the checkpoint

**Raw count:** about **400** new lines (450 added, 47 of them moved signed text). The checkpoint was about 600 and the trigger 1,250. Commits `42926972`, `627b67da`, `5c514368` (sub-agent), on `s2b-e1bt3`.

**Proved in signed text** (diffed against the draft; the moved texts are removed from it):
- **E1b-K-S2 `b1AtK_k0log`** (`Risch/S2b/K1/Joint.lean`).
- **B-S7 `RunParamsE.dyn_total`**, and `dyn_total_FQ` with its existing proof (`Risch/S2b/DynK.lean`).
- The amended definitions `liNonLogK`, `liDyn`, `rdeDynK` and `RunParamsE.dyn` moved verbatim into `DynK.lean`.

**New lemmas (not signed):**
- `b1TargetK_some_spec`: the unconditional some-spec, from sufficiency.
- `b1CoreK_ne_undecided`.
- `k0log_hasElemAny`.
- `integrateWithK_k0log`: `.int` with no root sums, from T2's run lemma, with `no` excluded by `hS`.
- `runXE_dynOrc_int_check`: T2's run lemma keeping the check. `runXE_dynOrc_int_or_no` is now derived from it; its text is unchanged.

**How B-S7's `TotalE` fields are proved:**

| field | from |
|---|---|
| `stage_ok`, `stage0_ok`, `stageE_ok` | T1 |
| `LI_ne_fail`, `LI_sol_ok`, `rdeE_ok` | T2's glue, with `combFamK F = b1FamK F`, which is correct by `b1FamK_correct hS` and decides by `b1AtK_k0log` |
| `check_ne_failed` | `checkTowerS_ne_failed` |

**Checks:**
- `lake build` green; `check_imports` passes.
- Statement checks ADR 0039, 0059, S2b and 0007 compile, and their negative controls pass (126, 16, 68, 52).
- The draft compiles; 9/9 negative controls fail; rows K-1–K-11 and T-1–T-11 still pass.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.

**The run's totality over `K₀` is now proved, conditionally on `hS`**, which E2 discharges once (decision (a)).

### E1b-T3: statement-check additions (for the lead's sign-off; trust base)

1. **`notes/decisions/0051-draft/e1b/SignedT3.lean`** (new): the signed texts of `b1AtK_k0log`, `RunParamsE.dyn_total` and `RunParamsE.dyn_total_FQ`, verbatim from the draft at `9fd5f588` (decision (a)'s amended texts). They are identical to the repository's.
2. **`scripts/gen_s2b_statements.py`:**
   - pins `liNonLogK`, `liDyn`, `rdeDynK` and `RunParamsE.dyn` as repository copies (`rfl`). They were checked identical to the signed draft's text.
   - pins the three theorems in signed text;
   - imports `Risch.S2b.DynK` and `Risch.S2b.K1.Joint`.

   The regenerated file only adds lines; nothing earlier changed, apart from one header comment.
3. **`scripts/test_s2b_statements.py`** gains 6 perturbations:
   - `b1AtK_k0log` without `hF`, and without `hα`;
   - `dyn_total` without `hS`;
   - `liNonLogK` and `rdeDynK` with the `undecided` oracle;
   - `liDyn` always taking the non-log route.

   **Run:** "passed (2 positive, 74 negative controls)".
4. **`notes/lemma-map.md`:** row RISCH-0051-8.

### The lead's sign-off of E1b-T3's statement-check additions (2026-12-03), verbatim

> Signed off: E1b-T3's statement-check additions (00655488:
> SignedT3.lean from 9fd5f588; b1AtK_k0log, dyn_total, dyn_total_FQ
> pinned in signed text; liNonLogK, liDyn, rdeDynK, RunParamsE.dyn
> pinned against the repository; the 6 perturbations; lemma-map row
> RISCH-0051-8). Gate s2b-e1bt3 after s2b-e1bt2 lands. Then E1b-i's
> remainder (S3 b1TargetK_ofQ, B-S5d liNonLogK_ofQ), E1b-ii (B-S5e
> rdeDynK_ofQ, isK₀LogForm_not_c1), each under its trigger; then E2
> discharging hS.

### E1b-i remainder and E1b-ii: scoping and proposal (2026-12-03; for the lead)

The read-only scoping report is copied verbatim in `notes/decisions/0051-draft/e1b/E1bii-scoping.md` (`--compare`: identical, 124 lines).

| statement | needs `hS` (E2)? | route | raw |
|---|---|---|---|
| E1b-S3 `b1TargetK_ofQ` | no | linear algebra: at ℚ the basis is `[1]` and the (B) rows vanish, then m-uniqueness | 150–350 |
| `isK₀LogForm_not_c1` | no | E1b-K2's generic `exists_k0_residue` at `p = X`, then `symEval_injective` | 60–150 |
| B-S5d `liNonLogK_ofQ` | **yes, `hS` at `K₀ = ℚ`, `F = rootFinderQ`** | both sides decide and are sound, so the kinds agree | 120–250 |
| B-S5e `rdeDynK_ofQ` | **yes, the same** | as B-S5d, plus uniqueness of the RDE's solution (`Db` is not a radical's log-derivative) | 150–300 |

**Why B-S5d and B-S5e need `hS`.** Their texts compare `liNonLogK` and `rdeDynK`, which consult `b1FamK rootFinderQ`, with today's `drvs b1Fam`. That needs `b1FamK`'s correctness and its soundness at `no`.
- **No pin route:** an exact pin `drvsOrcK orc T = drvs orc T` at ℚ would have to thread instance independence through every driver layer (`ExpOps.span` vs `ofQ`, `genFastRes` vs `lvlFastRes`). That is estimated at 600–1,500 lines, with pieces that may be only semantically equal.
- **Partial `hS(ℚ)`:** about 150–250 lines of it exists or is near. The missing fact is the soundness of the `K₀` drivers' `no` (`LI_no` off log towers and `rdeE_no`), which is E2's main content and no easier at ℚ.

**Options:**
- **(i)** Restate B-S5d and B-S5e with `hS(ℚ)` as a hypothesis, following decision (a). This changes signed text, needs sign-off, and adds 2 perturbations. E2 discharges it once for every `F`. With this, E1b closes before E2.
- **(ii)** Keep the texts and prove them after E2.

**Proposed stages:**

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 1 | **E1b-i′** | S3, then `isK₀LogForm_not_c1` (moved forward from E1b-ii), with the statement-check additions | 250–600 | ~250 | ~600 |
| 2 | **E1b-ii′** | B-S5d, then B-S5e (the uniqueness lemma first), under (i) or after E2 under (ii). **Stop trigger:** any proof needing a pin of `drvsOrcK` against `drvs` at ℚ | 300–650 | ~300 | ~650 |
| 3 | **E2** | `hS`: `dynOrc`'s `SoundE` for a correct oracle. The `stage_no` sibling and `stageE_no` are small (about 100–190); the bulk is the `K₀` drivers' soundness. Also outstanding: `dyn_agree` and B-S6 `dyn_sound` | E2's own estimate | | |

### The lead's decision (i) and the stages (2026-12-03), verbatim

> Decision (i), signed off: B-S5d liNonLogK_ofQ and B-S5e rdeDynK_ofQ
> take hS at K₀ = ℚ (∀ orc, OracleCorrectAllK orc →
> (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS), with two
> new perturbations dropping it; E2 discharges hS once for every finder.
> Approved stages: E1b-i′ (S3 b1TargetK_ofQ, isK₀LogForm_not_c1; ~250 /
> ~600), then E1b-ii′ (B-S5d, B-S5e with the RDE-uniqueness lemma; ~300 /
> ~650; stop if any proof needs the driver pin), then E2 (hS, dyn_agree,
> B-S6 dyn_sound; estimate at its start). Record in the v3.5 table; start
> E1b-i′.

**Draft amended:** `liNonLogK_ofQ` and `rdeDynK_ofQ` take `hS` (at `ℚ`, `rootFinderQ`) as their first hypothesis. The draft compiles.

### v3.5 (amended, 2026-12-03): the rest of E1b, then E2

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 2′ | **E1b-i′** | E1b-S3 `b1TargetK_ofQ`; `isK₀LogForm_not_c1` (from E1b-ii) | 250–600 | ~250 | **~600** |
| 3′ | **E1b-ii′** | B-S5d `liNonLogK_ofQ` and B-S5e `rdeDynK_ofQ` (with `hS` at ℚ), with the RDE-uniqueness lemma. **Stop if any proof needs the driver pin** | 300–650 | ~300 | **~650** |
| 4 | **E2** | `hS` (`dynOrc`'s `SoundE` for a correct oracle), `dyn_agree`, B-S6 `dyn_sound` | estimated at its start | | |

### E1b-i′ build note and statement-check additions (2026-12-03; additions for the lead's sign-off)

**Build:** **244** raw new lines (`TargetOfQ.lean` 179, `NotC1.lean` 65), within the ~250 checkpoint; the trigger was ~600. Commits `7dfbcdf5` and `dd6fe42e` (sub-agent), merged into `s2b-e1bi`.
- **E1b-S3 `b1TargetK_ofQ`:** signed text verbatim (diffed). At `ℚ`, `selBasisK cs = [1]` and the rows reduce to (A). The K side and the `spanQ` side are then equivalent through regularity and the pin `TowerK.theta = Tower.theta` (`theta_ofQ`), and `b1_m_unique` gives the same exponent.
- **`isK₀LogForm_not_c1`:** signed text from `v3.4/Draft.lean:1686`, identical to v3.3's. The only textual difference in `Risch/` is `IsK₀LogForm` → `Risch.QLog.IsK₀LogForm` (same body; the draft's type variable was named `k'`). The proof applies `exists_k0_residue` at `p = X`, then `symEval_injective`.
- **Checks:**
  - `lake build` green (5,497 jobs; re-run here after the merge); `check_imports` passes.
  - The four statement checks compile; the draft compiles with 9/9 negative controls failing.
  - Axioms are only `propext`, `Classical.choice`, `Quot.sound`.

**Statement-check additions** (trust base):
1. **`notes/decisions/0051-draft/e1b/SignedI1.lean`** (new): the signed texts, with S3 from the E1b draft at `29e93142` and `not_c1` from v3.4. The check pins `not_c1`'s signed text verbatim, unqualified `IsK₀LogForm` included, by opening `Risch.QLog` (and `Risch.FF`, scoped `Risch`) in its section.
2. **`scripts/gen_s2b_statements.py`:** pins both theorems in signed text (`type_of%` `rfl`, `#same_binders`), each in its own namespace (`E1b`, `S2b`). The regenerated file only adds lines, apart from one header comment.
3. **`scripts/test_s2b_statements.py`** gains 4 perturbations:
   - S3 without `hηr`;
   - S3 without the exponent agreement;
   - `not_c1` without the constants `Fact`;
   - `not_c1` at `c₀/x`, which is in the form, so the statement becomes false.

   **Run:** "passed (2 positive, 78 negative controls)".
4. **`notes/lemma-map.md`:** row RISCH-0051-9.

The two perturbations dropping `hS` from B-S5d and B-S5e (decision (i)) come with E1b-ii′, when those theorems land.

### The lead's sign-off of E1b-i′'s statement-check additions (2026-12-03), verbatim

> Signed off: E1b-i′'s statement-check additions (c85b61bc:
> SignedI1.lean with S3 from 29e93142 and isK₀LogForm_not_c1 from v3.4;
> both pinned in signed text; the 4 perturbations; lemma-map row
> RISCH-0051-9). Gate s2b-e1bi after s2b-e1bt3 lands. Continue
> E1b-ii′, adding the two hS-dropping perturbations with B-S5d and B-S5e.

### E1b-ii′ build note and statement-check additions (2026-12-03; additions for the lead's sign-off)

**Build:** about **183** raw new lines (219 in `Risch/S2b/K1/OfQKind.lean`, 36 of them moved signed text). The checkpoint was ~300 and the trigger ~650, and the stop condition (a driver pin) was not hit. Commits `41296f44` and `1bc67e27` (sub-agent), merged into `s2b-e1bii`.
- **B-S5d `liNonLogK_ofQ`** and **B-S5e `rdeDynK_ofQ`:** signed text verbatim, as amended by decision (i) with `hS` at ℚ first. `LIKind` and `liKind` (E1b-D13) were moved verbatim.
- **The route:** `combFamK rootFinderQ` is correct (`b1FamK_correct hS`) and decides (`b1AtK_k0log`). Both sides answer. A disagreement contradicts either `hS`'s `LI_no`/`rdeE_no` in a realization or today's specs in the model. Two `sol`s are equal by the new `rde_unique_of_regular_exp`.
- **New lemmas:** `rde_unique_of_regular_exp` (generic over `K₀`); `drvsOrcK_li_sol`, the instance of `K1.drvsK_li_sol` at `drvsOrcK`.
- **Checks:**
  - `lake build` green; `check_imports` passes.
  - The four statement checks compile; the draft compiles with 9/9 negative controls failing.
  - Axioms are only `propext`, `Classical.choice`, `Quot.sound`.

**Statement-check additions:**
1. **`notes/decisions/0051-draft/e1b/SignedII.lean`** (new): B-S5d and B-S5e from the E1b draft at `29e93142`, the texts as amended by decision (i). They are identical to the repository's.
2. **`scripts/gen_s2b_statements.py`:**
   - pins `LIKind` (`#same_inductive`) and `liKind` (`rfl`) from the repository; both are identical to the draft;
   - pins both theorems in signed text.

   The regenerated file only adds lines, apart from one header comment.
3. **`scripts/test_s2b_statements.py`** gains 3 perturbations:
   - `liNonLogK_ofQ` without `hS` and `rdeDynK_ofQ` without `hS`, decision (i)'s two;
   - `liKind` reading `no` as `fail`.

   **Run:** "passed (2 positive, 81 negative controls)".
4. **`notes/lemma-map.md`:** row RISCH-0051-10.

**What is left of E1b in the draft:** nothing. Every E1b statement is proved in `Risch/`; what remains `sorry` in the draft is E2's: `dyn_agree`, B-S6 `dyn_sound`, and `hS` itself.

### The lead's sign-off of E1b-ii′'s statement-check additions (2026-12-03), verbatim

> Signed off: E1b-ii′'s statement-check additions (SignedII.lean from
> 29e93142; LIKind, liKind pinned against the repository; B-S5d and
> B-S5e pinned in signed text; the 3 perturbations; lemma-map row
> RISCH-0051-10). Gate s2b-e1bii after s2b-e1bi. Then E2: first a
> read-only scoping pass for hS (the dynOrc run's soundness for a
> correct oracle), dyn_agree and B-S6 dyn_sound, assessing for each ℚ
> proof whether it generalizes in place (as QLog, the log stage and the
> Laurent remainder did) or needs a K₀ copy; propose stages with
> estimates, checkpoints and triggers; stop for my decision.

### E2: scoping result and proposal (2026-12-03; for the lead's decision)

The read-only scoping report is copied verbatim in `notes/decisions/0051-draft/e1b/E2-scoping.md` (`--compare`: identical, 113 lines).

**Estimate:** **2,450–4,350** raw new lines. No `SoundE` field looks false as stated for `dynOrc` with a correct oracle, nor for `dyn`.

**Findings:**
1. **`dyn_agree`:** the v3.4 proof compiles verbatim with `F` (5–10 lines).
2. **`dyn_sound.{u}`** follows from a universe-polymorphic core, `dynOrc_sound F orc (hc : OracleCorrectAllK orc) : (dynOrc F orc).SoundE.{u} checkTowerS`, which also gives `hS` at `.{0}`. `dyn` and `dynOrc (combFamK F)` agree on `LI` and `rdeE` by `rfl`. `stage_no` and `stageE_no` are proved for any factor producer. There is no circularity: `b1FamK_correct` uses `hS` only at correct `b1BelowK` oracles.
3. **The bulk is the `K₀` drivers' soundness.** P11b's polynomial core, LimitedIntegrateReduce and front-end algebra are generic over a model map `φ` and are reused. The tower-typed wrappers need `K₀` copies: about 1,700 ℚ lines in `P11b/Spec` and 380 in `Exp/Spec`. A pin `drvsOrcK = drvs` is impossible, as for totality.
4. **N4 is needed for soundness**, through the weak normalizer's completeness. `posIntRootsK_complete` and `ExpOps.span_lawful` are proved. **The signed N4 lemma `weakNormEvForGK_r0_eval_zero` (ADR line 3321) is unproved and drafted nowhere.** It should move into E2's draft and the statement check. It is believed true by ℚ's `Good.eval_zero` argument; this is unverified.
5. **New statement for sign-off:** `RunParamsE.dynOrc_sound` (universe-polymorphic), the discharge of `hS`. Proposed degenerate rows:
   - the `undecided` oracle (correct): a non-vacuity and honest control;
   - an incorrect oracle answering a false `no`: `hc` is needed;
   - `f = 0`;
   - the base level.
6. **One change in reasoning:** `intLimFrom`'s `none` branch at a prim level meets constants in `K₀ ∖ ℚ`. Its `no` stays sound by the uniqueness of `c`, because `Du/u` is not a derivative in the model (`MOK_log_not_deriv`).

**Proposed stages:**

| stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|
| **E2-0** | draft `dynOrc_sound` with degenerate rows; move `weakNormEvForGK_r0_eval_zero` into the draft; sign-off | 40–80 | — | — |
| **E2-a** | `stage_no` sibling; `stageE_no` (`expLogStageK_no_cond`, `expLogStage_no_gen` split in place, the `MOK` wrapper); `dyn_agree`; the model statement layer (`HoldsK`, `BelowSpecK`, `LiSpecK`, `LdSpecK`) | 200–350 | ~200 | 350 |
| **E2-c** | N4: the signed `r₀` lemma, the weak normalizer's completeness over `ops` generalized in place (ℚ as an instance), `check_map` with `κ`, `wn_model_*` | 400–820 | ~400 | 820 |
| **E2-b** | descent to the level over `K₀` (copies of `BaseChange`/`ElemDescent` with a `K₀`-linear functional), OracleM over `K₀` | 350–600 | ~350 | 600 |
| **E2-d1** | base (`belowBaseK` spec), `logDeriv3K`, prim level, `liFromParamK`/`rdeFromParamK` specs | 760–1,280 | ~760 | 1,280 |
| **E2-d2** | exp front end, exp level, `paramExpLI`, the `drvsK_spec` induction | 640–1,010 | ~640 | 1,010 |
| **E2-e** | assemble `dynOrc_sound` (`LI_no` off log towers, `rdeE_no`), B-S6 `dyn_sound`, statement checks, lemma-map row | 150–300 | ~150 | 300 |

**Order:** E2-0, E2-a, then E2-c (N4 is the one unproved signed dependency and the largest semantic risk), then E2-b, E2-d1, E2-d2, E2-e. E2-b and E2-c can swap.

**Stop conditions:**
- a `SoundE` field needs a hypothesis not in the signed text, such as `F.Complete` or `DecidesBelowK`;
- a proof needs a `drvsOrcK = drvs` pin;
- an in-place generalization would change a pinned or signed statement (then fall back to a copy, and stop if that passes the trigger);
- descent needs more than `IsRegularTowerK`;
- `weakNormEvForGK_r0_eval_zero` is false as signed;
- a `no` turns out sound only if every constant reads as a rational, which would be a soundness bug.

### The lead's decisions on E2 (2026-12-03), verbatim

> Signed off: dynOrc_sound (F, orc, hc : OracleCorrectAllK orc;
> universe-polymorphic; discharges hS) as a statement, with rows: the
> always-undecided oracle (non-vacuity, honest control), an incorrect
> oracle answering a false no (hc needed), f = 0, the base level.
> Approved stages and order: E2-0 (draft dynOrc_sound with its rows;
> move weakNormEvForGK_r0_eval_zero into the draft and the statement
> check), E2-a (200–350; checkpoint ~200, trigger 350), E2-c N4 (400–820;
> ~400 / 820), E2-b (350–600; ~350 / 600), E2-d1 (760–1,280; ~760 /
> 1,280), E2-d2 (640–1,010; ~640 / 1,010), E2-e (150–300; ~150 / 300).
> Stop conditions as proposed: a field needing an unsigned hypothesis;
> any proof needing the driver pin; an in-place generalization changing
> a pinned or signed statement (fall back to a copy; stop if that passes
> the trigger); descent needing more than regularity; the N4 lemma false
> as signed; a no sound only if every constant reads as rational (a
> soundness bug). Record in the v3.5 table; start E2-0.

### v3.5 (amended, 2026-12-03): E2

| order | stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|---|
| 4-0 | **E2-0** | draft `dynOrc_sound` with its rows; N4's lemma into the draft and the statement check | 40–80 | — | — |
| 4-a | **E2-a** | `stage_no` sibling, `stageE_no`, `dyn_agree`, the model statement layer | 200–350 | ~200 | **350** |
| 4-c | **E2-c** | N4 (the signed `r₀` lemma, the weak normalizer's completeness, `wn_model_*`) | 400–820 | ~400 | **820** |
| 4-b | **E2-b** | descent over `K₀`, OracleM over `K₀` | 350–600 | ~350 | **600** |
| 4-d1 | **E2-d1** | base, `logDeriv3K`, prim level, the `liFromParamK`/`rdeFromParamK` specs | 760–1,280 | ~760 | **1,280** |
| 4-d2 | **E2-d2** | exp front end, exp level, `paramExpLI`, the `drvsK_spec` induction | 640–1,010 | ~640 | **1,010** |
| 4-e | **E2-e** | `dynOrc_sound`, B-S6 `dyn_sound`, statement checks, lemma-map row | 150–300 | ~150 | **300** |

The stop conditions are as quoted above.

### E2-0 (2026-12-03): done

- **Draft Part 6:**
  - `RunParamsE.dynOrc_sound (F) (orc) (hc : OracleCorrectAllK orc) : (dynOrc F orc).SoundE.{u} checkTowerS`, as signed (`sorry`);
  - `weakNormEvForGK_r0_eval_zero`, the ADR's signed text verbatim, moved into the draft (`sorry`).
- **Statement check:** the signed texts are also copied into `notes/decisions/0051-draft/e1b/SignedE2.lean`, which the generator will read. The check can pin only a declaration that exists in `Risch/`, so N4's pin lands with its proof in E2-c and `dynOrc_sound`'s in E2-e. Each comes for sign-off then.
- **Rows** (`Tests.lean` § E2):
  - **E2-1, non-vacuity:** `orcU_correct`, a theorem: the always-`undecided` oracle is correct.
  - **E2-2, `hc` is needed:** `orcNo_not_correct`, a theorem: the always-`no` oracle is not correct. At `ℚ(x)`, `η = Dx = 1` is not a radical's log-derivative (`deriv_isLogDerivRadical_iffK` at level 0), and `α = 0 = 0·η + D1/1`.
  - **E2-3, honest controls:** with the correct `undecided` oracle the run answers `int` on integrable inputs: `t` at `ℚ(x)(eˣ)`, `f = 0`, and at the base `1/x` and `0` (`#guard`).
- **Checks:** the draft compiles with 0 errors and 8 `sorry` (the earlier 6 plus the two new ones). The negative controls give 10/10 failures, one new: "`undecided` oracle answers `no` on `t`".

### E2-a build note (2026-12-03): done under the trigger

**Raw count:** about **298** new lines (StageNo 180, ModelSpec 85, the `ExpStepSpec` split +23/−4, `dyn_agree` 8, imports 2). The checkpoint was ~200 and the trigger 350. Commits `863270a3`, `bad10713`, `0055e008`, `862cb860` (sub-agent), merged into `s2b-e2`.

**Results:**
- **`dyn_agree`:** proved, and moved verbatim into `DynK.lean`. It is the v3.4 proof, with `logTowerB_iff` qualified.
- **`expLogStage_no_of_cond`:** `expLogStage_no_gen` split in place; its statement is unchanged and now proved through the new lemma.
- **`Risch/S2b/E2/StageNo.lean`:**
  - the pinned `ofFP_stage_no` is untouched; its sibling `ofFP_stage_no_reg` covers every regular tower;
  - `expLogStageK_no_cond`, `expLogStageK_no_model` (the `K₀` copy of `expLogStage_no`) and `expLogStageK_stageE_no`, for any factor producer;
  - `dyn_stage_no`, `dynOrc_stage_no`, `dyn_stageE_no` and `dynOrc_stageE_no`, in `SoundE`'s exact field shapes.
- **`Risch/S2b/E2/ModelSpec.lean`** (helper definitions): `PLDQ.HoldsK` (`↔ Holds` at ℚ), `BelowSpecK`, `LiSpecK`, `LdSpecK`.

**Checks:**
- `lake build` green (5,500 jobs; re-run here after the merge); `check_imports` passes.
- Statement checks ADR 0039, 0059, S2b and 0007 compile, and their negative controls pass (126, 16, 81, 52).
- The draft compiles (7 `sorry`); 10/10 negative controls fail.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.

No stop condition was hit.

**Process note (rule 11):** in a scratch probe the sub-agent briefly started a waiter looping on `pgrep -f` with its own pattern, which rule 11 forbids, and stopped it by task ID. No harm was reported. Future briefs will restate rule 11's waiter clause: wait on a captured PID.

### E2-c build note and N4's statement-check addition (2026-12-03; the addition for the lead's sign-off)

**Build:** 764 raw lines added and 182 deleted. Of those, 142 of `WeakNormTotal`'s added lines are ℚ proofs moved into the generic lemmas and about 27 are moved pins, so net new is about 580. The checkpoint projection was about 760, under the 820 trigger. Commits `ae4246f9`, `19c6595b`, `b2200c53`, `5f749bc7` (sub-agent); `s2b-e2` fast-forwarded and built green (5,502 jobs).
- **N4 `weakNormEvForGK_r0_eval_zero`: true as signed, and proved** (`Risch/S2b/E2/WeakNormN4.lean`, namespace `Risch.S2b`). Its elaborated type equals the draft's.
  - The draft's namespace was `Risch.S2b.E1b`. The ADR's signed text names no namespace, so this is placement only.
  - The proof follows ℚ's `Good.eval_zero`.
- **The weak normalizer's completeness, generalized in place** (`Risch/Exp/Spec/WeakNormTotal.lean`): `GoodC`/`GoodK`, `weakNorm_total_genK` for any lawful `ops` (`OpsLawful`, a helper bundle), and `opsLawful_span` for `dyn`'s span readers. The last needs only that every constant lies in `K₀`, which regularity gives. ℚ's `Good.*`, `good_and_check` and `weakNorm_total_gen` keep their statements and are now proved through the generic lemmas.
- **`check_map` and `weakNormCheck_sound`** are split in place, with statements unchanged.
- **The model form** (`Risch/S2b/E2/WeakNormModel.lean`): `check_weaklyNormalized`; `wn_model_baseK`, `wn_model_logK` and `wn_model_paramK` in the shapes of `paramPrimXK`/`paramExpXK`.
- **Stop conditions:** none hit. No `no` depends on every constant reading as a rational.
- **Checks:**
  - `lake build` green; `check_imports` passes.
  - Statement checks ADR 0039, 0059, S2b and 0007 compile, and their negative controls pass.
  - The draft compiles (6 `sorry`); 10/10 negative controls fail.
  - Axioms are only `propext`, `Classical.choice`, `Quot.sound`.
  - No pre-existing declaration changed type. The one removal is an auto-generated equation lemma that nothing referenced.

**Statement-check addition** (trust base):
1. **`scripts/gen_s2b_statements.py`** pins N4 in signed text, read from `SignedE2.lean`, in namespace `Risch.S2b` (`type_of%` `rfl`, `#same_binders`). The regenerated file only adds lines, apart from one header comment.
2. **`scripts/test_s2b_statements.py`** gains 3 perturbations: N4 without the reader law; N4 without the split witnesses; N4 at `1` instead of `0`. **Run:** "passed (2 positive, 84 negative controls)".
3. **`notes/lemma-map.md`:** row RISCH-0051-11.

### E2-b build note (2026-12-03): done under the trigger

**Raw count:** **513** new lines (Descent 366, OracleMK 145, imports 2). The checkpoint was ~350 and the trigger 600; the projection at the checkpoint stayed under 600. Commits `de863aac`, `8a2dda29` (sub-agent). Merged into `s2b-e2`, with a `Risch.lean` import conflict resolved by keeping both sides; the build is green (5,504 jobs).

**Results:**
- **Descent over `K₀`** (`Risch/S2b/E2/Descent.lean`): `RepK`/`InRK` and helpers, `inR_of_solK`, `sum_functional_eq_zeroK` (a κ-semilinear functional, a `K₀`-basis through `linearIndependent_constantsK`), `homog_descentK`, and the key `isExpLogDerivElt_embK_iff`: on a regular tower, the question holds in the level iff it holds in the model.
- **OracleM over `K₀`** (`Risch/S2b/E2/OracleMK.lean`): `answer_caseK`, `answer_mK`, `sdStageK_m`, `bdStageK_m`, and `not_radical_of_regular_expK'`, a variant free of the `ToRat`/`FastResultant` section binders.

**Stop conditions:** regularity alone suffices for the descent, no pin is used, and no `no` relies on rational reading (the oracle's `no` reaches the model through linear disjointness over `K₀`).

**Checks:**
- Statement checks ADR 0039, 0059, S2b and 0007 compile, and their negative controls pass.
- The draft compiles; 10/10 negative controls fail.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.
- No pre-existing file was edited apart from imports.

### E2-d1 build note (2026-12-03): done under the trigger

**Raw count:** **1,057** lines added and 45 deleted. The checkpoint was ~760, with a projection there of about 1,050; the trigger was 1,280. Commits `46b3f655`, `89ae3003`, `2501f303`, `980623de`, `88b2e815` (sub-agent), merged into `s2b-e2`; the build is green.

**Results** (`Risch/S2b/E2/{BaseK,LogDeriv3K,PrimLevelK,LiRdeK}.lean`):
- `belowBaseK_spec`;
- `logDeriv3K_spec`, `ldSpecK_logDeriv3K`;
- `paramPrimXK_spec`: the log level's `param` satisfies `BelowSpecK`;
- `liFromParamK_spec`, `liSpecK_of_below`, `rdeFromParamK_spec`.

These instantiate at `drvsOrcK`'s actual readers (checked by a scratch probe).

**In place:** `baseParamX_spans` and its helpers in `Risch/P11b/Spec/BaseLevel.lean` are generic in `K₀`. The ℚ statements keep their source text and are now one-line instances.
- Their elaborated types now pass `K₀ := ℚ` to the helpers.
- None of them is pinned. The pinned `belowBase_spec` is untouched, and `Test/P11bStatements.lean` compiles.

**One change in reasoning, as the scoping anticipated:** in `intLimFromK_correct`, `c` is determined by uniqueness. A model solution forces `embK c = m`, else `η₀` would be a derivative (`MOK_log_not_deriv`). Only `ToRatLawful`'s two laws are used, and no constant in `K₀ ∖ ℚ` is assumed to read as a rational.

**Stop conditions:** none hit.

**Checks:**
- Statement checks ADR 0039, 0059, S2b, 0007 and P11b compile, and the four scripted negative controls pass.
- The draft compiles; 10/10 negative controls fail.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.

### E2-d2 build note (2026-12-03): done under the trigger

**Raw count:** **778** new lines (ExpFrontK 402, ExpLevelK 258, DrvsK 115, imports 3), with 0 deleted. The checkpoint was ~640 and the trigger 1,010. Commits `1cbb59c5`, `73d131d7`, `2d5d31d6` (sub-agent), merged into `s2b-e2`; the build of the merge is green.

**Results** (namespace `Risch.S2b`):
- **The exp front end** (`Risch/S2b/E2/ExpFrontK.lean`): `expNDK_fwd`, `bdStageK_ge`, `expSDK_fwd`, `expFrontK_spec`. These are copies of `ExpFrontExec.lean`'s lemmas with the same proofs, for any model map φ.
- **The exp level** (`Risch/S2b/E2/ExpLevelK.lean`): `MDK_exp_eq`, `paramExpX0K_spans`, `paramExpXK_spec` and `paramExpLIK_spec`. Weak normalization comes from E2-c's `wn_model_paramK`; the oracle's answers come from E2-b's `sdStageK_m` and `bdStageK_m`.
- **The induction** (`Risch/S2b/E2/DrvsK.lean`): `liXK_spec`, `drvsOrcK_li_exp_eq` and the key `drvsK_spec`. For a correct oracle, on every regular `TowerK`, `(drvsOrcK orc T).param` meets `BelowSpecK` and `(drvsOrcK orc T).li` meets `LiSpecK` in every model. It is stated directly for `drvsOrcK`, the drivers B1 runs with. Local instances are used inside the proof only and do not appear in the statement.

**For E2-e:** `rdeE_no` follows from `rdeFromParamK_spec` applied to `(drvsK_spec …).1`. `LI_no` off log towers follows from `(drvsK_spec …).2`, through `liNonLogOrcK` and `liDynOrcK`.

**Stop conditions:** none hit.
- The only hypotheses are regularity and `OracleCorrectAllK`.
- No pin of `drvsOrcK` against `drvs` is used.
- No `no` relies on every constant reading as a rational. The exp level's `no` reaches the model through the oracle and E2-b's descent; the log level's `no` comes from E2-d1's uniqueness argument.

**Checks** (the sub-agent's run on its branch):
- `lake build` passed (5,511 jobs), and `check_imports.py` passed.
- The statement checks ADR 0039, 0059, S2b, 0007 and P11b compile, and the scripted negative controls pass (126, 16, 84, 52).
- The draft compiles; 10/10 negative controls fail.
- Axioms are only `propext`, `Classical.choice`, `Quot.sound`.
- No pre-existing file was edited apart from imports.

### E2-e build note and statement-check additions (2026-12-03; additions for the lead's sign-off)

**Raw count:** **115** lines (`Risch/S2b/E2/DynOrcSound.lean` 112, imports 1, the draft +2/−8). The checkpoint was ~150 and the trigger 300. Commit `deb23a44` (sub-agent), merged into `s2b-e2`; the build of the merge is green (5,512 jobs).

**Results:** both statements are moved verbatim from the draft (a script matched each docstring and statement exactly once) and proved:
- **E2-S1 `RunParamsE.dynOrc_sound`** (universe-polymorphic). Field by field:
  - `stage_no`, `stageE_no`: E2-a's `dynOrc_stage_no` and `dynOrc_stageE_no`.
  - `LI_no` on log towers: `liXK_spec`.
  - `LI_no` off log towers: `(drvsK_spec orc hc …).2`. A `no` arises only from `some (a, [])`, so no cited question is assumed false.
  - `rdeE_no`: `rdeFromParamK_spec` on `(drvsK_spec …).1`.
  - Each `no` is carried to every realization by `LI_no_transfer` or `rde_no_transfer`.
  - The check fields: `checkTowerS_relation`, `checkTowerS_regular`.
- **B-S6 `RunParamsE.dyn_sound`.** `hc` for `combFamK F` comes from `b1FamK_correct F (fun orc hc => dynOrc_sound.{0} F orc hc)`. `LI_no` and `rdeE_no` then come from `dynOrc_sound.{u} F (combFamK F) hc`, since `dyn` and `dynOrc (combFamK F)` agree on them by definition. The stage fields come from `dyn_stage_no` and `dyn_stageE_no`.

**What remains `sorry` in the draft:** Part 1's four system statements only (lines 57, 63, 77, 94, unchanged since v3.4). `hS` is now discharged: decision (a)'s `b1AtK_k0log` and `dyn_total`, and decision (i)'s `liNonLogK_ofQ` and `rdeDynK_ofQ`, hold unconditionally by applying them to `dynOrc_sound.{0}`. The run's totality over `K₀` (v3.5 table, decision (a)) is therefore established.

**Stop conditions:** none hit.
- No unsigned hypothesis was needed.
- No driver pin was used.
- No in-place generalization was made.
- No `no` relies on constants reading as rationals.

**Checks:**
- The full build passed (5,512 jobs), and `check_imports.py` passed (1,479 files).
- The statement checks ADR 0039, 0059, S2b, 0007 and P11b compile, and the scripted negative controls pass (126, 16, 84, 52). The sub-agent ran these before the additions below.
- The draft compiles; `assemble.sh neg` gives 10/10.
- `#print axioms` for both theorems gives only `propext`, `Classical.choice`, `Quot.sound`.

**Degenerate-settings rows** (signed with E2-S1; machine-checked in the draft's `Tests.lean` § E2 since E2-0):
- **E2-1, non-vacuity:** `orcU_correct`.
- **E2-2, `hc` is needed:** `orcNo_not_correct`.
- **E2-3, honest controls:** `int` on `t` at `ℚ(x)(eˣ)`, on `f = 0`, and at the base on `1/x` and `0`.

**Statement-check additions (for sign-off):**
- **`notes/decisions/0051-draft/e1b/SignedE2.lean`:** adds B-S6's restated text verbatim from the draft at `cd20b29a`, with a header line naming that source.
- **`scripts/gen_s2b_statements.py`:**
  - pins `RunParamsE.dynOrc_sound` and `RunParamsE.dyn_sound` from SignedE2.lean, with the `type_of%` comparison at `.{u}` (as for `rischK₀E_sound`);
  - section names with `.` replaced;
  - the import of `Risch.S2b.E2.DynOrcSound`;
  - the docstring.
- **`Test/S2bStatements.lean`:** regenerated.
- **`scripts/test_s2b_statements.py`:** four perturbations (run: "S2bStatements negative control passed (2 positive, 88 negative controls)", exit 0; `Test/S2bStatements.lean` compiles with 0 errors):
  - `dynOrc_sound` without `hc` (stronger, and false by `orcNo`);
  - `dynOrc_sound` at `.{0}`;
  - `dyn_sound` at `.{0}`;
  - `dyn_sound` for the empty finder only.
- **`notes/lemma-map.md`:** the new row RISCH-0051-12. Rows RISCH-0051-8 and -10's status cells gain "discharged by RISCH-0051-12".

### The lead's sign-off of E2's statement-check package, and the next stages (2026-12-03), verbatim

> Signed off: E2's statement-check package (f05e98d6: SignedE2.lean with
> B-S6's restated text from cd20b29a; gen_s2b_statements.py pinning
> dynOrc_sound and dyn_sound at universe u; the 4 new perturbations;
> lemma-map row RISCH-0051-12 and the status edits to RISCH-0051-8 and
> -10), and N4's statement-check addition (cf289b18). Gate s2b-e2 as a
> milestone (E2-0 through E2-e). Then S2b-M under its trigger (moved-text
> rule), and on through S2b-R, S2b-W, S2b-C, S2b-P with amendment S′, and
> S2b-S, each stopping for trust-base sign-off before its gate.

### S2b-M build note (2026-12-03): done, far under the trigger

**Scope, as found at the start:** S2b-M was scoped (v3.5) as the generalization of ADR 0039's `IsLogTower`-only lemmas to mixed towers (`logStageK_dyn_ok`, `paramAnsK_spec`, `ofFP_stage_no`, `Sound`/`Total`'s log fields), needed for B-S7. That work was done on the way, on every regular tower:
- E1b-T1's log-stage siblings (`stage_ok`);
- E2-a's `stage_no` for any producer (`ofFP_stage_no` without its unused `IsLogTower` argument);
- `liDyn`'s split (log towers to `limitedIntegrateXK`, the others to `liNonLogK`), so `paramAnsK_spec` is not needed off log towers;
- B-S7 `dyn_total` (E1b-T3) and B-S6 `dyn_sound` (E2-e).

What remained of S2b-M is checklist item 6 for its stand-ins: re-running `Test/S2bF.lean`'s stub exp components (`PEs`, `PEn`) and `liStub` with the real `RunParamsE.dyn`.

**Raw count:** **132** new lines (`Test/S2bM.lean`), against the checkpoint 400 and the trigger 1,000. No `Risch/` change.

**`Test/S2bM.lean`:** the real `dyn` over `FQ 0 = ℚ(c₀)` with ADR 0059's `rootFinderFQ`, using the compiled representative `repT` as in `Test/Adr59FQ.lean`.
- **Exp paths:**
  - `∫ eˣ`, `∫ c₀·e^{c₀x}`, `∫ e^{c₀x}`, `∫ 2x·e^{x²}`, `∫ x·eˣ`, `∫ eˣ/(eˣ+1)`, `∫ 1/(eˣ+1)` and `∫ eˣ/(eˣ+c₀)` are `integral`.
  - `∫ e^{x²}` and `∫ eˣ/x` are `notElementary`. For `∫ e^{x²}`, the stub `PEs` said `unknown` and the always-`no` stub `PEn` said `notElementary`; the real run decides it.
- **The tower check:** `exp(2)` and `exp(c₀)` are relations, `exp(x)` and `exp(c₀x)` regular, and the run refuses an irregular tower (`invalidTower`).
- **H-1, the mixed tower `x, eˣ, log x`:**
  - `∫ log x`, `∫ (eˣ + log x)`, `∫ (eˣ·log x + eˣ/x)` and `∫ c₀·log x` are `integral`.
  - `∫ 1/log x` and `∫ eˣ·log x` are `notElementary`; the second is beyond `liStub`'s reach.
- **Routing conservativity (item 11):** `dyn`'s answer equals `rischK₀ PD`'s at the base and on `log x`'s tower. This includes the producer's log parts (`∫ 1/(x − c₀)`) and a root-sum case (`∫ 1/(x² − c₀)`).
- **Negative controls (rule 9):**
  - inside the file: four `!(…)` guards, among them that `same` fails at the exp level (`PD` cannot integrate `eˣ`);
  - a scratch copy with two wrong expectations (`∫ 1/log x` as `integral`, `∫ e^{x²}` as `unknown`) fails with exactly 2 errors.

**Checks:** `lake env lean Test/S2bM.lean`: 0 errors, 116 s wall, 4.3 GB peak; it runs under `run_tests.py`'s 300 s default. `Test/S2bF.lean` is unchanged: its stub guards stay as unit tests of the run's checks, and the CE1 defect control stays.

**Stand-ins still open (item 6):**
- `PS`/`PSn` (`integrateE`'s stub parameters) wait for S2b-C;
- `relS` for `relDyn` serves only the relation route's soundness guards (v3, item 6); `relDyn`'s completeness is the `notFree` ADR's;
- the CE2 guard waits for S2b-W.

**No trust-base change.** The stage adds a test file and this note only. No expected answer of an existing test changed. I propose to gate it with S2b-R at that milestone (rule 12).

### S2b-R build note and statement-check additions (2026-12-03; C-D16's lemma, `FQ.freeSub` and the additions for the lead's sign-off)

**Raw count:**
- **Moved verbatim (not counted):** 156 lines: section `Rel` (C-D9–C-D12, C-D16), `symVar`, `SubR`, C-S4's and C-S5's statements.
- **New:** about **1,121** lines (`Rel` 146 minus moved, `RelSound` 177, `Amalg` 450, `Kummer` 216, `RelFree` 283, imports 5). The checkpoint was 760, passed at ~837 with a projection of 1,100–1,200; the trigger was 1,860.
- **Tests:** `Test/S2bR.lean`, 132 lines.
- **Commits:** `5ddb1c9a`, `23a94929`, `7ed42c3e`, `ed75fab1`, `10aede31` (sub-agent), merged into `s2b-m`; the build of the merge is green (5,517 jobs).

**Results:**
- **C-S4 `relCert_sound`** (`Risch/S2b/RelSound.lean`): proved as signed.
- **C-S5 `kummer_elem_iff`** (`Risch/S2b/Kummer.lean`): proved as signed, in both directions, with no extra hypothesis. It needs neither `F = F₀(α)` nor "no new constants".
  - It was not "immediate" (v3's review), because the project had no Liouville form without `ConstantsAlgClosed`. The proof needed amalgamation of elementary towers (`Risch/S2b/Amalg.lean`, `exists_amalg`, which closes the gap noted at `hasElementaryIntegralAnyConstants_lincomb`), with `anyConstants_map`, `_add`, `_sum`, `_const_mul`, `_descend` and `ElementaryTower.trans`.
  - **⇐:** each `fᵢ` is mapped into `F`, multiplied by the constant `αⁱ`, and summed.
  - **⇒:** descend from `F` to `F₀[X]/(X^p − β)`. Conjugate in the splitting field by `ζ = r₁/r₀`; geometric sums give `p·r₀ʲ·fⱼ`. Then descend to `F₀`.
- **C-D16's lemma `towerFreeOfVar_sub`** (`Risch/S2b/RelFree.lean`): **new statement, for sign-off** (the draft had no Lean text).
  - **What it gives:** from `towerFreeOfVar rep v T`, a tower `T₀` over `K_v = FQ.freeSub m v` that maps onto `T` differentially. Every element whose coefficients pass `freeOfVar` lies in the image, and `c_v` does not.
  - **It depends on a new definition, `FQ.freeSub m v`, also for sign-off:** the fixed field of the shift `c_v ↦ c_v + 1` on the meanings in `Frac ℤ[c]`, which in characteristic 0 is the subfield of elements not involving `c_v`. Its meaning is fixed by `shiftP`, `shiftF` and `toFracRH`, which are pinned with it.
- **Moved definitions:** all compile verbatim. The only edit is that C-S4's and C-S5's docstrings drop "goal;".

**For S2b-C (flagged by the sub-agent):** C-S7's `ranRel` branch has no proof plan yet. In the model `σ_j` is transcendental, so `σ_j^p = β` holds only after specialization by `ψ`. S2b-C must therefore build C-S5's pair (`F₀`, `F ∋ α`) from `T₀` over `K_v`, and show `hirr` in that `F₀`. C-S4's and C-S5's shapes are the signed ones; whether C-D16's lemma is exactly what S2b-C needs is settled only there.

**Stop conditions:** none hit.
- Neither statement was false as signed.
- Every moved definition compiled verbatim.
- No unsigned hypothesis was needed, apart from C-D16's lemma, which is new.
- No pinned statement was changed.

**Degenerate rows** (`Test/S2bR.lean`, machine-checked; checklist items 2 and 3):
- **`FQ.freeSub` at `m = 1`, `v = 0`** (theorems):
  - not in it: `c₀`, `c₀·c₁`, `c₀ + c₁`;
  - in it: `c₁`, every rational, `c₁² + 1/c₁`.
- **`freeOfVar` and `towerFreeOfVar`** (`#guard`s with the compiled `repT`):
  - honest controls: `c₁`, `exp(c₁x)`;
  - rejects: `c₀`, `c₀·c₁`, `exp(c₀x)`, and `exp(c₀·t₁)` as the second step;
  - variable control: `exp(c₀x)` passes at `v = 1`;
  - non-canonical: `c₀ − c₀ + c₁` passes, because FQ's operations normalize;
  - a log-datum reject is not tested (a concrete `u ≠ 0` proof was not cheap).
- **`RelCert.check`:**
  - honest: `σ₀ = E(σ₁/2)`, `σ₁ = log 4`, so `σ₀² = 4`, passes;
  - each of these fails: a wrong `p`, a wrong exponent, a wrong length, a non-prime `p` with a matching identity, an empty ledger, all `nᵢ = 0` with `a_j ≠ 0`, an absolute entry with `nᵢ ≠ 0`, and a `β` mentioning `σ₀`'s variable;
  - all `nᵢ = 0` with `a_j = 0` passes, as it should (`E(0) = 1`, the empty product).
- **C-S5's `hirr`:**
  - fails at `β = 0` and `β = 1` (theorems);
  - holds at `F₀ = ℚ`, `p = 2`, `β = 2` (non-vacuity, `irrational_sqrt_two`).
- **Negative controls:**
  - two flipped `#guard`s fail at their lines;
  - a scratch control restating `c1_mem` as `c₀ ∈ freeSub` failed only by heartbeat timeout, not cleanly. It is dropped (the lead, 2026-12-03): the file's own theorem `c0_not_mem` (`FQ.fvar 1 0 ∉ FQ.freeSub 1 0`, from `fvar_not_mem_freeSub`) is the clean disproof of `c₀ ∈ freeSub`, and a control that can only time out shows nothing a disproof does not.

**Checks:**
- `lake build` passes (5,517 jobs), and `check_imports.py` passes (1,484 files).
- `Test/S2bStatements.lean` and `Test/Adr55Statements.lean` compile.
- The v3.4 draft compiles against `adr55-amendSp`'s build, through the sub-agent's overlay (`~/scratch/s2br/draftcheck.sh`): 0 errors, 27 `sorry` (29 before).
- `#print axioms` for every new theorem gives only `propext`, `Classical.choice`, `Quot.sound`.

**Statement-check additions (for sign-off):**
- **`notes/decisions/0051-draft/v3.4/SignedR.lean`** holds:
  - C-S4's and C-S5's signed text, verbatim from the draft at `9fb54fa2`;
  - the new C-D16's lemma and `FQ.freeSub`, from the repository.
- **`scripts/gen_s2b_statements.py`:**
  - pins section `Rel`'s definitions, `symVar`, `SubR`, `FQ.freeSub` and its helpers `shiftP`, `shiftF`, `toFracRH`, from the repository;
  - the mutual `spMentions`/`spMentionsTs` are copied one definition at a time, each pinned by `pin_def`;
  - `natRootExact`'s `let rec go` is pinned as `natRootExact.go`, and its copy calls the repository's `go`;
  - C-S4 (at `.{v}`), C-S5 and C-D16's lemma are pinned from SignedR.lean.
- **`Test/S2bStatements.lean`:** regenerated; it compiles with 0 errors.
- **`scripts/test_s2b_statements.py`:** 14 perturbations ("S2bStatements negative control passed (2 positive, 102 negative controls)", exit 0):
  - C-S4 without the check, and with `hE` only at `j`;
  - C-S5 without `hirr`, one direction only, and without finite dimension;
  - C-D16's lemma without the tower check, and without `c_v ∉ F₀`;
  - `freeSub` by a double shift, and `shiftP` by `2s`;
  - `RelCert.check` without the prime test, and without `β`'s freeness;
  - `irrCheck` accepting a zero `β`;
  - `natRootExact` with one more step;
  - `spMentionsTs` ignoring the tail.
- **`notes/lemma-map.md`:** rows RISCH-0051-13 (C-S4, C-S5) and RISCH-0051-14 (C-D16's lemma, its statement awaiting sign-off).

**Gate:** S2b-M and S2b-R together (the lead, 2026-12-03), after sign-off.

### The lead's sign-off of S2b-R's statements and package (2026-12-03), verbatim

> Signed off: towerFreeOfVar_sub (C-D16's lemma), FQ.freeSub with
> shiftP, shiftF, toFracRH, and the S2b-R statement-check package
> (99a3ac22: SignedR.lean, the generator's pins, the 14 perturbations,
> lemma-map rows RISCH-0051-13 and -14). Replace the heartbeat-timeout
> negative control (c₀ ∈ freeSub) with a clean disproof, or drop it and
> record why. Gate s2b-m (S2b-M + S2b-R). For S2b-C: start with a short
> spike on C-S7's ranRel branch (C-S5's field pair from T₀ over K_v, the
> irreducibility hypothesis there), checking C-D16's lemma has the right
> shape, before anything else depends on it.

The heartbeat-timeout control is dropped, as recorded in the S2b-R build note's degenerate rows.

### S2b-C: the spike and the lead's decisions (2026-12-03)

**The spike** (`spike/s2bc-ranrel`, `bd108a09`; its report verbatim in `notes/decisions/0051-draft/s2bc-spike/REPORT.md` on that branch, `--compare` identical, 115 lines) found:
- **C-S7's `ranRel` `notElementary` half has a complete chain.** It needs one fact C-D16's lemma does not give: that `K_v` is generated by `{c_w : w ≠ v}`, which TB's `descend` needs.
- **The irreducibility hypothesis reduces to a level-0 lemma** (`irrCheck` implies no `p`-th root in `FQ m`). A `p`-th root of a constant is a constant, and a regular tower over `K_v` has constants exactly `K_v` (proved in the spike).
- **The `integral` half has a gap, shared with `ranGen` and `ranGenW`.** C-D4's `Hyp` gave `integral` answers only the subring specialization `ψ`, and the parts' certificates need not lie in its domain. The example: `1/((x − σ₀)(x − c₀))` with `σ₀ = log 2`, at `κ c₀ = log 2`. The residues `±1/(σ₀ − c₀)` are not read there, though the claim is true. So v2's "integral answers are unconditional" was unjustified.

**The lead's decisions, verbatim:**

> Decisions on the S2b-C spike: C-D16 via (b) (a sibling of
> towerFreeOfVar_sub over the subfield generated by {c_w : w ≠ v}, plus
> the lemma that constants in the image come from the base). The
> integral gap: option 3, integral answers carry κ′ (conditional on
> independence, like notElementary), correcting v2's unjustified
> unconditional claim; correct ADR line 232 and the mis-attributed
> hyp_real failure-site row; record option 2 (a generic-to-special
> transfer theorem making integral answers unconditional) as a follow-up
> ADR, with 1/((x − σ₀)(x − c₀)) at κ c₀ = log 2 as its first test.
> Bring the changed Hyp/C-S1 texts for sign-off. Then re-estimate S2b-C,
> splitting it (C1: notElementary half, C-D16's sibling, the
> irreducibility lemma; C2: integral half and the headline), each with
> its own checkpoint and trigger.

**The changed texts, for sign-off** (in `notes/decisions/0051-draft/v3.4/Draft.lean`, branch `s2b-c`):
- **C-D4 `ResultE.Hyp`:**
  - `ranGen` and `ranGenW`: the `if isIntegral r` split is removed. Every answer needs `κ'` on `FQ(k+J)` extending `κ`, consistent with the ledger, with `CertInA` at `σ.map κ'`. This is v2's `notElementary` branch, now for all answers.
  - `ranRel`: the `κ'` clause (consistent with the ledger without `σ_j`'s entry, equal to `s` on every other symbol) is no longer guarded by "some part is `notElementary`". It is required for every answer.
  - The docstring records the correction and the example.
- **C-S1 `hyp_real`:** it now claims only `viaP`, `ranAbs` and `ranAbsW` at real values. `hcase` gives `False` for `ranGen`, `ranGenW` and `ranRel`; before, it gave their `integral` answers. The docstring records why, and that a follow-up ADR's transfer theorem would restore it.
- **C-S8 `hyp_nonvacuous`:** extended to every `ranGen`/`ranGenW`/`ranRel` answer (`hne` is `True` on them). `integral` answers are conditional now too, so checklist item 10 applies to them.
- **`mutants.json`:**
  - M19 (a rerouted witness certificate becoming `ranGen`) is re-attributed from `hyp_real` to `hyp_nonvacuous`, since `hyp_real` no longer covers `ranGen`. `CertInA` in `L` itself is false for multi-piece splits, while C-S8 claims some structure satisfies it.
  - M20 (`ranAbsW` to `ranAbs`) stays with `hyp_real`.
- **Unchanged:** `Holds` (C-D4's meaning), C-S2, C-S3, C-S3b, C-S7.

**Checks:**
- **The draft:** `lean Draft.lean` against `adr55-amendSp`'s build with S2b-R's modules overlaid (`~/scratch/s2br/out`) gives rc=0, 0 errors and 27 `sorry`, as before the change.
- **Failure sites:** `check_failure_sites.py … --section "v3.11 The lead's decisions on the v3.3 re-review" --draft notes/decisions/0051-draft/v3.4/Draft.lean --root <amendSp's Risch with S2b-R's Risch/S2b files>` gives 38 ok and 1 FAIL. The corrected row passes. The FAIL is the N-5 row ("an absolute log entry in a relation"), which names only `relCert_sound`: S2b-R moved it from the draft into `Risch/`, so the row now "names no theorem/lemma of the draft". That is a consequence of the move, not of this change.

**Corrections to this ADR:**
- §"Option (a)" (line 232), "an equality maps under every differential homomorphism", is annotated: it holds only for a reading that is a homomorphism on the certificate's data, `κ'`, not `ψ`.
- v3.4's failure-site row "an `integral` answer's specialization undefined at real parameter values → `hyp_real`" is replaced: the certificate unreadable at real values (the example) → `integrateE_sound` (`Hyp` carries `κ'`), `hyp_nonvacuous`.
- Earlier versions' tables and check outputs are kept as history.

**Follow-up ADR (recorded, not reserved):** a generic-to-special transfer theorem making `integral` answers of `ranGen`, `ranGenW` and `ranRel` unconditional (option 2; size unknown, likely 800–2,500 or more). Its first test: `1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`, where the claim (`−1/(x − log 2)`) is true but the certificate is not read.

**S2b-C re-estimated and split (proposal, for sign-off with the texts):**

| stage | content | moved | estimate (new) | checkpoint | trigger |
|---|---|---|---|---|---|
| **S2b-C1** | `ranRel`'s `notElementary` half, the spike's chain:<br>• N1, N3–N5 (~120 from the spike);<br>• the irreducibility lemma H and `isPowQ`'s completeness H′ (210–450);<br>• the ψ-walk N6 (150–400);<br>• C-D16's sibling over the subfield generated by `{c_w : w ≠ v}`, with "constants in the image come from the base", and `hcR` (option (b), 210–450);<br>• N8–N13 (500–1,140) | C-D1–C-D4 (`Risch.TB` block, C-D17, `Meaning`, as needed), ~400 | 1,450–3,150 | ~1,100 | 3,150 |
| **S2b-C2** | the `integral` halves through `κ'` (`ranGen`, `ranGenW`, `ranRel`; the parts' certificates map under the homomorphism `κ'`), C-S1 on `viaP`, `ranAbs`, `ranAbsW`, C-S8 extended (non-vacuity for `integral` answers), C-S3, C-S3b, C-S7's assembly, C-S2 (the headline on `S2bInR`), ADR 0052 R2(b)'s guards | the rest of C's ~725 | 1,500–3,500 | ~1,200 | 3,500 |

The total is 2,950–6,650 new lines, against v3.5's 1,700–3,750 (trigger 3,025). The rise comes from the `notElementary` chain, which v3.5 counted inside C-S7's +440–1,000. Option 3 keeps C2 near v3.5's size, because `κ'` makes the `integral` transfer a homomorphism argument. C1 goes first, since C2's C-S7 assembles C1's branch.

### The lead's sign-off of the S2b-C texts and split (2026-12-03), verbatim

> Signed off: C-D4 ResultE.Hyp (κ′ for every ranGen/ranGenW/ranRel
> answer), C-S1 hyp_real (viaP, ranAbs, ranAbsW only), C-S8
> hyp_nonvacuous (extended to every ranGen/ranGenW/ranRel answer), M19
> re-attributed to hyp_nonvacuous; the split C1 (1,450–3,150; checkpoint
> ~1,100, trigger 3,150) then C2 (1,500–3,500; ~1,200 / 3,500). Fix the
> N-5 failure-site row to name relCert_sound in Risch/. Reserve the
> follow-up ADR (the generic-to-special transfer theorem) on main. Start
> C1 after the queued gates.

**The N-5 row, fixed.** It now names `relCert_sound` with its place in `Risch/` (`Risch/S2b/RelSound.lean`), together with the draft theorem that consumes it, `integrateE_sound`. The checker's rule 1 still needs one theorem declared in the draft. The command was `check_failure_sites.py … --section "v3.11 The lead's decisions on the v3.3 re-review" --draft notes/decisions/0051-draft/v3.4/Draft.lean --root <amendSp's Risch with S2b-R's files>`, and it reported "failure-site check passed (39 rows, …)", rc=0.

### S2b-C1 build note (2026-12-03): done under the trigger

**Raw count:** **1,665** new lines, plus 162 moved verbatim, which are not counted. The estimate was 1,450–3,150, the checkpoint ~1,100 (passed at ~1,081, with a projection of 1,550–1,900), and the trigger 3,150. Commits `7d0fe485` through `653766ea` (sub-agent) on `s2b-c1-work`, merged into `s2b-c`; the build is green (5,536 jobs).

**Moved:** C-D1 `RefuseE`, C-D2 `ResultE` and C-D4 (section `Meaning`, with `Hyp` as amended at S2b-C) moved verbatim to `Risch/S2b/Meaning.lean`. C-D3 (`integrateE`) stays in the draft, because it reads amendment S′'s `freeE`/`outSpanAt`; it moves with S2b-P.

**Proved:**
- the spike's chain N1–N13, with no `sorry`: the ψ-walk, the descent over `FQ.otherSub`, `s_j^p = κ'(β)`, the split identity, `Φ : F → L`, generation, and the constant-extension transfer;
- the irreducibility lemma and `isPowQ`'s completeness;
- C-D16's sibling and "constants in the image come from the base";
- the assembled `ranRel_notElementary_sound`.

The files are `Risch/S2b/{Irr,RelFreeC,RanRelWalk,ConstExt,RanRelParts,RanRel}.lean`.

**The finding, and the lead's decision (a):** `relRoute` did not check `c.hasW`. A witness certificate could reach the relation route, both directly and through the zero-log hook. `ranRel`'s `Hyp` has no `WitExt`, so the chain could not cover that case. The lead's decision, verbatim:

> Decision (a): relRoute refuses (notFree) when c.hasW is true, until
> S2b-W (in scope no witness certificate reaches the relation route,
> since S2bInR excludes every input producing one); hW then follows from
> the run; record the change and a guard. Signed off: FQ.otherSub with
> FQ.otherRing and evF (⊆ FQ.freeSub), towerFreeOfVar_subOther,
> cst_mem_range_mapRH and isRegular_descendTo, irrCheck_sound and
> isPowQ_complete (with 0 < p), not_anyConst_of_constExt ([CharZero F]),
> ranRel_notElementary_sound. Merge s2b-c1-work into s2b-c, draft C1's
> statement-check additions for sign-off, then C2.

**The change** (in the draft's C-D3; `integrateE` is still in the draft):
- `relRoute` begins `if !kummer || c.hasW then .refused .notFree`, and the docstring records why.
- The guard `relRoute_hasW` (draft, proved by `simp`) shows that, for any parameters, proposer and `kummer`, `relRoute` answers `refused notFree` on a certificate with `c.hasW = true`. C2's C-S7 uses it to discharge `ranRel_notElementary_sound`'s `hW`.
- **Checks:**
  - the draft, through the overlay (`~/scratch/s2bc-draftcheck.sh`, `EXTRA=Meaning`), gives 0 errors and 27 `sorry`, as before;
  - negative control: a copy without `|| c.hasW` fails at the guard with "unsolved goals" (1 error).

**Tests (`Test/S2bC1.lean`, about 17 s):**
- sanity rows for `otherSub`;
- `irrCheck` and `isPowQ` rows (β = 0, β = 1, a square, an unlucky point, `−1` as a cube and as a square);
- an end-to-end path on `eS = √2·e^{x²}`, through `towerBuilderFQ` and the real `dyn` over `FQ 3`: no witness, no descent, all four checks pass at `p = 2`, and the parts are `[integral, notElementary]`;
- negative controls: perturbed candidates fail, and a copy with 4 flipped guards fails at each.

**Statement-check additions (for sign-off):**
- **`notes/decisions/0051-draft/v3.4/SignedC1.lean`:** the seven new theorems' signed text, from the repository at `653766ea`.
- **`scripts/gen_s2b_statements.py`:**
  - pins `RefuseE`, `ResultE` (`#same_inductive`), and `LedgerInAψ`, `LedgerInA`, `InSpec`, `WitExt`, `ResultE.Holds`, `isIntegral`, `ResultE.Hyp`, `FQ.otherSub`, `evF`, `FQ.otherRing` (`rfl`), from the repository;
  - pins the seven theorems from SignedC1.lean; `not_anyConst_of_constExt`'s copy is proved by a direct application, because `apply` left `C` unresolved.
- **`Test/S2bStatements.lean`:** regenerated; it compiles with 0 errors.
- **`scripts/test_s2b_statements.py`:** 10 perturbations:
  - `Hyp`'s `ranRel` `κ'` clause changed;
  - `otherSub` generated by `c_v` instead;
  - `evF` sending every variable to `c₀`;
  - `otherRing` without the variables;
  - `isPowQ_complete` and `irrCheck_sound` without `0 < p`;
  - the sibling without `c_v ∉ F₀`;
  - `not_anyConst_of_constExt` without generation;
  - `ranRel_notElementary_sound` without `hW`, and without `hirr`.
- **`notes/lemma-map.md`:** row RISCH-0051-15.
- **The perturbation run:** "S2bStatements negative control passed (2 positive, 112 negative controls)", exit 0.
- **One anchor changed in an already-signed perturbation.** S2b-R's "C-D16 without the tower check" now also includes the next line (`∃ T₀ : TowerK (FQ.freeSub m v) n,`). The sibling repeats the binder line word for word, so the old anchor occurred twice. The perturbation itself, dropping `hT`, is the same.

**Stop conditions:** the witness gap was decided as (a). Otherwise none: the moved definitions compile verbatim, nothing depends on amendment S′'s library, no pinned statement changed, and no constant is read as a rational.

**Checks** (the sub-agent's run on its branch):
- `lake build` passes, and `check_imports.py` passes (1,503 files).
- The statement checks compile, and their negative controls pass (102 before these additions).
- The draft compiles: 27 `sorry` before and after.
- `#print axioms` on all 41 new theorems gives only `propext`, `Classical.choice`, `Quot.sound`.

### The lead's sign-off of C1's package and the decision on C2's dependency (2026-12-03), verbatim

> Signed off: C1's statement-check package (cc48c25a: relRoute refusing
> when c.hasW, with the relRoute_hasW guard; SignedC1.lean from
> 653766ea; the generator's pins; 10 new perturbations, 112 negative
> controls; S2b-R's perturbation pattern narrowed to match once;
> lemma-map row RISCH-0051-15). Conflict: option 1, amended S′ merge
> condition: merge Point.lean and the Interface.lean change now, keeping
> PointExists.lean and ptDyn for S2b-P; first verify mechanically that
> nothing merged depends on sorry (CI grep, #print axioms on the
> builder's definitions and theorems); if the builder's searchPt fallback
> needs C-S9c, merge only the point layer and keep the fallback with
> PointExists.lean. Move the headline C-S2 to S2b-P. Then C2: integrateE
> moved, C-S7 for any pp, C-S1, C-S8, C-S3, C-S3b.

**Carried out:**
- `searchPt`'s fallback needs C-S9c, so only the point layer merges: branch `adr55-pointlayer`, whose record is in ADR 0055 § "Amendment S′'s point layer, merged ahead of C-S9c". The fallback stays with `PointExists.lean`.
- The mechanical check:
  - the CI grep is clean;
  - an axiom scan of all 2,509 declarations under `Risch.TB` finds none outside `propext`, `Classical.choice`, `Quot.sound`;
  - the same scan on `adr55-amendSp` flags 43 (`sorryAx`).
- **Stages now:**
  - **C2:** `integrateE` (C-D3) moved, C-S7 for any `pp`, C-S1, C-S8, C-S3, C-S3b;
  - **S2b-P:** C-S9c, `searchPt`'s fallback, `ptDyn` and the headline C-S2.

### S2b-C2's scoping stop and the lead's decisions (2026-12-03)

**What C2's scoping found** (the sub-agent stopped before writing Lean; branch `s2b-c2-work` holds only the merge with `adr55-pointlayer`):
1. **C-S7's `ranAbsW`/`ranGenW` cases need S2b-W's material.**
   - `runCert` answered them whenever `c.hasW`, and `WitExt` is met with `L' = L`.
   - Every realization theorem in `Risch/` assumes `c.hasW = false`: `repOfC_sound`, `repOfC_specialize_full`, the `Spec2` walks, `Absorbed`, C1's walk.
   - The same gap reached C-S1 (`ranAbsW`'s `Hyp` at real values; M20) and C-S8 for `ranGenW`.
2. **C-S1 could not move as signed.** It was stated over `runE`, whose `relDyn` and `zrDyn` are `sorry` in the draft (S2b-W's), and whose `ptDyn` is S2b-P's.
3. **A risk in C-S3b, not shown false.** Where `repOfS` succeeds on a tower with an exp step, `integrateC` falls through to ADR 0055's builder, while `integrateE` answers `viaP`. C-S3b then needs the builder never to give a log tower there, or both runs to answer the same kind.

**The lead's decisions, verbatim:**

> Decisions for C2: (1) Finding 1 option (a): runCert refuses (notFree)
> when c.hasW is true, until S2b-W (S2bInR excludes every input
> producing a witness certificate, so no completeness is lost), with a
> guard as for relRoute; re-attribute M19/M20 to it; signed off as a
> change to integrateE's body. (2) Finding 2 option (i): restate C-S1
> for any P, rel, zr and pp with kummer := true (signed off; strictly
> stronger). (3) Finding 3: before the proof, a short read-only spike
> and a corpus measurement of integrateC against integrateE on inputs
> where repOfS succeeds on a tower with an exp step: do the builder and
> repOfS ever give answers of different kinds? Report before committing
> to C-S3b's proof. Then continue C2 with the routine parts.

**Carried out in the draft** (`notes/decisions/0051-draft/v3.4/Draft.lean`):
- **(1)** `runCert` begins `if c.hasW then .refused .notFree else …`. The `ranAbsW`/`ranGenW` branches stay, for S2b-W.
  - The guard `runCert_hasW` (proved by `simp`): for any `P`, `pp`, `rep`, `e₀` and `onNotFree`, `runCert` refuses a certificate with `c.hasW = true`.
  - `mutants.json`: M19 and M20 ("hasW ignored", with and without a descent) are re-attributed to `runCert_hasW`. Their mutated branch is now unreachable. A new mutant, deleting the refusal, is caught by `runCert_hasW`'s proof failing (a compile failure, which the shared harness does not count as a `#guard` failure). It is recorded here for S2b-S's mutation run.
- **(2)** C-S1 `hyp_real` is now stated over `integrateE P rel zr pp true B rep e₀` for any `P`, `rel`, `zr`, `pp`, `B`; the docstring records why.

**Checks:**
- The draft through the overlay gives 0 errors and 27 `sorry`, as before.
- Negative control: a copy without the `runCert` refusal fails at `runCert_hasW` ("unsolved goals", 1 error).

**(3)** runs next, as a read-only spike with a corpus measurement. C2's routine parts continue alongside it, with C-S3b's proof held until the spike reports.

### S2b-C2 build note (2026-12-03): done under the trigger, except C-S8 (a stated limitation) and C-S3b (held for the spike)

**Raw count:** about **891** new lines in `Risch/` (including about 190 lines of C1's proof prefix, copied into `RanRelInt.lean`), plus 184 lines of tests. About 446 lines were moved verbatim and are not counted. The checkpoint was ~1,200 (not reached) and the trigger 3,500. The sub-agent's commits `c2e325a9` through `4c686eeb` on `s2b-c2-work` fast-forwarded `s2b-c`; the build is green (5,544 jobs).

**Moved verbatim:**
- `Risch/S2b/PointSound.lean`: the draft's `Risch.TB` block (`last_zero_of_not_span`, C-S9a′ `outSpanAt_sound`, `indep_of_prefixes`).
- `Risch/S2b/IntegrateE.lean`:
  - C-D15 and C-D15′;
  - C-D17 without `ptDyn` (`PtProp`, `ptNone`, `ptFuel`, `ledgerFreeAt`, `freeE`, C-S9b, C-S9b′);
  - C-D3 `integrateE` with both witness refusals, and the guards `relRoute_hasW` and `runCert_hasW`;
  - C-D6 `S2bIn` and C-D8a `ExpSound`.
- **Not moved:** C-S9c, `ptDyn`, C-S9d, `runE`, `relDyn`, `zrDyn`, C-S2's pieces, C-S3b, C-S8.

**Draft edits (signed off by the lead, 2026-12-03):** the draft now imports `Risch/S2b/Run.lean`. Its own copies of Part B's sections were replaced by "moved" comments, and the stale `ExpOps` was dropped:
- `ExpStep`;
- `Tower`'s definitions;
- `Real`;
- `Ops`.

**Proved:**
- **C-S7 `integrateE_sound`** (`IntegrateESound.lean`), case by case, for any `pp`. `integrateE_origin` (`HypReal.lean`) shows that no `ranAbsW`/`ranGenW` answer is given, and that every `ranAbs`/`ranGen`/`ranRel` answer has `c.hasW = false`.
- **C-S1 `hyp_real`** as restated. Its hypothesis `hs : S2bIn e₀` turns out unused.
- **C-S3 `integrateE_conservative`.**
- **`ranRel_integral_sound`** (`RanRelInt.lean`; new, signed off by the lead 2026-12-03): the `integral` sibling of C1's theorem. The tower is regular because its `p ≥ 2` parts are all `integral`. C1's map `ρ₀` is extended to `ψ` along `κ'` (`extend_mapF`), each part's certificate is read there, and the results are summed.

**C-S8 `hyp_nonvacuous`: a stated limitation.** The lead's decision, verbatim:

> C-S8: accepted as a stated limitation: record in ADR 0051 (and later
> the README's status) that conditional answers are sound but their
> non-vacuity is not proved (a Schanuel-type obstacle at real values; a
> formal model estimated at 1,000–2,500 lines); keep hyp_nonvacuous as a
> stated, unproved goal, listed with the transfer-theorem follow-up ADR
> for a later strengthening milestone.

**Recorded.** S2b's conditional answers (`ranGen` and `ranRel`, `integral` and `notElementary` alike, since option 3) are **sound** (C-S7), but their **non-vacuity is not proved**. A model of `Hyp` needs all three of these together:
- algebraically independent symbol values (`κ'` a field hom; at real values a Schanuel-type obstacle);
- an exp-log structure whose `A` is closed under every `genE` scale (roots of every generator: an infinite algebraic extension);
- TB's walk in the converse direction, so that `e₀` is defined there.

The estimate is 1,000–2,500 lines.
- `hyp_nonvacuous` stays a stated, unproved goal in the draft.
- It is listed with ADR 0061 (the generic-to-special transfer) for a later strengthening milestone.
- The README's status will say this when S2b lands.

**Rule-11 slip:** the sub-agent started a background waiter that looped on `pgrep -f`, and stopped it itself within seconds (TaskStop). It killed nothing; I checked that no such loop remains. The lead asked for the hook to refuse this (R6, branch `hook-pgrep-loop`, for sign-off).

**Tests (`Test/S2bC2.lean`, 40 s, 4.8 GB):** `integrateE` end to end through `towerBuilderFQ` with the real `dyn`.
- **Answers of every route:**
  - `viaP`, integral and notElementary;
  - `gen`, integral and notElementary;
  - `rel integral` on `eZ` and `e4`, and `rel notElementary` on `eS`, with both `ptNone` and `ptFuel 64`.
- **The witness refusal:** the witness input is refused, and both guards are applied.
- **C-S3:** its kind agreement with `integrateP` (3 inputs; with 7, one evaluation took 530 s, over the 300 s limit).
- **C-S7** instantiated at `dyn_sound`.
- **Negative controls:** `kummer := false`, a forging proposer, an empty proposer. A copy with 5 flipped `#guard`s fails at all 5.

**Checks:**
- `lake build` passes (5,544 jobs), and `check_imports.py` passes (1,511 files).
- The draft gives 0 errors, with 27 `sorry` before and **24** after. It is compiled against this branch's build plus `adr55-amendSp`'s `PointExists.lean` (`~/scratch/s2bc2/draftcheck_after.sh`).
- `#print axioms` on all 27 new declarations gives only `propext`, `Classical.choice`, `Quot.sound`.

**Statement-check additions (for sign-off):**
- **`notes/decisions/0051-draft/v3.4/SignedC2.lean`:** the eleven theorems' signed text. Ten are verbatim from the draft at `3f4cbe34`; `ranRel_integral_sound` is from the repository at `4c686eeb`.
- **`notes/decisions/0051-draft/v3.4/SignedB.lean`:** C2's draft edit removed the sections holding `realizationK_exists_exp` and `WeakNormEvXG.check_ofQ`. The generator pins both, so their signed text is kept here, verbatim from `3f4cbe34`, and the generator falls back to it.
- **`scripts/gen_s2b_statements.py`:**
  - pins `zeroLogs`, `ZeroRebuild`, `zrNone`, `PtProp`, `ptNone`, `ptFuel`, `ledgerFreeAt`, `freeE`, `integrateE`, `S2bIn` and `ExpSound` from the repository (`rfl`);
  - pins the eleven theorems from SignedC2.lean with `#same_type`, which identifies universe parameters (`indep_of_prefixes` is `Type*`-polymorphic);
  - `last_zero_of_not_span`'s copy is proved by a direct application.
- **`Test/S2bStatements.lean`:** regenerated; it compiles with 0 errors.
- **`scripts/test_s2b_statements.py`:** 9 perturbations:
  - `runCert` without the witness refusal;
  - `relRoute` without it;
  - `freeE` without the per-entry points;
  - `zeroLogs` taking every log entry;
  - C-S7 at `kummer := false` only;
  - C-S7 without B-S1;
  - C-S1 over `kummer := false`;
  - C-S3 without the log tower;
  - `ranRel_integral_sound` with its all-`integral` hypothesis weakened.
- **`notes/lemma-map.md`:** row RISCH-0051-16, with the stated limitation.
- **The perturbation run:** "S2bStatements negative control passed (2 positive, 121 negative controls)", exit 0.
- **One anchor changed in an already-signed perturbation.** C1's "ranRel_notElementary_sound without hW" now also includes the next line (`… (pt : ℕ → ℚ)`). `ranRel_integral_sound` repeats its first line word for word, so the old anchor occurred twice. The perturbation itself is the same.

### C-S3b: the spike and the lead's decision (2026-12-03)

**The spike** (`spike/s2bc3b`; report verbatim at `notes/decisions/0051-draft/s2bc3b-spike/REPORT.md`, `--compare` identical, 82 lines):
- **Analysis:** the two runs differ only where ADR 0044's producer succeeds with an exp step. There the builder's first pass mirrors `buildS`, so its descent keeps the exp step and `integrateC` answers `toS2b`, never `ranAbs`/`ranGen`.
- **Measurement:** 3,294 corpus terms and 68 constructed inputs. Of the 326 risky corpus inputs, 304 ran to the end, all `toS2b`, with no tower-shape difference and no kind mismatch. Of the 47 constructed risky inputs, 46 gave `toS2b`; one timed out.
- **Verdict:** C-S3b looks true.
- **Proof routes:** (A) a simulation lemma, about 1,000–1,500 lines; (B) an extra hypothesis; (C) a run change.

**The lead's decision, verbatim:**

> Decision on C-S3b: (B). C-S3b takes the hypothesis that wherever ADR
> 0044's producer succeeds, its tower is a log tower (signed off as an
> amended statement), with the measured case recorded as known debt: the
> spike's simulation lemma (A), ~1,000–1,500 lines, listed with ADR 0061
> and C-S8 for the later strengthening milestone. Add a permanent guard:
> ~20 risky inputs from different families (producer succeeds with an
> exp step) run through integrateC and integrateE, checking they never
> disagree in kind. Bring C-S3b's amended text with C2's package.

**In the draft:**
- C-S3b `integrateE_conservative_builder` gains `hlog : ∀ (c : RepCertK) (o : RepOutK (FQ k)), buildS e₀ = some c → repOfS e₀ c = .ok o → logTowerB o.T = true`, and its docstring records why.
- The draft through `~/scratch/s2bc/draftcheck_c2.sh` gives 0 errors and 24 `sorry`.

**The strengthening milestone (later):**
- ADR 0061, the generic-to-special transfer, so that `integral` answers become unconditional again;
- C-S8 `hyp_nonvacuous`, non-vacuity, estimated at 1,000–2,500 lines;
- C-S3b's simulation lemma, which drops `hlog`, estimated at 1,000–1,500 lines.

C-S3b's proof, the guard (about 20 risky inputs) and the known-debt entry are being built on `s2b-c2-work`. Its pins come with C2's package.

### The lead's sign-off of C2's package, hook R6 and C-S3b's amended text (2026-12-03), verbatim

> Signed off: C2's statement-check package (a130fae7: SignedC2.lean and
> SignedB.lean from 3f4cbe34; the generator's pins incl. integrateE with
> both witness refusals; 9 new perturbations, 121 negative controls;
> C1's "without hW" pattern widened; lemma-map row RISCH-0051-16); hook
> R6 (hook-pgrep-loop at c415ee00, with the flipped expectation and
> CLAUDE.md rule 11's three lines); and C-S3b's amended text (hlog, with
> the measured case as known debt). Gate hook-pgrep-loop and run
> install_user_hook.py immediately after it merges, before any session's
> next preflight. Add C-S3b's pin and perturbations to C2's package when
> its proof and guard land, then gate s2b-c.

**Next:** `hook-pgrep-loop`'s gate, chained with `install_user_hook.py` and its `--check`, is queued behind the point layer's gate. C-S3b's pin follows its proof.

### C-S3b built, and its statement-check additions (2026-12-03)

**C-S3b `integrateE_conservative_builder`, as amended with `hlog`:** moved verbatim to `Risch/S2b/Conservative.lean` with `kindN` and `ResultE.kind`, and proved from `hlog` alone (sub-agent commits `1d3d525f`, `02e41c9d`, `c6db4a41`, merged into `s2b-c`). The proof:
1. `integrateC` answering `ranAbs`/`ranGen` means its producer route refused.
2. With `hlog`, `integrateE` then does not answer `viaP`.
3. Both runs use the same builder certificate.
4. `rischK₀E_log`, with `hag`, gives the same kind.

The draft is down to 23 `sorry`.

**The guard (`Test/S2bC3b.lean`, 123 s, 4.7 GB):** 23 risky inputs from the spike: Rubi chapters 2 and 3, the corpus families, and constructed inputs. Each checks three things:
- the producer succeeds with an exp step;
- `integrateC` answers `toS2b`;
- `integrateC` and `integrateE` never disagree in kind.

A copy with two expectations flipped fails at exactly those two lines.

**Known debt 40** (numbered 38 on the branch; renumbered at the merges with main, whose 38 and 39 are ADR 0060's `checkMaxAt` and F1's Zassenhaus recombination): `hlog`'s simulation lemma, with the measurement and the estimate.

**The lead's sign-off of the timeout fix and the order, verbatim:**

> Signed off: 8e448dee (test_s2b_statements.py compiling 2 at a time
> with --jobs, index-prefixed directories, no control changed), plus a
> LIMITS entry for test_s2b_statements.py of 1,200 s (~4× its 295 s
> solo time) with run_selftests.py's self-test case. Order: gate
> s2b-stmt-parallel, re-run the point-layer gate, then gate s2b-c with
> C-S3b's additions (hlog's amended text, the kindN/ResultE.kind/C-S3b
> pins, the three perturbations).

**Statement-check additions:**
- **`SignedC2.lean`:** gains C-S3b's amended text, from the draft at `f5724cee`.
- **The generator:** pins `kindN` and `ResultE.kind` from the repository, and C-S3b from `SignedC2.lean`.
- **Three perturbations:**
  - C-S3b without `hlog`;
  - `kindN` merging `integral` and `notElementary`;
  - `ResultE.kind` without the witness answers.
- **Results:** `Test/S2bStatements.lean` compiles with 0 errors. The perturbation script reports "S2bStatements negative control passed (2 positive, 124 negative controls)", exit 0.

### S2b-C merged; S2b-P reordered, scoped and split (2026-12-07)

**S2b-C merged** to `main` (gate merge `cf1000e0`, pushed as `3f1dea84`; record
`notes/ci-runs/cf1000e0b7ffa3fafe90467cf79546cb61874e5e.md`, passed in 1h02m34s, Busy "no").

**The lead's reorder and scoping request, verbatim:**

> S2b-C merged. Reorder: do S2b-P (with amendment S′ and C-S9c's proof;
> the headline C-S2 integrateE_completeOn over ptDyn) next, then S2b-S (the
> final statement check), so the headline lands first; S2b-W follows as an
> extension (its scope lies outside S2bInR, so the headline doesn't need
> it). Start S2b-P with a short read-only scoping pass of C-S9c's proof
> (Schur's exists_prime_gt_dvd_eval for the one-variable step, the
> several-variable line argument, R-1's size-bounded fuel already on main),
> with an estimate and trigger; stop for my decision before building.

**C-S9c's scoping (summary).** On `main` already: K0-P1 `exists_prime_gt_dvd_eval`
(`Risch/NumField/Schur.lean`), the soundness direction of the point computation (`evalSP_eq`,
`evPt_denK`, `evalAt_spec`, `expVecs_spec`, `spanQS_none_iff`), `toFrac`'s injectivity, `npowB_eq`,
`zpowB_eq`. Missing: P2 `ptEnum` onto the finitely supported integer points (60–150); P3 the
completeness of the computation at a good point, including `cbase`'s and `multB`'s fuel and the
converse of `expVecs_spec` (450–1,000); P4 the factorization of the representatives over the UFD
`MvPolynomial (Fin (k+1)) ℤ` and injectivity of the exponent map modulo `±1` (300–700); P5+P6 a good
point (500–1,200); the assembly (200–450). **C-S9c: 1,500–3,500.** P6 by a fiber argument instead
of v3.8's line argument: for each nonconstant irreducible factor `P`, a variable `v` with
`deg_v P > 0` (`finSuccEquiv`), Gauss's lemma, cleared Bézout identities `A·P + B·Q = D(w)` (with
`Q` each other factor and `∂_v P`), `w` by `MvPolynomial.funext`, Schur on `P(w, t)` past every
`D(w)`, one Taylor step (`Polynomial.binomExpansion`) for valuation 1, then CRT modulo the `q_P²`
(`Nat.chineseRemainderOfList`) and a last `funext` step keeping every value defined and nonzero.

**The lead's decisions on C-S9c, verbatim:**

> Decisions for S2b-P: (1) the fiber argument for P6 approved (per-factor
> variable via finSuccEquiv, Gauss's lemma, cleared Bézout identities with
> integral A, B so q | P(w,t) and P′(w,t) or Q(w,t) forces q | D(w), w by
> MvPolynomial.funext, Schur, the Taylor step, CRT mod q_P²). (2) C-S9c:
> checkpoint ~1,200 (after P3, P4), trigger 3,500. (3) Order: first the
> hasW spike (prove or refute that on S2bInR the builder never gives a
> certificate with c.hasW, with a corpus check; if it fails, stop: S2b-W
> returns before the headline); then a read-only scoping of C-S2 and
> C-S9d with estimates, proposing a split if S2b-P's total is too large;
> then C-S9c's build.

**The hasW spike.** The builder creates a witness generator at one site (`Risch/TB/Builder.lean`,
the log step's split, lines 454–463), only for a position in `splitAt`, which grows only through
`rescaleS`, requested from the exp step (line 370) when an exp argument has a fractional coefficient
on a log generator. On `S2bInR` this cannot happen (the residue argument: an exp argument is in
`K(x)` plus constants, a log argument is `ρ(x)·Π tᵢ^{nᵢ}` times a constant; a relation
`Dv = Σ rⱼ Dθⱼ + Σ sᵢ Daᵢ` leaves `Σ rⱼ ρⱼ′/ρⱼ` a derivative in `K(x)`, so by ADR 0006's K4
(`logDeriv_isDeriv_iffK`) on the trivial tower it is `0`, and the independence of `T.w` gives
`rⱼ = 0`). Measured (builder only, over `FQ 0`): 19 hand-written in-scope inputs (shared and
repeated log factors) and 10 of 11 constructed fractional-coefficient inputs (`θ + log x + eˣ` with
`θ = log(x²e^{2x})`, and others) give no witness certificate; the control `eW` (outside `S2bInR`)
gives one. The eleventh, `log((x+1)(x+2)e^{2x}) + log(x+1) + log(x+2) + eˣ`, gives no answer within
50 min (a single builder pass; recorded with known debt 23). The corpus check (the 3,362 translated
exp/log corpus entries of the C-S3b spike): 933 answered at the report, 392 of them with `sfIn` and
no log in an exp argument, none with a witness certificate; final counts follow when the run ends.

**C-S2 and C-S9d's scoping (summary).** On `S2bInR`: the builder succeeds and its certificate
passes the checker (the interface's `complete`, `checked`); the witness-certificate lemma
(600–1,350: the structure 150–350, the shapes 300–700, the algebra by K4 150–300); with a descent
`ranAbs`; without one, `freeE` passes by C-S9d (120–280) from a new **free-ledger lemma** (the
builder's ledger is free on `S2bInR`, from its per-entry decisions under S′; 600–1,500); each answer
is decided by `dyn_total`; `refused_meaning` from totality and the builder's own field; soundness is
C-S7. Assembly 150–400. `runE` calls `relDyn` and `zrDyn`, which are `sorry` in the draft: in scope
neither is reached, and any body is sound. **Open question:** whether known debt 27's re-basing
fallback is reachable on `S2bInR` without a split (if so, the free-ledger lemma fails there).

**The lead's decisions on the split, verbatim:**

> Decisions: (1) split approved: S2b-P1 (merge S′, C-S9c, ptDyn, C-S9d;
> checkpoint ~1,200 after P3/P4, trigger 4,000) and S2b-P2 (the
> witness-certificate lemma, the free-ledger lemma, placeholder bodies,
> C-S2; checkpoint ~1,000 after the witness lemma, trigger 3,300). (2)
> Signed off: placeholder bodies relDyn (no relation candidates) and
> zrDyn = zrNone; record in the ADR that they are placeholders pending the
> notFree ADR and S2b-W. (3) Settle the debt 27 question now, in parallel
> with P1, timeboxed to half a day: read bstep's re-basing branch and run
> traced exp-constant probes (positions charged twice). If the fallback is
> reachable in S2bInR without a split, stop and report with options
> (narrow the scope, or fix debt 27 first). Record the split in the stage
> table; start P1.

**Placeholders (signed off 2026-12-07).** `relDyn` is `fun _ _ _ => []` (no relation candidates)
and `zrDyn` is `zrNone`. They are placeholders: `relDyn`'s body is the `notFree` ADR's, and
`zrDyn`'s is S2b-W's. Until then the headline's run refuses `notFree` wherever it would need a
relation or a zero-log rebuild, which in `S2bInR` it never does (C-S2's proof obligation).

### Known debt 27 reached in `S2bInR`; the narrowed scope (2026-12-07)

**The spike** (`notes/reviews/2026-12-07-s2bp-debt27-spike.md`, verbatim, `--compare` identical):
the builder's re-basing fallback is reachable in `S2bInR` without a split. C′ =
`exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)` over `FQ 0` passes `sfIn`, has no log, and is in
`InTransClass` (by hand); the builder gives a 4-entry non-free ledger without a descent, and
`integrateE` refuses `notFree` with every proposer (confirmed by the main session). So C-S2 was
false on `S2bInR` as stated. Mechanism: an x-free exp inside an x-dependent exp's argument (the
genE constant's `try1` flips after a later `rescaleE`). Known debt 27 extended.

**The lead's decision, verbatim:**

> Decision: option 3. Narrow S2bInR with "no x-free exp inside an
> x-dependent exp's argument" so the headline lands; fix debt 27 later
> (ADR 0055 amendment, own scoping) to widen it back. First measure the
> corpus entries excluded, with and without a front-end normalization in
> integrateE that splits x-free summands out of exp arguments
> (exp(a + b) → exp(a)·exp(b), b x-free), and propose whichever keeps more
> in scope; bring the narrowed predicate (and the normalization, if
> chosen) for sign-off. The free-ledger lemma in P2 must prove the fallback
> unreachable under the narrowed scope; put P2's checkpoint right after it.
> Add the counterexample as a permanent guard and extend known debt 27's
> text with this in-scope mechanism. Fix scripts/extract_subagent_report.py
> to handle data-flow-records explicitly after inspecting what they hold,
> still failing loudly on unknown types, with a self-test reproducing this
> transcript (trust base, for sign-off), then extract and save this
> report. Resume P1.

**Measured:** of the 945 corpus entries in the earlier scope (`sfIn`, no log in an exp argument;
a Python port of `sfIn` and `expArgHasLog`, matching Lean on all 985 entries with Lean results),
the narrowing excludes 0 without the normalization and 0 with it. No normalization proposed.

**The lead's sign-off, verbatim:**

> Signed off: expArgHasXFreeExp and the narrowed S2bInR (no
> normalization; 0 corpus entries excluded either way), with its six
> sanity tests as guards; scripts/extract_subagent_report.py's strict
> data-flow-records handling (74a7a792) with its self-test. Run
> Test/S2bP.lean once the build finishes. In the background, probe a few
> in-scope inputs with an x-free exp inside a log's argument (e.g.
> log(x·e²), log((x+1)·e)·exp(x)) with the re-basing fallback traced; if
> any reaches it, stop and report. Use up to 8 jobs for builds when no gate
> holds the lock. Continue P5 and P6.

`expArgHasLog`, `expArgHasXFreeExp` and the narrowed `S2bInR` are moved verbatim from the draft to
`Risch/S2b/IntegrateE.lean` (S2b-P). P2's checkpoint is right after the free-ledger lemma, which must
prove the fallback unreachable under the narrowed scope. Guards: `Test/S2bP.lean` (C′ and the six
sanity tests).

### S2b-P1 build note (2026-12-07): done under the trigger; statement-check additions for sign-off

**Built** (branch `s2b-p`): amendment S′ merged (`67ad69c0`); C-S9c `exists_decPt` proved (ADR 0055's
`Risch/TB/PointExists.lean`, no `sorry`); C-D17d `ptDyn` and C-S9c's lawful form moved verbatim to
`Risch/S2b/PtDyn.lean`; C-S9d `freeE_complete` proved. Each depends on `propext`,
`Classical.choice`, `Quot.sound`. **New lines: about 1,660** against the trigger 4,000 (checkpoint
reported at 830 after P3 and P4).

| part | file | lemma |
|---|---|---|
| P2 | `Risch/TB/PtEnum.lean` | `exists_ptEnum` |
| P3 | `Risch/TB/ExpVecsComplete.lean`, `DecEntryGood.lean` | `expVecs_isSome` (with `cbase_spec`, `prod_multB`), `decEntry_of_good` |
| P4 | `Risch/TB/PointBase.lean` | `exists_factorBase`, `sq_eq_one_of_vals`, `hvc_of_primes` |
| P5 | `Risch/TB/GoodPoint1.lean` | `exists_prime_val_one` (Schur, K0-P1; one Taylor step) |
| P6 | `Risch/TB/GoodPoint2.lean`, `GoodPoint3.lean` | `exists_fiber_prime` (the fiber argument), `exists_goodPoint` (CRT mod `q²`) |
| assembly | `Risch/TB/DecPtAssembly.lean`, `PointExists.lean` | `exists_goodPt`, `exists_decPt` |
| C-S9d | `Risch/S2b/PtDyn.lean` | `freeE_complete` (`no_prefix_rel`, `no_prefix_span`, `relAt_spec`) |

`evalSP_eq`, `evPt`, `evPt_denK`, the coprime-base lemmas, `expVecs_spec` and `mapM_some` moved
verbatim from `Risch/TB/Indep.lean` to `Risch/TB/PointFacts.lean` (below `Interface.lean`; names and
statements unchanged, checked line for line).

**Checks:** `lake build` rc 0; `Test/` files Adr55Point, Adr55Build1, Adr55Statements, S2bStatements,
S2bM, S2bR, S2bC1, S2bC2, S2bC3b, S2bP rc 0; `scripts/test_s2b_statements.py` 2 positive, 130 negative
controls, rc 0; `scripts/test_adr55_statements.py` 68 perturbed copies and 10 perturbed texts rejected,
rc 0; `check_imports.py`, `check_lemma_map.py --text-only` (row RISCH-0051-17), preflight tier 0: passed.

**Statement-check additions (trust base, for the lead's sign-off):** `SignedP1.lean` (C-S9c's lawful
form and C-S9d in their signed text); the generator pins `expArgHasLog`, `expArgHasXFreeExp`, the
narrowed `S2bInR` and `ptDyn` from the repository and the two theorems from `SignedP1.lean`; six new
perturbations. C-S9c itself stays pinned by `Test/Adr55Statements.lean` (amendment S′).

**Probes:** x-free exps inside log arguments, 38 in-scope inputs, no fallback
(`notes/reviews/2026-12-07-s2bp-logarg-probes.md`); not a proof, so S2b-P2's free-ledger lemma
covers them.

**The lead's sign-off of S2b-P1's package (2026-12-07), verbatim:**

> Signed off: SignedP1.lean (C-S9c's lawful form, C-S9d), gen_s2b_statements.py's
> pins (expArgHasLog, expArgHasXFreeExp, narrowed S2bInR, ptDyn; the two
> theorems from SignedP1.lean), the six new perturbations (130 negative
> controls), lemma-map row RISCH-0051-17, and the move into
> Risch/TB/PointFacts.lean. Gate s2b-p as S2b-P1 (amendment S′ with
> C-S9c's proof, per the condition). Then P2, starting with the
> witness-certificate lemma; include the 38 log-argument probe inputs among
> the free-ledger lemma's test cases; P2's checkpoint right after the
> free-ledger lemma.

### S2b-P2: the witness-certificate lemma proved; the free-ledger lemma's scope; the second narrowing (2026-12-07)

**Built** (branch `s2b-p2`): the witness-certificate lemma `buildFQ_noW` (`Risch/S2b/NoWit*.lean`,
about 1,020 lines, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`). On an input in
class with `sfIn` and no log in an exp's argument the builder's certificate has no witness
generator: exp arguments and exp steps' arguments lie in level `0` (`L0Inv`, carried beside TB-S8's
`PInv`), so a span relation's log coefficients vanish (`log_coeffs_zero_of_span`, by the generators'
transcendence), no pass asks for a split (`bpass_noS`), no choice has a split position
(`reached_noS`), and no step pushes a witness (`bpass_noW`).

**The free-ledger lemma, scoped (stopped for the lead).** Its exp half must exclude the re-basing
fallback (known debt 27) across passes. The clean argument (each position's constant part is the
same in every pass, so re-basing only refines the lattice and a position re-based once stays
integral) holds only when no exp's argument contains an x-free exp: with nesting (`exp(e·e/2)`) the
constant part is written in another entry's symbol, whose meaning changes when that entry is re-based.
Eight nested probes (`~/scratch/s2bp/nested/`) were re-based up to three times each without the
fallback: evidence, not a proof. Corpus: 2 of the 945 narrowed-scope entries contain any x-free exp,
none nests an exp in an x-free exp's argument.

**The lead's decision, verbatim:**

> Option 2 approved in principle: narrow S2bInR so no x-free exp's
> argument contains an exp (e.g. e^{e}, exp(e·e/2) excluded). First
> confirm whether sfIn already excludes x-dependent nesting like
> exp(x + eˣ); if not, keep such inputs in scope (extend the predicate only
> to x-free exp arguments). Bring the extended predicate with sanity tests
> (including exp(x + eˣ) and e^{e}) for sign-off before building the
> free-ledger lemma. Record both narrowings together in the ADR beside
> known debt 27, as what its fix should restore. If P2 meets another
> obstacle of this kind, stop: the next step is the debt 27 fix, not a
> third narrowing.

**Checked:** `sfIn` is `false` on `exp(x + eˣ)`, `exp(x·eˣ)` and `exp(eˣ)` and `true` on `e^{e}`
(evaluated), so the extension covers x-free exps' arguments only: `xFreeExpArgHasExp` (for sign-off).
With `sfIn`, the two narrowings together say no exp occurs inside an exp's argument.

**Both narrowings, beside known debt 27 (what its fix should restore):** `expArgHasXFreeExp` (an
x-free exp inside an x-dependent exp's argument; signed off 2026-12-07; example C′) and
`xFreeExpArgHasExp` (an exp inside an x-free exp's argument; S2b-P2). Neither excludes a corpus entry
(0 of 945). **Stop rule (the lead):** if P2 meets another obstacle of this kind, the next step is the
debt 27 fix, not a third narrowing.

**The lead's sign-off of the second narrowing (2026-12-07), verbatim:**

> Signed off: xFreeExpArgHasExp and the second narrowing of S2bInR, with
> the sanity tests in Test/S2bP.lean, the generator's pin, the updated
> S2bInR perturbation and the two new ones (132 negative controls). Build
> the free-ledger lemma, with the 38 log-argument and 8 nested probe inputs
> among its test cases; stop at P2's checkpoint right after it.

### S2b-P2: the free-ledger lemma, progress and re-estimate (2026-12-07)

**Built** (`Risch/S2b/FreeLedger.lean`, about 280 lines, no `sorry`): the log half along a step.
`logRel_none_sound` (amendment S′: `logRel` finding nothing certifies the new constant outside the
earlier entries' span), `logRel_some_spec` (a found relation passes the builder's own check),
`PrefInd` (prefix independence, giving the first half of `LedgerFree` through
`indep_of_prefixes`), and `bstep_go_logfr`: with no split position and no witness generator every
step keeps the log entries prefix-independent and nonzero.

**Re-estimate before the exp half (the plan's check point for F2).** P2 so far: about 1,300 lines.
Remaining: the log half's driver-level lift (about 150); F1, no fractional coefficient on a log
entry, which needs every exp constant `Q` in `ι(FQ k)` (a value invariant through the tower) and the
shift automorphism (400–700); F2, no second re-basing at a charged position, which needs a
simulation between passes run under different choices (scales, `ediv`, `charged`): TB has no
cross-pass lemma to reuse (`pass1_replay` relates one pass to its own walk) (1,000–2,000); C-S2's
assembly, the placeholder bodies and the statement-check additions (300–600). Total 3,150–4,750
against the 3,300 trigger. Stopped for the lead.

**Debt 27 fix scoped (read-only, 2026-12-07; notes `~/scratch/s2bp/debt27-fix-scoping.md`).** In-pass
re-basing: TB side 1,700–3,300 lines, then P2's exp half 600–1,100, against option 1's exp half
1,400–2,700. Details are recorded with known debt 27.

**The lead's decision (2026-12-07), verbatim:**

> Decision: option 1. Build the exp half with F1 and F2 as planned; P2's
> trigger raised to ~4,800 as its final raise; add a checkpoint after F1
> (before F2), stopping to report if F1 overruns 700 lines. Record with
> known debt 27: the in-pass re-basing amendment as scoped (ConstOps.rebase,
> the ψ-mapped bstep, the TB proofs to redo, ~1,700–3,300 lines), that it
> would restore both narrowings, and that F2's cross-pass simulation can
> then be deleted. Add the 38 log-argument and 8 nested probe inputs as
> test cases with the lemma. Report the P1 gate's record when it finishes.

### S2b-P2: F1 checkpoint (2026-12-07)

**Built** (`Risch/S2b/FreeExpF1.lean`, 686 lines, no `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`): at the step level, the builder's fallback test (a) (a fractional coefficient on a log
entry) is false on the headline's scope. Pieces: `exp_args_noEL` (with `sfIn`, `expArgHasLog` and
both narrowings, no exp's argument contains an exp or a log; the narrowings enter here); the image
invariant `IInv` (values of exp/log-free subterms and exp steps' arguments in the image of φ's level
map; shifts `0` on exp steps) kept by every step (`bstep_go_IInv`); `expConst_mem` (an exp constant
`Q` lies in φ's image on a regular tower); the ledger invariant `LedI` (exp entries' constants from
`FQ k`, log entries' coefficient `1`) kept by every step (`bstep_go_LedI`); over `FQ`,
`lift_mem_otherSub` and `logCoeff_zero`, giving `fallbackA_false`. With the log half
(`FreeLedger.lean`, about 300 lines) and the witness lemma (about 1,020), P2 is 1,984 lines.

**Not yet:** the pass- and driver-level lift of these step invariants (with the log half's, beside
TB-S8's `PInv` and the witness lemma's `L0Inv`), estimated 200–300 lines; F2; C-S2's assembly.
Projection: 1,984 + 200–300 + F2 1,000–2,000 + 300–600 = 3,500–4,900 against the 4,800 trigger.

**The lead (2026-12-07), verbatim:**

> Go on: the lift (step-level F1, the log half, PInv and L0Inv to whole
> passes and the driver), then F2. Report after the lift and F2's first
> cross-pass lemma (an exp position's constant Q is the same in
> consecutive passes): its size and how hard it was, with the remaining F2
> re-estimated. Stop at the 4,800 trigger, not past it. Add the 38
> log-argument and 8 nested probe inputs as test cases with the finished
> lemma.

### S2b-P2: the lift and F2's first cross-pass lemma (2026-12-07)

**The lift** (`Risch/S2b/FreeLift.lean`, 329 lines): `PInv` holds at a pass start with any ledger
(`pinv_start'`), so pass 2 is covered as pass 1 is; any invariant kept by in-class steps holds along
a pass and at a finished one (`walk_inv`, `bpass_inv`); the combined `FrInv` (`L0Inv`, `IInv`,
`LedI`, ledger shape `LedJ`, the log half, no witness generator) is kept by every step
(`bstep_go_FrInv`); `buildFQ_FrInv`: every certificate on the headline's scope takes its ledger from
pass 1 or pass 2 in `FrInv`, with the pass's provenance.

**F2's first lemma** (`Risch/S2b/FreeQ.lean`, 730 lines), by a canonical form instead of a two-pass
simulation: values on exp/log-free positions are their canonical `K(x)` values lifted, in the state
and in its `K₀` mirror (`CanonVal`, `MirCanon`), so the builder's genE constant is `0`
(`genE_q_zero`); the tower's exp steps are, in order, the canonical greedy list `canonGen`
(`bstep_go_steps`, through `dec_some`/`dec_none`); an exp constant then satisfies
`A − Q ∈ span(canonGen)` (`expConst_canon`), and the generators' derivatives are independent, so
`expConst_same`: the same exp position's constant is equal in any two passes. No `sorry`; axioms
`propext`, `Classical.choice`, `Quot.sound`. P2 is 3,043 lines.

**Remaining F2, re-estimated:** a canonical constant `Q*` and greedy entry set (with F1's log
coefficients, the builder's ledger span test agrees with the canonical one) 200–300; the ledger's
exp entries described canonically along a pass (pass 1 and pass 2) 300–400; restarts reached from
a re-basing multiply `ediv` (a `Reached`-from relation) 150–250; integrality at a charged position
150–250; exp freeness along a pass and the final `LedgerFree` 150–250. Total 950–1,450; with C-S2's
assembly (300–600): 4,300–5,100 against the 4,800 trigger.

**The lead (2026-12-07), verbatim:**

> Go on with the rest of F2 (canonical Q* and exp-entry positions, the
> ledger's exp entries along a pass, restarts only multiplying ediv,
> integer coefficients at charged positions, exp freeness and LedgerFree).
> Pre-decided: if P2 reaches 4,800 with F2 done but C-S2 not assembled,
> close P2 at LedgerFree (with the probe inputs as test cases) and gate it,
> and do C-S2's assembly, the placeholder bodies and the statement-check
> additions as S2b-P3 (300–600). If F2 itself can't finish before 4,800,
> stop and report.

### S2b-P2: the free-ledger lemma (P2's checkpoint, 2026-12-07)

**Proved** (`Risch/S2b/FreeE.lean`, `FreeRun.lean`; no `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`): `buildFQ_ledgerFree`. On the headline's scope (`sfIn`, no log in an exp's argument,
both narrowings), for a lawful representative and real parameters in class, every certificate the
builder returns has a free ledger (`LedgerFree (symsFQ k (nEL e₀))`) with nonzero log entries.
F2 by canonical forms, without a two-pass simulation: the canonical exp constant `QStar` and the
canonical greedy exp-entry list `canonEnt`; in every pass the ledger's exp entries are the canonical
ones with constant `QStar / ediv` (`EV`), the ledger stays independent (`ListInd`), and the fallback
is never taken (`case_fallback`: no log coefficient by F1; at a charged position the run invariant
`IntInv`, `QStar` in the additive subgroup generated by the canonical entries, gives integer
coefficients by uniqueness, `coeffs_int`); `IntInv` holds for every reached choice
(`reached_IntInv`: a re-basing makes the constant an integer combination, `bstep_rescaleE_int`, and
`mergeE` only multiplies divisors, `lookD_mergeE`). Pass 2 is covered as pass 1 is.

**Size:** P2 is 4,239 lines (witness lemma about 1,020; free-ledger lemma about 3,220: log half,
F1 686, lift 329, F2 about 2,200), against the final 4,800 trigger.

**Tests** (`Test/S2bFreeLedger1-5.lean`): the 46 distinct probe inputs. 18 are in scope; for them the
builder's certificate has no witness generator and `ledgerFreeB` is true. The other 28 contain an exp
inside an x-free exp's argument (the second narrowing); their scope classification is checked and
their observed certificates (all free, none with a witness generator) are recorded in comments.
Parallel run with the 300 s limit: 79–191 s per file. Negative controls (a flipped freedom
expectation, a flipped scope expectation) fail.

**Not in P2 yet:** C-S2's assembly, the placeholder bodies `relDyn`/`zrDyn`, the statement-check
additions (300–600 lines). P2 can hold them within 4,800 if they stay under about 560.

**The lead (2026-12-07), verbatim:**

> Close S2b-P2 at buildFQ_ledgerFree (with buildFQ_noW and the 46 probe
> inputs as tests: 18 in scope checked, 28 out of scope classified) and
> bring its gate package for sign-off (statement-check additions for the
> two lemmas, binder rows if any, mutation re-run, preflight). Then
> S2b-P3: C-S2's assembly, the signed placeholder bodies relDyn and zrDyn,
> and the statement-check additions (300–600; checkpoint ~400, trigger
> 700). For single-file checks use lake env lean -DautoImplicit=false (the
> CLAUDE.md rule) or lake build; make sure your memory note says so.

### S2b-P2 gate package (2026-12-07; for the lead's sign-off)

**Closes at** `buildFQ_ledgerFree` with `buildFQ_noW`; tests `Test/S2bFreeLedger1-5.lean` (46 probes:
18 in scope checked, 28 out of scope classified), `Test/S2bP.lean`, `Test/S2bNarrowGuards.lean`.

**Statement-check additions (trust base):** `notes/decisions/0051-draft/v3.4/SignedP2.lean` (the two
lemmas in signed text); `scripts/gen_s2b_statements.py` pins both (`#same_type`, `#same_binders`:
these are the binder rows); `scripts/test_s2b_statements.py`: five perturbations (no-log hypothesis
dropped from `buildFQ_noW`; its conclusion flipped to `c.hasW = true`; the second narrowing and the
lawful representative dropped from `buildFQ_ledgerFree`; its nonzero-entries conjunct dropped).
`Test/S2bStatements.lean` regenerated (only additions). Lemma-map row RISCH-0051-18.

**Mutation run.** The v3.4 spec (`0051-draft/v3.4/mutants.json`) no longer runs: its draft was
emptied at S2b-C2 and its helpers moved to `Risch/S2b/` (first stop: helper
`WeakNormEvXG.check_ofQ: not found (harness error)`, rc 2); its re-targeting to the library (rule 10)
is recorded for S2b-S. P2's own executable change is the scope predicates, run with a P2 spec on the
library file (rule 10):

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/p2/mutants.json --strict-listings --root <s2b-p2 worktree>
proofs sorried (rule 12): 4; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.4 s, peak 5265 MB)
P1 expArgHasXFreeExp: x-free arguments too: 1 #guard failures, 0 other errors -> caught
P2 expArgHasXFreeExp: any inner exp: 1 #guard failures, 0 other errors -> caught
P3 expArgHasXFreeExp: no inner exp: 2 #guard failures, 0 other errors -> caught
P4 xFreeExpArgHasExp: x-dependent arguments too: 1 #guard failures, 0 other errors -> caught
P5 xFreeExpArgHasExp: no inner exp: 2 #guard failures, 0 other errors -> caught
P6 expArgHasLog: no log: 2 #guard failures, 0 other errors -> caught
summary: 6 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
rc=0
```

`S2bInR` is a `Prop`; its mutations are covered by the statement check's two `S2bInR` perturbations.

**Checks:** `lake build` rc 0; `Test/` S2bStatements, S2bP, S2bNarrowGuards, S2bFreeLedger1-5 rc 0;
`scripts/test_s2b_statements.py` 2 positive, 137 negative controls, rc 0;
`scripts/ci_local/preflight.sh` passed (including the T8 binder-scope scan and
`check_lemma_map.py --text-only`); axioms of both lemmas `propext`, `Classical.choice`, `Quot.sound`.
P2: 4,239 lines.

**The lead's sign-off of S2b-P2's package (2026-12-07), verbatim:**

> Signed off: S2b-P2's package (SignedP2.lean; gen_s2b_statements.py's
> pins of buildFQ_noW and buildFQ_ledgerFree; the five perturbations, 137
> negative controls; the regenerated S2bStatements; lemma-map row
> RISCH-0051-18; xFreeExpArgHasExp's docstring edit; the P2-scoped
> mutation spec, 6/6 caught). Re-targeting the v3.4 mutation spec to the
> library is a required item for S2b-S. Before the gate, include the
> Test/S2bE.lean split (two files each well under 300 s, both re-run with
> their controls). Then gate s2b-p2 as S2b-P2 and start S2b-P3
> (checkpoint ~400, trigger 700).

**`Test/S2bE.lean` split (before the gate, per the sign-off).** It ran 245–261 s against its 300 s
limit in recent CI records. Now `Test/S2bE1.lean` (the exp stage over `ℚ(c)`: honest inputs and the
residue exit, 6 guards) and `Test/S2bE2.lean` (the producer controls, the B-D10 finders and weak
normalizer, the comparison over `ℚ`, 25 guards); all 31 guards kept verbatim. Run concurrently: 82 s
and 60 s, rc 0. Negative controls (one flipped expectation in each file) fail.

### S2b-P3: C-S2's assembly (2026-12-07)

**Scoping:** every piece C-S2 needs is proved; C-D5, C-D7, C-D8, C-D13, C-D15″ and C-D3′ move from the
draft. The draft's C-D3′ passed `RunParamsE.dyn (FQ m)`, stale since S2b-E1b (`dyn` takes a root
finder).

**The lead's sign-off (2026-12-07), verbatim:**

> Signed off: C-D3′ runE amended to pass
> RunParamsE.dyn (rootFinderFQ (k := m) rep) (relDyn, zrDyn and C-S2's
> statement unchanged). Build S2b-P3 on it: move C-D5, C-D7, C-D8, C-D13
> relDyn, C-D15″ zrDyn and the amended C-D3′, then assemble C-S2
> integrateE_completeOn (sound via C-S7; total via the builder's
> complete/checked, buildFQ_noW, buildFQ_ledgerFree with freeE_complete,
> rischK₀E_total with dyn_total_FQ and dynOrc_sound; refused_meaning via
> the interface's field and totality); checkpoint ~400, trigger 700. Then
> the statement-check additions and S2b-P3's gate package.

### S2b-P3 gate package (2026-12-07; for the lead's sign-off)

**Proved** (`Risch/S2b/CompleteOn.lean`, 290 lines, under the ~400 checkpoint; axioms `propext`,
`Classical.choice`, `Quot.sound`): C-S2 `integrateE_completeOn`, S2b is `CompleteOn S2bInR` over
`towerBuilderFQ k` for every lawful representative.
- `sound`: C-S7 `integrateE_sound` with `dyn_sound`.
- `total` (`runE_total`): the symbol-free route's tower is regular (`repOfS_ok`); otherwise the
  builder succeeds in class (`complete`), its certificate passes the check (`checked`), has no
  witness generator (`buildFQ_noW`), and with a descent its K₀ tower is regular
  (`repOfC_descent_regular`), without one its ledger is free (`buildFQ_ledgerFree`) so `freeE`
  passes (`freeE_complete`) on a regular tower (`repOfC_ok_none`); on a regular tower `dyn` decides
  (`rischDyn_decided`: `rischK₀E_total` with `dyn_total_FQ` and `dynOrc_sound`).
- `refused_meaning`: a builder refusal is the builder's (`integrateE_builder`), so the interface's
  `refused_meaning` applies; any other refusal of a valid in-scope input contradicts `total`.

Moved verbatim from the draft: C-D5, C-D7, C-D8, C-D13 `relDyn` and C-D15″ `zrDyn` (signed placeholder
bodies), and C-D3′ `runE` as amended (signed off 2026-12-07). The draft marks them moved.

**Statement-check additions (trust base):** `SignedP3.lean` (C-S2's signed v3.4 text); the generator
pins the six definitions from the repository (`rfl`; `#same_inductive` for `ExpCompleteOn`) and C-S2
(`#same_type`, `#same_binders`); nine perturbations (`runE` with `ptNone`; `runE` ignoring `kummer`;
`Decided` without `notElementary`; `RefuseE.Meaning` trivial; `ExpCompleteOn` without
`refused_meaning`; `relDyn`, `zrDyn` with other bodies; C-S2 for any representative; C-S2 on `S2bIn`).
`scripts/test_s2b_statements.py`: 2 positive, 146 negative controls, rc 0. Lemma-map row
RISCH-0051-19.

**Mutation run:** none new. P3's definitions are noncomputable (`runE` through `ptDyn`'s `Nat.find`
stage) or placeholders, so no `#guard` evaluates them; their bodies are pinned and perturbed by the
statement check. The run's executable path keeps its guards (`Test/S2bP.lean`, with `ptNone`).

**Checks:** `lake build` rc 0; `check_imports.py` passed; preflight passed; `Test/` S2bStatements,
S2bP, S2bNarrowGuards, S2bC1, S2bC2 rc 0.

**The lead's sign-off of S2b-P3's package (2026-12-07), verbatim:**

> Signed off: S2b-P3's package (SignedP3.lean; the generator's pins of
> C-D5, C-D7, C-D8, relDyn, zrDyn, the amended runE, and C-S2; the nine
> perturbations, 146 negative controls; lemma-map row RISCH-0051-19). Gate
> s2b-p3 after P2's merge. Add as a required S2b-S item: make the
> headline's run executable. Find exactly why runE is noncomputable
> (ptDyn's Nat.find: is its predicate decidable/computable? the lawful
> representative: only Quot.out is proved lawful); if it's the
> representative, prove repT lawful so C-S2 covers the run users actually
> execute. Then a runtime test of runE itself.

**Required S2b-S items** (recorded): (1) re-target the v3.4 mutation spec to the library (the lead,
2026-12-07, S2b-P2 sign-off); (2) make the headline's run executable: find why `runE` is
noncomputable (`ptDyn`'s `Nat.find`, or the lawful representative), and if it is the representative,
prove `repT` lawful so C-S2 covers the run users execute; then a runtime test of `runE` itself.

**S2b-S item (2), first diagnosis (read-only, 2026-12-07).** `runE` is noncomputable only because of
markers: `ptDyn` is declared `noncomputable def`, and `runE` `noncomputable abbrev`. Neither is
needed. A copy of `ptDyn` without the marker compiles (it is `rfl`-equal to `ptDyn`): `Nat.find` over
C-S9c compiles, as it does in `searchPt`, and its guard is decidable. A `def` copy of `runE` over it
compiles too. The representative is a parameter, not the cause. The representative matters for
coverage instead: the runs users execute use `repT`, defined through the `opaque` `repTO`
(`@[implemented_by]` `Quot.unquot`), about which nothing can be proved, so no lawfulness proof of
`repT` is possible as defined; C-S2 then covers the executed run only with a representative that is
both computable and provably lawful (for example a canonical form of `FQpair`). Both changes touch
pinned definitions (the `noncomputable` keyword is in `ptDyn`'s and `runE`'s pinned text), so they
come with S2b-S for sign-off.

**The lead (2026-12-07), verbatim:**

> Noted: runE/ptDyn's noncomputable markers are removable (comes with
> S2b-S for sign-off). For the representative, before S2b-S builds it: a
> read-only scoping of a computable, provably lawful FQRep (FQ.mk (rep x) =
> x). Check whether a computable multivariate gcd over ℤ[c₀..c_k] already
> exists (ADR 0059, Fac, NumField), whether a canonical FQpair form is
> needed or a cheaper route exists (e.g. a concrete representation of FQ k
> avoiding the quotient), and estimate the cost. Record in the ADR, until
> it lands, that C-S2 covers runE with a lawful representative, while the
> executed runs use repT, which is opaque and unproved lawful.

**Coverage caveat (until S2b-S lands a computable lawful representative):** C-S2
(`integrateE_completeOn`) covers `runE` with a **lawful** representative (`FQ.mk (rep x) = x`; one
exists, `Quot.out`, noncomputably). The runs actually executed (tests, corpus) use `repT`, defined
through the `opaque` `repTO` (`@[implemented_by]` `Quot.unquot`): it is not proved lawful and, as
defined, cannot be. So C-S2 does not yet cover the executed run.

**Scoping: a computable, provably lawful representative (read-only, 2026-12-07).**

- *What C-S2 needs.* `rep?` itself checks `FQ.mk (rep x) = x` (with `FQ`'s decidable equality,
  `relB`), so soundness never uses lawfulness. C-S2 uses `hrep` only so that `rep?` succeeds:
  `logRelOK_FQ` and `freeE_complete` (`rep? isSome`), and `rootFinderFQ_complete`
  (`repsOf_lawful`). The requirement is exactly that the representative passes its own check on
  every value.
- *A canonical form is unavoidable while `FQ k` is a quotient.* A computable function out of
  `Quotient (FQpair.setoid k)` must be constant on classes, so a lawful computable `rep` is a
  canonical representative. `implemented_by` (a classical body with `Quot.unquot` underneath) is
  excluded by `scripts/check_no_implemented_by.py` (signed 2026-11-21). A concrete `FQ k` (a
  subtype of canonical pairs) needs the same canonical form, plus re-proving `FQ`'s field structure
  on the new carrier: more than the quotient route.
- *What exists.* `SP` has a fuel-based multivariate `gcd` (content plus pseudo-remainders,
  `Risch/FF/Poly.lean`), used untrusted: `FQpair.simp`, `mul` and `add` accept its result only through
  checked division. Nothing proves it is a greatest common divisor. Elsewhere: univariate gcds only
  (`Fac` over `ZMod p` and `ℤ`, `NumField` over `ℚ[x]`); `Roots/FQ` has none. Mathlib has
  `UniqueFactorizationMonoid (MvPolynomial (Fin n) ℤ)` but no `NormalizedGCDMonoid` instance. No
  lemma says two well-formed `SP` terms with the same meaning are equal (only the zero test's
  completeness, P-S6).
- *Route (A), canonical reduced pairs:* (1) `SP` canonicity, equal meaning implies equal terms
  (300–600 lines); (2) coprimality of the reduced pair: either prove the existing `gcd` correct
  (1,500–3,000) or keep it untrusted and add a checked coprimality certificate, recursive in the
  variables, through resultants and contents (800–1,500); (3) uniqueness of reduced pairs in a class
  (UFD, units `±1`, a sign normalization; 300–500); (4) `rep := Quotient.lift canon`, lawfulness,
  replacing `repT` in the run and tests (100–200). Total about 1,500–2,800 with the certificate,
  2,200–4,300 with a gcd proof.
- *Route (C), cheaper but weaker:* state C-S2's completeness for any representative under a
  run-checked condition (the run refuses `unchecked` when `rep?` fails), so the executed `repT` is
  covered whenever its checks pass at run time; about 100–200 lines and a statement change, but it
  is a conditional claim, not a proof that the executed run never fails those checks.

**The lead's decision on the representative (2026-12-07), verbatim:**

> Representative: route C now as an additional theorem (C-S2 unchanged):
> completeness for any representative whenever the run's own rep? checks
> pass, covering the executed repT conditionally; bring its statement for
> sign-off with S2b-S. Route A (canonical reduced pairs with a checked
> coprimality certificate, rep := Quotient.lift canon replacing repT) as
> its own stage after S2b-S, scoped then (estimate 1,500–2,800). Record in
> the ADR why a canonical form is unavoidable (computable functions out of
> a quotient; implemented_by excluded). After the P2 gate, time and commit
> the S2bC3b/S2bM splits through heavy_run.sh with negative controls, then
> gate s2b-p3.

**Why a canonical form is unavoidable (recorded per the decision).** `FQ k` is
`Quotient (FQpair.setoid k)`. A computable function out of a quotient is defined by `Quotient.lift`
of a function on representatives that is constant on classes, so a computable `rep : FQ k → FQpair k`
with `FQ.mk (rep x) = x` sends every member of a class to the same pair: a canonical representative.
The only way to read a stored representative without one is `Quot.unquot`, which is `unsafe`, and
can enter a safe definition only through `@[implemented_by]`; `scripts/check_no_implemented_by.py`
(signed 2026-11-21) excludes that attribute from `Risch/`, because the compiler would then run code
other than the definition the theorems are about. A concrete carrier for `FQ k` avoiding the quotient
needs the same canonical form.

**Plan:** route C (an additional conditional-completeness theorem, C-S2 unchanged) with S2b-S, its
statement for sign-off; route A as its own stage after S2b-S, scoped then (estimate 1,500–2,800).

### S2b-P2's gate, and the `Test/S2bC3b.lean` and `Test/S2bM.lean` splits (2026-12-08)

**S2b-P2's gate:** passed. Merge `7b44d125` (tree `6a2d886`), record commit `f23d0d6c`
(`notes/ci-runs/7b44d125f7301c11e7476ef1a81c0c6ea73775d3.md`): wall time 1h04m16s, `Busy: no`;
`test_s2b_statements.py` 2 positive and 137 negative controls.

**The splits (the lead, 2026-12-07: 296 s and 277 s on a busy gate).** Neither file changed beyond
the split. Each part keeps the original's definitions it needs, its own namespace, and a split note.
- `Test/S2bC3b.lean` (23 guards) became `Test/S2bC3b1.lean` (12) and `Test/S2bC3b2.lean` (11).
- `Test/S2bM.lean` (33 guards) became `Test/S2bM1.lean` (exp paths and the tower check, 16) and
  `Test/S2bM2.lean` (the log and mixed towers, H-1 and conservativity, 17).
- The one negative control that uses `TE2` (`#guard !(go TE2 te == "integral")`) moved to
  `S2bM1`, where `TE2` is defined. The first draft of the split left it in `S2bM2`, which
  then failed with "unknown identifier": caught by the timing run below.
- The guard counts add up (12 + 11 = 23, 16 + 17 = 33), and the originals are removed.
- References in `notes/known-debt.md` (known debt on the C-3b guard) and `Test/S2bR.lean`'s
  docstring now name the parts.

**Timing:** each file was started through `scripts/heavy_run.sh` (gate lock free at start),
memory-capped at 12 GB, as `lake env lean -DautoImplicit=false`. Up to 5 of this session's lean
processes ran at once.
- `S2bC3b1`: 78 s. `S2bC3b2`: 55 s. `S2bM1`: 23 s. `S2bM2`: 106 s.
- All are exit 0, with no output, and all are well under the 300 s default limit.
- Two of the first four starts were refused with exit 75: four `heavy_run.sh` checks started at
  the same instant, and each `flock -n … true` briefly holds the lock. The re-runs' starts were
  staggered by 3 s.

**Negative controls (rule 9):** for each part, a copy with its last `#guard` negated
(`#guard !(…)`), checked the same way. Each exits 1 at exactly the flipped line:
- `S2bC3b1`: line 108.
- `S2bC3b2`: line 104.
- `S2bM1`: line 90.
- `S2bM2`: line 102.

The copies are in `~/scratch/s2bp/split/neg/`.

## S2b-S: the final stage (started 2026-12-08)

**The lead's instructions (2026-12-08), verbatim:**

> Start S2b-S. Order: (1) re-target the v3.4 mutation spec to the library
> (required; run it with --strict-listings); (2) remove the noncomputable
> markers on runE and ptDyn (bring the changed pins for sign-off); (3)
> route C's conditional-completeness theorem (completeness for any
> representative whenever the run's own rep? checks pass; C-S2 unchanged;
> bring its statement for sign-off before proving); (4) a runtime test of
> runE with repT on a few in-scope inputs; (5) the final statement check.
> Estimate S2b-S and set its checkpoint and trigger before building; stop
> for trust-base sign-off before the gate. Route A follows as its own
> stage.

> Overnight, without waiting for me, work through S2b-S. Pre-approved:
> removing the noncomputable markers from runE and ptDyn, provided the
> unmarked copies are rfl-equal to the originals and the statement check's
> pins are updated with a perturbation; record it as signed off on that
> condition. Draft route C's theorem statement and bring it for sign-off,
> but don't prove it until I've seen it; meanwhile do item 1 (re-target the
> v3.4 mutation spec, --strict-listings), item 4 (a runtime test of runE
> with repT) and prepare item 5. Run heavy work through heavy_run.sh and
> heavy_pause.sh, staggering simultaneous starts until the shared-lock fix
> lands. Stop only on: a signed statement false as written, a failed build
> you can't fix, or S2b-S's trigger once you've set it. Before stopping,
> write a summary in the ADR.

**Estimate (raw new lines in `Risch/`, `Test/`, `scripts/` and the spec directory; the ADR
excluded), set before building:**

| Item | Estimate |
|---|---|
| (1) v3.4 spec re-targeted to the library: 47 of 48 patterns occur exactly once in `S2b/{Rel, Meaning, Int, Run, PointSound, IntegrateE, OfQ}`; M23's moved (`!kummer \|\| c.hasW`) | 50–300 |
| (2) `noncomputable` removed from `runE`, `ptDyn`; pins and a perturbation | 20–60 |
| (3) route C's statement (its proof is estimated at sign-off) | 20–60 |
| (4) runtime test of `runE` with `repT` | 60–150 |
| (5) the final statement check, prepared | 100–250 |
| **Total** | **250–820** |

**Checkpoint ~500, trigger 1,000** (route C's proof not included: it gets its own estimate when
its statement is signed).

**`heavy_pause.sh`:** it is not on main yet (branch `heavy-batch-pause`). This stage uses a scratch
copy of that branch's `scripts/heavy_pause.sh` and `scripts/heavy_run.sh` (shared-lock test) in
`~/scratch/s2bs/`, uncommitted. Every compile starts through them, single-file checks included
(2026-12-08: the auto-mode check refused a single-file compile started while a gate held the lock).

### S2b-S item (3): route C's statement, drafted for sign-off (not proved)

**What the hypothesis has to say.** Route C: "completeness for any representative whenever the run's
own `rep?` checks pass". C-S2's proof uses `hrep` (lawfulness) only to make checks pass:
- `rep?` (`Risch/TB/Point.lean:27`), in `ptDyn`, `searchPt`, `evalAt`, `logRel`, `Irr`;
- `repsOf` (`Risch/Roots/FQ/Code.lean:129`), in ADR 0059's root finder inside `dyn`;
- `exists_decPt_lawful` and `logRel_none_sound` (C-S9c, the free-ledger lemma).

Two facts make the hypothesis hard to state:
- **(F1) Nothing records which checks ran.** The elements checked are computed inside the run
  (coefficients of `dyn`'s RDE subproblems, the ledger's entries, the points' denominators), and
  no output records them. `RischResultK.unknown` carries no reason, and a failed check becomes an
  ordinary `none` (a root finder with fewer roots, no point, no relation).
- **(F2) The representative is read without a check in one place.** `varOf`
  (`Risch/TB/Interface.lean:282`, an untrusted helper of the builder) reads `(rep x).n` without
  checking it. For a representative that fails the check there, the run can take a different path
  while every `rep?` check passes. So "the `rep?` checks pass" is weaker than "the run behaves as
  with a lawful representative".

**Draft statements.** Each is stated over `runE (towerBuilderFQ k) rep`, and C-S2 is unchanged.

**(C-a) A run-computed audit (recommended if route C goes ahead).**
- A new definition, **C-D18 `repAudit rep e₀ : Bool`**, signed: the conjunction, over the run's
  reads of `rep`, of `FQ.mk (rep x) = x`.
- `repAudit` is the run itself with each read of `rep` (`rep?`, `repsOf`, `varOf`) also
  returning its check. It is the existing definitions, generalized over a monadic representative
  (a `Writer`/`StateM` over `Bool`), with `runE` recovered as the pure instance.
- The statement:

```lean
/-- **C-S2c (route C; draft for sign-off, not proved).** For ANY representative, if every read of
the representative during `runE`'s run on `e₀` passed its check (`repAudit`, computed by the run),
the answer is decided. With `rep := repT` this covers each executed run whose audit is `true`. -/
theorem integrateE_completeOn_audit (rep : FQRep) (e₀ : ExprK (FQ k)) (hv : ValidC e₀)
    (hS : S2bInR e₀) (haudit : repAudit (towerBuilderFQ k) rep e₀ = true) :
    (runE (towerBuilderFQ k) rep e₀).Decided
```

- Proof sketch: write `patch rep` for the lawful representative that agrees with `rep` where its
  check passes (noncomputable, `Quotient.out` elsewhere). With `haudit`, the runs with `rep` and
  with `patch rep` take the same path (induction along the generalized run), so the answers are
  equal and C-S2 applies to `patch rep`.
- Cost: the generalization touches the signed bodies `integrateE`, `buildFQ`'s helpers, `dyn`'s
  root finder and `ptDyn`, all of which need the lead's sign-off. Estimate **1,200–2,500** (every
  run function in the chain gets a monadic twin and a "pure instance" lemma), comparable to route A.

**(C-b) A semantic hypothesis (cheap, but not checkable).** The hypothesis is lawfulness on the
elements the run reads, given by an inductive predicate `RunReads e₀ x` mirroring the run.
- Its proof has the same shape as C-a's, but nothing computes the hypothesis, so it does not
  cover executed `repT` runs any better than C-S2 does.
- Not recommended: it gives route C's form without its use.

**(C-c) The answer is unchanged by the representative wherever the run's checks pass.**
- This is C-a's key lemma on its own. It needs the same generalization.

**Recommendation.** C-a is the only form that covers the executed `repT` runs as the lead's
decision intends. It costs about as much as route A (1,500–2,800), which makes the executed
representative lawful unconditionally and makes C-a unnecessary. So the options are:
- (i) skip route C and go to route A after S2b-S;
- (ii) sign C-a and its definition C-D18 and build it as its own stage;
- (iii) keep route C as a recorded caveat only. This is the status quo: the ADR already says C-S2
  covers `runE` with a lawful representative.

**Not built:** per the lead's instruction, nothing of route C is proved. Its proof is not counted
against S2b-S's trigger.

### S2b-S item (2): `ptDyn` and `runE` computable (signed off on condition, 2026-12-08)

**Record:** removing the `noncomputable` markers on `runE` (`Risch/S2b/CompleteOn.lean`) and
`ptDyn` (`Risch/S2b/PtDyn.lean`) is **signed off on the lead's condition** (2026-12-08,
pre-approved overnight): "provided the unmarked copies are rfl-equal to the originals and the
statement check's pins are updated with a perturbation". Both parts hold:

- **rfl-equal.** `notes/decisions/0051-draft/s2bs/Copies.lean` defines unmarked copies `ptDynC`
  and `runEC` (the bodies verbatim) and proves `ptDynC = ptDyn` and `@runEC k = @runE k` by `rfl`.
  It compiled (rc 0, no output) against the **originals'** oleans: built 2026-12-07 20:04, before
  the edits at 23:50. The copies are computable `def`s, so code generation succeeded for them.
  - Negative control `CopiesNeg.lean` (`ptEnum (1 + Nat.find …)` in place of `ptEnum (Nat.find …)`):
    both `rfl`s fail (2 errors, rc 1).
- **Pins and perturbations.** `Test/S2bStatements.lean`, section `Exec`: the computable
  `def ptDyn_exec : PtProp := Risch.S2b.ptDyn` and `def runE_exec … := Risch.S2b.runE B rep kummer`
  compile only while both are computable. P1_DEFS's pin of `ptDyn` now has keyword `def`.
  - Perturbations in `scripts/test_s2b_statements.py`: 'ptDyn_exec over a noncomputable proposer'
    and 'runE_exec over a noncomputable run'. Each wraps the body in `Classical.choice ⟨…⟩`, which
    a computable `def` rejects. Both fail, as they must (see item 5's run).
- Afterwards: `lake build` green (5737 jobs). `#print axioms` on `ptDyn`, `runE`,
  `integrateE_completeOn`: `propext`, `Classical.choice`, `Quot.sound`.

Commit `14ad8364`.

### S2b-S: four signed draft theorems moved into the library

The last signed draft theorems not yet in `Risch/` were moved verbatim into the new
`Risch/S2b/Final.lean` and proved: C-S6 `expLog_eq_one`, `exists_lawfulRep`,
`isK₀LogForm_logDeriv`, `isK₀LogForm_deriv`.
- `notes/decisions/0051-draft/v3.4/SignedS.lean` keeps their signed text, which the statement check
  pins (type and binders, as for SignedB). The draft has "moved verbatim" comments in their place.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` for the first two; `propext`, `Quot.sound` for
  the K1 lemmas.
- Lemma map row RISCH-0051-20. Commit `bdf820f0`.

What stays in the draft: C-S8 `hyp_nonvacuous` (the accepted limitation), and `IsK₀LogForm`,
`isK₀LogForm_ofQ` and the goal `isK₀LogForm_not_c1`, all three already in the library under
`Risch.QLog`.

### S2b-S item (4): a runtime test of `runE` with `repT`

`Test/S2bRunE.lean` evaluates `runE (towerBuilderFQ 0) repT true` itself. `repT` is the compiled
representative (`Quot.unquot` through `@[implemented_by]`, outside `Risch/`; not proved lawful).
Each input is checked in C-S2's scope `S2bInR` through its Boolean parts.

| Input | Expected (checked by hand) | Observed |
|---|---|---|
| `e·eˣ` (`e = exp 1`) | integral (`e·eˣ`) | `gen integral` |
| `e^(x²)` | notElementary | `viaP notElementary` |
| `log(x·e·e)` | integral (`x·log(x·e²) − x`) | `gen integral` |
| `eˣ/(eˣ+e)` | integral (`log(eˣ+e)`) | `gen integral` |
| `e·eˣ/x` | notElementary (`e·Ei(x)`) | `gen notElementary` |
| C′ (known debt 27, out of scope) | refused | `refused notFree` |

- Also guarded: `exp(x + e)` is not in `S2bInR`. My first draft used `exp(x+e)` and `exp(x+e)/x`;
  the scope check caught both (an x-free exp inside an x-dependent exp's argument), and they were
  replaced by `e·eˣ` and `e·eˣ/x`.
- Time: 14.9 s wall, 4.7 GB RSS (under the 300 s default; no BUDGET entry needed).
- Negative control `notes/decisions/0051-draft/s2bs/S2bRunENeg.lean`: three guards flipped (i1 to
  notElementary, i2 to integral, C′ to `refused undecided`). 3 errors, rc 1.
- Commit `90aac238`.

### S2b-S item (5): the final statement check, prepared

- **Inventory.** Every signed draft item is now in the library except C-S8 `hyp_nonvacuous` (the
  accepted limitation). The ADR's items that `Test/S2bStatements.lean` does not pin (`ptEnum`,
  `relAt`, `indepAt`, `outSpanAt`, `ledgerFreeB`, `decEntry`) are pinned by
  `Test/Adr55Statements.lean`.
- **New pins:** an S2b-S section with the four `Final.lean` theorems (from `SignedS.lean`), and
  section `Exec` (item 2).
- **New perturbations: 6** (146 → 152). Each pattern was checked to occur exactly once.
  - 'C-S6 without the membership hypothesis'
  - 'exists_lawfulRep negated'
  - 'isK₀LogForm_logDeriv without x ≠ 0'
  - 'isK₀LogForm_deriv of any element'
  - the two `Exec` perturbations of item 2
- **Run:** `python3 scripts/test_s2b_statements.py --jobs 4` printed "S2bStatements negative control
  passed (2 positive, 152 negative controls; 154 compiles, 4 at a time)", rc 0. Regenerating gives a
  byte-identical file (3018 lines). `check_lemma_map.py --text-only` passed.
- Commit `5547843b`. **These are trust-base changes and wait for the lead's sign-off before
  merging.**

### S2b-S item (1): the v3.4 mutation spec re-targeted to the library

**Spec:** `notes/decisions/0051-draft/lib/mutants.json`.
- `draft`: the library files `Risch/S2b/{Int, Rel, Meaning, Run, PointSound, IntegrateE, Log, OfQ,
  Total, Sound, OfQSound}.lean`, the closure the harness needs in library mode (rule 10).
- `tests`: v3.4's `Tests{A,B,C,D}_body.lean`.
- `required`: as v3.4, plus M44.
- 49 mutants: v3.4's 48 (v3.4 has no M8), plus M44.

**Command** (through `heavy_pause.sh` and `heavy_run.sh`; a correctness run, no gate lock):
`python3 scripts/mutate_common.py notes/decisions/0051-draft/lib/mutants.json --strict-listings
--timeout 1800 --memory-max 16000`. Full output in `notes/decisions/0051-draft/lib/mutants.out`.

**First run: exit 2.** Two findings, both fixed in the spec:
- **M17's pattern** occurred twice: the definition in `Run.lean`, and Lean text inside
  `Total.lean`'s proof of `runXE_int_or_no_le`. It is widened by its `letI` line, so it matches the
  definition only. It is now caught (31 `#guard` failures).
- **M44** (S2b-C2 decision (1)'s witness refusal deleted) survived, unlisted. It is now listed as
  required by `runCert_hasW`, which states exactly that refusal.
  - Checked with proofs kept, not only argued: `Risch/S2b/IntegrateE.lean` with M44 applied fails
    only at `runCert_hasW` (unsolved goals, rc 1). The unmutated copy compiles (rc 0).
  - As for M19 and M20, no test input reaches a witness certificate past the refusal until S2b-W.

**Second run: exit 0.**

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (122.8 s, peak 5574 MB)
summary: 45 caught, 0 equivalent, 4 required by a statement, 0 unexplained survivors [],
0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [],
0 listed memory [], 0 unlisted memory []
exit 0
```

Required by a statement (unchanged from v3.4 except M44):

| Mutant | Statement |
|---|---|
| M19 | `runCert_hasW` |
| M20 | `runCert_hasW` |
| M33 | `RunParamsE.ofQ_sound` |
| M44 | `runCert_hasW` |

## S2b-S: summary before stopping (2026-12-08)

**Done:** items 1, 2, 4 and 5 as recorded above, and the move of four draft theorems into
`Risch/S2b/Final.lean`.
- **Size:** about 220 hand-written lines in `Risch/`, `Test/` and `scripts/`, inside the estimate.
  The generated `Test/S2bStatements.lean`, the spec and its output are excluded. The ~500
  checkpoint and the 1,000 trigger were not reached.
- **Checks run:**
  - `lake build`: 5737 jobs, green.
  - `#print axioms` on the changed and new declarations: only the three allowed axioms.
  - rfl copies: rc 0. Their control: 2 errors.
  - `Test/S2bRunE.lean`: rc 0, 14.9 s. Its control: 3 errors.
  - `test_s2b_statements.py`: 2 positive, 152 negative controls, passed.
  - The mutation spec: exit 0 with `--strict-listings`.
  - `check_lemma_map.py --text-only`: passed.
- **Not run:** the full axiom audit `scripts/check_axioms.sh` and the full suite; the gate runs both.

**Stopped for the lead's sign-off on:**
1. **Route C** (item 3): the options (i) skip route C and go to route A, (ii) sign C-a (C-D18
   `repAudit` and C-S2c, its own stage, 1,200–2,500), or (iii) keep route C as a caveat.
   Recommended: (i). Nothing of route C is proved.
2. **Trust-base changes** (commit `5547843b`):
   - `scripts/gen_s2b_statements.py`: SignedS pins; section `Exec`; `ptDyn`'s pinned keyword is
     now `def`.
   - `scripts/test_s2b_statements.py`: six perturbations.
   - the regenerated `Test/S2bStatements.lean`.
3. **The S2b-S gate.** It waits for 1 and 2. Branch `s2b-s` is pushed.

### S2b-S: the lead's decisions (2026-12-08)

**The lead's message, verbatim:**

> Decision 1: route C option (i): skip it; record in the ADR why (a
> conditional theorem needs a run-computed audit at about route A's cost)
> and keep the caveat: C-S2 covers runE with a lawful representative;
> repT is unproved lawful until route A. Signed off: the statement-check
> changes (5547843b: generator, the six new perturbations, regenerated
> Test/S2bStatements.lean). Gate s2b-s. Then route A as its own stage:
> start with a scoping pass and estimate (canonical reduced FQpair with a
> checked coprimality certificate; rep := Quotient.lift canon replacing
> repT), stopping for my decision.

**Route C: skipped (option (i)).**
- **Why:** a conditional-completeness theorem whose hypothesis an executed run can discharge needs a
  run-computed audit of every read of the representative (C-a: `repAudit`). Two facts force this:
  - (F1) nothing in the run's output records which `rep?` checks ran;
  - (F2) `varOf` reads the representative unchecked.
- That audit means generalizing the signed run bodies, at 1,200–2,500 lines: about route A's cost.
  Route A makes the executed representative lawful unconditionally. A semantic hypothesis (C-b)
  would be cheap, but no run can check it.

**The caveat, kept:**
- C-S2 (`integrateE_completeOn`) covers `runE` with a **lawful** representative.
- `exists_lawfulRep` (`Risch/S2b/Final.lean`) shows one exists.
- The compiled representative `repT` (`Quot.unquot`, used only in `Test/`) is **unproved lawful
  until route A**. Executed runs such as `Test/S2bRunE.lean` are tests, not instances of C-S2.

**Signed off:** the statement-check changes of commit `5547843b`:
- `scripts/gen_s2b_statements.py`;
- the six new perturbations in `scripts/test_s2b_statements.py`;
- the regenerated `Test/S2bStatements.lean`.

**Next:** the S2b-S gate (branch `s2b-s`). Then route A as its own stage: a scoping pass and
estimate first (a canonical reduced `FQpair` with a checked coprimality certificate;
`rep := Quotient.lift canon` replacing `repT`), stopping for the lead's decision.

### S2b-S gate: FAILED (2026-12-08), a statement check over its time limit

**Record:** `106a242a26b15f0fd820c24aed04364e03cdaa0d` (merge of `s2b-s` at `b62b43f9` into main
`ceedf891`; copy in `~/scratch/ci-local/records/`). FAILED in 0h49m28s, not busy: mean 0.9 busy
cores outside the container. Nothing was pushed.
- **The only failure:** step 8 (trust-base self-tests), `test_s2b_statements.py`: **timeout** at
  1,213.1 s, over its 1,200 s limit (`scripts/run_selftests.py` `LIMITS`, lead 2026-12-03). Every
  other step passed or was skipped as irrelevant.
- **Cause: the check's cost grew past its limit.** Its gate times at 2 compiles at a time:

  | Gate record | Negative controls | Time |
  |---|---|---|
  | `0bb05602` | 130 | 490.6 s |
  | `d7b6d7f6` | 130 | 527.0 s |
  | `7b44d125` | 137 | 938.1 s |
  | `1a391977` | 146 | 979.9 s |
  | `fcd41bce` | 146 | 994.6 s |
  | daily `28568694` | 146 | 615.6 s |
  | this gate | 152 | killed at 1,213 s |

  - Solo now, measured 2026-12-08: **1,053 s wall** at 2 at a time (154 compiles, passed).
  - Each compile elaborates the whole generated file (3,018 lines), so the cost grows with lines ×
    controls. The 1,200 s limit was set at ~4× a 295 s solo time; that margin is gone.
- **Not a re-run case:** the record says not busy, and the step is not one of rule 12's
  timing-sensitive exceptions.

**Proposed fix (trust base, CI scripts: for the lead's sign-off; nothing changed):**
- **(a) Now:** `LIMITS["test_s2b_statements.py"]` from 1,200 to 2,400 s (~2.3× solo; gates have run
  it up to 1.6× slower than a quiet run). With its self-test case updated.
- **(b) Then:** make each perturbation compile only its own section of the generated file, not the
  whole file. Most perturbations touch one section, so this should cut the check several-fold and
  stop the growth. It changes `test_s2b_statements.py`'s logic, so it needs its own sign-off and
  negative controls. (b) alone would also do, but it is more work before the gate.
- Alternative to (a): `--jobs 4` for this script inside step 8, which already runs 4 scripts at a
  time.

**The lead's decision (2026-12-08), verbatim:**

> Decisions: (1) raise test_s2b_statements.py's per-script limit in
> scripts/run_selftests.py to 2,400 s with its self-test case updated
> (trust base, signed off) and re-gate s2b-s; then, as your next
> infrastructure item, compile each perturbation against its own section
> of the generated file instead of the whole file (bring for sign-off with
> negative controls showing each perturbation still fails). (2)/(3) Route
> A: first the runtime spike, no proofs: measure canon (gcd plus
> certificate check) on the values the existing tests read, including
> whether it's needed on every read or only where rep is called, and stop
> with the numbers. A2 is the design if we proceed; the decision waits on
> the spike.

**Done:** `LIMITS["test_s2b_statements.py"]` is 2,400 s, and `scripts/test_run_selftests.py`'s case
expects 2,400.
- The self-test passes.
- Negative control: the updated self-test run against the previous `run_selftests.py` (1,200 s)
  fails on exactly that case (rc 1).

## Route A: scoping pass and estimate (2026-12-08; read-only, for the lead's decision)

**Goal (the lead, 2026-12-08):** a canonical reduced `FQpair` with a checked coprimality
certificate, and `rep := Quotient.lift canon` replacing `repT`. Then C-S2 covers executed runs
unconditionally, since `rep` is lawful by construction (`FQ.mk (canon p) = ⟦p⟧`).

### What exists (checked 2026-12-08)

- **`SP`** (`Risch/FF/Poly.lean`): recursive sparse polynomials, `c z | p v [(e, a)…]`, with the
  top variable outermost.
  - `WF`: exponents strictly decreasing, nonzero coefficients, the leading exponent positive,
    coefficients in lower variables.
  - Proved: the zero test is complete (P-S6, `den_eq_zero_iff`). **Not proved:** canonicity (WF and
    equal meaning imply equal terms).
- **`SP.gcd`** (`Poly.lean:793`): content plus primitive PRS. It is **fuel-bounded** (`fuel = 4096`)
  and returns `1` when the fuel runs out, which is not a gcd. It is untrusted: `FQpair.simp`, `mul`
  and `add` use it only through checked division.
- **Mathlib (pinned; each name `#check`ed 2026-12-08):**
  - `UniqueFactorizationMonoid (MvPolynomial (Fin 3) ℤ)` (instance found);
  - `UniqueFactorizationMonoid.toNormalizedGCDMonoid`; `IsRelPrime`; `IsCoprime`;
  - `Polynomial.content`, `primPart`, `IsPrimitive`;
  - the Gauss lemma `Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map`, and
    `IsPrimitive.isUnit_iff_isUnit_map`;
  - `Polynomial.isCoprime_map`, `Polynomial.resultant`;
  - `MvPolynomial.finSuccEquiv`, `optionEquivLeft`; `Encodable`; `EuclideanDomain.gcd_eq_gcd_ab`.
- **`repT`:** defined in 18 `Test/` files, each with its own `Quot.unquot` copy, and named in a
  comment in `Risch/S2b/Final.lean`.

### A finding the earlier estimate (1,500–2,800) did not count: the failed-check branch

- `Quotient.lift canon` needs `canon` **constant on classes**: `p ≈ q → canon p = canon q`.
- With an untrusted producer and a checked certificate, `canon p` is "the certified reduced pair if
  the check passes, else …". The `else` branch must also return the class's canonical pair.
  Otherwise two equivalent pairs, one whose certificate passes and one whose certificate fails,
  map to different results, and the lift cannot be formed.
- So one of these is needed:
  - **(A1) The producer proved complete.** That is a proof of a gcd algorithm, with the fuel
    replaced by well-founded recursion: the earlier "gcd proof" variant.
  - **(A2) A fallback search** over (candidate, certificate) pairs in a fixed enumeration, returning
    the first whose certificate passes.
    - It is computable (`Nat.find` over a decidable check), and in practice it never runs, since the
      fast producer answers first.
    - Its termination needs an **existence theorem**: every class has a reduced, normalized pair
      with a valid certificate. That is completeness of the certificate language, a mathematical
      proof, not an algorithm proof.
    - Both branches then return certified pairs, so by uniqueness both return the class's reduced
      form.
- **Recommended: A2.** The producer stays untrusted and fast, and the proofs are algebra over
  Mathlib (Gauss lemma, UFD), not invariants of a pseudo-remainder sequence.

### Components and estimate (raw new lines; A2)

| # | Component | Estimate |
|---|---|---|
| 1 | `SP` canonicity: `WF x → WF y → den x = den y → x = y` (induction on the recursive form, with P-S6) | 300–600 |
| 2 | Coprimality certificate and checker (computable): recursive in the variables. A Bézout identity `s·n + t·d = r` with `r` free of the eliminated variable, then the contents' coprimality one level down. Its soundness: a valid certificate implies `IsRelPrime (denK n) (denK d)` (degree argument, `finSuccEquiv`) | 600–1,200 |
| 3 | Untrusted producer of certificates: an extended PRS with cofactors (code only, no proofs) | 200–400 |
| 4 | Existence: every class has a reduced, sign-normalized pair with a valid certificate. Needs the Gauss lemma, Bézout over the fraction field, clearing denominators, and induction on the variables. Also **representability**: every polynomial in variables `≤ k` is `den` of some WF `SP` (a `toSP` and its proof) | 600–1,200 |
| 5 | Uniqueness of reduced, normalized pairs in a class (UFD, units `±1`, sign by the leading integer, then item 1) | 300–500 |
| 6 | `canon`: fast path (untrusted gcd, checked division, sign normalization, certificate) plus fallback search (`Encodable` for `SP` and certificates); class invariance from items 4–5; `rep := Quotient.lift canon`; lawfulness | 250–500 |
| 7 | Replace `repT` in the 18 test files (one shared definition); runtime check that the runs keep their times | 100–250 |
| 8 | Signed statements' pins, perturbations, tests with negative controls (forgeries of certificates: zero `r`, `r` still using the variable, wrong cofactors), and a mutation spec for the checker | 200–400 |
| | **Total** | **2,550–5,050** |

- This is above the earlier 1,500–2,800. The difference is items 4 (existence and
  representability) and 6's fallback, which the earlier scoping did not count.
- With the ~2× that the lead applies to composition-proof estimates at later stages (ARCHITECTURE
  §G; S1's actuals), plan for up to ~5,000–10,000.
- **A1 instead** (prove a well-founded gcd correct; no certificate, no fallback search): items 2–4
  and 6's search become a gcd correctness proof (PRS invariants, content multiplicativity, the Gauss
  lemma anyway), estimated 1,800–3,500. Total about 2,750–5,350: similar, with more algorithm proof.

### Risks

- **Runtime.** `canon` runs on every read of the representative: a gcd, two checked divisions and a
  certificate check per value. Today `Test/S2bRunE.lean` takes 14.9 s.
  - A first milestone should measure the certificate's cost on the run's actual values: a spike
    with an untrusted producer and checker, no proofs, before items 1, 4 and 5 are built.
  - The fallback search is exponential, but runs only if the fast producer's certificate fails.
    Any such case found is a producer bug to fix, and a test.
- **Item 4's math** is the largest uncertainty: Gauss-lemma plumbing between `MvPolynomial (Fin
  (k+1)) ℤ` and polynomials over the lower ring, in Mathlib's API.
- **Definitions needing sign-off:** the certificate language and checker (a new checker: CLAUDE.md
  "Definitions need human sign-off"), `canon`, and the new `rep`. These are new definitions that
  C-S2's instance with `rep` depends on.

### Proposed order, if the lead goes ahead

1. **Spike** (scratch, no proofs): the producer and checker, and `canon`'s fast path on the values
   of `Test/S2bRunE.lean` and `Test/S2bP.lean`. Measure the runtime; count certificate failures.
   **Stop and report.**
2. A draft with the definitions (certificate, checker, `canon`, `rep`) and the statements of items
   1, 2, 4, 5 and 6, for sign-off, with the pre-sign-off checklist.
3. The build, with a checkpoint at ~2,500 and a trigger at ~5,000 lines (to be set at sign-off).

### Decisions for the lead

- **(R1)** Go ahead with route A as A2 (certificate and fallback search; recommended), as A1
  (proved gcd), or defer it.
  - Route A changes no answer, only C-S2's coverage of executed runs. The caveat stays recorded
    until then.
- **(R2)** If going ahead: start with the spike (step 1 above), and stop after it.

## Route A: runtime spike (2026-12-08; no proofs)

The lead (2026-12-08): "Route A: first the runtime spike, no proofs: measure canon (gcd plus
certificate check) on the values the existing tests read, including whether it's needed on every
read or only where rep is called, and stop with the numbers. A2 is the design if we proceed; the
decision waits on the spike."

**Spike.** `notes/decisions/0051-draft/routea/Spike.lean` (scratch, `#eval`, interpreted; run with
`lake env lean` against the S2b-S build, 4.8 GB, 33 s wall). `canon` there is the fast path of A2:
the untrusted `SP.gcd`, `divExact` (checked), the sign of the denominator, a same-class check
`n'·d = n·d'`, then an untrusted producer (an extended pseudo-remainder sequence in the top
variable, recursing into coefficients) and a checker for a recursive coprimality certificate
(`unit i` / `ints` / `lvl v s sub`: `Σ sᵢLᵢ` nonzero and free of `v`, then the coefficient list in
`v`). Representatives compared: `repT` (`Quot.unquot`), `repG` (canon without the certificate),
`repC` (canon with it; traces any certificate, pair or same-class failure). `repCount` traces each
call with the pair's sizes; `repZ` returns the zero pair for every argument (if a run's answer is
unchanged under it, the run reads no representative).

**Where rep is read.** Only at the representative's call sites: `rep?` (`freeOfVar`,
`denFreeOfVar`, `towerFreeOfVar`, `RelCert.check`, `SplitCert.check`, `irrCheck`, `ptDyn`'s
`decEntry`), `repsOf` (the root finder) and the builder's `varOf`. FQ arithmetic and equality never
call it, so canon is needed only where rep is called, not on every read of a value.

**The runs (`runE (towerBuilderFQ 0) rep true`).** The nine inputs of `Test/S2bRunE.lean` and
`Test/S2bP.lean` (i1–i5; `C'`, `eC1`–`eC3`):

| input | answer | rep calls | answer under `repZ` | repT | canon (gcd) | canon + cert |
|---|---|---|---|---|---|---|
| i1 `e·eˣ` | gen integral | 0 | same | 397 ms | 402 ms | 398 ms |
| i2 `exp(x²)` | viaP notElementary | 0 | same | 148 ms | 147 ms | 147 ms |
| i3 `log(x·e·e)` | gen integral | 0 | same | 389 ms | 393 ms | 391 ms |
| i4 `eˣ/(eˣ+e)` | gen integral | 0 | same | 2,957 ms | 2,926 ms | 2,937 ms |
| i5 `e·eˣ/x` | gen notElementary | 0 | same | 389 ms | 388 ms | 388 ms |
| `C'` (S2bP) | refused notFree | 0 | same | 2,175 ms | 2,173 ms | 2,155 ms |
| `eC1` | gen integral | 0 | same | 1,583 ms | 1,588 ms | 1,585 ms |
| `eC2` | gen integral | 0 | same | 1,579 ms | 1,583 ms | 1,583 ms |
| `eC3` | gen integral | 0 | same | 1,528 ms | 1,529 ms | 1,552 ms |

(best of 3; the differences are noise, ±1.5%). None of these runs reads a representative: their
routes (viaP, gen, and the notFree refusal) decide before any `rep?`/`repsOf` site.

**Direct reads (positive control and per-call cost).** The cases of `Test/S2bR.lean` and
`Test/Adr59FQ.lean` that call `rep` directly; 29 calls in all (the trace fires, so the zero rep
count above is not a missing trace), and `repZ` changes the answer of every case that returns true
or a root:

| case | rep calls (pair sizes n/d) | repT | canon (gcd) | canon + cert |
|---|---|---|---|---|
| `freeOfVar c₁` | 1 (2/1) | 2 µs | 7 µs | 8 µs |
| `freeOfVar (c₁²+1/c₁)` | 1 (4/2) | 5 µs | 27 µs | 54 µs |
| `freeOfVar c₀` | 1 (2/1) | 2 µs | 7 µs | 8 µs |
| `freeOfVar (c₀c₁)` | 1 (3/1) | 3 µs | 11 µs | 12 µs |
| `freeOfVar (c₀−c₀+c₁)` | 1 (2/1) | 2 µs | 7 µs | 8 µs |
| `towerFreeOfVar Tok` | 3 | 5 µs | 29 µs | 19 µs |
| `towerFreeOfVar TbadE2` | 6 | 19 µs | 43 µs | 48 µs |
| `RelCert.check` honest | 1 (1/1) | 47 µs | 50 µs | 51 µs |
| `RelCert.check` `[0,0]` | 0 | 22 µs | 22 µs | 22 µs |
| roots, two roots | 3 (≤6/4) | 2.03 ms | 2.11 ms | 2.19 ms |
| roots, distractor | 4 (≤4/1) | 1.01 ms | 1.03 ms | 1.03 ms |
| roots `gO` | 4 (≤6/1) | 1.86 ms | 1.89 ms | 1.90 ms |
| roots, reparametrized `1/c₀` | 3 (≤6/4) | 3.29 ms | 3.34 ms | 3.38 ms |

(best of 20; sizes are `SP` node counts). Same answers with all three representatives in all 22
cases; **0 certificate failures, 0 pair or same-class failures**.

**Reading.** Per call, canon costs 5–50 µs on these values (the certificate adds up to 27 µs on the
largest, `c₁² + 1/c₁`); in the root finder it adds 1–8%, and on the run inputs 0% because no run
reads a representative. Limits: interpreted, not compiled; small values (at most 6 `SP` nodes): the
inputs that reach the relation route and `ptDyn` through `runE` (S2bC1/C2's) were measured through
their direct checks (`RelCert.check`, `freeOfVar`), not through whole runs; the slow path of A2 (the
`Nat.find` search when the fast certificate fails) never ran. Untested here: values with large
gcds (the fast producer's fuel and the PRS's coefficient growth), which the A2 search would make
correct but slow.

## Route A: A2 design (2026-12-08; for sign-off, no proofs)

The lead (2026-12-08): "Route A: go. Write the A2 design as an ADR section first and stop for
sign-off before proofs. Its test plan must include: (a) whole runE runs that take the relation
route, ptDyn and the root finder, checking that rep is called and the answers agree across
representatives; (b) compiled (not #eval) timings on larger values, including large gcds; (c) at
least one case where the fallback search runs."

**Goal.** A computable, lawful representative `repCanon : FQRep`, built as `Quotient.lift canon`,
with no `implemented_by`. Then C-S2 (`integrateE_completeOn`) covers the executed run
`runE (towerBuilderFQ k) repCanon`, and the caveat "C-S2 covers `runE` with a lawful
representative; `repT` is unproved lawful" is discharged for that run.

### Definitions (new; each needs sign-off: a new checker and the representative a headline instance depends on)

New file `Risch/FF/Canon.lean`, importing `Risch/FF/Field.lean` and below; nothing in `Risch/S2b`
changes except one new corollary (A2-S8).

- **A2-D1 `CopCert`** (the certificate language):
  `inductive CopCert | unit (i : ℕ) | ints | lvl (v : ℕ) (s : List SP) (sub : CopCert)`.
- **A2-D2 `CopCert.check (b : ℕ) : CopCert → List SP → Bool`**: list coprimality, with the variable
  bound `b` (`k + 1`). It is computable, and its recursion is structural in the certificate.
  - `unit i`: `L[i]?` is `c 1` or `c (-1)`.
  - `ints`: every element is a constant (`lvl < 0`), and the integer gcd of the list is `1`.
  - `lvl v s sub`: all of the following hold:
    - `s.length = L.length`;
    - every `sᵢ` passes `wfB` and `bdB b` (so the sum is a well-formed `SP` and its zero test is
      complete, by `wf_add`, `wf_mul` and P-S6);
    - every `Lᵢ` has `lvl ≤ v`;
    - `r := Σ sᵢ·Lᵢ` (`SP.mul`, `SP.add`) has `r.isZero = false` and `r.lvl < v`;
    - `check b sub (coeffsV v L)`, where `coeffsV v L` replaces each `Lᵢ` with `lvl = v` by its
      coefficients in `x_v` (`terms v`) and keeps the others.
- **A2-D3 `lint : SP → ℤ`**, the leading integer coefficient: `lint (c z) = z`, `lint (p _ []) = 0`,
  `lint (p _ ((_, a) :: _)) = lint a`. It is the sign normalization; units of `ℤ[c₀…c_k]` are `±1`.
- **A2-D4 `okCanon (x : FQpair k) (n d : SP) (cert : CopCert) : Bool`**, the decidable
  acceptance. All of the following:
  - `n` and `d` pass `accept`;
  - `d.isZero = false`;
  - `0 < lint d`;
  - `(sub (mul n x.d.val) (mul x.n.val d)).isZero` (the same class, decided; complete by P-S6);
  - `CopCert.check (k + 1) cert [n, d]`.
- **A2-D5 `canonFast (x : FQpair k) : Option (SP × SP × CopCert)`** (untrusted, no proofs). This is
  the spike's fast path:
  - the gcd `SP.gcd`, then `divExact`;
  - the sign of `lint`;
  - the extended PRS producer of the certificate (`extPair`, `produce`).
- **A2-D6 enumerations `decSP : ℕ → SP` and `decCert : ℕ → CopCert`**, surjective, and
  `cand : ℕ → SP × SP × CopCert` through `Nat.unpair`.
  - The order puts small values first: constants, then single variables with small exponents.
    This lets test (c)'s fallback cases finish in at most ~10⁵ candidates (to be measured).
  - Fixed once signed: `canon`'s result does not depend on the order (A2-S6), only its speed does.
- **A2-D7 `canonWith (fast : ∀ {k}, FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) :
  FQpair k`**:
  - if `fast x = some (n, d, c)` and `okCanon x n d c`, the pair `(n, d)`;
  - otherwise the pair of `cand (Nat.find (exists_okCanon x))`, the **fallback search**.
- **A2-D8** `canon := canonWith canonFast`, and
  `repCanon : FQRep := fun {k} => Quotient.lift (canon (k := k)) canon_respects`.

### Statements (the proof obligations; text to be drafted in Lean for sign-off with the definitions)

| # | Statement | Plan (Mathlib names to be `#check`ed at the draft, rule 1) |
|---|---|---|
| A2-S1 | `SP` canonicity: `WF x → WF y → varsBelow (k+1) x → varsBelow (k+1) y → denK k x = denK k y → x = y` | Induction on the recursive form, with P-S6 and `finSuccEquiv` |
| A2-S2 | The checker is sound: `check (k+1) c L = true → (∀ l ∈ L, WF l ∧ varsBelow (k+1) l) → ∀ g, (∀ l ∈ L, g ∣ denK k l) → IsUnit g` | `lvl`: a common divisor using `x_v` divides `r ≠ 0`, which is free of `x_v` (degree in `x_v`), so it is free of `x_v` and divides every coefficient. `ints`: `Int.gcd`. `unit`: trivial |
| A2-S3 | Existence: `∀ x : FQpair k, ∃ i, okCanon x (cand i) = true` | Representability (`∀ P, ∃ x WF and bounded with denK k x = P`); the reduced form in the UFD (normalized gcd); the sign; the certificate's **completeness** for coprime lists (induction on the top variable: Gauss lemma `IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map`, Bézout over the fraction field's polynomial ring, clearing denominators gives `r` free of `x_v`; the coefficient list stays coprime); surjectivity of `cand` |
| A2-S4 | Uniqueness: `okCanon x n d c → okCanon x n' d' c' → n = n' ∧ d = d'` | A2-S2 gives both coprime; `n·d' = n'·d` gives `d ∣ d'` and `d' ∣ d`, associated by a unit `±1`; `lint` fixes the sign; then A2-S1 |
| A2-S5 | Class invariance: `x ≈ y → okCanon x = okCanon y` | Transitivity of the setoid |
| A2-S6 | `canonWith f x = canonWith g x` for any `f`, `g`; `x ≈ y → canon x = canon y` (`canon_respects`); `canon x ≈ x` | A2-S3–S5 |
| A2-S7 | `repCanon` is lawful: `FQ.mk (repCanon x) = x` | A2-S6 |
| A2-S8 | `ExpCompleteOn S2bInR (runE (towerBuilderFQ k) repCanon)` | C-S2 with A2-S7 |

A2-S6's independence from the fast producer is the point of the fallback. The producer is never
trusted: any `fast` gives the same function, and a failing fast path changes only the speed.

### Pre-sign-off checklist (to be completed on the Lean draft)

- **Rule 9c.**
  - `x` is problem data (the value the run reads).
  - `fast x` is a witness (`n`, `d`, the certificate), checked by `okCanon` against `x`.
  - The fallback's candidates are computed (`cand i`).
  - Nothing is supplied.
- **Degenerate rows (each a `#guard` or a theorem in `Test/FFCanon.lean`):**
  - `0/d` gives `(0, 1)`, with certificate `unit 1`;
  - `2/4` gives `1/2` (`ints`);
  - `1/(−2)` gives `−1/2` (sign);
  - `n = d` gives `1/1`;
  - a constant denominator over a polynomial numerator;
  - `c₀/c₀²` gives `1/c₀`;
  - the gcd's fuel exhausted (`SP.gcd` returns `1`, not a gcd): the certificate fails, then the
    fallback runs;
  - an empty list for `check` (`ints` over `[]` has gcd `0`, so it is rejected);
  - `L` with a zero element (`[0, d]` is coprime only when `d` is a unit).
- **Forgeries of the checker (rule 9b; permanent `= false` tests):**
  - `r = 0`;
  - `r` still containing `x_v`;
  - `s` too short or too long;
  - a non-WF cofactor (a trailing zero term, so that `r`'s zero test would be incomplete);
  - a cofactor with a variable over the bound;
  - `ints` with gcd 2;
  - `unit i` out of range, or on `c 2`;
  - `lvl v` with `v` below some `Lᵢ`'s level;
  - a `sub` certifying another list.
- **`okCanon` forgeries:**
  - a non-reduced pair (`2/4` with a valid-looking certificate for `[1, 2]`);
  - the wrong sign;
  - a pair of another class;
  - an out-of-bound or non-WF `n`.
- **Mutation spec** (`mutate_common.py`, library mode, `--strict-listings`) on A2-D2 and A2-D4,
  killed by these tests.

### Test plan

**(a) Whole `runE` runs on the three paths.**
- For each path, one or more in-scope inputs whose run calls `rep` (a counting wrapper in `Test/`;
  `implemented_by` is allowed there). For each input:
  - `#guard`s that the count is positive;
  - the answer differs under the zero representative, so `rep` matters;
  - the answer is the same with `repT`, `repCanon`, and `canonWith (fun _ => none)` where that is
    affordable (the fallback for every read).
- Paths and inputs:
  - **ptDyn and the freedom check.** Probed 2026-12-08 (spike, `#eval`). Inputs with logs of
    constants read `rep`; the read sites are to be attributed to `ptDyn`/`ledgerFreeAt` against the
    builder in the test itself:

    | input | `runE` answer | `rep` calls | under the zero rep | canon + certificate |
    |---|---|---|---|---|
    | `log 2·eˣ` | gen integral | 9 | refused notFree | gen integral |
    | `exp(x·log 2)` | gen integral | 9 | refused notFree | gen integral |
    | `exp(x·log 2)·exp(x·log 3)` | gen integral | 29 | refused notFree | gen integral |
    | `exp(x·log 2)·exp(x·log 4)` | gen integral | 15 | refused notFree | gen integral |
    | `exp(x·log(1+e))` | gen integral | 83 | refused notFree | gen integral |

  - **The root finder: no `runE` input found yet that reaches it through `rep`.** These inputs call
    `rep` 0 times, and their answers are unchanged under the zero rep:
    - `1/(x² − e²)` (roots `±1/(2e)`);
    - `1/(x² − e)`;
    - `1/(x − e)`;
    - `eˣ/(e²ˣ − e²)`;
    - `log(x + e)`.

    Whether `runE`'s parameters reach `rootFinderFQ`'s `repsOf` at all, and on which inputs, is the
    first task of the test work. If no in-scope input does, the root finder is covered by whole
    `rootFinderFQ` runs (Adr59FQ's inputs: 3–4 `rep` calls each, measured in the spike). That
    finding goes back to the lead (decision Q3).
  - **The relation route: not reachable through `runE` as signed.** `runE` fixes the proposer
    `relDyn := fun _ _ _ => []`, so `relRoute`'s `find?` never evaluates a candidate. No `runE`
    run reaches `RelCert.check`, `irrCheck` or `SplitCert.check`, the route's `rep` reads.
  - **Proposed for the relation route:** whole runs of `integrateE` with S2bC1/C2's test proposer
    `relS` (all other parameters `runE`'s), with the same three checks. Covering it through `runE`
    itself would need a non-empty `relDyn`: a change to a signed definition, not proposed here
    (decision Q1).

**(b) Compiled timings on larger values.**
- A benchmark executable (compiled, not `#eval`).
- On generated pairs `g·a / g·b` with `g`, `a`, `b` random in 1–3 variables:
  - total degree 2–12;
  - coefficients up to 10⁶;
  - `g` of growing size, so the gcds are large.
- Measured, per size:
  - `canonFast`, `okCanon` and the whole `canon`, against `repT`;
  - the fast path's failure count: any failure means the fallback search, impractical at these
    sizes.
- Also the root finder's and `runE`'s times on (a)'s inputs, compiled, with `repT` and `repCanon`.
- **Where it lives (decision Q2):** a scratch Lake package in `~/scratch` that requires the
  worktree by path, so the pinned `lakefile.toml` is unchanged (CLAUDE.md). The numbers go in the
  ADR. A permanent `lean_exe` in `lakefile.toml` needs the lead's explicit approval.

**(c) The fallback search runs.**
- `#guard canonWith (fun _ => none) x == canon x` on small values: `0`, `1`, `2/4`, `−1/2`, `c₀`,
  `c₀/c₀²`, `(c₀+1)/c₀`, each with its candidate index printed.
- `canonWith` with a forging fast producer (a non-reduced pair with a certificate for another
  list), where `okCanon` rejects and the fallback answers.
- A2-S6's theorem states the same for all `fast`; these show that the search terminates in
  practice on small values.

**Expectations.** Every existing test's answer is unchanged by `repCanon` (rule 14: any change is
recorded; an `integral`/`notElementary` flip stops the work). `repT` stays in tests where it is
compared.

### Risks and decisions for the lead

- **A fast-path failure on a large value hangs the run.** The fallback is a search over all
  candidates; it terminates (A2-S3), but not in practice beyond tiny values.
  - Soundness and C-S2 are unaffected; this is a liveness risk.
  - Mitigations:
    - (b) measures the failure rate;
    - the producer's fuel is derived from the input (as in ADR 0059's M-3), not the fixed
      `fuel = 4096`;
    - every failure found becomes a producer fix and a test.
- **Q1:** cover the relation route in (a) by `integrateE` with `relS`, since `runE` cannot reach
  it (proposed).
- **Q2:** compiled benchmark in a scratch Lake package (proposed), or a `lean_exe` in
  `lakefile.toml` (needs the lead's approval of the change).
- **Q3:** if no in-scope `runE` input reaches the root finder's `rep` reads, accept whole
  `rootFinderFQ` runs for that path (proposed).
- **Estimate.** As scoped: 2,550–5,050 raw (plan to ~2×). `decSP`'s surjectivity is in item 6. The
  test plan's (a)–(c) and the benchmark fall within items 7–8's 300–650, plus ~150–300 for the
  benchmark.
- **Order after sign-off:**
  1. the Lean draft of D1–D8 and S1–S8, with the checklist; stop for sign-off of the text;
  2. S2, S1, S4, then S3, the largest uncertainty, with a checkpoint at ~2,500 lines and a trigger
     at ~5,000;
  3. S5–S8;
  4. the tests and the benchmark.

## Route A: A2 Lean draft (2026-12-08; for sign-off of the text)

The lead (2026-12-08): "A2 design: signed off. Q1: yes, whole integrateE runs with relS. Q2: yes, a
scratch Lake package; keep a copy of it with the numbers in the ADR's evidence folder so the
benchmark can be re-run. Q3: yes, whole root-finder runs, and record in the ADR that no runE input
reaches the root finder through rep. Proceed with proofs. If test (b) shows the fast path failing
on realistic values, fix the producer before merging."

Step 1 of the design's order is this draft: the definitions and statements in Lean, with the checklist.
The work stops here for sign-off of the text, before S1–S4's proofs.

**Files (branch `s2b-routea`):**
- `Risch/FF/Canon.lean`: A2-D1–D8, A2-S1–S7.
- `Risch/S2b/CanonRun.lean`: A2-S8.
- `Test/FFCanon.lean`: the checker and `okCanon`, 34 `#guard`s.
- `Test/FFCanonRun.lean`: `canon`, the fast path and the fallback, 21 `#guard`s.
- `notes/decisions/0051-draft/routea/mutants.json`.
- Both new modules are imported from `Risch.lean`.

**Proved / unproved.**
- **Proved here,** from the unproved S1–S4 and S3a:
  - S5 (`okCanon_congr`);
  - S6 (`canonWith_eq`, `canon_respects`, `canon_equiv`);
  - S7 (`repCanon_lawful`);
  - S8 (`integrateE_completeOn_repCanon`).
- **Unproved (`sorry`, 5):**
  - S1 `SP.eq_of_denK_eq`;
  - S2 `CopCert.check_sound`;
  - S3 `exists_okCanon`;
  - S3a `Enum.cand_surjective`;
  - S4 `okCanon_unique`.

The derivations of S5–S8 compile against S1–S4's statements as written, so those statements are
strong enough for C-S2.

**Differences from the design's text:**
1. **A2-D3 reuses `SP.lint`** (`Risch/FF/Poly.lean`), which already exists with the designed
   equations.
2. **A2-D4 writes `accept`'s condition directly** (`wfB n && bdB (k + 1) n`, the same for `d`).
   `okCanon` is then one Boolean conjunction. `ofOk` builds the pair from it, through
   `okCanon_parts`.
3. **A2-D7's search is `Enum.findFrom`, not `Nat.find`.** `findFrom` is a tail-recursive loop
   returning `{i // P i = true}`, with termination measured by `Nat.find h - j`. Its value is
   `Nat.find`'s.
   - Why: in the first mutation run, `Nat.find`'s `Nat.findX` recursed 871,356 frames deep in the
     interpreter on an endless search, and the process aborted (exit 134; mutant M22).
   - With `findFrom` the same mutant runs at constant memory (824 MB) until the time limit.
   - Either way it is a liveness matter: no statement depends on how the search is written.
4. **The fast path has explicit fuels** (`canonFastF gf f`). `canonFast` uses
   `fuelFor n d = max 4096 (4 · (size n + size d))` for both, so the fuel comes from the input (the
   design's mitigation). The degenerate row "gcd fuel exhausted" runs it with `gf = 0`.

### Checklist

**1. Rule 9c.**

| input | of | classification |
|---|---|---|
| `x : FQpair k` | `okCanon`, `canonWith`, `canonFast` | problem data: the value the run reads |
| `n`, `d`, `cert` | `okCanon` | witnesses: from `fast x` or from `cand i`; all checked against `x` |
| `L` | `CopCert.check` | computed: `[n, d]` from the witnesses, then `coeffsV v L` at each level |
| `s` (cofactors), `v`, `sub` | `CopCert.check` | witnesses (the certificate) |
| `fast` | `canonWith` | an untrusted producer: by A2-S6 it changes nothing but the speed |
| `i` | the fallback | computed: the first accepted index |

Nothing is supplied as problem data.

**2. Degenerate rows.** Each is a `#guard`. "Run" means `Test/FFCanonRun.lean`, "checker" means
`Test/FFCanon.lean`.

| row | test |
|---|---|
| `0/d` gives `(0, 1)` | run: `canon (0/c₀)`; fallback: `canonWith none' (0/1)`, `(0/c₀)` |
| `2/4` gives `1/2` (`ints`) | run: `canon x24`, `canonWith none' x24` |
| `1/(−2)` gives `−1/2` (sign) | run: both |
| `n = d` gives `1/1` | run: `canon ((c₀+1)/(c₀+1))`; fallback `1/1` |
| constant denominator, polynomial numerator | run: `(2c₀+2)/4 = (c₀+1)/2` |
| `c₀/c₀²` gives `1/c₀` | run: `canon`; also negated, `c₀/(−c₀) = −1/1`, and two variables `c₀c₁/(c₀c₁+c₁) = c₀/(c₀+1)` |
| the gcd's fuel exhausted | run: `canonFastF 0 4096 x24` answers the unreduced `(2, 4)`; `okCanon` rejects it; `canonWith (canonFastF 0 4096) x24 = 1/2` |
| an empty list | checker: `check .ints [] = false` (gcd 0) |
| a zero element | checker: `[0, 1]` accepted (`unit 1`); `[0, 2]` rejected by `unit` and by `ints` |
| a zero denominator | checker: `okCanon (0/1) 0 0 = false` |

- **Against the statements' hypotheses:**
  - S2 assumes every element of `L` is well-formed and bounded. `okCanon` checks both before
    `check` reads `[n, d]`, and `coeffsV` keeps both (coefficients of a WF polynomial are WF and in
    lower variables).
  - S4 needs no hypothesis beyond the two acceptances.
  - S1's rows (zero, constants, the same value in two variables) are covered by S4's uses.
    Machine tests of S1 itself come with its proof.
- **Characteristic `p` and the zero derivation:** not applicable. `FQ k` is `Frac ℤ[c₀…c_k]`,
  with no derivation in these statements.

**3. Honest-input controls.** Every forgery of the checker and of `okCanon` has an accepted honest
twin in `Test/FFCanon.lean`:
- `[c₀ + 1, c₀]` with `lvl 0 [1, −1] (unit 0)`;
- `[c₀, c₁]` with `lvl 1 [1, 0] (unit 1)`;
- `x24` with `(1, 2, unit 0)`;
- `c₀/1` with `(c₀, 1)`;
- `1/c₀` with `(1, c₀)`.

**4. No unstated signatures.**
- Every trusted definition has its statement:
  - `check`: S2;
  - `okCanon`: S4, S5, `okCanon_parts`, `ofOk_equiv`;
  - the enumerations: S3a;
  - `canonWith`: S6;
  - `repCanon`: S7.
- `canonFast` and `CanonFast.*` are untrusted and have no statement, by design: S6 states the
  result for every producer.

**5. Path coverage.** `canonWith` has three branches, each tested in the run file:
- `fast` accepted: `canon` on every degenerate row; `canonFast`'s answer on `c₀/c₀²` is accepted;
- `fast` rejected: the forging producers `(2, 4, unit 0)` and `(1, 3, unit 0)`, and `canonFastF 0 4096`;
- `fast` none: `canonWith none'`.

The end-to-end path (a whole `runE` run reading `repCanon`) is test plan (a), after S1–S4.

**6. Stand-ins.** None.

**7. Failure sites.**

| failure site | excluded by |
|---|---|
| the fast path's pair is of another class | `ofOk_equiv` (`okCanon`'s class conjunct, `cls_iff`) |
| the fast path's pair is unreduced, has the wrong sign, or differs between producers | `okCanon_unique`, `canonWith_eq` |
| a forged coprimality certificate is accepted | `CopCert.check_sound` |
| an accepted pair is not well-formed or not bounded | `okCanon_parts` |
| the fast path fails (`none`, or rejected) | `fallback_spec`, `exists_okCanon` |
| the fallback search never ends | `exists_okCanon`, `cand_surjective` |
| two pairs of one class give different representatives | `canon_respects`, `okCanon_congr` |
| `repCanon x` is not in `x`'s class | `repCanon_lawful` |
| C-S2's hypothesis on the representative is unmet for the executed run | `repCanon_lawful` (and `integrateE_completeOn_repCanon`, in `Risch/S2b/CanonRun.lean`) |

```
$ python3 scripts/check_failure_sites.py notes/decisions/0051-s2b-exp-over-K0.md --section "Route A: A2 Lean draft" --draft Risch/FF/Canon.lean
ok   row the fast path's pair is of another class: ofOk_equiv, okCanon, cls_iff
ok   row the fast path's pair is unreduced, has the wrong sign, or differs between producers: okCanon_unique, canonWith_eq
ok   row a forged coprimality certificate is accepted: CopCert.check_sound
ok   row an accepted pair is not well-formed or not bounded: okCanon_parts
ok   row the fast path fails (`none`, or rejected): fallback_spec, exists_okCanon
ok   row the fallback search never ends: exists_okCanon, cand_surjective
ok   row two pairs of one class give different representatives: canon_respects, okCanon_congr
ok   row `repCanon x` is not in `x`'s class: repCanon_lawful
ok   row C-S2's hypothesis on the representative is unmet for the executed run: repCanon_lawful, integrateE_completeOn_repCanon
failure-site check passed (9 rows, draft Risch/FF/Canon.lean)
exit 0
```

**8. Mutation table** (shared harness, library mode, the checker tests):

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/routea/mutants.json --strict-listings --root . --timeout 120
proofs sorried (rule 12): 17; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.2 s, peak 3985 MB)
M1 isUnitSP: -1 not a unit: 1 #guard failures, 0 other errors -> caught
M2 isUnitSP: everything a unit: 3 #guard failures, 0 other errors -> caught
M3 unit: out of range accepted: 1 #guard failures, 0 other errors -> caught
M4 ints: no level check: 2 #guard failures, 0 other errors -> caught
M5 ints: gcd nonzero instead of 1: 3 #guard failures, 0 other errors -> caught
M6 lvl: no length check: 1 #guard failures, 0 other errors -> caught
M7 lvl: no wfB on cofactors: 1 #guard failures, 0 other errors -> caught
M8 lvl: no bdB on cofactors: 0 #guard failures, 0 other errors -> survives (required by CopCert.check_sound: the cofactors are bounded: denK k (comb s L) = Σ denK k sᵢ · denK k Lᵢ, and denK_eq_zero_iff (r ≠ 0 in meaning) needs varsBelow (k + 1) r)
M9 lvl: no level bound on L: 0 #guard failures, 0 other errors -> survives (equivalent: Not the same function: it accepts more certificates, all sound. coeffsV keeps an element of level other than v whole, so a common divisor free of x_v still divides every element of the sub-list. Kept as in the signed design (A2-D2); the lead may drop it (ADR, route A draft, Q4).)
M10 lvl: r = 0 allowed: 1 #guard failures, 0 other errors -> caught
M11 lvl: r may contain x_v: 1 #guard failures, 0 other errors -> caught
M12 lvl: sub unchecked: 1 #guard failures, 0 other errors -> caught
M13 lvl: sub checks L itself: 2 #guard failures, 0 other errors -> caught
M14 coeffsV: lower levels dropped: 2 #guard failures, 0 other errors -> caught
M15 okCanon: no wfB n: 2 #guard failures, 0 other errors -> caught
M16 okCanon: no bdB n: 0 #guard failures, 0 other errors -> survives (required by okCanon_parts: bdB (k + 1) n = true: ofOk's numerator is a PolyK k (varsBelow (k + 1) n))
M17 okCanon: no wfB d: 1 #guard failures, 0 other errors -> caught
M18 okCanon: no bdB d: 0 #guard failures, 0 other errors -> survives (required by okCanon_parts: bdB (k + 1) d = true: ofOk's denominator is a PolyK k (varsBelow (k + 1) d))
M19 okCanon: d = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: The same function: d.isZero = true only for d = c 0, whose lint is 0, so the conjunct 0 < lint d already rejects it.)
M20 okCanon: either sign: 1 #guard failures, 0 other errors -> caught
M21 okCanon: no class check: 1 #guard failures, 0 other errors -> caught
M22 okCanon: class check crossed wrongly: 3 #guard failures, 0 other errors -> caught
M23 okCanon: no certificate: 2 #guard failures, 0 other errors -> caught
summary: 18 caught, 2 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

- The printed table is `notes/decisions/0051-draft/routea/mut3-split-tests.out`.
- **Listed survivors:**
  - **M8** (no `bdB` on the cofactors): required by `CopCert.check_sound`. `denK k (comb s L)` is
    nonzero only through `denK_eq_zero_iff`, which needs the bound. No test reaches it:
    soundness also holds in `ℤ[x_ℕ]` (through `den`), where out-of-bound cofactors are ordinary
    variables. The proof through `denK` needs the bound.
  - **M9** (no `lvl ≤ v` bound on `L`): listed as equivalent, but **it is not the same function**.
    It accepts more certificates, all of them sound: `coeffsV` keeps an element of another level
    whole, so a common divisor free of `x_v` still divides every element of the sub-list.
  - **M16, M18** (no `bdB` on `n`, on `d`): required by `okCanon_parts`, because `ofOk`'s pair
    needs `varsBelow (k + 1)`.
  - **M19** (no `d.isZero` check): the same function. `d.isZero` holds only for `c 0`, whose
    `lint` is 0.
- **First run, before the split into two test files** (`notes/decisions/0051-draft/routea/mut1-before-findFrom.out`; the
  abort's last frames: `m22-abort-tail.txt`):
  - M22 aborted the compile (above).
  - M13 hung in a fallback search.
  - The harness reports an aborted compile as `0 #guard failures, 0 other errors -> SURVIVES`.
    That is the safe direction (never counted as caught), but the abort is not named.
    `scripts/mutate_common.py` is in the trust base, so this is reported here and not changed.
  - After the switch to `findFrom`, both were `caught (timeout)` (`mut2-findFrom-one-test-file.out`).
  - After the split, the checker file catches both by `#guard` (above).

**9. Corpus reach.** None claimed. No test answer changes: `repCanon` is not yet used by any run.

**10. Non-vacuity.** Not applicable: no answer here quantifies over realizations. S7 is an
equation in `FQ k`.

**11. Routing.** Not applicable: no routing change. S8 is a corollary for one fixed instance.

### Finding: the fallback reaches constant values only

The fallback's candidate index grows like a tower of squares in the encoding's depth (`Nat.unpair`
nests three times per candidate, and again per term list).

| value | first accepted index |
|---|---|
| `0/1` | 441 |
| `1/1` | 404 |
| `−1/2` | 5,186 |
| `2/4` | 5,188 |
| `3/6` | 5,188 |
| `c₀/1` | ≥ 35,532,061,523 |

- The constant rows are the `#eval!` in `Test/FFCanonRun.lean`.
- `c₀`'s code is 188,499: `decSP 188499 = p 0 [(1, c 1)]`, checked by decoding
  (`notes/decisions/0051-draft/routea/EncCheck.lean`). It is `c₀`'s only well-formed representation.
- The interpreter checks roughly 10⁵ candidates a second (M22 reached 871,356 in 9.7 s,
  start-up included). So `c₀/1` alone would take about four days interpreted.

Consequences:
- **Test (c)** runs the fallback on constant values only (the run file's 6 cases, plus the
  forging and fuel-exhausted producers on `2/4`). The design's `c₀`, `c₀/c₀²` and `(c₀+1)/c₀`
  rows run through the fast path only.
- **Every non-constant value depends on the fast path in practice.** This is the design's stated
  risk, now measured. Soundness and C-S2 are unaffected.

### Decisions for the lead

- **Q4. M9: drop the `lvl ≤ v` conjunct from `CopCert.check`?** It is redundant for soundness, and
  dropping it makes the trusted checker smaller. Recommendation: drop it. The text above keeps it,
  as designed.
- **Q5. The enumeration's reach.**
  - (a) Keep `Nat.unpair` (constants only through the fallback; liveness only).
  - (b) Order candidates by a size measure, so small polynomials such as `c₀` come early. This
    adds an enumeration-by-size and its surjectivity proof, estimated at +300–600 raw.
  - Recommendation: (a). Test (b), the benchmark, then measures how often the fast path fails;
    that rate, not the fallback, decides liveness.
- **Q6. The draft's text (A2-D1–D8, S1–S8, the helpers above): signed off?** Then come S2, S1,
  S4 and S3, with the checkpoint at ~2,500 lines.

### The lead's decisions on the draft (2026-12-08) and the changes they made

The lead (2026-12-08): "A2: Q4 agreed, drop lvl ≤ v. Q5 agreed, keep the enumeration; if benchmark
(b) shows fast-path failures on realistic values, fix the producer before merging. Record in the ADR
that the fallback only reaches constants in practice, so liveness for non-constant values rests on
the fast path while soundness does not (S6). Q6: signed off on one condition. The proofs must be
about Nat.find, not a partial loop: keep Nat.find in the definition and attach the loop as its
compiled implementation with a proved equality (@[csimp], or implemented_by plus the lemma). If
that is already the case, say so and proceed with S2, S1, S4, S3, checkpoint at ~2,500 lines."

**Q6's condition was not already met.** The draft's `fallback` called the loop `findFrom` directly.
It now reads:

```lean
def findFirst {P : ℕ → Prop} [DecidablePred P] (h : ∃ i, P i) : ℕ := Nat.find h
def findFirstImpl … := (findFrom h 0 _).1   -- the tail-recursive loop, returning minimality too
@[csimp] theorem findFirst_eq_impl : @findFirst = @findFirstImpl   -- proved by Nat.find_eq_iff
def fallback (x) := ofOk x (cand (findFirst (exists_okCanon x))).… (Nat.find_spec (exists_okCanon x))
```

- **The proofs use `Nat.find`:** `fallback_spec` is `Nat.find_spec`, and `findFirst` unfolds to
  `Nat.find`.
- **`@[csimp]`, not `implemented_by`:** `implemented_by` is not allowed in `Risch/` (rule 3's
  `check_no_implemented_by.py`).
- **The `csimp` is on the wrapper `findFirst`, not on `Nat.find`.** A `csimp` on `Nat.find`
  itself would replace `Nat.find`'s compiled code in every module that imports this one. The
  equality is proved either way. If the lead prefers that form, the attribute moves to
  `Nat.find` in one line.
- **Checked:**
  - `canonWith (fun _ => none)` on `c₀/1` (about 3.6·10¹⁰ candidates) ran for the full 60 s
    limit at 824 MB, with no abort (`CsimpCheck.lean`).
  - **Control:** the same search through `Nat.find` directly, inside a definition like
    `fallback`, aborted after 9.0 s with 871,420 `Nat.findX` frames
    (`CsimpControl.lean`, `csimp-control-abort-head.txt`).

**Q4 (applied).** `CopCert.check`'s `lvl` case no longer checks `Lᵢ.lvl ≤ v`. Mutant M9 is removed
from the spec, with its listing.

**Q5 (recorded).**
- In practice the fallback reaches **constant values only** (the finding above: `c₀/1` sits at
  index 35,532,061,523).
- So **liveness for non-constant values rests on the fast path, while soundness does not.** By
  A2-S6 (`canonWith_eq`), `canon` is the same function whatever the fast path does. A fast-path
  failure on a non-constant value makes the run hang, and never makes it wrong.
- Benchmark (b) measures the fast path's failure rate on realistic values. Any failure found
  there is fixed in the producer before merging.

**Mutation table after Q4 and the `csimp`** (`mut4-after-Q4-csimp.out`):

```
$ python3 scripts/mutate_common.py notes/decisions/0051-draft/routea/mutants.json --strict-listings --root . --timeout 120
proofs sorried (rule 12): 18; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.1 s, peak 3988 MB)
M1 isUnitSP: -1 not a unit: 1 #guard failures, 0 other errors -> caught
M2 isUnitSP: everything a unit: 3 #guard failures, 0 other errors -> caught
M3 unit: out of range accepted: 1 #guard failures, 0 other errors -> caught
M4 ints: no level check: 2 #guard failures, 0 other errors -> caught
M5 ints: gcd nonzero instead of 1: 3 #guard failures, 0 other errors -> caught
M6 lvl: no length check: 1 #guard failures, 0 other errors -> caught
M7 lvl: no wfB on cofactors: 1 #guard failures, 0 other errors -> caught
M8 lvl: no bdB on cofactors: 0 #guard failures, 0 other errors -> survives (required by CopCert.check_sound: the cofactors are bounded: denK k (comb s L) = Σ denK k sᵢ · denK k Lᵢ, and denK_eq_zero_iff (r ≠ 0 in meaning) needs varsBelow (k + 1) r)
M10 lvl: r = 0 allowed: 1 #guard failures, 0 other errors -> caught
M11 lvl: r may contain x_v: 1 #guard failures, 0 other errors -> caught
M12 lvl: sub unchecked: 1 #guard failures, 0 other errors -> caught
M13 lvl: sub checks L itself: 2 #guard failures, 0 other errors -> caught
M14 coeffsV: lower levels dropped: 2 #guard failures, 0 other errors -> caught
M15 okCanon: no wfB n: 2 #guard failures, 0 other errors -> caught
M16 okCanon: no bdB n: 0 #guard failures, 0 other errors -> survives (required by okCanon_parts: bdB (k + 1) n = true: ofOk's numerator is a PolyK k (varsBelow (k + 1) n))
M17 okCanon: no wfB d: 1 #guard failures, 0 other errors -> caught
M18 okCanon: no bdB d: 0 #guard failures, 0 other errors -> survives (required by okCanon_parts: bdB (k + 1) d = true: ofOk's denominator is a PolyK k (varsBelow (k + 1) d))
M19 okCanon: d = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: The same function: d.isZero = true only for d = c 0, whose lint is 0, so the conjunct 0 < lint d already rejects it.)
M20 okCanon: either sign: 1 #guard failures, 0 other errors -> caught
M21 okCanon: no class check: 1 #guard failures, 0 other errors -> caught
M22 okCanon: class check crossed wrongly: 3 #guard failures, 0 other errors -> caught
M23 okCanon: no certificate: 2 #guard failures, 0 other errors -> caught
summary: 18 caught, 1 equivalent, 3 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

### A2 proofs (2026-12-08): S1–S8 proved, no `sorry`

Order as signed (S2, S1, S4, then S3). The work stayed under the ~2,500-line checkpoint: 1,680 lines
in `Risch/FF/Canon*.lean`, `Risch/S2b/CanonRun.lean` and the two test files.

| statement | Lean | file | proof |
|---|---|---|---|
| A2-S1 | `SP.eq_of_denK_eq` | `CanonUnique.lean` | in `den`'s ring `ℤ[x_ℕ]`, mutual induction on `SP` and term lists. Under `ψ w : ℤ[x_ℕ] ≃ (ℤ[x_{≠w}])[X]`, a well-formed `p w us` has a nonzero coefficient at its leading exponent `> 0`, and anything free of `x_w` has none there. Lists are compared head by head |
| A2-S2 | `CopCert.check_sound` | `CanonCheck.lean` | in `ℤ[x_ℕ]` (`check_sound_den`): a divisor of the nonzero, `x_v`-free combination is a constant under `ψ v`, so it divides every coefficient. Then to `ℤ[c₀…c_k]` through `denK`'s map, a retraction of `rename Fin.val` |
| A2-S3 | `exists_okCanon` | `CanonExists.lean`, `CanonBezout.lean` | the reduced fraction (`UniqueFactorizationMonoid.exists_reduced_factors'`), represented (`exists_rep`), its sign fixed by `lint`; the certificate's completeness (`complete`), by induction on the variable bound. Each step uses `bezout_const` (over a UFD, coprime polynomials combine to a nonzero constant: Bézout over the fraction field, or Gauss's lemma gives a primitive common divisor) through `Φ w`, the last variable isolated |
| A2-S3a | `Enum.cand_surjective` | `CanonDefs.lean` | encoders with `decF f (encSP x) = x` above the code |
| A2-S4 | `okCanon_unique` | `CanonUnique.lean` | `N·D' = N'·D` with both pairs coprime gives `D' = ±D`; `lint` excludes `−D`; then S1 |
| A2-S5–S7 | `okCanon_congr`, `canonWith_eq`, `canon_respects`, `canon_equiv`, `repCanon_lawful` | `Canon.lean` | from S1–S4 (as in the draft) |
| A2-S8 | `integrateE_completeOn_repCanon` | `Risch/S2b/CanonRun.lean` | C-S2 with S7 |

- **Axioms** (`#print axioms`): `propext`, `Classical.choice` and `Quot.sound` only, for
  `integrateE_completeOn_repCanon`, `repCanon_lawful`, `exists_okCanon`, `okCanon_unique`,
  `canonWith_eq`, `CopCert.check_sound` and `findFirst_eq_impl`.
- **Mutation table, all proofs in** (`mut7-all-proved.out`):
  - executable mode: 18 caught, 1 equivalent, 3 required, exit 0;
  - proofs-on mode: each of the three required conjuncts is removed (PM8, PM16, PM18), and
    each removal breaks the named proof (3 caught). This discharges rule 7's debt on M8, M16
    and M18.
- **File layout:**
  - D1–D6 moved unchanged to `CanonDefs.lean`;
  - `cls_iff` moved to `CanonUnique.lean`;
  - the encoders are in `CanonDefs.lean`.

**Next (the design's step 4):** test plan (a)–(c) and benchmark (b). Test (c)'s fallback cases are
already in `Test/FFCanonRun.lean`.

### Test plan (a) and (c) on whole runs (2026-12-08): `Test/FFCanonRuns.lean`

Every check throws when it fails (126 s). **Control:** one expected answer flipped, and one
"the zero representative changes the roots" check negated: both fail the file. The printed counts
are in `FFCanonRuns.out`.

**(a1) `runE`, with the representative split by read site** (the finder's, `ptDyn`'s, the rest:
the builder, `cfFQ`, `ledgerFreeB`; `example … : runSplit rep rep rep e = runR rep e := rfl`).

| input | answer (`repCanon` = `repT`) | zero rep | reads: finder | `ptDyn` | rest |
|---|---|---|---|---|---|
| `log 2·eˣ` | gen integral | refused notFree | 0 | 0 | 9 |
| `e^{x log 2}` | gen integral | refused notFree | 0 | 0 | 9 |
| `e^{x log 2}·e^{x log 3}` | gen integral | refused notFree | **4** | 0 | 25 |
| `e^{x log(1+e)}` | gen integral | refused notFree | 0 | 0 | 83 |
| `e^{x log 2}·e^{x log 4}` | gen integral | refused notFree | 0 | 0 | 15 |
| ADR 0055's `gE` | gen notElementary | refused notFree | 0 | 0 | 2,206 |
| ADR 0055's `gF` | gen notElementary | refused notFree | 0 | 0 | 4,092 |

**Two findings for the lead (they correct the design's test plan):**
1. **A `runE` input does reach the root finder through `rep`.** `e^{x log 2}·e^{x log 3}` makes
   4 finder reads, so the statement Q3 asked to record ("no runE input reaches the root finder
   through rep") would be false, and it is not recorded. Those reads do not decide the answer:
   with the zero representative for the finder alone, the answer is still `gen integral`. The
   whole root-finder runs (a3) are kept as Q3 decided.
2. **`ptDyn` reads `rep` on none of these inputs, `gE` and `gF` included.** `freeE` calls it only
   when `ledgerFreeB` fails, and on every input tried the builder's own point search (ADR 0055
   amendment S′) had already certified the ledger. A `runE` input taking `ptDyn`'s path has not
   been found. As with the relation route, it may be unreachable through `runE` in scope. Open:
   for the lead.

**(a2) The relation route, `integrateE` with `relS`** (the lead's Q1):

| input | answer | reads: finder | rest |
|---|---|---|---|
| `eZ` | rel integral | 0 | 35 |
| `e₄` | rel integral | 0 | 39 |
| `eS` | rel notElementary | 0 | 56 |

`repT` gives the same answers, and the zero representative changes each answer.

**(a3) Whole root-finder runs** (ADR 0059's inputs; the lead's Q3): two roots, the distractor,
three roots, the reparametrized pair, a rational-function root. There are 2–4 reads each. The
roots are equal under `repT` and `repCanon`, and the zero representative changes them.

**(c) `runE` with the fallback for every read** (`canonWith (fun _ => none)`): `log 2·eˣ`,
`e^{x log 2}` (about 0.5 s each) and `e^{x log 2}·e^{x log 4}` (about 2 s) answer `gen integral`,
the same as with `repCanon`. Their reads are rational constants. `e^{x log 2}·e^{x log 3}` took
24 s, so it is not a test. Together with `Test/FFCanonRun.lean`'s small values and forging
producers, this covers (c).

### Benchmark (b): compiled timings (2026-12-08)

A scratch Lake package (the lead's Q2); its sources, a re-run README and the outputs are in
`notes/decisions/0051-draft/routea/bench/`. It ran under the gate lock, 3 seeds.

**`canon` on generated pairs.**
- Each pair is `g·a / g·b`, in 1–3 variables (`k = 0, 1, 2`): `deg g ≤ 1…8` and `deg a, b ≤ 1…4`,
  so total degree up to 12, with coefficients up to 10⁶ and 4 terms per factor.
- That is 20 pairs per bucket, 15 buckets per seed, 900 pairs in all.

| | seed 1 | seeds 2, 3 |
|---|---|---|
| fast-path failures | **0** of 300 | **0** of 600 |
| `canon`, bucket means | 12–277 µs | up to 31 ms |
| `okCanon` (the trusted check) | 4–27 µs | ≤ 28 µs |

- The 31 ms bucket is one slow pair (about 0.6 s): `k = 2`, `deg g ≤ 8`, mean size 93 nodes.
  It is slow in the untrusted gcd, not a failure.
- **So test (b) shows no fast-path failure on these values,** and by the lead's condition no
  producer fix is needed before merging.

**`runE` and the root finder, `repT` against `repCanon`** (best of 5, best of 20):

| run | `repT` | `repCanon` |
|---|---|---|
| `runE log 2·eˣ` | 28.5 ms | 28.1 ms |
| `runE e^{x log 2}` | 24.9 ms | 25.0 ms |
| `runE e^{x log 2}·e^{x log 3}` | 1,169 ms | 1,167 ms |
| `runE e^{x log(1+e)}` | 26.1 ms | 26.2 ms |
| `runE gE` | 95.5 ms | 97.2 ms |
| `runE gF` | 172.4 ms | 175.9 ms |
| roots: two | 162 µs | 167 µs |
| roots: distractor | 110 µs | 111 µs |
| roots: three | 179 µs | 180 µs |
| roots: reparametrized | 295 µs | 298 µs |

`repCanon` costs at most 2% on `runE` and 3% on the root finder; the answers are the same.

### Observation: no `runE` input was found to reach `ptDyn` (2026-12-08; an observation, not a claim)

The lead (2026-12-08): "Finding 2: stop searching. … Record in the ADR that no runE input was found to
reach ptDyn and why, as an observation, not a claim (a lemma is optional)." The lead also kept the
recorded finding 1 (the finder's 4 reads, not deciding the answer) in place of Q3's sentence, kept
`@[csimp]` on `findFirst`, and kept rule 14's stricter exit (a crash fails unless listed).

**What was observed.** On every input tried (test (a1)'s seven, `gE` and `gF` included), `ptDyn`
read the representative 0 times: `freeE`'s first half, `ledgerFreeB`, certified the ledger first.

**Why, as far as the code shows** (`Risch/TB/Interface.lean`, `Risch/TB/Point.lean`):
1. `freeE rep pp k J L = ledgerFreeB (cfFQ rep k J) L || ledgerFreeAt rep k J (pp rep (logBs L)) L`.
   The first half uses `cfFQ`'s operations whatever the builder; a builder only chooses the ledger
   `L`. So `ptDyn` (the second half's `pp`) runs only when `ledgerFreeB` fails on the checked
   ledger.
2. `ledgerFreeB` decides each log entry with `logIndep`. `logIndep` tries the two fixed points, then
   `searchPt`. `searchPt` tries fuel-64 enumerated points, then (amendment S′) the first enumerated
   point that decides the entry (`Nat.find (exists_decPt …)`). That is the point `ptDyn` proposes
   for the same entry.
3. So the two halves differ only in the test at a point:
   - `ledgerFreeB`'s `indepAt` needs the whole prefix with the entry independent there;
   - `ledgerFreeAt`'s `outSpanAt` needs only the entry outside the prefix's span.

   `ptDyn` can therefore only change an answer when some earlier entries are dependent at every
   point `logIndep` tries, while the entry is still outside their span at `ptDyn`'s point. A ledger
   that is genuinely free but dependent at those points did not occur in the inputs tried.

No lemma is offered: (3) describes when `ptDyn` can help, not that it never does.

**`ptDyn`, tested directly instead** (the lead's choice, 2026-12-08; `Test/FFCanonRuns.lean` (a4)).
`ptDyn` and `ledgerFreeAt`, `freeE`'s second half, are called on the real builder's ledger for `gE`
and `gF`:
- each proposes 2 points (`c₀ = 0` and `c₀ = −5`) with 366 `rep` reads;
- `ledgerFreeAt` certifies the ledger free at them;
- `repT` gives the same points and verdict;
- the zero representative changes both.

## Known debt 27: scoping the fix and the three narrowings (2026-12-08; read-only, for sign-off; no proofs)

**The request (the lead, 2026-12-08), verbatim:**

> Next: known debt 27. Write an ADR section scoping it: which inputs the
> three narrowings (expArgHasLog, expArgHasXFreeExp, xFreeExpArgHasExp)
> currently exclude, with examples; what restoring each one requires;
> whether F2 (the re-basing fallback) can then be deleted; and a
> suggested order, smallest step first. Include rough size estimates and
> which existing statements would change. No proofs. Stop for sign-off.

**The main finding.** Debt 27 explains only two of the three narrowings.

- `expArgHasXFreeExp` and `xFreeExpArgHasExp` were added because of the debt: the builder's
  re-basing fallback, taken when a position is charged a second time.
- `expArgHasLog` is older (v3.3, C-D14). It excludes logs in exp arguments because of two
  mechanisms the debt 27 fix does not touch:
  - **Fallback test (a):** a constant that is a fractional multiple of a log constant, such as
    `e^{½ log 2} = √2`, is algebraic. Re-basing cannot make it free.
  - **Splits:** a fractional coefficient on a log generator makes the builder split the generator,
    which gives a witness generator (S2b-W).

  So fixing debt 27 restores the two exp narrowings, not `expArgHasLog`.
- `expArgHasLog` is also where the corpus is: it excludes 1,517 entries; the other two exclude
  none.

### The builder's fallback: two tests

`bstep`'s exp branch (`Risch/TB/Builder.lean`, lines 406–425) takes `newE` when the exp constant `Q`
has a fractional coefficient `rr j` on some ledger entry `j`, in two cases:

- **(a)** some such entry is a log entry: `Q` is a fractional multiple of a log constant. The code
  comment calls it "an algebraic constant (`e^{½ log 2}`)".
- **(b)** the position `p` is already charged `(1, p)`: a second re-basing request. This is known
  debt 27.

Otherwise the branch asks for a re-basing restart (`rescaleE`, charged `(1, p)`).

S2b-P2's free-ledger lemma excludes both:
- **F1** (`FreeExpF1.lean`, `fallbackA_false`) shows (a) false on the scope.
- **F2** shows (b) false on the scope. It uses canonical forms across passes: `FreeQ.lean` and
  `FreeE.lean`, and `reached_IntInv` and `pass_CInv` in `FreeRun.lean`; about 2,200 lines.

The narrowings enter those proofs in two places:
- `expArgHasLog` enters `buildFQ_noW` (`noLogArg_of`) and F1.
- The two exp narrowings enter only through `exp_args_noEL` ("no exp's argument contains an exp or
  a log"). `buildFQ_FrInv`, `reached_IntInv` and `pass_CInv` consume it.
- `buildFQ_noW` does not assume the two exp narrowings.

### What each narrowing excludes

Corpus counts use the 3,362 translated exp/log entries of the C-S3b spike. The script is
`~/scratch/debt27/measure3.py`. It reuses the ported `sfIn`, `expArgHasLog` and `expArgHasXFreeExp`
of `~/scratch/s2bp/narrow/measure.py`, which matched Lean on 985 entries. `xFreeExpArgHasExp` was
ported for this count.

| | `sfIn` entries excluded | examples |
|---|---|---|
| `expArgHasLog` | **1,517 of 2,462** (`S2bInR` keeps 945) | 1,507 shapes `u^m` written `exp(m·log u)` with `m` a parameter `(p k i)` (Rubi's symbolic exponents), e.g. `(5+5x)^{-7}·(5 + 5·log(5·x^{c}))`; `exp(log x)·(1/x)`, `exp(2 log x)`; 5 constructed with a constant log, e.g. `exp(x + log 2)`, and the guards `eZ`, `eS = √2·e^{x²}` (`√2 = e^{½ log 2}`), `e₄` |
| `expArgHasLog`, **update (2026-12-14)** | of the 1,517, run on main `2ef96c94` (`repCanon`, compiled): **1,443 inside ADR 0063's run-dependent scope and answered** (19 `S2bInW`, 1,424 `S2bInW₂` subject to `LedgerIndep`); **73 inside by the run checks (`S2bInW₂`) with `runE` over its limit** (300 s, or 30 s for `FQ ≥ 10`); **1 outside** (`exp(½·log x)`: `builder.rootOverLog`). No entry fails both `noLedgerB` and `noWitB` | `notes/findings/2026-12-explog-scope-count.md` (and `.tsv`) |
| `expArgHasXFreeExp` | 0 | C′ = `exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)` (reaches fallback (b)); `exp(x·e)` (`e^{e·x}`); C′'s three controls (free ledgers, excluded too) |
| `xFreeExpArgHasExp` | 0 | `e^{e}`, `exp(e²/2)`, `exp(e·e/2)`; 29 of the 46 probe inputs of `Test/S2bFreeLedger1-5.lean` (all observed free, none with a witness generator); C′ (it contains `exp(e²/2)`) |

Within the 1,517, 1,512 have only x-dependent logs in exp arguments, and 5 have only constant logs.

**Evidence from earlier runs on the 1,517:**
- The S2b-P hasW corpus run (`~/scratch/s2bp/corpus/`) built 833 of them. 832 gave no witness
  generator and 1 gave a builder error. Freeness was not measured in that run.
- A 41-entry sample (20 random Rubi entries and the 21 non-Rubi ones) was run for this section:
  `~/scratch/debt27/sample.out`.
Results (each entry alone, 300 s, interpreted `#eval` through `cert` and `integrateE` with
`repT`, as in `Test/S2bP.lean`):
  - **Answered: 26.** Every ledger built was free with no witness generator: 7 of the 20 Rubi
    `u^m` entries (`abs`) and 19 of the 21 others (`viaP` or `abs`). Among the 19 are
    `exp(x + log 2)`, `exp(x + log c₀)` and `x^{c₀}`.
  - **Refused `notFree`: 3.** `eZ`, `eS` and `e₄`: fallback (a), a ledger of length 2 that is not
    free.
  - **Refused `builder`: 1.** `exp(½·log x)` (`√x`).
  - **Timed out: 5.** Four Rubi entries (`R-3.5-28`, `R-3.1.5-69`, `R-3.1.5-29`, `R-3.1.5-434`)
    and `x^{c₀} + x^{c₁}`.
  - **Crashed: 9 Rubi entries.** The interpreter overflowed its stack (rc 134, about 871,000
    frames in an `#eval` closure). They gave no answer. Whether the builder or the interpreter's
    evaluation of the large input terms is at fault is not known.

  So on the `u^m` shapes the sample found no non-free ledger and no witness generator, but 13 of
  its 20 Rubi entries gave no result at all. Step 0 below has to settle these before any claim
  about the 1,507.

### What restoring each one requires

**`xFreeExpArgHasExp` (an exp inside an x-free exp's argument).** No input is known to reach the
fallback here: 29 probes, all free. The narrowing exists because F2's argument fails, not because
the builder does:
- F2's canonical forms need each position's constant part to be the same in every pass.
- A nested constant is written in another entry's symbol, whose meaning changes when that entry is
  re-based in a later pass.

Restoring it requires:
1. The in-pass re-basing amendment (step 2 below), so no pass restarts at a re-basing and no
   cross-pass argument is needed. The ψ step maps the nested constant together with the symbol it
   is written in.
2. Widening F1 and the image invariant `IInv` to exp constants `Q` written in earlier exp entries'
   symbols. `Q` is then in `FQ (k+J)`, not in `ι(FQ k)`. F1's conclusion survives because `Q` still
   has no log-entry coordinate.

**`expArgHasXFreeExp` (an x-free exp inside an x-dependent exp's argument).** C′ reaches fallback
(b) without a split. The mechanism:
- `try1`'s genE constant `q` succeeds only once a later `rescaleE` has refined the ledger.
- That changes later positions' entries in the next pass.

With in-pass re-basing, (b) and the charged kind `(1, p)` are gone. Freeness then has to be kept step
by step, and a `try1` that succeeds or fails adds no entry, so the flip is harmless. Restoring this
narrowing also needs:
- `IInv`'s clause for exp steps' arguments (genE's `q` and the shifts) widened to exp symbols;
- C′'s guards in `Test/S2bP.lean` updated (below).

**`expArgHasLog` (a log in an exp's argument).** The debt 27 fix does not restore it. A full
restoration needs three things:
- **(i)** S2b-W, the witness route (`WitExt`, the transfers down, `zrDyn`; this ADR's estimate is
  1,300–3,200). A fractional rational coefficient on a log generator (`exp(½·log x)`) makes the
  builder split it (`rescaleS`), which gives a witness generator.
- **(ii)** Fallback (a) handled. `e^{q·log c}` with `q ∉ ℤ` (`√2`, `eS`) is an algebraic constant,
  so no free ledger of exp and log entries contains it. The answer needs algebraic constants (a
  Kummer extension of the constant field), which is outside S2b. Until then such inputs stay
  `notFree`.
- **(iii)** C-S2's `ranAbsW`/`ranGenW` branches, now behind the signed guard `runCert_hasW`.

A **partial restoration** is plausible and is the part with corpus weight. The candidate predicate:
inputs whose exp arguments have logs only with coefficients outside `ℚ`, which is the 1,507 `u^m`
shapes. Expected behaviour on these:
- they cause no split (no rational fractional coefficient on a log generator);
- they do not reach fallback (a), since `spanQS`'s coefficients are rational;
- the hasW run agrees on the first point: no witness generator on 832 of 832 built.

It would replace `expArgHasLog` in `S2bInR` by a narrower predicate. That predicate is not on the
input alone unless it is stated syntactically, e.g. "every log in an exp's argument occurs as
`c·log u` with `c` a non-rational constant". It also needs:
- `buildFQ_noW`'s `L0Inv` widened from level 0 to "level 0 plus `ℚ`-free multiples of log
  generators";
- F1 re-proved for such `Q`.

This has not been scoped beyond this paragraph. It needs its own spike: a predicate, freeness
measured on all 1,517, and a sketch of the `L0Inv` widening.

**Update (2026-12-14): the completeness scope now covers these inputs.** `expArgHasLog` narrows only
`S2bInR` (C-D14 v4), which is unchanged. The headline `integrateE_completeOn` is now stated on ADR
0063's run-dependent scope `S2bInW₂ rep`, and neither of its wider disjuncts asks for
`expArgHasLog = false`:
- `S2bInW rep` (S3-D1): `S2bInR`, or `InTransClass` with `NoLedgerRun` (decided for `repCanon` by
  `noLedgerB`, `noLedgerB_spec`);
- `S2bInW₂ rep` (S4-D5): `S2bInW rep`, or `InTransClassI` with `NoWitRun` (decided by `noWitB`,
  `noWitB_spec`).

So an `expArgHasLog` input on which the run's pass 1 pushes no witness generator is **inside the
run-dependent scope `S2bInW₂` (ADR 0063), subject to `LedgerIndep`** (the ledger constants'
independence, part of `InTransClassI`), and to `InTransClass` as every member of `S2bInR` is. With
an empty ledger it is in `S2bInW` and `LedgerIndep` is not needed. Neither class condition is
decided by the run: both are hypotheses on the actual values. Probe (2026-12-14, `repCanon`,
`runE`, main `2ef96c94`):

| input | `noLedgerB` | `noWitB` | pass-1 ledger | `runE` |
|---|---|---|---|---|
| `x^{c₀}` = `exp(c₀·log x)` | true | true | empty | `viaP` `integral`, `x·x^{c₀}/(c₀+1)` |
| R-3.1.2-83 `x(a + b·log(c·xⁿ))` | false | true | `log c` | `abs` `integral` |
| R-3.1.2-116 `1/(a + b·log(c·xⁿ))` | false | true | `log c` | `abs` `notElementary` |
| R-3.1.2-256 `(d·x)^m(a + b·log(c·xⁿ))` | false | true | `log(1/d)`, `log c` | `gen` `integral` |
| R-3.1.4-320 `x(a + b·x)^m·log(c·xⁿ)` | false | true | `log c` | `abs` `notElementary` |

The count over all 1,517 is in the table above (update row) and in
`notes/findings/2026-12-explog-scope-count.md`: 1,443 inside and answered, 73 inside by the run
checks with `runE` over its time limit, 1 outside. The partial restoration and the `L0Inv` widening
described in this section are not needed for these inputs. The one input the run refuses,
`exp(½·log x)` (`builder.rootOverLog`, so not `InTransClass`), is not claimed by this update. The
constructed `eS`, `eZ` and `e₄`, refused `notFree` in the sample of 2026-12-07, are answered by
`runE` now (`rel`).

### Can F2 be deleted?

Yes, as part of step 2, not after it. F2's only job is to show fallback (b) unreachable. In-pass
re-basing removes (b), the `rescaleE` restart, `BRun.ediv` and the charged kind `(1, p)` from
`bstep` and `loopStep`. But F2 also gives the exp half of `ListInd` (the ledger's exp entries
independent). That half must then come from a step-local argument:
- `newE` is taken only when `spanQS` finds `Q` outside the ledger's `ℚ`-span (with (b) gone; (a)
  is excluded by F1);
- the ψ step is an injective ring hom, so it keeps independence.

The argument mirrors the log half (`bstep_go_logfr`).

F1 stays: test (a) is still in `bstep`.

Since every S2b proof that case-splits `bstep` breaks when `bstep` changes, F2's replacement must land
in the same merge as the amendment. `main` has no `sorry`.

### Suggested order, smallest step first

Estimates are raw new lines, as in the earlier scoping (`~/scratch/s2bp/debt27-fix-scoping.md`).
The lead's ~2× factor for composition proofs at later stages (ARCHITECTURE.md) is not applied; with
it, step 2's range doubles.

| step | what | changes to signed text | estimate |
|---|---|---|---|
| 0 | **Measure, no proofs:** freeness, witness generators and `integrateE`'s answer on all 1,517 `expArgHasLog` entries, compiled rather than interpreted (the sample's 9 stack overflows and 5 timeouts); the 29 nested probes and C′ under the current builder for a baseline | none | (runs only; heavy-run batches) |
| 1 | **`ConstOps.rebase` for `FQ`.** `rebase j d : σⱼ ↦ σⱼᵈ` on `FQ (k+J)`, a computable map of `FQpair` that respects the setoid (`Quotient.map`, no representative needed), with lawfulness (an injective ring hom fixing `ι(FQ k)`). Standalone: nothing uses it yet | `ConstOps` gains a field (TB-D5's configuration; a definition, sign-off) | 150–300 |
| 2 | **ADR 0055 amendment: in-pass re-basing**, with S2b's proofs re-done under the current narrowings. `bstep`'s `rescaleE` branch becomes one step mapping the whole state through ψ, then an integral `rwE`. Removed: `loopStep`'s `rescaleE` arm, `BRun.ediv`, the charged kind `(1, p)`. TB proofs that case-split `bstep`: 27 (`L17`, `Fuel`, `Walk0`, `SF`, `Support`, `SatW`, `S6Undef`, `Real3`, `ArgI`, `Pass`, the S2b `NoWit*`, `FreeLedger`, `FreeExpF1`, `FreeLift`). Each gains a case: the simple invariants 600–1,000; the semantic ones need `visitC`/`walkC` to commute with ψ (none exists yet), 800–1,500. F2 replaced by step-local exp freeness (300–600); F2 deleted (`FreeQ.lean` 730 lines, most of `FreeE.lean` 751, `reached_IntInv`'s part of `FreeRun.lean`: about 1,500–1,900 lines out) | ADR 0055: `bstep` (pinned, `bstep_C`), `loopStep`, `BRun`, TB-D5; **TB-S12b `charged_le`** and **TB-S12c `reached_charged_kinds`** (they name `(1, p)`), both pinned in `Test/Adr55Statements.lean`. ADR 0051: no statement changes; `buildFQ_ledgerFree` keeps its text, with a new proof | 2,000–3,900 new (1,700–3,300 + 300–600), net of deletions about 300–2,400 |
| 3 | **Restore `xFreeExpArgHasExp`:** F1 and `IInv` widened to exp constants written in exp symbols; `exp_args_noEL` weakened | C-D14 `S2bInR` loses a conjunct; `buildFQ_ledgerFree` loses `hn2`; generator pins in `gen_s2b_statements.py`, the perturbation "second narrowing dropped" in `test_s2b_statements.py` (trust base); lemma-map row RISCH-0051-18 | 200–500 |
| 4 | **Restore `expArgHasXFreeExp`:** `IInv`'s exp-step clause widened (genE's `q` with exp symbols) | as step 3, for `hn1`; `expArgHasXFreeExp`'s sanity guards retired or kept as classification tests | 200–500 |
| 5 | **`expArgHasLog`: not debt 27.** First a spike: the partial predicate (non-rational coefficients on logs in exp arguments, the `u^m` shapes) with step 0's measurement and an `L0Inv` sketch. The full restoration waits for S2b-W and algebraic constants | if the partial route is taken: C-D14 again, `buildFQ_noW`'s hypothesis (`hnl` replaced), `noLogArg_of`, F1 | spike only; the partial route unscoped (my rough guess 800–2,000, not an estimate); full: S2b-W 1,300–3,200 + algebraic constants (unscoped) |

Steps 3 and 4 could be one stage; they share the `IInv` widening. Step 3 alone is the smaller test
of it, since its constants live only in the ledger.

**Statements that do not change at any step:**
- the text of C-S2 (`integrateE_completeOn`) and of `integrateE_completeOn_repCanon`, whose meaning
  widens with `S2bInR`;
- `buildFQ_noW`, except at step 5;
- C-S7's soundness statements.

### Changed test expectations to expect (rule 14)

Step 2 changes C′'s guards in `Test/S2bP.lean`:
- `cert eC == some (false, false, 4, false)`;
- `run eC == "refused notFree"`.

The ledger should become free, and the answer would move from `refused notFree` to a generic
answer. C′'s integrand is a constant times `e^{2x}`, so `integral` is expected: not a flip between
`integral` and `notElementary`, but it is recorded. The same goes for known debt 27's original
example (`exp(log(e·x²) + γ) + exp(γ/2) + exp(½·log(e·x²))`, ADR 0055's tests). That example is
outside S2b's scope (log in an exp argument), so step 2 changes only its certificate, not an S2b
answer.

At steps 3–4 these tests change:
- `Test/S2bNarrowGuards.lean`;
- the scope classifications in `Test/S2bP.lean`;
- `Test/S2bFreeLedger1-5.lean`, whose 28 out-of-scope probes become in-scope checks.

`notes/decisions/0051-draft/s2bs/S2bRunENeg.lean` uses C′ as its out-of-scope control. It needs
another out-of-scope input: one with fallback (a), e.g. `eS`.

Any `integral` ↔ `notElementary` flip found at any step stops the work, and I report it before
committing.

### Risks

- **Step 2 is the large one.** The ψ-commutation of `visitC`/`walkC` has no precedent in TB:
  `TowerK.mapF_D`, `_w` and `_log` exist, the walk lemmas do not.
- **Steps 3–4 rest on an unproved claim:** that ψ keeps a nested constant's meaning (from the
  earlier scoping). The 29 nested probes support it.
- **Step 5's partial predicate may not be input-only** in a usable form. If the `u^m` entries give
  non-free ledgers for another reason (step 0 will show), it fails.

### Decisions for the lead

1. Whether to proceed with steps 0–4 as the debt 27 fix (an ADR 0055 amendment plus an ADR 0051 widening).
2. Whether step 5 is part of this work, or the `u^m` partial route gets its own spike first (my
   suggestion: after step 0's measurement).
3. Triggers and checkpoints for step 2 (suggestion: checkpoint after the TB simple invariants,
   ~1,000; trigger 4,000).

### The lead's decisions on the debt 27 scoping (2026-12-08)

**Verbatim:**

> Debt 27 decisions (replacing my earlier ranking by corpus counts):
> 1. Steps 1–4 proceed, on mathematical grounds: the two exp narrowings
>    are artificial restrictions of the class C-S2 should cover, whatever
>    the corpus says. Step 2 checkpoint at ~1,000 lines, trigger at 4,000.
> 2. expArgHasLog is not debt 27: u^m with symbolic m and algebraic
>    constants like √2 belong to mixed algebraic–transcendental towers.
>    Record it as such; its spike waits for that planning.
> 3. Before step 1, a short step 0: find out whether the 9 stack overflows
>    come from the interpreter or the builder (compiled run of those
>    inputs, and the 5 timeouts). If the builder, fix it regardless.
>    No full 1,517-entry measurement needed now.
> Record these in the scoping section, then start.

**As recorded:**
- **Steps 1–4 go ahead on mathematical grounds**, not corpus counts:
  - `expArgHasXFreeExp` and `xFreeExpArgHasExp` are artificial restrictions of the class C-S2
    should cover.
  - Step 2 has a checkpoint at ~1,000 lines and a trigger at 4,000.
- **`expArgHasLog` is not known debt 27.** `u^m` with symbolic `m` and algebraic constants such as
  `√2 = e^{½ log 2}` belong to mixed algebraic–transcendental towers. Step 5 and its spike wait for
  that planning. (Update 2026-12-14: the `u^m` inputs with no witness generator are
  now inside the run-dependent scope `S2bInW₂` (ADR 0063), subject to `LedgerIndep`; see the update
  under "What restoring each one requires".)
- **Step 0 is narrowed** to the sample's 9 stack overflows and 5 timeouts, run compiled:
  - is the interpreter or the builder at fault?
  - if the builder, it is fixed regardless.

  The full 1,517-entry measurement is dropped for now.

### Debt 27 step 0 (2026-12-08): the sample's 9 stack overflows and 5 timeouts

Evidence is in `notes/decisions/0051-draft/debt27/step0/`:
- `D27.lean`, the compiled runner, built in the scratch bench package;
- `compiled.out` (before the fix) and `compiled2.out` (after it);
- `bt.txt`, the gdb backtrace;
- `Neg.lean`, the control.

**The 9 overflows come from the builder, not the interpreter.**
- **Compiled, unchanged code:** all 9 abort with "Stack overflow detected" before the builder
  returns.
- **The backtrace:** `searchPt`'s amendment S′ stage → Mathlib's `Nat.findX` → `lean_apply_1` /
  `lean_apply_3`, repeated, with `decEntry` → `outSpanAt` at the top. `Nat.findX` is a
  `WellFounded.fix`, and its compiled code recurses once per candidate point. This is route A's
  M22 defect again, in ADR 0055's builder this time. `ptDyn` calls `Nat.find` the same way.

**Fixed, as the lead directed: branch `tb-natfind-csimp`, `8339b9aa`.**
- **No definition changes.** `Risch/TB/NatFindImpl.lean` gives `Nat.find` a tail-recursive
  compiled implementation, `natFindImpl`. `@[csimp] natFind_eq_impl : @Nat.find = @natFindImpl` is
  proved, with the same proof as route A's `findFirst_eq_impl`. The file is imported by
  `Risch/TB/Interface.lean`, so `searchPt` and `ptDyn` are compiled with the loop.
- **Tests:**
  - `Test/NatFindImpl.lean`: a search through a closure predicate reaches 20,000,000.
  - The control, the same search without the lemma (`Neg.lean`), aborts at about 871,000 frames
    (rc 134).
- **Checks run:** `lake build` passed (5,745 jobs); `check_axioms.sh` and `check_imports.py`
  passed.
- **Not yet gated.** The `@[csimp]` attaches compiled code to a Mathlib definition used by a signed
  amendment, so it comes to the lead first, as Q6 did.

**With the fix, the 9 inputs no longer crash, but they never finish.** All 9 time out at 300 s
(compiled), before the builder returns.

The cause is the enumeration `ptEnum`, defined by iterated `Nat.unpair`. Coordinate `i` is
nonzero only from about `n^{1/2^i}` on. The first index at which every coordinate `c_0 … c_d` is
nonzero:

| d | first such index |
|---|---|
| 3 | 677 |
| 4 | 458,330 |
| 5 | 2.1·10¹¹ |
| 9 | about 10¹⁸¹ |

These inputs are over `FQ 5` to `FQ 15`. Their values vanish or are undefined when a parameter is
0 (e.g. `log(c₆·exp(c₉·log(…)))`). So S′'s second stage terminates (C-S9c), but not in practice.

This is a liveness defect of amendment S′'s signed `ptEnum`, not of the stack:
- **Soundness is untouched.** Every point is re-checked.
- **C-S2's statement is untouched.** It is mathematical completeness.
- **In-scope inputs can meet it too.** The search runs on any ledger where the two fixed points and
  the 64 searched points fail. The parameters it must make nonzero have high indices, so with five
  or more of them that second stage would not finish in practice.

**The 5 timeouts.**
- **Answered compiled:** `R-3.1.5-29` (`abs`), `x^{c₀} + x^{c₁}` (`viaP`), and, after the fix,
  `R-3.1.5-434` (`gen`).
- **Still timing out in `integrateE`:** `R-3.5-28` and `R-3.1.5-69`. Their certificates are built
  and free; where the time goes after that was not traced.

### The lead's decisions on step 0 (2026-12-08), verbatim

> 1. @[csimp] natFind_eq_impl: signed off. Before gating, check that
>    every module calling Nat.find at runtime (ptDyn's especially)
>    imports NatFindImpl, and that route A's findFirst wrapper still
>    works alongside it. Then gate tb-natfind-csimp.
> 2. Enumeration: option (b), before step 1. An untrusted stage of
>    points with every coordinate nonzero, tried before Nat.find, every
>    point re-checked. Record that liveness in practice rests on it while
>    soundness doesn't, as for route A. Estimate option (a) for later; no
>    work on it now.
> 3. Trace the two integrateE timeouts (R-3.5-28, R-3.1.5-69), time-boxed
>    to about half a day; report what you find.
> Then stop for sign-off of (b)'s text before step 1.

**(1) Done.**
- **Imports:** the module moved to `Risch/NatFindImpl.lean`, and every module whose definitions
  call `Nat.find` at run time now imports it:
  - `TB/Interface` (`searchPt`), and through it `S2b/PtDyn` and `Roots/FQ/Roots`;
  - `NumField/ServiceNF`, `G5/K/ServiceQ`, `AlgC/M2/Defs`, `AlgC/M2/RB/Run2`, `AlgC/M3/Bodies`;
  - `FF/CanonDefs`.

  The other `Nat.find` occurrences under `Risch/` are in proofs (`GC/Round2`, `JacK/MumOrder`,
  `S2b/E2/Descent`, `Exp/Spec/BaseChange`, `G5/K/RedBridge`).
- **Route A:** `findFirst` keeps its own `@[csimp]`. `Test/FFCanon.lean`, `Test/FFCanonRun.lean`
  (fallback indices still `[441, 404, 5188, 5186, 5188]`) and `Test/FFCanonRuns.lean` (117 s)
  pass.
- **Checks:** `lake build` passed; preflight passed.
- **Gate:** `tb-natfind-csimp` (`b7f4f3e7`) is gating.

**(3) The two `integrateE` timeouts: slow, not stuck.** Compiled, with a 30-minute limit, both
finish with `abs`. Evidence is in `0051-draft/debt27/trace/`.

| input | builder | `integrateE` (with its own builder run) | where the time goes |
|---|---|---|---|
| R-3.5-28 (`FQ 4`) | 186 s | about 233 s | the builder: its steps (`bstep`, `bstep_logRw`) and its checker's walk (`repOfC` → `visitC`), about half each |
| R-3.1.5-69 (`FQ 5`) | 20 s | about 437 s | the exp RDE's limited integration: `rischK₀E` → `ippLoop` → `liDyn` → `liNonLogK` → `drvsK` → `paramExpLI` → `coreG` → `solveSel` / `solveArr` |

Method:
- wall-clock timestamps per phase;
- `perf` for leaf costs;
- backtraces sampled every 60 s under gdb (`lane.sh`, 8 samples per input).

`perf` attributes about 55% of R-3.5-28's time to allocation and freeing. The rest is `FQ`
arithmetic: `SP.add`, `SP.divExact`, `SP.scale`, `SP.gcd`, `FQpair.mul`, `FQpair.checkedDiv`.
Every sample, in both inputs, is inside `RatFn.normalizeR` / `gcdU` over `FQ` coefficients. Each
coefficient operation normalizes through a multivariate `SP.gcd`.

The cause is the cost of exact arithmetic in `FQ k` with 4–5 parameters: no stage loops, and no
search is involved. Remedies would be performance work on `FQ`:
- delayed or fraction-free normalization;
- a cheaper `SP.gcd`;
- or modular or evaluation methods.

That is not scoped here. Both inputs are outside `S2bInR` (`expArgHasLog`). (Update 2026-12-14: both are
inside the run-dependent scope `S2bInW₂` (ADR 0063), subject to `LedgerIndep`, and answered by
`runE` on main `2ef96c94`: R-3.5-28 `abs integral` in 0.4 s, R-3.1.5-69 `abs notElementary` in
1.3 s; `notes/findings/2026-12-explog-scope-count.md`.)

### Amendment S″ (option (b)): text for sign-off (2026-12-08; prototype measured, not on a branch)

This is an ADR 0055 amendment: a third stage in the point search, untrusted, before `Nat.find`. The
prototype was built in the scratch bench package. The diffs are in
`0051-draft/debt27/optb/b-*.diff`, 103 lines with context.

**Definitions** (new; `Risch/TB/Point.lean`, after `searchFuel`):

```lean
/-- The first `c` primes (a prime below `20c + 30` for every `c` used here). -/
def nzPrimes (c : ℕ) : List ℕ := ((List.range (20 * c + 30)).filter fun n => Nat.Prime n).take c

/-- The `j`-th point with every coordinate `0..k` nonzero: coordinate `i` is the
`((k+1)·j + i)`-th prime, signed `(−1)^j`; coordinates past `k` are `0`. -/
def nzPt (k j : ℕ) : ℕ → ℚ :=
  let ps := nzPrimes ((k + 1) * (j + 1))
  fun i => if i ≤ k then (if j % 2 = 0 then 1 else -1) * ((ps.getD ((k + 1) * j + i) 2 : ℕ) : ℚ)
    else 0

/-- The number of such points tried. -/
def nzFuel : ℕ := 16
```

`Risch/TB/Interface.lean`, before `searchPt`:

```lean
/-- The point that decides `κ` against `bs`. Untrusted in its choice: the first of `nzFuel`
points with every coordinate nonzero (`nzPt`) at which `decEntry` holds, else the first
enumerated one (`Nat.find` over C-S9c). Every use relies only on `decPt_spec`. -/
def decPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) : ℕ → ℚ :=
  match (List.range nzFuel).find? (fun j => decEntry rep (nzPt k j) bs κ) with
  | some j => nzPt k j
  | none => ptEnum (Nat.find (exists_decPt rep bs κ h))

theorem decPt_spec (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) :
    decEntry rep (decPt rep bs κ h) bs κ = true
```

**Changed bodies:**
- `searchPt`'s second stage: `some (ptEnum (Nat.find (exists_decPt rep bs κ h)))` becomes
  `some (decPt rep bs κ h)`. The first stage, the fuel-64 search, is unchanged.
- C-D17d `ptDyn`, per entry: likewise, `some (FQOps.decPt rep (bs.take i) (bs.getD i 0) h)`.

**Proofs** (prototype, building):
- `decPt_spec`: 8 lines.
- `logRel_none_sound` (`S2b/FreeLedger.lean`) and `ptDyn`'s completeness lemma (`S2b/PtDyn.lean`):
  `Nat.find_spec (exists_decPt …)` becomes `decPt_spec …`, about 6 lines changed.

No statement changes. C-S9c, C-S9d and C-S2 keep their text.

**Soundness does not rest on the new stage; liveness in practice does** (as for route A):
- Every chosen point is re-checked: `decEntry`, then `relAt`'s or `outSpanAt`'s exact checks.
- Every proof uses only `decPt_spec`.
- In principle, `Nat.find` over C-S9c still guarantees termination.
- In practice it does not finish with more than about five parameters. `ptEnum`'s iterated
  `unpair` reaches a point with `d` nonzero coordinates only past an index growing like
  `2^(2^d)`: about `2·10¹¹` at `d = 5`, about `10¹⁸¹` at `d = 9`.
- So liveness for inputs with many parameters rests on `nzPt` finding a deciding point among its
  16 tries.

**Measured** (compiled, prototype, 300 s each; `optb/compiled-b.out`):
- **Answered:** 7 of the 9 former stack overflows, `abs` with free ledgers (`FQ 5` to `FQ 11`).
- **Still timing out: 2.**
  - R-3.3-1191 builds its certificate, then times out in the run.
  - R-3.2.3-108 (`FQ 15`) times out in the builder.

  Sampled backtraces put both in `FQ` arithmetic (`normalizeR` / `gcdU` in `bstep` and the
  checker's walk), not in the search (`optb/samplesb-*.txt`). This is the same cost as the two
  traced timeouts.
- **The three that already answered compiled** (`R-3.1.5-29`, `R-3.1.5-434`, `x^{c₀} + x^{c₁}`)
  give the same answers.

**Trust base (needs sign-off with the text):**
- `Test/Adr55Statements.lean`: `searchPt_C` re-pinned, and new pins for `nzPrimes`, `nzPt`,
  `nzFuel` and `decPt`.
- `scripts/gen_s2b_statements.py`: `ptDyn` re-pinned, with `Test/S2bStatements.lean` regenerated.

**Tests at implementation:**
- **Existing tests unchanged:** `S2bFreeLedger1–5`, `S2bP`, `S2bNarrowGuards`, `FFCanonRuns`
  (`gE`, `gF`, (a4)) and the ADR 0055 tests. The first stage is unchanged, so only inputs that
  reach the second stage can change.
- **A direct guard:** on one of the 7 inputs' ledger entries, `decPt` returns an `nzPt` point (its
  index under `nzFuel`).
- **A control:** a `#guard` on `Nat.pair`'s formula shows the first `ptEnum` index with six nonzero
  coordinates exceeds `10¹¹`. The `Nat.find` run itself cannot be a guard: it does not finish.

**Estimate:** about 60–120 lines with tests, plus the pins.

### Option (a), estimated for later (the lead: no work now)

A balanced enumeration: sup-norm shells over the `k+1` coordinates of `FQ k`, so the first point
with every coordinate nonzero comes at index about `3^{k+1}`.

| piece | lines |
|---|---|
| new `ptEnum` | 40–80 |
| its surjectivity onto `ℤ^{k+1}` (replacing the finitely-supported form) | 150–300 |
| `exists_decPt` (C-S9c) restated over the new enumeration; its good-point construction is in `ℤ^{k+1}` already | 100–250 |
| `searchPt`, `ptDyn`, `FreeLedger`, `PtDyn` re-pointed | 100–200 |

Total: 400–850 raw, 800–1,700 with the lead's ~2× factor. It changes signed statements: C-S9c's
`exists_decPt`, and `ptEnum`'s pin.

It would make the search terminate fast in principle, not only in practice. It would also lose
`ptEnum`'s independence from `k` (one enumeration for every `FQ k`).

### The lead's decision on amendment S″ (2026-12-08), verbatim

> Amendment S″: signed off, text and pins. Implement on a branch, gate,
> then start step 1. Record in the ADR as a known performance item: FQ
> arithmetic (a multivariate SP.gcd per coefficient operation) dominates
> all four remaining slow inputs; list them as its benchmark. Not
> scheduled now.

Amendment S″ is implemented on branch `adr55-amendSpp`, with `Test/Adr55NzPt.lean` and four new
perturbations in `test_adr55_statements.py`.

### Known performance item: `FQ` arithmetic (recorded 2026-12-08; not scheduled)

**What.** Exact arithmetic in `FQ k` normalizes every coefficient operation through a multivariate
`SP.gcd` (`FQpair.mul`, `FQpair.checkedDiv`). Rational-function normalization over `FQ`
(`RatFn.normalizeR`, `gcdU`) performs many such operations. With 4–15 parameters this dominates
the builder (its steps and its checker's walk) and the exp RDE's limited integration.

Evidence: `0051-draft/debt27/trace/` and `optb/samplesb-*.txt`, from compiled runs with `perf`
and sampled backtraces. About 55% of the profiled time is allocation and freeing; every sample is
inside `normalizeR` / `gcdU`.

**Benchmark: the four remaining slow inputs** (Rubi entries, all outside S2b's scope through
`expArgHasLog`; compiled, with amendment S″'s prototype):

| input | parameters | time (compiled) | where |
|---|---|---|---|
| R-3.5-28 | `FQ 4` | `integrateE` about 233 s (`abs`) | builder (its steps and `repOfC`'s walk) |
| R-3.1.5-69 | `FQ 5` | `integrateE` about 437 s (`abs`) | the exp RDE's limited integration (`liNonLogK` → `paramExpLI` → `coreG` → `solveSel`) |
| R-3.3-1191 | `FQ 11` | over 300 s (certificate built, run not finished) | builder (`bstep_logRw`, `normalizeR`) |
| R-3.2.3-108 | `FQ 15` | over 300 s, in the builder | builder (`visitC`, `normalizeR`) |

**Possible directions** (not scoped):
- delayed or fraction-free normalization in `FQ`;
- a cheaper `SP.gcd` (e.g. a content/primitive-part split, or heuristic gcd);
- modular or evaluation-and-interpolation arithmetic for `RatFn` over `FQ`.

Any of them touches `FQ`'s lawful operations, used by route A's representative and by the
checker. So any change goes through sign-off.

### Debt 27 step 1: `ConstOps.rebase` for `FQ` (2026-12-09; text for sign-off, not gated)

Branch `tb-rebase`, commit `4e3686fa`, based on `main` before amendment S″. Its size is 383 lines
(`Risch/FF/Rebase.lean` 301, `Risch/TB/RebaseLawful.lean` 82) plus 59 lines of tests, against the
150–300 estimate. The excess is the injectivity proof and the `toFrac` plumbing.

**Definitions (for sign-off).**
- **`ConstOps.rebase : ℕ → ℕ → K → K := fun _ _ x => x`** (TB-D5 gains a field; the default is the
  identity). It is untrusted: every lemma that uses it assumes `RebaseLawful`. It is unused until
  step 2.
- **`opsFQ`'s `rebase j d x`**: `FQ.rebase ⟨k + 1 + j, _⟩ d x` when `k + 1 + j ≤ k + J`, else `x`.
  Symbol `j` of `symsFQ k J` is the parameter `c_{k+1+j}`.
- **`FQ.rebase w d`**: `Quotient.map` of `FQpair.rebase`, which applies `SP.powVar w (max d 1)` to
  the numerator and denominator. It is computable. In `p v ts`:
  - `v = w`: the exponents are multiplied by `d`;
  - `v < w`: unchanged;
  - `v > w`: recurse into the coefficients.
- **`RebaseLawful cf`** (a `Prop` structure, new): for every `j`, `d`, `cf.ops.rebase j d`:
  - is a ring hom and injective;
  - maps `σⱼ ↦ σⱼᵈ` for `j < σ.length` and `0 < d`;
  - fixes the other symbols and `ι`'s image.

**Proved, no `sorry`:**
- **`FF` level:**
  - `wf_powVar`;
  - `den_powVar` / `denK_powVar` (`den` commutes with the substitution `X_w ↦ X_wᵈ`);
  - `substPow_injective` (under `X_w` isolated, it is `Polynomial.expand d`);
  - `FQ.toFrac_rebase`, `FQ.rebaseHom`, `FQ.rebase_injective`, `FQ.rebase_fvar_self`,
    `FQ.rebase_fvar_ne`;
  - `FQpair.rebase_of_varsBelow` (pairs below `w` are fixed syntactically).
- **`TB` level:** `rebaseLawful_cfFQ : RebaseLawful (cfFQ rep k J)`.

**Trust base:**
- **Pins** in `Test/Adr55Statements.lean`:
  - `ConstOps` with the new field and its default;
  - `opsFQ`'s body;
  - the `RebaseLawful` structure;
  - `rebaseLawful_cfFQ`'s statement.

  The `FF` definitions are not pinned: they are trusted only through the lemma.
- **Four new perturbations**, each rejected:
  - `RebaseLawful` without `inj`;
  - `RebaseLawful` without `fixι`;
  - `opsFQ` re-basing `c_{k+j}`;
  - `ConstOps`' default not the identity.

  `test_adr55_statements.py`: 72 perturbed copies rejected, rc 0.

**Sanity tests** (`Test/FQRebase.lean`), each failing for a trivial or misplaced map:
- `c₁ ↦ c₁²`, `c₁ ↦ c₁³`, with `c₁² ≠ c₁` checked;
- `c₀`, `c₂` and rationals fixed;
- `(c₁ + 1)/(c₁ − 1) ↦ (c₁² + 1)/(c₁² − 1)`;
- `+`, `·` and `/` respected on a sample;
- `c₁` and `−c₁` kept apart although their squares agree;
- `d = 0` acting as `d = 1`;
- through `cfFQ`: symbol `j` ↦ `c_{1+j}`, `ι`'s image and out-of-range indices fixed.

**Checks run:** `lake build`; `FQRebase`, `Adr55Statements`, `Adr55Build1` and `S2bP` rc 0;
`test_adr55_statements.py` rc 0; `check_axioms.sh` and `check_imports.py` rc 0.

## Debt 27 step 2: the in-pass re-basing amendment (ADR 0055) — text for sign-off (2026-12-09; no proofs)

**The lead's instruction (2026-12-08, overnight), verbatim:**

> Overnight: after S″ is gated, go ahead with step 1 (ConstOps.rebase),
> treating its ConstOps field as signed off. Then start step 2: draft the
> in-pass re-basing amendment's text in the ADR and stop there for
> sign-off; no proofs on step 2 until then. Leave a report.

This section is the draft. Nothing below is built. It refines the scoping of 2026-12-07
(`~/scratch/s2bp/debt27-fix-scoping.md`) against the code on `main` and step 1's `RebaseLawful`.

### What changes in the builder (ADR 0055, TB-D5)

**Today.** At an exp position `p`, `bstep`'s exp branch computes the constant `Q` of the argument's
`ℤ`-combination and its coordinates `rr` on the ledger's exponents (`spanQS`). Where some `rr j` is
fractional on exp entries only (the set `fr`):
- if `(1, p)` is not yet charged, it returns `.rescaleE (fr.map (epos j, den (rr j))) p b`;
- `loopStep` then restarts the pass with `ediv` refined (`mergeE`) and charges `(1, p)`;
- the new pass divides the entry created at `epos j` by its `ediv`;
- if `(1, p)` was charged already, it takes the fallback `newE` (known debt 27, test (b)).

Fallback (a), a fractional coefficient on a log entry, stays unchanged.

**Proposed: re-base inside the step.** Where today `bstep` returns `.rescaleE`, it instead:

1. For each `j ∈ fr`, with `dⱼ := den (rr j)` and `ψ := ψ_{j₁,d₁} ∘ … ∘ ψ_{jₙ,dₙ}`, where
   `ψ_{j,d} := cf.ops.rebase j d` (step 1; `σⱼ ↦ σⱼ^{dⱼ}`), maps the whole state `b` through `ψ`.
   Under `RebaseLawful`, `ψ` is an injective ring hom fixing `ι`'s image and the other symbols, so
   symbol `j` now stands for `e^{aⱼ/dⱼ}`. Componentwise:
   - **tower, values, shifts** (`b.s`): `TowerK.mapF ψ` (exists, with `mapF_D`, `mapF_w`,
     `mapF_log`), `LvlK.mapF ψ` on `val`, `ψ` on `sh`;
   - **ledger** (`b.L`): entry `j ∈ fr`, `expK i a ↦ expK i (ψ a / dⱼ)`; every other entry maps its
     `K` fields by `ψ`;
   - **annotations** (`b.anns`): `K` fields by `ψ` (`genL h`, `genE`'s `q`); every ledger vector
     (`genE`'s, `rwE`'s and `rwL`'s `m`) has coordinate `j` multiplied by `dⱼ`, because the old
     `bⱼ` is the new `bⱼ^{dⱼ}`;
   - **log-constant events** (`b.ev`): their relation vectors' coordinate `j` ×`dⱼ`;
   - **the mirror** (`b.m0`, over `K₀`, symbols read as `0`): ledger entry `j`'s `q₀ ↦ q₀/dⱼ`, and
     annotation vectors as above. Its values are in `K₀` and do not change;
   - **the base** (`b.base`): coefficients by `ψ`;
   - **unchanged:** `epos`, `isExp`, `gpos`.
2. Recomputes `Q`'s coordinates on the re-based ledger. They are now integral, and the step
   applies `rwE k m` with the integral `m`, as in the existing integral branch.

**Removed:**
- `BR.rescaleE`;
- `loopStep`'s `rescaleE` arm;
- `BRun.ediv` and `mergeE`;
- the charged kind `(1, p)`;
- fallback (b), the `!rn.charged.contains (1, p)` test;
- `newE`'s `lookD rn.ediv p 1`, which becomes `1`.

`fuelOf` is unchanged (now loose). There is no new loop: one in-pass re-basing makes the step's
coordinates integral at once.

**New definitions (for sign-off):**
- `BSt.mapRebase (cf) (fr : List (ℕ × ℕ)) (b : BSt K₀ K) : BSt K₀ K`, as in (1);
- `AnnC.mapRebase`, `LedgerE.mapRebase`, and the `ev` and mirror maps;
- `bstep`'s exp branch as in (2).

They are untrusted for soundness: the checker (`repOfC`) still re-walks the final certificate. Their
proofs use `RebaseLawful cf`, which becomes a hypothesis of the lemmas that case-split `bstep`. It is
discharged for `cfFQ` by `rebaseLawful_cfFQ`.

### Statements that change (signed text)

- **TB-D5:** `BRun` (no `ediv`), `BR` (no `rescaleE`), `bstep`'s exp branch, `loopStep`. These are
  pinned in `Test/Adr55Statements.lean` (`bstep_C`, `loopStep`), so the pins are re-taken.
- **TB-S12b `charged_le`:** the hypothesis naming kinds `0`/`1`
  (`kp.1 ≠ 2 → kp.1 < 2 ∧ …`) becomes `kp.1 ≠ 2 → kp.1 = 0 ∧ …`. The bound `2·nEL e₀` still holds,
  and could be tightened; it is kept.
- **TB-S12c `reached_charged_kinds`:** the same change of kinds.
- **The perturbations** in `test_adr55_statements.py` that name `rescaleE`, `ediv` or kind `1` are
  rewritten; one new perturbation: "the in-pass re-basing without the ×dⱼ on annotation vectors"
  (rejected by the `bstep_C` pin).

**No ADR 0051 statement changes in step 2.** `buildFQ_noW` and `buildFQ_ledgerFree` keep their
text, with new proofs. Steps 3 and 4 then change C-D14 and `buildFQ_ledgerFree`'s hypotheses.

### Proofs to redo or add (for the estimate; none started)

24 modules mention `bstep` (TB 14, S2b 9, `NLM/Exact` 1; the last only imports it, to be checked).
The proofs that case-split `bstep`'s result gain the in-pass re-basing case and lose `rescaleE`.

| part | what | lines |
|---|---|---|
| `mapRebase` and its algebra | the state map; `ψ` commutes with `TowerK.mapF`, `LvlK.mapF`, `LedgerE.a`/`b`; ledger exponents' `ℚ`-independence kept (`ψ` injective) | 250–450 |
| simple invariants | `L17`, `Fuel` (TB-S12b/c, now simpler), `Walk0`, `SF`, `Support`, `Base`, `Const2b`, `Pass`; S2b `NoWitStep`/`NoWitPass`/`NoWitTop`, `FreeLedger`, `FreeExpF1`, `FreeLift` | 600–1,000 |
| semantic invariants | TB-S8's chain (`S8`, `ArgI`, `Real3`, `SatW`, `S6Undef`): the walk replayed after `ψ` (`visitC`/`walkC` commute with `ψ`, new); realizations: a realization `κ` of the old state gives `κ'` with `κ'(σⱼ)` a `dⱼ`-th root of `κ(σⱼ)` and `κ = κ' ∘ ψ` (exists: a `d`-th root of an element transcendental over the others is still transcendental over them) | 800–1,500 |
| F2 replaced | step-local exp freeness (`newE` only outside the `ℚ`-span; `ψ` keeps independence), like the log half | 300–600 |
| F2 deleted | `FreeQ.lean` (730), most of `FreeE.lean` (751), `reached_IntInv`'s part of `FreeRun.lean` | about −1,500 to −1,900 |

**Total new:** 1,950–3,550. With the deletions, the net is about 50 to 2,050. With the lead's ~2× factor for
composition proofs, 3,900–7,100 new.

**Checkpoint and trigger:**
- the lead set a checkpoint at ~1,000 lines and a trigger at 4,000;
- suggested checkpoint: after `mapRebase`'s algebra and the simple invariants;
- the semantic invariants are the risk.

### Changed test expectations to expect (rule 14)

- **`Test/S2bP.lean`:** C′'s guards, `cert eC == some (false, false, 4, false)` and
  `run eC == "refused notFree"`. The ledger should become free, and the answer `integral` (C′'s
  integrand is a constant times `e^{2x}`). That is refused → answer, not a flip between `integral`
  and `notElementary`; it will be recorded.
- **Known debt 27's original example** (`ADR 0055` tests): its certificate changes. It is outside
  S2b's scope.
- **TB tests that observe `passes`, `charged` or `ediv`** (e.g. a pass count after a re-basing):
  their values change and will be listed when built.

Any `integral` ↔ `notElementary` flip found stops the work and is reported before committing.

### Risks

- **The walk replay under `ψ`** (`visitC`/`walkC`) has no precedent in TB. It is the largest
  uncertainty.
- **The realization step** needs a lemma producing `κ'` from `κ` (roots of transcendental values).
  Mathlib has algebraic independence under adjoining roots only indirectly; an extension of
  ADR 0039's S7 may be needed.
- **Annotations recorded before the re-basing** keep their meaning only if every ledger vector
  in them is rescaled. A missed one is a soundness-irrelevant bug, since the checker rejects the
  certificate, but it is a liveness bug. A guard: re-basing inputs (C′, known debt 27's example,
  the 29 nested probes) must still pass `repOfC`.

### Decisions for the lead

1. Sign-off of the text above:
   - the state map `mapRebase` and its componentwise rules;
   - the removals (`rescaleE`, `ediv`, kind `1`);
   - TB-S12b/c's restated kinds.
2. Whether `RebaseLawful cf` as a hypothesis of the TB lemmas is acceptable, or whether it should
   become a field of `BCfg`'s well-formedness, the way the other `cfFQ` facts are carried.
3. The checkpoint position (suggested: after `mapRebase`'s algebra and the simple invariants, about
   1,000 lines).

### The lead's decisions on step 2's text (2026-12-09), verbatim

> Step 2: (1) Mapping rules and removals signed off. Conditions: show
> TB-S12b/c before and after side by side in the ADR; regression check
> that every input that answered before gives the same answer, with C′
> the only expected change (refused notFree → integral); C-S2's text
> unchanged. (2) RebaseLawful as a hypothesis on the statements that need
> it, not a BCfg field (the default identity rebase isn't lawful). (3)
> Checkpoint when the new bstep compiles and about a quarter of the 27
> case-split proofs are redone, or at 1,000 lines, whichever first;
> report the projected total. Trigger stays at 4,000.

Work on branch `tb-inpass-rebase` (worktree `~/scratch/wt-step2`).

### Step 2 checkpoint (2026-12-09): `bstep` compiles; about 1,000 lines

Branch `tb-inpass-rebase`, last commit WIP (L17 not yet compiling; no `sorry` anywhere). Diff against
`main` in `Risch/`: 987 lines added, 251 removed. About 70 of the added lines are moved from `L17.lean`.

**Done:**
- **The new `bstep`** (`Builder.lean`), compiling:
  - `inpassFd`, `rebaseMap`, `scaleV`, `LW.mapK`, `AnnC/LedgerE/PolyLv.mapRebase`, `StC.mapK`,
    `BSt.mapRebase`;
  - removed: `rescaleE`, `ediv`, `mergeE`, `loopStep`'s arm.
- **`Fuel.lean`**, compiling:
  - TB-S12b/c restated (below);
  - `GInv` kept;
  - the `rescaleE` freshness lemmas deleted.
- **`MapRebase.lean`** (735 lines), compiling:
  - ψ's facts under `RebaseLawful`;
  - `combA`/`combB`/`absEven` commute with the re-basing;
  - **`visitC_mapK` and `walkC_mapK`**: one visit, and the walk, commute with ψ. The draft named
    this as the largest uncertainty; it is now proved;
  - `RebaseCtx`, `inpass_ok`, `walkC_mapRebase`.
- **`L17.lean`**:
  - compiling: the walk invariant, the value order and `LInv` (`LInv.mapRebase`);
  - written, not yet compiling: regularity (`regular_mapF`), shifts, `grow`, and TB-S8′'s new step
    (`inpass_combA`: the numerators combine the re-based exponents to ψ(Q); `inpass_visit`).

**TB-S12b/c, before and after** (only the kinds change; the bound is kept):

| | before | after |
|---|---|---|
| `charged_le`'s `hc`, non-split pairs | `kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c` | `kp.1 ≠ 2 → kp.1 = 0 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c` |
| `charged_le`'s conclusion | `rn.charged.length ≤ 2 * nEL e₀` | unchanged |
| `reached_charged_kinds`' conclusion, non-split pairs | `kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, …= .exp c` | `kp.1 ≠ 2 → kp.1 = 0 ∧ ∃ c, …= .exp c` |
| the pairs' kinds (docstrings) | `(0, p)`, `(1, p)` at exp positions, `(2, p)` at log positions | `(0, p)` at exp positions, `(2, p)` at log positions |

**Departures from the signed text** (for the lead's review):
1. **The events `ev` are not rescaled.** Their vectors are coordinates on tower generators (from
   `spanQS s.T.w …`), not on the ledger, and ψ fixes the generators. The draft was wrong here.
2. **The new coordinates are the numerators** of `rr`, not a second `spanQS`. With `dⱼ = den rⱼ`,
   `numⱼ·(ψaⱼ/dⱼ) = rⱼ·ψaⱼ`, so they are the same coordinates (`inpass_combA`).
3. **`bstep`'s guard uses `isLogAt L j`** for "a log entry", instead of an inline `match` (the same
   meaning: the default entry is an exp entry). This lets the lemmas name it.
4. **`RebaseLawful` comes as `RebaseCtx cf sub`**: `RebaseLawful cf ∧ cf.J ≤ cf.σ.length ∧` the walk's
   constants are in `ι`'s image. Every lemma that case-splits the new branch takes it, and it is
   discharged for `cfFQ`.
5. **`bstep_go_grow` is restated as a disjunction**: either the ledger is extended, or it is re-based
   at an exp position. The ledger is no longer prefix-stable across a step. Its five users (`Walk0`,
   `Support`, `Const2b`, `S6Undef`, `grow_le`) need the second case.
6. **Not in the estimate:** the coprime base's invariants `BaseOK`/`BCov` must survive ψ (the base's
   polynomials are mapped). They are needed by `bstep_go_base`.

**Projected total** (new lines; F2's deletions not counted):

| part | lines |
|---|---|
| so far | ~1,000 |
| rest of `L17` (regularity, shifts, `grow`, `ne_internal`, base invariants under ψ) | 250–450 |
| simpler TB invariants: `SF`, `Support` (ψ maps `Fₜ` into itself), `Pass`, `Const2b`, `S6Undef`, `S8` | 500–900 |
| semantic invariants: `Walk0`'s `WInv` (a new specialization at `dⱼ`-th roots of the symbols' values), `Real3`, `ArgI`, `SatW` | 1,000–2,000 |
| S2b (`NoWit*`, `FreeLedger`, `FreeExpF1`, `FreeLift`) and F2's replacement | 800–1,500 |
| tests, pins, perturbations | 150–250 |
| **total** | **3,700–6,100** |

The trigger (4,000) will probably be reached during the semantic invariants. The low end assumes
`Walk0`'s specialization transfers by an argument like `visitC_mapK`'s. The high end assumes it has
to be rebuilt through the tower (`LocalSpec.extend`, as in `init_WInv`).

### The lead's decisions at the step 2 checkpoint (2026-12-09), verbatim

> Step 2: continue, riskiest first. Departures 1–3, 5, 6 accepted. 4
> accepted on condition that RebaseCtx for cfFQ is a proved lemma (all
> three conditions), not a remark.
>
> Next: Walk0's specialization at dⱼ-th roots, before the rest of L17 and
> the simpler invariants. If it carries over by a visitC_mapK-style
> argument, the trigger moves to ~6,500 lines: continue through the
> rest, reporting every ~1,500. If it has to be rebuilt step by step
> through the tower, stop and report with a revised estimate before
> going on.

### Step 2: Walk0's specialization does not carry over along ψ (2026-12-09; stop and report)

`rebaseCtx_cfFQ` is proved (`MapRebase.lean`): all three conditions, for `cfFQ rep k J` and
`(e₀.mapC ι).subterms`.

**Finding.** Walk0's invariant cannot be transferred by an argument like `visitC_mapK`. It has to be
rebuilt. There are two reasons.

1. **The re-based symbol is not in ψ's image.** `WInv` requires every symbol `σᵢ` to be in the
   specialization's domain, with value `sᵢ` (`hsym`). After the re-basing, `σⱼ` must take the value
   `E(âⱼ/dⱼ)`, a `dⱼ`-th root of its old value. A specialization pulled back along ψ is defined only
   on ψ's image, and `σⱼ` is not in it (over `FQ`, `c_j ∉ ℚ(…, c_j^d, …)`). The domain must be
   extended by adjoining `σⱼ`. There is no lemma for that. `RebaseLawful` does not state the
   linear-disjointness fact it would need (`K` free over ψ(K) with basis `1, σⱼ, …, σⱼ^{d−1}`).
2. **The symbol values are fixed for the whole pass.** `WInv cf κ'' S C evW X e₀ s b` takes one list
   `s` of symbol values. `symbols_const` (`Const2b.lean`) proves them constant by replaying the whole
   pass from `init` with `padTo s t`, for every `t`. With in-pass re-basing, entry `j` means `E(âⱼ)`
   before the step and `E(âⱼ/dⱼ)` after it. No single `s` satisfies `WInv` at both. So the replay, and
   `PushOK`/`Gsym`, must allow symbol values that change at a re-basing step.

   Real3, ArgI and SatW have the same structure: one realization `κ` of `K` for the whole pass, which
   must change at the re-basing step.

**Rebuilding** means, at a re-basing step:
- a new base specialization at the new symbol values (`hP0`, available over `FQ`);
- a replay of the mapped walk (`walkC_mapRebase`), through the visit-level lemmas (`W_set`, `W_push`,
  `led_visit`);
- the shadow of the scaled annotations: the same as before, with entry `j`'s `â` divided by `dⱼ`;
- `symbols_const`'s induction restated for symbol values that change at re-basing steps;
- the same for Real3, ArgI and SatW's realizations.

**Revised estimate** (new lines; F2's deletions not counted):

| part | lines |
|---|---|
| done (to `rebaseCtx_cfFQ`) | ~1,050 |
| rest of `L17` | 250–450 |
| simpler TB invariants | 500–900 |
| Walk0/Const2b: replay at a re-basing step, the scaled shadow, `symbols_const` with changing symbol values | 1,000–2,100 |
| Real3, ArgI, SatW, S6Undef: the same for their realizations | 900–2,000 |
| S2b and F2's replacement | 800–1,500 |
| tests, pins, perturbations | 150–250 |
| **total** | **4,650–8,250** |

Before: 3,700–6,100. The semantic part grows from 1,000–2,000 to 1,900–4,100.

### The lead's decision after the Walk0 finding (2026-12-09), verbatim

> Stop the in-pass rebuild. Scope the restart alternative first: keep
> the per-pass design, replace fallback (b) with repeated re-basing
> restarts, and change only the fuel accounting. Main question: a
> termination bound on the number of restarts. Candidate argument: each
> re-basing makes the ledger's lattice strictly finer; if every coordinate
> that can arise lies in one finitely generated group fixed by the input's
> exp constants, the number of re-basings is bounded by the prime factors
> (with multiplicity) of the index. Check whether the pass can create
> coordinates outside such a group. Write it up in ADR 0051 with an
> estimate, and say which of the in-pass work carries over. No proofs;
> stop for decision. Keep tb-inpass-rebase as is.

## Known debt 27: the restart alternative, scoped (2026-12-09; no proofs; for decision)

Branch `tb-inpass-rebase` is kept as it is (last code commit: `rebaseCtx_cfFQ`). This section is on
the docs branch `adr51-debt27-restart`.

### The design

- The per-pass design stays: `rescaleE`, `ediv`, `mergeE`, kind `1`. Each pass starts from `init`
  with fixed choices `rn`.
- Fallback (b), the `!rn.charged.contains (1, p)` test, is removed. A fractional coordinate on exp
  entries only always asks for a re-basing restart.
- Fallback (a) (a log entry among the fractional coordinates) is unchanged.
- The fuel accounting changes so that a position may be charged kind `1` more than once.
- The semantic invariants (Walk0, Real3, ArgI, SatW) are per pass, with one symbol-value list and one
  realization per pass. They are untouched by a restart. This is the alternative's main advantage
  over the in-pass design.

### Can the pass create coordinates outside one fixed group? Yes, by three mechanisms

The candidate argument needs every exp constant `Q_p` (at every position, in every pass) to lie in
one finitely generated group `G`, with the ledger's lattice `Λ` only growing from pass to pass. Then
`[G : G ∩ Λ]` drops strictly at each re-basing, because the requesting `Q_p ∈ G` is not in `Λ` (the
entries are `ℚ`-independent, TB-S10, so its coordinates are unique). The number of re-basings is
then at most `Ω([G : G ∩ Λ₁])`. Three mechanisms in today's builder break the premise.

- **M1, the `try1`/`try2` flip (genE's dropped constant).** An exp generator drops its argument's
  symbol constant `q` (`try1`) only if `solveZ` finds `q − shK cv` with *integer* coordinates in the
  current ledger. Otherwise it drops `0` (`try2`). After a re-basing the lattice is finer, so `try1`
  can succeed where it failed. The generator's value then shifts by `q/d`, and every later exp
  constant changes by `kⱼ·q/dⱼ`. So:
  - the `Q_p` of later positions change from pass to pass;
  - so do the ledger entries created from them;
  - `Λ` is not monotone across passes.

  This is C′'s recorded mechanism ("`try1`'s genE constant `q` succeeds only once a later
  `rescaleE` has refined the ledger"), the one that reaches fallback (b) today. **It is the only
  decision in a pass that depends on the lattice and not just on `ℚ`-relations**, apart from the
  re-basing test itself and the oracle choices under R1 below.
- **M2, nested exp constants** (`xFreeExpArgHasExp`, `expArgHasXFreeExp`). A constant written in an
  exp entry's symbol `σⱼ` changes value in `K` when `σⱼ` is re-based. In the next pass it is
  `σⱼ^{dⱼ}`, not `σⱼ`. So the `Q_p` of different passes are not in one subgroup of `K`. They are in
  one only up to ψ (`σⱼ ↦ σⱼ^{dⱼ}`), which keeps every `ℚ`-relation (ψ is an injective ring hom). So
  M2 is harmless if the argument is stated up to ψ.
- **M3, tower rescales and splits (kinds `0` and `2`).** These restarts change the tower: a rescale
  changes the scales of earlier exp generators. So they change the constants of later positions. A
  position re-based before them can ask again after them.

So the candidate argument holds as stated only where `Q_p` is the same in every pass. That is the
class the two exp narrowings define, the class where F2 already proves (b) unreachable. On the
inputs debt 27 is about (C′), M1 breaks it.

### A fix for M1, and a simpler bound

**Builder change (signed text).** Make genE's choice of dropped constant depend on `ℚ`-relations
only:
- if `q − shK cv` has integer coordinates in the ledger: drop `q` (today's `try1`);
- if its coordinates are fractional on exp entries only: ask for a re-basing restart at this
  position (kind `1`, as for an exp rewrite);
- otherwise (out of the `ℚ`-span, or fractional on a log entry): drop `0` (today's `try2`).

Then the one outcome that depended on the lattice, whether `try1`'s `solveZ` succeeds, becomes a
restart. A pass's remaining decisions depend only on:
- `ℚ`-span membership: `spanQS` over the ledger and over the tower's `w`s;
- `constOfK`, `v = 0`, lengths, `decompLv`/`splitIn`'s gcds;
- the oracles (R1).

ψ preserves all of these.

**Claim (to be proved; the basis of the estimate).** Within an *epoch*, a run of passes with no
kind-`0` or kind-`2` restart, passes differ only in `ediv`. With the builder change, pass `n+1`
agrees with pass `n`, mapped by ψ, up to the position `pₙ` of pass `n`'s re-basing:
- the created entries are divided, as in `BSt.mapRebase`;
- `newE`'s creating vector has `ediv` at the entry, as `scaleV` gives;
- later vectors have coordinate `j` times `dⱼ`, by uniqueness of the `ℚ`-coordinates.

At `pₙ` the coordinates are now integral. So pass `n+1`'s first re-basing, if any, is at a position
`> pₙ`.

**Bound.**
- Within an epoch, kind-`1` restarts are at strictly increasing exp positions: at most `nE` of
  them, where `nE` is the number of exp subterms.
- Epochs end at kind-`0`/`2` restarts, which are still charged once per pair (TB-S12a/b): at most
  `2·nEL + 1` epochs.
- Total passes: at most `(2·nEL + 1)·(nE + 1)`.

This bound is computable from the input, so it can be `fuelOf`. The candidate's index bound would
also hold under the claim (`G` the `ℚ`-span's lattice of an epoch's constants, up to ψ). But it is
not computable from the input alone: it would need a fuel computed after pass 1. The positional
bound is simpler and is the one I suggest.

**The measure.** `charged` becomes per epoch for kind `1`:
- either the kind-`1` pairs are cleared at a kind-`0`/`2` restart;
- or they are tagged `(1, epoch·M + p)`.

TB-S12a's freshness ("a restart charges new pairs") then holds by construction, as now.
TB-S12b becomes "at most `(2·nEL + 1)·(nE + 1) − 1` restarts", and TB-S12c keeps the kinds `0`/`1`
(exp) and `2` (log), with epochs. TB-S8's claim that a repeat never happens on in-class inputs
becomes a claim that kind-`1` positions strictly increase within an epoch.

### Risks

- **R1, the oracles' choices.** The claim needs every decision a pass makes to commute with ψ.
  - `splitSym` over `FQ` is defined by orders of vanishing (`ordV`). It scales them by `dⱼ`, which
    matches `scaleV`, so it is consistent.
  - `logRel` and `logIndep` evaluate at numeric points (`points`, `searchPt`). On ψ-mapped inputs
    they may find a different checked relation or point. If `logRel` returns a different `(N, m)`,
    the log rewrite's annotation differs, and so may its value.
  - Mitigations:
    - (i) show that any two checked relations give the same value when the log entries are
      independent;
    - (ii) show that on the scope `logRel`'s inputs contain no exp symbol, so ψ fixes them;
    - (iii) add an equivariance field to `RebaseLawful`'s companion and prove it for `cfFQ`.

  Not yet known which applies. This is the main risk.
- **R2, uniqueness of `spanQS`'s answer.** The claim uses unique `ℚ`-coordinates:
  - over the ledger, TB-S10 gives them (entries `ℚ`-independent);
  - over the tower's `w`s, they need the `w`s to be `ℚ`-independent in a regular tower. I believe the
    structure theorem gives this, but there is no lemma.
- **R3, behaviour changes.**
  - The genE rule changes certificates wherever `try1` failed only for integrality: the re-basing
    now happens and `q` is dropped.
  - C′ should become `integral`. That is not tested; no prototype was run.
  - Rule 14 applies; no `integral` ↔ `notElementary` flip is expected, but it must be measured.

### Estimate (new lines; F2's deletion not counted)

| part | lines |
|---|---|
| `Builder`: keep `rescaleE`/`ediv` (main's code), the genE rule, `loopStep` with epochs, the new `fuelOf` | 80–150 |
| `Fuel`/TB-S12a–c with epochs and the positional bound | 200–400 |
| one non-re-basing `bstep` commutes with ψ: `spanQS` uniqueness (ledger; tower `w`s, R2), `constOfK`, `decompLv`/`splitIn`/base, `logConstAnn` with R1 | 700–1,400 |
| the cross-pass prefix lemma within an epoch, and "kind-`1` positions strictly increase" | 300–600 |
| per-pass invariants for the genE rule (`L17`, Walk0's `bstep_W`, Real3, ArgI, SatW, S6Undef, S2b `NoWit*`): one changed branch each | 200–500 |
| S2b: F2 deleted; the free-ledger lemma on the current scope without F2 | 300–700 |
| tests, pins, perturbations | 150–250 |
| **total** | **1,930–4,000** |

About 750 of these lines exist on `tb-inpass-rebase` (below). What remains is **1,200–3,250**,
against **3,600–7,200** for the in-pass rebuild. R1 is not priced in: mitigation (i) or (iii) could
add 200–600.

### What carries over from `tb-inpass-rebase`

**Carries over (about 750 lines).** The cross-pass prefix lemma is a `visitC_mapK`-style argument
over passes.
- From `MapRebase.lean`:
  - ψ's facts under `RebaseLawful` (`rebaseRH`, `rebaseMap_injective`/`_ι`/`_sym`);
  - `combAB_mapRebase`;
  - `visitC_mapK`, `walkC_mapK`;
  - `RebaseOK`, `rebaseOK_of`, `inpass_ok` (renamed);
  - the `lookD` lemmas;
  - `RebaseCtx` and `rebaseCtx_cfFQ`;
  - the field lemmas.
- From `L17.lean`: `regular_mapF`, `LInv.mapRebase`, `inpass_combA` (the arithmetic that makes
  pass `n+1`'s coordinates the scaled ones).
- From `Builder.lean`: `BSt.mapRebase` and its parts, as proof-only definitions. They move out of
  the builder.

**Does not carry over.**
- The new `bstep` branch.
- The in-pass `Fuel` restatement (kind `1` stays).
- `L17`'s in-pass cases and `inpass_visit`.
- `bstep_go_grow`'s disjunction (reverted).
- The checkpoint's departures 1–6 lapse with the in-pass design, except 4: `RebaseCtx`, as a
  hypothesis of the equivariance lemmas.

### Decisions for the lead

1. Whether to take the restart alternative with the genE rule change (signed text: `bstep`'s genE
   branch, `loopStep`, `fuelOf`, TB-S12a–c).
2. R1: which mitigation, or a short spike first (does `logRel` ever see an exp symbol on C′-like
   inputs; can (ii) be proved).
3. Whether to prototype the genE rule on C′ and the 29 nested probes before any proof (a measured
   check of R3 and of the strictly-increasing claim).

### The lead's request (2026-12-09), verbatim

> Restart alternative: promising, but no sign-off of its text yet.
> First, a prototype (no proofs): the new generator rule on C′ and the 28
> nested probes, logging per pass the re-basing positions (to test the
> strictly-increasing claim) and whether logRel/logIndep choose
> differently on ψ-mapped inputs (R1). Report answers, including whether
> C′ becomes integral (R3). For R1's way out, prefer making the oracles'
> output canonical (a unique normal form of the checked relation, as
> route A's canon), so commuting with ψ follows from ψ preserving
> ℚ-relations; if that's not among your three, say which you'd pick.
> Add R2's unique-coordinates lemma to the estimate as its own item.
> Then stop for sign-off of the text.

### The restart alternative's prototype (2026-12-09; scratch only, no proofs)

**Set-up.** `~/scratch/debt27/proto/` (not on any branch):
- `ProtoBuilder.lean` is main's `logConstAnn` … `buildCT` copied and renamed, with three changes:
  - the genE rule (integral → drop `q`; fractional on exp entries only → re-basing restart at `p`;
    otherwise drop `0`);
  - fallback (b) removed;
  - kind-`1` charges cleared at kind-`0`/`2` restarts (epochs), with fuel `(2·nEL + 1)·(nEL + 1)`.

  A repeat of `(1, p)` within an epoch is refused and logged, which tests the claim. The builder
  record's proof fields are `sorry`, in scratch only.
- `ProtoMain.lean` runs each input through the prototype builder (`certP`) and main's
  (`towerBuilderFQ`), and through `integrateE` with the prototype builder for `FQ 0` inputs.
- The inputs: C′ and its three controls (`Test/S2bP.lean`), and the 46 probes of
  `Test/S2bFreeLedger1-5.lean`.
- **R1 test:** at every `logConstAnn` call, for every exp entry `j` and `d ∈ {2, 3}`, the prototype
  compares the oracles on `ψ = rebase j d` applied to the call's inputs:
  - `splitSym` must give `ψ κ₀` and the exponent of `j` times `d`;
  - `logRel` and `logIndep` must give the same answers.
- Run interpreted (`lean --run`), one input per process, through `heavy_run.sh --light`, 600 s each.
  No input timed out.
- Main's code was built in `~/scratch/wt-restart`. Outputs are in `out/`, summary in
  `summary-20261209.md`.

**Results:**
- **C′ (R3): `refused notFree` → `integral`.**
  - The prototype re-bases at position 7 (the genE rule: `try1`'s constant fractional) and then at
    15.
  - The ledger has length 3 and is free (main's: length 4, not free).
  - `integrateE` answers `ranGen … integral`. This is refused → answer, not a flip.
  - The controls C′₁–C′₃ also answer `integral`, with certificates the same as main's.
- **Probes.** There are 29 nested probes by `xFreeExpArgHasExp` (the count "28" in this ADR's earlier sections was wrong; corrected here and below):
  - all 46 probes give the same `(hasW, descent, ledger length, free)` as main's builder;
  - 25 of the 29 nested probes take at least one re-basing restart, up to 3 per run;
  - the answers of the 32 `FQ 0` probes are 19 `integral` and 13 `notElementary`. Main's answers
    were not run, only its certificates, so the answers are not compared;
  - the 14 `FQ 1` probes were run through the builder only.
- **Strictly increasing claim: no counterexample.** On every input, every kind-`1` restart within an
  epoch is at a later position than the epoch's previous one. No repeat within an epoch occurred.
  No input had a kind-`0` or kind-`2` restart, so epochs were not exercised.
- **R1: no difference observed.** 294 oracle comparisons, 158 of them on inputs that ψ actually
  changes:
  - `splitSym` was equivariant every time;
  - `logRel` and `logIndep` never chose differently.

**The prototype's table:**

| input | nested | xfe | proto cert | main cert | proto run | main run | kind-1 restarts | k0 | k2 | rc |
|---|---|---|---|---|---|---|---|---|---|---|
| CP.eC | true | true | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=4, free=false) | gen integral | refused notFree | p7 p15 | 0 | 0 | 0 |
| CP.eC1 | true | true | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p5 p17 | 0 | 0 | 0 |
| CP.eC2 | true | true | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p7 p15 | 0 | 0 | 0 |
| CP.eC3 | true | true | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p7 | 0 | 0 | 0 |
| F1.t_A1 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen integral | - |  | 0 | 0 | 0 |
| F1.t_A2 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen integral | - |  | 0 | 0 | 0 |
| F1.t_A3 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - |  | 0 | 0 | 0 |
| F1.t_A4 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen integral | - |  | 0 | 0 | 0 |
| F1.t_A5 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - |  | 0 | 0 | 0 |
| F1.t_A6 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p9 | 0 | 0 | 0 |
| F1.t_A7 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - |  | 0 | 0 | 0 |
| F1.t_A8 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p19 p21 | 0 | 0 | 0 |
| F1.t_B1 | true | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | gen notElementary | - |  | 0 | 0 | 0 |
| F1.t_B2 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen notElementary | - | p17 | 0 | 0 | 0 |
| F1.t_B3 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p21 | 0 | 0 | 0 |
| F1.t_B4 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p5 p13 | 0 | 0 | 0 |
| F1.t_B5 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen notElementary | - | p11 p14 | 0 | 0 | 0 |
| F1.t_B6 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p6 p17 | 0 | 0 | 0 |
| F1.t_B7 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen notElementary | - | p18 | 0 | 0 | 0 |
| F1.t_B8 | true | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | gen notElementary | - |  | 0 | 0 | 0 |
| F1.t_D1 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - | p16 p18 | 0 | 0 | 0 |
| F1.t_D2 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | - | - |  | 0 | 0 | 0 |
| F1.t_D3 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | - | - | p6 | 0 | 0 | 0 |
| F1.t_D4 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | - | - | p9 | 0 | 0 | 0 |
| F1.t_D5 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - | p18 | 0 | 0 | 0 |
| F1.t_D6 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - | p7 p20 | 0 | 0 | 0 |
| F1.t_D7 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p14 | 0 | 0 | 0 |
| F1.t_D8 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - | p3 | 0 | 0 | 0 |
| F1.t_D9 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - | p6 | 0 | 0 | 0 |
| F1.t_E1 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p17 | 0 | 0 | 0 |
| F1.t_E2 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen notElementary | - | p19 | 0 | 0 | 0 |
| F1.t_E3 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p19 | 0 | 0 | 0 |
| F1.t_E4 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - | p17 | 0 | 0 | 0 |
| F1.t_E5 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - | p16 | 0 | 0 | 0 |
| F1.t_G1 | false | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | - | - |  | 0 | 0 | 0 |
| F1.t_G2 | false | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | - | - |  | 0 | 0 | 0 |
| F1.t_G3 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | - | - |  | 0 | 0 | 0 |
| F2.t_G4 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - | p10 | 0 | 0 | 0 |
| F3.t_G5 | false | false | (hasW=false, descent=false, ledger=1, free=true) | (hasW=false, descent=false, ledger=1, free=true) | gen notElementary | - | p11 p14 | 0 | 0 | 0 |
| F4.t_G6 | false | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | - | - | p17 p20 | 0 | 0 | 0 |
| F5.t_G7 | false | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | - | - | p17 | 0 | 0 | 0 |
| F5.t_G8 | false | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | - | - | p13 p15 | 0 | 0 | 0 |
| F5.t_N1 | true | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | gen integral | - | p6 p9 | 0 | 0 | 0 |
| F5.t_N2 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen notElementary | - | p10 p12 | 0 | 0 | 0 |
| F5.t_N3 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p7 | 0 | 0 | 0 |
| F5.t_N4 | true | false | (hasW=false, descent=false, ledger=2, free=true) | (hasW=false, descent=false, ledger=2, free=true) | gen integral | - | p4 p9 | 0 | 0 | 0 |
| F5.t_N5 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p5 p11 p13 | 0 | 0 | 0 |
| F5.t_N6 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p11 | 0 | 0 | 0 |
| F5.t_N7 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p7 p15 | 0 | 0 | 0 |
| F5.t_N8 | true | false | (hasW=false, descent=false, ledger=3, free=true) | (hasW=false, descent=false, ledger=3, free=true) | gen integral | - | p10 | 0 | 0 | 0 |

R1 checks: 294; inputs changed by ψ: 158; splitSym not equivariant: 0; logRel differs: 0; logIndep differs: 0
non-increasing re-basing positions: []
repeats within an epoch: []


### R1's way out: a canonical relation

`logConstAnn` would put `logRel`'s checked relation `κ₀^{N} = ±Π bᵢ^{mᵢ}` in normal form:
`gcd(N, m) = 1`, `N > 0`.

- **Unique.** Over `FQ` the only roots of unity are `±1`, so dividing by the gcd keeps the
  (squared) relation. The log entries' arguments `bᵢ` are multiplicatively independent modulo `±1`:
  each entry is added only when `logRel` finds nothing, and `logRel_none_sound` (amendment S′) makes
  that a certificate of independence. So the relations of `κ₀` form a rank-≤1 group, and its
  primitive generator with `N > 0` is unique.
- **Whether a relation is found is also decided:** `logRel = none` certifies that none exists
  (`logRel_none_sound`), so `logRel` is complete. Both "whether" and "which" are then functions of
  the `ℚ`-relations, which ψ preserves.
- **The other oracles:**
  - `splitSym` (orders of vanishing) is already equivariant;
  - `back` returns the unique preimage under `ι` or nothing, and ψ fixes `ι`'s image;
  - `logIndep` is used only by `ledgerFreeB` after the run, not by a pass's decisions.

This is the lead's preferred option. Among my three earlier mitigations it is closest to (i),
"checked relations give the same value", made constructive by the normal form. It changes signed
text (`logConstAnn`, part of `bstep`).

### Revised estimate (new lines; F2's deletion not counted)

| part | lines |
|---|---|
| `Builder`: main's `rescaleE`/`ediv`, the genE rule, `loopStep` with epochs, the new `fuelOf` | 80–150 |
| R1: `logConstAnn`'s canonical relation, and its uniqueness from the log arguments' independence (`logRel_none_sound`, by induction over the ledger) | 200–400 |
| **R2: unique coordinates** (the tower's `w`s are `ℚ`-independent in a regular tower; the ledger's exponents by TB-S10), so `spanQS` commutes with ψ | 150–350 |
| `Fuel`/TB-S12a–c with epochs and the positional bound | 200–400 |
| one non-re-basing `bstep` commutes with ψ, given R1 and R2: `constOfK`, `decompLv`/`splitIn`/base, `logConstAnn`, the walk (`visitC_mapK`) | 500–1,000 |
| the cross-pass prefix lemma within an epoch, and "kind-`1` positions strictly increase" | 300–600 |
| per-pass invariants for the genE rule and the canonical relation (`L17`, Walk0's `bstep_W`, Real3, ArgI, SatW, S6Undef, S2b `NoWit*`) | 250–600 |
| S2b: F2 deleted; the free-ledger lemma on the current scope without F2 | 300–700 |
| tests, pins, perturbations (C′'s guards: `integral`; the probes' new restarts) | 150–250 |
| **total** | **2,130–4,450** |

About 750 lines carry over from `tb-inpass-rebase` (the earlier list), so **1,380–3,700 remain**.

### Text for sign-off (the restart alternative)

1. **`bstep`'s genE branch (TB-D5):** the dropped constant `q − shK cv` is placed by `spanQS` over
   the ledger's exponents:
   - integral coordinates → `genE … q m`;
   - fractional on exp entries only → `.rescaleE (fr.map (epos j, den rⱼ)) p b`;
   - otherwise → `genE … 0 m₀`, today's `try2`.
2. **`bstep`'s exp rewrite:** fallback (b) removed. A fractional coordinate on exp entries only
   always gives `.rescaleE`. Fallback (a) is unchanged.
3. **`logConstAnn`:** `logRel`'s checked relation is replaced by its normal form (`gcd = 1`,
   `N > 0`), re-checked.
4. **`loopStep`:** a kind-`0`/`2` restart clears the kind-`1` pairs of `charged` (a new epoch).
   Freshness (TB-S12a) as now, per epoch.
5. **`fuelOf e₀ := (2·nEL e₀ + 1)·(nE e₀ + 1)`**, with `nE` the number of exp subterms. The
   prototype used `nEL` for `nE`.
6. **TB-S12b:** `rn.passes ≤ fuelOf e₀`, with `charged`'s bound per epoch. **TB-S12c:** kinds `0`/`1`
   at exp positions, `2` at log positions, as before.
7. **TB-S8:** "a repeat never happens on in-class inputs" becomes "within an epoch, kind-`1`
   positions strictly increase". This is the claim the prototype tested.
8. **New hypothesis:** `RebaseCtx` (`rebaseCtx_cfFQ`) on the equivariance lemmas, as accepted for
   departure 4.

### The lead's sign-off of the restart alternative (2026-12-09), verbatim

> Restart alternative: text signed off, all eight points (generator rule,
> fallback (b) removed, canonical logRel relation in logConstAnn, epochs
> in loopStep, fuelOf = (2·nEL+1)·(nE+1), TB-S12b/c per epoch, TB-S8's
> strictly-increasing claim, RebaseCtx as a hypothesis). Fix 28 → 29 in
> the ADR.
>
> Start a new branch from main and carry over what applies from
> tb-inpass-rebase (MapRebase etc.). Order: the cross-pass lemma and R2's
> unique-coordinates lemma first; checkpoint when both are proved or at
> 1,500 new lines, whichever first. Trigger at 4,500 new lines including
> the carried-over work. Tests must include: an input that triggers a
> tower rescale or split restart (none of the probes did), and main's
> answers on the 46 probes compared with the new ones (expected changes:
> refusals turning into answers only).

The count "28 nested probes" in the earlier sections is corrected to 29 (the lead's fix).

### The restart alternative: checkpoint (2026-12-09; branch `tb-restart-rebase`)

The checkpoint is at about 1,500 new lines; the cross-pass lemma is not yet fully proved. Diff
against `main` in `Risch/`: 2,308 lines added. About 820 of them are carried over from
`tb-inpass-rebase` (`MapRebase.lean`), so about 1,490 are new. No `sorry`. Axioms of the new results:
`propext`, `Classical.choice`, `Quot.sound`.

**Done:**
- **The signed builder changes** (`Builder.lean`), compiling:
  - the generator rule (`genERebase`);
  - fallback (b) removed;
  - `canonRel` in `logConstAnn`;
  - epochs in `loopStep`;
  - `fuelOf = (2·nEL + 1)·(nE + 1)`.

  The downstream proofs that case-split `bstep` are not yet updated: `Fuel` and later do not build
  on the branch.
- **Carried over:** `MapRebase.lean`, built against `main`, not `Fuel`: ψ's facts, the ledger
  arithmetic, `visitC_mapK`, `walkC_mapK`, `RebaseCtx`, `rebaseCtx_cfFQ`.
- **R2, unique coordinates (`CoordUnique.lean`, proved):**
  - `spanQS_mapF`: `spanQS` commutes with a coefficient map on a family with unique
    `ℚ`-coordinates;
  - `w_QIndep`: a regular tower's `w`s have unique coordinates (by the structure theorem's step
    check);
  - `ledger_QIndep`.
- **The cross-pass lemma's blocks (`CrossPass.lean`, proved):**
  - `constOfK_mapF`;
  - `spanQS_rel` and `ledger_coords_mapRebase`: the ledger's coordinates after the re-basing are the
    old ones times the divisors;
  - `visitC_mapK_back` (the converse of `visitC_mapK`);
  - `apply_mapRebase`: one `apply`, main walk and `K₀` mirror, commutes with the re-basing;
  - `genERebase_mapRebase`: the generator rule keeps not re-basing after a re-basing;
  - `solveZ_mapRebase`: the old solution, scaled.
- **The step lemma at exp positions (`CrossPassStep.lean`, proved): `bstep_exp_mapRebase`.**
  The re-based state with the refined divisors steps to the re-based result: the genE case (both
  tries), the rewrite case, the new entry with the refined divisor (`newE_mapRebase`, mirror
  included), and fallback (a).

**Findings (for the lead):**
1. **Fallback (a) breaks the ledger's unique coordinates.** The step lemma assumes the ledger's
   exponents have unique `ℚ`-coordinates, so that `spanQS` commutes with ψ (R2). An entry created by
   fallback (a) (`e^{½ log 2}`) is a `ℚ`-combination of earlier entries, so later coordinates are
   not unique. Then the strictly increasing claim is not covered by this proof. Options:
   - (i) state TB-S8's claim on runs with no fallback-(a) entry, which holds on S2b's scope by F1's
     `fallbackA_false`, and keep the epoch bound for the rest;
   - (ii) a builder change: `spanQS` over the entries not made by fallback (a) (signed text);
   - (iii) a proof that survives dependence (not known how).
2. **The unique coordinates of new log entries need the support invariant.** A log entry's exponent
   is a fresh symbol, independent of the earlier exponents. Proving that uses `Support.lean`'s
   creation-order argument, which is downstream of the files the step lemma lives in. It is
   provable, but it adds to the invariants.
3. **`back` (witness generators only) depends on the representative `rep`.** On ψ-mapped inputs
   `back` may fail where it succeeded. When both succeed they agree, since `ι` is injective. So the
   claim needs runs without witness generators (S2b's scope has none, `buildFQ_noW`) or a
   canonical-`rep` hypothesis.
4. **Cost of the technique.** Each step's equivariance is shown against `bstep`'s unfolded body,
   field by field: the state as an explicit record, a split per match, small equations proved apart.
   The exp branch took about 470 lines. The log branch (pieces, witness pushes, `logConstAnn` with
   `canonRel`) is larger.

**Projected total (new lines; the 820 carried lines counted separately):**

| part | lines |
|---|---|
| done (new) | ~1,490 |
| the step lemma's log branch (`genL`, the split and pieces, `logRw`/`logConstAnn` with `canonRel` and `splitSym`) | 400–700 |
| the plain branches | 60–120 |
| the pass-level cross-pass lemma and "kind-`1` positions strictly increase within an epoch" | 200–350 |
| the step lemma's hypotheses as pass-1 invariants (unique ledger coordinates, with finding 1; the mirror ledger; the re-based entries being exp entries) | 300–600 |
| existing proofs for the new builder (`L17`, `Fuel`/TB-S12 per epoch, Walk0's `bstep_W`, Real3, ArgI, SatW, S6Undef, S2b `NoWit*`/`FreeLedger`/`FreeExpF1`/`FreeLift`) | 500–1,000 |
| S2b: F2 deleted, the free-ledger lemma without F2 | 300–700 |
| tests (a kind-`0`/`2` restart input; the 46 probes' answers against `main`'s), pins, perturbations | 150–250 |
| **remaining** | **1,910–3,720** |
| **total with the 820 carried lines** | **4,220–6,030** |

The 4,500 trigger (carried lines included) will probably be reached in the existing proofs' updates.

### The lead's decisions at the restart checkpoint (2026-12-09), verbatim

> Decisions: (1) Fallback (a): option (i) — state TB-S8's strictly-
> increasing claim for runs with no fallback-(a) entry (all of S2b's
> scope, by F1); the epoch bound covers termination otherwise. (2) back:
> restrict the claim to runs without witness generators; record in the ADR
> that S2b-W will need a canonical-representative hypothesis, satisfiable
> by route A's repCanon. (3) Continue; trigger raised to ~6,500 lines
> including carried-over work.
>
> Before the log branch: time-box (about an hour) whether a structural
> approach beats field-by-field matching, e.g. one lemma per builder
> primitive saying it commutes with ψ, with the step lemma by composition.
> Use it if it's clearly shorter; otherwise continue as now. Report every
> ~1,500 lines.

**Recorded for S2b-W (decision 2):** the strictly increasing claim is stated for runs without witness
generators. A witness generator's mirror uses `cf.ops.back`, whose success depends on the untrusted
representative `rep`. S2b-W will need a canonical-representative hypothesis (`back` succeeds on every
element of `ι`'s image). Route A's `repCanon` satisfies it.

### The restart alternative: report at about 3,000 new lines (2026-12-09; branch `tb-restart-rebase`)

Written into the ADR without stopping, as the lead asked while offline ("at each ~1,500-line mark,
write the report into the ADR and keep going"). Nothing here changes signed text except as noted
under finding 1, which follows signed point 4.

**Measure.** `git diff --stat origin/main -- Risch Risch.lean`: 3,800 lines added, 169 removed, over
12 files. About 820 of the added lines are carried over (`MapRebase.lean`), so about 2,980 are new.
No `sorry` in the new or changed files (`grep -c sorry`: 0 in each). `#print axioms` on
`bstep_mapRebase`, `bpass_mapRebase_upTo`, `fuelOf_sufficient` and `loopStep_fresh`: `propext`,
`Classical.choice`, `Quot.sound`. `lake build Risch.TB.CrossPassPass` and `lake build Risch.TB.Fuel`
succeed. `L17` and the files after it do not yet build on the branch.

| file | lines added |
|---|---|
| `MapRebase.lean` (carried) | 829 |
| `CrossPass.lean` | 700 |
| `CrossPassStep.lean` (exp step) | 572 |
| `CrossPassLog.lean` (`logConstAnn`, `logRw`) | 548 |
| `CrossPassLogStep.lean` (log and plain steps, `bstep_mapRebase`) | 452 |
| `Fuel.lean` (TB-S12 per epoch; 100 removed) | 264 |
| `CrossPassBase.lean` (pieces, `splitIn`) | 217 |
| `CoordUnique.lean` (R2) | 170 |
| `CrossPassPass.lean` (pass level) | 89 |
| `Builder.lean`, `L17.lean`, `Risch.lean` | 128 |

**The time-box (decision 3).** A structural approach (one lemma per builder primitive commuting with
ψ, the step lemma by composition) is not clearly shorter, so I continued field by field. The
primitives already have their lemmas: `apply_mapRebase`, `genERebase_mapRebase`,
`solveZ_mapRebase`, `logConstAnnF_mapRebase`, `splitIn_map`, `pushF_mapRebase_skip`. What costs the
lines is that `bstep`'s branches interleave the oracles' matches with these primitives inline. A step
lemma by pure composition would need `bstep` rewritten as a composition of named primitives: a
change to a pinned definition (TB-D5), for an uncertain saving. Where a branch is naturally one
primitive (the log branch's `logConstAnn` and its witness pushes), the proof was done per primitive.

**Done since the checkpoint:**
- **The step lemma, every position (`bstep_mapRebase`, proved).** One builder step on the re-based
  state, with the refined divisors, gives the re-based result of the original step, whenever the
  original step continues the pass with no witness generator. Branches:
  - exp: `bstep_exp_mapRebase` (at the checkpoint);
  - log: `bstep_log_mapRebase`, covering the generator, the split with one piece or with skipped
    pushes, and the rewrite (`logRw_mapRebase`: the log constant's annotation through `canonRel`, R1's
    way out);
  - the others: `bstep_plain_mapRebase`, covering `inv`, `zpow` (the zero tests commute) and the rest.

  Two hypotheses are now conditional on the step's outcome, because along a pass they hold only
  where an entry is created:
  - the divisor relation (`ediv` at `p` refined by the new entry's divisor), only when the step
    creates an exp entry;
  - "a new log entry is not re-based", only when the step creates a log entry.
- **The pass level (`CrossPassPass.lean`, proved).**
  - `go_mapRebase`: the step lemma lifted over a list of positions, under any invariant that the
    original steps preserve and that gives the step lemma's hypotheses.
  - `go_cut`: a pass cut at its first non-continuing step.
  - `bpass_mapRebase_upTo`: the next pass runs through the positions before the previous pass's
    stopping position as the re-based image of the previous pass.

  **The invariant is not yet discharged** (next item).
- **`Fuel`/TB-S12 per epoch (proved; `Fuel.lean` builds).**
  - TB-S12b `charged_le` and TB-S12c `reached_charged_kinds`: text and proof unchanged apart from the
    epochs' filter.
  - New measure `reached_passes`: on reached choices,
    `passes ≤ 1 + #(kinds 0, 2)·(nE + 1) + #(kind 1)`.
  - `charged1_le`: the kind-`1` pairs are at distinct exp positions, so there are at most `nE`.
  - So `passes ≤ 1 + 2·nEL·(nE + 1) + nE = (2·nEL + 1)·(nE + 1) = fuelOf`, and TB-S12
    `fuelOf_sufficient` keeps its text.

**Findings (for the lead):**
1. **TB-S12a's formal text changes, as signed point 4 implies.** A kind-`0`/`2` restart now clears
   the kind-`1` pairs, so `rn'.charged = rn.charged ++ new` no longer holds for it.

   Before (stage 2a's restated text, pinned):
   ```
   ∃ new, new ≠ [] ∧ rn'.charged = rn.charged ++ new ∧ rn'.charged.Nodup
   ```
   After (`loopStep_fresh` on the branch):
   ```
   ∃ new, new ≠ [] ∧
     ((rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 = 1) ∨
       (rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)) ∧
     rn'.charged.Nodup
   ```
   The hypotheses are unchanged. The pin (`Test/Adr55Statements.lean`, and the frozen `RESTATED` text
   and its controls in `scripts/test_adr55_statements.py`) must follow. That script is in the trust
   base, so the change goes to the lead with the pins batch, before any merge. The batch also covers
   the Builder definitions this branch changed, which that file pins.
2. **Termination does not need TB-S8's claim.** Freshness within an epoch already bounds the
   re-basings by `nE`. The strictly increasing claim is needed only for completeness: that the
   `"repeat"` refusal never happens on in-class inputs.
3. **`bstep_rescaleE_fresh` is gone.** It and its pass lemmas said that a re-basing never names a
   charged position. On `main` fallback (b) checked `charged` inside `bstep`; the new generator rule
   does not read `charged`. `loopStep_rescaleE` now takes freshness as a hypothesis. `S8.lean` used
   it (TB-S8's "a re-basing never repeats"). It will be re-proved from the strictly increasing claim,
   for runs without fallback-(a) entries and without witness generators (decisions 1, 2).
4. **The invariant for the pass level.** These are the hypotheses still to be shown along pass 1:
   - a regular tower (`L17`'s `rinv`) and zero shifts (`sinv`);
   - unique ledger coordinates (with the support invariant, checkpoint finding 2, and no
     fallback-(a) entry);
   - `RebaseOK` for the ledger and its new entries (the re-based keys are exp entries);
   - the mirror ledger's log positions and length;
   - the divisor relation at the restart position;
   - `splitSym`'s and `relC`'s equivariance for `cfFQ` (R1, through `canonRel`);
   - no witness generators.

**Projection (new lines):**

| part | lines |
|---|---|
| done (new) | ~2,980 |
| the invariant along pass 1 (finding 4) | 300–600 |
| at the restart position: the next pass does not re-base there again (completes "strictly increasing") | 100–200 |
| existing proofs for the new builder (`L17`, Walk0's `bstep_W`, Real3, ArgI, SatW, S6Undef, `S8`, S2b `NoWit*`/`FreeLedger`/`FreeExpF1`/`FreeLift`; `Fuel` done) | 400–850 |
| S2b: F2 deleted, the free-ledger lemma without F2 | 300–700 |
| tests (a kind-`0`/`2` restart input; the 46 probes against `main`), pins (finding 1), perturbations | 150–250 |
| **remaining** | **1,250–2,600** |
| **total with the 820 carried lines** | **5,050–6,400** |

The upper end is close to the 6,500 trigger. I continue with `L17` (its invariants feed the pass-level
invariant), then the invariant itself.

### The restart alternative: stop at TB-S8 (2026-12-09; branch `tb-restart-rebase`)

**Why I stopped.** This is a stop condition the lead set while offline: a decision is needed that
changes signed text. No proof failed. The plan as decided cannot prove TB-S8 as signed.

**The problem.** TB-S8 (`buildFQ_complete`, pinned in `Test/Adr55Statements.lean` and used by
`towerBuilderFQ.complete`) says that the builder builds every `sfIn` input that is defined at a real
point and `ChainTrans`, for every `rep`.
- **On `main`**, a re-basing could never repeat: fallback (b) read `charged` inside `bstep`
  (`bstep_rescaleE_fresh`), so `loopStep`'s `"repeat"` refusal never fired at a re-basing, and TB-S8
  followed (`S8.lean`, `loopStep_no_repeat`).
- **With the signed generator rule (point 1)**, `bstep` does not read `charged`. A re-basing at an
  already-charged position is refused `"repeat"` by `loopStep`. Signed point 7 replaced the
  guarantee with the claim that kind-`1` positions strictly increase within an epoch. TB-S8 now
  depends on that claim for every input in its class.
- **The decisions at the restart checkpoint** state the claim only for runs with no fallback-(a)
  entry (decision 1) and no witness generator (decision 2).
- **TB-S8's class has both.**
  - Witness generators: `buildFQ_noW` needs `expArgHasLog e₀ = false` beyond `sfIn`, and `S8.lean`
    treats in-class passes "with or without a witness generator".
  - Fallback (a): F1's `fallbackA_false` needs S2b's ledger hypothesis (`LedI`, constants from `K₀`),
    which TB-S8's class does not give.

  So the claim as decided does not cover TB-S8's class, and TB-S8 cannot be proved as signed. (Decision
  1's "the epoch bound covers termination otherwise" is right for TB-S12, which is proved, see the
  previous report. TB-S8 is about the `"repeat"` refusal, not termination.)

**Options:**
- **(a) A guard in `bstep` (recommended).** In the genE branch, re-base only at an uncharged
  position:
  ```
  match genERebase cf.σ L b.epos (q - s.shK cv) with
  | some upd => if rn.charged.contains (1, p) then <try1/try2 as now> else .rescaleE upd p b
  | none => <try1/try2>
  ```
  This changes signed point 1's text (one condition). `bstep_rescaleE_fresh` comes back, and TB-S8
  keeps its text and `main`'s proof. TB-S12 is already proved per epoch without the claim. The
  strictly increasing claim stops being needed for any headline. It stays testable: the guard
  firing is observable, and the prototype saw no repeat on 50 inputs. C′ is unaffected (it re-bases
  at fresh positions only).
  - Cost: the remaining work drops by the invariant (300–600) and the work at the restart position
    (100–200).
  - What happens to the cross-pass files (`CrossPass*.lean`, about 2,500 new lines, proved): they
    would then support no headline. Either keep them as a proved property of the builder (the
    claim, under decisions 1–2, once the invariant is done) or drop them from the branch.
- **(b) Keep the signed design; narrow TB-S8** with hypotheses: no witness generator
  (`expArgHasLog e₀ = false`) and constants from `K₀` (F1's condition). This changes a pinned
  statement and `towerBuilderFQ.complete` (TB-D8/TB-S9), and it narrows the class TB-S8 promises.
- **(c) Extend the claim.**
  - To witness-generator runs: a canonical-representative hypothesis (decision 2's note). TB-S8
    quantifies over every `rep`, so this also changes TB-S8's text.
  - To fallback-(a) runs: checkpoint finding 1's option (ii) (a builder change) or (iii) (no known
    proof).

**State of the branch at the stop** (`47743d41`; no `sorry`):
- `lake build` built 5,386 of 5,755 targets and failed at one file, `Risch/TB/S8.lean:108`
  (`Unknown identifier bpass_rescaleE_fresh`), which is TB-S8's re-basing case above. The files that
  import `S8` were not built.
- `L17` and `Fuel` build. The Builder pins and TB-S12a's pinned text are not yet updated (the
  previous report, finding 1).
- `git diff --stat origin/main -- Risch Risch.lean`: about 3,830 lines added, about 2,990 new beyond
  the 820 carried.

### The lead's decision at the TB-S8 stop (2026-12-09), verbatim

> Option (a): signed off. Add the uncharged-position condition to signed
> point 1; TB-S8 keeps its text and main's proof.
>
> Keep the cross-pass files: they support steps 3–4, not TB-S8. Removing
> the two narrowings needs every S2b-scope input to get a free ledger,
> which needs the guard never to fire within S2b's scope, which is the
> strictly-increasing claim for runs without witness generators or
> fallback-(a) entries (decisions 1–2). Confirm this reasoning in the ADR;
> if it's wrong, stop and say why.
>
> Then: the pass invariant behind bpass_mapRebase_upTo, the strictly-
> increasing claim in that scope, and the remaining updates. Bring the
> TB-S12a and Builder pin changes to me together before any merge. Same
> trigger and reporting as before.

### Option (a) needs a second guard, at the exp rewrite (2026-12-09; stop and report)

**Why I stopped.** The option (a) I recommended at the TB-S8 stop was incomplete. As written, it
does not give back `main`'s TB-S8 proof. Making it do so changes signed point 2 as well as point 1.
No code was changed after the sign-off.

**The gap.** `bstep` has two sites that return `.rescaleE`:
1. the genE branch (`genERebase`, signed point 1);
2. the exp rewrite, when `Q`'s coordinates are fractional on exp entries only (signed point 2:
   fallback (b) removed, so this site always re-bases).

`main`'s TB-S8 proof (`S8.lean`, the `rescaleE` case of `loopStep_no_repeat`, line 108) uses
`bpass_rescaleE_fresh`: every `.rescaleE` that `bpass` returns is at an uncharged position.
`main`'s `bstep_rescaleE_fresh` proves that from the guard at site 2,
`!(rn.charged.contains (1, p))`, which is fallback (b). (On `main`, site 1 did not exist.) The
guard in option (a) covers site 1 only. Site 2 stays unguarded under point 2, so a repeat there is
excluded only by the strictly increasing claim, which decisions 1–2 do not state for all of
TB-S8's class. My stop report said that `bstep_rescaleE_fresh` comes back with option (a). That
holds only if both sites are guarded.

**The lead's reasoning on the cross-pass files: confirmed, with both guards.**
- Removing the two narrowings needs a free ledger on every S2b-scope input.
- A fired guard leaves the ledger not free, or takes `try1`/`try2`'s placement, whose answers the
  generator rule replaces. So a free ledger needs neither guard to fire within S2b's scope.
- A guard fires exactly when a kind-`1` request repeats a position already charged in the current
  epoch (`loopStep` clears kind-`1` pairs at an epoch, point 4). So "no guard fires" follows from
  "kind-`1` positions strictly increase within an epoch".
- When no guard fires, the guarded and unguarded builders take the same steps, so the claim can be
  proved on either.
- S2b's scope has no witness generator (`buildFQ_noW`) and no fallback-(a) entry (F1,
  `fallbackA_false`). So the claim needed is exactly decisions 1–2's.

The cross-pass files support that claim, not TB-S8. The reasoning holds for both guards, and it
does not hold for site 1's guard alone together with TB-S8's unchanged proof.

**Options:**
- **(a′) Guard both sites (recommended).** Site 1 as signed now. Site 2 gets `main`'s guard back:
  at a charged position, `newE`, fallback (b) as on `main`. This reverses signed point 2.
  - TB-S8 keeps its text and `main`'s proof, including `bstep_rescaleE_fresh`, whose proof
    script on `main` already handles a guard of this form at any site.
  - The answers stay the same wherever the claim holds, so S2b's scope and C′ are unaffected.
- **(a″) Guard site 1 only, and narrow TB-S8** (option (b) of the earlier stop) for site 2's
  repeats. This changes a pinned statement.
- **(a‴) Guard site 1 only, and prove that site 2 never repeats** on all of TB-S8's class. This
  is the claim beyond decisions 1–2, which is option (c) and has no known proof for fallback-(a)
  runs.

**Effect on the rest:** whichever option is chosen, the work after it is as the lead listed:
- the pass invariant;
- the claim in decisions 1–2's scope;
- the step lemma `bstep_mapRebase` extended to read `charged`. The next pass's `charged` adds
  `(1, p)`, so a guard that fired before `p` fires again, and one that did not fire still does
  not. Estimate: 50–100 lines.
- the remaining updates.

### The lead's decision on the second guard (2026-12-09), verbatim

> (a′) signed off: guard both re-basing sites; site 2 gets main's guard
> back (a new ledger entry at an already-charged position), reversing
> signed point 2. TB-S8 keeps its text and main's proof. Record the
> reversal in the ADR.
>
> Confirm before continuing: with fallback (b) back as a guard, F2 can
> still be deleted, because within S2b's scope neither guard fires (the
> strictly-increasing claim) and freeness comes from the claim rather than
> from F2. If F2 can't be deleted, stop and say why.
>
> Then continue: bstep_mapRebase reading the charged list, the pass
> invariant, the claim in decisions 1–2's scope, the remaining updates.
> TB-S12a and Builder pins to me together before any merge. Same trigger
> and reporting.

### Signed points 1 and 2 as amended (2026-12-09)

- **Point 1 (amended by option (a)):** the genE branch re-bases only at an uncharged position. If
  `(1, p)` is in `rn.charged`, it takes `try1`/`try2` as on `main`.
- **Point 2 (reversed by option (a′)):** fallback (b) is back, as on `main`. At a charged position the
  exp rewrite takes `newE`, a new ledger entry. The ledger is then not free, so `ranGen` claims
  nothing. Signed point 2's "fallback (b) removed" no longer holds.
- Both guards fire only when a kind-`1` position repeats within an epoch. TB-S8 keeps its text and
  `main`'s proof (`bstep_rescaleE_fresh`).

### Can F2 still be deleted? Yes (confirmed 2026-12-09), with one addition: the shift pass

**F2's role on `main`.** `buildFQ_ledgerFree` (signed text, `Test/S2bStatements.lean`) gets the exp
half of `ListInd` from `pass_CInv` and `reached_IntInv` (`FreeRun.lean`), using `FreeQ.lean` and
`FreeE.lean`. Their content is that fallback (b) never fires on the scope.

**Its replacement, from the claim.**
- **Within a pass,** an exp entry is created by `newE` in three cases:
  - (1) `spanQS` gives `none`;
  - (2) fallback (a): a fractional coordinate on a log entry;
  - (3) the site-2 guard: a fractional coordinate on exp entries only, at a charged position.

  F1 (`fallbackA_false`) excludes (2) on S2b's scope. The strictly increasing claim excludes (3):
  no kind-`1` position repeats within an epoch, so the guard never fires. In case (1),
  `spanQS_none_iff` (`L17.lean`) puts `Q` outside the `ℚ`-span of the entries so far. So by
  induction along the pass the exp entries stay independent. This is a step-local argument, like
  the log half's `bstep_go_logfr`.
- **Re-based entries** (`a / ediv`) are rational multiples of independent elements, so they stay
  independent.
- **Site 1** never adds a ledger entry, whether its guard fires or not. So freeness needs only
  "site 2's guard never fires". That follows from the claim.

**The addition: the shift pass.** `buildCT` makes a second walk after the last restart pass when
`b1.ev ≠ []`: `bpass` with `shift := shiftsOf cf b1`, starting from `b1`'s ledger. Its result can be
the certificate (`buildFQ_FrInv`'s second provenance case, used by `buildFQ_ledgerFree`). The
restart-pass claim does not cover this walk, and `main`'s `pass_CInv` does. The replacement needs
one more lemma: on S2b's scope the shift pass adds no exp entry.
- Shifts move log generators' constants only. Under `expArgHasLog = false`, which S2b keeps (debt
  27 does not restore it), no exp argument contains a log. So every exp position's `v`, `k` and
  `Q` are those of `b1`'s pass.
- In `b1`'s pass every such `Q` had integral coordinates on the ledger at that point:
  - an `rwE` position directly;
  - a `newE` position because its own entry is `Q / ediv`;
  - no fallback-(a) position (F1), and no guard firing (the claim).
- Integral coordinates stay integral against the longer ledger (`b1.L`), since the coordinates
  are unique (`ledger_QIndep`). So site 2 takes `rwE` everywhere.

Estimate: 100–250 lines, within the earlier "free-ledger lemma without F2" row (300–700).

So F2 can be deleted: freeness comes from the claim (restart passes) together with the shift-pass
lemma, not from F2's canonical forms. F1 stays: test (a) is still in `bstep`.

### Option (a′): interim report at about 3,800 new lines (2026-12-09; branch `tb-restart-rebase`)

Written into the ADR without stopping (same reporting as before). This report comes before the
1,500-line mark because the projection changed: it now reaches the 6,500 trigger.

**Done since the second-guard decision** (`f7199817`, `3a4061f3`, `8ae90068` on `tb-restart-rebase`; no
`sorry`):
- **The two guards** (option (a′)). The genE guard sits inside `genERebase`'s match discriminant,
  so the tries appear once and the downstream proofs keep their shape. `main`'s
  `bstep_rescaleE_fresh` is back. `S8` builds with `main`'s proof unchanged.
- **`bstep_charged_or` / `bstep_charged_irrel`:** `bstep` reads `charged` only to turn a re-basing
  into another step. **`go_charged_eq`:** a pass is the uncharged pass when no request it reaches
  is at a charged position. **`bstep_mapRebase_ch`:** the step lemma on charged runs when no guard
  fires.
- **`bstep_restart_noRE`** (`CrossPassRestart.lean`): at the restart position, after re-basing by
  the request's own denominators, the step makes no request (both sites). This is the step of the
  claim at the restart position itself.
- **Ledger independence along an uncharged pass on S2b's scope** (`FreeU.lean`,
  `bstep_go_LInd`):
  - a new exp entry is created only outside the span;
  - fallback (a) is excluded by F1 (`expConst_mem`, `frac_not_log`);
  - a new log entry is a fresh symbol.

  F2's general lemmas were moved to `LedgerInd.lean`.
- **Fixed for the new builder:** `L17`, `NoWitStep`, `FreeLedger` (`canonRel`'s Bool check),
  `FreeExpF1`, `FreeQ`. Everything builds except F2's `FreeE` (its fallback-(b) case) and its
  importers `FreeRun` and `CompleteOn`. These wait for F2's replacement.

**The claim's proof on S2b's scope (the structure, partly built).** The invariant on reached runs:
- (i) the pass equals the uncharged pass;
- (ii) every charged position is below the uncharged pass's restart position.

The induction step:
- the cross-pass lemma runs between the two uncharged passes;
- `bstep_restart_noRE` handles the restart position;
- positions after it are uncharged;
- `go_charged_eq` then gives (i) for the next run, and (ii) follows.

**Finding: `splitSym`'s equivariance needs a valuation lemma for FQ's representatives.** The step
lemma's log case assumes `hsplit`: `splitSym` commutes with the re-basing. For `cfFQ`, `splitSym`
reads the exponents of the exp symbols off the untrusted representative: `ordV v n − ordV v d`
of `rep κ`, at the variable `varOf rep σⱼ`. A log constant can legitimately contain an exp symbol
(`log(e²·x)` has `κ = σⱼ`), so `hsplit` is needed in its general form, not only for `κ` in `ι`'s
image. It holds because these exponents are valuations: independent of the representative, scaled
by `d` at the re-based variable, unchanged elsewhere. But no lemma about `ordV`, `varOf` or
`splitSym` exists. The proof needs:
- (1) `varOf rep σⱼ` is the right variable or `none`, under `hrep`;
- (2) for a well-formed `x ≠ 0`, `ordV w x = natTrailingDegree (ψ w (den x))`, with `ψ w` from
  `FF/CanonUnique.lean`; the case of a lower variable inside coefficients needs the
  `x_v`-expansion's uniqueness;
- (3) multiplicativity, by `Polynomial.natTrailingDegree_mul`, so the exponent is the valuation of
  `κ`;
- (4) valuations under `FQ.rebase` (`den_powVar`, `substPow`).

Estimate 400–600 lines. This is part of the earlier row "`splitSym`'s and `relC`'s equivariance for
`cfFQ`", which had no separate estimate. `relC`'s equivariance is easier: it reads only
the log entries' `b`s and `κ0`, which the re-basing maps consistently.

**Projection (lines added against `main`, carried lines included; now 4,578):**

| part | lines |
|---|---|
| the pass relation on S2b's scope (per-state facts by `walk_inv`, ledger and `epos` growth, `RebaseOK` of prefixes, the divisor relation) | 300–500 |
| `hsplit` (the valuation lemma, items 1–4) | 400–600 |
| the run-level claim (the induction above) | 150–250 |
| F2's replacement in `buildFQ_ledgerFree`, the shift-pass lemma, F2 deleted | 250–550 |
| pins (TB-S12a, Builder), tests (a kind-`0`/`2` restart input; the 46 probes against `main`) | 150–250 |
| **projected total** | **5,830–7,130** |

The 6,500 trigger is likely to be reached before F2's replacement is done. I continue in this order:
the valuation lemma first (the riskiest), then the pass relation, the claim, F2's replacement.

### Option (a′): report at about 4,300 new lines (2026-12-09; branch `tb-restart-rebase`)

Written into the ADR without stopping (same reporting as before).

**State: the full build is green** (`lake build`, 5,760 of 5,760 targets). No `sorry` in any changed
file. Axioms (`#print axioms`) are only `propext`, `Classical.choice`, `Quot.sound` for:
`buildFQ_complete` (TB-S8, `main`'s proof unchanged), `buildFQ_ledgerFree`, `fuelOf_sufficient`,
`hsplit_FQ`, `bstep_restart_noRE`, `bstep_go_LInd`, `go_charged_eq`, `bstep_mapRebase_ch`.

**F2 builds again; it is repaired, not deleted.** With option (a′) the builder is `main`'s except
for the genE rule's guarded re-basing request, the epochs, and `canonRel`. F2's proof needed two
small changes:
- `FreeE`'s fallback case reads `isLogAt`.
- `FreeRun`:
  - a genE-site re-basing charges a genE position, where the canonical constant `QStar` is `0`
    (`QStar_zero_of`);
  - a tower restart clears the kind-`1` pairs, so `reached_IntInv` inherits none.

So `buildFQ_ledgerFree` (signed text) holds again by F2, on S2b's current scope.

**The pins for your sign-off (commit `363b618f`; trust base; not to merge before sign-off):**
- `Test/Adr55Statements.lean`:
  - TB-S12a `loopStep_fresh` restated per epoch (signed point 4): a re-basing appends kind-`1`
    pairs, a tower rescale or split clears them and appends its own, and the list stays
    duplicate-free.
  - The Builder copies refreshed: `bstep` (the two guards), `logConstAnn` (`canonRel`), `fuelOf`,
    `loopStep`.
  - New pins `genERebase` and `canonRel`, which decide behaviour.
- `scripts/test_adr55_statements.py`:
  - `RESTATED` carries TB-S12a's new text;
  - two controls re-anchored to the new text;
  - four new mutants: no epoch; the genE guard removed; `genERebase` on a log entry; `canonRel`
    without the gcd.

  Run: "negative control passed (2 positive controls; 80 perturbed copies rejected by Lean; 10
  perturbed texts rejected by the text check; …)".
- `Test/S2bStatements.lean` passes unchanged.

**Tests.**
- `Test/Debt27Restart.lean` (new): `exp(x)·exp(x/2)` takes 2 passes with charged `[(0, 4)]` (a tower
  rescale) and builds. The control `exp(x)·exp(2x)` takes 1 pass with nothing charged. A
  deliberately wrong guard was checked to fail.
- **The 46 probes:** `Test/S2bFreeLedger1`–`5` pass unchanged on the branch (each file evaluates
  the probes' answers against `main`'s expectations; 45–111 s each). So no probe's answer changed.
- **`Test/S2bP.lean`:** only C′'s three guards changed, as the file's docstring requires when debt
  27 is fixed. Rule-14 record below.

**The claim's proof (decisions 1–2's scope): built so far, and what remains.**
- **Built:**
  - `bstep_restart_noRE` (the restart position);
  - `go_charged_eq` and the charged irrelevance lemmas;
  - ledger independence along an uncharged pass (`FreeU`);
  - `hsplit` for `cfFQ`: `OrdVal` (`ordV` is the `x_v`-adic valuation, scaled correctly by the
    re-basing) and `SplitFQ` (`varOf` right or `none`; the exponents read off any representative
    are the valuations).
- **Remaining:**
  - (1) `hrel` (`relC`'s equivariance) for `cfFQ`. `relC` falls back to `logRel`'s raw output when
    `canonRel`'s normal form fails the check, and that output depends on `rep`. The proof needs:
    the normal form always passes (from `x^g = y^g` for squares in `FQ`, where the only roots of
    unity are `±1`); and uniqueness of the relation up to scale (the log entries are
    independent). Estimate 200–300.
  - (2) The pass relation on S2b's scope (per-state facts by `walk_inv`, ledger and `epos` growth,
    `RebaseOK` of prefixes, the divisor relation), 300–500.
  - (3) The run-level induction, 150–250.
  - (4) For F2's deletion, the shift pass.

    The final certificate can come from the second walk (`shiftsOf`), which starts from the full
    ledger. The restart-pass claim does not cover it. F2's canonical forms do, because they are
    pass-independent. My earlier estimate for this, 100–250 lines, assumed a direct argument. It
    needs a simulation between the last restart pass and the shift pass, so 300–600.

**Projection.** Lines added against `main` (merge base `f35c207a`) in `Risch/`: 5,120. Tests and
pins add about 100. Items (1)–(4): 950–1,650, so 6,070–6,770 against the 6,500 trigger.

**A decision for the lead** (not a stop): the branch is now green and complete for its headlines.
- debt 27 is fixed on S2b's scope: C′ is answered, see the rule-14 record below;
- TB-S8 and TB-S12 hold;
- F2 holds `buildFQ_ledgerFree`.

The claim and F2's deletion matter only for steps 3–4, removing the two exp narrowings. Options:
- (A) **Land now** (after the pin sign-off, the merge with `main` (118 commits ahead), and the
  gate). The claim continues in steps 3–4, with the pieces built so far.
- (B) **Continue to F2's deletion before landing**, as planned. The trigger is likely to be reached
  first.

I continue with (1) until you decide.

**Rule-14 record (changed test expectations, `Test/S2bP.lean`, C′ =
`exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)`):**

| guard | old (`main`) | new (this branch) | why |
|---|---|---|---|
| `cert eC` | `some (false, false, 4, false)` (4 entries, not free) | `some (false, false, 3, true)` (3 entries, free) | the generator rule re-bases at a fresh position instead of the `newE` fallback (signed points 1–2, option (a′)) |
| `run eC` | `"refused notFree"` | `"gen"` | the free ledger allows the generic answer |
| `run eC (ptFuel 64)` | `"refused notFree"` | `"gen"` | as above |

This turns a refusal into an answer. It is not an `integral` ↔ `notElementary` flip. The controls
`eC1`–`eC3` are unchanged (free 3-entry ledgers).

**Rule-14 record, second file (added 2026-12-09 after the gate of merge `cfc67061` FAILED on it):**
`Test/S2bRunE.lean` pins C′ too (same expression, through `runE`); updating `S2bP` I missed it.

| guard | old (`main`) | new (this branch) | why |
|---|---|---|---|
| `runEKind eC` | `"refused notFree"` | `"gen integral"` | as for `run eC` above: the free ledger allows the generic answer (C′ is `exp(2x + c)`, `c` x-free) |

`#guard !inScope eC` is unchanged: C′ stays outside `S2bInR` until steps 3–4 drop the narrowings.
Again a refusal turned answer, not an `integral` ↔ `notElementary` flip. A sweep of `Test/` for
other copies of C′ (by name: `eC`, `C′`, `C'`; by expression: `exp(x+e)`, `exp(e²/2)`, `exp(2e)`
and their `FQ 1` analogues) found `S2bP` (updated above), `S2bNarrowGuards` (scope predicates
only: `expArgHasXFreeExp eC == true`, unchanged) and `S2bFreeLedger5`'s G7/G8 (the `c`-analogues,
in scope, guards unchanged and passing); none pins C′'s answer.

**Addendum (2026-12-09, about 4,700 new lines; `5,529` added in `Risch/`):**
- `hrel` is proved for `cfFQ` (`RelFQ.lean`, `RelFQS.lean`): `FQ`'s roots of unity are `±1`;
  `canonRel`'s normal form of a checked relation passes the check; two checked relations have the
  same normal form; `relC_map`, `hrel_FQ`. Both representative-sensitive hypotheses of the step
  lemma (`hsplit`, `hrel`) now hold for `cfFQ`.
- The pass relation needs two invariants that do not exist yet: the mirror ledger's log positions
  and length, and `epos` strictly increasing (for the divisor relation at new entries). Each is
  80–150 lines; the pass relation stays at 300–500.
- **For the A/B decision:** the pass relation proved now would rest on S2b's current pass invariants
  (`FrInv`, which assume the narrowings). So under (A), steps 3–4 would re-prove it on the widened
  scope. The pieces proved so far are scope-independent:
  - the restart position;
  - the charged irrelevance lemmas;
  - `hsplit_FQ` and `hrel_FQ`;
  - the valuation and roots-of-unity lemmas;
  - `bstep_mapRebase(_ch)`.

### The lead's decision on landing (2026-12-09), verbatim

> (A): land now. Pins in 363b618f signed off (TB-S12a per epoch,
> refreshed bstep/logConstAnn/fuelOf/loopStep, new genERebase and
> canonRel pins, four mutants). Merge main into the branch, gate, merge.
>
> Record in the ADR that debt 27 is not yet closed: the strictly-
> increasing claim's pass relation and run induction, and F2's deletion
> (including the shift pass's simulation proof, re-estimated at 300–600
> lines), move into steps 3–4 and are written against the widened scope.
> Then stop and report; steps 3–4 get their own budget from me.

### Known debt 27: not yet closed (recorded 2026-12-09)

What lands with the restart alternative (option (a′)):
- the builder changes;
- TB-S8 (`main`'s proof) and TB-S12 per epoch;
- F2 repaired: `buildFQ_ledgerFree` on S2b's current scope;
- C′ answered;
- the signed-off pins (`363b618f`).

**Moved into steps 3–4, to be written against the widened scope (without the two exp narrowings),
with their own budget:**
- the strictly increasing claim's **pass relation**, including the mirror-ledger and `epos`
  invariants;
- the claim's **run induction**;
- **F2's deletion**, including the shift pass's simulation proof, re-estimated at 300–600 lines.

**Already proved and scope-independent** (they land now and carry over):
- `bstep_restart_noRE`;
- `bstep_charged_or` / `bstep_charged_irrel`;
- `go_charged_eq`;
- `bstep_mapRebase` / `bstep_mapRebase_ch`;
- `hsplit_FQ` (`OrdVal`, `SplitFQ`);
- `hrel_FQ` (`RelFQ`, `RelFQS`);
- `bstep_go_LInd` (`FreeU`, on S2b's current scope).

### Known debt 27, steps 3–4: the changed statement texts (draft for sign-off, 2026-12-09)

The lead (2026-12-09):

> After the gate passes: steps 3–4. First draft the changed statement texts (C-D14 S2bInR without
> the two exp narrowings, buildFQ_ledgerFree without hn1/hn2, and their pins and perturbations) and
> stop for sign-off. Then proofs, riskiest first: the shift pass's simulation proof, then the
> claim's pass relation and run induction on the widened scope, then F2's deletion. Checkpoint at
> 1,500 new lines, trigger at 3,000. If the gate fails, stop and report as you said.

The gate passed on the second run (merge `6d3dd0cb`, record `820369d1`). The first run FAILED on
`Test/S2bRunE.lean:88` (see the second rule-14 table above). Steps 3–4 are on branch
`tb-debt27-s34`, at `main`. Nothing below is applied yet: no file in `Risch/`, `Test/` or
`scripts/` has changed.

**1. C-D14 `S2bInR` (v4), in `Risch/S2b/IntegrateE.lean`.** Old body:

```lean
def S2bInR (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ expArgHasLog e₀ = false ∧ expArgHasXFreeExp e₀ = false ∧ xFreeExpArgHasExp e₀ = false
```

New body:

```lean
/-- **C-D14 (v4, known debt 27 closed: the two exp narrowings of S2b-P removed, the lead
2026-12-09). The headline's scope** (input-only, R1): `S2bIn`, and no exp's argument mentions a
log. Exps may occur inside exps' arguments as far as `sfIn` allows: an x-free exp anywhere in an
x-free exp's argument (`exp(e^e)`, `exp(e²/2)`), and inside an x-dependent exp's argument only in
an x-free summand (`exp(x + e)`; `exp(x·e)` is outside `sfIn`). -/
def S2bInR (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ expArgHasLog e₀ = false
```

`expArgHasXFreeExp` and `xFreeExpArgHasExp` stay defined, with their pins and sanity guards
(`Test/S2bNarrowGuards.lean`), but no signed statement uses them. **Recommendation:** keep them
until F2's deletion lands, then delete them in one trust-base change, together with their pins,
their two mutants and `S2bNarrowGuards`. Deleting them now would also change the tests' `inScope`
helpers twice.

The headline C-S2, `integrateE_completeOn … : ExpCompleteOn S2bInR (runE …)`, keeps its text. Its
meaning widens with `S2bInR`.

**2. `buildFQ_ledgerFree`, in `Risch/S2b/FreeRun.lean`.** The new text drops `hn1` and `hn2`:

```lean
/-- **The free-ledger lemma** (S2b-P2; widened at known debt 27's steps 3–4). On the headline's
scope (`sfIn`, no log in an exp's argument), for a lawful representative and real parameters in
class, every certificate the builder returns has a free ledger, with nonzero log entries. -/
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0
```

The conclusion and the other hypotheses are unchanged. `buildFQ_noW` already has only `hsfin` and
`hnl`, so it is unchanged.

**3. Pins** (`Test/S2bStatements.lean`, generated by `scripts/gen_s2b_statements.py`):
- `D_S2bInR_C`: the body is copied from the repository as before, so it becomes
  `S2bIn e₀ ∧ expArgHasLog e₀ = false`. The `rfl` check is unchanged.
- `T_buildFQ_ledgerFree`: the signed text above, with `#same_type` and `#same_binders` as before.
- The generator's stage comments change from "(narrowed)" to "(v4, widened)". No other pin
  changes. `D_expArgHasXFreeExp_C` and `D_xFreeExpArgHasExp_C` stay until their deletion.

**4. Perturbations** (`scripts/test_s2b_statements.py`). Each mutant must be rejected.

| change | mutant | expected rejection |
|---|---|---|
| removed | `S2bInR without the narrowing (known debt 27)` | — (the narrowing is gone) |
| removed | `S2bInR without the second narrowing (S2b-P2)` | — |
| removed | `buildFQ_ledgerFree without the second narrowing` | — |
| new | `S2bInR narrowed again` (`∧ expArgHasXFreeExp e₀ = false` re-added) | `rfl` fails |
| new | `S2bInR narrowed again (second)` (`∧ xFreeExpArgHasExp e₀ = false` re-added) | `rfl` fails |
| new | `S2bInR without the no-log condition` (`S2bIn e₀` alone) | `rfl` fails |
| new | `buildFQ_ledgerFree with the first narrowing back` (`(hn1 : expArgHasXFreeExp e₀ = false)` re-added) | `#same_type` fails |
| new | `buildFQ_ledgerFree with the second narrowing back` (`hn2` re-added) | `#same_type` fails |
| new | `buildFQ_ledgerFree without the no-log hypothesis` (`hnl` removed) | proof no longer applies |
| kept | `buildFQ_ledgerFree for any representative`, `… without the nonzero log entries`, `C-S2 on S2bIn`, `C-S2 for any representative`, the two predicate-body mutants | as before |

The "narrowed again" mutants are the forgeries for this change. They match the signed text except
for one conjunct or hypothesis, and they would keep the debt hidden while every proof still goes
through.

**5. Measurement on the widened scope** (pre-sign-off checklist items 2 and 9). These are runs of
`main`'s builder at `820369d1`. Outputs are in `~/scratch/debt27/wide/out/`, the generator is
`gen.py` and the runner `run.sh`. Each probe ran in its own process, `lake env lean`, through
`heavy_run.sh --light`, with a 600 s limit. All 51 runs gave rc 0. The runs took 1,998 s in total;
the longest was 290 s (`t_A8`). Each probe records:
- its classification (`sfIn`, `expArgHasLog`, `expArgHasXFreeExp`, `xFreeExpArgHasExp`);
- the certificate (`hasW`, descent, ledger length, `ledgerFreeB`);
- for `FQ 0` inputs, `runE`'s answer.

- **The 29 probes excluded only by the second narrowing** (`S2bFreeLedger1–5`: A6–A8, B1–B8, D1,
  D5–D7, E1–E5, G3, N1–N8):
  - All are now in scope.
  - All have no witness generator, no descent, and a free ledger of length 2–3.
  - The 22 `FQ 0` probes answer 15 `gen integral` and 7 `gen notElementary`. Not compared with
    `main` (main's answers were not run before).
- **22 new probes (W01–W22), aimed at the first narrowing**, including two degenerate products that
  equal 1: W17 = `exp(x·e)·exp(−x·e)` and W18 = `exp(x·e^{1/2}·e^{1/2})·exp(−x·e)`, which needs
  the relation `(e^{1/2})² = e`.
  - 13 are outside `sfIn`: `exp(x·c)` with a symbol `c` (W01–03, W06, W07, W10, W13, W15–20).
    These stay out of scope. Each still gets a free 1–2-entry ledger and an answer.
  - 9 are in the widened scope:
    - W04 `exp(x+e)·exp(x)`, W05 `exp(x+e)·exp(e)`, W08 `log(x·e)·exp(x+e)`,
      W09 `exp(e^e)·exp(e)·exp(x)`, W12 `exp(x+e)·exp(x+e²)·exp(e)·exp(e²)` and
      W14 `exp(x+e^e)·exp(e^e)`: free, no descent, `gen`;
    - W11 `exp(2x+e)·exp(x+e/2)`: descent, `abs integral`;
    - W21 `exp(x²+e)`: descent, `abs notElementary`;
    - W22, an `FQ 1` probe with `exp(x+c)·exp(x+e^c)·exp(e^c)`: free, certificate only.
  - Every answer checked by hand is right: W08 `= e^e(log x + 1)eˣ` has the `Ei` term, so it is
    `notElementary`; W21 is `e^e·∫exp(x²)`, so it is `notElementary`; the others are exponentials
    of linear arguments, so they are `integral`.
- **Result:** of the 51 inputs, none in the widened scope has a non-free ledger or a witness
  generator. This is no counterexample to the widened claim. It is not a proof.

**6. Test changes these texts imply** (rule 14: no answer changes, only scope classifications).
These are applied with the proofs, not now.
- The tests' `inScope` helpers (`S2bRunE`, `S2bP`, `S2bFreeLedger1–5`) drop the two narrowings.
- `S2bRunE`: `#guard !inScope eC` becomes `#guard inScope eC`, and the section moves to "in
  scope". `!inScope (ex (.add X e0))` becomes `inScope`.
- `S2bFreeLedger1–5`: the 29 `inScope … == false` guards become `== true`, and the certificates
  recorded in their comments become guards. All 29 recorded values match the measurement above.
- Three probes ran past 200 s under the light quota: `t_A8` 290 s, `t_B3` 240 s and `t_E2` 200 s.
  They would put `S2bFreeLedger1` over `run_tests.py`'s 300 s default.
  **Recommendation:** move the new guards into new files, each measured at under 120 s. If one of
  the three probes is still over that limit alone, keep its value as a comment, as now, and say so
  in the file.
- Add W04, W05, W08, W09, W11, W12, W14, W21 and W22 as guards: in scope, with their certificates
  and answers.
- Add W17 and W18 as degenerate controls: outside `sfIn`, with their certificates.

**Stop for sign-off:** items 1–4. Items 5–6 are for information. The proofs then go riskiest first:
1. the shift pass's simulation;
2. the pass relation and the run induction on the widened scope;
3. F2's deletion.

The checkpoint is at 1,500 new lines and the trigger at 3,000.

### Steps 3–4 statement changes: signed off (the lead, 2026-12-09)

> Steps 3–4 statement changes signed off: (1) S2bInR v4 = S2bIn ∧
> expArgHasLog = false; keep the narrowing predicates, pins and
> S2bNarrowGuards until F2's deletion, then remove them in one trust-base
> change. (2) buildFQ_ledgerFree without hn1/hn2. (3) The two pin
> updates. (4) The perturbation set as proposed. Tests in new files, each
> under 120 s; probes still too slow stay as comments. Go ahead with the
> proofs, riskiest first; checkpoint at 1,500 new lines, trigger at 3,000,
> report at the checkpoint without waiting.

### Steps 3–4: two findings before the proofs (2026-12-09)

**Finding 1: F1 must be re-proved on the widened scope (not in the earlier estimates).** F1
(`fallbackA_false`: no exp constant has a fractional coefficient on a log entry) and the ledger
invariant `LedI` are proved through the image invariant `IInv` (`FreeExpF1.lean`). `IInv` tracks only
the positions with no exp or log below (`noEL`), and requires every exp argument to be `noEL`
(`hexp`, from the two narrowings). On the widened scope an exp argument can contain an `x`-free exp
(`exp(x + e)`, `exp(e^e)`). Such an exp's value is a monomial in exp entries' symbols, which are not
in `ι`'s image. So `IInv` (values in `ι`'s image) is false there.

The fix keeps F1's argument and changes its field:
- replace "`ι`'s image" by the subfield `FA` of `FQ (k + J)` that avoids the variables of the log
  entries of the pass's final ledger. Exp entries' symbols are in `FA`; log entries' symbols are not;
- replace `noEL` positions by positions with no log and no `x`-dependent exp below (`noLX`). On
  `sfIn`, with no log in an exp's argument, every exp argument is `noLX`;
- an `x`-free exp's value, `Π σᵢ^{mᵢ}`, is in `FA`, because its coordinates on log entries are `0`.
  That is F1 itself at an earlier position, so it is an induction along the pass.

F1's coefficient argument (`coeff_zero_of_notMem`) is unchanged. Estimate 300–500 lines.
`bstep_go_LInd` (`FreeU.lean`, ledger independence along an uncharged pass) and `FrInv` take the new
invariant in place of `hexp`.

**Finding 2: the shift pass's simulation is harder than estimated; a one-line builder change avoids
it (for the lead).** The planned simulation said that on S2b's scope the shift pass (`buildCT`'s
second walk, from `b1`'s full ledger) repeats `b1`'s pass at every exp position. That is false as
stated.
- At a genE position, `try1` (`solveZ` against the ledger) can succeed in the shift pass where it
  failed in `b1`'s pass, because the shift pass starts from the full ledger.
- Example: `exp(x + e)·exp(e^e)` with a log constant elsewhere. In `b1`'s pass, `exp(x+e)`'s constant
  `σ_e` is not yet in the ledger (`exp(e^e)`'s entry comes later), so `try2` places `0`. In the shift
  pass the entry exists, so `try1` places `σ_e`.
- Then the generator's argument and `θ` differ. The towers differ, and so do the later exp
  constants, by integer combinations of the ledger.

A simulation can still be proved: the two passes' `w`s agree, and the exp constants differ by
`ℤ`-combinations of the ledger. But the relation covers every position (log and `x`-dependent exp
values differ by constant factors), like the re-basing simulation (about 1,500 lines). Estimate
600–1,200 lines, against the earlier 300–600.

**Option (S) (recommended): run the shift pass uncharged.** In `buildCT`, pass 2's choices become
`{ rn with shift := shiftsOf cf b1, charged := [] }`.
- The guards read only `charged`, so in the shift pass neither guard fires. A fractional request
  there returns `.rescaleE`. That is not `.go`, so `buildCT` falls back to `pick [c1, c1']`, as it
  does today for any pass-2 failure.
- So pass 2's certificate, when chosen, comes from an uncharged pass. Its ledger is free by the same
  per-step argument as pass 1's (spanQS-`none` entries, F1), with no simulation.
- Behaviour changes only where the shift pass would have reached a guard. A site-2 guard gives a
  non-free ledger, which `ranGen` refuses anyway. A site-1 guard gives `try1`/`try2`'s placement; now
  the certificate falls back to `c1`. By the probes, neither happens on S2b's scope. I will re-run
  the 51 probes and the `S2bFreeLedger` guards with the change to check that.
- It changes `buildCT`, a definition pinned in `Test/Adr55Statements.lean` (TB-D5, with
  `towerBuilderFQ`). TB-S8 is unaffected: a failing pass 2 already falls back to `c1` in its proof.

**Order meanwhile.** Finding 1 and the claim (the pass relation and the run induction) are needed
under either option. I do them first, and I don't touch `buildCT` until the lead decides.

### Steps 3–4: checkpoint at about 1,500 new lines (2026-12-09; branch `tb-debt27-s34`)

Written without stopping, as the lead asked. `git diff --shortstat origin/main -- Risch`: 1,486 lines
added, 34 removed (moved). No `sorry` (`grep -c sorry`: 0 in `FreeF.lean` and in `Claim.lean`). No
signed text is changed yet. The statement changes (signed off) wait for the proofs.

**Done:**
- **F1 on the widened scope (finding 1), `FreeF.lean`, about 870 lines.**
  - `IInvX`: the image invariant over `noLX` positions, with `FA`, the subfield avoiding the final
    ledger's log variables.
  - `LedIF`: exp constants in `FA`.
  - `logCoeff_zeroF` and `frac_not_logF`: F1's coefficient argument over `FA`.
  - `sigma_notin_spanF`: a new log symbol is outside the span.
  - Step lemmas `bstep_go_IInvF`, `bstep_go_LedIF` and `bstep_go_LIndF`. The last says that ledger
    independence holds along an uncharged pass on the widened scope. It replaces `bstep_go_LInd`,
    which needed `hexp`.
  - An `x`-free exp's value is `Π σᵢ^{mᵢ}` over exp entries (`rw_val_memF`, `newE_val_memF`).
  - At an `x`-free exp the tower coordinates are `0` (`xfree_r_zero`).
- **The claim's pass level, `Claim.lean`, about 600 lines.**
  - `go_mapRebase_path`: the cross-pass lemma along the pass's own path.
  - Ledger and `epos` growth per step, and the `epos` invariant (strictly increasing).
  - The mirror-ledger invariant `MirI`.
  - `rebaseOK_gen`, `lookD_merge_new` (the divisor relation at a new exp entry),
    `qindep_of_listInd` and `exOf_mem`.
  - `exp_args_noLX`: on `S2bInR` v4 every exp argument is `noLX`.
  - `pass_facts`: every state of an uncharged restart pass on the widened scope keeps all of the
    above.

**Remaining, in order:**
1. **The step lemma's hypotheses at a path state.**
   - The pieces: `bstep_mapRebase`'s hypotheses from `pass_facts`, the stop's re-basing data, and
     `hsplit_FQ`/`hrel_FQ`.
   - Estimate 150–250.
2. **The run induction (the claim).**
   - The statement: on reached choices, the uncharged pass requests a re-basing only after every
     charged position.
   - Then by `go_charged_eq` every pass is its uncharged pass, so the final pass 1 has a free
     ledger.
   - Estimate 200–300.
3. **The shift pass:**
   - under option (S), 80–150, including the one-line change and its tests;
   - without it, the simulation, 600–1,200 (finding 2).
4. **Assembly and F2's deletion:**
   - `buildFQ_ledgerFree` without `hn1`/`hn2`;
   - `CompleteOn`;
   - `S2bInR` v4, with its pins and perturbations;
   - `FreeQ` and `FreeE` deleted, with `FreeRun`'s F2 part.
   - Estimate 150–250 new lines, and about −1,500 deleted.
5. **Tests** in new files, each under 120 s. Estimate 100–200.

**Projection:**
- With option (S): 1,486 plus 680–1,150, so 2,170–2,640. That is under the 3,000 trigger.
- Without it: 2,690–3,690. That likely reaches the trigger in step 3.

**For the lead: option (S)** (finding 2, above) is the open decision. Steps 1, 2, 4 and 5 don't
depend on it. I continue with them, and I will stop before step 3 if no decision has arrived by
then.

### Steps 3–4: the claim is proved; stopped before the shift pass (2026-12-09; `ce7ca852`)

`git diff --shortstat <merge-base> HEAD -- Risch Risch.lean`: 1,830 added, 34 removed (moved). No
`sorry`. `#print axioms` on `reached_claim`, `reached_final` and `bstep_go_LIndF`: `propext`,
`Classical.choice`, `Quot.sound`.

**Done since the checkpoint** (items 1–2 of the checkpoint's list):
- `path_step`: the hypotheses of the cross-pass step lemma `bstep_mapRebase_ch` hold at every state
  of an uncharged restart pass before its re-basing stop. They come from:
  - `pass_facts`;
  - the stop's data (`bstep_restart_noRE`);
  - `hsplit_FQ` and `hrel_FQ`;
  - the divisor relation from `epos`.
- **`reached_claim` (the strictly increasing claim, decisions 1–2, on the widened scope).** On every
  choice the run reaches, the uncharged pass asks for a re-basing only at a position after every
  charged one. The induction step:
  - before the new restart position, the next pass is the re-based image of the previous one
    (`go_mapRebase_path`);
  - at that position it does not re-base again (`bstep_restart_noRE`).
- **`reached_final`.** On reached choices, a finished pass 1 is its uncharged pass
  (`go_charged_eq`), so its ledger keeps `pass_facts`'s invariants. Its exponents are independent
  and its log entries free, so pass 1's certificates (`c1`, `c1'`) have free ledgers on the widened
  scope.

**Stopped before item 3, the shift pass, as announced.** Option (S) (finding 2) is still undecided.
`buildFQ_ledgerFree` without `hn1`/`hn2` also needs pass 2's certificate `c2`. That is either
option (S), estimated at 80–150 lines, or the simulation, estimated at 600–1,200 lines. Projection:
- with (S), about 2,300–2,600 lines in total;
- without it, about 2,800–3,500, which likely reaches the 3,000 trigger.

### Option (S): signed off (the lead, 2026-12-09), verbatim

> Option (S) signed off: the shift pass in buildCT runs with charged :=
> []; a re-basing request ends the walk and buildCT falls back to pass
> 1's certificate. Update buildCT's pin in Adr55Statements with a mutant
> (charged restored to the pass-1 list). Re-run the 51 probes and the
> S2bFreeLedger tests and confirm no answer changes on S2b's scope;
> record any change outside it under rule 14. Then the assembly, F2's
> deletion and the tests, same trigger.

### Steps 3–4 done: option (S), the assembly, F2's deletion, the tests (2026-12-09; branch `tb-debt27-s34`)

`git diff --shortstat <merge-base> HEAD -- Risch Risch.lean`: 14 files changed, 1965 insertions(+), 1998 deletions(-). F2's
deletion accounts for most of the removed lines. No `sorry`. `lake build`: success (5,813 jobs).
`scripts/ci_local/preflight.sh`: passed.

**Option (S)** (`f7ee04f3`): `buildCT`'s pass 2 is `bpass cf { rn with shift := shiftsOf cf b1, charged := [] } …`.
- The pin in `Test/Adr55Statements.lean` is updated.
- A new mutant restores the pass-1 charges ("TB-D5 buildCT with pass 2 charged (option (S) undone)").
- `scripts/test_adr55_statements.py`: 81 perturbed copies rejected (80 before), 10 perturbed texts
  rejected, rc 0.

**Re-run of the probes with (S)**, 68 inputs, one process each, through `heavy_run.sh --light`:
- The 51 probes of the widened-scope measurement give the same certificate and the same `runE`
  answer as before (S).
  - The probe files' classification line no longer compiles, because the two predicates were
    removed while the run was in progress. That line is not part of the comparison.
- `Test/S2bFreeLedger1–5` pass (rc 0, 48–123 s).
- **No answer changed, on S2b's scope or outside it** (the `sfIn`-outside `W` probes included).
  So there is nothing to record under rule 14 for (S).

**The assembly** (`d2cbf6c9`):
- **`buildFQ_ledgerFree` without `hn1`/`hn2` (signed text: `SignedD27.lean`).** It is proved from:
  - `reached_final` (pass 1, through the claim);
  - `pass_free` (pass 2, uncharged under (S), from pass 1's ledger).
- **`S2bInR` v4** `= S2bIn ∧ expArgHasLog = false`. `CompleteOn` (C-S2) follows without the
  narrowings.
- **F2 deleted:**
  - `FreeQ.lean` and `FreeE.lean`;
  - `FreeRun`'s F2 part (now the new proof);
  - `buildFQ_FrInv`, `bstep_go_LInd` and `exp_args_noEL`.
- **The two narrowing predicates removed in one trust-base change**, as signed:
  - `expArgHasXFreeExp` and `xFreeExpArgHasExp`;
  - their pins (`D_expArgHasXFreeExp_C`, `D_xFreeExpArgHasExp_C`);
  - their two mutants;
  - `Test/S2bNarrowGuards.lean`.
- **Pins** regenerated by `scripts/gen_s2b_statements.py` (`D_S2bInR_C` and
  `T_buildFQ_ledgerFree`).
- **Perturbations** (`scripts/test_s2b_statements.py`): as signed, with one adaptation. The
  predicates no longer exist, so the "narrowed again" forgeries state the narrowing inline ("no
  exp inside an exp argument") in `S2bInR` and as a `buildFQ_ledgerFree` hypothesis. Result:
  151 negative controls rejected, 2 positive controls, rc 0.

**Changed test expectations (rule 14): scope classifications only; no answer changed.**

| file | guard | old | new |
|---|---|---|---|
| `Test/S2bRunE.lean` | `inScope eC` (C′) | `false` | `true` |
| `Test/S2bRunE.lean` | `inScope (exp(x + e))` | `false` | `true` |
| `Test/S2bFreeLedger1–5` | `inScope t_*` for the 29 nested probes | `false` | `true` |
| `Test/S2bP.lean` | the two predicates' sanity guards | (predicates' values) | replaced by `inScope` guards for v4: C′ and its controls, `exp(e^e)`, `exp(e²/2)`, `exp(x+e)` in; a log in an exp's argument, `exp(x+eˣ)`, `exp(x·e)` out |

**New tests:**
- `Test/S2bWide1–5`. Each file was measured at 22–100 s under the light quota.
- They contain:
  - the certificates and answers of 24 formerly excluded nested probes (the commit message's "26"
    is wrong);
  - the 9 in-scope `W` probes;
  - the degenerate controls `W17`/`W18` (outside `sfIn`).
- **Slow probes kept as comments in `S2bFreeLedger1`:** `t_A8` (300 s), `t_B3` (235 s),
  `t_E2` (199 s), `t_B4` (111–180 s) and `t_B2` (100–115 s).
- **Negative control:** a copy with one certificate changed (`t_B6`'s ledger length 3 → 4) fails at
  that guard.

**Known debt 27 is closed on the branch:** C-S2 holds on `S2bInR` v4, the scope without the
two exp narrowings. Not yet merged.

### FQ performance: scoping (2026-12-10; no code on any branch, scratch only)

The lead's request (2026-12-09), verbatim:

> Scope the FQ performance item (no code). Profile the four slow inputs from the timeout trace
> and the five probes kept as comments (t_A8, t_B3, t_E2, t_B4, t_B2); say where the time goes
> (the per-operation SP.gcd?), what fixes are possible (e.g. lazy normalization, gcd-free
> representations, caching), which are untrusted-only versus which change signed definitions,
> and rough sizes. Write it up in an ADR section and stop.

**Summary.**
- **Most of the time is not `SP.gcd`.** It is `RatFn.normalizeR` over the tower's
  `Frac` levels. That is its univariate division `divR`, and in particular
  `divR`'s scaling by `lc(g)⁻¹` when `g` is already monic. Each scaling is a multiplication by 1,
  which at the level below is a full `normalizeR`, and so on down to `FQ`'s Henrici products. So
  the waste compounds with the tower's depth (3–5 nested `normalizeR`s in a typical sample).
  `SP.gcd` is 9–27% of samples (about 19% on average).
- **The fix is untrusted-only: a `@[csimp]` fast path for `normalizeR`.** Results are identical:
  a `Frac` value has exactly one reduced representative, so a faster normalization cannot change
  any answer.
  - A 19-line scratch prototype makes the five probes 10–17× faster and three of the four slow
    inputs finish (results below).
  - Size, with the proof: about 80–150 lines.
- **The probes' 100–300 s are mostly the interpreter.** Compiled, the same probes take 3–8 s
  before the fix and 0.3–0.7 s after it.

#### Method

- **Tree.** `git archive d6000213` (main after debt 27) into `~/scratch/fqperf/bench`.
- **Driver.** One new executable, `p27` (`Scripts/P27.lean`, scratch only), with two phases per
  input:
  - `c`: the certificate, `buildFQ` plus `repOfC`;
  - `r`: the run, `integrateE DY` for the Rubi inputs and `runE` for the probes.
- **Timings.** Each phase runs under `flock ~/scratch/ci-local/lock timeout N`.
- **Profiles.** About 1,000 sampled stacks. Each sample is a SIGINT under gdb (`thread apply all
  bt 400`), keeping the thread running `main`. `perf` is not usable here (`ptrace_scope` = 1 and
  no symbols).
- **Analysis.** Inclusive buckets by function, the innermost Risch frame, and the split of the
  innermost `normalizeR`. Scripts: `~/scratch/fqperf/{samp.py,ana.py,ana2.py,ana3.py}`, samples
  in `samp/`.

#### Where the time goes (baseline, `d6000213`, compiled)

**Inclusive share of samples, per input.** A sample counts toward every bucket with a frame on its
stack.

| bucket | range over the 9 inputs |
|---|---|
| `RatFn.normalizeR` | 94–100% |
| `divR` (inside `normalizeR`) | 84–97% |
| any `Risch.FF` code (FQ) | 44–62% |
| `FQpair.mul` / `add` (Henrici) | 38–56% |
| `SP.gcd` (content plus primitive PRS) | 9–27% (about 19% on average) |
| `SP.divExact` | 3–12% |
| FQ checks (`checkCandidate`, `accept`) | 0–6% |
| FQ equality (`relB`) | 0–10% |

**Leaf frames.**

| leaf | share |
|---|---|
| allocation, freeing, reference counting | 33–57% |
| Risch / CompPoly code | 17–28% |
| GMP | 3–11% |

**Innermost `normalizeR`, all samples.** This is the call nearest the leaf.

| part | share |
|---|---|
| `divR`'s monic division loop (`divModByMonicR`) | 39% |
| `divR`'s scaling by `lc(q)⁻¹`, a multiplication by 1 because `gcdU`'s result is monic | 27% |
| `gcdU` | 23% |
| `normalizeR`'s own code | 5% |
| FQ field operations reached directly | 5% |

**Why the multiplication by 1 costs so much.**
- `divR p q` is `(divModByMonicR (C lc(q)⁻¹ • p) (C lc(q)⁻¹ * q)).1`
  (`Risch/Rational/FastDiv.lean:109,131`). It scales unconditionally.
- `normalizeR` (`:222`) calls it twice with `q = gcdU …`, which is monic, and then multiplies
  numerator and denominator by `C lc⁻¹` again.
- At a `Frac` level each coefficient multiplication is a `Frac.mk`, i.e. another `normalizeR` one
  level down. At `FQ` each is a Henrici product: two `gcdK`s and four `checkedDiv`s.
- So `x · 1` costs a gcd per coefficient at the bottom. The common case `g = 1`, two coprime
  inputs, still runs both divisions in full.

**Answer to "the per-operation `SP.gcd`?"**
- Partly: `SP.gcd` is about a fifth of the time.
- It is reached mostly through work that need not happen: scalings by 1 and divisions by 1. The
  dominant cost is allocation in the univariate division and in the nested `normalizeR`s it
  triggers.

**Where it is called from.**
- **Builder.** `buildCT` → `bpass` → `bstep` / `bstep_logRw` / `visitC` / `repOfC`, with
  `spanQS`, `coeffRows` and `npowBGo`.
- **R-3.1.5-69's run.** `rischK₀E` → `ippLoop` → `liDyn` → `liNonLogK` → `paramExpLI` → `coreG`
  → `solveSel` / `solveArr`, as recorded in "The two `integrateE` timeouts" above.

#### The prototype: `normalizeR` fast paths (scratch only, `~/scratch/fqperf/bench2`)

The prototype adds 19 lines in `Risch/Rational/FastDiv.lean`:
- `divMonicP p q := (divModByMonicR p q).1`, with no scaling;
- `normalizeRFast`, which takes three fast paths:
  - `g = 1`: no division;
  - `g` monic: `divMonicP`;
  - result denominator already monic: no scaling.
- It is attached with `@[implemented_by]`, in scratch only. The tree keeps `normalizeR`'s body,
  so every proof still checks; the build is green, with one `sorry` in `divMonicP`'s
  well-formedness. The ADR 0052 R2 route for the real change is `@[csimp]`; see fix (A).

**Timings (compiled, ms, same machine, under the lock).** A limit is shown as `>`.

| input | phase | baseline | prototype | speed-up | answer / certificate |
|---|---|---|---|---|---|
| t_A8 | cert / run | 6,754 / 8,303 | 485 / 664 | 14× / 13× | identical (`len=3`, `gen integral`) |
| t_B3 | cert / run | 5,345 / 6,868 | 360 / 547 | 15× / 13× | identical (`gen integral`) |
| t_E2 | cert / run | 4,568 / 6,189 | 287 / 533 | 16× / 12× | identical (`gen notElementary`) |
| t_B4 | cert / run | 2,070 / 3,649 | 137 / 332 | 15× / 11× | identical (`gen integral`) |
| t_B2 | cert / run | 2,086 / 2,934 | 141 / 263 | 15× / 11× | identical (`gen notElementary`) |
| R-3.1.5-69 (`FQ 5`) | cert / run | 19,450 / 391,635 | 552 / 17,527 | 35× / 22× | same constructor (`abs`), certificate fields identical |
| R-3.5-28 (`FQ 4`) | cert / run | about 186,000 (the trace) / 204,309 | 2,983 / 4,118 | about 60× / 50× | same constructor (`abs`); certificate fields not compared (the baseline's cert phase hit its 130 s limit) |
| R-3.3-1191 (`FQ 11`) | cert / run | >130 s / >130 s | 3,037 / 16,687 | >40× / >8× | new: `gen` (the baseline never finished) |
| R-3.2.3-108 (`FQ 15`) | cert / run | >130 s / >130 s | >300 s / >300 s | — | — |

The driver prints only the outcome's constructor for `integrateE` (`abs` / `gen`), not the whole
answer. For the probes the full answer kinds and the certificate fields printed are identical.
Identity is also a theorem for the real fix (A) below: it is a proved equality of functions.

**After the prototype: where the remaining time goes.** 80 samples each of the prototype
(`~/scratch/fqperf/samp2/`):

| bucket | R-3.2.3-108 cert (>300 s) | R-3.1.5-69 run (17.5 s) | R-3.3-1191 run (16.7 s) |
|---|---|---|---|
| `gcdU` (univariate Euclid over the level below) | 100% | 89% | 68% |
| `divR` | 55% | 10% | 15% |
| any `Risch.FF` code (FQ) | 50% | 50% | 90% |
| `FQpair.mul` / `add` | 41% | 40% | 86% |
| `SP.gcd` | 11% | 10% | **78%** |
| leaf: allocation, freeing, reference counting | 54% | 59% | 39% |

- With the scalings gone, `gcdU` is what remains: Euclid's remainder sequence over a `Frac` or
  `FQ` coefficient field, where every coefficient operation normalizes.
- At `FQ 11` (R-3.3-1191's run) the multivariate `SP.gcd` becomes the main cost, at 78%. So fix
  (D) matters for the many-parameter inputs, and only after (A).
- R-3.2.3-108 (`FQ 15`) stays over 300 s, in the builder (`bstep` → `spanQS` → `flatQS` →
  `normalizeR` → `gcdU`).

#### Possible fixes

The "signed?" column records whether the fix changes a signed definition (statement, D-definition
or provenance body) or only compiled code.

| | fix | signed? | effect on answers | size (rough) | expected gain |
|---|---|---|---|---|---|
| A | `normalizeR` fast paths as a `@[csimp]` lemma `normalizeR = normalizeRFast` (the prototype's paths; proof: `gcdU` is monic and nonzero for `den ≠ 0`, `divR p q = divMonic p q` for monic `q`, `divR p 1 = p`, `C 1 * p = p`) | **no**: compiled code only, by a proved equality (ADR 0052 R2's route; precedents `findFirst_eq_impl`, `natFind_eq_impl`) | none, by the theorem | 80–150 lines | measured: 10–60× on 8 of 9 inputs |
| A′ | the same fast path in `divR` itself (skip the scaling when `lc q = 1`), also by `@[csimp]` | no | none | 30–60 lines on top of A | small after A; helps other `divR` callers |
| B | Henrici-style `Frac` operations (`Frac.mul`/`add` cancelling against partial gcds, as `FQpair` does), by `@[csimp]` against `mk (f.1 op g.1)` | no: reduced representatives are unique, so any correct reduced result is the same value | none | 150–300 lines | not measured; smaller operands into `gcdU`/`divR` at every level |
| C | lazy or delayed normalization in `FQ` (skip `gcdK` in `FQpair.mul`/`add`, normalize on demand) | **effectively yes.** A `@[csimp]` on the `FQ` operations is provable (the values are equal in the quotient), but the compiled representatives change, and they are observable: `FQRep`'s compiled `Quot.unquot`, `rep?`, and `evalAt` (which answers `none` when the representative's denominator vanishes at the point). So answers can change. Needs the lead's sign-off on F-D3/F-D4's intent, a corpus re-run and a rule-14 check | possible | 100–250 lines plus a corpus re-run | not measured; FQ is 44–62% before A |
| D | a cheaper `SP.gcd` (heuristic gcd, or modular / evaluation-interpolation) | **yes**: ADR 0047 P-D9's body (signed). Its outputs stay checked (`accept`, `checkedDiv`), so soundness is not at stake, but the signed body changes | the representatives are still canonical after `simp`, so probably none; to be shown | 150–400 lines | bounded by `SP.gcd`'s share: 9–27% before (A), so at most about 1.25×; after (A), 10–11% on two inputs but 78% on R-3.3-1191's run (`FQ 11`), so up to about 4× there |
| E | gcd-free or lazy `Frac` representations (unreduced numerator/denominator pairs with a quotient) | **yes**: ADR 0005 D3/S11 (`Frac` is the reduced subtype; equality is structural) and the tower types | possible (`evalAt`, sizes) | thousands of lines | unknown |
| F | allocation in `divModByMonicR` (rebuilds the quotient each step, O(n²) allocations) | no (CompPoly's `Raw`; a `@[csimp]` in `Risch/` or an upstream change, which needs the CompPoly re-audit of ADR 0003 §2) | none | 50–150 lines | part of the 39% division loop |
| G | move the slow probes into a compiled test step (as `slowtests`, `routecheck`, `m3timeguard`) | **trust base** (CI scripts) | none | 30–80 lines | probes 100–300 s interpreted → seconds |
| H | caching (memoizing `normalizeR` or `SP.gcd` results) | no, if by `@[csimp]` against a pure function | none | 100–200 lines | not measured; doubtful after A (the repeated work A removes is the main redundancy found) |

**Recommendation.**
1. Do (A) first, with (A′) if it is cheap. It is untrusted-only, its results are identical by
   theorem, it is small, and it is measured.
2. After (A) the remaining cost is `gcdU`. Its coefficient operations are the next target: (B)
   for the `Frac` levels, and (D) once there are many parameters (78% of R-3.3-1191's run). The
   benchmark for this is R-3.2.3-108, still over 300 s.
3. (B) and (F) are the next untrusted-only candidates.
4. (C), (D) and (E) change signed definitions or can change answers. They are not needed for the
   benchmark as measured.
5. (G) is independent. After (A) the probes may be fast enough interpreted to return to the
   ordinary tests; that is not measured here.

**Decisions for the lead.**
1. Schedule (A) (with its `@[csimp]` proof)? It changes no definition. The precedent
   `natFind_eq_impl` was signed off by the lead (2026-12-08, `Risch/NatFindImpl.lean`'s header),
   so (A) is brought for the same sign-off.
2. Whether to pursue (C) or (D) at all. Both touch signed definitions.
3. Whether the five probes go back into `S2bFreeLedger1` after (A), measured, or into a compiled
   step (G).

### FQ performance: fixes (A) and (A′) implemented; the full comparison finds changed `FQ` representatives (2026-12-10; stop and report, not merged)

The lead's decision (2026-12-10), verbatim:

> FQ: (A) signed off, plus (A′) if it falls out of the same proof, as @[csimp] lemmas proved equal.
> Before merging, compare full certificates (not just outcome types) on all nine inputs, with time
> limits long enough for the old code to finish. (C) declined. (D), (B), (F), (H) wait for a
> re-profile after (A). Then measure the five probes interpreted: under the limit → back as tests in
> new files; otherwise propose (G) as a trust-base change.

**Implementation.** Branch `fq-normalize-csimp`, commits `05b73a65` (code) and `cb383488` (tests).
It adds 95 lines to `Risch/Rational/FastDiv.lean`:
- **(A′)** `@[csimp] theorem divR_eq_divRFast : @divR = @divRFast`. `divRFast` returns `p` when
  `q == 1`, and uses `divMonicR` (no scaling) when `q.monic`; otherwise it runs `divR`'s own body.
- **(A)** `@[csimp] theorem normalizeR_eq_normalizeRFast : @normalizeR = @normalizeRFast`.
  `normalizeRFast` skips the final scaling by `C lc⁻¹` when the quotient's denominator has leading
  coefficient `1`.
- Both lemmas depend only on `propext`, `Classical.choice` and `Quot.sound`. No definition changes.
  The full build is green.

**Tests.** `Test/FastDiv.lean` gains `#guard`s on compiled code:
- Every fast path is compared with CompPoly's `/` and with `RatFn.normalize`, and there are
  negative controls.
- **Mutants**, each a scratch copy with the `@[csimp]` proof replaced by `sorry`:
  - M2, which skips the scaling even when the denominator is not monic, is caught by 4 guards.
  - M1, a wrong monic quotient (`divMonicR p q + 1`), is caught by 7 guards.
  - A first version of M1, `divMonicR (p + 1) q`, was not caught. It is an equivalent mutant on the
    test's inputs: `X³` and `X³ − 1` have the same quotient by `X − 1`.

**The full comparison.**
- **Driver:** `~/scratch/fqperf/P28.lean`. It prints the whole builder certificate (visits,
  ledger, descent), the checker's output (tower, values, shifts, top, ledger, descent) and the
  answer (constructor, and for `integral` the certificate's `v`, logs and root sums).
- **Printing:** `FQ` elements are printed through their representatives (`Quot.unquot`), which is
  stricter than value equality.
- **Runs:**
  - old code: `d6000213`;
  - new code: the branch.
  - Both have a 4-hour limit per phase. They are correctness runs, so they take no lock.

| input | cert: old / new (ms) | cert identical | run: old / new (ms) | run identical |
|---|---|---|---|---|
| t_A8 | 6,799 / 346 | yes | 8,386 / 526 | **no** (`integral`; representatives in `v`) |
| t_B3 | 5,353 / 262 | yes | 6,897 / 439 | **no** (`integral`; representatives in `v`) |
| t_E2 | 4,588 / 202 | yes | 6,217 / 424 | yes (`notElementary`) |
| t_B4 | 2,080 / 106 | yes | 3,699 / 289 | **no** (`integral`; representatives in `v`) |
| t_B2 | 2,079 / 109 | yes | 2,974 / 217 | yes (`notElementary`) |
| R-3.1.5-69 | 19,401 / 478 | yes | 398,876 / 16,410 | yes |
| R-3.5-28 | 178,815 / 2,136 | yes | 206,342 / 2,976 | yes |
| R-3.3-1191 | 149,469 / 2,116 | yes | 176,990 / 16,566 | yes |
| R-3.2.3-108 | running | — | running | — |

**What differs.**
- In the three `integral` answers, only the integral's `v` differs. The answer kind, the builder
  certificates and the checker's outputs are identical.
- Some `FQ` coefficients have a different representative of the same value. Old: `<1 / 1>` and
  `<p3(…2; 0:7) / 4>`. New: `<-1 / -1>` and `<p3(…-2; 0:-7) / -4>`.
- **Cause:**
  - The old code multiplied by `C 1`, i.e. by `C lc⁻¹` with `lc = 1`, in both `divR` and
    `normalizeR`. That passed every coefficient through `FQpair.mul`, which happened to return a
    sign-normalized pair.
  - The fast paths skip those multiplications. So a representative such as `<-1 / -1>` (from `neg`
    or `inv`, which do not normalize) survives.
  - `lc == 1` is tested by `FQ`'s equality (`relB`, cross-multiplication). So `<-1 / -1>` counts as
    monic.
- **Why the `@[csimp]` theorems still hold:** equality in `FQ k` is equality in the quotient. The
  values are equal, but the compiled representatives are not, and they are observable through
  `Quot.unquot`: `FQRep` (TB-D8), `rep?`, `evalAt`, and the representative printed here.

**Correction to the scoping section above.** "a `Frac` value has exactly one reduced
representative, so a faster normalization cannot change any answer" is wrong for `Frac` over `FQ`.
- The reduced representative is unique only up to `FQ`'s equality.
- The `FQ` representatives inside it can change, which is the same channel as fix (C), declined.
- Over `ℚ`, which has canonical elements, the claim holds.
- So (A) and (A′) are not "identical by theorem" on `FQ` inputs. They are value-identical, and
  identical in every printed field except the `FQ` representatives of `v` in three answers.

**Interpreted probes, with (A) and (A′).** Each probe is one file: the `S2bWide` header, the
input, its certificate guard `some (false, false, 3, true)` and its answer-kind guard. Times are
from `lake env lean`, under the lock, file load included. All guards pass.

| probe | before (recorded above) | with (A), (A′) |
|---|---|---|
| t_A8 | 300 s | 24.5 s |
| t_B3 | 235 s | 20.2 s |
| t_E2 | 199 s | 18.5 s |
| t_B4 | 111–180 s | 14.6 s |
| t_B2 | 100–115 s | 13.6 s |

So all five are under the 120 s file limit, and (G) is not needed if (A) lands.

**Options for the lead.**
1. **Land (A) and (A′) as they are.**
   - Rule 14 is not touched: no answer kind changes; the certificates and checker outputs are
     identical; the integrals are equal as values.
   - But `FQ` representatives in computed integrals can change. Any later consumer of
     representatives (`evalAt` at a point, printed output) can see it. No test reads them today.
     The existing guards check answer kinds and certificate summaries, and the full suite would
     show any change.
2. **Keep the representatives and part of the gain.** Every fast path skips a multiplication by
   `1`, and at the `FQ` coefficient level any skipped multiplication can keep a non-normalized
   representative. So this would mean fast paths at the `Frac` levels only, which the generic `K`
   cannot express. I found no clean version; not recommended.
3. **Normalize `FQ` representatives' signs at the source**, so that `neg`/`inv` return
   sign-normalized pairs. This changes F-D3/F-D4 bodies, which are signed, and can itself move
   representatives everywhere. It is the (C) channel, so it needs sign-off and a corpus re-run.

The re-profile and the probe files wait for this decision. R-3.2.3-108's comparison is still
running: the old code was over 3 hours at the time of writing.

### FQ fixes (A), (A′): the representative audit (2026-12-10; the lead's condition for option 1)

The lead's decision (2026-12-10), verbatim:

> FQ (A)/(A′): option 1, on one condition. First list every place where decision-relevant code
> reads an FQ representative via Quot.unquot rather than route A's repCanon (FQRep, rep?, evalAt,
> anything else). If none affects an answer, land it. If some do, move them to repCanon (that's a
> fix worth having anyway; bring it to me if it changes signed text). Optionally normalize FQ
> coefficients when printing answers. Then the re-profile and the probe test files.

**Who supplies `Quot.unquot`.**
- No code under `Risch/` or `Scripts/` reads `Quot.unquot`.
  - `Risch/` takes the representative as the untrusted argument `FQRep` (TB-D8,
    `Risch/TB/Point.lean`).
  - No definition in `Risch/` or `Scripts/` calls `runE` or `integrateE` with a concrete
    representative: S2b is not wired into a router yet.
  - The one concrete choice in `Risch/` is `repCanon`, in the theorem
    `integrateE_completeOn_repCanon` (`Risch/S2b/CanonRun.lean`).
- `Quot.unquot` is supplied only by test files (`repT`, 26 files), by `Test/Adr55Statements.lean`'s
  pinned docstring (text only), and by scratch drivers.

**Every read of the representative in `Risch/`.** All go through the `FQRep` parameter.

| read | file | what it reads | invariant under |
|---|---|---|---|
| `rep?` (check `FQ.mk r = x`) | `TB/Point.lean` | the pair, checked | any lawful representative |
| `evalAt` (value at a point; `none` if the denominator vanishes) | `TB/Point.lean` | `r.n`, `r.d` at `pt` | the value, when the denominator is nonzero at `pt`; the `none` case depends on common factors of `n`, `d` |
| `indepAt`, `relAt`, `searchPt`, `decPt`, `decEntry` (via `evalAt`) | `TB/Point.lean`, `TB/Interface.lean` | as `evalAt` | as `evalAt` |
| `opsFQ.back` (descend to `FQ k`; `wfB`/`bdB` variable bound) | `TB/Interface.lean` | the variables of `r.n`, `r.d` | the value, except a common factor in a higher variable |
| `opsFQ.splitSym` (`varOf` of symbols; `ordV n − ordV d`) | `TB/Interface.lean` | symbols' pairs; valuations | any representative (a valuation is a value property) |
| `opsFQ.logRel`, `logIndep` (via `relAt`, `indepAt`) | `TB/Interface.lean` | as `evalAt` | as `evalAt` |
| `freeOfVar`, `denFreeOfVar` (`RelCert`, `SplitCert`, `towerFreeOfVar`) | `S2b/Rel.lean` | the variables of `r.n`, `r.d` | the value, except common factors |
| `irrCheck` (via `evalAt`) | `S2b/Rel.lean` | as `evalAt` | as `evalAt` |
| `repsOf`, `clearQ` (the root finder's cleared polynomial `S̃`) | `Roots/FQ/Code.lean` | every coefficient's `n`, `d` | sign changes (they negate `S̃`, with the same roots); not in general (common factors change `S̃` and its lucky points) |

(`Risch/FF/Span.lean`'s `repsOf` is a lawful `Quotient.lift`, not a representative read.)

**Does (A) affect an answer through these reads?**
- **In principle it can.** A read that depends on common factors can see a representative that
  (A) leaves unnormalized. The observed changes are sign units (`<-1 / -1>`), which every read
  above ignores. But no lemma says the changes are always units: the untrusted `SP.gcd` is not
  checked to be greatest.
- **In the tests nothing changed.** All 25 test files that use `repT` pass on the branch with (A),
  with `Quot.unquot` and with `repCanon` alike, in about the same time (`Adr55Build1` 25 s, the
  largest).
- **On the full comparison nothing changed** except the `FQ` representatives in three integrals'
  `v` (previous section).

**So, as the lead's condition says: move them to `repCanon`.** Branch commit `9a5d3ec9`.
- The 25 test files' `repT` is now `Risch.FF.repCanon` (route A, lawful, A2-S7). Every answer the
  tests decide is then a function of the input's values alone, whatever `FQ`'s internal
  representatives are.
- Left alone:
  - `Test/FFCanonRuns.lean` compares `Quot.unquot` with `repCanon` on purpose.
  - `Test/Adr59FQ.lean`'s derived representatives (`repHalf` and the others) still read `repTO`.
    They test the root finder against unlawful representatives on purpose.
- **No signed text changes.** `Test/Adr55Statements.lean` only mentions `Quot.unquot` in a pinned
  docstring.

**Printing.** No answer printer exists in `Risch/`. The scratch comparison driver now prints `FQ`
coefficients through `repCanon` (`P29`); see the comparison below.

**The full comparison with `repCanon`.** Driver `P29`: `P28` with `repCanon` as the run's
representative and as the printer's.
- Old code (`d6000213`) against the branch, on the eight inputs that finished before.
- **All 16 outputs are identical** (8 inputs × certificate and run): every field, including the
  integrals' `v`.
- The old code's outputs under `repCanon` also have the same hashes as its outputs under
  `Quot.unquot`.
- So with a lawful canonical representative, (A) and (A′) change nothing observable on these
  inputs.
- **R-3.2.3-108:** both certificate phases were still running at the time of writing, the old code
  for about 3 hours and the new code for about 2 h 50 min, each with a 4-hour limit. They are
  reported when they end.

**The probes as tests.**
- `Test/S2bSlow1.lean` (`t_A8`, `t_B3`, `t_E2`) and `Test/S2bSlow2.lean` (`t_B4`, `t_B2`) take
  46 s and 20 s interpreted, under the lock.
- Each probe has its scope, certificate and answer guards, as observed. They are unchanged, so rule
  14 is not touched.
- **Negative control:** a copy with `t_B4`'s answer and `t_B2`'s ledger length changed fails at
  both guards.
- (G) is not needed.

### FQ performance: the re-profile after (A), (A′) (2026-12-10; merged code `6ce75cd`)

The lead asked for this re-profile before deciding on (D), (B), (F) and (H).

**Method.**
- The same sampler as the scoping (`~/scratch/fqperf/samp.py`: gdb, a backtrace every `DT`
  seconds), on the compiled driver `p27` built from the branch merged as `6ce75cd`
  (`~/scratch/fqperf/bench3`).
- Run under `flock ~/scratch/ci-local/lock timeout 300` (`samp3.sh`).
- Six profiles: the certificates of R-3.2.3-108, R-3.5-28 and R-3.3-1191, and the runs of
  R-3.1.5-69, R-3.3-1191 and R-3.5-28.
- 80 samples each for the slow ones, 41–42 for the fast ones (they end sooner).
- The buckets are inclusive, as before. `normalizeR` now reads 0% because the compiled code calls
  `normalizeRFast` (the `@[csimp]` replacement); its row below is `normalizeRFast`.

**Inclusive share of samples.**

| bucket | 108 cert | 1191 cert | 28 cert | 69 run | 1191 run | 28 run | before (A), 9 inputs |
|---|---|---|---|---|---|---|---|
| `normalizeRFast`¹ | 99% | 95% | 86% | 86% | 79% | 86% | `normalizeR` 94–100% |
| `gcdU` (`gcdUWithFuel`) | **98%** | **95%** | **85%** | **84%** | 64% | **85%** | 23% of innermost |
| `divR` | 5% | 12% | 2% | 8% | 15% | 10% | 84–97% |
| any `Risch.FF` (FQ) | 44% | 51% | 54% | 39% | 94% | 51% | 44–62% |
| `FQpair.mul` / `add` | 35% | 49% | 39% | 35% | 94% | 39% | 38–56% |
| `SP.gcd` | 11% | 15% | 20% | 13% | **85%** | 17% | 9–27% |
| `SP.divExact` | 6% | 7% | 5% | 6% | 38% | 5% | 3–12% |
| FQ equality | 6% | 2% | 15% | 4% | 0% | 12% | 0–10% |
| leaf: allocation, freeing, refcount | 49% | 51% | 41% | 60% | 34% | 59% | 33–57% |
| `Frac.mul`¹ | 61% | 43% | 52% | 26% | 6% | 48% | not bucketed |
| `Frac.add`¹ | 59% | 48% | 48% | 30% | 6% | 40% | not bucketed |

¹ Counted by a second script (the share of samples whose stack contains the name), not by
`ana.py`. On the 41-sample profiles the two counts differ by one sample (about 2 points).

**Inside `gcdU`, R-3.2.3-108's certificate** (the benchmark still over 300 s):
- `modU`, the remainder step of Euclid's algorithm, is 74%.
- Called from the builder: `buildCT` → `bpass` → `bstep` → `spanQS` (69%) → `flatQS` (34%), and
  `towEq` / `TowerK.w` (40%) and `coeffRows` (29%).
- `Frac.mul` is 61%, `Frac.add` 59%, `Frac.derivation` 31%, `Frac.sub` 28%. So most of the `gcdU`
  calls come from normalizing the results of `Frac` arithmetic.

**R-3.3-1191's run** (`FQ 11`, 16.6 s after (A)): the multivariate `SP.gcd` is 85%, with `SP.prs`
at 80% and `FQpair.add` at 68%. CompPoly's division loops (`divModByMonicR.go` 63%,
`modByMonicRemainderOnly.go` 48%) are reached from inside `SP`.

**Reading.**
- (A) did what it was for: `divR`, 84–97% before, is now 2–15%. The scalings by 1 are gone.
- What remains is `gcdU`: Euclid over a `Frac` or `FQ` coefficient field, where every coefficient
  operation normalizes. Its inputs are mostly the unreduced results of `Frac` arithmetic.
- On the one input with many parameters (R-3.3-1191's run), the multivariate `SP.gcd` dominates, as
  the scoping predicted.
- Allocation is still about half of all leaf time.

**Recommendation on the deferred fixes.**

| fix | evidence after (A) | recommendation |
|---|---|---|
| **(B)** Henrici-style `Frac.mul` / `add` by `@[csimp]` | `Frac.mul`/`add` 59–61% inclusive on the benchmark and 43–52% on the other two certificates; they feed `gcdU` (83–98%) | **do next.** It is the only fix aimed at the dominant cost on the benchmark. Untrusted-only. Like (A) it can change `FQ` representatives (values equal), so the same full comparison with `repCanon` applies before merging; the audit above found no decision-relevant read of `Quot.unquot` |
| **(F)** allocation in CompPoly's division loops, by `@[csimp]` in `Risch/` | `modU` 74% on the benchmark; the loops are 48–63% of R-3.3-1191's run; allocation leaves 34–60% | **after (B), measured.** Untrusted-only. The gain is the share of allocation inside those loops, not measured separately |
| **(D)** a cheaper `SP.gcd` (signed body, ADR 0047 P-D9) | 85% of one run (R-3.3-1191, 16.6 s); 11–20% elsewhere | **defer.** Up to about 6× on that one input and at most 1.25× elsewhere, for a change to a signed body. Reconsider if many-parameter inputs become the benchmark |
| **(H)** caching | no repeated work visible in the stacks | **decline** for now |

**R-3.2.3-108, the full comparison.**
- Old code (`d6000213`): its certificate reached the 4-hour limit (exit 124), so there is no old
  certificate to compare against.
- New code (`6ce75cd`): its certificate also reached the 4-hour limit (exit 124).
- The run phases were stopped by hand after 7 minutes (old) and 36 seconds (new), exit 143.
  `integrateE_fromBuilder` rebuilds the same certificate, so they could only time out too.
- So R-3.2.3-108 is not compared, and (A) does not bring it under 4 hours. The profile above
  (its first 96 s) puts it in `gcdU` under `Frac` arithmetic in the builder: (B)'s target.
- The other eight inputs were compared in full: identical under `repCanon` (above).

### FQ fix (B): Henrici's `Frac` product and sum (2026-12-10; branch `frac-henrici-csimp`)

The lead's decision (2026-12-10), verbatim:

> (B) scheduled, as @[csimp] lemmas proved equal; before merging, the
> full repCanon comparison on all inputs that finish (old vs new). Use
> R-3.2.3-108 as the benchmark, but if it still doesn't finish after (B),
> record it as a known slow input rather than adding more fixes for it.
> Then (F), measured. (D) deferred, (H) declined.

**Implementation.** No definition changes. Compiled code only, by proved equalities.
- `Risch/Rational/Henrici.lean` (new):
  - `RatFn.mulH`: with `g₁ = gcd(a, d)` and `g₂ = gcd(c, b)`, `a/b · c/d` is
    `((a/g₁)(c/g₂)) / ((b/g₂)(d/g₁))`.
  - `RatFn.addH`: with `g = gcd(b, d)`, `t = a(d/g) + c(b/g)` and `h = gcd(t, g)`, `a/b + c/d` is
    `(t/h) / ((b/g)(d/h))`, or `0` when `t = 0`.
  - `mulH_spec` and `addH_spec`: for reduced inputs, each result is reduced and `Equiv` to the
    product or sum. The algebra is in `Henrici.mul_facts` and `Henrici.add_facts`, over `F[X]`.
  - Short-circuits `gcdT` and `mulT` (commit `e10e416c`): the gcd is `1` at once when an argument
    is `1`, and multiplications by `1` are skipped. They are proved equal (`gcdT_eq`, `mulT_eq`).
- `Risch/Tower/Frac.lean`: `Frac.mulH`, `addH`, `subH` (the sum with `-g`) and `negH` (no gcd,
  since `-(a/b)` is reduced).
  - `@[csimp]` lemmas `instMul_eq_instMulH`, `instAdd_eq_instAddH`, `instSub_eq_instSubH` and
    `instNeg_eq_instNegH`. Each is proved through `toRF_injective`, so each is a value equality.
  - They are placed before any code in the file that uses the instances, so `instField` and
    `derivation` are compiled with them as well.
  - `Sub` and `Neg` are included because `Sub` is the sum with a negation, and `Neg` needed a gcd
    only because it went through `mk`.
- Axioms of all four `@[csimp]` lemmas: `propext`, `Classical.choice`, `Quot.sound`.
- The compiler's IR for a test function calls `Frac.mulH`, `addH`, `subH` and `negH`.
- The full build is green (5845 jobs).

**Tests.** `Test/FracHenrici.lean`, `#guard`s on compiled code.
- `*`, `+`, `-` and unary `-` over `ℚ` and over `Frac ℚ` (Henrici inside Henrici) are compared
  with `RatFn.normalize` of the unreduced result, which shares no code with Henrici's.
- The inputs cover every branch: a zero operand, polynomials, cancellation across operands
  (`g₁, g₂ ≠ 1`), overlapping denominators (`g ≠ 1`), `h ≠ 1`, and `t = 0`.
- There are negative controls on the unreduced results.

**Mutants.** Each is a scratch file with its own `@[csimp]`, proved by `sorry`, that overrides
one instance. The file then runs the test file's guards.

| mutant | guards failing |
|---|---|
| M1: the sum skips the reduction by `h` | 3 |
| M2: the product skips the cancellation of `c` against `b` | 3 |
| M3: `Sub` without the negation | 2 |
| M4: `mulT` returns `p` for `1 · q` | 2 |

**The first version was slower.** Without the short-circuits, unlocked times on the
certificates were 1.3–1.9× slower than under (A).
- A profile of R-3.5-28's certificate: `gcdU` 98%, under `RatFn.mulH` (92%) and `addH` (73%).
  Henrici makes two gcd calls per operation where `normalizeR` made one. Each gcd call runs Euclid
  steps whose coefficient operations are `FQ` operations, even when an argument is `1`.
- The short-circuits removed this.

**Timing, compiled `p27`, one run each, under `flock ~/scratch/ci-local/lock timeout 1500`
(`~/scratch/fqperf/time3.sh`; ms, including process start).**

| phase | (A) `6ce75cd` | (B) first version | (B) with short-circuits |
|---|---|---|---|
| R-3.1.5-69 cert | 506 | 1,208 | 104 |
| R-3.1.5-69 run | 16,367 | 21,587 | 1,206 |
| R-3.5-28 cert | 2,214 | 6,027 | 205 |
| R-3.5-28 run | 3,015 | 7,536 | 305 |
| R-3.3-1191 cert | 2,214 | 5,625 | 205 |
| R-3.3-1191 run | 16,165 | 9,842 | 3,820 |
| t_A8 cert | 405 | 705 | 105 |
| t_A8 run | 606 | 1,007 | 204 |

**The full comparison with `repCanon`** (driver `P29`; old = (A), `~/scratch/fqperf/new29.out`;
new = (B) with short-circuits, `new29c.out`; correctness runs, no lock, 4-hour limit).
- **All 16 outputs on the eight inputs that finish are identical**: every field of certificate and
  run, including the integrals' `v`.
- (A)'s outputs were already identical to those of `d6000213`, the code before (A).
- The first version of (B) also gave 16 identical outputs (`new29b.out`).
- Rule 14 is not touched.

**R-3.2.3-108, the benchmark: it now finishes.**
- Certificate: 156 s; run: 212 s (correctness run, unlocked, `new29c.out`). The answer is
  `notElementary`.
- Before (B), both (A) and the code before (A) stopped at the 4-hour limit in the certificate
  phase. So there is no old output to compare against, and this input is outside the comparison.
- No expectation for it was recorded before (it timed out everywhere), so rule 14 is not touched.
  The answer is the checker's, whose soundness is proved; the builder only supplies witnesses.
- At 212 s compiled it is still too slow for `Test/`. It is recorded here as the slowest input of
  this set, not as a test.

**Next:** (F), measured, as the lead scheduled. (D) is deferred and (H) declined.

**The first gate of (B) failed (record `3c9b6c2b`, `Busy: no`), at step 12, array timing.**
- The closure-based negative control, which must not finish within the bound, finished in 27.8 s,
  under the 30 s bound. It runs over ℚ(x) = `Frac ℚ`, which (B) speeds up.
- Measured unbounded, under the lock, one run each:
  - `Test/ArrayTiming.lean`: 2.8 s on (A), 3.4 s on (B).
  - `scripts/fixtures/ClosureTiming.lean`: 34.1 s on (A), 27.4 s on (B).
- So the margin was already thin before (B), about 12%.
- **Fix (trust base; signed off by the lead, 2026-12-10):** `scripts/array_timing.py`'s `--secs`
  default goes from 30 to 10. Its docstring now says that the control's margin depends on the speed
  of `Frac ℚ` arithmetic and must be re-checked after further speed-ups.
- `scripts/test_array_timing.py` passed (2 negative controls). `array_timing.py` passed: the array
  version took 2.7 s and the control was killed at 10.2 s.
- After the merge, the array test's time is to be checked on the next GitHub CI run (the lead).

### FQ performance: the re-profile after (B); (F) not done; the track closed (2026-12-10)

(B) merged as `e9be0cd` (record `6003e7fe`). The array timing step passed with the new bound:
the array version took 2.7 s and the control was killed at 10.2 s.

The lead's rule (2026-12-10), verbatim:

> Keep Sub/Neg on the fast path. After (B)'s gate: re-profile, and do
> (F) only if division-loop allocation is still a large share on the
> realistic inputs; otherwise record it and close the FQ performance
> track for now.

**Method.**
- `~/scratch/fqperf/samp5.sh`, under `flock ~/scratch/ci-local/lock timeout 1800`.
- The sampler is the same as before, on `p27` built from the code merged in (B)
  (`~/scratch/fqperf/bench5`).
- Phases: R-3.2.3-108's certificate and run, R-3.3-1191's run, R-3.1.5-69's run and R-3.5-28's
  certificate. Each has 16–80 samples; the short phases end before the sampler's quota.
- `ana5.py` measures three shares of samples:
  - **inclusive:** a CompPoly division loop is on the stack (`divModByMonicR.go`,
    `modByMonicRemainderOnly.go`, `divByMonic`, `modByMonic`, `divR`, `divMonicR`);
  - **own:** walking out from the leaf, a division-loop frame comes before any coefficient
    arithmetic (`Risch.FF`, `Frac`, `RatFn`, GMP);
  - **own, allocation:** the same, with an allocation, free or reference-count leaf.
- The last is what (F) can remove.

| phase | samples | division loop inclusive | own | own, allocation |
|---|---|---|---|---|
| R-3.2.3-108 cert | 80 | 30.0% | 2.5% | 1.2% |
| R-3.2.3-108 run | 80 | 33.8% | 5.0% | 1.2% |
| R-3.3-1191 run | 59 | 81.4% | 0.0% | 0.0% |
| R-3.1.5-69 run | 58 | 1.7% | 0.0% | 0.0% |
| R-3.5-28 cert | 16 | 31.2% | 0.0% | 0.0% |
| *before (B), for comparison (`samp3`)* | | 36–74% | 0–10% | 0–7.5% |

**Decision under the lead's rule: (F) is not done.**
- On every realistic input, the division loops' own allocation is at most 1.2% of samples, and their
  own work at most 5%.
- The loops' inclusive share is their coefficient arithmetic. (F) would not touch it.
- Allocation is still 31–72% of leaves overall, but inside the `FQ`/`Frac` coefficient operations,
  not in the loops.

**Where the time is now** (inclusive, for whoever reopens the track):
- **R-3.2.3-108** (cert 156 s, run 212 s): the builder's `spanQS` (96–98%) and `towEq` /
  `TowerK.w` (85–98%).
  - `normalizeRFast` 79–81%, mostly through `Frac.mk` outside `*`/`+`: `Frac.derivation` 38–40%.
    `RatFn.mulH` is 48–49%, `addH` 15–20%. `FQ` arithmetic is 44–50%.
  - Candidate: a Henrici-style `Frac.derivation`, by `@[csimp]` like (B). Not measured or scheduled.
- **R-3.3-1191 run** (3.8 s): the multivariate `SP.gcd` is 88%. That is (D), deferred by the lead.
- **R-3.1.5-69 run** (1.2 s) and **R-3.5-28** (0.2–0.3 s): no dominant bucket.

**The FQ performance track is closed for now** (the lead's rule).
- Done: (A), (A′) and (B).
- Not done: (F) (measured too small), (D) (deferred), (H) (declined), (C) (declined), (E) (not
  proposed for scheduling), (G) (not needed).
- R-3.2.3-108 finishes, in 156 s and 212 s. It is too slow for `Test/` and is recorded above.
- Open check (the lead): the array test's time on the next GitHub CI run, after the bound change.

### FQ performance: scoping 2, the 73 timeouts of the scope count (2026-12-16; read-only, scratch only)

The lead (2026-12-16), verbatim:

> Thanks. Next, please scope ADR 0051's known performance item "FQ
> arithmetic" (read-only, light jobs): profile a few of the 73 FQ ≥ 10
> entries that timed out in the scope count, find where the time goes,
> and evaluate fixes, including the deferred SP.gcd fix (D) and proved-
> equal @[csimp] speedups, with sizes. This matters for the tool's U5
> (symbolic constants). Report before building. Delete ApproxF.lean when
> debt 49 lands.

The 73 are `notes/findings/2026-12-explog-scope-count.md`'s entries "in scope, `runE` timed out": 8 at `FQ 5`–`6`, 33 at
`FQ 7`–`9`, 23 at `FQ 10`, 2 at `FQ 11`, 9 at `FQ 13`/`15`. Prior decisions (rule 22): the track closed on 2026-12-10
("the re-profile after (B)"), with (D) **deferred** ("reconsider if many-parameter inputs become the benchmark"), (F) not
done, (H) and (C) declined; the scoping's table ("FQ performance: scoping") sizes (A)–(H). Nothing here re-opens a
declined fix. **Correction:** the re-profile's table calls (D) "ADR 0047 P-D9's body"; `SP.gcd` is **P-D8** (the
untrusted simplifier's arithmetic, "nothing about it is proved or needed"; P-D9 is the checks `wfB`, `bdB`).

#### Method

- Code: `main` `5c438b0f`, compiled. Scratch runner `Scripts/ExplogCount.lean` (the scope count's, not committed),
  with a switch to run `runE` alone (`RUNE_ONLY=1`), in `~/scratch/wt-adr65amF`.
- Profiles: the gdb sampler of the earlier scopings (`~/scratch/fqperf2/samp.py`, one backtrace every 2 s, 60 samples),
  under `flock ~/scratch/ci-local/lock timeout 1500`, on 11 of the 73: two or three per `FQ` level from 5 to 15.
  (The package's symbols are now `lp_CertiRisch_…`; the sampler was updated, and a first run that kept no frames was
  discarded.)
- gcd capture: gdb breakpoints on the top-level `SP.gcd` (fuel 4096) or `SP.prs` (fuel 4095), the arguments decoded
  from the Lean objects (`~/scratch/fqperf2/cap.py`, `capprs.py`), the result too where the call finished. Replay:
  `Scripts/GcdBench.lean` (scratch, compiled), under the lock, times the current `SP.gcd` and a candidate (below) on
  each captured pair, and checks the current gcd reproduces the captured result (0 mismatches on 768 captured
  results: the decoder is right) and that the candidate equals the current gcd.

#### Where the time goes (inclusive share of samples)

| entry | `FQ` | `SP.gcd` | `gcdU` | leaf | where |
|---|---|---|---|---|---|
| R-3.2.1-130 | 9 | **100%** | 0% | GMP 57% | the run: `FQpair` arithmetic in `stepRunK` |
| R-3.2.1-303 | 7 | **100%** | 100% | GMP 90% | `Frac` arithmetic (`P11b.drvsK`), into `FQpair` |
| R-3.2.3-53 | 8 | **95%** (`prs` 95%) | 97% | GMP 88% | the exp RDE's linear solve (`solveSel` → `RatFn.addH` → `gcdU` → `FQpair.mul`) |
| R-3.3-493 | 9 | **100%** | 100% | GMP 65% | `normalizeRFast` in the run |
| R-3.3-1220 | 11 | **100%** | 100% | GMP 77% | the same, under `stepExpK` |
| R-3.2.3-61 | 10 | **92%** | 83% | | finished in 24.3 s under the sampler (`gen integral`); 30 s was its limit in the count |
| R-3.4-596 | 5 | **100%** | 100% | GMP 97% | the log part's resultant by Lagrange interpolation over `FQ` (`rtResultantM` → `resultantMN` → `interpolateRaw`) |
| R-3.2.3-105 | 15 | 10% | **83%** | alloc 52% | the builder (`buildCT`): `normalizeRFast` 90%, `Frac.derivation` 43%, `Frac.mul/add` 63% |
| R-3.2.3-116 | 13 | 10% | **78%** | alloc 42% | the same |
| R-3.1.4-382 | 5 | 10% | 0% | alloc 43% | Liouvillian limited integration: `ansCheckX`'s sums over the tower field, `divRFast` 68% |
| R-3.2.2-325 | 10 | 0% | 2% | GMP 43% | not `FQ`: the root finder's lucky-point search over `ℚ` (`rootsFQ` → `fastPoint` → `luckyB`, `gcdMonic` 38%, `evalMonomial` 30%) |

So three groups:
1. **The multivariate `SP.gcd`** (7 of 11, `FQ 5`–`11`): 92–100%, GMP-bound (coefficient growth in the primitive PRS).
2. **The builder's `gcdU` over `Frac`** (`FQ 13`/`15`): the candidate the post-(B) re-profile named, a Henrici-style
   `Frac.derivation`, plus Euclid over a coefficient field whose every operation normalizes.
3. **Not `FQ` arithmetic** (2 of 11): the root finder's search (R-3.2.2-325) and the Liouvillian answer check
   (R-3.1.4-382).

#### What the gcds are: mostly coprime, and coprime inputs are the expensive case

| capture | calls | current `SP.gcd` | of which coprime inputs | candidate (D1) | identical results |
|---|---|---|---|---|---|
| R-3.2.1-130, top-level calls after 60 s | 168 | 274.7 s | 80 calls, **226.0 s** | **37.8 s** (7.3×) | 168 of 168 |
| R-3.3-493, the same | 300 | 2.72 s | 214 calls, 2.02 s | 0.70 s (3.9×) | 300 of 300 |
| R-3.3-1220, the same | 300 | 2.74 s | 214 calls, 2.03 s | 0.71 s (3.9×) | 300 of 300 |
| R-3.2.3-53, the last 20 top-level `prs` calls before 150 s | 20 | 404.6 s | 8 calls, **402.3 s** (one call: **402.3 s**) | **2.2 s** | 20 of 20 |

The primitive PRS does its worst work exactly when the answer is 1: the pseudo-remainder sequence runs to degree 0
with its coefficients growing, and every step recomputes contents by recursive gcds. On R-3.2.3-53 a single coprime
pair of ~19,000-character polynomials took 402 s; the candidate decides it in 2.2 ms. The non-coprime calls (0.8 s
and 1.4 s there) are unchanged by (D1).

#### Fixes

| | fix | signed? | effect on answers | size | evidence |
|---|---|---|---|---|---|
| **D1** | **modular coprimality fast path in `SP.gcd`:** after the contents and primitive parts, evaluate every variable but the main one at a fixed point mod a prime `P`; if both leading coefficients survive and the image gcd mod `P` is constant, the primitive parts are coprime, so the result is `mul g0 one` (exactly what the PRS returns then); otherwise the PRS as now | **yes**: `SP.gcd` is ADR 0047 **P-D8**, in the signed table, though "nothing about it is proved or needed": a body change, no proof breaks. A `@[csimp]` instead would need the PRS proved to return `one` on coprime inputs within its fuel: a theory of the PRS, which P-D8 never had (estimate 600+ lines), so not proposed | none expected: the fast path returns what the PRS returns whenever the test fires (the test is one-sided: an unlucky point only means falling back); measured identical on 788 replayed calls. The (A)/(B) full comparison with `repCanon` before merging | **100–180 lines** (evaluation mod `P`, a dense `ℤ/P` gcd, the branch) + tests (a `#guard` set from captured pairs, controls: a non-coprime pair, and a pair whose leading coefficient vanishes at the point) | measured on real inputs: 3.9× to 7.3× on the captured gcd time, 180× on R-3.2.3-53's last 20 `prs` calls; one call 402 s → 2.2 ms |
| D2 | a full sparse modular gcd (Zippel) for the non-coprime calls | yes (P-D8) | as D1 | 400–800 lines | not measured; after D1 the remaining gcd time is the non-coprime calls (37.8 s of 274.7 s on R-3.2.1-130). Not proposed before D1 is measured end to end |
| G1 | the same coprimality test for `gcdU` over `Frac`/`FQ` coefficients (the builder at `FQ 13`/`15`), by `@[csimp]` | no (compiled code only), but the proof is real: `gcdU` returns `1` when an evaluation image is coprime, which needs `gcdU`'s correctness and an evaluation homomorphism from the `FQ` values met to `ℤ/P` (denominators nonzero there) | none, by the theorem | 300–600 lines (estimate; not prototyped) | `gcdU` 78–83% on `FQ 13`/`15`; how much of it is coprime is not measured |
| B″ | Henrici-style `Frac.derivation` by `@[csimp]` (the post-(B) re-profile's candidate) | no | none, by the theorem (as (B)) | 150–250 lines | `Frac.derivation` 43% on both `FQ 13`/`15` profiles (38–40% on R-3.2.3-108 before) |
| R1 | the root finder's search order: start `fastPoint`'s grid search at a point with every coordinate nonzero | **yes**: R-D14b (ADR 0051 v3.10) and R-S19's proof | the lucky point can change, so the order of the roots and the form of a log part can change (not the kind of answer); a rule-14 check | 20–60 lines + R-S19's proof adjusted | **hypothesis, not verified:** the grid is walked from `j = 0` (all coordinates 0) in base `B`, so with 11 coordinates every point before `B¹⁰` has a zero coordinate, where a leading coefficient that is a product of parameters vanishes. To check first (count the points tried on R-3.2.2-325) |
| — | R-3.1.4-382 (the Liouvillian check) and R-3.4-596's interpolated resultant | — | — | — | R-3.4-596 is 100% `SP.gcd` under the interpolation, so D1 applies there; R-3.1.4-382 is division over `FQ` coefficients (`SP.gcd` 10%), not addressed by any fix here |

**Not proposed:** (C) lazy `FQ` normalization (declined 2026-12-10; it changes observable representatives), (E), (H).

#### Recommendation

1. **D1**: largest measured gain, smallest change, no proofs; its cost is a sign-off on a P-D8 body change and the full
   `repCanon` comparison. First build step: the prototype in a scratch build (177 modules depend on `Risch.FF.Poly`, a
   heavy rebuild, so not done in this light-only scoping), then the 73 re-run to see how many now finish, and the
   comparison.
2. **B″** then **G1** for `FQ 13`/`15`, measured after D1 (D1 also touches them: `SP.gcd` 10%, `FQpair` 30%).
3. **R1** only after checking its hypothesis; it is a signed-definition change for one entry of the 11 sampled.
4. For U5: the many-parameter Rubi shapes (`(a + b x)^m (c + d x)^n` with logs) are group 1; D1 is aimed at them.

### FQ performance: D1 built (2026-12-17; branch `fq-d1`)

The lead (2026-12-16), verbatim:

> Build D1 as a P-D8 body change, starting with the scratch prototype. Correctness condition: use the modular "gcd is
> 1" shortcut only when the evaluation point and prime preserve the leading coefficients (and degrees) in the main
> variable; otherwise fall back to the current algorithm. Test that fallback with a constructed unlucky case. Then
> rerun the 73 entries and the full repCanon comparison (results must be identical). B″ and G1 after D1's end-to-end
> numbers; R1 only after its hypothesis is checked. Hold adr65-approxf for your next gate as planned.

#### The change (`Risch/FF/Poly.lean`, ADR 0047 P-D8; no proof touched)

In `SP.gcd`'s equal-level branch, after the contents and primitive parts: `if coprimeModB v px py then mul g0 one else
mul g0 (prs f v px py)`. `coprimeModB` evaluates every variable but `v` at a fixed point (`ptMod`) mod the prime
`modP = 2³¹ − 1`, and fires only if (a) the image of each leading coefficient in `v` is nonzero (the lead's condition:
the point and the prime keep both degrees) and (b) the dense image gcd over `ℤ/modP` is a nonzero constant. Then
`px`, `py` have no common factor of positive degree in `v` (a common factor's leading coefficient divides both leading
coefficients, so its image keeps its degree and would divide both images), so `prs` would return `one`: the branch
returns what the code before D1 returns. In every other case (an unlucky point or prime, a shared image root, a
non-trivial gcd) it falls back to `prs` unchanged.

Two cost fixes came from end-to-end measurement (below), neither changing any result: the divisor is made monic once
per Euclid step (`monicModP`), and an exact pre-check skips the test when both arguments are divisible by `v`
(`lowExp`): then `v` divides both images and the test cannot fire. Sizes: `Poly.lean` +79 lines, `Test/FQGcdD1.lean`
161 lines (31 `#guard`s), the mutation spec 72 lines.

#### Tests (`Test/FQGcdD1.lean`; imports `Risch.FF.Poly` only)

- Lucky: `c₁ + c₀`, `c₁ + 2` (fires, gcd `1`); a common factor `(c₁ + c₀)(c₁ + 2)`, `(c₁ + c₀)(c₁ + 3)` (no fire,
  gcd `c₁ + c₀`).
- **Constructed unlucky cases (the fallback):** each built around a common factor `G` whose image is the constant `1`,
  so a test without the leading-coefficient guard would answer `1` where the gcd is `G` (and the guard file shows the
  bare image gcd is `1` there):
  (1) `G1 = (c₀ − a₀)c₁ + 1`, `a₀ = ptMod 0`: the leading coefficient vanishes at the point;
  (2) `G2 = modP·c₁ + 1`: it vanishes mod the prime;
  each paired as `G·(c₁ + 2)`, `G·(c₁ + 3)`: no fire, gcd `G`.
  (3) coprime inputs whose images share a root (`c₁ − c₀`, `c₁ − a₀`): no fire, gcd `1`. (4) one side unlucky only,
  both orders.
- The pre-check: `c₁³`, `c₁⁵` (skipped, gcd `c₁³`); `c₁(c₁ + 1)`, `c₁ + 2` (fires, both orders); `c₁(c₁ + 1)`,
  `c₁(c₁ + 2)` (gcd `c₁`).
- 24 pairs captured from corpus runs (R-3.3-493, R-3.2.1-130; 12 with a non-trivial gcd, 12 coprime): `gcd` equals the
  result recorded from the code before D1; the test fires on some of them and not on others.

#### Mutation table (`notes/decisions/0051D1-mutants.json`)

`python3 scripts/mutate_common.py notes/decisions/0051D1-mutants.json --strict-listings`, exit 0:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (7.6 s, peak 2875 MB)
M1 both leading-coefficient guards dropped: 6 #guard failures, 0 other errors -> caught
M2 x's guard dropped (y's kept): 1 #guard failures, 0 other errors -> caught
M3 y's guard dropped (x's kept): 1 #guard failures, 0 other errors -> caught
M4 the test always fires: 6 #guard failures, 0 other errors -> caught
M5 the test never fires (D1 off): survives (equivalent: D1 changes no output, only time)
M6 the remainder keeps its top coefficient: survives (equivalent: dropWhile removes it at the next step)
M7 evaluation ignores exponents: 9 #guard failures, 0 other errors -> caught
M8 'at most one coefficient' for 'constant': survives (equivalent: gcdLen 0 is impossible under the guards)
M9 the divisor is not made monic: 4 #guard failures, 0 other errors -> caught
M10 the pre-check skips when either side is divisible by v: 3 #guard failures, 0 other errors -> caught
M11 the pre-check dropped: survives (equivalent: performance only, the test cannot fire there)
summary: 7 caught, 4 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
```

#### End-to-end results (final code `687e3a57`; correctness runs, light, no lock, unless marked)

- **The full `repCanon` comparison (P29, as for (A)/(B)):** the 9 standard inputs (t_A8, t_B3, t_E2, t_B4, t_B2,
  R-3.1.5-69, R-3.5-28, R-3.3-1191, R-3.2.3-108), phases `cert` and `run`, old build (`main`'s FF code) against
  `fq-d1`: **18 of 18 outputs identical** (length and hash of the full output), every run exit 0.
- **The 1,443 entries the scope count answered** (`notes/findings/2026-12-explog-scope-count.tsv`): `runE`,
  `noLedgerB` and `noWitB` **identical on 1,443 of 1,443**.
- **The 73 timeouts**, `runE` alone at 300 s: **13 finish** (60 still time out); **7 of them time out on the old
  build at 300 s too** (real gains), the other 6 were timeouts only at the count's 30 s limit for `FQ ≥ 10`. Each was also run on the old build
  at 300 s (the scope count gave `FQ ≥ 10` only 30 s):

| entry | `FQ` | old build, 300 s | D1 | answer (same where both finish) |
|---|---|---|---|---|
| R-3.2.1-142 | 9 | timeout | 22.4 s | abs notElementary |
| R-3.2.1-162 | 9 | timeout | 62.9 s | abs notElementary |
| R-3.2.1-303 | 7 | timeout | 116.8 s | abs integral |
| R-3.2.2-269 | 9 | timeout | 257.0 s | abs integral |
| R-3.2.2-313 | 9 | timeout | 218.7 s | abs integral |
| R-3.2.3-163 | 7 | timeout | 21.4 s | abs notElementary |
| R-3.2.3-164 | 7 | timeout | 20.4 s | abs notElementary |
| R-3.2.3-61 | 10 | 27.0 s | 12.8 s | gen integral |
| R-3.3-1131 | 10 | 31.6 s | 51.5 s | gen notElementary |
| R-3.3-1132 | 10 | 41.2 s | 65.2 s | gen notElementary |
| R-3.2.3-105 | 15 | 240.3 s | 229.3 s | gen notElementary |
| R-3.2.3-106 | 15 | 233.6 s | 221.3 s | gen notElementary |
| R-3.2.3-108 | 15 | 213.6 s | 219.7 s | gen notElementary |

  (The old build's times come from separate light runs (2026-12-16 and -17); light-slice
  times vary by tens of percent with other sessions' light jobs, so they are not measurements.) The newly answered
  entries were timeouts, not answers: no answer flips (rule 14).
- **Timing measurement** (`flock ~/scratch/ci-local/lock`, old then new, full `explogcount` run): R-3.1.4-98
  116.2 → 117.4 s, R-3.1.4-109 129.9 → 131.4 s, R-3.5-180 151.6 → 49.2 s, R-3.2.1-142 378.1 → 21.1 s.
  **History of the two cost fixes:** the first version made R-3.1.4-98 and -109 28–30% slower (115.3 → 147.8 s,
  130.2 → 169.7 s, under the lock). A gdb profile put 24% of R-3.1.4-98's samples in the test (against 3.6% for
  `SP.prs` on the old build); a breakpoint capture found its calls were all monomials `v^d` against `v^d` (60,000
  calls in 6 s). Hoisting the inversion alone did not help (146.3 s, 165.9 s); the pre-check did.

#### What D1 does not reach

R-3.2.1-130 still times out end to end: the scoping's 274.7 s → 37.8 s was its captured gcd calls only. The remaining
60 are for B″ and G1 (`FQ 13`/`15`, the builder's `gcdU` over `Frac`), D2 (the non-coprime gcds) and R1 (to be checked
first), measured next.

#### Why D1 needed no proof change (the lead's question, 2026-12-17)

The case is (a): **every output of `SP.gcd` is checked before anything proved relies on it.** (It is not (c): no
`@[csimp]` covers it.) Nothing is proved about `SP.gcd` itself (P-D8), and only two definitions call it, both
untrusted helpers whose outputs are checked:

- **`Risch.FF.FQpair.gcdK`** (`Risch/FF/Field.lean`, F-D4) is used by `simp`, `mul` and `add`. Its candidate must
  pass `accept` (`wfB`, `bdB`), and every division by it must pass `checkedDiv` (`g · q − a` is zero). Any failed
  check gives the plain operation. `simp_value`, `mul_value` and `add_value` hold for every candidate that passes the
  checks. `FQ k` is a quotient, so a non-maximal gcd (for example a wrong "1") only leaves a larger representative
  of the same class. That costs time, never meaning.
- **`canonFastF`** (`Risch/FF/CanonDefs.lean`, A2-D5) is the untrusted fast path of `canon`. Its result is accepted
  only if `okCanon` holds, and `okCanon` includes `CopCert.check` on `[n, d]`, which is sound by
  `CopCert.check_sound`. A wrong "1" leaves a pair that is not coprime. No certificate for it passes the check, so
  `canonWith` takes the fallback search. `canonWith_eq` (A2-S6) proves the result **does not depend on the fast
  producer at all**, so `repCanon` is unchanged whatever `SP.gcd` returns. This is why the 18/18 and 1,443/1,443
  comparisons above had to come out identical.

A false "1" was already a possible output before D1: an exhausted fuel returns `1` (P-D8). The degenerate row
`canonWith (canonFastF 0 4096) x24` in `Test/FFCanonRun.lean` runs canon with the gcd's fuel at 0 and checks the
canonical pair. The proofs were not edited, and the merged build checked them with D1's body in place. A bug in
D1's test can therefore cost time, but it cannot produce a wrong verdict.

#### B″ and G1 parked (the lead, 2026-12-17)

The lead asked whether any user would notice the remaining FQ timeouts before B″ is built. The answer is no, so B″
and G1 are parked in favour of gate throughput (`notes/research/2026-12-17-gate-throughput-scope.md`). The
assessment:

- **None of the 60 is a likely first try.** All 60 are Rubi's fully parameterized forms, with 5 to 15 symbolic
  constants. The textbook benchmark (`corpus/textbook.json`, 71 inputs) has no symbolic constants. The tool
  cannot be given any before U5: it refuses them with a plain message.
- **Few constants are fast.** In the scope count, every entry with at most 4 constants is answered (300 of 300), and
  90% of them within 2.3 s.
- **The benchmark is fast.** `certirisch` built at `29f6f106`, timed under the lock: all 71 inputs answer within
  0.61 s (median 0.07 s; 66 answered, 5 not reachable).
- **A slowdown found on the way, not in FQ** (known debt 53): numeric versions of the slow Rubi shapes are slow over
  ℚ. For example, ∫ log(x)/xⁿ takes 0.2, 3.6, 15.4 and 65.5 s for n = 4, 6, 7, 8, and times out (120 s) at n = 9.
  B″ and G1 do not reach it.

### FQ performance: R1's hypothesis checked: refuted as stated (2026-12-17; read-only, scratch only)

Scoping 2 sized R1 (start `fastPoint`'s grid search at a point with every coordinate nonzero) on an unverified
hypothesis: the grid is walked from `j = 0`, so early points have zero coordinates, "where a leading coefficient that is
a product of parameters vanishes". The lead (2026-12-16): "R1 only after its hypothesis is checked."

**Method.** gdb breakpoints on R-3.2.2-325 (`FQ 10`, `runE` alone, `main`'s build, correctness run, no lock;
`~/scratch/fqperf2/capfp.py`, `capfp2.py`): on `fastPoint`'s search closure (its fixed arguments `k`, `B`, the
polynomial, and `j`), and on the `gcdMonic` that `luckyB` (R-D10) calls only after the degree and leading-coefficient
checks pass.

**Findings.**
- 18 `fastPoint` calls. 17 have a grid side `B` of 1 or 2 and accept their first point. One (`k + 1 = 11` coordinates,
  `B = 7`) runs `j = 0, 1, …` with no lucky point: 48,489 points in 150 s under gdb, none accepted. The walk part of
  the hypothesis holds: for `j < 7⁶` coordinates 6–10 are all `zig 0 = 0`, and the first grid point with no zero
  coordinate is `j = Σᵢ₌₀¹⁰ 7ⁱ ≈ 3.3·10⁸`.
- **The leading-coefficient part does not hold.** `gcdMonic` is reached at 48,488 of the 48,489 points: the
  specialization keeps its degree and its leading coefficient is nonzero there. The points fail the squarefree test
  (`gcd(S̃ₐ, S̃ₐ′) ≠ 1`): at these points the specialization has a repeated root.

**Consequence for R1.** Not proposed as sized. Whether points with every coordinate nonzero are squarefree is not known
from this; the discriminant `Res(S̃, S̃′)` vanishing on the coordinate hyperplanes would explain it, but is not checked.
Checking it needs the polynomial `S̃` itself (decoding the `CMvPolynomial` from memory, or a scratch replay), before any
change to R-D14b is proposed.
