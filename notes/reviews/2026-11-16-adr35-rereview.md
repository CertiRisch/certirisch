# Review note: ADR 0035 draft v2, targeted re-review (2026-11-16)

The targeted re-review of ADR 0035 draft v2 (`f65856f5`), run as a top-level session briefed by the
lead. For a top-level review, REPORT.md is the canonical copy (CLAUDE.md rule 10). It is copied below
verbatim between the two `---` separators. The provenance check and the resolutions (draft v3) follow
the copy. The lead signed off GI5-D3 (the reshaped run) on this review.

---

# Re-review: ADR 0035 draft v2 (GI5a, rational residues on general curves)

Targeted re-review, 2026-11-16, of `f65856f5` (branch `adr35-gi5a`). Read-only (rule 10): no repo
files changed. Worktree `~/scratch/wt-review-adr35v2` (detached at `f65856f5`, removed at the end);
scratch `~/scratch/review-adr35v2/` (copies of the draft's files in `src/`, the reviewer's
experiments in `src/Rev3.lean`, logs `run*.out`, `run*.time`, `mutate.log`, `fs.out`,
`pcert.out`).

Read: the ADR's v2 sections (the brief, Changes in v2, Decisions, Definitions, Statements,
statement-level controls, Shape, the checklist, the estimate, follow-ups); Appendices A and B (the
diff against v1's Draft, the new controls in `Ctl35.lean`); `0035-mutants.json`; the first review
with its resolutions (`notes/reviews/2026-11-16-adr35.md`); ADR 0032's `rischGC`, `checkCurveG`,
`checkCurveG_supp`, `GReal.Fam`, `DPlace`, `IsExpansion`; `py/pcert.py`'s self-test; CLAUDE.md.

## Verdict

**Sign off GI5-D3 (the reshaped run) and the H-2 routing; do not sign off GI5-S7 as stated.**

- **H-2 is resolved.** v1's partial-log-part forgeries and P7's steerable reason now all give
  `logPartUnproved`, whatever the remainder witnesses (machine-checked below). The run is a sound
  provenance body.
- **H-1 is resolved in intent, but GI5-S7's clause (ii) is false as stated** (H-1 below):
  `DPlace` is an embedding, not a place, so a reparametrized copy of a place through a listed witness
  goes "through no listed witness" and keeps a nonzero residue. The fix is a restatement; the
  clause (i) and the R5' control are right.
- One medium gap (M-1): no statement characterizes `remainder r`, so the failure-site row "a
  refusal reason steered by the producer" is excluded by a body equation only.

## Findings, by severity

### H-1 (high). GI5-S7 (ii) is false as stated: a reparametrized place through a listed witness is "through no listed witness" and has a nonzero residue

- **The statement** (`rischGC5_unproved`, clause (ii)):
  `∀ p : DPlace Ck L, (∀ A ∈ s.idx, ¬ R.Through s A p) → p.res R.gVal = 0`.
- **Why it fails.**
  - `DPlace` (`Risch/GCInt/Family.lean:32`) is any ring hom `φ : L →+* Ck⸨t⸩` with `φ_C` and a
    `w ≠ 0` such that `ld (φ z) = φ (z′) * w`. It is an embedding, with no normalization of `t`.
  - `R.Through s A p` asks that `p.φ ∘ R.toFF` be **literally** `lmap θ ∘ ε`. Here `ε` must satisfy
    `IsExpansion`, which pins `ε(x) = w.xSeries` exactly (`Risch/GC/Places/Defs.lean:176`).
- **Counterexample: P7**, an honest `logPartUnproved` (`1/x` on the Picard curve).
  1. Take `p` through the witness at `p01`; `exists_witnessedPlace` gives one. Then
     `p.res (1/x) = 1`, by GI5-S7 (i) itself with `D(p01) = 1` and `N = 1`.
  2. Let `σ : Ck⸨t⸩ →+* Ck⸨t⸩` be `F(t) ↦ F(t²)`. It is a ring hom fixing constants
     (`HahnSeries.embDomain` along `n ↦ 2n`).
  3. Set `p' := ⟨σ ∘ p.φ, _, 2t·σ(p.w), _, _⟩`. Then
     `ld(σ(φ z)) = 2t·σ(ld(φ z)) = 2t·σ(φ(z′)·w) = σ(φ(z′))·(2t·σ(w))`. So `p'` is a `DPlace`.
  4. `p'.res z = [t⁻¹](σ(φ z·w)·2t) = 2·[t⁻²]σ(φ z·w) = 2·p.res z`. So `p'.res (1/x) = 2 ≠ 0`.
  5. `p'.φ(x) = σ(w.xSeries)` has `x − 0` of order `2`, not `1`. No `θ` and no listed witness
     (finite or over `∞`) gives `IsExpansion`'s `x`-series, so `p'` is through no listed witness.
  6. So (ii) fails, on the corpus's main `logPartUnproved` case and on every `logPartUnproved D`
     with `D ≠ 0`.
  - (Argued, not machine-checked: building `p'` in Lean needs a realization. The computation is
    elementary.)
- **The proof sketch's false step:** "fibre completeness … shows that `p` goes through one of that
  fibre's witnesses". Counting sheets (`checkFibre`) identifies `p`'s *valuation* with a witnessed
  place's. It cannot identify the embedding `p.φ` with the witness's expansion.
- **(iii) is true but out of reach of the sketch.** By the computation above, every residue at a
  `DPlace` is `k·res_P` for an integer `k ≥ 1`, so it is still rational. But proving that is
  residue invariance under reparametrization, i.e. follow-up F-1 at every place, not GI5-S1.
- **(i) is right**, and so is the R5' control: under mutant R1, (ii) fails at the *literal*
  witnessed places over `x = 0` too.
- **ADR 0032's family avoided this.** `GReal.Fam` takes every `DPlace` with `NN (p.φ x)`, and its
  residue claims there are all `0`, which is invariant. GI5-S6 is also unaffected: its `∀` is over
  `ThroughAt` places, and its `∃` gives a literal one.
- **Fix:** restate (ii) and (iii) without literal identity of embeddings. Either option is enough for
  G5's obligation (`PessTorsion D → ¬ elementary` needs `D` on one witnessed place per geometric
  place, plus no residue over unlisted fibres):
  - **(a)** (ii′) at every `p` with `NN (p.φ R.x)` and `p.φ(π(x))` of order `0` for every listed
    finite fibre `π`, `p.res g = 0` (places over no listed fibre; a valuation argument through
    `supported`, `checkMaxAt`). Plus (ii″) every place over a listed fibre or over `∞` has, for some
    listed `A`, the valuation of a place through `A`'s witness (fibre completeness). Plus (iii)
    restricted to places through a listed witness.
  - **(b)** keep (ii)/(iii) for all `DPlace`s and prove the invariance lemma (`res_{σ∘φ} = k·res_φ`
    for a substitution of order `k`). That is F-1 brought into GI5a; it belongs in T3's scope and the
    estimate.
  - I recommend (a).
- **Follow-on corrections.**
  - The failure-site row "a residue hidden at a pole off the listed fibres" cites clause (ii); after
    the fix it cites (ii′).
  - The statement-level control row for S7 (ii) says (ii) "fails" under R1; it also fails without
    R1. After the fix, R5' shows (ii′) failing under R1: the places over `x = 0` are over an unlisted
    fibre.
  - Add a T1 note: S7 is the second statement in this ADR whose hypotheses depend on what a
    `DPlace` is (S9b is the first, through F-1).

### M-1 (medium). No statement characterizes `remainder r`; the row "a refusal reason steered by the producer" is excluded by a body equation only

- **What v2 shows correctly.** An incomplete log part can never reach `remainder r`: `charLog = true`
  needs `checkPrin` in full (`(u) = m` exactly, by ADR 0029's `prin_sound`), together with
  `ρ = Σ a·m` at every listed place. That makes the log part remove every residue at the listed
  places, and `supported` covers the rest.
  - My experiments confirm it: three partial-log-part forgeries, a doubled divisor making the
    identity hold, and P7 with an honest Hermite witness all give `logPartUnproved`, `run2.out`.
- **But no statement says so.**
  - GI5-S5 pins `remainder r ↔ … ∧ charLog = true`, which is a body equation.
  - GI5-S7 characterizes `D` only on `logPartUnproved`.
  - The failure-site row cites `rischGC5_iff, charLog`, so it is excluded by names, the pattern of
    v1's H-1 and the P10c finding.
- **Why it matters.** §Shape maps `remainder r` to a front-end refusal with **no cited question**.
  That is honest only if the log part was complete. A mutant or later change that let an incomplete
  log part reach `remainder` would silently drop G5's question. Today only `#guard`s (X6b) would
  catch it.
- **Fix:** a statement GI5-S7b for `remainder r`: in every realization, at every place `p` through a
  listed witness, `p.res g = Σ aₜ·ord_p(uₜ)`. So `g₁ = g − logPart` has no residue at the witnessed
  places, and none off the listed fibres (H-1's (ii′)): the log part is complete.
  - It uses ADR 0029's `prin_sound`, GI5-S1 and `DPlace.res_logDeriv`, about +100–200 lines.
  - Cite it in the row.

### L-1 (low). Answers carry the unchecked divisor `m`

- `integral c ts` and `notElementary c ts` return `ts`, and each term's `m` is no longer checked on
  an answer path. L9 answers `integral/1` carrying `m = (x)` for `u = y − 1`.
- The meaning (`Holds`) does not read `m`, so nothing is false.
- But S3 or a consumer that presents `m` as "the divisor of `u`" would present a forged value
  (rule 9c: an output carries only checked witnesses).
- **Fix:** state in GI5-D3's docstring and §Shape that `m` is unchecked in answers and is not to be
  presented, or strip it from the answer: return `(a, pc)`.

### L-2 (low). Stale or mislabelled text

- **§Shape, "positives checked":** it still says the identity is checked by "`checkPrin`". v2 checks
  `checkInv` on the answer path.
- **§Shape, "negatives checked":** "with the whole log part checked" should read: the remainder's
  `checkNil`/`checkResInf` pass, so the log part removes every residue.
- **Checklist 3, the `remainder r` row:** it calls L9b "an incomplete log part". L9b's log part is
  complete (L9's `u = y − 1` with `a = 1` integrates `g`); only its `m` is wrong. It shows that the
  *orders* route a complete part to `logPartUnproved`. The incomplete examples are P7, L8 and this
  review's half-log forgeries.
- **§Stages:** the "Correction (review M-1)" paragraph is inserted in the middle of the estimate
  table, so the table's last row ("tests … lemma-map rows") renders as a stray line. The total
  (2,350–4,100) does add up.

### Info

- **H-2's run (GI5-D3), re-sign-off: yes.**
  - The body matches the brief:
    - answers gate on `checkInv` and `run₁` only;
    - `charLog` is consulted only on refusals;
    - `readRes`, `firstIrr` and `D` stay in the run.
  - `inv = false → unproved` without `charLog` is consistent, since `charLog = true` implies every
    `checkInv`.
  - GI5-S5 matches the body clause by clause. I checked all seven:
    - the `logPartUnproved` clause's second disjunct omits `inv = true`, which is harmless: when
      `inv = false` the first disjunct holds;
    - the `integral` and `notElementary` clauses have both disjuncts.
- **Is the refusal reason producer-independent where it matters? Yes.**
  - An incomplete log part always gives `logPartUnproved D`. `D` is a function of `g` (S7 (i)), and
    of `s`'s indexing.
  - For a complete log part the producer can choose `remainder r` or `logPartUnproved` (a wrong `m`
    or inverse; L9b and its twin). Both are honest: `D` is still `N·`(`g`'s residue divisor), and
    G5 would find it torsion. This is only a loss of information, and it is documented by L9b.
- **M-2 resolved.**
  - GI5-S5 is exhaustive.
  - GI5-S3b is the right corollary. Its proof needs `uₜ ≠ 0` from `Holds`, and that is in `Holds`.
- **L-1 of v1 resolved.**
  - **S9a without `hb`:** the proof is right. `ord_p W = res_p(N·v′) = 0` holds at every
    `DPlace`, consistently with the counterexample above (both sides scale by `k`).
  - **S9b's `hb` narrowed to `s.inf.places`:** right. `GReal.Fam` reads exactly `c.s.inf.places`
    and `inp.C` (`Risch/GCInt/Fam.lean:33`).
- **K2 as equivalent: right.**
  - `rischGC` checks `checkCurveG` first (`Defs.lean:290`), so `residueFinite` and
    `residueAtInfinity` are reached only after it passed on the same `c`.
  - `checkCurveG` contains `checkSupp inp.C c.B c.mc c.Bi c.mci c.s` verbatim (`Defs.lean:183`;
    `checkCurveG_supp`, `Fam.lean:50`).
  - GI5-S2 has `hc : checkCurveG inp c = true`.
  - Keeping the conjunct, so that `checkPrin` contains `checkInv` conjunct by conjunct, is a
    reasonable choice.
- **L-2 of v1 resolved:** both `p % 0` guards are in `Ctl35.lean`. R5 is caught (harness, below).
- **L-3 of v1 resolved.**
  - `pcert.py`'s self-test has 5 comparison controls, each rejecting exactly its perturbed field.
  - It covers all 14 honest `PCert`s. I checked the 6 new transcriptions (C2, C4, S1, L5, L6, PC1)
    against the Lean literals in `Tests.lean` and `Ctl35.lean`: identical.
  - 86 `ok` lines, exit 0.
- **L-4 and L-5 of v1 resolved.**
- **The L9 expectation change is right.**
  - `integral/1` is true: `Holds` reads `u ≠ 0` and the identity, not `m`.
  - It is recorded with old value, new value and reason (rule 14).
  - It is not an `integral`/`notElementary` flip.
- **R5' is the permanent control:** guarded `readResNS … = some ([[0]], [-3])`, and `readRes`
  refuses.

## Re-measurement

| check | result |
|---|---|
| ADR's three `lean` blocks vs `~/scratch/adr35/{Draft,Tests,Ctl35}.lean`; `mutants.json` vs `~/scratch/adr35/mutants.json` | all identical |
| `./assemble.sh Ctl35.lean` vs `~/scratch/adr35/All.lean` | identical |
| `prod35.py` regenerated `Data35.lean` | byte-identical |
| draft + tests + controls (+ `Rev3.lean`) under `lake env lean`, nice 19 | exit 0; 12 `sorry` warnings, no errors; 118 + 7 `#guard`s pass; 1:35 wall (with the harness running alongside); max RSS 4,413,968 kB = 4,311 MB |
| `pcert.py` self-test (copy of `~/scratch/adr35/py`) | `pcert self-test passed`, 86 `ok`, exit 0 |
| `check_failure_sites.py … --section "7. Failure-site table" --draft src/Draft.lean` | 18 rows, exit 0 (two rows rest on clauses criticized in H-1 and M-1) |
| shared mutation harness on the v2 spec (paths pointed at this review's identical copies), nice 19 | BASE clean; **60 caught, 1 equivalent (K2), 0 required, 0 unexplained survivors, exit 0**; the 61 per-mutant lines are identical to the author's `mutate4.log` (`diff`); R1 caught (2 guards), R5 caught (1 guard) |

**Reviewer experiments** (`src/Rev3.lean`, all `#guard`s pass, `run2.out`):

```
CEhalf 3 [E,0,0] / 1 [0,0,0] / 0 [1,0,0]   (½·log x for 1/x + 1/y, honest remainder Hermite witness)
    → "unproved [[1, 1], [0]] [-3]"  ×3     (v1's literal split: remainder residueFinite)
CEhalf2  (the same with m = 2·(x), so ρ = a·m holds)  → "unproved [[1, 1], [0]] [-3]"; charLog false
P7 with the draft's / an honest remainder witness      → the same reason ("unproved …"); v1 split: hermiteRejected vs residueFinite
P4 (honest)                                            → "notElementary/1"
```

## Answers to the brief

1. **H-2.**
   - The refusal reason is producer-independent where it matters: an incomplete log part always
     gives `logPartUnproved` (tested). A complete one may give either refusal, both honest.
   - `logPartUnproved` keeps its main exit (P7, F7 and v1's forgeries).
   - GI5-D2–D5 and the rewritten `rischGC5`: sign off as a provenance body.
   - Gap: `remainder r` has no semantic statement (M-1).
2. **H-1.**
   - S7 (i) ties `D` to `g`'s residues at the listed places.
   - (ii) as stated is false: reparametrized `DPlace`s (H-1). With (ii′), a G5 fed `D` cannot
     produce a false `notElementary`.
   - The R5' control is right and permanent.
3. **M-2:** the clauses and S3b are right. **The S9a/S9b split and the narrowed `hb`:** right.
4. **Item 4.**
   - K2 equivalent: right.
   - L-2: R5 is caught.
   - L-3: 5 controls, 14 certificates.
   - L-4, L-5: fixed.
   - L9: correct and recorded.
5. **Re-runs:** tests pass (118 guards); failure-site check 18 rows, exit 0; mutation harness:
   60 caught, K2 equivalent, exit 0; the table is identical to the ADR's.

---

## Provenance check (2026-11-16)

- **The reviewer was a top-level session,** `10b3ac0b-8ae5-414e-b341-5d639f58e756` (project
  `-home-claude-risch`; the session of the first review, continued). It is not a sub-agent: all 674
  transcript records have `isSidechain` absent or `false`.
- **Checked by script** (`~/scratch/adr35/prov35v2.py`: `prov35.py` with the paths changed to
  `review-adr35v2`):
  - **Two tool calls write `~/scratch/review-adr35v2/REPORT.md`:** a `Write` at
    2026-11-16T22:54:54.065Z (UTC), and a `Bash` heredoc at 2026-11-17T00:13:30.678Z that fills the
    mutation row by text replacement. The script also lists a `Bash` call at 00:13:33.023Z that only
    reads the file (`cat`); it writes nothing.
  - Replaying the writes in order (the heredoc's Python run on the replayed copy) gives the file
    exactly (`replayed == file: True`).
  - The session's final message (2026-11-17T00:14:20.151Z, 15,441 characters) contains the file
    (whitespace-normalized: `True`).
- **The copy above is the file:** the text between the first two `---` separators is identical to
  REPORT.md (sha256 `01052110c613aa97…`; checked by script when this note was written).
- **No repo changes by the reviewer:** the report says so; its worktree `~/scratch/wt-review-adr35v2`
  is no longer in `git worktree list`.

## Resolutions (draft v3, 2026-11-16; the lead's brief)

The lead's brief for v3 is quoted in the ADR (§"The lead's brief for v3"). **GI5-D3 (v2's reshaped
run) is signed off** (the lead, on this review). v3 changes the signed-off run in one place only, as
L-1 directs: the answers carry `c5.logs.map LogTerm.out`.

| finding | resolution |
|---|---|
| **H-1** | GI5-S7 restated by option (a). (i) unchanged. **(ii′)** at every `p` with `NN (p.φ R.x)` and `(p.φ (R.vx fw.π)).order = 0` for every listed `fw ∈ s.fins`, `p.res R.gVal = 0`. **(ii″)** every `p` with `¬ NN (p.φ R.x)` or `0 < (p.φ (R.vx fw.π)).order` for a listed `fw` has a listed `A` and a `q` with `R.Through s A q` and `k ≥ 1` such that `(p.φ z).order = k·(q.φ z).order` for every `z : L`. **(iii)** rationality at places through a listed witness only. The failure-site row "a residue hidden at a pole off the listed fibres" cites (ii′) (and GI5-S7b); the statement-level control row is R5' against (ii′) (fails only under R1; v2's (ii) failed regardless); a row for (ii″) with a new machine-checked control FC1 (the Picard fibre `x` without `p0w` fails `checkFibre`). T1 note added: GI5-S7 is the second statement depending on what a `DPlace` is (S9b the first). F-1 now also covers option (b), not taken. The sketch of (ii″) records a risk: the valuation step (a valuation of `L` trivial on `Ck` is a multiple of a place's) may not be in Mathlib in this form |
| **M-1** | New **GI5-S7b** `rischGC5_remainder`: on `remainder r`, every `uₜ ≠ 0`; at every place through a listed witness `p.res R.gVal = Σ (aₜ : Ck)·(p.φ uₜ).order`; and (ii′). Cited in the rows "a residue hidden at a pole off the listed fibres", "a refusal reason steered by the producer", and the new row "a `remainder` refusal with an incomplete log part". Its statement-level control: P7, L8, L13 (machine-checked data, each routed to `logPartUnproved`). Estimate +100–200 lines; total 2,450–4,300 |
| **L-1** | Answers carry `(a, pc)` only: `GResult5.integral`/`notElementary` take `List (ℚ × PCert)`, built with the new `LogTerm.out` (GI5-D2). New control L9′: L9's answer and its twin `CEf1`'s carry the same terms while their `m`s differ; P2's answer carries `1/4`. New mutants O1 (coefficient `1`), O2 (default `PCert`) |
| **L-2** | §Shape's "positives checked" (`checkInv` and the remainder's checks) and "negatives checked" (the remainder's `checkNil`/`checkResInf` pass); checklist 3's `remainder r` row (L9b's log part is complete; the incomplete ones are P7, L8, L13, L13b, L14); the M-1 correction paragraph moved below the estimate table |
| **Experiments** (rule 9b) | The review's `Rev3.lean` forgeries are permanent controls in `Ctl35.lean`: L13 (`CEhalf`, three nilpotency witnesses), L13b (`CEhalf2`, with its `!charLog` guard), L14 (`CEp7h`), all `logPartUnproved` (guarded), and P4's `notElementary/1` |
| **Info** | Recorded; no change needed |

**Statements changed in v3:** GI5-S7 (option (a)); new GI5-S7b; GI5-S3b, S5, S8, S9a, S9b in the
answer's term type only. **Definitions changed:** GI5-D2 (`LogTerm.out`, new), GI5-D3 (`GResult5`'s
term type; the run's answers), GI5-D4 (`logPart`, `Holds`).

**Checklist re-run (v3):** 13 `sorry`s in the draft (statements only); 133 guards pass (57 tests, 76 controls; 103 s, max RSS 4,317 MB); `pcert.py` 86 checks, exit 0; failure-site check 20 rows, exit 0; the shared mutation harness on the v3 spec (63 mutants): 62 caught, 1 argued equivalent (K2), 0 required by a statement, 0 unexplained survivors, exit 0 (ADR §8; log `~/scratch/adr35/mutate5.log`).
