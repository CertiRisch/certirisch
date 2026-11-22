# Re-review: ADR 0052 draft v2 (targeted; the interface principle)

The report below is `~/scratch/review-adr52v2/REPORT.md` (2026-11-21), copied verbatim (CLAUDE.md
rule 10; for a top-level review, REPORT.md is the canonical copy). It re-reviews draft v2 at
`0dd3b166` (branch `adr52-alg-complete`).

**Decision (the lead, 2026-11-21):** draft v3 with the findings resolved as listed under
"Resolutions" below, then a short targeted check of those five items. Not yet signed off.

---

# Targeted re-review: ADR 0052 draft v2 (target theorem, `K`-generic foundation, F1; the interface principle)

**Reviewer:** an independent top-level session, 2026-11-21. Read-only (CLAUDE.md rules 6, 9,
9b, 9c, 10, 13); no repo file was changed. I did not write ADR 0052. I wrote the v1 review
(`notes/reviews/2026-11-21-adr52.md`), so this re-review also checks the consequences of my own
v1 proposals. One of them is the source of H-1 below.

**Reviewed:** `notes/decisions/0052-alg-complete.md` (draft v2) and
`notes/decisions/0052-mutants.json` at **`0dd3b166`**, the head of `adr52-alg-complete`: the
second v2 push, with the interface principle folded in.
- **The worktree:** a fresh detached `~/scratch/wt-review-adr52v2` at `0dd3b166` (now removed).
  `.lake/build` was copied from `~/scratch/wt-adr52` and `.lake/packages` symlinked. Capped
  `lake build Risch`: `Build completed successfully (4844 jobs)`.
- **The extracted copies:** Appendix A, Appendix B and the spec are byte-identical to the author's
  `~/scratch/adr52/v2/{Draft.lean,TestsBody.lean,mutants.json}`. Every run here uses the
  review's own copies in `~/scratch/review-adr52v2/`.
- **The memory cap:** every Lean compile ran under `nice -n 19 systemd-run --user --scope -q -p
  MemoryMax=16G -p MemorySwapMax=0`, with `-p OOMPolicy=continue` around the mutation harness.
- **The brief's counts are those of the first v2 push, `f7445b4e`:** 37 guards, mutation 17 + 12.
  The head adds the interface principle and has **40 guards and mutation 18 + 13**. I re-ran the
  head, and its numbers reproduce exactly (§5).

## Verdict

**Not ready for sign-off as drafted. One high finding and two medium ones, all in the
specification layer and all cheap to fix. F1 is unchanged and holds.**
- **H-1:** v2's refusal meanings, which come from my v1 L-2 proposal, force **every** run
  satisfying `CompleteOn S run`, for any `S` (the empty scope included), to decide whether `f` is
  irreducible over `ℚ(x)` on **all** inputs. Machine-checked. So W4 (3,500–9,000 lines) becomes a
  prerequisite of milestone 1. That contradicts the ADR's own later-obligations row ("each
  milestone decides `Valid` on its scope") and the agreed order.
- **M-1:** R2's enforcement, `#guard` on the run, is bypassed by `@[implemented_by]`. Lean then
  compiles and guards one function while `CompleteOn` is proved about another (a classical
  choice). Machine-checked; the axiom audit sees nothing.
- **M-2:** the interfaces do not fix what F2 must deliver.
  - `IrrCertSystem K W` is inhabited noncomputably for **every** field `K` (machine-checked).
    `FactorSystem K` is likewise, through Mathlib's UFD factorization (argued).
  - Decision 5's "computable producer" is not enforced at the interface level.
  - The deliverable over `NF P` must be a family in `P`.

**Resolved as proposed:** H-1, M-1–M-4, L-1, L-3 and L-4 of the v1 review. L-2 is resolved as
written, but with the side effect above (H-1). The informational items are recorded as later
obligations, except that the W4 row is now inaccurate (H-1).

**Reproduced exactly:**
- the compile: 40 guards, 0 failures;
- mutation: 18 caught + 13 proofs-on caught, `--strict-listings`, every verdict line identical
  to the ADR's;
- failure sites: 14 rows;
- R2's two noncomputable controls.

## Findings

### H-1. v2's refusal meanings force every `CompleteOn` run to decide `ℚ(x)`-irreducibility on all inputs (W4 before milestone 1)

**The cause.** A-D3 gives `.outOfScope` the meaning `inp.Valid`, and `.reducible` the meaning
`¬ Irreducible toPolyK`. `CompleteOn` requires both:
- `refused_of_invalid`, which is not scoped by `S`;
- `refused_meaning`.

Take an input with a valid curve shape (`C.Valid = true`) and `den ≠ 0`:
- **If `f` is reducible**, the input is invalid, so the run must refuse it. The only true reason
  is `.reducible`: `.outOfScope` claims validity, and the other two reasons are false.
- **If `f` is irreducible**, `.reducible` is false.

So the run answers `.refused .reducible` **exactly** on the reducible curves, for **every** scope
`S`.

**Machine-checked** (`a/Rev.lean`, axioms `[propext, Classical.choice, Quot.sound]`):
```lean
theorem completeOn_decides_irreducible (S) (run) (h : CompleteOn S run) (inp : AlgInput)
    (hc : inp.C.Valid = true) (hd : inp.den ≠ 0) :
    saysReducible (run inp) = true ↔ ¬ Irreducible inp.C.toPolyK
```
- `saysReducible` is a computable `match`.
- So a computable run complete on the **empty** scope is already a decision procedure for
  irreducibility over `ℚ(x)`.
- **Concretely:** the computable refuse-everything run `refuseComp` (`.invalidCurve`,
  `.zeroDenominator`, else `.outOfScope`) is refuted on `y² = 0`, a valid shape that is reducible
  over `ℚ(x)`:

  ```lean
  example : ¬ CompleteOn (fun _ => False) refuseComp
  ```

  The proof uses `ySq_reducible : ¬ Irreducible ySq.C.toPolyK`.
- **Appendix B already shows the symptom:** its refuse-everything run `refuseAll` must be
  `noncomputable`, precisely because it decides `Irreducible inp.C.toPolyK` classically.

**Why it matters:**
- The ADR's later-obligations row says "every milestone's run decides `Valid` on its scope"; for
  `yⁿ = T` that is Capelli. Under v2's meanings it must decide on **all** inputs.
- So W4 (the total curve-irreducibility certificate, 3,500–9,000 lines by the scoping report)
  precedes milestone 1, against the agreed order.
- In v1 a milestone could refuse inputs of unknown validity outside `S` with any reason.

**The source:** my v1 L-2 proposal ("`.outOfScope` only for valid inputs"), which the lead
adopted. I did not see this consequence then.

**Proposed:**
- `.outOfScope` means **`¬ S inp`**: `AlgRefuse.Meaning` takes `S`, and `CompleteOn` passes its
  own `S`. Keep the other three meanings.
- **The result:**
  - Within `S`, invalid inputs need a true validity reason, so a milestone decides `Valid` on its
    scope, as the obligations row says.
  - Outside `S` the run may refuse anything as `.outOfScope`.
  - At `S = ⊤`, `.outOfScope` is never true, so the final run decides `Valid` everywhere (W4, as
    scheduled).
- **The tests:**
  - The fix probe (`a/Rev.lean`: `MeaningS`, `refuseComp`) shows that the computable
    refuse-everything run then satisfies the meanings on the empty scope.
  - `completeOn_decides_irreducible`, restricted to `S`, becomes a regression test.
  - Update P11 and its pin.
- **An alternative** is `.outOfScope` meaning `C.Valid = true ∧ den ≠ 0`, with no claim of
  irreducibility. It gives the reason less content.

### M-1. R2's enforcement is bypassed by `@[implemented_by]`, and `#guard` on any input counts as "evaluating the run"

**The bypass.** R2 is enforced by `#guard`/`#eval` on the run, which Lean refuses for a
`noncomputable` def. But a computable-looking def can carry `@[implemented_by fakeImpl]`. Its
logical body may then be classical, and the compiler runs `fakeImpl` instead.

**Machine-checked** (`a/Rev.lean`, `a/RevAx.lean`):
- **The run:** `@[implemented_by fakeImpl] def runIB inp := choiceBody inp`. Here `choiceBody`
  is the classical refuse-everything run and `fakeImpl _ := .notElementary`. It compiles with no
  `noncomputable` error.
- **The guard runs the implementation:**
  - `#guard match runIB default with | .notElementary => true | _ => false` passes;
  - its negative control C1, `| .refused _ => true`, **fails**.
- **The kernel sees the body:** `∃ why, runIB default = .refused why` is proved. So the guard and
  the logic disagree on the same input.
- **`CompleteOn` is proved about the body:**
  `example : CompleteOn (fun _ => False) runIB`. The empty scope is used here only to keep the
  proof short; the point is R2.
- **The axiom audit sees nothing:** `#print axioms runIB` gives `[propext, Classical.choice,
  Quot.sound]`, the allowed set.
- **The ADR's own control is reproduced as C2:** a `#guard` on the noncomputable body itself
  fails to compile (`lean.dependsOnNoncomputable`).
- **Nothing in the repository forbids `implemented_by` or `@[extern]`.** A `grep` of `Risch/`,
  `scripts/` and `Test/` finds only a docstring in `Risch/FF/Poly.lean` saying that file uses
  none.

**The second gap:** "evaluates the run" is met by a guard on a trivial input, such as
`run default`, which is invalid and refused.

**Proposed:**
- **Strengthen R2:**
  - (a) no declaration in `Risch/` carries `@[implemented_by]` or `@[extern]`. A preflight scan,
    in the pattern of the `sorry` scan, is a trust-base change and needs sign-off. Speed-ups go
    through `@[csimp]`, which needs a proof, as decision 3 already says.
  - (b) the statement check's guards run the run on **valid in-scope inputs** with non-refused
    answers: at least one `integral` and one `notElementary` where the scope has them.
- (b) also gives R1 a non-emptiness witness (L-2).

### M-2. The interfaces leave computability and F2's deliverable unfixed

**What is right:**
- B-D1, with `produce` and `complete`, is the right contract.
- B-D2 (`FactorSystem K`) is the right shape: product, monic irreducible distinct factors,
  `e ≥ 1`, `g ≠ 0`.
- `factorSystemQ := ⟨factorQ, factorQ_spec⟩` type-checks, so F-S5 is B-D2's `spec` exactly.
- B-S1 and B-S2 are correctly pinned (`rfl`).

**Three gaps:**
1. **Noncomputable instances exist for every `K`.**
   - Machine-checked: `classicalIrr K : IrrCertSystem K Unit` (`check g _ := decide (Irreducible
     (toPoly g))` classically, `produce _ := ()`), for any `[Field K] [BEq K] [LawfulBEq K]`.
   - Argued, not compiled: Mathlib's `UniqueFactorizationMonoid.normalizedFactors` on
     `Polynomial K` gives a noncomputable `FactorSystem K` the same way.
   - So "F2 supplies `FactorSystem (NF P)`" is met trivially unless instances must be computable.
   - Decision 5 says "with a computable producer", but only R2 on the final instantiated run
     would catch it. M-1 shows R2's enforcement is bypassable, and a review of F2 alone would not
     see a run.
2. **The deliverable is a family.**
   - Constant fields come from the runs' `μ`, so F2 must deliver, computably in `P`, a
     `FactorSystem (NF P)` (and `IrrCertSystem`) for every `P` it is handed. A single instance is
     not enough.
   - It must also say how `NF P`'s `Field` instance arises, for example
     `[Fact (Irreducible (toPoly P))]` from a passing `checkIrrZ P c`.
3. **The interface principle is reviewer-enforced only.** "Consumers take the interface as a
   parameter" has no check.

**Proposed:**
- Extend R2 to interface instances: every instance is a computable `def`, `#guard`ed through
  the interface on real inputs, as Appendix B already does for ℚ, with (a) of M-1.
- State F2's obligation as
  `(P : PQ) → [Fact (Irreducible (toPoly P))] → FactorSystem (NF P)`, computable, with the same
  for `IrrCertSystem`.
- **Informational:** a computable `IrrCertSystem K Unit` follows from any `FactorSystem K`, with
  `check g _ := g != 0 && factor g == [(g, 1)]`; completeness for monic irreducible `g` comes by
  unique factorization. So F2's one hard obligation is `FactorSystem`; `IrrCertSystem` is for
  checked accelerators. The ADR could say so.

### L-1. A-D5's meaning hard-codes ℚ's implementation (`checkIrrZ`, `ZCert`), against decision 5

`AlgAntider.μcert : ZCert` and `Holds`' `checkIrrZ a.μ a.μcert = true` put ADR 0033's checker
into the signed-off target meaning. This is what my v1 M-1 proposed, and the lead adopted it. Since
decision 5, though, the target depends on one implementation:
- swapping in another verified ℚ irreducibility service changes the answer type;
- any change to `checkIrrZ` (frozen today by T4) changes the headline's meaning.

`Holds` is a `Prop`, so a semantic clause loses nothing.

**Proposed:** require `(toPoly a.μ).Monic ∧ Irreducible (toPoly a.μ)` in `Holds` directly. Then:
- A-S4 becomes immediate;
- the `μ = 0` example becomes "0 is not irreducible";
- `μcert` may stay as unchecked provenance, or be dropped.

A computable run still finds `μ`'s irreducibility through `IrrCertSystem ℚ`. If the certificate
is kept for checkability, take it through `IrrCertSystem` rather than `checkIrrZ`.

### L-2. R1 admits scopes disjoint from `Valid` (the empty scope in disguise)

R1 forbids scopes that refer to a run, producer or oracle. `S := fun inp => inp.den = 0` obeys
R1, yet `CompleteOn S run` then says no more than `CompleteOn ∅ run`.

**Proposed:** each milestone exhibits valid inputs in `S` that its run answers (M-1 (b)), and its
review checks that `S` contains the class it names.

### Informational

- **A-S4 is true as stated:** `checkIrrZ` tests `m.leadingCoeff == 1 && 1 ≤ n` first
  (`Risch/NumField/Defs.lean:113`), and `irreducible_of_checkIrrZ` gives irreducibility.
  `checkIrrZ_zero` is `rfl`.
- **L-3 is resolved, and the reuse is now direct.** `zcertAt` returns `⟨D, [⟨p, ls, mf.rabin⟩], k,
  ls⟩`, the shape `checkLift_of` concludes about (`⟨p, ls.map coeffList, rabin⟩`), and the guard
  `c.pats.map (·.facs) == [c.lifts]` pins it.
  - F1b must still show that `henselAll`'s output is `coeffList` of monic `ℤ[X]` polynomials
    (trimmed by `ztrim`).
  - The Rabin witnesses stand, because the lifts reduce to Berlekamp's factors mod `p` (F-S3) and
    `Poly (ZMod p)` is canonical.
- **The review note** (`notes/reviews/2026-11-21-adr52.md`) contains `REPORT.md` verbatim (sha256
  prefix `c7d758768f031527`, as the note records).

## Answers to the brief

### 1. Were H-1, M-1–M-4 and L-1–L-4 resolved as the review proposed?

| finding | resolution in v2 | verdict |
|---|---|---|
| H-1 | `hdeg : 1 ≤ f.natDegree` in F-S1; `#guard berlekamp 5 1 == [1]`; degenerate row; failure row | resolved |
| M-1 | `μcert : ZCert`; `checkIrrZ a.μ a.μcert = true` first in `Holds`; A-S4; `checkIrrZ_zero` (`rfl`) and the `μ = 0` example; P7; failure row | resolved (but see L-1: now at odds with decision 5) |
| M-2 | R1, and the run-defined scope as an `example` | resolved as proposed; R1 does not exclude scopes disjoint from `Valid` (L-2) |
| M-3 | R2, with `#guard`/`#eval` refused on `noncomputable` (N3/N4 reproduced: exit 1, `lean.dependsOnNoncomputable`) | resolved as proposed; the enforcement is bypassable (M-1) |
| M-4 | `produce`, `complete` for monic irreducible `g`; B-S1 pins `checkIrrZ`/`zcertOf`; `FactorSystem`; B-S2; P12 | resolved; interface-level computability open (M-2) |
| L-1 | `R.kx ρ a.v.den ≠ 0`, and the same for every `uᵢ`; P8, P9 | resolved |
| L-2 | `AlgRefuse.Meaning`, `refused_meaning`; the v1 run refuted; P10, P11 | resolved as written; its `.outOfScope ⇒ Valid` causes H-1 |
| L-3 | lifts as the pattern's factors; guard; M17 | resolved |
| L-4 | Theorem 6.4's role, Algorithm 8.6 on p. 356, the bound from Mignotte/ADR 0033 | resolved (text checked) |
| informational | the later-obligations table | recorded; the W4 row is inaccurate under H-1 |

### 2. `FactorSystem`, B-S2, and the interface principle

- **The contracts are right and minimal.** B-D2 is exactly F-S5. B-D1's `produce`/`complete`
  makes `check g (produce g)` a decision for monic `g` (the Appendix B `example`).
- **They do not yet fix what F2 must deliver:**
  - computability (M-2.1);
  - a family over `P`, with `NF P`'s field instance (M-2.2).
- `IrrCertSystem` is derivable from `FactorSystem` (M-2, informational).
- **The principle as a governing decision is sound.** Two places need attention:
  - the target meaning itself depends on ℚ's implementation (L-1);
  - the principle is enforced only by reviews (M-2.3).

### 3. Any remaining way to satisfy `CompleteOn` uselessly?

- **A run whose compiled code is not the logical run** (`@[implemented_by]`; M-1,
  machine-checked). This is the one left that is a real hole.
- **A scope disjoint from `Valid`** (L-2), a variant of the empty scope that R1 permits.
- **Interface instances that are noncomputable** (M-2), caught only if R2 is applied to the
  instantiated run and not bypassed.

`sound`, `total` and the meaning themselves leave no other hole I could find:
- `integral` now needs a certified `μ` and nonzero denominators;
- `notElementary` must hold in every realization;
- refusals' reasons are checked.

### 4. L-2's refusal meanings: checked by `CompleteOn`? The v1 run refuted?

**Yes to both:**
- `CompleteOn.refused_meaning` checks every refusal's reason against `AlgRefuse.Meaning`.
- **The v1 run** (`fun _ => .refused .outOfScope`) is refuted: `default` has `C.Valid = false`
  (by `decide`), so `.outOfScope`'s `Valid` fails. The `example` compiles.
- **A false `.reducible` or `.zeroDenominator` on a valid input** is refuted the same way (both
  contradict `Valid`).

**But the meanings over-constrain** (H-1): with `.outOfScope ⇒ Valid`, every complete run decides
`ℚ(x)`-irreducibility on all inputs.

### 5. Re-runs

- **Compile** (the mutation BASE: Draft plus TestsBody): 0 failures, 40 guards, 10 `sorry`
  (4.3 s, peak 5,446 MB).
  - With the review's tail (`a/Rev.lean`: 2 more guards, 4 theorems or defs, 6 `example`s):
    exit 0, 4.52 s, 4.76 GB.
- **Mutation:** the ADR's spec re-pointed to the review's copies, `--strict-listings`:
  - 18 caught, 0 equivalent, 0 unexplained, 0 stale;
  - proofs on: 13 caught;
  - exit 0, 2 m 30 s;
  - `diff` of every verdict line against the ADR's item 8: identical (33 lines).
- **Failure sites:** `failure-site check passed (14 rows)`, exit 0. The review's negative controls
  both exit 1:
  - `Neg1`: `holds_integral_explicit_typo`, "undeclared";
  - `Neg2`: a row citing only the library's `checkIrrZ`, "names no theorem/lemma of the draft".
- **R2's controls:** N3 (`#guard` on `refuseAll`) and N4 (`#eval`) exit 1 with
  `lean.dependsOnNoncomputable`.
- **The review's controls** (`a/RevAx.lean`, exit 1 with exactly 3 errors):
  - C1: the guard sees the implementation, not the body: fails;
  - C2: a guard on the noncomputable body: does not compile;
  - C3: `refuseComp` does not say `.reducible` on `y² = 0`: fails.

## Review files (`~/scratch/review-adr52v2/`)

- **`Draft.lean`, `TestsBody.lean`, `mutants_adr.json`:** the extracted copies. `spec.json` is
  the spec re-pointed to them.
- **`a/tail.lean`:** the probes, R-1 to R-3. `a/Rev.lean` is Draft, TestsBody and the tail.
- **`a/RevAx.lean`:** `Rev.lean` plus `#print axioms` and controls C1–C3.
- **`a/N3.lean`, `a/N4.lean`:** R2's controls on the review's copies.
- **`adr/Neg1.md`, `adr/Neg2.md`:** the failure-site controls.
- **Outputs:** `rev.out`, `revax.out`, `n3.out`, `n4.out`, `mutate.log`, `adr_mut.txt`,
  `rev_mut.txt`.

## Commands run (2026-11-21)

| command | result |
|---|---|
| `cd ~/risch && git fetch -q && git worktree add --detach ~/scratch/wt-review-adr52v2 origin/adr52-alg-complete` | HEAD `0dd3b166` |
| copy `.lake/build` from `~/scratch/wt-adr52`, symlink packages; capped `lake build Risch` | `Build completed successfully (4844 jobs)` |
| extract Appendices A and B (`awk`); `cmp` with `~/scratch/adr52/v2/{Draft,TestsBody}.lean`; spec vs `mutants.json` | identical (3/3) |
| capped `lake env lean a/Rev.lean` | exit 0; 10 `sorry`; 42 guards (40 + 2); 4.52 s, 4.76 GB |
| capped `lake env lean a/RevAx.lean` | the four probe declarations `[propext, Classical.choice, Quot.sound]`; C1 and C3 "did not evaluate to `true`", C2 `lean.dependsOnNoncomputable`; exit 1 |
| capped `lake env lean a/N3.lean`, `a/N4.lean` | exit 1 each, `lean.dependsOnNoncomputable` |
| `nice -n 19 systemd-run … -p OOMPolicy=continue python3 scripts/mutate_common.py ~/scratch/review-adr52v2/spec.json --root . --strict-listings --timeout 600` (no lock) | BASE 0 failures; 18 caught; proofs on 13 caught; exit 0; `diff` with the ADR's verdicts: identical |
| `python3 scripts/check_failure_sites.py notes/decisions/0052-alg-complete.md --section "7. Failure-site table" --draft ~/scratch/review-adr52v2/Draft.lean` | passed (14 rows), exit 0; `Neg1.md`, `Neg2.md` exit 1 |
| `grep -rn 'implemented_by\|@\[extern' Risch/`; the same over `scripts/` and `Test/` | one docstring (`Risch/FF/Poly.lean:9`); no check |
| `python3`: `REPORT.md` of the v1 review contained in the review note | verbatim |
| `git worktree remove --force ~/scratch/wt-review-adr52v2` | done (`git worktree list`: 0 matches; `~/risch` status unchanged: only the pre-existing untracked `corpus.log`) |

---

## Resolutions in draft v3 (the lead's direction, 2026-11-21)

| finding | resolution |
|---|---|
| H-1 | `AlgRefuse.Meaning` takes the scope: `.outOfScope` means `¬ S inp`, and `CompleteOn.refused_meaning` passes its own `S`. The other three meanings are kept. `completeOn_decides_irreducible` is in the tests, restricted to `S inp`, as a regression test; its other side, `refuseComp` saying `.outOfScope` on the reducible `y² = 0`, is an `example`. The computable `refuseComp` satisfies the meanings on the empty scope (an `example`). P11 is re-anchored; new proofs-on mutants P14 (v2's `Valid` meaning back) and P16 (`refused_meaning` for the empty scope, not `S`); the meaning pin now takes `S`. The W4 obligations row now reads "within its scope; at `S = ⊤`, W4" |
| M-1 (a) | rule R2: no declaration in `Risch/` carries `@[implemented_by]` or `@[extern]`; speed-ups only by `@[csimp]`. Enforced by `scripts/check_no_implemented_by.py`, run by `scripts/ci_local/preflight.sh`: the trust-base change, signed off by the lead now. It is on branch `preflight-no-implemented-by` with self-test cases 10–12 in `scripts/test_preflight.sh`. Case 10, the reviewer's `runIB` in a `Risch/` file, is the permanent control (the scan fails it). Merge through `gate_merge.sh` is pending (see the ADR's later obligations). The Lean bypass is also kept in Appendix B as a record (`runIB`: the guard sees `fakeImpl`, the kernel proves the refusal) |
| M-1 (b) | rule R2: the statement check `#guard`s the run on valid in-scope inputs with non-refused answers, an `integral` and a `notElementary` wherever the scope has them (decision 1, A-D6's docstring, item 14) |
| M-2 | rule R2 extended to interface instances: each is a computable `def`, `#guard`ed through the interface on real inputs (as `irrCertSystemQ`, `factorSystemQ`, and now `factorSystemQ.toIrrCert`). F2's obligation is stated as B-D3 `FactorDeliverable := (P : ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)`, computable, and likewise `IrrCertDeliverable`. `NF` is indexed by CompPoly's `ExtensionParams ℚ`, not by `PQ`; for `μ : PQ` it is `nfParams μ hd`, and the `Fact` comes from a passing `checkIrrZ` (`fact_irreducible_of_checkIrrZ`). `IrrCertSystem` is derivable from `FactorSystem`: B-S3, the construction `FactorSystem.toIrrCert`, is proved in full (sound by `spec`; complete by unique factorization of a monic irreducible `g`), pinned by `irrCert_of_factorSystem`, and guarded on ℚ (3 guards); new executable mutant M19. `classicalIrr` is a control: `#guard` through it is refused (`N5.lean`, exit 1) |
| L-1 | `Holds` requires `(toPoly a.μ).Monic ∧ Irreducible (toPoly a.μ)` directly; `μcert` is dropped from `AlgAntider` (so the answer type depends on no implementation), and `checkIrrZ_zero` with it. A-S4 is now proved, as `⟨h.1, h.2.1⟩`. The `μ = 0` example becomes "0 is not irreducible". P7 is re-anchored (irreducibility dropped); new P15 (monicity dropped) |
| L-2 | rule R1: each milestone's scope contains valid inputs its run answers, and its statement check exhibits them (with M-1 (b)). The disjoint scope `fun inp => inp.den = 0` is an `example`: the computable `refuseComp` is "complete" on it |
| informational | the derivation of `IrrCertSystem` from `FactorSystem` is B-S3 (above). The interface principle remains reviewer-enforced (M-2.3); this is recorded as a later obligation, with R2 covering instances |

v3's checklist: compile exit 0 (9 `sorry`, 45 guards, 21 `example`s, 3 test theorems); mutation 19
caught and 16 proofs-on caught, `--strict-listings`, exit 0; failure sites 15 rows, exit 0, both
controls exit 1; controls N3, N4, N5 and AdrNegG exit 1.

## Provenance check (2026-11-21)

Checked by script (`~/scratch/adr52/v3/prov52.py`: v2's script with the report path as an
argument; output `~/scratch/adr52/v3/prov52v2.out`):
- **The reviewer was a top-level session,** `1128d01b-d8c6-4029-9fda-c7e031e6560f` (the same
  session as the v1 review, as the report says; transcript under
  `~/.claude/projects/-home-claude-risch/`; 5,634 entries, none a sidechain), not a sub-agent.
- **The writes of `review-adr52v2/REPORT.md`:** one `Write` at 2026-11-22T02:03:21.797Z (UTC),
  with no later Edit or Bash rewrite. **The replay gives the file exactly** (`True`).
- **Printed verbatim:** the session's last message (02:04:28.310Z, 21,483 characters) contains
  REPORT.md after whitespace is collapsed (`True`).
- **Negative control:** with one character of REPORT.md changed (`H-1` → `H-2` at its first
  occurrence), both comparisons give `False`.
- **The copy above is byte-identical** to `~/scratch/review-adr52v2/REPORT.md` (SHA-256 prefix
  `d04a825cd0775d94`, 20,237 characters; checked by script after writing this note).
- **No repo changes by the reviewer:** the report says so, and `~/scratch/wt-review-adr52v2` no
  longer appears in `git worktree list` (0 matches).
