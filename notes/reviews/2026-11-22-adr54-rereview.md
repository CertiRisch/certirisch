# Re-review of ADR 0054 draft v2 (milestone 1), with resolutions and the sign-off

- **Reviewed:** ADR 0054 draft v2, `b6dc4e94`, by an independent top-level session, 2026-11-22.
- **Canonical copy:** `~/scratch/review-adr54v2/REPORT.md`, copied verbatim below (rule 10;
  provenance check at the end).
- **Outcome:** **signed off by the lead** with the changes below, as v3.

## The lead's sign-off (2026-11-22), verbatim

> ADR 0054 re-review: copy ~/scratch/review-adr54v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check (as before, the
> "reformatting" is likely the reviewer's own second write: confirm by
> replay). Signed off, with: M-1 add M1-S24s lin_sol_derivP (the run's
> concrete antiderivative, antiderOf (gcertOf inp) cs plus g₀'s
> rational integral, differentiates to R.gVal, through checkHerm,
> checkLP, checkLinG, lin = .sol cs), plus a failure-site row ("the
> run's antiderivative is wrong though the system is solvable"); add to
> the checklist that every answer branch has a lemma about the run's
> actual output. L-1 the C_bad (y³ = x⁴ + x³) guard as a permanent
> forgery; drop M12's required listing. L-2 under S1b the prime search
> adds pInt/pUnit/leftInvP for basePt, with exists_good_prime5 then
> replacing M1-S23. L-3 step 4's wording (r dx regular, not r); both
> totals (fallback 25,290–67,100; route (a) 29,290–76,100). Note the
> reviewer's automorphism proof route for M1-S22. Record the sign-off,
> merge the ADR docs-only (it's already on main as v1: update in
> place), then run the TD-S feasibility spike (routes (a)–(c), 1.5
> days, exact Lean dependencies) before any library work; report and
> stop.

---

# Re-review: ADR 0054 draft v2 (milestone 1; first milestone `S₁⁰`)

**Reviewer:** an independent top-level session, 2026-11-22. Read-only (CLAUDE.md rules 6, 9, 9b,
9c, 10, 13); no repo file was changed. I wrote the v1 review (`notes/reviews/2026-11-22-adr54.md`,
`fe57379e`), not the ADR.

**Reviewed:** `notes/decisions/0054-m1-complete-g5.md` and `notes/decisions/0054-mutants.json` at
**`b6dc4e94`** (`adr54-m1`).

**How the checks ran:**
- **Worktree:** a fresh detached `~/scratch/wt-review-adr54v2` at `b6dc4e94`, which contains F1
  and `Risch/AlgC/`. It started from a copy of `wt-f1`'s `.lake/build`, with packages
  symlinked, then a capped `lake build Risch`: `Build completed successfully (4863 jobs)`.
- **The extracted copies:** Appendices A and B are byte-identical to the author's
  `~/scratch/adr54/v2/`.
- **The memory cap:** every Lean compile ran under `nice -n 19 systemd-run --user --scope -q -p
  MemoryMax=16G -p MemorySwapMax=0`, with `-p OOMPolicy=continue` around the mutation harness.

## Verdict

**The v1 findings are resolved as proposed, except for one gap the H-1 fix opened. I see no
blocker to signing off the scopes, the entry points' design and the statement list, once M-1
below is added.**

The ADR introduces nothing else wrong. I have one medium finding and three low ones:
- **M-1:** the run's `integral` branch on the closed-form bases has no stated soundness lemma.
  M1-S24 states only an iff with `∃ v`. It is one added signature.
- **L-1:** M12 is listed `required`, but a test catches it. I built the test: with it, the
  harness reports M12 as stale.
- **L-2:** under the fallback `S1b`, the run's prime choice must also suit the base point.
- **L-3:** wording and estimate notes.

Re-runs reproduce exactly:
- the compile, rc 0;
- mutation: 18 caught plus 2 `required`, proofs on 8 of 8, `--strict-listings`, exit 0;
- failure sites: 26 rows.

## The brief's items

### 1. H-1: entry points, the closed forms, `checkC01`, M1-S16/S17, the forgeries. Landed

- **The entry points are verbatim copies.** I diffed the code with whitespace and comments
  stripped:
  - `checkLP` against `checkL`, and `checkPrinP` against `checkPrin`, differ only in the
    signature, `let B := powB C.n` (plus `let mc := mcPow C` in `checkPrinP`), and
    `checkSupp …` → `checkSuppP C s`;
  - `checkC01` is `checkMaxAt`'s (c0)–(c1) text up to the `&&` before (c2);
  - `checkSuppP` is `checkSupp` with `checkMax`/`checkMaxAt` replaced by
    `superM1 C && checkC01 … mcPow && checkC01 C.atInf (biInf C) (mcInf C)`.
- **The signed-off checkers are untouched:** `b6dc4e94` adds no change under `Risch/`.
- **The hypotheses are now genuinely satisfiable.**
  - `#guard checkSuppP C_pic ⟨[], FWi_pic⟩` passes (`y³ = x⁴ + 1`; ADR 0029's own fibre at
    infinity, whose basis is `biInf C_pic`, also guarded).
  - `checkPrinP` passes the trivial certificate.
  - I re-ran them in `a/Rev.lean`, together with `checkMults` on the forgery's multiplicities.
- **The vacuous-unit forgery** (`u = 5 + 7y`, `u' = 11 + 13x·y`) passes `leqN` with `default`
  and fails with `mcPow`. A genuine unit pair (`y·y = x³ + 1 = δδ'`) passes. So this control is
  non-vacuous both ways.
- **The forgery `(x) = −3∞` catches what it claims.**
  - Its multiplicities pass `checkMults`, and `ordInf … [pX,0,0] = some (−3)`, so every order
    check passes.
  - The certificate is `⟨u = x, [], u' = x, []⟩`, and the unit check fails only because
    `x·x = x² ≠ 1`. My probe: `!leqN 3 (prodCoords 3 (mcPow C_pic) [x] [x]) …` passes, and
    the same with `default` passes `leqN`.
  - With no finite fibre listed, `δ = δ' = 1`. So no `u'` can rescue `u = x`: `u` would have to
    be a unit of `ℚ[x, y]`, i.e. a constant.
  - Mutant M14 (`mc := default`) is caught.
- **M1-S4b `biInf_max` is true.**
  - Over `t = 0` on `wⁿ = t^r T̃(t)` there is one place, with `e = n` and `v(w) = r`.
  - `gcd(r, n) = gcd(d, n) = 1`, so the values `v(bᵢ) = i·r mod n` are distinct in `[0, n)`.
  - Then `t^k z = Σ cᵢ bᵢ` with `z` integral forces `t^k ∣ cᵢ`, which is the stated
    saturation.
- **M1-S4 `powB_span` is true:** `T` squarefree makes the affine model smooth.
- **M1-S16 and M1-S17** state the signed-off conclusions (`PrincipalRel …`, `LSpace = span`)
  through the entry points. Their premise contains `superM1` through `checkSuppP`, as the two
  lemmas need.

### 2. H-2: `ordRed_sound`, `ordRed_complete`, the bridges, M12/M20. Landed; the debts are acceptable

- **`ordRed_sound` (M1-S10s)** concludes `1 ≤ N ∧ LinEqK … (N • redDiv D) 0`. Its hypotheses
  are `checkSuppP`, `checkMults`, `degW = 0` and `⇑D = wdivFun …`. These are exactly
  M1-S12's `hred` inputs, so the step-6.4 chain is now stated.
- **`ordRed_complete` (M1-S10)** has the same hypotheses. It is true provided the `ordFuel`
  bound is (degree 0 is preserved by reduction, and the order divides `#Pic⁰(𝔽_p)`).
- **The bridges `dplace_over` (M1-S18) and `resDiv_spec` (M1-S19)** are stated as signatures,
  with `DOver` defined. Their content is right: a `DPlace` over `P` with index `k` scales orders
  by `k`, and residues by `k` too, so `m·res_p = k·wdivFun(P)`.
- **M20 (`ordRed := some 1`) listed `required` by `ordRed_sound` is an acceptable debt to M1f.**
  - `ordRed` is a `sorry` stub, so no `#guard` can exercise it yet.
  - The listing names the statement whose proof must fail.
  - Harness rule 7's discharge at M1f (remove the stub, confirm the proof breaks, then `#guard`
    the real `ordRed`) is recorded.
- **M12 is not an acceptable debt as justified:** see L-1.

### 3. M-1 and M-2. Landed; M1-S21 and M1-S22 are true

- **M-1:**
  - `biInf`, `mcInf` and `infA` give the closed form `wⁱ/t^⌊i·r/n⌋`.
  - (c0)–(c1) pass on both sides up to `n = 9` (guards), with no `n^n` loop.
  - The raised-exponent and swapped-constants forgeries are rejected.
  - M9–M11 are caught.
- **M-2:** `upper` drops only `num₀`, which is guarded.
  - **M1-S21 `elementary_iff_upper` is true.** `g₀ ∈ ℚ(x)` always has an elementary integral
    over the algebraically closed `Ck`, and elementary integrability is additive.
  - **M1-S22 `res_upper_branch` is true, and holds without Hermite reduction.** Let `P` be a place
    with `ord y ≠ 0`; it lies over a root of `T`, or at `∞`.
    - `P` is totally ramified, so the automorphism `σ : y ↦ ζy` of `L/Ck(x)` fixes `P`.
    - `σ(Gᵢ yⁱ dx) = ζⁱ Gᵢ yⁱ dx`, so `(1 − ζⁱ)·res_P = 0` for `1 ≤ i < n`.
    - Composing a `DPlace` with `σ` changes it only by a reparametrization, which leaves the
      residue unchanged.

    This is a cleaner proof route than Trager's leading-order count (pp. 62–63), which covers
    only simple poles.
  - **The splitting is also sound for both residue clauses** (a lemma the M1-S13/S13⁰ proofs
    need; worth stating). Over an unramified `x₀`:
    - the `y^{≥1}` part's residues at the `n` places sum to `0`, since its trace vanishes;
    - `g₀` has the same residue `c` at each place;
    - so all residues are `0` (respectively rational) iff `c` and each upper residue are.

    So `resZero = isMonoZ(resPolyQ) ∧ isMonoZ(resPoly (upper inp))` and the two-factor
    `resRational` are the right tests. The `dx/(x+1)` input goes entirely to the rational
    integrator.

### 4. M-3: `S₁⁰`, M1-S13⁰, `basePt`/`S1b`, M1-S24

- **`S₁⁰`** (`superM1 ∧ den ≠ 0 ∧ ResidueFree`) is a predicate on the input alone (R1). It has
  an answered valid input: `S10 zeroInp` is proved, and the placeholder run is refuted as
  complete.
  - `∫ dx/y` (`notElementary`) is genuinely residue-free, since `dx/y` is the holomorphic
    differential.
  - So is `∫ 3x²/(2y)` (`integral`), which is exact.

  Both are owed as proofs and `#guard`s at M1⁰ (item 6), which matches R2.
- **M1-S13⁰ `resZero_iff` is true in substance.**
  - The roots of `R(Z)` are the residues at places over the remainder's denominator (exact for
    the upper part, by M1-S22).
  - `isMonoZ` excludes `0` (guarded; M18 caught), so a zero `R(Z)` cannot pass.
  - The residue at `∞` follows from the residue theorem: there is one place at `∞`.
- **`basePt` and `S1b` are a fixed rule on the input alone.**
  - The rule is the first `x₀ ∈ [0, 1, −1, 2, −2]` with `T(x₀)` a nonzero rational `n`-th power
    and `nonWeier5`. All of it is computable from `inp.C`; there is no supplied field and no
    unbounded search.
  - `S1b` is decidable, so R1 and rule 9c hold.
  - The guards cover a curve without such a point (`y² = x³ + 7`) and the `T(x₀) = 0` skip.
  - See L-2 for the prime choice.
- **M1-S24 `linOf_iff` is true as a statement.** On `S₁⁰` the `y^{≥1}` part is a derivative in
  `L` iff the `L(D∞)` linear system is solvable (Trager). But it does not cover the soundness of
  the `integral` answer's concrete antiderivative: see M-1.

### 5. The estimate, stop triggers and re-runs

- **The estimate's column sums check:**
  - `S₁⁰` 9,530–24,600;
  - the rest 11,160–29,700;
  - total 9,530 + 11,160 + 2,600 (F2) + 2,000 (fallback) = 25,290, up to 67,100.

  The factors follow ADR 0052's convention. The total assumes the TD-S fallback (L-3).
- **The stop triggers** (8) cover:
  - the spike outcome, naming route (a)'s base change;
  - Trager's step;
  - D2 rejected;
  - F2's availability;
  - 2× overruns, and any change to a signed-off checker or definition (`AlgInput` included);
  - memory and time;
  - a false completeness statement;
  - the refactor touching a signed-off statement.
- **Re-runs:** below. All three reproduce the ADR's §Commands run exactly.

## Findings

### M-1. The `integral` branch on the closed-form bases has no stated soundness lemma

**Why the existing lemma no longer applies.** In v1 the residue-free `integral` answer relied on
GI's `rischGC_sound` and `GReal.lin_sol_deriv` (`GIS7:33`): an accepted solution `cs` makes the
antiderivative `Σ c_{ji} xⁱ vⱼ` (plus `h`) differentiate to `r`. Both take
`checkCurveG inp c = true`, whose `checkMax` the closed-form bases do not pass. v2 notes this,
under M1-S24.

**What v2 states instead.** M1-S24 `linOf_iff`: `(∃ cs, linOf … = .sol cs) ↔ ∃ v : L,
v′ = R.gVal − g0Val R`.
- Its `←` direction gives the `notElementary` branch, by contraposition with M1-S8 and M1-S21.
- Its `→` direction only says some `v` exists. The run outputs a specific `AElt` built from
  `cs`, `h` and `∫g₀`. `CompleteOn.sound` needs that `AElt` to satisfy `Holds`.
- No stated lemma gives this. A run that answers `integral` with any wrong `v` whenever the
  system is solvable satisfies every stated lemma except the headline, which is the kind of gap
  H-2 was.
- The path table's row "residue-free, solution" cites M1-S24, S8, S14, S15 and S17, none of which
  is about the run's `v`.

**Proposed:** add M1-S24s, `lin_sol_derivP`, the restatement of `GReal.lin_sol_deriv` through
the entry points. Its premises are `checkHerm C (powB C.n) (derivOf C) …`, `checkLP` on the
run's `D∞`, `checkLinG` and `lin = .sol cs`. Its conclusion is
`(R.eval 0 (antiderOf (gcertOf inp) cs))′ = R.gVal − g0Val R`, together with `integrateRational`'s
contribution for `g₀`. The proof is the existing one with `hspan` (stage M1⁰, inside S16/S17's
refactor). Add a failure-site row: "the run's antiderivative is wrong though the system is
solvable".

### L-1. M12 is catchable by a test; the `required` listing is unnecessary

M12 (`checkSuppP` without `superM1`) is listed `required` by `prinP_sound` and `LP_basis`, with
the reason "no test can supply a checked support on a curve outside the scope". A test can. In
`a/tail.lean`:
- the curve is `C_bad = y³ = x⁴ + x³` (`T = x³(x+1)` is not squarefree, so
  `superM1 C_bad = false`). It has `r = 2` at infinity, like `C_pic`;
- its fibre at infinity is built in ADR 0029's format from `PW_pic_pinf`, with
  `ys` = `w = s²(1 + s³)^{1/3}` to 24 terms;
- `checkC01` passes on both sides, `checkFibre C_bad.atInf (biInf C_bad) FWi_bad` passes, and
  `#guard !checkSuppP C_bad ⟨[], FWi_bad⟩` passes on the draft;
- **the harness with this tail added** (`spec_m12.json`): `M12 … 1 #guard failures -> caught
  (STALE LISTING: listed as required)`; 19 caught; under `--strict-listings`, exit 1.

**Proposed:** add the `C_bad` guard to Appendix B as a permanent forgery (rule 9b: a support
that passes every other check, on a curve outside the scope), and drop M12's `required` listing.

### L-2. Under the fallback `S1b`, the prime must suit the base point

G5's argument (`nontorsion_red`, via `exists_good_prime5`) needs, at the run's prime `p`:
`pInt p xA`, `pUnit p yA` and the `leftInvP` Taylor conditions. In v2 the run takes the least `p`
with `goodRed5` (M1-S23, base-point-free), which is right for TD-S routes (b) and (c). Under
`S1b`, the run's prime search must add those three conditions for `basePt inp.C`. All three are
decidable from the input.

**Proposed:** say so in D5's fallback. If the fallback is taken, a statement then replaces
M1-S23: `exists_good_prime5` itself, now with a computed point.

### L-3. Wording and estimate

- **Run step 4 for `integrateM10`** says "`r` is regular at every finite place". It is `r dx`
  that is regular there.
  - On `y² = x³ + 1`, `r = y/(x+1)` is a reduced, residue-free remainder with `ord_P r = −1` at
    the branch place over `−1`.
  - The `D∞` support is still right, since an antiderivative is regular at every finite place.
  - But `gcertOf`'s design should not assume an integral `r`.
- **The estimate's total assumes the TD-S fallback (d).** With route (a), it is
  29,290–76,100. State both totals, as the stages table already does per row.

## Re-runs

- **Compile:**
  - `cat Draft.lean TestsBody.lean > Compiled.lean`, capped `lake env lean`: **rc 0**, no errors
    (3.59 s, 4.58 GB).
  - With the review's probes (`a/Rev.lean` = Compiled + `a/tail.lean`): rc 0, every `#guard`
    passes (3.76 s, 4.58 GB).
- **Mutation:** the ADR's spec re-pointed to the review's copies, `--strict-listings`, no lock:
  - BASE: 0 failures (3.6 s, 5,256 MB);
  - **18 caught, 2 required (M12, M20)**, 0 unexplained, 0 stale;
  - proofs on: **8 caught**;
  - **exit 0**;
  - identical to the ADR's §8.
- **Mutation with the L-1 guard** (`spec_m12.json`): 19 caught, M12 a stale listing, exit 1.
- **Failure sites:** `failure-site check passed (26 rows)`, exit 0. Control `adr/Neg1.md`
  (`linOf_iff` → `linOf_iff_typo`) exits 1: `undeclared: linOf_iff_typo`.

## Review files (`~/scratch/review-adr54v2/`)

- **The ADR:** `adr.md` (from `b6dc4e94`).
- **Extracted copies:** `Draft.lean`, `TestsBody.lean` (identical to the author's),
  `Compiled.lean`.
- **Specs:** `mutants_adr.json`, `spec.json` (re-pointed), `spec_m12.json` (with the L-1 guard).
- **Probes:** `a/tail.lean`, `a/Rev.lean` (H-1 re-checks, L-1's `C_bad` fibre); `ys.txt`
  (the series coefficients).
- **The failure-site control:** `adr/Neg1.md`.
- **Outputs:** `build.out`, `Compiled.out`, `Rev.out`, `mutate.log`, `mutate_m12.log`, `fs.out`,
  `fsneg.out`.

## Commands run (2026-11-22)

| command | result |
|---|---|
| `cd ~/risch && git fetch -q && git worktree add --detach ~/scratch/wt-review-adr54v2 b6dc4e94` (F1 is an ancestor; `Risch/AlgC/` present) | done |
| copy `wt-f1`'s `.lake/build`, symlink packages; capped `lake build Risch` | `Build completed successfully (4863 jobs)`, rc 0 |
| extract Appendices A and B; `cmp` with `~/scratch/adr54/v2/` | identical |
| `python3` diff of `checkLP`/`checkPrinP`/`checkC01` against `checkL`/`checkPrin`/`checkMaxAt` (c0)–(c1) | only the intended substitutions |
| capped `lake env lean Compiled.lean` | rc 0 |
| capped `lake env lean a/Rev.lean` | rc 0 |
| `nice -n 19 systemd-run … -p OOMPolicy=continue python3 scripts/mutate_common.py ~/scratch/review-adr54v2/spec.json --root . --strict-listings --timeout 600` | 18 caught, 2 required; proofs on 8; exit 0 |
| the same on `spec_m12.json` | M12 caught (stale listing); exit 1 |
| `python3 scripts/check_failure_sites.py notes/decisions/0054-m1-complete-g5.md --section "7. Failure-site table" --draft ~/scratch/review-adr54v2/Draft.lean --root .` | passed (26 rows), exit 0; `adr/Neg1.md` exit 1 |
| `git worktree remove --force ~/scratch/wt-review-adr54v2` | done (`git worktree list`: 0 matches; `~/risch` status unchanged: only the pre-existing untracked `corpus.log`) |

---

## Resolutions (v3)

| finding | resolution | where |
|---|---|---|
| M-1 | M1-S24s `lin_sol_derivP` with M1-D25 `antiderOf`, `ratAnti`: premises `S10 inp`, `checkHerm` on the closed-form basis, `dInf … = some mD`, `checkLP … mD …`, `checkLinG`, `lin = .sol cs`; conclusion `(R.eval ρ (antiderOf (gcertOf inp) cs) + R.eval ρ (ratAnti inp))′ = R.gVal`. Failure-site row "the run's antiderivative is wrong though the system is solvable" (27 rows). Checklist item 4 now lists, for every answer branch, the lemma about the run's actual output | P4; §4, §5, §7 |
| L-1 | The re-review's `C_bad` fibre and its five guards, verbatim from its `a/tail.lean`, are a permanent forgery in Appendix B. M12 is caught (19 caught); its `required` listing is dropped. `--strict-listings`, exit 0 | Appendix B; §8 |
| L-2 | D5's fallback: under `S1b` the prime search adds `pInt p x₀`, `pUnit p y₀` and the `leftInvP` conditions at `basePt inp.C`, and `exists_good_prime5` with the computed point replaces M1-S23 | D5 |
| L-3 | Run step 4 says `r dx` is regular (with the `y/(x+1)` example); both totals are stated, 25,290–67,100 (fallback) and 29,290–76,100 (route (a)) | runs; §Stages |
| note (§3) | M1-S22's docstring and the P5 note give the automorphism proof route. The splitting lemma for the residue clauses (trace argument) is recorded as a proof obligation of M1-S13/S13⁰ at M1⁰/M1e | P5 |

## Provenance check (2026-11-22)

Checked by script (`~/scratch/adr54/v3/prov54v2.py`; output `prov.out`):
- **The reviewer was a top-level session,** `1128d01b-d8c6-4029-9fda-c7e031e6560f` (6,337 entries,
  none a sidechain), the session of the v1 review, as the report says.
- **The writes of `review-adr54v2/REPORT.md`,** replayed in order:
  - a `Write` at 2026-11-22T06:06:12.896Z (UTC);
  - a `python3` heredoc (`pathlib … write_text`) run by `Bash` at 06:06:15.047Z, together with the
    worktree removal. It filled in the last row of "Commands run".

  **The replay gives the file exactly** (`True`).
- **The "reformatting" is the reviewer's own second write, confirmed by replay.** The file's
  modification time, 06:06:15.590Z, falls 0.54 s after that write. There is no discrepancy.
- **Printed:** the session's last message (06:07:15.249Z, 18,243 characters) contains REPORT.md
  after whitespace is collapsed (`True`).
- **Negative control:** with the first `M-1` changed to `M-9`, both comparisons give `False`.
- **The copy above is byte-identical** to `~/scratch/review-adr54v2/REPORT.md` (SHA-256 prefix
  `f0c5ee7f6a1dfc3f`, 16,212 characters; checked by script
  after writing this note).

```
transcript entries: 6337 | sidechain entries: 0 | sessions: ['1128d01b-d8c6-4029-9fda-c7e031e6560f']
writes of REPORT.md (replayed in order): [('2026-11-22T06:06:12.896Z', 'Write'), ('2026-11-22T06:06:15.047Z', 'Bash(python write_text, replayed)')]
replayed writes == REPORT.md: True
last assistant text 2026-11-22T06:07:15.249Z 18243 chars; contains REPORT.md (whitespace collapsed): True
REPORT.md sha256 prefix: f0c5ee7f6a1dfc3f 16212 chars
--- negative control (first M-1 -> M-9)
transcript entries: 6337 | sidechain entries: 0 | sessions: ['1128d01b-d8c6-4029-9fda-c7e031e6560f']
writes of REPORT.md (replayed in order): [('2026-11-22T06:06:12.896Z', 'Write'), ('2026-11-22T06:06:15.047Z', 'Bash(python write_text, replayed)')]
replayed writes == REPORT.md: False
last assistant text 2026-11-22T06:07:15.249Z 18243 chars; contains REPORT.md (whitespace collapsed): False
REPORT.md sha256 prefix: 459e9ea4a3c51cda 16212 chars
```
