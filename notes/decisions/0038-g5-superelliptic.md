# ADR 0038: G5 on superelliptic curves (the single-disc Theorem K′, with completeness)

**Status:** **signed off by the lead (2026-11-17)**: G5-S1–S10, P3a–P3e and P4, as draft v3 with
the brief check's three Lows folded in (comments, proof sketches and the plan only; no statement
changed). v3 was `d2dc9a0b`, after the targeted re-review (`notes/reviews/2026-11-17-adr38-v2.md`);
v2 was `01d58d95`, after the independent review (`notes/reviews/2026-11-17-adr38.md`); v1 was
`0ac5c788`. Brief check: `notes/reviews/2026-11-17-adr38-v3.md`. Number reserved on `main`
(`bbdc768b`, rule 14b). Branch `adr38-g5` (`~/scratch/wt-adr38`); draft files in `~/scratch/adr38/`.
**Built on `g5-build` (2026-11-18): G5a and G5b proved; the statement check signed off by the lead (2026-11-18); milestone gate next** (§G5a built).

## The lead's instruction (2026-11-17)

> Excellent prototype. Next: draft the G5 ADR (reserve the number, rule 14b) for superelliptic
> curves, stating the single-disc form of Theorem K′. Face completeness explicitly: an analogue of
> ADR 0027's T20 (good primes where the rank check passes always exist, so the run never gets
> stuck on flexes mod p), scoped as carefully as the soundness. State the exclusions as hypotheses
> or stop triggers: p = 2, discs at infinity, branch points and of higher degree, genus ≥ 5, plane
> models (a follow-up after a non-superelliptic prototype). Estimates with the 2× calibration for
> composition proofs (ADR 0036's actuals). Full checklist; stop for my review brief.

## The lead's decisions during the build (2026-11-18)

After P4 (`lemmaS5`) was proved, its size raised the question whether T7 had fired (per piece:
P4 at 1.57× its upper estimate; per stage: no). The lead's decisions, verbatim:

> Decisions: (1) T7 reads cumulatively over the stage: continue with
> P2, P5, P6, P7, S1, S3, S5, S6; record P4's overrun (2,519 vs 800–1,600)
> with its cause, re-project the remaining pieces from G5's actuals, and
> reword T7 to "cumulative over the stage". (2) T5: place the S8/S9
> decide +kernel checks in Test/Kernel/ (sequential phase, 20,000 MB),
> beside gaussian_risch; record their peaks in run_tests.py's comment;
> T5 fires only beyond the kernel phase's limits. (3) Keep hDA and hN;
> record in the ADR that lemmaS5 doesn't need them (a future amendment
> may drop them).

**(1) P4's overrun and its cause.** P4 (`lemmaS5`, proved verbatim, `13b7c2fa` on `g5-build`) took
**2,519 lines** (24 files, `git diff --stat 5397948b 13b7c2fa -- Risch/G5`) against 800–1,600. The
estimate priced Lemma S′'s steps 2–4 on top of P3; the proof needed infrastructure the estimate did
not list:

| what | files | lines |
|---|---|---|
| points ↔ places over `ℚ̄_p` (`OC ≅ ℚ[x][Y]/(Yⁿ − f)`, evaluation at points, unramified places, the place through a point, one disc place per fibre) | `OCEquiv`, `Points`, `Unram`, `Sister`, `DiscPlace`, `DiscUnique` | 627 |
| `ψ`'s divisor bookkeeping (`wdivFun (E − dA)`, the base point, `ψ ∈ R`, `ord_v ψ`, the sister places, infinity) | `XMults`, `BasePt`, `PsiReg`, `PsiVal`, `S5Psi` | 493 |
| sheet `0` (combining coprime distinguished divisors, `W^N ∣ ψ₀`) and the sheets `r ≠ 0` | `DistCombine`, `SheetZero`, `SheetZero2`, `OtherSheets` | 409 |
| the weighted degree at infinity (valuations at `∞`) | `InfBound` | 201 |
| separating the sheets, the polynomial step, Gauss normalization, the coordinates mod `p`, small facts | `SheetSep`, `ShiftSmall`, `PolySmall`, `Gauss`, `S5Coords`, `S5Prep`, `S5Disc` | 583 |
| the assembly | `LemmaS5` | 206 |

The route changed from the sketch's step 4 (units of `R̄` via `ψ′` and the norm) to a direct one,
with no statement change: the branch orders of `ψ` on all `n` sheets, then the weighted degree
bound at infinity, forces `b̄_j = 0` (`j ≥ 1`) and `b̄₀ = ū(x − x̄_A)^{Nd}`. It needs no `ψ′`, no
norm and no rank check. The points-and-places layer (627 lines) is reusable by P5.

**Re-projection from G5's actuals** (`wc -l Risch/G5/*.lean`, 6,520 lines at `13b7c2fa`):

| piece | estimate | actual / re-projected |
|---|---|---|
| P0 | 400 | 370 |
| P1 | 300–600 | 87 (`Sheets`; the branch `Y₀` itself, 63 lines, is in `S5Disc`) |
| P3 | 2,050–4,250 | 2,663 |
| P4 | 800–1,600 | **2,519** |
| S2, S4, S7 | (part of 1,000–1,800) | 306 |
| G5b (S10) | 500–1,000 | 575 |
| P2 | 600–1,200 | **200–500** (sheet expansions, integrality and the sheet sum are done: `SheetInt`, `PSInt`, `SheetSep`, `ShiftSmall`) |
| P5 | 400–800 | **600–1,200** (P4's ratio, on top of P4's points-and-places layer) |
| P6 | 300–600 | 300–600 |
| P7 | 1,000–2,000 | 1,000–2,000 |
| P8 | 200–400 | **0–100** (`NilDisc`, done in P3) |
| S1 | 1,000–2,000 | 1,000–2,000 |
| S3, S5, S6 | (rest of 1,000–1,800) | 500–900 |
| S8, S9 | 100–300 | done in `Test/Kernel/` (`G5NonVacTor.lean` 57 lines, `G5NonVacK.lean` 117 lines, mostly data) |

Done G5a pieces: 5,945 lines against 4,050–7,750 for those pieces (S2, S4, S7 counted as half of
S2–S7's 1,000–1,800). Remaining G5a: **3,600–7,300** (S8 not included). Projected G5a total
**9,545–13,245**, inside the stage's 8,150–15,950 (T7, cumulative: 23,925).

**(2) S8 and S9 in `Test/Kernel/`.** S9 (`checkTor5_nonvacuous`, the signed-off statement) is proved
in `Test/Kernel/G5NonVacTor.lean` on `C_e31`'s `3·((0, −1) − (0, 1)) = div((y + 1)/(y − 1))`:
`run_tests.py --only Test/Kernel/G5NonVacTor.lean`: 56.3 s, 14,324 MB peak, `tests fail=0`; `TIMED`
300 s and `RSS_MB` 20,000 added with the peaks in comments. **S8 on the current certificate (`cPA`
on `C_g5f`) exceeds the kernel phase's limit**: `checkK5 iPA cPA` by one `decide +kernel` reached
33.5 GB and failed after 158 s. Split into conjuncts (each by `decide +kernel`, under a 20,000 MB
watchdog, `~/scratch/adr38/nv/s8/`), everything passes in 2–51 s and 4.0–13.8 GB, except
`checkPlace` on the degree-3 fibre's place `PW_g5f_qw6`, whose `G`-series part alone exceeds
20,000 MB (killed at 20.0 GB after 49 s). So **T5 fires for S8 on `cPA`**; reported to the lead.

The lead's decision (2026-11-18), verbatim:

> S8: option (a): a cheaper certificate, a genuine non-torsion P − A
> whose support has only rational places (test data only, no statement
> change). Record in the ADR that kernel-checking the degree-3 place
> PW_g5f_qw6's series exceeds 20 GB (compiled #guard checks are fine),
> as a cost note for future kernel tests. Also check `elan default`
> still points at the pinned v4.35 (the stray v4.36 download), and fix
> it if not. Then continue with P2, P5, P6, P7, S1, S3, S5 and S6.

**S8 done** (`60e0c3df`): `checkK5_nonvacuous` in `Test/Kernel/G5NonVacK.lean`, on `C_g5f` with the
support cut to its rational fibres `x = 0`, `x = 7` and infinity: `D = P − A`, `P = (7, 1)`,
`A = (0, 1)`, `E = P`, `m = 1`, `p = 7`, `a = 1` (so `P − A` is non-torsion by G5-S1). Compiled
controls in the file: `m = 0`, `E = d·A` and `p = 13` are refused. The whole check in one
`decide +kernel` was still killed above 20,000 MB (61.6 s), so each expensive conjunct (`checkMax`,
`checkMaxAt`, the three fibres) is its own kernel declaration, assembled by unfolding
`checkK5`/`checkPrin`/`checkSupp`. `run_tests.py --only Test/Kernel/G5NonVacK.lean`: 170.1 s,
13,257 MB peak, `tests fail=0`; `TIMED` 400 s and `RSS_MB` 20,000.

**Cost note for future kernel tests.** Kernel-checking a place of degree 3 is expensive: on
`C_g5f`'s fibre `x³ + 343x² − 4949x + 17857`, `checkPlace` for `PW_g5f_qw6` (`μ` of degree 6) has
its `G`-series conjunct alone exceed 20,000 MB under `decide +kernel` (killed after 49 s), and the
fibre's other place `PW_g5f_qz` takes 51 s and 13.8 GB. Memory accumulates within one `decide`
(`checkK5` on the rational support alone exceeds 20,000 MB in one declaration; split per
conjunct, the file peaks at 13.3 GB). Compiled `#guard` checks of the same certificates are cheap
(`Tests.lean`, about 4 GB with the import). Kernel tests should use rational supports, or split per
conjunct.

**Toolchain.** A stray `lean` call outside a worktree (the S8 measurements) resolved elan's
default `stable` channel and downloaded v4.36. `elan default` was `stable`, not the pinned
v4.35; it is now `leanprover/lean4:v4.35.0` (`~/.elan/settings.toml`). The v4.36 toolchain stays
installed, unused.

**(3) `hDA` and `hN`.** `lemmaS5` does not use them: Lemma S′'s conclusion holds without
`E ≠ d·A` and for `N = 0`. They stay, since the statement is signed off; the linter is silenced for
that theorem only. A future amendment may drop them.

## G5a built (2026-11-18)

The lead's decision (2026-11-18), verbatim:

> Signed off: Test/Adr38Statements.lean, scripts/test_adr38_statements.py
> and their fullsuite.sh and ci.yml steps (checklist item 14). Run
> gate_merge.sh g5-build for the G5a/G5b milestone. Follow-ups after
> the gate: split S1's proof so it builds at the default heartbeat
> limit (record the 800000 setting until then); check
> Test/Adr38Statements.lean's imports are narrowed (5.1 GB); merge
> PowSer's pw with G5b's psIter.

**Follow-ups (branch `g5-followups`, 2026-11-18).** Until then `kprime5` (`Risch/G5/Kprime5.lean`)
and `sheet0_div` (`Risch/G5/SheetZeroDiv.lean`) carried `set_option maxHeartbeats 800000`
(`kprime5` failed at the default 200000). Now both build at the default, statements unchanged:

| follow-up | change | measured |
|---|---|---|
| split S1 | `kprime5`: `rank5`, `intPS_inv_of_unit`, `res_sheet`, `res5`, `all_at_base` split out; a 2.0 s `congr 1` replaced by `congrArg`/`Finset.sum_congr` (`7b23b59f`). `sheet0_div`: `sheet0_facts`, `sheet0_factor` split out (`4ec3a00f`) | `#count_heartbeats`: `kprime5` 128,285 (fails at 150,000), `sheet0_div` 101,153 (was 184,199), of 200,000 |
| narrow the statement check's imports | `Test/Adr38Statements.lean` imports `Risch.G5.Sound` (whose closure holds every lemma it names) instead of `Risch` (`8ce32cf4`; trust base) | 2.45 s, 4.27 GB (was 5.1 GB); negative control passed (2 positive, 14 negative) |
| merge `pw` with `psIter` | `PowSer.lean` proves `powSer_spec` on G5b's `psIter`; `pw` and its lemmas removed (`052a680c`) | `PowSer.lean` 113 lines (was 157) |

Axioms of `kprime5`, `sheet0_div`, `rischG5_sound`: `propext`, `Classical.choice`, `Quot.sound`.
`lake build` green (4694 jobs).

Every signed-off statement of G5a and G5b is proved verbatim on `g5-build` (statement blocks compared
with `~/scratch/adr38/Draft.lean` by script; `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound` for each): G5-S1 `kprime5` (`c91819a7`), S2/S4/S7 and S10 (milestone 1, on `main`),
S3/S5/S6 (`820d21bd`), S8/S9 in `Test/Kernel/` (`60e0c3df`, `f0ebb446`), P3a–P3e, P4 (`13b7c2fa`).
The statement check `Test/Adr38Statements.lean` and its negative control
`scripts/test_adr38_statements.py` (2 positive, 14 negative controls, passed) are committed
(`ef1af871`) with their `fullsuite.sh`/`ci.yml` registration, **signed off by the lead
(2026-11-18)** (trust base, checklist item 14); the lemma-map row RISCH-0038-1 (`8871ebc0`; `check_lemma_map.py` passed, 0 warnings).

**Actuals against the re-projection** (`wc -l`):

| piece | re-projected | actual | files |
|---|---|---|---|
| P2 | 200–500 | 97 | `SheetHom` |
| P5 | 600–1,200 | 217 | `ResStep`, `S1Deg` |
| P6 | 300–600 | 508 | `DiscKernel`, `SheetZeroDiv`, `BaseDisc`, `DiscData` |
| P7 | 1,000–2,000 | 403 | `PowSer`, `TaylorRowSpec`, `RankLeftInv` |
| P8 | 0–100 | 0 | (`NilDisc`, in P3) |
| S1 | 1,000–2,000 | 446 | `S1Prep`, `S0Small`, `Kprime5` |
| S3, S5, S6 | 500–900 | 93 | `Sound` |

Remaining G5a: 1,764 lines against 3,600–7,300. `Risch/G5` totals **8,284** lines (G5b's 575
included), with 611 lines in `Test/` and `scripts/` (S8/S9 data and proofs, the statement check and
its control); G5a's estimate was 8,150–15,950. ADR 0023/0027's tiny Abel, Lemma L (`ell_congr`),
T6 (`kernel_core`), `lam_pow` and the power sums carried P6/P7 unchanged. Cleanup noted:
`PowSer.lean`'s `pw` duplicates G5b's `psIter` (`TaylorPrefix.lean`).

## After G5c's scoping (2026-11-18)

The lead's decision on the G5c scoping report (`~/scratch/g5c-scope/REPORT.md`), the part about
this ADR, verbatim:

> Also: add RevPrec.lean as the permanent test ADR 0038 says it is (through gate_merge.sh), and
> record the infCoords zero-coordinate precision demand in ADR 0038's notes.

(The rest of the decision, option (a) for G5c's first milestone, goes to its own ADR draft.)

**`RevPrec` is now a permanent test.** Until now its text was only in Appendix B: no `Test/` file
defined `iE6` or ran its two guards. `Test/Adr38RevPrec.lean` holds the reviewer's
`prod/E31Data.lean` (`C_e31`, verbatim; identical to the data in `Test/Kernel/G5NonVacTor.lean`),
`iE6` (verbatim from the reviewer's `RevTests.lean`) and `RevPrec.lean` (verbatim): `18·D = div(h³)`
certified, `24·D = div(h⁴)` refused at `N = 24`. `lake env lean`: no output, 2.7 s, 4.1 GB peak.
Negative controls: with either guard's `!` flipped, the file fails at that guard (both checked).
The rest of Appendix B (`Tests.lean`, `RevTests.lean`, `RevRank.lean`, the `ext`-fibre case of
review L-1) is not in `Test/` either; it is not moved by this change.

**The rest of Appendix B is now a permanent test too** (lead, 2026-11-18: "add ADR 0038's missing
permanent tests to Test/ (Tests.lean, RevTests.lean with R1/R2, RevRank.lean, the L-1 ext-fibre
case), narrow-imported, with measured time and peak"). `Test/Adr38Tests.lean` is
`~/scratch/adr38/Tests.lean` verbatim (identical to Appendix B but for a leading blank line; script
comparison), which already contains the reviewer's `RevTests.lean` (R1, R2), `RevRank.lean`,
`RevPrec.lean`, `RevP3c.lean` and v3's `ext`-fibre case (`y² = x³ + 2`), on the data
`prod/G5Data.lean`, `G5Data2.lean`, `G5Data3.lean`, `E31Data.lean`, `E32Data.lean` (verbatim, import
lines dropped). It runs against the repository (`import Risch.G5.Run`, not the draft; `Risch.G5.Sound`
measured 4.30 GB, `Risch.G5.Run` 4.18 GB). **131 `#guard`s pass**; under the gate lock: 68.3 s,
max RSS 4,186,956 kB; `run_tests.py --only`: 69.5 s, 4,875 MB, `tests fail=0` (default 300 s
limit; under the 6,144 MB parallel cap, so no `TIMED`/`RSS_MB` entry). Negative controls: one
guard flipped in each of the author's block (`superF C_g5f`), R1/R2 (`checkK5 iE6 cE6`), `RevRank`
and the `ext`-fibre case (`checkK5 iRG cRG`): the copy fails at exactly those four lines.

**Infinity's constant precision demand (`infCoords`'s zero coordinates).** `infCoords`
(`Risch/GC/Div/Defs.lean`) takes a column's weighted degree bound as
`K = max_i (deg cᵢ + E·i)` over all coordinates `cᵢ`, zero ones included, which count as degree 0
(`natDegree 0 = 0`). So a zero coordinate at a high index `i` raises `K`, and with it
`S = K + d − deg Q` and the numerator order `e·S` that `ordInf` must read within the witness at
infinity. It does not affect soundness (`checkPrin`'s soundness, ADR 0029, holds for every `S`),
and it does not grow with `m`: it is a constant demand. Measured in the G5c scoping (`~/scratch/g5c-scope/prec/PrecG5f.lean`): `x/(x − 7)`
on `C_g5f` reads `S = 3`, `e·S = 9` at `k = 1`, and `S = 0` from `k = 4`; 9 is the largest seen.
Consequence: on a curve whose witness at infinity is short (`N_∞` below about `e_∞·E·(n − 1)`),
`checkPrin` can refuse a principal divisor at infinity because of this constant, whatever `m` is.
G5c's precision extension (C0) covers finite fibres only, since infinity never binds otherwise
(scoping report §1); a curve where this constant binds needs a longer witness at infinity in
`inp.s`. Counting only nonzero coordinates in `K` would remove the demand, but `infCoords` is
ADR 0029's checker (signed off), so that is a separate proposal, not made here.

## The lead's sign-off after the brief check (2026-11-17)

The brief check of P3c, P3d and P3e (`notes/reviews/2026-11-17-adr38-v3.md`) found them true as
stated, with no High or Medium findings, and recommended sign-off. The lead's decision, verbatim:

> ADR 0038 brief check: copy ~/scratch/review-adr38v3/REPORT.md verbatim into notes/reviews/ with
> the provenance check. Fold in the lows: L-1 (P3e's sketch via fibre_complete's ramificationIdx and
> eq_of_expansion, not localData_fin), L-2 (keep piHat with a note that checked fibres are monic, or
> state P3c–P3e with toPoly fw.π: your choice), L-3 (record in the proof plan: wdivFun's linearity in
> m; u_E defined as P3d's right-hand side for (s′, mE); the sister places of step 3 via
> fibre_complete, placeIs_inj, placeIs_disjoint and inDisc); P3d's estimate may come down. Record ADR
> 0038 (S1–S10, P3a–P3e, P4) as signed off by the lead, merge main into adr38-g5, merge the ADR
> (docs-only, under the lock), and build G5a/G5b under the stop triggers (T2 at 5,000 for P3),
> merging through gate_merge.sh at milestones.

| finding | resolution |
|---|---|
| **L-1** (P3e's sketch cites `localData_fin`'s `pi_ord`, whose `LCert` hypotheses P3e lacks) | P3e's sketch and docstring now go through `fibre_complete` (S8): `eq_of_expansion` identifies `v.asIdeal` with the fibre's `P i`, and S8's `ramificationIdx = e_w` is the order. Estimate 100–300 → 50–150 |
| **L-2** (`piHat` redundant: checked fibres are monic) | **Kept**, with a docstring note that on every fibre P3c–P3e quantify over `π` is monic (`monic_of_checkIrrQZ`), so `piHat fw.π = toPoly fw.π`; kept so the statements survive a non-monic encoding. No statement changed |
| **L-3** (bookkeeping steps 2–3 use) | Recorded in the proof plan (§Statements, sketches P3d and P4; §The mathematics, step 2): `wdivFun`'s linearity in `m`; `u_E` **defined** as P3d's right-hand side for `(s′, mE)`; step 3's sister places via `fibre_complete`, `placeIs_inj`, `placeIs_disjoint` and `inDisc` |
| P3d's estimate | S8 already gives `e`, `f` and fibre completeness, so the witness bookkeeping is done: 800–1,600 → **500–1,100**. P3 2,400–4,900 → **2,050–4,250** (under T2's 5,000); G5a 8,500–16,600 → **8,150–15,950** |

Every Lean name the resolutions cite was found in `Risch/` by `grep` (§Commands run, sign-off).
The two draft edits are docstrings only; the draft and tests were recompiled and every mutant's
`old` text re-checked unique (§Commands run, sign-off).

## The lead's decisions on the re-review (2026-11-17), and what v3 changed

The re-review reproduced v2's checklist (116 guards, 16 failure-site rows, run 5 verdict by verdict)
and found P3c false as stated (H-1) and the stated bridge pieces incomplete (M-1). The decisions are
quoted in full in its note (`notes/reviews/2026-11-17-adr38-v2.md`). What v3 changed, by finding:

| finding | v3 |
|---|---|
| **H-1** (P3c `div_on_sheet0` false: its fibre `fw` is not tied to `w`) | P3c takes a checked support (`checkSupp C B mc Bi mci s = true`) and `fw ∈ s.fins`: ADR 0029's fibre check (`π` certified irreducible, `π(α) ≡ 0 mod μ`). Its docstring is corrected: the exponent `k·(deg μ/deg π)` is right **because** `inDisc` forces residue degree 1 over the fibre on sheet 0. The reviewer's counterexample (`RevP3c.lean`: `π = x` for the place `(7, 1)` of `C_g5f`) is a permanent control, verbatim, with guards that the new hypothesis excludes it and the reducible `π = x(x − 7)`, and admits the genuine fibre |
| **M-1** (no stated piece covers step 3's norm identity, or `u_E`'s orders at `E`'s places of degree > 1) | **P3d** `norm_of_wdiv`: on a checked support, if `φ`'s divisor is `wdivFun s m` at every finite place, then `Algebra.norm (RatFunc ℚ) φ = c·Π π̂_fw^{m(w)·(deg μ_w/deg π_fw)}`, `c ∈ ℚˣ`. **P3e** `val_piHat`: `ord_v π̂_fw(x) = e_w` at a listed place (ADR 0029 has it in expansion form, `localData_fin`'s `pi_ord`, not as `Place.val`, so it is stated). P3 re-estimated: **2,400–4,900**, above T2's 3,000 at the upper end; the lead raised T2 to 5,000 (Open question 5, decided) |
| **L-1** (RG reachable, so not equivalent) | The reviewer's case is a permanent test: `y² = x³ + 2`, `P = (−1, 1)`, `A = −P`, `D = P − A`, `m = 3`, `E = 5P` on an `ext` fibre, `p = 7` (data `prod/E32Data.lean` from ADR 0029's place producer; the `PCert` from `F ∈ L(6∞)` vanishing to order 5 at `P`). `checkK5` accepts and the run answers `nonTorsion/7/3`; RG is **caught** (§8) |
| **L-2** (H1 is caught; its listing is stale) | H1 removed from `equivalent` in the spec; counted caught (§8) |
| **L-3** (T10 always triggers; a wording slip) | T10 is now **G5c's entry condition**; §Completeness says the order of `a` is `m·D(P) − X(P)` |

## The lead's decisions on the review (2026-11-17), and what v2 changed

The decisions are quoted in full in the review note. What v2 changed, by finding:

| finding | v2 |
|---|---|
| **H-1** (S11/S12 false: `checkPrin` reads orders only within `inp.s`'s witness precision) | **G5-S11 and G5-S12 are withdrawn** from the draft and from this sign-off. Completeness beyond G5-S10 is G5c's, whose scoping centres on witness precision (options (a) and (b), §Completeness). §Completeness is corrected. New stop trigger **T10**: "G5c, or the producer, needs place witnesses beyond `inp.s`'s precision". F-4 and L-2 are noted there. The reviewer's `RevPrec.lean` (`18·D` certified, `24·D` refused) is a permanent test |
| **M-1** (no genuinely false control for check (i)) | The reviewer's R1 (sheet) and R2 (`x`-disc) torsion forgeries on `y² = x³ + 1` (`RevTests.lean`, on `prod/E31Data.lean`) are permanent tests, verbatim, and are now the statement-level controls for check (i) |
| **M-2** (RF survives in a provenance body; RJ, RG; K1; no meaning mutants) | A guard with two answering primes (`prodTwo`: torsion `m = 6` at `p = 3`, `m = 18` at `p = 5`) catches RF. `RevRank.lean` (verbatim) catches RJ. RG is recorded as harmless for soundness and stricter, with its reason (no `ext`-fibre test: on `C_g5f` it would need `d = 3` at the flex). K1 is reclassified as equivalent via G5-S1 (`N = 1`). Five `prop_mutants` for G5-D8 (`.torsion c := True` among them), caught in proofs-on mode by the meaning pins (`rfl`) added to the tests. The reviewer's other mutants (D2r, D3r, K6r, RA–RE) join the spec |
| **M-3** (the evidence misreports the prototype) | §Evidence and the Summary are restated: 127 distinct (curve, `p`) pairs; **only 36 at eligible primes** (`p ≡ 1 mod n`); **four single-disc cases fail the rank check**, one of them at a Weierstrass base point (`det M_4 = 0` over `ℚ`) |
| **L-1** (S12 adds nothing; a fixed producer) | G5c is to state totality for a fixed (verified) producer, and to allow base points from `ext` (§Completeness) |
| **L-2** (presentations of places already in `inp.s`) | noted in G5c's scoping, with H-1 |
| **L-3** (argued control rows) | kept as argued at draft, marked so (as ADR 0027) |
| **L-4** (P3 is the riskiest row; G5c's estimate) | **Open question 2 answered yes**: P3 (as P3a–P3c) and P4 are stated as Lean signatures in Appendix A (`inR_of_regular`, `order_on_branch`, `div_on_sheet0`, `lemmaS5`). G5c's estimate includes the precision extension (row C0) |

## Summary

- **The question.** ADR 0035 refuses an integrand with rational residues whose log part it cannot
  certify, citing `logPartUnproved D`; the cited question is "is some positive multiple of `D`
  principal?", with pessimistic answer `PessTorsion C s D` (GI5-D5). This ADR decides that question
  on **superelliptic curves** `yⁿ = f(x)`, `gcd(n, deg f) = 1`, genus 1–4, by one prime.
- **Two certificates** (witnesses only, rule 9c):
  - **torsion** (`TCert5`): `m ≥ 1` and a principal-divisor certificate for `m·D` (ADR 0029's
    `checkPrin`). Meaning: `m·D` is principal (G5-S4).
  - **non-torsion** (`KCert5`): a prime `p`, `m ≥ 1`, and `X = E − d·A` with `m·D = X + (a)`
    (`checkPrin`), where
    - `A` is a listed **rational, unramified, affine, non-branch** place (`y_A` a `p`-unit);
    - **check (i)**, the single disc: every place of `E ≥ 0` lies in `A`'s residue disc **on
      `A`'s sheet** (`x − x_A` and `y − y_A` topologically nilpotent in each place's residue
      algebra mod `p`; exact, over `ℚ`);
    - **check (ii)**, the rank: the `g × d` Taylor matrix of the holomorphic differentials
      `xⁱ dx/yʲ` at `A` (computed by the checker from `f` and `A`) has a left inverse mod `p`;
    - `p` eligible: odd prime, **`p ≡ 1 (mod n)`**, `f` `p`-integral with unit leading
      coefficient, a Bézout pair for `f̄` squarefree.

    Meaning: `PessTorsion C s D` (G5-S3), through **Theorem K′ in its single-disc form** (G5-S1).
- **The main simplification over the scoping report** (from the prototype,
  `~/scratch/spike-g5proto/REPORT.md` §2): the lift `ψ̃`, the multi-disc bookkeeping, the
  degree-0 lemma and ADR 0029's `reduced_principal` are all gone. With `V = Tᵈ`, Step 8's `δ = 0`
  is already `E = d·A`.
- **Superelliptic structure makes every analytic piece explicit** (§The mathematics):
  - with `p ≡ 1 (mod n)`, `ζₙ ∈ ℤ_p` and the `x`-disc of `A` is `n` sheets
    `y = ζʳ·Y₀(t)` over `ℤ_p⟦t⟧`;
  - **Lemma S′** (`φ̄` constant) needs no specialization theory: Weierstrass degrees per sheet, a
    Vandermonde in `ζ̄`, and "units of `F_p[x, y]/(yⁿ − f̄)` are constant";
  - **the residue step** (tiny Abel's `hres`) is a single pole at `A` and a weighted-degree count:
    no residue theorem on the curve.
- **Completeness, faced** (§Completeness):
  - **G5-S10 (T20′), stage G5b:** if `A` is not a Weierstrass point of `C` (`nonWeier5`: the
    `g × g` Taylor determinant is nonzero over `ℚ`), then **arbitrarily large eligible primes
    exist at which the rank check passes for every `d ≤ g`**. Flexes mod `p` occur at finitely many
    primes only (those dividing the determinant's numerator). Proof: Mathlib's
    `Nat.exists_prime_gt_modEq_one` and one `p`-integral inverse (its first `d` rows are the left
    inverse for every `d`). 500–1,000 lines.
  - **Certificate completeness and totality (v1's G5-S11, G5-S12) are withdrawn** (review H-1):
    they were false as stated. `checkPrin` reads orders only within the place witnesses'
    precision (`ys.length`), and a certificate cannot re-witness a fibre already in `inp.s`. A
    non-torsion certificate needs orders up to about `m·max|D(P)|`, and `m` is a multiple of
    `ord(D̄)` in `Pic⁰(C̄)(F_p)`, about `p^g`. So **the binding obstacle to completeness is witness
    precision, not flexes mod `p`**. Machine-checked: on `y² = x³ + 1` (witnesses of length 24),
    `18·D = div(h³)` is certified and `24·D = div(h⁴)` is refused. **Stage G5c** (deferred, its own
    scoping, stop trigger T9) centres on this: certificate-supplied precision extensions, or
    re-witnessing `D`'s support (§Completeness). 12,000–24,000 lines with the extension.
  - **What completeness cannot give:** a rational non-branch, non-Weierstrass `A` may not exist
    (Faltings: `C(ℚ)` is finite for `g ≥ 2`), and a Weierstrass `A` can never certify classes whose
    reduced `d` reaches its first non-gap (the prototype has one such case). Such inputs end in
    `noCertificate`, honestly characterized (G5-S7).
- **Evidence:**
  - **the prototype** (as recomputed by the review, M-3): 127 distinct (curve, `p`) kernel cases.
    Theorem K′ held in every case (no soundness failure), and every rank failure at `d = g` is at
    a prime dividing `num(det M_g)` (or `det M_g = 0`): T20′'s mechanism. But **only 36 of the 127
    are at primes this ADR allows** (`p ≡ 1 mod n`): 34 single-disc passing every check, 1
    single-disc failing the rank check, 1 multi-disc. Most of the prototype's evidence is for the
    general (`𝒪_r`) form of K′. **Four single-disc cases fail the rank check** (refusals, not
    soundness failures); one, `y³ = x⁵ − 2x⁴ − x² + 1` at `p = 7`, has its base point `(0, 1)` at a
    **Weierstrass point** (`det M_4 = 0` over `ℚ`): its class is uncertifiable with that base at
    every prime;
  - **the draft compiles** (definitions complete; 16 statements `sorry`: G5-S1–S10 and the stated
    proof pieces P3a–P3e, P4);
  - **131 `#guard`s pass** (`Tests.lean` on generated ADR 0029 data, 69 s, max RSS 4,552,468 kB) on the
    test curve `y³ = x⁴ − 7x³ + 1` at `p = 7`, whose base point `A = (0, 1)` is a **flex**, on three
    search curves, on the reviewer's `y² = x³ + 1`, and on `y² = x³ + 2` (v3: an honest certificate
    with `E` on an `ext` fibre). Among them: **the principal forgery**
    `Z − 3A = div(1 + 7g)` (every point in `A`'s disc, `μ` finite, `checkPrin` passing), refused **by
    the rank check alone** while the same `D` passes the torsion check; and the reviewer's **two
    torsion forgeries for check (i)** (R1, R2), refused by check (i) alone;
  - the shared mutation harness: run 6, 62 caught, 7 equivalent, 0 required by a statement, 0 unexplained, meaning mutants 5 caught, exit 0 (§8).
- **Corpus reach: none claimed** (no Lean entry point routes to ADR 0035's run or to `rischG5`).
  Of the corpus's 132 superelliptic entries refused for a nonzero finite residue, **40** have
  `gcd(n, deg f) = 1` (all genus 1, `y³ = quadratic`); 92 have `gcd ≠ 1` (several places at `∞`), out
  of this ADR's scope (Follow-up F-2).
- **Plan:** G5a (soundness) 8,150–15,950 lines (P3 re-estimated in v3 and at sign-off; T2 raised to 5,000, Open question 5), G5b (T20′) 500–1,000, G5c (completeness with the
  precision extension; deferred, its own scoping) 12,000–24,000, composition rows already doubled
  (§Stages).

## Context

- **The prototype** (`spike-g5proto`, `5d7ca425`; `~/scratch/spike-g5proto/REPORT.md`, 2026-11-17).
  Theorem K′ held on every case, with all controls as predicted. Main finding: on the passing side
  of the rank check `ℓ(dĀ) = 1`, so `X̄ ∼ 0` forces `Ē = dĀ`: one disc. In 9 of 79 Picard cases `Ā`
  was a flex mod `p` and the rank check correctly failed.
- **The scoping report** (`~/scratch/g5scope/REPORT.md`, 2026-11-15): the multi-disc K′ with
  `ψ̃ ∈ L(dA)`, 18,000–40,000 lines, superelliptic first.
- **ADR 0027** (genus 2–3 hyperelliptic, on `main`): Theorem K, `kcheck`, T19–T21. What carries
  over is generic (the third explorer's map, this session): `tiny_abel` (`Risch/JacK/Cp/TinyAbel.lean`),
  `Disc.Hyp`, `discOf_hyp`, `log_congr` (T1), `kernel_core` (T6), `res_change`,
  `residue_sum_abstract`, the `Cp` series and base change, `Unram` (`𝒪_r`), `exists_branch_gen`
  (square roots; an `n`-th-root version is a small edit). What does not: every Lemma S piece
  (`spec_global` etc.: norm parity and `ι`), `tr`/`WDiscRes` (ramification index 2), `hrank_std`
  (the `H dx/y` basis), `divisor_factsT8`, `HypRealization`.
- **ADR 0029** (G3–G4, on `main`): `Divisor`, `PrincipalRel`, `wdivFun`, `checkPrin` (D-S6
  `prin_sound`). **Everything is over `ℚ`**: no curve, divisor or `L(D)` over `F_p`, no good-reduction
  notion.
- **ADR 0035** (GI5a, on `main`): the cited `D` (GI5-S7: `N` times `g`'s residues at the listed
  places) and `PessTorsion` (GI5-D5). Its §13 leaves to G5's ADR `PessFaithful`'s controls (a `D`
  where `Pess` holds, one where it fails).
- **ADR 0019** (`Risch/Super/`): the superelliptic realization, `sig` (`y ↦ ζy`), the isotypic
  decomposition `decomp`, `exists_root_ps`. Over a realization's constants, not over `ℤ_p`: reused
  for the algebra, not for the discs.
- **ADR 0034 §6.1** (the lead, 2026-11-17): estimates apply about **2×** to composition proofs.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Coleman, *Torsion points on curves and p-adic Abelian integrals*, Annals 121 (1985), Lemma 3.2, p. 131 | the kernel of reduction is torsion-free for `p ≠ 2` (unramified) | **not re-read for this ADR**; ADR 0027's reading (page image checked there). Theorem K′ is proved here from the library's tiny Abel and T6, not cited |
| Silverman, AEC (2nd ed.), Application VII.3.5, p. 194 | a 2-torsion point in `E₁(ℚ₂)`: `p = 2` genuinely excluded | ADR 0027's reading (not re-read) |
| `~/scratch/spike-g5proto/REPORT.md` and its outputs | the numerical evidence | this session's own work |
| `~/scratch/g5scope/REPORT.md` | the multi-disc K′; §3.3 (completeness and Weierstrass points) | this session's own work |
| Mathlib on the pin | `Nat.exists_prime_gt_modEq_one`, `PowerSeries.exists_isWeierstrassFactorization`, `IsAdicComplete.henselianRing`, `PowerSeries.binomialSeries`, `Polynomial.resultant`, `Matrix.nonsing_inv_mul`, `Polynomial.IsDistinguishedAt` | `#check`ed 2026-11-17 (`~/scratch/adr38/checks.lean`) |

The holomorphic basis `xⁱ dx/yʲ` (`1 ≤ j ≤ n − 1`, `n·i ≤ j·deg f − n − 1`) is derived, not cited: at
`∞` (one place, `e = n`, `ord x = −n`, `ord y = −deg f`) `ord(xⁱ y⁻ʲ dx) = −n·i + j·deg f − n − 1`;
affinely `dx/yʲ` is regular at the branch points (`ord dx = n − 1`, `ord y = 1`) for `j ≤ n − 1`.
The count is `g` (guarded on a grid, `Tests.lean`).

## Scope

**In:**
- curves `C = ⟨n, [−f, 0, …, 0]⟩` (ADR 0029's `Curve`), `n ≥ 2`, `gcd(n, deg f) = 1`, genus 1–4,
  with ADR 0029's base certificates (maximal order, the order at `∞`, a checked support);
- any `D : Mults` on the support (ADR 0035's cited `D` in particular);
- non-torsion certificates at one rational, unramified, affine, non-branch base place `A`, at an
  eligible prime `p` (odd, `p ≡ 1 mod n`, good reduction).

**The lead's exclusions, each as a hypothesis or a stop trigger:**

| exclusion | how | where |
|---|---|---|
| `p = 2` | **hypothesis**: `goodRed5` requires `p ≠ 2` (and `p ≡ 1 mod n`) | G5-D3; guarded (`!goodRed5 2 …`) |
| discs at infinity | **hypothesis**: `A` is a finite listed place (`baseOK` indexes `s.fins`); `E` has no multiplicity at `∞` (`discAll`) | G5-D5, G5-D6; guarded |
| discs at branch points | **hypothesis**: `y_A` a `p`-unit (`baseOK`), so `A` and all of `E` (in `A`'s disc) are non-branch mod `p` | G5-D6 |
| discs of higher degree | **hypothesis**: `A` rational (`deg μ = 1`). `E`'s places may have any degree, but all their conjugates lie in `A`'s (degree-1) disc (check (i)); no other disc is read | G5-D5, G5-D6; guarded (`qz` has degree 3, `π` Eisenstein: its points are ramified over `ℚ_7`, inside the disc) |
| genus `≥ 5` | **the run's scope** (`inScope5`: `outOfScope`); the checker has no genus conjunct (as ADR 0027 v1.1) because Theorem K′'s proof does not use it | G5-D1, G5-D7; stop trigger T8 if a proof needs it |
| plane models | **out**: `superF` recognizes `yⁿ − f` only; a non-superelliptic prototype first (Follow-up F-1) | G5-D1; guarded |
| `gcd(n, deg f) ≠ 1` | **hypothesis** (checker and scope): several places at `∞`; the holomorphic basis and Lemma S′'s "units are constant" change | Follow-up F-2 (92 corpus entries) |
| `p ≢ 1 (mod n)` | **hypothesis** (`goodRed5`): a proof convenience, not a truth condition (the sheets would need `𝒪_r`, ADR 0027's `Unram`) | stop trigger T8 if a proof needs other primes |

**Out (not attempted):** the integration consequence `PessTorsion → ¬ elementary` (ADR 0035 line
512 calls it "S3's/G5's"; Open question 3); a Lean producer (the producer is untrusted Python, as
ADR 0029's); routing.

## Decisions proposed

1. **Recognize, don't redefine.** G5 works on ADR 0029's `Curve`, `Divisor`, `PrincipalRel`,
   `wdivFun`, `checkPrin` and ADR 0035's `PessTorsion`, unchanged. A superelliptic curve is a
   `Curve` with `low = [−f, 0, …, 0]` (`superF`). New files only (`Risch/G5/`).
2. **The single-disc certificate** (G5-D6). The checker computes `s' = s ++ ext`, `D'` padded, `m·D'`,
   `d = deg E`, `X = E − d·A`, `(x_A, y_A)` from `A`'s witness, the holomorphic basis and the
   Taylor matrix. The certificate supplies only `p`, `m`, `ext`, `A`'s index, `E`, the `PCert`, the
   Bézout pair and the left inverse.
3. **Check (i) is exact algebra over `ℚ`** (`nilP`): for a place with residue field `ℚ[z]/(μ)`, `μ`
   monic and `p`-integral, `a ∈ ℤ_(p)[z]/(μ)` has every conjugate in the open disc iff `ā` is
   nilpotent in `F_p[z]/(μ̄)`, iff `ā^{deg μ} = 0`. Applied to `α − x_A` and `ys₀ − y_A`: the place's
   points lie in `A`'s `x`-disc and on `A`'s sheet (`y ≡ y_A`; the other sheets have `y ≡ ζʳ y_A`,
   distinct mod `p` since `p ∤ n` and `y_A` is a unit). No `p`-adic root finding.
4. **Check (ii) is a left inverse over `ℚ`, read mod `p`** (`leftInvP`): `L·M ≡ I (mod p)` with `L`,
   `M` `p`-integral. `L` is a witness; `M` is computed (`taylorM`, exact power series for
   `(xA + t)ⁱ·y_A⁻ʲ·(f(xA + t)/f(xA))^{−j/n}` by the recurrence `F s′ = α F′ s`; checked against
   `sympy.series` independently).
5. **`p ≡ 1 (mod n)`.** Then `ζₙ ∈ ℤ_p` (Hensel on `Xⁿ − 1`, `p ∤ n`), and the `n` points over `x̄_A`
   are `F_p`-rational. Every disc the proof touches (the `n` sheets over `A`'s `x`-disc) is over
   `ℤ_p`. Cost: primes only; T20′ uses Mathlib's primes `≡ 1 (mod n)`.
6. **The checker has no genus conjunct**; `inScope5` (genus 1–4) is the run's. Theorem K′ holds in
   any genus (§The mathematics); genus `≥ 5` is excluded because nothing was tested there (the lead).
7. **The run** (G5-D7; provenance bodies for sign-off: `stepG5`, `searchG5`, `rischG5`): primes in
   increasing order up to `maxP`; at each, the producer's candidate is kept only if it passes its
   check (and, for a non-torsion certificate, names that prime). Refusals: `outOfScope`,
   `noCertificate b`. Soundness holds for every producer (G5-S6).
8. **The meaning** (G5-D8): `nonTorsion` ⇒ `PessTorsion C s D`; `torsion c` ⇒ `c.m·D` principal;
   refusals claim nothing. Realization-free: statements about `FF C` (no realization quantifier, so
   no non-vacuity of realizations is owed; item 10).

## The mathematics: Theorem K′, single disc, superelliptic (our construction; unreviewed)

**Setting.** `yⁿ = f(x)` over `ℚ`, `gcd(n, deg f) = 1`, `R = ℚ[x, y]/(yⁿ − f)` (the maximal order,
`f` squarefree). `p` odd, `p ≡ 1 (mod n)`, `f ∈ ℤ_(p)[x]`, `lc f` a unit, `f̄` squarefree.
`A = (x_A, y_A)` rational, `y_A` a `p`-unit. `t = x − x_A`. `E ≥ 0` of degree `d ≥ 1`, defined over
`ℚ`, `E ≠ d·A`, every point of `E` in `A`'s disc on `A`'s sheet; the Taylor matrix has rank `d` mod `p`.
**Claim:** `N·(E − d·A)` is not principal for any `N ≥ 1`.

**Proof sketch.** Suppose `N·(E − dA) = div φ`, `φ ∈ FF C`.
1. **Sheets (piece P1).** `Y₀ ∈ ℤ_p⟦t⟧` with `Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A` (Hensel: `n y_A^{n−1}` a
   unit); `ζ ∈ ℤ_p` a primitive `n`-th root of 1. Sheet `r`: `y ↦ ζʳ Y₀`. These are the `n` ring maps
   `R → ℤ_p⟦t⟧[1/p]`, `σʳ`-conjugate.
2. **The `y`-free reduction (P3, P4).** `ψ := (x − x_A)^{Nd}·φ` and `ψ′ := φ⁻¹·u_E(x)^N` have no poles
   at finite places (for `ψ′`: `ord_v u_E ≥ E(v)` at `E`'s places, of any degree, by P3e), so they lie in `R`: `ψ = Σ_k b_k(x) yᵏ`, `b_k ∈ ℚ[x]` (`u_E` is **defined** as P3d's right-hand side for `(s′, mE)`, `Π_fw π_fw^{Σ_w mE(w)·f_w}`, so
   step 3's norm identity is P3d verbatim and step 2's bound is P3e plus `valuation_le_one` for the
   other fibres' `π`, which lie in `ℚ[x] ⊂ OC`; sign-off L-3;
   `ψ ψ′ = (x − x_A)^{Nd} u_E^N`). Scale `ψ` to Gauss norm 1.
3. **Weierstrass degrees per sheet (P2, P3).** On sheet `r ≠ 0`, the point `t = 0` is `σʳA`, which is
   not in `div φ` (`E` is on sheet 0 by check (i)), so `φ_r` has `t`-order 0 and `ψ_r = tᴺᵈ·φ_r` has
   order exactly `Nd`; since `ψ_r ∈ ℤ_p⟦t⟧`, `φ_r ∈ ℤ_p⟦t⟧`. On sheet 0, the valuations of `φ` at
   `E`'s places make `ψ₀` divisible by `W(t)^N` (`W = u_E(x_A + t)`, `≡ tᵈ mod p` by check (i)). So
   `wdeg ψ_r ≥ Nd` for every `r` (each `ψ̄_r ≠ 0`: the branch expansions of the nonzero `ψ̄` are
   injective). The norm `∏_r ψ_r = Nm(ψ)(x_A + t) = c·t^{(n−1)Nd}·W^N` (P2 for the first equality;
   P3d, `Nm φ = c·u_E^N/(x − x_A)^{Nd}` from `φ`'s divisor at every finite place, for the second) has
   Weierstrass degree `nNd`.
   Hence **`wdeg ψ_r = Nd` for every `r`**: `φ_r` is a unit power series for `r ≠ 0`, and
   `ψ₀ = (unit)·W^N`.
4. **Lemma S′ (P4).** Let `ψ′ := (x − x_A)^{Nd}·u_E^N/ψ = φ⁻¹·u_E^N ∈ R` (Gauss norm 1, as `ψ ψ′` is
   monic). By step 3, both `ψ̄` and `ψ̄′` have order `≥ Nd` on each of the `n` branches of
   `R̄ = F_p[x, y]/(yⁿ − f̄)` over `x̄_A`. An `s = Σ s_j yʲ ∈ R̄` with order `≥ Nd` on every branch
   is divisible by `(x − x̄_A)^{Nd}`: the branch conditions are a Vandermonde system in `ζ̄ʳ`
   (invertible, `p ∤ n`), giving `tᴺᵈ ∣ s_j(x̄_A + t)`. So `ψ̄ = (x − x̄_A)^{Nd}·χ`,
   `ψ̄′ = (x − x̄_A)^{Nd}·χ′` with `χ, χ′ ∈ R̄`, and `χ χ′ = 1` (from
   `ψ̄ ψ̄′ = (x − x̄_A)^{Nd}·ū_E^N = (x − x̄_A)^{2Nd}`). A unit of `R̄` is constant: its norm is in
   `F_p[x]ˣ`, and with one place at `∞` the weighted degree `max(n·deg s_j + j·deg f)` of a
   non-constant element is positive. So `φ̄ = χ = c̄` and, on sheet 0, `ψ₀/c − tᴺᵈ ∈ p·ℤ_p⟦t⟧`:
   **`φ/c = u·W^N/tᴺᵈ` with `u·W^N = tᴺᵈ + p·B`**, tiny Abel's `Disc.Hyp.spec` with `Z = W^N`,
   `D = tᴺᵈ`, `u = ψ₀/(c·W^N)` a unit.
5. **The residue step (P5).** Tiny Abel's `hres` asks `res_{t=0}(ω_j (φ/c − 1)ᵏ) = 0` on sheet 0 for
   `k ≥ 1`. The differential `η = ω_j (φ/c − 1)ᵏ` has its only pole at `A`. Write
   `(φ/c − 1)ᵏ = ψ_k/(x − x_A)^{kNd}` (`ψ_k ∈ R`) and `ω_j = xⁱ y⁻ʲ dx`. Summing the sheets kills
   every `yᵐ`-component with `n ∤ m`, and sheets `r ≠ 0` contribute no residue (step 3). So the
   residue is `n·res_{x_A}(xⁱ b(x)/(x − x_A)^{kNd} dx)`, where `b` is `ψ_k`'s `yʲ`-coefficient. The
   weighted degree of `ψ_k` is at most `n·kNd` (no pole at `∞`), so
   `deg(xⁱ b) ≤ kNd − 1 − 1/n`, i.e. `≤ kNd − 2`, and the residue is 0. No residue theorem on `C`.
6. **Tiny Abel (reused).** `Λ_j := Σ_{zeros} F_j − Σ_{poles} F_j = 0` for each `ω_j`, `F_j = ∫ω_j`
   on sheet 0 (`ω_j` integral there: binomial coefficients `\binom{−j/n}{k}` are `p`-integral for
   `p ∤ n`). With `N`-fold zeros, `Λ_j(N X) = N·Λ_j(X)`, so `Λ_j(X) = 0`.
7. **Lemma L and T6 (reused, P7).** `Λ ≡ M·δ (mod p^{μ+1})` with `δ_k = e_k(W)` (`μ ≥ 1` by check (i)),
   `M_{j,k} = (−1)^{k+1} c_{j,k−1}` (the Taylor matrix up to column signs); `kernel_core` with
   `hrank` from `leftInvP` gives `δ = 0`, so `W = tᵈ`: every point of `E` is `A`, `E = d·A`,
   contradicting `E ≠ d·A`. ∎

**What makes it single-disc.** Steps 3–4 read only the `n` sheets over `A`'s `x`-disc. No branch
point, no `∞` disc (only a degree count at `∞`) and no disc of degree `> 1` (the sheets are over
`ℤ_p` because `p ≡ 1 mod n`).

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| G5-D1 | `superF`, `supGenus`, `inScope5` | superelliptic recognition, genus, the run's scope | headline statements depend on them |
| G5-D2 | `pInt`, `pZero`, `pUnit`, `polyInt`, `polyZero` | exact `p`-adic reading of rationals | checker |
| G5-D3 | `GoodW`, `goodRed5` | eligible prime and good reduction | checker |
| G5-D4 | `holoIdx`, `sget`, `sMul`, `shiftC`, `powSer`, `taylorRow`, `taylorM`, `leftInvP`, `detQ`, `nonWeier5` | the holomorphic basis, the Taylor matrix, check (ii); non-Weierstrass (G5-S10's hypothesis) | checker; computed sub-data (rule 9c) |
| G5-D5 | `powMod`, `nilP`, `inDisc`, `ratPt` | check (i) | checker |
| G5-D6 | `TorInput5`, `KCert5`, `TCert5`, `extS`, `extD`, `scaleM`, `degE`, `xMults`, `discAll`, `notDA`, `baseOK`, `checkK5`, `checkTor5`, `discRank5` | the certificates and checks | certificate language |
| G5-D7 | `Bounds5`, `G5Refuse`, `G5Result`, `Prod5`, **`stepG5`, `searchG5`, `rischG5`** | the run; **provenance bodies** | rule 9c (which prime and certificate are cited) |
| G5-D8 | `G5Result.Holds` | the meaning | headline |

No proof-side definition is signed off: the headline statements use only the checks above and ADR
0029/0035's signed-off `Divisor`, `PrincipalRel`, `wdivFun`, `PessTorsion`. The helpers of the stated
proof pieces (`qpPoly`, `InR`, `sheetExp`, `shiftQp`, `IntPS`, `baseW`; v2; `piHat`, v3; Appendix A) are
proof-side: they state P3a–P3e and P4 for review, and no headline statement uses them. The tiny-Abel
discs stay internal (as ADR 0027 K1b's `𝒪₂`).

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| G5-S1 | `kprime5` | **Theorem K′** (single disc): `discRank5` passes ⇒ no `N ≥ 1` has `N·X` principal | G5a |
| G5-S2 | `checkK5_discRank` | `checkK5` contains `discRank5` (including `checkSupp`, from `checkPrin`) | G5a |
| G5-S3 | `checkK5_sound` | `checkK5` ⇒ `PessTorsion C s D` | G5a |
| G5-S4 | `checkTor5_sound` | `checkTor5` ⇒ `c.m·D` principal | G5a |
| G5-S5 | `checkK5_checkTor5` | the two certificates exclude each other | G5a |
| G5-S6 | `rischG5_sound` | every answer holds, every producer, all bounds | G5a |
| G5-S7 | `rischG5_src` | where every answer comes from; both refusals characterized (iff) | G5a |
| G5-S8 | `checkK5_nonvacuous` | some input and certificate pass `checkK5` | G5a |
| G5-S9 | `checkTor5_nonvacuous` | some input and certificate pass `checkTor5` | G5a |
| G5-S10 | `exists_good_prime5` | **T20′**: `A` non-Weierstrass ⇒ arbitrarily large eligible primes with full rank for every `d ≤ g` | G5b |
| ~~G5-S11~~ | ~~`certificate_complete5`~~ | **withdrawn in v2** (review H-1: false as stated, witness precision) | G5c, re-scoped |
| ~~G5-S12~~ | ~~`rischG5_total`~~ | **withdrawn in v2** (H-1; and L-1: `∃ prod` adds nothing, G5c states totality for a fixed producer) | G5c, re-scoped |

**Proof pieces of G5-S1 stated now** (v2; Open question 2 answered yes; review L-4). Statements of
G5a, signed off with it (stop trigger T1 covers a change); their helpers are proof-side.

| # | name | statement (informal) | piece |
|---|---|---|---|
| P3a | `inR_of_regular` | on `yⁿ = f`, `f` squarefree (a Bézout pair), an element of `FF C` regular at every finite place is `Σ_{k<n} b_k(x)·yᵏ` with `b_k ∈ ℚ[x]` (`InR`) | P3 |
| P3b | `order_on_branch` | for a checked unramified place `v` with a `ℚ_p`-point `z₀` at `(x_A, η)`, `η` a unit, and the branch `Y` with `Y(0) = η`: for `z ∈ R`, `ord_v z ≥ k` iff `z`'s expansion on `Y` vanishes to order `k` | P3 |
| P3c | `div_on_sheet0` | for a place `w` of a fibre `fw ∈ s.fins` of a checked support (**v3**, re-review H-1), passing `inDisc p x_A y_A`, and `z ∈ R` with `p`-integral coordinates and `ord_v z ≥ k`: `π̂_fw(x_A + t)^{k·(deg μ/deg π)}` divides `z`'s sheet-0 expansion in `ℤ_p⟦t⟧` (the exponent is `k`, as `inDisc` forces residue degree 1) | P3 |
| P3d | `norm_of_wdiv` | **v3** (re-review M-1): on a checked support `s`, if `div φ = wdivFun s m` at every finite place, then `Algebra.norm (RatFunc ℚ) φ = c·Π_{fw, w} π̂_fw^{m(w)·(deg μ_w/deg π_fw)}`, `c ∈ ℚˣ` | P3 |
| P3e | `val_piHat` | **v3** (re-review M-1): at a place `v` witnessed by `w ∈ fw.places`, `fw ∈ s.fins`, `s` checked: `ord_v π̂_fw(x) = e_w` | P3 |
| P4 | `lemmaS5` | **Lemma S′**: under the disc checks (not the rank), `div φ = N·X` ⇒ for some `c₀ ∈ ℚˣ`, `(x − x_A)^{Nd}·φ/c₀ ∈ R` with `p`-integral coordinates `b`, `b₀ ≡ (x − x_A)^{Nd}`, `b_k ≡ 0` for `k ≥ 1` (mod `p`) | P4 |

**Proof sketches** (*our reading*).
- **S1:** §The mathematics, steps 1–7. `checkSupp` (in `discRank5`) makes `wdivFun` meaningful;
  `discAll` gives `E ≥ 0` with every point in the disc (via `nilP`'s lemma: P8); the gcd conjunct
  gives the holomorphic basis.
- **S2:** projection (`checkPrin` contains `checkSupp`).
- **S3:** `prin_sound` gives `m·D′ = X + (a)` on `s′`; `wdivFun` of the padded `D′` on `s′` equals
  `D`'s on `s` (zeros on the extra fibres; `checkSupp` on `s′` keeps the fibres distinct). If
  `k·D = (b)`, then `k·X = k·m·D − (aᵏ) = (bᵐ/aᵏ)`, contradicting S1 with `N = k`.
- **S4:** `prin_sound` with `mE = 0`, and the padding lemma.
- **S5:** S3 and S4.
- **S6, S7:** unfolding `rischG5`/`searchG5`/`stepG5`; S3, S4.
- **S8, S9:** the test certificates `cPA` (`P − A` on `C_g5f`) and `tZ`, by `decide +kernel`
  (risk: stop trigger T5).
- **S10:** let `Δ = det M_g ≠ 0` (`nonWeier5`; `detQ` is `Matrix.det` by Laplace, a lemma). Let `S` be
  the primes dividing `num Δ`, `den Δ`, the denominators of `f`, `s`, `t`, `x_A`, `y_A`, `num(lc f)`,
  `num y_A`, `n`, and the denominators of `M_g`'s entries. `Nat.exists_prime_gt_modEq_one` (with
  `n` and `max(B, S)`) gives `p > B`, `p ≡ 1 (mod n)`, `p ∉ S`. Then `M_g` is invertible over
  `ℤ_(p)` (`Matrix.nonsing_inv_mul`); `L_d := ` the first `d` rows of `M_g⁻¹` is `p`-integral and
  `L_d · M_d = I_d` exactly (`M_d` = the first `d` columns), so `leftInvP` passes for every `d ≤ g`.
  `goodRed5`: `s·f + t·f′ = 1` with `p`-integral data.
- **P3a:** the affine curve `yⁿ = f` is smooth when `f` is squarefree (a common zero of `n·yⁿ⁻¹` and
  `f′` has `y = 0`, so `f = f′ = 0`, excluded by the Bézout pair), so `ℚ[x][y]/(yⁿ − f)` is
  integrally closed and equals ADR 0029's `OC C`. An element regular at every finite place lies in
  `OC C` (a Dedekind domain is the intersection of its localizations at height-one primes).
- **P3b:** `t = x − x_A` is a uniformizer at the non-branch point `(x_A, η)`; `PlaceIs` gives an
  expansion of `FF C` with `w`'s data, which composed with `z₀` is the branch expansion `y ↦ Y(t)`
  (Hensel uniqueness of the branch with `Y(0) = η`); `e = 1` makes orders agree.
- **P3c:** the fibre check (v3's hypothesis) makes `π_fw` irreducible with `π_fw(α_w) = 0`, so the
  roots of `π̂_fw(x_A + t)` are exactly the `x`-coordinates of `v`'s `ℂ_p`-points, minus `x_A`.
  `inDisc` puts every `ℂ_p`-point of `v` in the open disc on sheet 0 (P8), one point over each root
  (residue degree 1 over the fibre on sheet 0); P3b at each of them (over a finite extension) gives a
  zero of order `≥ k` of the sheet-0 expansion at each root of `π̂(x_A + t)`, a distinguished
  polynomial; Weierstrass division in `𝒪⟦t⟧` (Mathlib's
  `PowerSeries.exists_isWeierstrassFactorization`), descended to `ℤ_p` by uniqueness.
- **P3d:** write `φ = z/q`, `z ∈ OC C`, `q ∈ ℚ[x]`. The ideal norm of `(z)` from `OC C` to `ℚ[x]` is
  `Π_v relNorm(v)^{ord_v z}` (`Ideal.relNorm`, multiplicative), with `relNorm(v) = (π)^{f_v}`
  (`Ideal.relNorm_eq_pow_of_isMaximal`; `f_v = deg μ/deg π` is S8's `inertiaDeg` conjunct of
  `fibre_complete`, sign-off), and `relNorm (z) = (Algebra.intNorm z)` (`Ideal.relNorm_singleton`;
  `Algebra.intNorm_eq_norm`, `OC C` free over `ℚ[x]`). Only listed places have `ord_v φ ≠ 0` (`wdivFun`
  is 0 elsewhere), each listed witness is one place and every prime over a listed `π` is listed (`fibre_complete`,
  `placeIs_inj`), and no two fibres share a prime (`placeIs_disjoint`, `checkSupp`'s distinct monic `π`); two generators of one principal ideal of `ℚ[x]` differ by a constant. Mathlib names
  `#check`ed (§Commands run, v3).
- **P3e** (sign-off L-1): `fibre_complete` (S8) gives the fibre's primes `P i` with
  `ramificationIdx = e_w`; `eq_of_expansion` (as in `placeIs_inj`) identifies `v.asIdeal` with `w`'s
  `P i`; so `ord_v π = e_w`. `π̂ = π` on checked fibres (monic). (v3 cited `localData_fin`'s `pi_ord`,
  which needs an `LCert`'s hypotheses P3e lacks.)
- **P4:** §The mathematics, steps 2–4, from P3a–P3e, P1, P2. Bookkeeping (sign-off L-3): (i)
  `wdivFun` is linear in `m` (`wdivFun s (N·m₁ − k·m₂) = N·wdivFun s m₁ − k·wdivFun s m₂`), to present
  `N·(E − d·A)` on `s′` as one `Mults` for P3d; (ii) `u_E` is P3d's right-hand side for `(s′, mE)`;
  (iii) step 3's sister places over `x − x_A` are listed with multiplicity 0: `fibre_complete` for A's
  fibre in `s′`, `placeIs_inj` and `placeIs_disjoint` (no other witness names them), and `inDisc`
  (check (i): sister witnesses fail it, so `mE = 0` there). Combining the sheet-0 factors over
  distinct fibres (coprime distinguished polynomials) is a power-series step inside P4.

## Completeness (the lead: "scoped as carefully as the soundness")

### What T20′ (G5-S10) gives, and what it does not

- **Gives:** for a non-Weierstrass rational `A`, the rank check passes at every `d ≤ g` at all but
  finitely many eligible primes. So **flexes mod `p` (and every Weierstrass degeneration of `Ā`) are
  a finite set of primes**, avoided by taking `p` large: the prototype's 9 multi-disc cases are of
  this kind.
- **Exact hypothesis:** `nonWeier5` (computable), not "`A` is not a flex" in words. For a plane
  quartic (`n = 3`, `deg f = 4`, or `n = 4`, `deg f = 3`) they agree; in genus 4 the determinant is the
  right notion (the prototype's `wdata` ties it to `ℓ(dĀ)` by Riemann–Roch numerically).
- **Does not give a certificate.** At such a prime, a certificate also needs `X = red(m·D)` to lie in
  `A`'s disc (check (i)), and `checkPrin` must be able to read `m·D − X`'s orders (below).
- **Does not apply** when `A` is Weierstrass over `ℚ` (e.g. the test curve's flex `A`). There
  `d ≥` the first non-gap fails at every prime; the run can still succeed for classes with small `d`
  (the test's `2P − 2A`), but no completeness is claimed. The prototype has a genus-4 case of this
  kind (`y³ = x⁵ − 2x⁴ − x² + 1`, `A = (0, 1)`, `det M_4 = 0`; review M-3): its class `red(31(P − A))`
  lies entirely in `A`'s disc and is uncertifiable with base `A` at every prime.
- **T20′ is not the binding obstacle** (review H-1): witness precision is.

### Why v1's T19′ and T21′ were false: witness precision (review H-1)

- **The mechanism.** ADR 0029's `finBand`/`ordFin` read a function's order at a place only below the
  witness's truncation (`oδ < T`, `lo + e ≤ N`, the numerator's order `< N`, `N = w.ys.length`). A
  `KCert5` may add fibres (`ext`), but it cannot re-witness a fibre already in `inp.s`: `checkSupp`
  refuses a duplicate `π`. The function `a` with `m·D′ = X + (a)` has order `m·D(P) − X(P)` at each place
  of `D`'s support (`m·D(P)` where `X` vanishes; v3, re-review L-3), and the checker reads it at the
  sister places of its fibre too, through the denominator.
- **Consequence.** A non-torsion certificate exists only at primes where `m·max|D(P)|` stays below
  `inp.s`'s precision (about 24 in the test data), but `m` is a multiple of `ord(D̄)` in
  `Pic⁰(C̄)(F_p)`, about `p^g` (up to 132 in the prototype). So v1's G5-S11 ("eligible `p`, full rank
  ⇒ a certificate exists") failed for non-torsion `D` at almost every such prime, C4's "`checkPrin`
  is complete" held only relative to the precision, and G5-S12 failed whenever no prime had a small
  enough `m`. The practical reach of non-torsion certificates is "lucky" primes, like `p = 7` on
  `C_g5f`, where `P ≡ A`.
- **Machine-checked** (the reviewer's `RevPrec.lean`, now a permanent test): on `y² = x³ + 1`
  (witnesses of length 24), `D = (2, 3) − (0, 1)`: `checkTor5 iE6 ⟨18, [], PC_h3⟩` passes and
  `checkTor5 iE6 ⟨24, [], PC_h4⟩` is refused, although `24·D = div(h⁴)` is principal.
- **v2 withdraws G5-S11 and G5-S12** from the draft and from this sign-off.

### G5c: completeness, deferred, re-scoped around witness precision

G5c starts only after its own scoping report and the lead's decision (stop trigger T9). **Its entry
condition is T10** (v3, re-review L-3): the scoping proposes C0's certificate-language change for
sign-off before any build, since H-1 shows G5c cannot avoid it. The scoping
must **centre on witness precision**, choosing between (a certificate-language change either way,
for sign-off):

- **(a) certificate-supplied precision extensions:** the certificate supplies, for listed places, a
  longer `ys`, checked by `checkPlace` and checked to agree with the base witness's prefix, so it is
  the same place (ADR 0029 S8/S9 uniqueness);
- **(b) re-witnessing `D`'s support:** G5 re-witnesses `D` on its own support, with a stated
  `wdivFun` equality between the two witnessed divisors.

Also in G5c's scope:

- **L-2 (presentations of places already in `inp.s`).** `nilP` depends on the witness's generator
  (`μ` monic and `p`-integral, `α` and `ys₀` in `ℤ_(p)[z]/(μ)`). For new places of `E` a good
  presentation always exists (`z = x_P`; `y_P ∈ ℚ(x_P)` because every conjugate is on sheet 0; Hensel
  uniqueness in `ℤ_p[z]/(μ)` gives `y_P ∈ ℤ_(p)[x_P]`). A place of `E` already in `inp.s` keeps
  `inp.s`'s presentation: option (a) or (b) must also allow a re-presentation.
- **F-4 (the producer)** is affected the same way: it must emit precision extensions (or the
  re-witnessed support) as well as `m`, `red_A(m·D)` and the `PCert`.
- **L-1 (a fixed producer).** v1's `∃ prod b` form added nothing beyond S10 + S11 (the producer can
  be an oracle) and cannot discharge item 13's `ImplDecides` for the producer the integrator will
  use. G5c states totality **for a fixed (verified) producer**. It should also allow the base point
  to come from `ext` (`KCert5` already allows it), so a non-Weierstrass rational point outside
  `inp.s` serves.
- **The mathematical pieces** of v1's T19′ remain (table below), with the precision extension added.

| piece | content | lines (guess) |
|---|---|---|
| C0 | **the precision extension** (option (a) or (b)): its check, the prefix/`wdivFun` agreement lemma, `checkPrin`'s soundness and completeness on the extended witnesses; the producer's side (F-4) is untrusted | 1,500–3,000 |
| C1 | Riemann's inequality over `ℚ` (`ℓ(D) ≥ deg D − g + 1`) for superelliptic curves, so `red_A(m·D)` exists (ADR 0029 proves uniqueness, D-S8, not existence) | 1,500–3,000 |
| C2 | the reduction homomorphism: `m·D̄ = 0` in `Pic⁰(C̄)` ⇒ `X̄ ∼ 0`. Specialization of principal divisors at **every** point of `C̄`, including branch points, `∞` and points of degree `> 1` (`𝒪_r`): the discs the soundness avoids. ADR 0027's K6 needed 6,350 lines for the hyperelliptic analogue | 5,000–10,000 |
| C3 | `Pic⁰(C̄)(F_p)` finite (an `m` exists): pigeonhole on reduced representatives along `Ā` over `F_p` (Riemann's inequality over `F_p`) | 1,000–2,000 |
| C4 | `ℓ(dĀ) = 1` from full rank (the residue pairing on `C̄`, step 5's argument in characteristic `p`), so `X̄ ∼ 0` gives `Ē = dĀ`; `p`-integral presentations for `E`'s places (L-2); `checkPrin` complete **relative to C0's extended witnesses** | 2,000–4,000 |
| C5 | assembly, totality for a fixed producer (composition, ×2) | 1,000–2,000 |
| **total** | | **12,000–24,000** |

**Recommendation (unchanged in substance):** build G5a (soundness) and G5b (T20′) first, merge at
that milestone, and scope G5c separately. Without G5c the run is sound, its refusal is characterized
(G5-S7), and T20′ shows the rank check is not the obstacle; witness precision is.

### What no completeness theorem can give in this design

- **No base point.** `A` must be rational, affine, non-branch and (for T20′) non-Weierstrass. For
  `g ≥ 2`, `C(ℚ)` is finite (Faltings) and may contain only `∞`. Such inputs end in `noCertificate`.
  The corpus: of the 40 in-scope targets (all genus 1, `y³ = quadratic`, 5 curves), 34 have a
  rational non-branch point of small height (`|num| ≤ 30`, `den < 8`); 6 (two curves,
  `y³ = 27x² + 4`, `y³ = 27x² − 54x + 52`) have none in that box. A base point over a number field
  (split at `p`) is Follow-up F-3.
- **A Weierstrass base point** (over `ℚ`) cannot certify classes whose reduced `d` reaches its first
  non-gap; another base point is needed (from `ext` too, L-1).
- **Torsion `D` is answered** whenever a principal certificate for some `m·D` is produced; the run
  does not search for `m` itself (the producer does). The same precision bound applies to torsion
  certificates (`RevPrec.lean`: `m = 24` refused).

## Statement-level controls

Rows marked "argued" have no machine-checked control; that is accepted at draft, as in ADR 0027
(review L-3).

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| S1, S3 | check (ii) (`leftInvP`) | **the principal forgery**: `Z − 3A = div(1 + 7g)` on `C_g5f`, `p = 7`: every other conjunct passes (guarded one by one), `checkK5` refuses (guard), `checkTor5` accepts it (guard); mutant K10 accepts it |
| S1, S3 | `E ≠ d·A` (`notDA`) | `E = A`, `D = 0`: `X = 0` is principal; only `notDA` refuses (guard; mutant K8) |
| S1, S3 | `d ≥ 1` | `E = 0`: `X = 0` principal (guard; mutant K7) |
| S1, S3 | check (i) (`discAll`/`inDisc`) | **machine-checked, genuinely false** (the reviewer's R1, R2; v2, M-1). On `y² = x³ + 1` (`E(ℚ) ≅ ℤ/6`) at `p = 7`: **R1 (sheet)** `D = (0, −1) − (0, 1)`, torsion (`3D = div((y+1)/(y−1))`, `checkTor5` passes), `E = (0, −1)`: every `checkK5` conjunct but the disc check passes, and inside `inDisc` only the sheet half refuses. **R2 (`x`-disc)** `D = (2, 3) − (0, 1)`, torsion (`6D` principal, `checkTor5` passes): every conjunct but check (i) passes. Both refused at every `p ≤ 100` and through the run (`noCertificate`). Dropping (i) (K6r), its sheet half (D3r) or its `x` half (D2r) gives a false `nonTorsion` on a torsion `D`. As predicted, they need `N ≥ 2` (6 and 3): over `ℚ`, `ℓ(dA) ≤ ℓ(dĀ)`, so with the rank passing no `N = 1` counterexample exists. Also: `P′ − 2A` on `C_g5f` (off `A`'s sheet) passes `checkPrin` and the rank and is refused by (i) alone (guards; mutant K6); its torsion status is not known |
| S1 | `p ≠ 2` | argued: Silverman Application VII.3.5 (`E₁(ℚ₂)` has 2-torsion); T1 fails at `p = 2` (ADR 0027's TC4) |
| S1 | good reduction (`f̄` squarefree, `lc f` a unit) | argued: ADR 0027's TC3 (torsion with the disc pattern at a singular point, `p = 3`); here `13 ∣ disc f` and `goodRed5 13` fails (guard) |
| S1 | `y_A` a `p`-unit (non-branch) | argued: at a branch point the sheets coincide mod `p`; step 3's per-sheet count fails. `baseOK` refuses the genuine rational place `(1, 7)` on `C_g5q` at `p = 7` (guard; mutant B4); in `checkK5` the Taylor matrix's `1/y_A` entries are not `p`-integral (guard), so `leftInvP` refuses too |
| S1 | `gcd(n, deg f) = 1` | argued: with several places at `∞`, `xⁱ dx/yʲ` with these indices need not be holomorphic, and step 5's degree count fails. Machine-checked that the conjunct is live: on `C_g5q` (`gcd = 2`) every other conjunct passes and only the gcd refuses (guards; mutant K2) |
| S1 | `p ≡ 1 (mod n)` | **not necessary for truth** (Theorem K′ holds for `p ∤ n` through `𝒪_r`); a proof convenience. No control |
| S10 | `nonWeier5` | the flex `A` on `C_g5f`: the determinant is 0 (guard); at `d = 3` no left inverse exists at any prime (column 2 of `taylorM` is zero, guard) |
| S10 | `y_A ≠ 0` | at a branch point `y_A = 0`, `pUnit` fails at every prime |
| P3c | `fw ∈ s.fins`, `checkSupp … s` (v3) | **machine-checked parts** (`RevP3c.lean`, re-review H-1): `C_g5f`, `p = 7`, `w` the place `(7, 1)`, `fw = ⟨x, [w], []⟩`, `z = x − 7`, `k = 1`: every computable hypothesis holds, and the conclusion `t − 7 = t·q` is refuted in `ℚ_7⟦t⟧` (proved); the specialization of the `sorry`'d theorem is argued. v3's guards: `fw` and the reducible `x(x − 7)` fail the fibre check |

## Evidence

- **The prototype** (`spike-g5proto`, `5d7ca425`), **as recomputed by the review** (M-3;
  `~/scratch/review-adr38/py/t20check2.py`: Taylor matrices by `sympy.series`, ranks over `F_p`,
  `det M_g` over `ℚ`, on every kernel case of `out_family.txt`, `out_super.txt`, `out_super2.txt`).
  v1 repeated the prototype report's "132 kernel cases: 119 single-disc, all passing every check; 13
  multi-disc, where the rank check fails". **That was wrong in two ways:**
  - **Four single-disc kernel cases fail the rank check:** `y⁴ = x³ + 14x + 1` at `p = 7`;
    `y³ = x⁵ − 2x⁴ + x³ − x² + x + 1` at `p = 5`; `y³ = x⁵ − x³ − x² − x + 1` at `p = 5`;
    `y³ = x⁵ − 2x⁴ − x² + 1` at `p = 7`. These are refusals, not soundness failures. The last has
    `det M_4 = 0` over `ℚ`: `A = (0, 1)` is a Weierstrass point, and its kernel element
    `red(31(P − A))` lies entirely in `A`'s disc and is uncertifiable with base `A` at every prime.
  - **Only 36 of the 127 distinct (curve, `p`) pairs are at primes this ADR allows**
    (`p ≡ 1 mod n`): 34 single-disc passing every check, 1 single-disc failing the rank check, 1
    multi-disc. Only 1 of the 9 Picard multi-disc cases is eligible (`y³ = x⁴ − 2x³ − 2x² + x + 1`,
    `p = 7`, `det = −7/9`); the other 8 are at `p = 5 ≢ 1 (mod 3)`. So most of the prototype's
    evidence is for the general (`𝒪_r`) form of K′, not for this ADR's eligible primes.
  - **What stands:** the review's rank agrees with the prototype's in every case; no case
    contradicts Theorem K′; and every rank failure at `d = g` is at a prime dividing `num(det M_g)`
    (or `det M_g = 0`), T20′'s mechanism. (The prototype's 132 against 127 is a deduplication
    difference: `out_super2` repeats some curves.)
- **The draft** (Appendix A): `lake env lean ~/scratch/adr38/Draft.lean` compiles; 16 `sorry`
  warnings (G5-S1–S10, P3a–P3e, P4), no error.
- **The tests** (Appendix B; data `prod/G5Data*.lean`, generated by ADR 0029's producer with added
  curves, `prod/prod.py --g5 …`, the reviewer's `prod/E31Data.lean`, and v3's `prod/E32Data.lean`):
  **131 `#guard`s pass**, 69 s, max RSS 4,552,468 kB (4.34 GiB). Six curves: `C_g5f` (the main one), `C_g5fk` (`C_g5f` with the
  fibre `x² − x + 7`), `C_g5q` (`y² = x⁴ − 5x³ − 25x² + 77x + 1`, `gcd(2, 4) = 2`), `C_g5x`
  (`y³ = 49x² + 7`), found by v1's survivor searches (§8), the reviewer's `C_e31` (`y² = x³ + 1`), and
  `C_e32` (`y² = x³ + 2`, v3, the reviewer's L-1 case).
  - **The re-review's tests (v3):** `RevP3c.lean` verbatim (P3c's counterexample: its computable
    hypotheses hold, the genuine fibre is `x − 7`, and `t − 7 = t·q` has no solution in `ℚ_7⟦t⟧`,
    proved), with v3's guards that P3c's new hypothesis excludes it (`FW_bad` and the reducible
    `x(x − 7)` fail `checkFibre`; `S_g5f`'s fibre over `x` does not contain `(7, 1)`) and admits the
    genuine fibre; and **the `ext`-fibre certificate** on `y² = x³ + 2` (RG's test): `checkK5` accepts,
    the run answers `nonTorsion/7/3`, `deg E` is 1 on `s′` and 0 on `inp.s`; negative controls: the
    wrong multiple, `E` on its conjugate (off `A`'s disc), the wrong base point.
  - **The review's tests (v2, verbatim):** R1 and R2 (check (i)'s genuine controls), `RevRank`
    (a rank-deficient `3 × 4` Taylor matrix with a diagonal-only `L`, refused), `RevPrec` (the
    precision bound: `18·D` certified, `24·D` refused).
  - **v2's own:** the run with two answering primes (`prodTwo`, cites the first); the meaning pins
    (each case of `G5Result.Holds`, by `rfl`).
  - **Honest:** `P − A`, `2P − 2A`, `P − A` with `m = 2`, `A − P` (base point `P`), `P − A` with the
    third fibre supplied as `ext`; the torsion certificate for `Z − 3A`; the run on each.
  - **Forgeries and controls:** the principal forgery; `3P − 3A` at the flex (honest, refused: the
    completeness boundary); `m = 0`; the wrong multiple; a bad prime; a wrong Bézout pair; the base
    point at a degree-2 place; `E` off the sheet; `E = 0`; `E = A`; a negative multiplicity with
    `d = 1`; a multiplicity at `∞`; a malformed `E`; wrong left inverses; a non-superelliptic curve;
    the run with a certificate at the wrong prime, a forged certificate, a torsion certificate for the
    wrong `D`, an out-of-scope curve.
  - **Independent expectations:** the Taylor matrices against `sympy.series` (`prod/tay.py`); the
    principal function's divisor by hand (`f − 1 = x³(x − 7)`; `(50 − 7x)³ − f = −(x − 7)·π`).
- **A defect caught while writing the tests:** my first inverse for `1 + 7g` used
  `y² + cy + c²` for `(y + c)⁻¹·(y³ + c³)`; `checkTor5` refused it (the product check). Fixed
  (`y² − cy + c²`).

## The certificates and their sizes (untrusted)

The test certificates are small (`m ≤ 2`, `d ≤ 3`). In the prototype `m ≈ p^g` (up to 132) and
the exact heights of `X` grow like `m²`; ADR 0029's `PCert` for `h` with `div h = m·D − X` is the
large part. Not measured in Lean here: stop trigger T6 covers test memory.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `C`, `B`, `mc`, `Bi`, `mci`, `s` | `checkK5`, `checkTor5` | ADR 0035's base certificate (witnesses of the curve's maximal orders and support), passed through; `checkSupp` re-checks them (inside `checkPrin`) |
| `D` | same | **problem data, computed by ADR 0035's run** (`scaleD (denLcm ρ) ρ`, GI5-S7); G5's statements hold for any `D` |
| `p`, `m` | `KCert5`, `TCert5` | witnesses (any value whose check passes is sound) |
| `ext` | same | witnesses (fibre witnesses, each re-checked by `checkSupp` on `s′`) |
| `A` (an index) | `KCert5` | witness; `x_A`, `y_A` **computed** from the indexed place |
| `E` | `KCert5` | witness (the effective part of `X`) |
| `pc` | both | witness (`checkPrin`) |
| `gw` | `KCert5` | witness (Bézout pair) |
| `L` | `KCert5` | witness (left inverse) |
| `s′`, `D′`, `m·D′`, `d`, `X`, the holomorphic basis, the Taylor matrix, `f` | — | **computed** by the checker |
| the producer | `rischG5` | untrusted; supplies witnesses only |

No sub-problem is cited: the answers carry certificates, and the refusals carry only the bounds.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | result | where |
|---|---|---|
| `p = 2`, `p ∣ n`, `p ≢ 1 (mod n)`, `p` composite (`49 ≡ 1 mod 3`) | refused by `goodRed5` | guards |
| bad reduction (`p = 13 ∣ disc f`) | refused (Bézout pair not 13-integral) | guard |
| `D = 0` | non-torsion impossible (`E = 0`: `d ≥ 1` fails; `E = A`: `notDA` fails); torsion with `a = 1` passes (`0` is principal) | guards |
| `m = 0` | refused (both checks) | guards |
| `E = 0`, `E = d·A`, `E` negative, `E` at `∞`, `E` malformed | refused | guards |
| empty `L`, zero rows of `L` | refused (`leftInvP`) | guards |
| wrong Bézout pair; a zero `PCert` (`a = 0`) | refused | guards |
| `a = 1` where the divisor is not 0 | refused by `checkPrin`'s orders | guard (`checkTor5 iZ {tZ with pc := PC_1}`) |
| genus 0 | `holoIdx` empty, so `leftInvP` needs `L·0 = I`: impossible; `inScope5` false | argued (genus-0 curves have no test data; `holoIdx` length guarded on a grid) |
| repeated factors in `E` (`2P`) | handled | guards |
| non-superelliptic or `gcd ≠ 1` curves | refused / out of scope | guards |
| `D` not from ADR 0035 (outside the call-site shape) | statements hold for any `D` | every test uses hand-made `D` |
| the zero derivation, characteristic `p` | not applicable: no derivation; `p` enters only through the checks | — |

### 3. Honest-input controls (every reject exit)

- `outOfScope`: `C_g5f` (genus 3), `y³ = x² + 1` and `y² = x³ + 1` (genus 1) are in scope (guards).
- `noCertificate`: an honest producer at `p = 7` makes the run answer `nonTorsion/7/1`; a torsion
  producer makes it answer `torsion/1` (guards).
- every `checkK5` conjunct: the honest certificates `cPA`, `c2PA`, `cPAm2`, `cAP`, the `ext` case
  and v3's `cRG` (`E` itself on the `ext` fibre, `y² = x³ + 2`) pass (guards).

### 4. No unstated signatures

Every stage has stated lemmas (S1–S10). **P3 (the bridge) and P4 (Lemma S′) are stated now as Lean
signatures** (P3a–P3c, P4; Appendix A; Open question 2 answered yes by the lead, review L-4; P3c
corrected and P3d, P3e added in v3, re-review H-1 and M-1). The
remaining pieces (P1, P2, P5–P8) are proof-internal; their statements are fixed at build (they
involve no signed-off definition and are each an instance of a library pattern: `exists_branch_gen`,
tiny Abel's `hres`, `discOf_hyp`, `kernel_core`).

### 5. Path coverage

`rischG5`: `inScope5` → `searchG5` → `stepG5` → (`checkK5` | `checkTor5` | none) → answer or
`noCertificate`. Every branch is a stated statement's case (S6, S7). End-to-end path tests: the run on
`iPA` (non-torsion), `iZ` (torsion), refusals, R1/R2 through the run (`noCertificate`), and a producer
answering at two primes (`prodTwo`: the run cites the first; guards). **Not through ADR 0035's run**: see item 6.

### 6. Stand-ins

- **`D` is hand-supplied** in every test, not computed by `rischGC5`'s `logPartUnproved`. Before G5a's
  sign-off of completeness-free soundness this does not matter (S3 holds for any `D`); for the end-to-end
  claim, re-run with a curve where `rischGC5` refuses with `logPartUnproved D` (to be built at G5a).

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a false `nonTorsion`: `X` principal up to a multiple | `kprime5`, `checkK5_sound` |
| `X` not linearly equivalent to `m·D` | `checkK5_sound` (through `prin_sound`) |
| a point of `E` outside `A`'s disc or on another sheet | `kprime5` (`discRank5`'s `discAll`) |
| `A` a branch point, at `∞`, or of higher degree | `kprime5` (`baseOK`) |
| a bad or even prime | `kprime5` (`goodRed5`) |
| rank deficiency (a Weierstrass `Ā`) | `kprime5` (`leftInvP`) |
| a false `torsion` | `checkTor5_sound` |
| both answers on one `D` | `checkK5_checkTor5` |
| a run answer not from a passing certificate | `rischG5_src`, `rischG5_sound` |
| the padded `D` on the extended support differs from `D` | `checkK5_sound`, `checkTor5_sound` |
| the meaning vacuous (no input passes) | `checkK5_nonvacuous`, `checkTor5_nonvacuous` |
| "never stuck on flexes" false | `exists_good_prime5` |
| `ψ = (x − x_A)^{Nd}·φ` not in `R` (step 2) | `inR_of_regular` |
| a sheet's `t`-order not the place's order (step 3, sheets `r ≠ 0` and `A`) | `order_on_branch` |
| `E`'s zeros not a factor `W` of the sheet-0 expansion over `ℤ_p` (step 3) | `div_on_sheet0` |
| the norm `Nm φ` not `c·u_E^N/(x − x_A)^{Nd}` (step 3: unwitnessed places, residue degrees) | `norm_of_wdiv` |
| `ψ′ = φ⁻¹u_E^N` with a pole at a place of `E` of degree > 1 (step 2) | `val_piHat` |
| `φ̄` not constant (Lemma S′, step 4) | `lemmaS5` |

Not a row in v2: "the run stuck at a good prime" (v1's `certificate_complete5`, `rischG5_total`,
withdrawn by H-1). No statement of this ADR excludes it; it is G5c's (§Completeness).

`python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` (v3):

```
ok   row a false `nonTorsion`: `X` principal up to a multiple: kprime5, checkK5_sound
ok   row `X` not linearly equivalent to `m·D`: checkK5_sound, prin_sound
ok   row a point of `E` outside `A`'s disc or on another sheet: kprime5, discRank5, discAll
ok   row `A` a branch point, at `∞`, or of higher degree: kprime5, baseOK
ok   row a bad or even prime: kprime5, goodRed5
ok   row rank deficiency (a Weierstrass `Ā`): kprime5, leftInvP
ok   row a false `torsion`: checkTor5_sound
ok   row both answers on one `D`: checkK5_checkTor5
ok   row a run answer not from a passing certificate: rischG5_src, rischG5_sound
ok   row the padded `D` on the extended support differs from `D`: checkK5_sound, checkTor5_sound
ok   row the meaning vacuous (no input passes): checkK5_nonvacuous, checkTor5_nonvacuous
ok   row "never stuck on flexes" false: exists_good_prime5
ok   row `ψ = (x − x_A)^{Nd}·φ` not in `R` (step 2): inR_of_regular
ok   row a sheet's `t`-order not the place's order (step 3, sheets `r ≠ 0` and `A`): order_on_branch
ok   row `E`'s zeros not a factor `W` of the sheet-0 expansion over `ℤ_p` (step 3): div_on_sheet0
ok   row the norm `Nm φ` not `c·u_E^N/(x − x_A)^{Nd}` (step 3: unwitnessed places, residue degrees): norm_of_wdiv
ok   row `ψ′ = φ⁻¹u_E^N` with a pole at a place of `E` of degree > 1 (step 2): val_piHat
ok   row `φ̄` not constant (Lemma S′, step 4): lemmaS5
failure-site check passed (18 rows, draft /home/claude/scratch/adr38/Draft.lean)
(exit 0)
```

### 8. Mutation table (the shared harness)

**Spec (v3):** `~/scratch/adr38/mutants_v3.json` (copied to `notes/decisions/0038-mutants.json`): the
same 69 mutants of `Draft.lean` (v1's 58 and the reviewer's D2r, D3r, K6r, RA–RE, RF, RG, RJ) and 5
`prop_mutants` of the meaning G5-D8 as v2; tests `prod/G5Data*.lean`, `prod/E31Data.lean`,
`prod/E32Data.lean` (v3), `Tests.lean`. v3 changes only the listing: **H1 and RG are no longer
`equivalent`** (re-review L-1, L-2), so a survivor of either would be unexplained. Every mutant's
`old` text still occurs exactly once in v3's draft (P3c's change touches none of them).
Command: `nice -n 19 python3 scripts/mutate_common.py <spec> --root ~/scratch/wt-adr38` (no gate
lock: a correctness run, no timing).

| run | spec | tests | result | exit |
|---|---|---|---|---|
| 1 (`mutate.log`) | v1 (58 mutants) | 72 guards | 38 caught, 20 unexplained survivors | 1 |
| 2 (`mutate2.log`) | v1, 7 equivalent and 5 required recorded | 85 guards | 46 caught, 7 equivalent, 5 required, 0 unexplained | 0 |
| 3 (`mutate_t.log`) | v1, the 5 required only, after the survivor searches | 95 guards | K2, K4, B3, B4 caught; K1 survives | 1 (K1 not listed in that targeted spec) |
| **4** (`mutate4.log`, the lead: a single exit-0 record of v1) | v1 final (`mutants_final.json`) | 95 guards | **51 caught, 6 equivalent, 1 required (K1), 0 unexplained** | **0** |
| 5 (`mutate5.log`, v2) | v2 (`mutants_v2.json`) | 116 guards | 61 caught, 8 equivalent, 0 required, 0 unexplained; meaning mutants P1–P5 5 caught (proofs on) | 0 |
| **6** (`mutate6.log`, v3) | **v3** (`mutants_v3.json`) | 131 guards | 62 caught, 7 equivalent, 0 required, 0 unexplained; RG now caught; meaning mutants P1–P5 5 caught (proofs on) | **0** |

**Run 4 against runs 1–3 combined:** H1 (`n·i + n + 1 ≤ j·d` → `n·i + n ≤ j·d`), argued equivalent in
v1, is **caught** in run 4. The guard that catches it is the K2 search curve's: `C_g5q` has
`gcd(2, 4) = 2`, and its test calls `taylorM` directly (every `checkK5` conjunct but the gcd passes),
where the two bounds differ. Inside `checkK5` v1's argument still holds (the gcd conjunct comes first),
so the listing was not wrong, only weaker than the evidence: a caught mutant counts as caught.

**Run 6, the v3 record.** Command (in `~/scratch/wt-adr38`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38/mutants_v3.json --root ~/scratch/wt-adr38`. Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
K1 m>=1: 0 #guard failures, 0 other errors -> survives (equivalent: m ≥ 1 (equivalent via G5-S1, review M-2): with m = 0, checkPrin says X = E − d·A is principal, and every other conjunct is discRank5; G5-S1 at N = 1 says no such certificate exists, so the mutant accepts nothing the original refuses unless Theorem K′ is false. Reaching it would be a counterexample to G5-S1; S3's proof does not use m ≥ 1)
K2 gcd: 1 #guard failures, 0 other errors -> caught
K3 goodRed: 2 #guard failures, 0 other errors -> caught
K4 baseOK: 1 #guard failures, 0 other errors -> caught
K5 checkMults E: 0 #guard failures, 0 other errors -> survives (equivalent: checkPrin (a later conjunct of checkK5) checks checkMults s' (xMults c.E c.A d); xMults only modifies one entry in place, so it has E's shape, and checkMults s' E holds iff checkMults s' (xMults E A d))
K6 discAll: 7 #guard failures, 0 other errors -> caught
K7 1<=d: 0 #guard failures, 0 other errors -> survives (equivalent: with discAll (every multiplicity of E ≥ 0) and notDA (some listed place has positive multiplicity), degE ≥ the degree of that place's μ, which is ≥ 1 because checkPrin's checkSupp checks every listed μ irreducible (IrrCert))
K8 notDA: 1 #guard failures, 0 other errors -> caught
K9 checkPrin: 2 #guard failures, 0 other errors -> caught
K10 rank: 5 #guard failures, 0 other errors -> caught
K11 rank d-1: 9 #guard failures, 0 other errors -> caught
K12 X=E-(d-1)A: 9 #guard failures, 0 other errors -> caught
K13 m·D -> D: 3 #guard failures, 0 other errors -> caught
T1 tor m>=1: 1 #guard failures, 0 other errors -> caught
T2 tor target 0 -> D: 10 #guard failures, 0 other errors -> caught
G1 prime: 1 #guard failures, 0 other errors -> caught
G2 p!=2: 0 #guard failures, 0 other errors -> survives (equivalent: goodRed5 is only reached with n = inp.C.n where superF requires C.Valid (n ≥ 2), and 2 % n = 1 never holds for n ≥ 2, so p % n == 1 already excludes p = 2 (exists_good_prime5 has hf : superF C = some f too))
G3 p%n: 1 #guard failures, 0 other errors -> caught
G4 f int: 1 #guard failures, 0 other errors -> caught
G5 s,t int: 1 #guard failures, 0 other errors -> caught
G6 lc unit: 1 #guard failures, 0 other errors -> caught
G7 Bezout: 2 #guard failures, 0 other errors -> caught
D1 e=1: 0 #guard failures, 0 other errors -> survives (equivalent: on yⁿ = f a finite place is ramified only over a root of f, where checkFibre's expansion forces ys₀ ≡ 0 (mod μ); then ys₀ − y_A ≡ −y_A, a p-unit by baseOK, is not nilpotent, so inDisc fails without the e = 1 conjunct)
D2 x in disc: 1 #guard failures, 0 other errors -> caught
D3 sheet: 6 #guard failures, 0 other errors -> caught
N1 monic: 1 #guard failures, 0 other errors -> caught
N2 mu int: 1 #guard failures, 0 other errors -> caught
N3 a int: 1 #guard failures, 0 other errors -> caught
N4 power deg-1: 20 #guard failures, 0 other errors -> caught
A1 E>=0: 1 #guard failures, 0 other errors -> caught
A2 E inf 0: 1 #guard failures, 0 other errors -> caught
A3 mult 0 skip: 6 #guard failures, 0 other errors -> caught
B1 rational: 2 #guard failures, 0 other errors -> caught
B2 A e=1: 0 #guard failures, 0 other errors -> survives (equivalent: as D1: a ramified finite rational place has y_A = ys₀ = 0, refused by baseOK's pUnit p y_A)
B3 xA int: 1 #guard failures, 0 other errors -> caught
B4 yA unit: 1 #guard failures, 0 other errors -> caught
B5 bounds: 0 #guard failures, 0 other errors -> survives (equivalent: an out-of-range index gives the default PlaceW, whose μ is 0 (natDegree 0), refused by baseOK's deg μ = 1 conjunct)
L1 L int: 1 #guard failures, 0 other errors -> caught
L2 M int: 1 #guard failures, 0 other errors -> caught
L3 L rows: 1 #guard failures, 0 other errors -> caught
L4 identity: 8 #guard failures, 0 other errors -> caught
H1 holo bound: 1 #guard failures, 0 other errors -> caught
H2 powSer sign: 4 #guard failures, 0 other errors -> caught
H3 exponent -j/n: 5 #guard failures, 0 other errors -> caught
H4 shift: 2 #guard failures, 0 other errors -> caught
W1 nonWeier: 1 #guard failures, 0 other errors -> caught
E1 degE weight: 1 #guard failures, 0 other errors -> caught
E2 notDA A: 2 #guard failures, 0 other errors -> caught
E3 extD pad: 3 #guard failures, 0 other errors -> caught
E4 extS: 4 #guard failures, 0 other errors -> caught
S1 inScope g<=4: 2 #guard failures, 0 other errors -> caught
S2 inScope gcd: 2 #guard failures, 0 other errors -> caught
S3 superF low: 1 #guard failures, 0 other errors -> caught
R1 step prime: 1 #guard failures, 0 other errors -> caught
R2 step K: 3 #guard failures, 0 other errors -> caught
R3 step T: 1 #guard failures, 0 other errors -> caught
R4 scope: 1 #guard failures, 0 other errors -> caught
R5 maxP: 1 #guard failures, 0 other errors -> caught
D3r inDisc sheet half dropped: 6 #guard failures, 0 other errors -> caught
D2r inDisc x half dropped: 1 #guard failures, 0 other errors -> caught
K6r discAll disc dropped: 6 #guard failures, 0 other errors -> caught
RA ratPt root sign: 1 #guard failures, 0 other errors -> caught
RB xMults sign: 16 #guard failures, 0 other errors -> caught
RC notDA 0 < to 0 ≤: 2 #guard failures, 0 other errors -> caught
RD taylorRow yA^-1 to yA: 1 #guard failures, 0 other errors -> caught
RE nilP nilpotency to integrality: 12 #guard failures, 0 other errors -> caught
RF searchG5 first to last prime: 1 #guard failures, 0 other errors -> caught
RG checkK5 degree on inp.s: 2 #guard failures, 0 other errors -> caught
RJ leftInvP diagonal only: 1 #guard failures, 0 other errors -> caught
summary: 62 caught, 7 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 torsion c := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 nonTorsion := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 refused := False: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 torsion: the multiple c.m dropped: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 nonTorsion negated: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 5 caught, 0 listed survivors, 0 unexplained survivors []
exit 0
```

**Run 6 against run 5** (verdicts compared with the guard-failure counts removed): the only change is **RG, now caught** (2 guard failures; the harness prints counts, not which guards; v3's only new test that exercises `checkK5`'s degree is `rg/RevRG.lean`), so the summary moves from 61 caught / 8 equivalent to **62 caught / 7 equivalent**. H1 is caught in both runs (by `C_g5q`'s guard, since run 4); v3 only moves it out of the `equivalent` listing. Meaning mutants P1–P5: 5 caught in both.


**Run 5, the v2 record.** Command (in `~/scratch/wt-adr38`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38/mutants_v2.json --root ~/scratch/wt-adr38`. Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
K1 m>=1: 0 #guard failures, 0 other errors -> survives (equivalent: m ≥ 1 (equivalent via G5-S1, review M-2): with m = 0, checkPrin says X = E − d·A is principal, and every other conjunct is discRank5; G5-S1 at N = 1 says no such certificate exists, so the mutant accepts nothing the original refuses unless Theorem K′ is false. Reaching it would be a counterexample to G5-S1; S3's proof does not use m ≥ 1)
K2 gcd: 1 #guard failures, 0 other errors -> caught
K3 goodRed: 2 #guard failures, 0 other errors -> caught
K4 baseOK: 1 #guard failures, 0 other errors -> caught
K5 checkMults E: 0 #guard failures, 0 other errors -> survives (equivalent: checkPrin (a later conjunct of checkK5) checks checkMults s' (xMults c.E c.A d); xMults only modifies one entry in place, so it has E's shape, and checkMults s' E holds iff checkMults s' (xMults E A d))
K6 discAll: 7 #guard failures, 0 other errors -> caught
K7 1<=d: 0 #guard failures, 0 other errors -> survives (equivalent: with discAll (every multiplicity of E ≥ 0) and notDA (some listed place has positive multiplicity), degE ≥ the degree of that place's μ, which is ≥ 1 because checkPrin's checkSupp checks every listed μ irreducible (IrrCert))
K8 notDA: 1 #guard failures, 0 other errors -> caught
K9 checkPrin: 1 #guard failures, 0 other errors -> caught
K10 rank: 5 #guard failures, 0 other errors -> caught
K11 rank d-1: 7 #guard failures, 0 other errors -> caught
K12 X=E-(d-1)A: 7 #guard failures, 0 other errors -> caught
K13 m·D -> D: 1 #guard failures, 0 other errors -> caught
T1 tor m>=1: 1 #guard failures, 0 other errors -> caught
T2 tor target 0 -> D: 10 #guard failures, 0 other errors -> caught
G1 prime: 1 #guard failures, 0 other errors -> caught
G2 p!=2: 0 #guard failures, 0 other errors -> survives (equivalent: goodRed5 is only reached with n = inp.C.n where superF requires C.Valid (n ≥ 2), and 2 % n = 1 never holds for n ≥ 2, so p % n == 1 already excludes p = 2 (exists_good_prime5 has hf : superF C = some f too))
G3 p%n: 1 #guard failures, 0 other errors -> caught
G4 f int: 1 #guard failures, 0 other errors -> caught
G5 s,t int: 1 #guard failures, 0 other errors -> caught
G6 lc unit: 1 #guard failures, 0 other errors -> caught
G7 Bezout: 2 #guard failures, 0 other errors -> caught
D1 e=1: 0 #guard failures, 0 other errors -> survives (equivalent: on yⁿ = f a finite place is ramified only over a root of f, where checkFibre's expansion forces ys₀ ≡ 0 (mod μ); then ys₀ − y_A ≡ −y_A, a p-unit by baseOK, is not nilpotent, so inDisc fails without the e = 1 conjunct)
D2 x in disc: 1 #guard failures, 0 other errors -> caught
D3 sheet: 5 #guard failures, 0 other errors -> caught
N1 monic: 1 #guard failures, 0 other errors -> caught
N2 mu int: 1 #guard failures, 0 other errors -> caught
N3 a int: 1 #guard failures, 0 other errors -> caught
N4 power deg-1: 16 #guard failures, 0 other errors -> caught
A1 E>=0: 1 #guard failures, 0 other errors -> caught
A2 E inf 0: 1 #guard failures, 0 other errors -> caught
A3 mult 0 skip: 6 #guard failures, 0 other errors -> caught
B1 rational: 2 #guard failures, 0 other errors -> caught
B2 A e=1: 0 #guard failures, 0 other errors -> survives (equivalent: as D1: a ramified finite rational place has y_A = ys₀ = 0, refused by baseOK's pUnit p y_A)
B3 xA int: 1 #guard failures, 0 other errors -> caught
B4 yA unit: 1 #guard failures, 0 other errors -> caught
B5 bounds: 0 #guard failures, 0 other errors -> survives (equivalent: an out-of-range index gives the default PlaceW, whose μ is 0 (natDegree 0), refused by baseOK's deg μ = 1 conjunct)
L1 L int: 1 #guard failures, 0 other errors -> caught
L2 M int: 1 #guard failures, 0 other errors -> caught
L3 L rows: 1 #guard failures, 0 other errors -> caught
L4 identity: 8 #guard failures, 0 other errors -> caught
H1 holo bound: 1 #guard failures, 0 other errors -> caught
H2 powSer sign: 4 #guard failures, 0 other errors -> caught
H3 exponent -j/n: 5 #guard failures, 0 other errors -> caught
H4 shift: 2 #guard failures, 0 other errors -> caught
W1 nonWeier: 1 #guard failures, 0 other errors -> caught
E1 degE weight: 1 #guard failures, 0 other errors -> caught
E2 notDA A: 2 #guard failures, 0 other errors -> caught
E3 extD pad: 1 #guard failures, 0 other errors -> caught
E4 extS: 1 #guard failures, 0 other errors -> caught
S1 inScope g<=4: 2 #guard failures, 0 other errors -> caught
S2 inScope gcd: 2 #guard failures, 0 other errors -> caught
S3 superF low: 1 #guard failures, 0 other errors -> caught
R1 step prime: 1 #guard failures, 0 other errors -> caught
R2 step K: 3 #guard failures, 0 other errors -> caught
R3 step T: 1 #guard failures, 0 other errors -> caught
R4 scope: 1 #guard failures, 0 other errors -> caught
R5 maxP: 1 #guard failures, 0 other errors -> caught
D3r inDisc sheet half dropped: 5 #guard failures, 0 other errors -> caught
D2r inDisc x half dropped: 1 #guard failures, 0 other errors -> caught
K6r discAll disc dropped: 6 #guard failures, 0 other errors -> caught
RA ratPt root sign: 1 #guard failures, 0 other errors -> caught
RB xMults sign: 14 #guard failures, 0 other errors -> caught
RC notDA 0 < to 0 ≤: 2 #guard failures, 0 other errors -> caught
RD taylorRow yA^-1 to yA: 1 #guard failures, 0 other errors -> caught
RE nilP nilpotency to integrality: 11 #guard failures, 0 other errors -> caught
RF searchG5 first to last prime: 1 #guard failures, 0 other errors -> caught
RG checkK5 degree on inp.s: 0 #guard failures, 0 other errors -> survives (equivalent: d on inp.s instead of s′ (harmless for soundness, stricter; review M-2): degE inp.s E ≤ degE s′ E (E ≥ 0 by discAll; zip truncates to inp.s). If the mutant accepts and deg D = 0, checkPrin forces deg(E − d′A) = m·deg D = 0, so d′ = deg E = d and the original accepts the same certificate; if deg D ≠ 0, PessTorsion holds anyway (principal divisors have degree 0). It can only refuse honest certificates with E on an ext fibre; no test has one (on C_g5f such an E has d = 3 at the flex, where the rank fails, and P ≡ A mod 7))
RJ leftInvP diagonal only: 1 #guard failures, 0 other errors -> caught
summary: 61 caught, 8 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 torsion c := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 nonTorsion := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 refused := False: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 torsion: the multiple c.m dropped: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 nonTorsion negated: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 5 caught, 0 listed survivors, 0 unexplained survivors []
exit 0
```

Against run 4: K2, K4, B3 and B4 stay caught (by the survivor-search guards, as in run 4); H1 is still in the equivalent listing and is caught, as in run 4 (a caught mutant counts as caught); K1 moves from required to equivalent via G5-S1 (M-2), so `required` is empty; the reviewer's mutants are all caught except RG (equivalent, reason in the log line); RF is caught by the `prodTwo` guard and RJ by RevRank's control.

**Reclassified in v2 (review M-2):**

| mutant | v1 | v2 | reason |
|---|---|---|---|
| K1 (`m ≥ 1` dropped) | required by `checkK5_sound` (structural) | **equivalent via G5-S1** | with `m = 0`, `checkPrin` says `X` is principal and the rest is `discRank5`; G5-S1 at `N = 1` says no such certificate exists. S3's proof does not use `m ≥ 1`, so rule 7's build debt ("remove it and the proof fails") could not be met. Reaching K1 would be a counterexample to G5-S1 |
| RG (`d` on `inp.s` instead of `s′`) | — (the review's) | **equivalent: harmless for soundness, stricter** (**v3: caught**, below) | `degE inp.s E ≤ degE s′ E` (`E ≥ 0`). If the mutant accepts and `deg D = 0`, `checkPrin` forces `deg(E − d′A) = 0`, so `d′ = d` and the original accepts the same certificate; if `deg D ≠ 0`, `PessTorsion` holds anyway. It can only refuse honest certificates with `E` on an `ext` fibre. No such test: on `C_g5f` one needs `d = 3` at the flex (the rank fails), and `P ≡ A (mod 7)` |

**Caught by v2's new tests:** RF (the two-prime run, `prodTwo`), RJ (`RevRank`), D2r, D3r, K6r (R1,
R2: a false `nonTorsion` on a torsion `D`), and the meaning mutants P1–P5 (proofs on, by the meaning
pins).

**Reclassified in v3 (re-review L-1, L-2):**

| mutant | v2 | v3 | why |
|---|---|---|---|
| RG (`d` on `inp.s` instead of `s′`) | equivalent ("no `ext`-fibre test") | **caught** | the reviewer's case is a permanent test: `y² = x³ + 2`, `D = P − A`, `m = 3`, `E = 5P` on an `ext` fibre, `p = 7`; `checkK5` accepts, the mutant reads `d = 0` and refuses. Still harmless for soundness (it only refuses) |
| H1 (`n·i + n + 1 ≤ j·d` → `n·i + n ≤ j·d`) | listed equivalent, caught since run 4 | **caught; unlisted** | caught by `C_g5q`'s direct `taylorM` call (`gcd = 2`). The equivalence held only for `taylorM`'s callers (behind the gcd conjunct), not for `taylorM` itself (G5-D4); v2's reason also cited the withdrawn S11/S12. Unlisted, so removing that guard would show H1 as an unexplained survivor instead of hiding it |

**Argued equivalent (v1's, checked by the review):**

| mutant | reason |
|---|---|
| K5 (`checkMults s′ E`) | `checkPrin` checks `checkMults s′ (xMults E A d)`, and `xMults` keeps `E`'s shape |
| K7 (`1 ≤ d`) | `discAll` (`E ≥ 0`) and `notDA` (a positive multiplicity) give `d ≥ deg μ ≥ 1` (`checkSupp`: every `μ` irreducible) |
| G2 (`p ≠ 2`) | `p % n == 1` with `n ≥ 2` (`superF` needs `C.Valid`) already excludes `p = 2` |
| D1 (`e = 1` in `inDisc`) | a ramified finite place lies over a root of `f`, where `ys₀ ≡ 0`; `ys₀ − y_A ≡ −y_A` (a unit) is not nilpotent |
| B2 (`e = 1` in `baseOK`) | as D1: then `y_A = 0`, refused by `pUnit` |
| B5 (index bounds) | an out-of-range index gives the default witness (`μ = 0`), refused by `deg μ = 1` |

**v1's survivor searches (the lead, 2026-11-17)**, which reached four of v1's five "required"
survivors:

| mutant | search | result | kind |
|---|---|---|---|
| K2 (`gcd(n, deg f) = 1` dropped) | the family `y² = x⁴ + a x³ − (65 + 8a)x² + (112 + 7a)x + 1` (rational points `(0, ±1)`, `(7, ±1)`, `(1, ±7)`), `a ∈ [−6, 6]`, for `f̄` squarefree mod 7 | `a = −5`: `C_g5q`; `P − A` passes every conjunct but the gcd | **reached; caught** |
| K4 (`baseOK` dropped) | places of degree `> 1` whose witness makes `ratPt` read a point in a disc that holds a listed place: `C_g5f` with the fibre `x² − x + 7`; generator `w = y − 1`, so `r = −μ₀/μ₁ = 16807/633 ≡ 0` | `C_g5fk`: base `qa6` (degree 6), `E = A`; every conjunct but `baseOK` passes | **reached; caught** |
| B3 (`pInt p x_A` dropped) | a rational place with `x_A ∉ ℤ_(7)`, `y_A` a 7-unit | `y³ = 49x² + 7`, `(1/7, 2)` (`C_g5x`): only `pInt x_A` refuses at `baseOK` | **reached at `baseOK`; caught**. In `checkK5` structural (`v(f(x_A)) < 0`, so `y_A` is not a unit; the review agrees) |
| B4 (`pUnit p y_A` weakened to `pInt`) | a rational place with `7 ∣ y_A ≠ 0` | `C_g5q`'s `(1, 7)`: only the unit conjunct refuses at `baseOK` | **reached at `baseOK`; caught**. In `checkK5` structural (row `(0, n−1)` is `y_A^{−(n−1)}`; for `y_A = 0`, `M = 0`; the review agrees) |
| K1 (`m ≥ 1` dropped) | none possible | reaching it contradicts G5-S1 | **v2: equivalent via G5-S1** (above) |

Each `equivalent` listing is a debt for the build: remove the conjunct and confirm that the argued
reason holds (for K1: that S3's proof goes through without `m ≥ 1`), and record it here.


### 9. Corpus reach

None claimed. No Lean entry point reaches `rischGC5` or `rischG5`. The corpus's superelliptic
torsion targets (132 entries refused for a nonzero finite residue by ADR 0019's run): 40 in this ADR's
class (genus 1, `gcd = 1`), 92 with `gcd(n, deg f) ≠ 1` (F-2). Measured with
`corpus/sup_results.json` (Commands run), not through Lean.

### 10. Non-vacuity

The meaning is realization-free (`PessTorsion` and `PrincipalRel` are about `FF C`), so no
realization quantifier needs a witness. Non-vacuity of the checks: S8, S9 (failure-site row "the
meaning vacuous").

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

| control | why it is near an honest certificate |
|---|---|
| the principal forgery `cZ` | every conjunct but the rank passes (guarded separately: `checkPrin`, `discAll`, `notDA`, `degE = 3`, `baseOK`) |
| **R1** (review): `E = (0, −1)` on a **torsion** `D` (`y² = x³ + 1`) | every `checkK5` conjunct but the disc check passes (guarded); inside `inDisc` the `x` half passes, the sheet half refuses; `checkTor5` certifies `3D` |
| **R2** (review): `E = (2, 3)` on a **torsion** `D` | every conjunct but check (i) passes (guarded); `checkTor5` certifies `6D`; refused at every `p ≤ 100` |
| `RevRank` (review): a diagonal-only `L` on a rank-deficient `3 × 4` Taylor matrix | `L·M` has the identity's diagonal |
| `RevP3c` (re-review): `π = x` for the place `(7, 1)` | every computable hypothesis of v2's P3c holds (guarded); only v3's fibre hypothesis excludes it |
| `cRG` with `m = 2`, `E` on its conjugate, `A := (0, 0)` (v3) | each changes one field of an honest certificate that passes |
| `E` off the sheet (`P′ − 2A`) | `checkPrin` and the rank pass (guarded) |
| `E = A` | `degE = 1` passes; only `notDA` refuses (guarded) |
| a negative multiplicity with `d = 1` | `checkPrin` passes (guarded) |
| the wrong multiple (`c2PA` with `m = 1` on `P − A`) | `discRank5` passes (guarded) |
| `3P − 3A` at the flex | an honest non-torsion class; only the rank refuses (completeness boundary) |
| the bad prime 13 | a genuinely bad prime (`13 ∣ disc f`) |
| the run with `cZ` | the forgery through the provenance body |

### 13. `ImplSound` and `ImplDecides`

- G5 does not yet implement a level's questions; S3 (the integrator) will present it as the torsion
  question's implementation. **Its negative answer is checkable** (`KCert5`, re-checked by `checkK5`),
  and S3 gives `Pess`: `ImplSound` holds by S3's statement (`checkK5_sound`). No producer determines a
  negative.
- **`ImplExact`/`ImplDecides`:** owed only with a completeness claim, i.e. at G5c, **for the fixed
  producer the integrator will use** (review L-1; v1's `∃ prod` form could not discharge it).
  G5a/G5b make none about the run (S10 is about primes).
- **`PessFaithful` controls** (ADR 0035 §13: "belong to G5's ADR"): `Pess` holds at `P − A` on `C_g5f`
  (S8's certificate, through S3) and fails at `Z − 3A` (S9's, through S4); both guarded.

### 14. Statement check in CI

At G5a's merge, `Test/Adr38Statements.lean` and its negative-control script join `fullsuite.sh` and
`ci.yml`'s trust-base self-tests step in the same merge. It pins G5-S1–S10, P3a–P3e, P4 and the meaning
G5-D8 (each case of `G5Result.Holds`, as the draft's tests already do by `rfl`; review M-2).

## Stages, estimate, stop triggers

**Calibration.** Composition rows (assembling pieces into a statement, refinement, the run's
soundness) are **doubled** (ADR 0034 §6.1); per-piece rows are not.

**G5a (soundness):**

| piece | content | lines (guess) |
|---|---|---|
| P0 | definitions (Appendix A, verbatim) | 400 |
| P1 | `n`-th-root branch over `ℤ_p⟦t⟧` (`exists_branch_gen` with `n·y₀^{n−1}`), `ζ ∈ ℤ_p`, the sheets | 300–600 |
| P2 | sheet expansions `R → ℤ_p⟦t⟧`, integrality, reduction; `Σ_r` sheet `r` `= n·(y⁰-part)` | 600–1,200 |
| P3 | **the bridge to ADR 0029**, stated in v2 as P3a (`inR_of_regular`), P3b (`order_on_branch`), P3c (`div_on_sheet0`), and in v3 P3d (`norm_of_wdiv`), P3e (`val_piHat`): regular at finite places ⇒ in `R`; a place's order = the `t`-order on its branch; a place passing `inDisc` gives the factor `W` over `ℤ_p`; the norm from the divisor; `π`'s order. The least certain row (review L-4): re-centring expansions, zero orders ↔ `W`, `checkMax`'s basis ↔ the power basis, `PlaceIs` uniqueness. **v3 re-estimate** (re-review M-1): P3a–P3c 1,500–3,000 as before; P3d 800–1,600 (Mathlib's `Ideal.relNorm` route; the project has no norm lemma; `HeightOneSpectrum` ↔ witness bookkeeping is the bulk); P3e 100–300. **Sign-off re-estimate:** S8 (`fibre_complete`) already gives `e`, `f` and completeness: P3d **500–1,100**, P3e **50–150** (via S8, L-1) | **2,050–4,250** (v3: 2,400–4,900) |
| P4 | Lemma S′ (steps 2–4), stated in v2 as `lemmaS5` | 800–1,600 |
| P5 | the residue step (step 5) | 400–800 |
| P6 | tiny-Abel discs (`discOf_hyp`), `Λ` as power sums | 300–600 |
| P7 | `taylorM`'s correctness (`powSer`), `hrank` from `leftInvP`, `log_congr`/`kernel_core` | 1,000–2,000 |
| P8 | `nilP` ⇒ conjugates in the open disc | 200–400 |
| S1 | assembly (composition ×2: 500–1,000) | 1,000–2,000 |
| S2–S7 | checker and run soundness, padding, characterization (composition ×2: 500–900) | 1,000–1,800 |
| S8, S9 | non-vacuity (`decide +kernel`) | 100–300 |
| **total** | | **8,150–15,950** (v3: 8,500–16,600) |

**G5b (T20′):** `detQ = Matrix.det`, the prime, the inverse's rows (S10): **500–1,000**.

**G5c (completeness; deferred, re-scoped around witness precision):** **12,000–24,000**, including
the precision extension C0 (§Completeness; review L-4).

**Comparison:** ADR 0027 (genus 2–3 hyperelliptic, K0–K6) estimated 12,500–25,400; its K1–K5 added
14,214 lines and K6 about 6,350.

**Stop triggers:**
- T1: a signed-off statement or definition needs a change.
- T2: P3 exceeds **5,000** lines (3,000 until v3; raised by the lead, 2026-11-17, Open question 5:
  the scope P3d and P3e added), or needs places other than finite unramified ones (`PlaceIs` at
  ramified places or at `∞`). The v3 re-estimate (2,400–4,900) is under the new threshold, and so is the sign-off one
  (2,050–4,250).
  (P3d reads ramified places only through `e_w` in `π`'s order and the norm, not through `PlaceIs`
  expansions at them.)
- T3: Lemma S′ (P4) needs a disc at a branch point, at `∞`, or of degree `> 1` (the lead's
  exclusions).
- T4: the residue step needs a general residue theorem on `C`.
- T5: `decide +kernel` for S8/S9 exceeds 300 s or the parallel memory cap; fallback: prove the
  instances by `norm_num`/`simp` on the unfolded checks.
- T6: test memory above the parallel cap (6,144 MB; now 4.31 GiB).
- T7: a stage exceeds 1.5× its upper estimate, cumulative over the stage (the lead, 2026-11-18:
  a single piece over 1.5× its own estimate does not fire T7; it is recorded and re-projected).
- T8: a proof needs primes `p ≢ 1 (mod n)` (`𝒪_r`) or genus `≥ 5`.
- T9: G5c starts only after its own scoping report and the lead's decision.
- **T10 (v2, review H-1; v3, re-review L-3): G5c's entry condition.** G5c's scoping proposes C0's
  certificate-language change (option (a) or (b), §Completeness) for sign-off before any build: H-1
  shows G5c cannot avoid witnesses beyond `inp.s`'s precision, so this is a known fact, not a
  contingency. Outside G5c, any proof or producer that needs such witnesses stops too.

## Open questions for the lead

1. ~~**G5c:** defer it, or include it now?~~ **Answered (v2):** deferred; S11/S12 withdrawn (H-1); G5c
   re-scoped around witness precision.
2. ~~**Proof-internal statements:** state P3 and P4 as Lean signatures?~~ **Answered yes (v2):**
   P3a–P3c and P4 in Appendix A.
3. **The integration consequence** `PessTorsion → ¬ elementary` (ADR 0035, line 512): S3's
   (integrator) or this ADR's (a G5-S13, needing Liouville's theorem on general curves and the link from
   `DPlace` residues to ADR 0029's `PlaceIs`)?
4. **`p ≡ 1 (mod n)`:** keep it (simpler proof, primes only), or drop it and use `𝒪_r` sheets?
5. **T2's threshold (v3): decided** (lead, 2026-11-17): "raise T2's threshold to 5,000 for P3 (scope
   added by P3d/P3e), recorded in the ADR." T2 now reads 5,000 lines (§Plan, stop triggers).

## Follow-ups

- **F-1:** plane models (a non-superelliptic prototype first; the lead).
- **F-2:** `gcd(n, deg f) ≠ 1` (several places at `∞`): 92 of the corpus's 132 superelliptic torsion
  targets. The single-disc K′ is unchanged; the holomorphic basis and Lemma S′'s "units are constant"
  need the places at `∞`.
- **F-3:** a base point over a number field (split at `p`): for curves with no small rational
  non-branch point (Faltings).
- **F-4:** the untrusted producer for `KCert5` (`m` over `F_p`, `red_A(m·D)`, `p`-integral place
  witnesses, the `PCert`), from the prototype's GP and ADR 0029's Python. **Affected by H-1:** it
  must also emit precision extensions (or the re-witnessed support) and re-presentations of places
  already in `inp.s` (L-2); it belongs with G5c's scoping.

## Commands run (2026-11-17)

**Sign-off** (all from `~/scratch/wt-adr38`, branch `adr38-g5` at `f72a370c` plus the sign-off commit):

| command | result |
|---|---|
| `python3 ~/scratch/adr38/prov/prov38v3.py ~/.claude/projects/-home-claude-risch/1128d01b-….jsonl` | one `Write` of REPORT.md (02:09:18Z) and two `Bash` events that name it without writing it; replayed == file: True; final message (11,541 chars) contains the file: True (brief-check note) |
| the brief-check note's copy against `~/scratch/review-adr38v3/REPORT.md` | `diff`: empty output |
| `grep` in `Risch/` for `fibre_complete`, `eq_of_expansion`, `placeIs_inj`, `placeIs_disjoint`, `placeW_inertiaDeg`, `monic_of_checkIrrQZ`, `wdivFun` | all found (`GC/Places/Fibre.lean:235`, `GC/Div/Bridge.lean:133`, `GC/Div/G3b.lean:113,123`, `GC/Places/Ideal.lean:241`, `NumField/PlaceIrr.lean:32`, `GC/Div/Defs.lean:98`) |
| every mutant's `old` text in the edited draft (L-1, L-2 docstrings) | each occurs exactly once |
| `~/scratch/adr38/assemble.sh && /usr/bin/time -v lake env lean ~/scratch/adr38/All.lean` | 131 `#guard`s pass, exit 0, 16 `sorry` warnings, 0 errors; 1:09.16, max RSS 4,554,556 kB |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` | `failure-site check passed (18 rows, …)`, exit 0 |

**v3** (all from `~/scratch/wt-adr38`, branch `adr38-g5` at `01d58d95` plus v3's commit):

| command | result |
|---|---|
| `python3 ~/scratch/adr38/prov/prov38v2.py ~/.claude/projects/-home-claude-risch/1128d01b-….jsonl` | 2 writes (a `Write`, then a `sed -i` replay) and a `cat`; replayed == file: True; final message contains the file: True (re-review note) |
| the re-review note's copy against `~/scratch/review-adr38v2/REPORT.md` | `diff` of the lines between the note's two `---` separators against REPORT.md: empty output |
| `cd prod && nice -n 19 python3 prod.py --g5 e32 > E32Data.lean` | exit 0, empty stderr (ADR 0029's place producer, `curve_data("e32")` added in the scratch copy) |
| `python3 rg/pts.py` (sympy) | `E = 5P = (108305279/48846121, 1226178094681/341385539669)`; `v₇(x_E + 1) = v₇(y_E + 1) = 1`; `F = 6989x³ + 17379x² + 10344xy − 3369x + 14888y − 18303`; `Nm F = (x + 1)⁵(48846121x − 108305279)` |
| `lake env lean rg/All0.lean` (`#eval taylorM 2 (x³ + 2) (−1) (−1) 1`) | `[[-1]]` (so `L = [[-1]]`) |
| `lake env lean rg/checks3.lean` | `Algebra.norm`, `Algebra.intNorm`, `Ideal.spanNorm`, `Ideal.relNorm`, `Algebra.norm_algebraMap`, `Algebra.intNorm_eq_norm`, `Ideal.spanNorm_singleton`, `Ideal.relNorm_apply`, `Ideal.inertiaDeg`, `Ideal.relNorm_algebraMap` exist (`Ideal.sum_ramification_inertia` deprecated); `Ideal.spanNorm_algebraMap` does not, and is not cited. `Ideal.relNorm_eq_pow_of_isMaximal`, `Ideal.relNorm_singleton`: in Mathlib's `RingTheory/Ideal/Norm/RelNorm.lean` (`grep`) |
| `~/scratch/adr38/assemble.sh && /usr/bin/time -v lake env lean ~/scratch/adr38/All.lean` | **131 `#guard`s pass**, exit 0, 16 `sorry` warnings; 1:08.57, max RSS 4,552,468 kB. (A first attempt failed one of v3's own guards, which wrongly said `S_g5f` has no fibre over `x`; it was rewritten to check that `(7, 1)` is not in that fibre) |
| `python3 scripts/mutate_common.py ~/scratch/adr38/mutants_v3.json --root ~/scratch/wt-adr38` (nice 19, no lock) | 62 caught, 7 equivalent, 0 required, 0 unexplained; P1–P5 5 caught; exit 0 (`mutate6.log`) |
| the same, after a comment-only edit to the draft's Internal header (made while run 6 ran; every mutant's `old` text re-checked unique) | 131 `#guard`s pass, exit 0, 16 `sorry` warnings, 0 errors; 1:08.89, max RSS 4,552,760 kB |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` | 18 rows, exit 0 (`failure-site check passed (18 rows, …)`; each row names a draft lemma) |

**v2** (all from `~/scratch/wt-adr38`, branch `adr38-g5` at `0ac5c788` plus v2's commit):

| command | result |
|---|---|
| `python3 ~/scratch/adr38/prov/prov38.py ~/.claude/projects/-home-claude-risch/1128d01b-….jsonl` | 1 write; replayed == file: True; final message contains the file: True (review note) |
| the review note's copy against `~/scratch/review-adr38/REPORT.md` | `diff` of the lines between the note's two `---` separators against REPORT.md: empty output |
| `lake env lean ~/scratch/adr38/Draft.lean` | compiles; 14 `sorry` warnings; no error |
| `~/scratch/adr38/assemble.sh && /usr/bin/time -v lake env lean ~/scratch/adr38/All.lean` | **116 `#guard`s pass**, no error, 14 `sorry` warnings; 1:08.98, max RSS 4,541,344 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38/mutants_v2.json --root ~/scratch/wt-adr38` (nice 19, no lock) | 61 caught, 8 equivalent, 0 required, 0 unexplained; proofs-on 5/5 caught; exit 0 (`mutate5.log`) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` | 16 rows, exit 0 (`failure-site check passed`; v2 draft) |

**v1:** all from `~/scratch/wt-adr38` (branch `adr38-g5` at `bbdc768b`, `.lake/build` seeded from
`wt-adr26-construn` and rebuilt: `lake build Risch`, 4,611 jobs, exit 0).

| command | result |
|---|---|
| `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr38-reserve-merge.sh` | `bbdc768b` on `main` (the reservation, docs-only) |
| `~/venvs/risch/bin/python -I prod/prod.py --g5 > prod/G5Data.lean` | exit 0 (ADR 0029's producer, `curve_data("g5f")` added in the scratch copy) |
| `~/venvs/risch/bin/python -I prod/wit.py`, `prod/tay.py` | the Bézout pair, `PC_F`; the Taylor matrices (sympy) |
| `lake env lean ~/scratch/adr38/checks.lean` | the seven Mathlib names exist |
| `lake env lean ~/scratch/adr38/Draft.lean` | compiles; 12 `sorry` warnings; no error |
| `~/venvs/risch/bin/python -I prod/prod.py --g5 g5fk g5q > prod/G5Data2.lean`; `… --g5 g5x > prod/G5Data3.lean` | exit 0 (the search curves) |
| `~/scratch/adr38/assemble.sh && /usr/bin/time lake env lean ~/scratch/adr38/All.lean` | **95 `#guard`s pass**, no error, 12 `sorry` warnings; 84.5 s, max RSS 4,516,396 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38/mutants.json --root ~/scratch/wt-adr38` (twice) and `… mutants_t.json …` | §8: runs 1–3; combined 50 caught, 7 equivalent, 1 required, 0 unexplained |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38/Draft.lean` | 13 rows, exit 0 (`failure-site check passed`; v1 draft) |
| corpus scan (`corpus/sup_results.json`, sympy) | 132 residue-refused entries: 40 with `gcd = 1` (genus 1), 92 with `gcd ≠ 1`; small rational base points on 3 of the 5 in-scope curves |

## Appendix A: the Lean draft (`~/scratch/adr38/Draft.lean`, verbatim; draft v3)

```lean
import Risch

/-!
# ADR 0038 draft (G5 on superelliptic curves): the single-disc Theorem K′

The torsion question on ADR 0035's cited divisor `D` (`logPartUnproved D`, `PessTorsion`), for
superelliptic curves `yⁿ = f(x)` (`gcd(n, deg f) = 1`), decided by one prime:
- **torsion:** a principal-divisor certificate for `m·D` (ADR 0029's `checkPrin`);
- **non-torsion:** `m·D ~ X = E − d·A` (ADR 0029's `checkPrin`), where `A` is a rational non-branch
  affine place, every point of `E` lies in `A`'s residue disc mod `p` (check (i): exact
  nilpotency of `x − x_A` and `y − y_A` in each place's residue algebra mod `p`), and the Taylor
  matrix of the holomorphic differentials `xⁱ dx/yʲ` at `A` has rank `d` mod `p` (check (ii): a
  left inverse over `F_p`, checked exactly over `ℚ`).

Everything a certificate carries is a witness (rule 9c): `p`, `m`, the extra fibres, `A`'s index,
`E`, the principal-divisor certificate, the Bézout pair, the left inverse. `X`'s multiplicities,
`m·D`, `d`, `x_A`, `y_A`, the Taylor matrix and the holomorphic basis are computed by the checker.

Definitions complete; statements `sorry` (draft).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

/-! ## G5-D1: superelliptic curves (recognized from ADR 0029's `Curve`) -/

/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : Curve) : Option PQ :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

/-- **G5-D1.** The genus `(n − 1)(deg f − 1)/2` (when `gcd(n, deg f) = 1`). -/
def supGenus (n d : ℕ) : ℕ := (n - 1) * (d - 1) / 2

/-- **G5-D1.** The run's scope (not the checker's): superelliptic, `gcd(n, deg f) = 1`,
`1 ≤ genus ≤ 4` (the lead's exclusion of genus `≥ 5`, 2026-11-17). -/
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree &&
      supGenus C.n f.natDegree ≤ 4
  | none => false

/-! ## G5-D2: `p`-adic reading of rationals (exact) -/

/-- `q ∈ ℤ_(p)`. -/
def pInt (p : ℕ) (q : ℚ) : Bool := q.den % p != 0
/-- `q ∈ p·ℤ_(p)`. -/
def pZero (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) == 0
/-- `q ∈ ℤ_(p)ˣ`. -/
def pUnit (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) != 0
/-- Every coefficient of `a` is `p`-integral. -/
def polyInt (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pInt p (a.coeff i)
/-- Every coefficient of `a` lies in `p·ℤ_(p)`. -/
def polyZero (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pZero p (a.coeff i)

/-! ## G5-D3: good reduction -/

/-- **G5-D3.** The Bézout witness for `f̄` squarefree: `s·f + t·f′ = 1`. -/
structure GoodW where
  s : PQ
  t : PQ
deriving Inhabited

/-- **G5-D3.** `p` is an eligible prime for `yⁿ = f`: prime, odd, `p ≡ 1 (mod n)` (so `p ∤ n`
and the `n` sheets over `A`'s `x`-disc are defined over `ℤ_p`), `f`, `s`, `t` `p`-integral,
`lc f` a `p`-unit, `s·f + t·f′ = 1` (so `f̄` is squarefree of the same degree). -/
def goodRed5 (p n : ℕ) (f : PQ) (w : GoodW) : Bool :=
  decide p.Prime && p != 2 && p % n == 1 &&
  polyInt p f && polyInt p w.s && polyInt p w.t && pUnit p (f.coeff f.natDegree) &&
  w.s * f + w.t * CPolynomial.derivative f == 1

/-! ## G5-D4: the holomorphic differentials and their Taylor matrix at `A` -/

/-- **G5-D4.** The indices `(i, j)` of the holomorphic differentials `xⁱ dx / yʲ` on `yⁿ = f`,
`gcd(n, deg f) = 1`: `1 ≤ j ≤ n − 1`, `n·i ≤ j·deg f − n − 1`. There are `g` of them. -/
def holoIdx (n d : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).flatMap fun j' =>
    let j := j' + 1
    (List.range (j * d + 1)).filterMap fun i => if n * i + n + 1 ≤ j * d then some (i, j) else none

/-- Truncated power series over `ℚ` (coefficient lists). -/
def sget (a : List ℚ) (k : ℕ) : ℚ := a.getD k 0
def sMul (K : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range K).map fun k => ((List.range (k + 1)).map fun i => sget a i * sget b (k - i)).sum

/-- The first `K` coefficients of `f(a + t)`. -/
def shiftC (f : PQ) (a : ℚ) (K : ℕ) : List ℚ :=
  (List.range K).map fun k =>
    ((List.range (f.natDegree + 1)).map fun i =>
      if k ≤ i then f.coeff i * (Nat.choose i k : ℚ) * a ^ (i - k) else 0).sum

/-- `F^α` to `K` terms for `F₀ = 1`, from `F·s′ = α·F′·s`:
`(k + 1)·s_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·s_{k−i}`. -/
def powSer (α : ℚ) (F : List ℚ) (K : ℕ) : List ℚ :=
  (List.range K).foldl (fun s k =>
    if k + 1 < K then
      s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
        (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]
    else s) [1]

/-- **G5-D4.** Row `(i, j)` of the Taylor matrix at `A = (x_A, y_A)`, parameter `t = x − x_A`,
columns `0 … K − 1`: the coefficients of `(x_A + t)ⁱ · y_A⁻ʲ · (f(x_A + t)/f(x_A))^{−j/n}`. -/
def taylorRow (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) (ij : ℕ × ℕ) : List ℚ :=
  let fA := f.eval xA
  let F := (shiftC f xA K).map (· / fA)
  let xi := shiftC (pX ^ ij.1) xA K
  sMul K xi ((powSer (-(ij.2 : ℚ) / n) F K).map (· * yA⁻¹ ^ ij.2))

/-- **G5-D4.** The `g × K` Taylor matrix (rows: `holoIdx`). -/
def taylorM (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) : List (List ℚ) :=
  (holoIdx n f.natDegree).map (taylorRow n f xA yA K)

/-- **G5-D4.** `L·M ≡ I_K (mod p)` for the `K` columns of `M`: every entry of `L` and `M` is
`p`-integral and each entry of `L·M − I` lies in `p·ℤ_(p)` (so `M̄` has rank `K` over `F_p`). -/
def leftInvP (p : ℕ) (L : List (List ℚ)) (M : List (List ℚ)) (K : ℕ) : Bool :=
  L.length == K && L.all (fun r => r.length == M.length && r.all (pInt p)) &&
  M.all (fun r => r.all (pInt p)) &&
  (List.range K).all fun a => (List.range K).all fun b =>
    pZero p ((((L.getD a []).zip M).map fun lr => lr.1 * sget lr.2 b).sum - if a = b then 1 else 0)

/-- Laplace determinant over `ℚ` (G5-S10's hypothesis: `A` non-Weierstrass). -/
def detQ : List (List ℚ) → ℚ
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : ℚ) else -1) * sget r j * detQ (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

/-- **G5-D4.** `A` is not a Weierstrass point of `C` (over `ℚ̄`): the `g × g` Taylor matrix (the
Wronskian of the holomorphic basis at `A`, up to factorials) is nonsingular. -/
def nonWeier5 (n : ℕ) (f : PQ) (xA yA : ℚ) : Bool :=
  detQ (taylorM n f xA yA (supGenus n f.natDegree)) != 0

/-! ## G5-D5: the disc check (check (i)) -/

/-- `a^k mod μ`. -/
def powMod (μ a : PQ) : ℕ → PQ
  | 0 => nred μ 1
  | k + 1 => nred μ (powMod μ a k * a)

/-- **G5-D5.** `a ∈ ℤ_(p)[z]/(μ)` is topologically nilpotent: `μ` monic and `p`-integral, `a mod μ`
`p`-integral, and `(a mod μ)^{deg μ} ≡ 0 (mod p, μ)`. Then every conjugate of `a` in `ℚ̄_p` has
norm `< 1`. -/
def nilP (p : ℕ) (μ a : PQ) : Bool :=
  μ.coeff μ.natDegree == 1 && polyInt p μ && polyInt p (nred μ a) &&
  polyZero p (powMod μ (nred μ a) μ.natDegree)

/-- **G5-D5.** The listed finite place `w` lies in `A`'s residue disc on `A`'s sheet: unramified
(`e = 1`), and `x − x_A`, `y − y_A` are topologically nilpotent at it (`α`, `ys₀` in its residue
field `ℚ[z]/(μ)`). -/
def inDisc (p : ℕ) (xA yA : ℚ) (w : PlaceW) : Bool :=
  w.e == 1 && nilP p w.μ (w.α - pC xA) && nilP p w.μ (lget w.ys 0 - pC yA)

/-- `A`'s coordinates from its witness (a rational finite place: `deg μ = 1`, root `r`). -/
def ratPt (w : PlaceW) : ℚ × ℚ :=
  let r := -(w.μ.coeff 0) / w.μ.coeff 1
  ((w.α).eval r, (lget w.ys 0).eval r)

/-! ## G5-D6: inputs, certificates, the checks -/

/-- **G5-D6.** The torsion question: ADR 0035's curve, base certificate parts, support and cited
`D` (`logPartUnproved D`). -/
structure TorInput5 where
  C : Curve
  B : OrderBasis
  mc : MaxCert
  Bi : OrderBasis
  mci : MaxCert
  s : WSupp
  D : Mults
deriving Inhabited

/-- **G5-D6.** The non-torsion certificate (witnesses only). -/
structure KCert5 where
  p : ℕ
  m : ℕ
  ext : List FibreW
  A : ℕ × ℕ
  E : Mults
  pc : PCert
  gw : GoodW
  L : List (List ℚ)
deriving Inhabited

/-- **G5-D6.** The torsion certificate: `m·D = (a)`. -/
structure TCert5 where
  m : ℕ
  ext : List FibreW
  pc : PCert
deriving Inhabited

/-- The support extended by the certificate's fibres. -/
def extS (s : WSupp) (ext : List FibreW) : WSupp := ⟨s.fins ++ ext, s.inf⟩
/-- `D` padded with zeros on the extra fibres. -/
def extD (D : Mults) (ext : List FibreW) : Mults :=
  ⟨D.fin ++ ext.map fun fw => fw.places.map fun _ => 0, D.inf⟩
/-- `k·D`. -/
def scaleM (k : ℤ) (D : Mults) : Mults := ⟨D.fin.map (·.map (k * ·)), D.inf.map (k * ·)⟩

/-- `deg E` over the finite places: `Σ mult · deg μ`. -/
def degE (s : WSupp) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-- `X = E − d·A` (multiplicities). -/
def xMults (E : Mults) (A : ℕ × ℕ) (d : ℤ) : Mults :=
  ⟨E.fin.modify A.1 (·.modify A.2 (· - d)), E.inf⟩

/-- The listed places with positive multiplicity in `E` all pass `inDisc`; every multiplicity is
`≥ 0`; `E` is zero at infinity. -/
def discAll (p : ℕ) (xA yA : ℚ) (s : WSupp) (E : Mults) : Bool :=
  E.fin.all (·.all (0 ≤ ·)) && E.inf.all (· == 0) &&
  (s.fins.zip E.fin).all fun fm => (fm.1.places.zip fm.2).all fun wk =>
    wk.2 == 0 || inDisc p xA yA wk.1

/-- `E ≠ d·A`: some place other than `A` has positive multiplicity. -/
def notDA (E : Mults) (A : ℕ × ℕ) : Bool :=
  (List.range E.fin.length).any fun i => (List.range (E.fin.getD i []).length).any fun j =>
    (i, j) != A && 0 < (E.fin.getD i []).getD j 0

/-- **G5-D6.** The base point: a listed finite rational unramified place, `y_A` a `p`-unit
(so `A` is not a branch point, mod `p` either), `x_A` `p`-integral. -/
def baseOK (p : ℕ) (s : WSupp) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < ((s.fins.getD A.1 default).places).length &&
  let w := (s.fins.getD A.1 default).places.getD A.2 default
  w.μ.natDegree == 1 && w.e == 1 && pInt p (ratPt w).1 && pUnit p (ratPt w).2

/-- **G5-D6. The non-torsion check** (the checker; no genus conjunct: the scope is the run's).
`m ≥ 1`; superelliptic with `gcd(n, deg f) = 1`; `p` eligible (G5-D3); the base point; `E ≥ 0`,
finite, every point in `A`'s disc (check (i)); `d = deg E ≥ 1` and `E ≠ d·A`; `m·D = X + (a)`
with `X = E − d·A` (ADR 0029's `checkPrin` on the extended support); the left inverse of the
Taylor matrix's `d` columns mod `p` (check (ii)). -/
def checkK5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS inp.s c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPt w).1
    let yA := (ratPt w).2
    let d := degE s' c.E
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p xA yA s' c.E &&
    1 ≤ d && notDA c.E c.A &&
    checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext)) (xMults c.E c.A d) c.pc &&
    leftInvP c.p c.L (taylorM inp.C.n f xA yA d.toNat) d.toNat

/-- **G5-D6. The torsion check:** `m ≥ 1` and `m·D = 0 + (a)`. -/
def checkTor5 (inp : TorInput5) (c : TCert5) : Bool :=
  let s' := extS inp.s c.ext
  1 ≤ c.m &&
  checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext))
    (scaleM 0 (extD inp.D c.ext)) c.pc

/-! ## G5-D7: the run (provenance bodies: `stepG5`, `searchG5`, `rischG5`) -/

/-- **G5-D7.** Bounds: primes are tried in increasing order up to `maxP`. -/
structure Bounds5 where
  maxP : ℕ
deriving Inhabited

/-- **G5-D7.** Refusals: out of scope (not superelliptic, `gcd(n, deg f) ≠ 1`, genus `0` or
`≥ 5`), or no certificate passed at any prime `≤ maxP`. -/
inductive G5Refuse
  | outOfScope
  | noCertificate (b : Bounds5)

inductive G5Result
  | nonTorsion (c : KCert5)
  | torsion (c : TCert5)
  | refused (r : G5Refuse)

/-- The producer (untrusted): per prime, a candidate certificate of either kind. -/
abbrev Prod5 := TorInput5 → ℕ → Option (KCert5 ⊕ TCert5)

/-- **G5-D7.** One prime: the producer's candidate, kept only if its check passes and its prime
is `p` (for a non-torsion certificate). -/
def stepG5 (prod : Prod5) (inp : TorInput5) (p : ℕ) : Option G5Result :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5 inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5 inp t then some (.torsion t) else none
  | none => none

/-- **G5-D7.** The search: the first `p ≤ maxP` whose step answers. -/
def searchG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : Option G5Result :=
  ((List.range (b.maxP + 1)).filterMap (stepG5 prod inp)).head?

/-- **G5-D7. The run.** -/
def rischG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : G5Result :=
  if !inScope5 inp.C then .refused .outOfScope
  else match searchG5 prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

/-! ## G5-D8: the meaning -/

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-D8.** `nonTorsion` claims `PessTorsion` (ADR 0035's GI5-D5) of the cited `D`;
`torsion c` claims `c.m·D` principal; refusals claim nothing. -/
def G5Result.Holds : G5Result → Prop
  | .nonTorsion _ => PessTorsion inp.C inp.s inp.D
  | .torsion c => ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

/-! ## Statements (sorry; for sign-off) -/

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- The disc and rank part of `checkK5` (everything but `checkPrin`), with `checkSupp`. -/
def discRank5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS inp.s c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degE s' c.E
    checkSupp inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p (ratPt w).1 (ratPt w).2 s' c.E && 1 ≤ d && notDA c.E c.A &&
    leftInvP c.p c.L (taylorM inp.C.n f (ratPt w).1 (ratPt w).2 d.toNat) d.toNat

/-- **G5-S1 (Theorem K′, single disc, superelliptic).** If the disc and rank checks pass, no
positive multiple of `X = E − d·A` is principal. -/
theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS inp.s c.ext)
        (xMults c.E c.A (degE (extS inp.s c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  sorry

/-- **G5-S2.** `checkK5` contains `discRank5` (projection). -/
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  sorry

/-- **G5-S3 (soundness of the non-torsion certificate).** -/
theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  sorry

/-- **G5-S4 (soundness of the torsion certificate).** -/
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  sorry

/-- **G5-S5 (consistency).** The two certificates exclude each other on the same `D`. -/
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  sorry

/-- **G5-S6 (the run's soundness).** Every answer holds, for every producer and all bounds. -/
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  sorry

/-- **G5-S7 (where every answer comes from).** Unconditional. -/
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  sorry

end Statements

/-! ## Proof-internal statements of G5-S1: P3 (the bridge) and P4 (Lemma S′)

Stated as Lean signatures in v2 (Open question 2, answered yes; review L-4), for the re-review to
check before the build, as ADR 0027 did for T7/T8. The helpers `qpPoly`, `InR`, `sheetExp`,
`IntPS` and `baseW` are proof-side: no headline statement uses them, so they are not signed off;
P3a–P3c and P4 are, as stated statements of G5a (stop trigger T1 covers a change). v3 (re-review):
P3c takes ADR 0029's fibre check (H-1); P3d (`norm_of_wdiv`) and P3e (`val_piHat`) are added (M-1),
with the proof-side helper `piHat`. -/

section Internal

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

/-- `PQ` (CompPoly) into `ℚ_[p][X]`. -/
noncomputable def qpPoly (p : ℕ) [Fact p.Prime] (a : PQ) : Polynomial ℚ_[p] :=
  (CPolynomial.toPoly a).map (algebraMap ℚ ℚ_[p])

/-- `z ∈ R = ℚ[x, y]/(yⁿ − f)` with coordinates `b`: `z = Σ_{k<n} b_k(x)·yᵏ`. -/
def InR (C : Curve) (z : FF C) (b : Fin C.n → Polynomial ℚ) : Prop :=
  z = ∑ k, algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) (b k)) *
    yF C ^ (k : ℕ)

/-- The expansion of `Σ b_k(x)·yᵏ` at `x = x_A + t` on the branch `y = Y(t)`. -/
noncomputable def sheetExp (xA : ℚ) (Y : PowerSeries ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial ℚ) :
    PowerSeries ℚ_[p] :=
  ∑ k, ((((b k).map (algebraMap ℚ ℚ_[p])).comp (Polynomial.X + Polynomial.C (xA : ℚ_[p])) :
    Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) * Y ^ (k : ℕ)

/-- `f(x_A + t)` as a power series over `ℚ_p`. -/
noncomputable def shiftQp (p : ℕ) [Fact p.Prime] (a : PQ) (xA : ℚ) : PowerSeries ℚ_[p] :=
  (((qpPoly p a).comp (Polynomial.X + Polynomial.C (xA : ℚ_[p])) : Polynomial ℚ_[p]) :
    PowerSeries ℚ_[p])

/-- Every coefficient in `ℤ_p`. -/
def IntPS (F : PowerSeries ℚ_[p]) : Prop := ∀ i, ‖PowerSeries.coeff i F‖ ≤ 1

/-- `A`'s witness on the extended support (as `checkK5` reads it). -/
def baseW (inp : TorInput5) (c : KCert5) : PlaceW :=
  ((extS inp.s c.ext).fins.getD c.A.1 default).places.getD c.A.2 default

/-- **P3a (the bridge: integrality).** On `yⁿ = f` with `f` squarefree over `ℚ` (a Bézout pair),
an element regular at every finite place lies in `R`: `ℚ[x, y]/(yⁿ − f)` is the maximal order
(ADR 0029's `OC C` is the integral closure of `ℚ[x]`). -/
theorem inR_of_regular (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (z : FF C) (hz : ∀ v : HeightOneSpectrum (OC C), Place.val C (.inl v) z ≤ 1) :
    ∃ b : Fin C.n → Polynomial ℚ, InR C z b := by
  sorry

/-- **P3b (the bridge: the order at a `ℚ_p`-point on a branch).** Let `w` be a witness of the finite
place `v` (`PlaceIs`, unramified), and `z₀ ∈ ℚ_p` a root of its `μ` at which the residues are
`x = x_A` and `y = η`, with `η` a `p`-adic unit; let `Y` be the branch of `yⁿ = f(x_A + t)` with
`Y(0) = η`. Then for `z ∈ R`, `ord_v z ≥ k` iff `z`'s expansion on `Y` vanishes to order `k`.
Used at `A` (`η = y_A`, sheet 0) and at the points `(x_A, ζʳ y_A)`, `r ≠ 0` (step 3: `φ` has no zero
or pole there, because check (i) puts `E` on sheet 0). -/
theorem order_on_branch (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (v : HeightOneSpectrum (OC C)) (w : PlaceW)
    (hw : PlaceIs C w v.asIdeal) (he : w.e = 1) (xA : ℚ) (η z₀ : ℚ_[p]) (hη : ‖η‖ = 1)
    (hμ : (qpPoly p w.μ).eval z₀ = 0) (hα : (qpPoly p w.α).eval z₀ = (xA : ℚ_[p]))
    (hys : (qpPoly p (lget w.ys 0)).eval z₀ = η)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQp p f xA) (hY0 : PowerSeries.constantCoeff Y = η)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ) :
    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔
      ∀ i < k, PowerSeries.coeff i (sheetExp xA Y b) = 0 := by
  sorry

/-- **P3c (the bridge: a place in `A`'s disc).** Let `fw` be a fibre of a checked support
(`fw ∈ s.fins`, `checkSupp … s = true`: ADR 0029's fibre check, so `π` is certified irreducible and
`π(α) ≡ 0 mod μ`; v3, re-review H-1), `w ∈ fw.places` a witness of `v`, passing `inDisc p x_A y_A`;
`Y₀` the sheet-0 branch (`Y₀(0) = y_A`, a `p`-unit); and `z ∈ R` with `p`-integral coordinates and
`ord_v z ≥ k`. Then `π̂(x_A + t)^{k·(deg μ / deg π)}` (`π̂ = π/lc π`) divides `z`'s sheet-0 expansion
in `ℤ_p⟦t⟧` (the factor `W` of step 3). The exponent `k·(deg μ/deg π)` is right only because
`inDisc` forces residue degree 1 over the fibre on sheet 0: two points of `v` over one root of `π`
would lie on different sheets (re-review H-1). Without the fibre hypothesis the statement is false
(`RevP3c.lean`: `π = x` for the place `(7, 1)` of `C_g5f`). -/
theorem div_on_sheet0 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  sorry

/-- `π̂ = π/lc π` as an element of `ℚ(x)`. On every fibre P3c–P3e quantify over (`fw ∈ s.fins`,
`checkSupp … s`) `π` is monic (`monic_of_checkIrrQZ`), so `piHat fw.π = toPoly fw.π`; kept so the
statements survive a non-monic encoding (brief check L-2). -/
noncomputable def piHat (π : PQ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (π.coeff π.natDegree)⁻¹ * CPolynomial.toPoly π)

/-- **P3d (the bridge: the norm of a principal function from its divisor;** v3, re-review M-1). On a
checked support `s`, if `φ`'s divisor is the witnessed `wdivFun s m` at every finite place (so `0`
at every unlisted finite place), then `Nm_{FF/ℚ(x)} φ = c · Π_{fw ∈ s.fins} Π_{w ∈ fw} π̂_fw^{m(w)·(deg μ_w / deg π_fw)}`
for a constant `c ≠ 0`. Step 3 uses it for `Nm φ = c·u_E^N/(x − x_A)^{Nd}`: it reads the divisor at
every finite place, including the unwitnessed ones, and each listed place's residue degree. -/
theorem norm_of_wdiv (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (m : Mults) (hm : checkMults s m = true)
    (Y : Divisor C) (hY : ∀ v : HeightOneSpectrum (OC C), Y (.inl v) = wdivFun C s m (.inl v))
    (φ : FF C) (hφ : PrincipalRel C Y 0 φ) :
    ∃ c : ℚ, c ≠ 0 ∧ Algebra.norm (RatFunc ℚ) φ = RatFunc.C c *
      ((s.fins.zip m.fin).map fun fm => ((fm.1.places.zip fm.2).map fun wk =>
        piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))).prod).prod := by
  sorry

/-- **P3e (the bridge: `π`'s order at a listed place;** v3, re-review M-1). At a place `v` witnessed
by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`. Step 2 uses it for
`ord_v u_E ≥ E(v)` at `E`'s places of degree > 1 (no `ℚ_p`-point, so P3b does not apply). Proof
(brief check L-1): `fibre_complete` (ADR 0029 S8) identifies `v.asIdeal` with the fibre's `P i` for
`w` (`eq_of_expansion`, as in `placeIs_inj`), and its `ramificationIdx = e_w` gives the order. -/
theorem val_piHat (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (piHat fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  sorry

/-- **P4 (Lemma S′).** Under the disc checks (check (i), good reduction, the base point, the gcd;
**not** the rank check), if `N·X` is principal with `div φ = N·X`, then `φ` reduces to a nonzero
constant mod `p`: for some `c₀ ∈ ℚˣ`, `ψ = (x − x_A)^{Nd}·φ/c₀` lies in `R` with `p`-integral
coordinates `b`, `b₀ ≡ (x − x_A)^{Nd}` and `b_k ≡ 0 (mod p)` for `k ≥ 1`. -/
theorem lemmaS5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS inp.s c.ext) = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS inp.s c.ext) c.A = true)
    (hE : checkMults (extS inp.s c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS inp.s c.ext) c.E = true)
    (hd : 1 ≤ degE (extS inp.s c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS inp.s c.ext)
      (xMults c.E c.A (degE (extS inp.s c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS inp.s c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS inp.s c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  sorry

end Internal

/-! ## Completeness (stage G5b: T20′; T19′/T21′ withdrawn to G5c, review H-1) -/

/-- **G5-S10 (T20′: good primes where the rank check passes exist).** For a superelliptic curve in
scope, a rational affine point `A` with `y_A ≠ 0` that is not a Weierstrass point (`nonWeier5`),
and a Bézout pair over `ℚ`, there are arbitrarily large eligible primes at which `A` is integral
and non-branch and the Taylor matrix has a left inverse mod `p` for **every** `d ≤ g`. So the run
is never stuck on flexes mod `p`: they occur at finitely many primes only. -/
theorem exists_good_prime5 (C : Curve) (f : PQ) (hf : superF C = some f)
    (hs : inScope5 C = true) (xA yA : ℚ) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true := by
  sorry

-- G5-S11 (T19′) and G5-S12 (T21′) are withdrawn in v2 (review H-1: false as stated, because
-- `checkPrin` reads orders only within the place witnesses' precision). Completeness beyond G5-S10
-- is G5c's, after its own scoping (stop trigger T9).

/-! ## Non-vacuity and `PessFaithful`'s controls (ADR 0035 §13: "belong to G5's ADR") -/

/-- **G5-S8 (non-vacuity of G5-S1/S3).** Some input and certificate pass `checkK5` (the test
curve `C_g5f`'s `P − A`; proof: `decide +kernel` on the certificate, risk S6). -/
theorem checkK5_nonvacuous : ∃ (inp : TorInput5) (c : KCert5), checkK5 inp c = true := by
  sorry

/-- **G5-S9 (non-vacuity of G5-S4).** Some input and certificate pass `checkTor5`. -/
theorem checkTor5_nonvacuous : ∃ (inp : TorInput5) (c : TCert5), checkTor5 inp c = true := by
  sorry

end Risch.G5
```

## Appendix B: the tests (`~/scratch/adr38/Tests.lean`, verbatim)

The curve data `prod/G5Data.lean`, `G5Data2.lean`, `G5Data3.lean` (generated by `prod/prod.py --g5 …`),
the reviewer's `prod/E31Data.lean` and v3's `prod/E32Data.lean` (same producer) are not reproduced; they are appended between Appendix A and B when compiling (`assemble.sh`).

```lean
/-! # ADR 0038 tests (appended after `Draft.lean` and `prod/G5Data.lean`)

Test curve `C_g5f`: `y³ = x⁴ − 7x³ + 1` (genus 3), with `p = 7` (`7 ≡ 1 mod 3`, `f̄ = x⁴ + 1`
squarefree; `disc f = −13·4967`). `A = (0, 1)` is a **flex** (`f − 1 = x³(x − 7)`: the line `y = 1`
meets `C` at `A` three times and at `P = (7, 1)`), so `ℓ(3A) = 2` and the Taylor rank at `d = 3` is
2 (columns: `taylorM` below; the expected values were computed independently with `sympy.series`,
`prod/tay.py`). Support `S_g5f`: fibres `x` (`q01 = A`, `q0w = (0, ζ)`), `x − 7` (`q71 = P`,
`q7w = (7, ζ)`), `π = x³ + 343x² − 4949x + 17857` (`qz = Z`, the zeros of `1 + 7g`,
`g = (x − 7)/(y − 1) ∈ L(3A)`, on the line `y = 50 − 7x`; `qw6`, degree 6), and `∞`.
`π` is Eisenstein at 7: `Z`'s points lie in a ramified extension of `ℚ_7`, inside `A`'s disc. -/

namespace Risch.G5

open Risch.GC CompPoly

def fG : PQ := ofList [1, 0, 0, -7, 1]
def GW_g5f : GoodW := ⟨ofList [(1 : ℚ), (0 : ℚ), (-2352/64571 : ℚ)], ofList [(-112/64571 : ℚ), (-21545/64571 : ℚ), (-1029/64571 : ℚ), (588/64571 : ℚ)]⟩
/-- `a = 1 + 7g = (y + 7x − 50)/(y − 1)`, `div a = Z − 3A`; `a⁻¹ = (y − 1)/(y + 7x − 50)`. -/
def PC_F : PCert := ⟨[ofList [(-49 : ℚ), (7 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)]], [3, 1, 0], [ofList [(-2499 : ℚ), (700 : ℚ), (-49 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(2450 : ℚ), (-693 : ℚ), (49 : ℚ)], ofList [(49 : ℚ), (-7 : ℚ)]], [0, 1, 1]⟩
/-- `a = 1`. -/
def PC_1 : PCert := ⟨[1, 0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0]⟩

def mk (fin : List (List ℤ)) : Mults := ⟨fin, [0]⟩
def inpOf (D : Mults) : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, S_g5f, D⟩

-- the inputs: `P − A`, `2P − 2A`, `A − P`, `Z − 3A` (principal), `P′ − 2A`, `0`
def iPA := inpOf (mk [[-1, 0], [1, 0], [0, 0]])
def i2PA := inpOf (mk [[-2, 0], [2, 0], [0, 0]])
def iAP := inpOf (mk [[1, 0], [-1, 0], [0, 0]])
def iZ := inpOf (mk [[-3, 0], [0, 0], [1, 0]])
def iPw := inpOf (mk [[-2, 0], [0, 1], [0, 0]])
def i0 := inpOf (mk [[0, 0], [0, 0], [0, 0]])

def L1 : List (List ℚ) := [[1, 0, 0]]
def L2 : List (List ℚ) := [[1, 0, 0], [0, 0, 1]]
def L3bad : List (List ℚ) := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]

/-- honest: `P − A` is not torsion (`d = 1`, `m = 1`, `X = D`, `a = 1`). -/
def cPA : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [1, 0], [0, 0]], PC_1, GW_g5f, L1⟩
/-- honest: `2P − 2A` (`d = 2`: below the flex's first non-gap 3). -/
def c2PA : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L2⟩
/-- honest, `m = 2` on `P − A`: `X = 2P − 2A = 2·D`. -/
def cPAm2 : KCert5 := ⟨7, 2, [], (0, 0), mk [[0, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L2⟩
/-- honest, base point `P`: `A − P` (`E = A`). -/
def cAP : KCert5 := ⟨7, 1, [], (1, 0), mk [[1, 0], [0, 0], [0, 0]], PC_1, GW_g5f, L1⟩
/-- **the principal forgery** (rule 9b): `X = Z − 3A = div(1 + 7g)`; every point of `Z` in `A`'s
disc, `μ` finite; only the rank check refuses it (rank 2 < 3 at the flex). -/
def cZ : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 0], [1, 0]], PC_1, GW_g5f, L3bad⟩
/-- torsion: `1·(Z − 3A) = (1 + 7g)`. -/
def tZ : TCert5 := ⟨1, [], PC_F⟩

/-! ## G5-D1, G5-D4: scope, holomorphic basis, Taylor matrix -/

#guard superF C_g5f == some fG && inScope5 C_g5f
#guard supGenus 3 4 == 3 && supGenus 2 5 == 2 && supGenus 4 3 == 3 && supGenus 3 5 == 4 && supGenus 2 11 == 5
#guard holoIdx 3 4 == [(0, 1), (0, 2), (1, 2)]
#guard holoIdx 2 5 == [(0, 1), (1, 1)]
#guard holoIdx 4 3 == [(0, 2), (0, 3), (1, 3)]
#guard holoIdx 3 5 == [(0, 1), (0, 2), (1, 2), (2, 2)]
-- `#holoIdx = genus` on a grid (gcd(n, d) = 1)
#guard ((List.range 6).flatMap fun n => (List.range 9).map fun d => (n + 2, d + 2)).all fun nd =>
  Nat.gcd nd.1 nd.2 != 1 || (holoIdx nd.1 nd.2).length == supGenus nd.1 nd.2
-- scope: genus 5 and genus 6 are out; gcd ≠ 1 is out; genus 1 is in; a non-superelliptic curve is out
#guard !inScope5 ⟨2, [ofList [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, 0, 0, 0, 0, -1], 0, 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, -1], 0, 0]⟩
#guard inScope5 ⟨3, [ofList [-1, 0, -1], 0, 0]⟩ && inScope5 ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
#guard !inScope5 ⟨3, [ofList [-1, 0, 0, 0, -1], ofList [0, 1], 0]⟩
-- the Taylor matrices (sympy.series, independently): the flex and a non-Weierstrass point
#guard taylorM 3 fG 0 1 3 == [[1, 0, 0], [1, 0, 0], [0, 1, 0]]
#guard taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3 == [[1, 1/3, 2/9], [1, 2/3, 5/9], [0, 1, 2/3]]
#guard !nonWeier5 3 fG 0 1
#guard nonWeier5 3 (ofList [1, -1, 0, 0, 1]) 0 1
-- G5-S10's conclusion at p = 7 for y³ = x⁴ − x + 1, A = (0, 1): rank 1, 2, 3
#guard leftInvP 7 [[1, 0, 0]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 1) 1
#guard leftInvP 7 [[1, 0, -1/3], [0, 0, 1]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 2) 2
#guard leftInvP 7 [[1, 0, -1/3], [6, -6, 3], [-9, 9, -3]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3) 3
-- ... but not at p = 3 (`L` not 3-integral; the determinant −1/9 is not a 3-unit)
#guard !leftInvP 3 [[1, 0, -1/3], [6, -6, 3], [-9, 9, -3]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 3) 3
-- at the flex: rank 2 at d = 2, no left inverse at d = 3 for any of these
#guard leftInvP 7 L2 (taylorM 3 fG 0 1 2) 2
#guard !leftInvP 7 L3bad (taylorM 3 fG 0 1 3) 3
#guard !leftInvP 7 [[1, 0, 0], [0, 0, 1], [0, 0, 0]] (taylorM 3 fG 0 1 3) 3

/-! ## G5-D2, G5-D3, G5-D5: reading rationals, good reduction, the disc check -/

#guard pInt 7 (1/3) && !pInt 7 (1/7) && pZero 7 14 && !pZero 7 (14/7) && pUnit 7 (3/5) && !pUnit 7 0
#guard goodRed5 7 3 fG GW_g5f
-- `p = 13 ≡ 1 (mod 3)` divides `disc f`: the Bézout pair is not 13-integral
#guard !goodRed5 13 3 fG GW_g5f
-- `p = 5 ≢ 1 (mod 3)`; `p = 3 ∣ n`; `p = 2`; a non-prime `49 ≡ 1 (mod 3)`
#guard !goodRed5 5 3 fG GW_g5f && !goodRed5 3 3 fG GW_g5f && !goodRed5 2 3 fG GW_g5f && !goodRed5 49 3 fG GW_g5f
-- a wrong Bézout pair
#guard !goodRed5 7 3 fG ⟨GW_g5f.s, GW_g5f.t + 1⟩
-- the disc check on each listed place (fibres x, x − 7, π)
#guard (S_g5f.fins.map fun fw => fw.places.map (inDisc 7 0 1)) == [[true, false], [true, false], [true, false]]
-- `P` is not in `A`'s disc mod 13, 5; `Z` (Eisenstein, ramified points) is in it mod 7
#guard !inDisc 13 0 1 PW_g5f_q71 && !inDisc 5 0 1 PW_g5f_q71 && inDisc 7 0 1 PW_g5f_qz
-- nilP: a non-monic μ; a non-integral residue
#guard !nilP 7 (ofList [0, 2]) pX && !nilP 7 pX (pC (1/7)) && nilP 7 (ofList [-7, 0, 1]) pX && !nilP 7 (ofList [-1, 0, 1]) pX
#guard baseOK 7 S_g5f (0, 0) && baseOK 7 S_g5f (1, 0) && !baseOK 7 S_g5f (0, 1) && !baseOK 7 S_g5f (2, 0)
#guard ratPt PW_g5f_q01 == (0, 1) && ratPt PW_g5f_q71 == (7, 1)

/-! ## G5-D6: the checks (honest certificates) -/

#guard checkK5 iPA cPA
#guard checkK5 i2PA c2PA
#guard checkK5 iPA cPAm2
#guard checkK5 iAP cAP
#guard checkTor5 iZ tZ
#guard discRank5 iPA cPA && discRank5 i2PA c2PA

/-! ## Controls (each refused for its own reason; item 12) -/

-- **the principal forgery** `Z − 3A`: refused, and only by the rank check
#guard !checkK5 iZ cZ
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 iZ.D) (xMults cZ.E cZ.A 3) PC_1
#guard discAll 7 0 1 S_g5f cZ.E && notDA cZ.E cZ.A && degE S_g5f cZ.E == 3 && baseOK 7 S_g5f (0, 0)
-- `3P − 3A` (non-torsion, by cPA): honest, but refused at the flex (the completeness boundary)
#guard !checkK5 (inpOf (mk [[-3, 0], [3, 0], [0, 0]])) ⟨7, 1, [], (0, 0), mk [[0, 0], [3, 0], [0, 0]], PC_1, GW_g5f, L3bad⟩
-- `m = 0`
#guard !checkK5 iPA { cPA with m := 0 }
-- the wrong multiple: `X = 2P − 2A` against `D = P − A` with `m = 1` (checkPrin only)
#guard !checkK5 iPA { c2PA with m := 1 } && discRank5 iPA { c2PA with m := 1 }
-- a bad prime (13 ∣ disc f); a wrong Bézout pair
#guard !checkK5 iPA { cPA with p := 13 } && !checkK5 iPA { cPA with gw := ⟨GW_g5f.s, GW_g5f.t + 1⟩ }
-- the base point at a degree-2 place
#guard !checkK5 iPw { cPA with A := (0, 1), E := mk [[0, 0], [0, 1], [0, 0]] }
-- `E` at `P′ = (7, ζ)` (degree 2, off `A`'s sheet): `X = P′ − 2A = D`, `a = 1`, rank 2: only `inDisc`
#guard !checkK5 iPw ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 1], [0, 0]], PC_1, GW_g5f, L2⟩
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 iPw.D) (xMults (mk [[0, 0], [0, 1], [0, 0]]) (0, 0) 2) PC_1
#guard leftInvP 7 L2 (taylorM 3 fG 0 1 2) 2
-- `E = 0` (`X = 0`): refused by `1 ≤ d`
#guard !checkK5 i0 ⟨7, 1, [], (0, 0), mk [[0, 0], [0, 0], [0, 0]], PC_1, GW_g5f, []⟩
-- `E = A` (`X = A − A = 0`): refused by `notDA` only
#guard !checkK5 i0 ⟨7, 1, [], (0, 0), mk [[1, 0], [0, 0], [0, 0]], PC_1, GW_g5f, L1⟩
#guard !notDA (mk [[1, 0], [0, 0], [0, 0]]) (0, 0) && degE S_g5f (mk [[1, 0], [0, 0], [0, 0]]) == 1
-- `E` negative somewhere (`X = −P + 2A − A`): refused
#guard !checkK5 iAP { cAP with A := (0, 0), E := mk [[0, 0], [-1, 0], [0, 0]] }
-- `E` with a negative multiplicity and `d = 1`: `E = 2P − A`, `X = E − A = 2(P − A) = D`: only `E ≥ 0`
#guard !checkK5 i2PA ⟨7, 1, [], (0, 0), mk [[-1, 0], [2, 0], [0, 0]], PC_1, GW_g5f, L1⟩
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f (scaleM 1 i2PA.D) (xMults (mk [[-1, 0], [2, 0], [0, 0]]) (0, 0) 1) PC_1
-- the extra fibres: `π`'s fibre supplied by the certificate (`ext`), `D` on the base support
def iPAs : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, ⟨S_g5f.fins.take 2, S_g5f.inf⟩, ⟨[[-1, 0], [1, 0]], [0]⟩⟩
#guard checkK5 iPAs { cPA with ext := S_g5f.fins.drop 2 }
#guard checkK5 iPAs { cPA with E := ⟨[[0, 0], [1, 0]], [0]⟩, pc := ⟨[1, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩ }
#guard !checkK5 iPAs cPA
-- `E` with a multiplicity at infinity
#guard !discAll 7 0 1 S_g5f ⟨[[0, 0], [1, 0], [0, 0]], [1]⟩
-- a malformed `E` (wrong shape)
#guard !checkK5 iPA { cPA with E := mk [[0], [1, 0], [0, 0]] }
-- the wrong left inverse
#guard !checkK5 iPA { cPA with L := [[0, 0, 1]] } && !checkK5 iPA { cPA with L := [[1, 0, 0], [0, 0, 0]] }
-- a non-superelliptic curve (`low₁ ≠ 0`) with the same certificate
#guard !checkK5 { iPA with C := ⟨3, [ofList [-1, 0, 0, 7, -1], ofList [0, 1], 0]⟩ } cPA
-- the torsion check: `m = 0`; the wrong function (`a = 1` on `Z − 3A`); `P − A` with `a = 1`
#guard !checkTor5 iZ { tZ with m := 0 } && !checkTor5 iZ { tZ with pc := PC_1 } && !checkTor5 iPA ⟨1, [], PC_1⟩
-- degenerate rows (item 2): `D = 0` is torsion (`a = 1`); a zero `PCert` (`a = 0`) is refused
#guard checkTor5 i0 ⟨1, [], PC_1⟩
#guard !checkTor5 iZ { tZ with pc := ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩ }
-- consistency (G5-S5) on the same `D`: `Z − 3A` is torsion and its non-torsion forgery fails
#guard checkTor5 iZ tZ && !checkK5 iZ cZ

/-! ## G5-D7: the run -/

def prodK (c : KCert5) (p0 : ℕ) : Prod5 := fun _ p => if p = p0 then some (.inl c) else none
def prodT (t : TCert5) : Prod5 := fun _ _ => some (.inr t)

def tag (r : G5Result) : String :=
  match r with
  | .nonTorsion c => s!"nonTorsion/{c.p}/{c.m}"
  | .torsion t => s!"torsion/{t.m}"
  | .refused .outOfScope => "outOfScope"
  | .refused (.noCertificate b) => s!"noCertificate/{b.maxP}"

#guard tag (rischG5 (prodK cPA 7) iPA ⟨10⟩) == "nonTorsion/7/1"
#guard tag (rischG5 (prodK cPA 7) iPA ⟨6⟩) == "noCertificate/6"
-- a certificate offered at the wrong prime is not taken
#guard tag (rischG5 (prodK cPA 11) iPA ⟨20⟩) == "noCertificate/20"
-- the forgery through the run
#guard tag (rischG5 (prodK cZ 7) iZ ⟨10⟩) == "noCertificate/10"
#guard tag (rischG5 (prodT tZ) iZ ⟨10⟩) == "torsion/1"
#guard tag (rischG5 (prodT tZ) iPA ⟨10⟩) == "noCertificate/10"
#guard tag (rischG5 (prodK cPA 7) { iPA with C := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], 0]⟩ } ⟨10⟩) == "outOfScope"

/-! ## Survivors of the first mutation run (v1, 2026-11-17): tests that separate each conjunct -/

-- `checkTor5`'s `m ≥ 1`: with `m = 0`, `0·D = 0` holds for every `D` (T1)
#guard !checkTor5 iPA ⟨0, [], PC_1⟩
-- `goodRed5`: `f` not `p`-integral, everything else passing (G4); `lc f` not a unit (G6)
#guard !goodRed5 7 3 (ofList [1, 1/7, 0, 0, 1])
  ⟨ofList [614656/614629, -65856/614629, 7056/614629], ofList [-189/614629, -153664/614629, 16464/614629, -1764/614629]⟩
#guard !goodRed5 7 3 (ofList [1, 1, 0, 0, 7])
  ⟨ofList [1792/1765, -1344/1765, 1008/1765], ofList [-27/1765, -448/1765, 336/1765, -252/1765]⟩
-- the same pairs are Bézout pairs (so only the integrality / unit conjunct refuses)
#guard ofList [614656/614629, -65856/614629, 7056/614629] * ofList [1, 1/7, 0, 0, 1] +
  ofList [-189/614629, -153664/614629, 16464/614629, -1764/614629] * CPolynomial.derivative (ofList [1, 1/7, 0, 0, 1]) == 1
#guard ofList [1792/1765, -1344/1765, 1008/1765] * ofList [1, 1, 0, 0, 7] +
  ofList [-27/1765, -448/1765, 336/1765, -252/1765] * CPolynomial.derivative (ofList [1, 1, 0, 0, 7]) == 1
-- `nilP`: `μ` not `p`-integral (N2); `a mod μ` not `p`-integral (N3), each with `a^{deg μ} ≡ 0`
#guard !nilP 7 (ofList [-1/7, 0, 1]) (ofList [0, 7])
#guard !nilP 7 (ofList [-343, 0, 1]) (ofList [0, 1/7])
-- `leftInvP`: `L` not `p`-integral with `L·M = I` (L1); `M` not `p`-integral with `L·M = I` (L2)
#guard !leftInvP 7 [[1/7, 6/7, 0]] (taylorM 3 fG 0 1 1) 1
#guard !leftInvP 3 [[2, -1, 0], [0, 0, 1]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 2) 2
-- `shiftC` at `x_A ≠ 0` (H4): the Taylor matrix of `y³ = x⁴ − x + 1` at `(1, 1)` (sympy)
#guard shiftC (pX ^ 2) 1 3 == [1, 2, 1]
#guard taylorM 3 (ofList [1, -1, 0, 0, 1]) 1 1 3 == [[1, -1, 0], [1, -2, 1], [1, -1, -1]]

/-! ## Searches for the "required" survivors (the lead, 2026-11-17)

Data `prod/G5Data2.lean` (`prod.py --g5 g5fk g5q`): `C_g5fk` is `C_g5f` with the extra fibre
`x² − x + 7` (one place `qa6` of degree 6, its witness written in `w = y − 1`:
`μ(w) = w⁶ + 6w⁵ + 15w⁴ − 193w³ − 624w² − 633w + 16807`, `x = (w³ + 3w² + 3w − 91)/29`); `C_g5q` is
`y² = x⁴ − 5x³ − 25x² + 77x + 1` (genus 1, `gcd(2, 4) = 2`, two rational places at `∞`; `f̄` squarefree
mod 7; rational points `(0, ±1)`, `(7, ±1)`, `(1, ±7)`). -/

def fQ : PQ := ofList [1, 77, -25, -5, 1]
def GW_q : GoodW := ⟨ofList [1509349/86509341, 100808/28836447, -119536/86509341], ofList [1103896/86509341, -265487/28836447, -112961/86509341, 29884/86509341]⟩
def PC_1q : PCert := ⟨[1, 0], [0, 0, 0], [1, 0], [0, 0, 0]⟩

-- **K2 reached**: `P − A` on `C_g5q` (`gcd(n, deg f) = 2`); every conjunct but the gcd passes
def iQ : TorInput5 := ⟨C_g5q, B_g5q, MC_g5q, Bi_g5q, MCi_g5q, S_g5q, ⟨[[-1, 0], [1, 0], [0, 0]], [0, 0]⟩⟩
def cQ : KCert5 := ⟨7, 1, [], (0, 0), ⟨[[0, 0], [1, 0], [0, 0]], [0, 0]⟩, PC_1q, GW_q, [[1]]⟩
#guard superF C_g5q == some fQ && !inScope5 C_g5q
#guard !checkK5 iQ cQ
#guard goodRed5 7 2 fQ GW_q && baseOK 7 S_g5q (0, 0) && checkMults S_g5q cQ.E && discAll 7 0 1 S_g5q cQ.E &&
  notDA cQ.E cQ.A && degE S_g5q cQ.E == 1 && leftInvP 7 [[1]] (taylorM 2 fQ 0 1 1) 1 &&
  checkPrin C_g5q B_g5q MC_g5q Bi_g5q MCi_g5q S_g5q (scaleM 1 iQ.D) (xMults cQ.E cQ.A 1) PC_1q

-- **B4 reached** (at `baseOK`): the rational place `(1, 7)`: `y_A` is 7-integral, not a unit
#guard ratPt PW_g5q_r17 == (1, 7) && !baseOK 7 S_g5q (2, 0) && baseOK 11 S_g5q (2, 0)
-- ... and structural at `checkK5`: with `7 ∣ y_A` the Taylor matrix is not 7-integral (`1/y_A`)
#guard !(taylorM 2 fQ 1 7 1).all (·.all (pInt 7))

-- **K4 reached**: base point `qa6` (degree 6); `ratPt` reads `(x_A, y_A) ≡ (0, 1) (mod 7)` from its
-- witness, `E = A = (0, 1)` lies in that disc, `D = X = A − qa6`; only `baseOK` refuses
def iK : TorInput5 := ⟨C_g5fk, B_g5fk, MC_g5fk, Bi_g5fk, MCi_g5fk, S_g5fk, ⟨[[1, 0], [0, 0], [0, 0], [-1]], [0]⟩⟩
def cK : KCert5 := ⟨7, 1, [], (3, 0), ⟨[[1, 0], [0, 0], [0, 0], [0]], [0]⟩,
  ⟨[1, 0, 0], [0, 0, 0, 0], [1, 0, 0], [0, 0, 0, 0]⟩, GW_g5f, [[17440/633, 0, 0]]⟩
#guard ratPt PW_g5fk_qa6 == (5281104259396/7355447973, 17440/633)
#guard !checkK5 iK cK && !baseOK 7 S_g5fk (3, 0)
#guard goodRed5 7 3 fG GW_g5f && checkMults S_g5fk cK.E &&
  discAll 7 (5281104259396/7355447973) (17440/633) S_g5fk cK.E && notDA cK.E cK.A && degE S_g5fk cK.E == 1 &&
  leftInvP 7 cK.L (taylorM 3 fG (5281104259396/7355447973) (17440/633) 1) 1 &&
  checkPrin C_g5fk B_g5fk MC_g5fk Bi_g5fk MCi_g5fk S_g5fk (scaleM 1 iK.D) (xMults cK.E cK.A 1) cK.pc

-- **B3 reached** (at `baseOK`): `y³ = 49x² + 7` (data `prod/G5Data3.lean`), the rational place
-- `(1/7, 2)`: `y_A` a 7-unit, `x_A` not 7-integral; only `pInt p x_A` refuses. (At `checkK5` it is
-- structural: `goodRed5` makes `f` 7-integral with a unit leading coefficient, and then
-- `v(f(x_A)) = deg f·v(x_A) < 0`, so `y_A` cannot be a unit.)
#guard checkSupp C_g5x B_g5x MC_g5x Bi_g5x MCi_g5x S_g5x
#guard ratPt PW_g5x_s12 == (1/7, 2) && !baseOK 7 S_g5x (0, 0) && pUnit 7 2 && baseOK 5 S_g5x (0, 0)

end Risch.G5

/-! ## v2: the ADR 0038 review's tests, adopted verbatim (review M-1, M-2, H-1)

The next three blocks are the reviewer's `RevTests.lean`, `RevRank.lean` and `RevPrec.lean`
(`~/scratch/review-adr38/draft/`), copied unchanged, on the reviewer's curve data
`prod/E31Data.lean` (`y² = x³ + 1`, ADR 0029's producer). R1 and R2 are the real controls for
check (i): torsion divisors (certified by `checkTor5`) for which every `checkK5` conjunct but
check (i) passes. -/

/-! # Review tests (not the author's): genuinely torsion forgeries for check (i), on `y² = x³ + 1`
(genus 1, in scope; `E(ℚ) ≅ ℤ/6` generated by `(2, 3)`, `(0, 1) = 2·(2, 3)` of order 3). -/

namespace Risch.G5

open Risch.GC CompPoly

def fE : PQ := ofList [1, 0, 0, 1]
def GW_e : GoodW := ⟨1, ofList [0, -1/3]⟩
def PC_1e : PCert := ⟨[1, 0], [0, 0], [1, 0], [0, 0]⟩
def PC_e3 : PCert := ⟨[ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)]], [3, 0], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2 : ℚ)]], [3, 0]⟩
def PC_e6 : PCert := ⟨[ofList [(8 : ℚ), (-24 : ℚ), (24 : ℚ), (0 : ℚ), (-18 : ℚ), (12 : ℚ), (1 : ℚ)], ofList [(8 : ℚ), (-24 : ℚ), (24 : ℚ), (-4 : ℚ), (-6 : ℚ)]], [6, 0], [ofList [(8 : ℚ), (-24 : ℚ), (24 : ℚ), (0 : ℚ), (-18 : ℚ), (12 : ℚ), (1 : ℚ)], ofList [(-8 : ℚ), (24 : ℚ), (-24 : ℚ), (4 : ℚ), (6 : ℚ)]], [0, 6]⟩

#guard superF C_e31 == some fE && inScope5 C_e31 && goodRed5 7 2 fE GW_e

-- R1 (sheet): `D = (0, −1) − (0, 1)`, torsion: `3·D = div((y + 1)/(y − 1))` (machine-checked)
def iE3 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 1], [0, 0]], [0]⟩⟩
def cE3 : KCert5 := ⟨7, 1, [], (0, 0), ⟨[[0, 1], [0, 0]], [0]⟩, PC_1e, GW_e, [[1]]⟩
#guard checkTor5 iE3 ⟨3, [], PC_e3⟩ && !checkTor5 iE3 ⟨1, [], PC_1e⟩
#guard !checkK5 iE3 cE3
#guard baseOK 7 S_e31 (0, 0) && checkMults S_e31 cE3.E && notDA cE3.E cE3.A && degE S_e31 cE3.E == 1 &&
  leftInvP 7 [[1]] (taylorM 2 fE 0 1 1) 1 &&
  checkPrin C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 S_e31 (scaleM 1 iE3.D) (xMults cE3.E cE3.A 1) PC_1e
-- refused only by the sheet half of `inDisc` (same `x`-disc)
#guard nilP 7 PW_e31_u0m.μ (PW_e31_u0m.α - pC 0) && !nilP 7 PW_e31_u0m.μ (lget PW_e31_u0m.ys 0 - pC 1)
#guard tag (rischG5 (prodK cE3 7) iE3 ⟨10⟩) == "noCertificate/10"

-- R2 (x-disc): `D = (2, 3) − (0, 1)`, torsion: `6·D = div(ℓ³ (y + 1)/x⁶)`, `ℓ = y − 2x + 1` (machine-checked)
def iE6 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 0], [1, 0]], [0]⟩⟩
def cE6 : KCert5 := ⟨7, 1, [], (0, 0), ⟨[[0, 0], [1, 0]], [0]⟩, PC_1e, GW_e, [[1]]⟩
#guard checkTor5 iE6 ⟨6, [], PC_e6⟩ && !checkTor5 iE6 ⟨3, [], PC_e3⟩
#guard !checkK5 iE6 cE6
#guard baseOK 7 S_e31 (0, 0) && checkMults S_e31 cE6.E && notDA cE6.E cE6.A && degE S_e31 cE6.E == 1 &&
  checkPrin C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 S_e31 (scaleM 1 iE6.D) (xMults cE6.E cE6.A 1) PC_1e
#guard !inDisc 7 0 1 PW_e31_u23
#guard tag (rischG5 (prodK cE6 7) iE6 ⟨10⟩) == "noCertificate/10"
-- and at every eligible prime up to 100 (the forgery is refused by check (i) at each)
#guard (List.range 101).all fun p => !checkK5 iE6 { cE6 with p := p } && !checkK5 iE3 { cE3 with p := p }

-- R3: the honest non-torsion-looking control is NOT available here: `E(ℚ)` is finite, so every
-- `D` on this curve is torsion and no `checkK5` certificate may pass (a sanity sweep over small `E`)
#guard (List.range 101).all fun p => !checkK5 iE6 { cE6 with p := p, E := ⟨[[0, 1], [0, 0]], [0]⟩ }

end Risch.G5

/-! # Review: a rank-deficient Taylor matrix (4 columns, genus 3) with a "diagonal-only" left inverse -/
namespace Risch.G5
open Risch.GC CompPoly
#guard taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 4 == [[1, 1/3, 2/9, 14/81], [1, 2/3, 5/9, 40/81], [0, 1, 2/3, 5/9]]
#guard !leftInvP 7 [[1, 0, 0], [3, 0, 0], [9/2, 0, 0], [0, 81/40, 0]] (taylorM 3 (ofList [1, -1, 0, 0, 1]) 0 1 4) 4
end Risch.G5

/-! # Review: the witness precision bounds checkPrin (completeness, S11/S12) -/
namespace Risch.G5
open Risch.GC CompPoly
def PC_h3 : PCert := ⟨[ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-165888 : ℚ), (207360 : ℚ), (-73728 : ℚ), (-208128 : ℚ), (391680 : ℚ), (-271872 : ℚ), (-30720 : ℚ), (208224 : ℚ), (-149760 : ℚ), (15432 : ℚ), (37512 : ℚ), (-18720 : ℚ), (-600 : ℚ), (1818 : ℚ), (144 : ℚ), (1 : ℚ)], ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-166912 : ℚ), (216576 : ℚ), (-110592 : ℚ), (-124416 : ℚ), (281088 : ℚ), (-207360 : ℚ), (10496 : ℚ), (95904 : ℚ), (-64512 : ℚ), (5144 : ℚ), (10440 : ℚ), (-2592 : ℚ), (-660 : ℚ), (-18 : ℚ)]], [18, 0], [ofList [(2048 : ℚ), (-18432 : ℚ), (73728 : ℚ), (-165888 : ℚ), (207360 : ℚ), (-73728 : ℚ), (-208128 : ℚ), (391680 : ℚ), (-271872 : ℚ), (-30720 : ℚ), (208224 : ℚ), (-149760 : ℚ), (15432 : ℚ), (37512 : ℚ), (-18720 : ℚ), (-600 : ℚ), (1818 : ℚ), (144 : ℚ), (1 : ℚ)], ofList [(-2048 : ℚ), (18432 : ℚ), (-73728 : ℚ), (166912 : ℚ), (-216576 : ℚ), (110592 : ℚ), (124416 : ℚ), (-281088 : ℚ), (207360 : ℚ), (-10496 : ℚ), (-95904 : ℚ), (64512 : ℚ), (-5144 : ℚ), (-10440 : ℚ), (2592 : ℚ), (660 : ℚ), (18 : ℚ)]], [0, 18]⟩
def PC_h4 : PCert := ⟨[ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7077888 : ℚ), (14745600 : ℚ), (-18382848 : ℚ), (7061504 : ℚ), (20496384 : ℚ), (-44740608 : ℚ), (39378944 : ℚ), (-3176448 : ℚ), (-32225280 : ℚ), (36162048 : ℚ), (-12856320 : ℚ), (-8956416 : ℚ), (12275712 : ℚ), (-4440960 : ℚ), (-1229568 : ℚ), (1534464 : ℚ), (-288000 : ℚ), (-126192 : ℚ), (36384 : ℚ), (7560 : ℚ), (264 : ℚ), (1 : ℚ)], ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7094272 : ℚ), (14942208 : ℚ), (-19464192 : ℚ), (10612736 : ℚ), (12976128 : ℚ), (-34738176 : ℚ), (33183744 : ℚ), (-7772160 : ℚ), (-17424384 : ℚ), (21341440 : ℚ), (-8297472 : ℚ), (-3285504 : ℚ), (4811648 : ℚ), (-1480320 : ℚ), (-413184 : ℚ), (331552 : ℚ), (-9024 : ℚ), (-21648 : ℚ), (-1744 : ℚ), (-24 : ℚ)]], [24, 0], [ofList [(32768 : ℚ), (-393216 : ℚ), (2162688 : ℚ), (-7077888 : ℚ), (14745600 : ℚ), (-18382848 : ℚ), (7061504 : ℚ), (20496384 : ℚ), (-44740608 : ℚ), (39378944 : ℚ), (-3176448 : ℚ), (-32225280 : ℚ), (36162048 : ℚ), (-12856320 : ℚ), (-8956416 : ℚ), (12275712 : ℚ), (-4440960 : ℚ), (-1229568 : ℚ), (1534464 : ℚ), (-288000 : ℚ), (-126192 : ℚ), (36384 : ℚ), (7560 : ℚ), (264 : ℚ), (1 : ℚ)], ofList [(-32768 : ℚ), (393216 : ℚ), (-2162688 : ℚ), (7094272 : ℚ), (-14942208 : ℚ), (19464192 : ℚ), (-10612736 : ℚ), (-12976128 : ℚ), (34738176 : ℚ), (-33183744 : ℚ), (7772160 : ℚ), (17424384 : ℚ), (-21341440 : ℚ), (8297472 : ℚ), (3285504 : ℚ), (-4811648 : ℚ), (1480320 : ℚ), (413184 : ℚ), (-331552 : ℚ), (9024 : ℚ), (21648 : ℚ), (1744 : ℚ), (24 : ℚ)]], [0, 24]⟩
#guard PW_e31_u01.ys.length == 24 && PW_e31_u0m.ys.length == 24
-- 18·D = div(h³) is certified; 24·D = div(h⁴) is principal too, but its orders (24 at (2,3), and the
-- denominator x²⁴'s order 24 at (0, ±1)) reach the witnesses' precision: refused
#guard checkTor5 iE6 ⟨18, [], PC_h3⟩
#guard !checkTor5 iE6 ⟨24, [], PC_h4⟩
end Risch.G5

/-! ## v2 (review M-2): the search cites the first answering prime (mutant RF)

A producer that answers, checkably, at two primes, with tags that differ: at `p = 3` the torsion
certificate with `m = 6`, at `p = 5` the one with `m = 18` (both pass, review R2 and `RevPrec`). -/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

def prodTwo : Prod5 := fun _ p =>
  if p = 3 then some (.inr ⟨6, [], PC_e6⟩) else if p = 5 then some (.inr ⟨18, [], PC_h3⟩) else none
#guard (stepG5 prodTwo iE6 3).isSome && (stepG5 prodTwo iE6 5).isSome
#guard tag (rischG5 prodTwo iE6 ⟨10⟩) == "torsion/6"
#guard tag (rischG5 prodTwo iE6 ⟨4⟩) == "torsion/6"

/-! ## v2 (review M-2): the meaning G5-D8, pinned by proofs (for the proofs-on mutants P1–P5)

These are the statement check's form (item 14): each case of `G5Result.Holds`, by `rfl`. -/

section MeaningPins

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

example (c : KCert5) : (G5Result.nonTorsion c).Holds inp = PessTorsion inp.C inp.s inp.D := rfl
example (t : TCert5) : (G5Result.torsion t).Holds inp = ∃ (E : Divisor inp.C) (a : FF inp.C),
    ⇑E = (fun P => (t.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := rfl
example (r : G5Refuse) : (G5Result.refused r).Holds inp = True := rfl

end MeaningPins

end Risch.G5

-- ===== v3 (re-review, 2026-11-17): RevP3c.lean verbatim (the reviewer's H-1 counterexample) =====

/-! Review v2: P3c (`div_on_sheet0`) is false as stated: the fibre `fw` is not tied to `w`.
Instance: `C_g5f`, `p = 7`, `w = PW_g5f_q71` (the place `(7, 1)`, genuinely in `A = (0, 1)`'s disc),
`fw := ⟨x, [w], []⟩` (π = x, not the place's x − 7), `z = x − 7`, `k = 1`. -/
namespace Risch.G5
open Risch.GC Risch.GCInt CompPoly
-- the computable hypotheses hold
#guard goodRed5 7 3 fG GW_g5f && pUnit 7 1 && inDisc 7 0 1 PW_g5f_q71
def FW_bad : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_g5f_q71], []⟩
#guard PW_g5f_q71.μ.natDegree / FW_bad.π.natDegree == 1 && FW_bad.π.natDegree == 1
-- the genuine fibre has π = x − 7
#guard FW_g5f1.π == ofList [(-7 : ℚ), (1 : ℚ)]
end Risch.G5

-- the conclusion's instance `t − 7 = t¹ · q` has no solution (constant coefficients)
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
example : ¬ ∃ q : PowerSeries ℚ_[7], (PowerSeries.X - PowerSeries.C (7 : ℚ_[7])) = PowerSeries.X * q := by
  rintro ⟨q, h⟩
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0
#check @Algebra.norm

/-! v3 (re-review H-1): P3c's new hypothesis (`fw ∈ s.fins`, `checkSupp … s`) excludes the
counterexample above, and the reducible variant `π = x(x − 7)`; the genuine fibre passes. -/
namespace Risch.G5
open Risch.GC Risch.GCInt CompPoly
#guard checkFibre C_g5f B_g5f FW_g5f1 && checkSupp C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f S_g5f
#guard !checkFibre C_g5f B_g5f FW_bad
-- `S_g5f` does have a fibre over `x` (places `(0, 1)`, `(0, ζ)`), but it does not contain `(7, 1)`
#guard S_g5f.fins.all fun fw => fw.π != FW_bad.π || fw.places.all fun w => w.α != PW_g5f_q71.α
def FW_red : FibreW := ⟨ofList [(0 : ℚ), (-7 : ℚ), (1 : ℚ)], [PW_g5f_q71], []⟩
#guard !checkFibre C_g5f B_g5f FW_red
end Risch.G5

/-! v3 (re-review L-1): mutant RG is reachable. `y² = x³ + 2` (data `prod/E32Data.lean`, ADR 0029's
place producer, `prod.py --g5 e32`), `P = (−1, 1)` of infinite order, `A = −P = (−1, −1)`,
`D = P − A`, `m = 3`, `E = 5P = (108305279/48846121, …)` on an `ext` fibre, `p = 7` (`6P ≡ O mod 7`,
so `E` lies in `A`'s disc). The function `a = F/((x+1)²(x − x_E))`, `F ∈ L(6∞)` vanishing to order
5 at `P` (`rg/pts.py`), has divisor `3P − 2A − E = 3·D − (E − A)`; its inverse is
`F̄/(48846121·(x+1)³)` (`Nm F = 48846121·(x+1)⁵(x − x_E)`). `checkK5` accepts; under RG
(`d` read on `inp.s`), `d = 0` and it refuses. -/
namespace Risch.G5
open Risch.GC Risch.GCInt CompPoly
def GW_e32 : GoodW := ⟨ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (-1/6 : ℚ)]⟩
def PC_e32 : PCert :=
  ⟨[ofList [(-18303 : ℚ), (-3369 : ℚ), (17379 : ℚ), (6989 : ℚ)], ofList [(14888 : ℚ), (10344 : ℚ)]], [2, 1],
   [ofList [(-18303/48846121 : ℚ), (-3369/48846121 : ℚ), (17379/48846121 : ℚ), (6989/48846121 : ℚ)],
    ofList [(-14888/48846121 : ℚ), (-10344/48846121 : ℚ)]], [3, 0]⟩
def iRG : TorInput5 := ⟨C_e32, B_e32, MC_e32, Bi_e32, MCi_e32, ⟨[FW_e320], FWi_e32⟩, ⟨[[1, -1]], [0]⟩⟩
def cRG : KCert5 := ⟨7, 3, [FW_e321], (0, 1), ⟨[[0, 0], [1, 0]], [0]⟩, PC_e32, GW_e32, [[-1]]⟩
-- the support checks, and `E` in `A`'s disc at 7
#guard checkSupp C_e32 B_e32 MC_e32 Bi_e32 MCi_e32 S_e32
#guard ratPt PW_e32_vA == (-1, -1) && inDisc 7 (-1) (-1) PW_e32_vE && !inDisc 7 (-1) (-1) PW_e32_vEm
-- the honest certificate is accepted (the `KCert5` guard RG must break)
#guard checkK5 iRG cRG
#guard tag (rischG5 (prodK cRG 7) iRG ⟨10⟩) == "nonTorsion/7/3"
-- RG's trigger: `E` lies on the `ext` fibre, so `deg E` read on `inp.s` is 0
#guard degE (extS iRG.s cRG.ext) cRG.E == 1 && degE iRG.s cRG.E == 0
-- negative controls: the wrong multiple, `E` moved to its conjugate (outside the disc), a wrong `A`
#guard !checkK5 iRG { cRG with m := 2 }
#guard !checkK5 iRG { cRG with E := ⟨[[0, 0], [0, 1]], [0]⟩ }
#guard !checkK5 iRG { cRG with A := (0, 0) }
end Risch.G5
```
