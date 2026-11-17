# ADR 0036: S1 of the integrator architecture — the transcendental core over an abstract level

**Status:** **signed off by the lead (2026-11-16) on draft v3.**
- **v3** applies the lead's instructions on the targeted re-review of v2
  (`notes/reviews/2026-11-16-adr36v2.md`; §1.3, resolutions in §12.3).
- **The lead's condition for sign-off is met.** The only definition changes from v2 are E3's
  amendment and `expMono`, with three consequences of the instructions, listed in §12.3 so they can
  be checked:
  - `rdeCoeff` (E3's ℚ-log presentation);
  - `spec`'s continuation and `libKind`'s `rde` case (forced by E3);
  - `step_qlog` over checked strategies (L1).
- **v2** answered the independent review of v1 (`notes/reviews/2026-11-16-adr36.md`; §1.2, §12).
- **Branch** `adr36-s1` (`~/scratch/wt-adr36`).
- **Number:** 0036, reserved on `main` (rule 14b, `8bf4149`, 2026-11-16).
- **Draft files** (Lean, outside the repo): `~/scratch/adr36/Draft.lean` (Appendix A) and
  `Tests.lean` (Appendix B).
  - Part 1 of the draft is ADR 0034's signed-off specification layer, verbatim. Part 2 is S1.
  - Compiled with `lake env lean` against a full build of this branch's base (`lake build`: 4,556
    jobs, exit 0).
- **The mutation spec:** `notes/decisions/0036-mutants.json`, run with `main`'s
  `scripts/mutate_common.py` (both modes).
- **ADR 0034 amendment A** (`0034-amendment-A-leaf-completeness.md`) is **not needed**:
  `OkComplete (Comp T)` is an S1 theorem (S28) by route (d), so ADR 0034 stays unamended (§4.2).
- **Amendment B (§13; the `prde` and `ld` classes): signed off by the lead (2026-11-16) on its
  draft v3**, after a targeted review of v1 and a re-review of v2 (`notes/reviews/2026-11-16-adr36B.md`,
  `…-adr36Bv2.md`). It changes E3 (applied to M1's files before M2) and E5g (`QLogQ`, `libKind`,
  `P11bLevel`'s `step_qlog_coeff` and both fields' `QLogQ (T.snoc s) q` hypothesis; at M3), and
  adds stop triggers 8–10 (§8).
- **Amendment C (§14; P11a's `rdeE` and `dv` classes): signed off by the lead (2026-11-17) on its
  draft v2, plus the re-check's L1 factoring** (`StepDecidesQ`), after a targeted review of v1 and a
  re-check of v2 (`notes/reviews/2026-11-17-adr36C.md`, `…-adr36Cv2.md`). The questions P11a's RDE driver asks one level down, needed to transliterate
  `runUcoreWith` (§12.6). It changes E3 and E5g's `QLogQ`/`libKind`, and E4's `step_decides`
  (definition changes). v2 answered the targeted review of v1 (`notes/reviews/2026-11-17-adr36C.md`;
  §14.9): `step_decides` assumes `QLogQ (T.snoc s) q` for every class, which **also amends
  amendment B's `step_decides`** (the lead, 2026-11-17).
- **Amendment found during M4 (§14.11; signed off by the lead, 2026-11-17):** `LevelImpl.base_decides`
  in `step_decides`' form (a checked answer or `.no`); reason `base_unchecked_unknown`.
- **Second amendment found during M4 (§14.12; signed off by the lead, 2026-11-17):** S23, S25 and
  S26 are stated for the concrete `p11bLevel`, not for every `P11bLevel` (S24 stays generic over
  every `LevelImpl`); a known limitation, recorded in ADR 0034 §6.4 too.

**Sources:**
- ADR 0034 (S0, signed off 2026-11-16) and its two review notes;
- ARCHITECTURE v2.1 (spike branch);
- the pilots (`s0probes/PilotNaive.lean`, `PilotExp.lean` v2.2);
- the library's P11b specs (`Risch/P11b/Spec/*`) and K1's QLog lemmas (`Risch/QLog/*`).

*Our reading* marks this ADR's interpretation.

## 1. The lead's instructions

### 1.1 Go-ahead for S1 (2026-11-16)

> Go-ahead for S1: draft its ADR first (reserve the next free number, rule 14b). Scope as in
> ARCHITECTURE.md and ADR 0034 §6: the transcendental core over an abstract level, with v1's risch
> as an instance proved equal on verdicts (P10/P11a behind equality lemmas), concrete runs refining
> the S0 specification through recorded traces. Carry forward S0's obligations and debts: D11
> (levels, realizations, steps) with sanity tests and statement-level controls; the two D11
> mutation survivors (P21, P22); the Pess descent lemma or its stated alternative; positive
> meanings stated before any completeness claim; ImplSound for explicit nos and ImplDecides per
> implementation; the linter cleanup when moving into Risch/Spec/; raw-metric estimates.
> Conservativity guards (item 11) and non-vacuous controls (items 12, 13). Full checklist; stop
> for my review brief.

### 1.2 On the review (2026-11-16)

> ADR 0036 review: copy ~/scratch/review-adr36/REPORT.md verbatim into notes/reviews/ with the
> provenance check. Then v2:
> - H1: state S23–S26 for the concrete implementation built from the P11b bodies (with their
>   Refines lemmas), not for arbitrary LevelImpl; keep only generically true statements
>   (soundness) generic. Add the QLog-shape constraint where the concrete proof needs it.
> - H2: defer the §4.2 / ADR 0034 amendment to the first stage where unknown is reachable (S5/S6);
>   prove S25 from S26 now (the reviewer's S25.lean); keep S27 and ImplDecidesC as optional lemmas;
>   check route (d): whether v1's procedure specs give the descent lemma, so ADR 0034 can stay
>   unamended. Record the outcome.
> - M4: keep the architecture decision: the user-facing run stays risch, proved to refine the
>   specification tree; drop integrateS1 as an executable entry point (or keep it noncomputable,
>   for proofs only). M5 measures refinement agreement on the 173 entries with M4's list (split by
>   route, zero unknown, time and peak RSS, certificates re-checked, a perturbed-L negative
>   control).
> - M1: D11's non-vacuity tests (Nonempty Real for ℚ(x) with d/dx via exists_realization and S21;
>   a regular log x MonoStep and an irregular log 2x one; a DiffHom).
> - M2 (list the survivors as milestone debts), M3 (li/int "fails" cases; PessFaithful for
>   implemented classes recorded as deferred with H2), L1–L4 (restore the >10% timing trigger and
>   add the S26 and H1 triggers; clarify or drop the S1Verdicts guard; per-body estimates at
>   2.0–2.2× each body's spec).
> Re-run the checklist; push; stop for a targeted re-review.

(Earlier, on v1's §4.2: "S27's route provisionally, pending the review". The review's H2 and §1.2
supersede it.)

### 1.3 On the targeted re-review (2026-11-16)

> ADR 0036 re-review: copy ~/scratch/review-adr36v2/REPORT.md verbatim into notes/reviews/ with the
> provenance check. Then:
> - M1: amend E3 now: implemented answer types gain a semantic no (Ok := LPess, chk := false), and
>   rde questions are presented by ℚ-log data; prove OkComplete (Comp T) on regular towers from E8
>   as an S1 theorem; record the passed-through-no rules (trees treat a passed-through semantic no
>   as negative; implementations never return .ans no; negatives stay explicit .no under
>   ImplSound).
> - M2: expMono (S22's exp case) with a regular control (eˣ over ℚ(x)) and an irregular one
>   (e^{x+1} after eˣ); defer the general shape's sign-off to the stage that uses it, recorded as
>   for D11.
> - L1: weaken step_qlog to checked strategies. L3: use S23's route (i). L4: note that S23/S25/S26's
>   instance is an M3 deliverable.
> - L2, the lead's decision: per body, up to 2.3× its existing spec is accepted with a stated cause,
>   above that stop; cumulatively, stop if M2's running total exceeds 2,700 lines. Build coreG
>   first; confirm specsize.py counts the same lemma kinds for coreG as for the pilots.
> Re-run the checklist. If the only definition changes are E3's (as above) and expMono, record ADR
> 0036 as signed off by the lead, merge it (docs-only, under the lock), and start the build at M0
> (S0's build), merging through gate_merge.sh at milestones.

## 2. Decision

**S1 re-expresses v1's transcendental core** (exp/log towers over ℚ(x), constants ℚ) **as an
instance of ADR 0034's specification layer:**
1. **D11 is signed off here** (E1), made universe-polymorphic so that v1's `Realization` *is* a
   `Real` (S21, proved).
   - **Non-vacuity tests** (E2c, review M1, re-review M2): a `Real` of ℚ(x) with d/dx exists; `log x`
     is a regular `MonoStep` and `log 2x` after it an irregular one; `eˣ` is a regular `MonoStep` and
     `e^{x+1}` after it an irregular one; the identity `DiffHom`. All proved.
   - **`MonoKind.general`'s sign-off is deferred** to the stage that uses it (ADR 0028's nonlinear
     monomials), as ADR 0034 deferred D11 to S1. Nothing in S1 uses it (mutant Y2, listed).
   - P21/P22 are caught (§7.8).
2. **Towers are levels** (E2: `towerLev T := ⟨Lvl n, T.D⟩`). A tower step is a monomial step, regular
   iff the tower is (S22, goal). Its log and exp cases are built (`logMono`, `expMono`, E2c).
3. **The level's question classes** (E3: `levelClass T`):
   - `li` (limited integration, O3), `rde` (the Risch DE, O4's `m = 1` form), `int` (integration,
     O2): implemented classes. Their answers are **`some` a solution** (meaning stated in the tower's
     own data, E3b; checked by differentiation) **or `none`, the semantic no** (meaning `Pess`,
     never accepted by the checker: v3, re-review M1);
   - **`rde` is presented by ℚ-log data** (v3): `rde c hs g'`, with its coefficient computed by
     `rdeCoeff` as `c′ + Σ qᵢ·hᵢ′/hᵢ` (`rdeCoeff_qlog`). v1's bodies ask only such RDEs: the exp
     step's `n·Db`;
   - `pld` (O5): the **leaf** class, answered by the library oracle `combFam`, re-checked (a
     `yes` by its identity, a `no` by recomputation).
4. **Pess: the stated alternative to the descent lemma** (E3c). The implemented classes' `Pess`
   are closed statements over **every** model `MO C n`, so no realization appears; `pld`'s `Pess`
   is in the tower's own data.
   - **Route (d) is adopted** (E8, E9, proved): v1's procedure specs give the descent lemma for
     `int`, `li` and ℚ-log `rde`. With the semantic no, **`OkComplete (Comp T)` holds on regular
     towers (S28)**, ADR 0034's obligation 2 as signed off (§4.2).
   - **The passed-through-no rules** (re-review M1):
     1. implementations never return `.ans none`: its `chk` is false, so it would be passed through
        and cited. Negatives stay explicit `.no`, under `ImplSound`;
     2. trees and continuations treat a passed-through semantic no (`some none`, from a correct
        strategy) as negative, as they treat `none`. `spec`'s continuation does so.
5. **Two implementation contracts** (review H1):
   - **`LevelImpl`** (E4): for every regular tower step, an implementation of the step's level
     questions by programs over the level below, with `ImplSound`, `ImplExact` and `ImplDecides` as
     fields (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are always `open`, at level 0 too.
     **Soundness (S24) holds for every `LevelImpl`.**
   - **`P11bLevel`** (E5g): the concrete implementation's interface, a `LevelImpl` whose trees
     **ask only ℚ-log `pld` questions** (`step_qlog`) and **refine the P11b provenance bodies**
     (`refines`, against the library's outcomes `libKind`).
     - **S23, S25 and S26 are stated for `P11bLevel`.** S26 is false for an arbitrary `LevelImpl`
       (review H1). `step_qlog` quantifies over checked strategies (re-review L1).
     - **Its instance `p11bLevel`** (whose trees are the P11b bodies') **is an M3 deliverable**
       (re-review L4). Until then, S23/S25/S26 are signed off as statements about an interface with
       no instance yet; triggers 4 and 6 guard its construction.
6. **The specification and its answer** (E5). The specification program is the tower check, then
   the question `int f`, flattened through every level below. `specAnswer := report libOracle (spec
   T f)` is **`noncomputable`, for proofs and M5's measurement only** (review M4).
   - **The user-facing run stays `risch`,** proved to refine the specification on verdicts (S23).
   - ARCHITECTURE v2 §2.7's decision ("`Prog` is not adopted as the executable representation")
     stands.
7. **The headline goals** (E6):
   - S23: `risch` refines the specification on verdicts (P10 and P11a behind this equality);
   - S24: soundness in every realization, for every `LevelImpl`;
   - S25: ADR 0034's S14 instantiated, **proved** from S26;
   - S26: never `unknown`, v1's `risch_ne_unknown` carried over;
   - S27 (E7): optional;
   - **S28 (E9): `OkComplete (Comp T)` on regular towers, proved.**

**"Concrete runs refining the specification through recorded traces"** (*our reading*, made
precise):
- The recorded trace of a run is the path of its tree under the strategy the run's oracle and
  callbacks induce (ADR 0034 D2's `Prog.path`).
- Each P11b provenance body gets **`Refines` (ADR 0034 D7)**: under every checked strategy
  admissible on the path, the tree evaluates to the library body applied to callbacks built from
  the strategy (the pilots' `eval_eq`).
- Composed level by level (`eval_flatten`), these give `P11bLevel.refines`: under the library oracle,
  each level question's tree has the library's outcome.
- **No provenance body changes.** The trees are new code, proved equal to the signed-off bodies,
  under the case-split-first convention (ADR 0034 §5).

## 3. Definitions for sign-off (Appendix A, Part 2)

| # | names | content |
|---|---|---|
| E1 | `Lev`, `Real`, `DiffHom`, `MonoKind` (with `general`), `MonoStep`, `MonoStep.Regular`, `Real.map` | **D11, final:** `Real`/`DiffHom` in any universe `u`; `Real.map` transports a realization along a `DiffHom` (uses `DiffHom.deriv`: P22) |
| E2 | `towerLev`, `realOfRealization`, `realizationOfReal` | towers as levels; the realization equivalence |
| E2c | `x0`, `DiffHom.id`, `logMono`, `expMono` (`logMono`/`expMono` are S22's log and exp cases) | D11's non-vacuity controls (§2.1) |
| E3 | `LQ` (`rde` by ℚ-log data, v3), `rdeCoeff` (v3), `LA` (semantic no, v3), `LOk`, `LChk`, `LPess`, `levelClass` | the level's question classes (§2.3–2.4) |
| E4 | `emptyClass`, `LevelImpl` (now with `base_pld_open`, review L1) | the soundness contract (§2.5) |
| E5 | `CompBelow`, `implComp`, `Comp`, `spec`, `levelOracle`, `oracleBelow`, `libOracle`, `specAnswer` (`noncomputable`; was `integrateS1`) | the composed class, the specification program, the library oracle, the specification's answer |
| E5g | `QLogQ`, `ioutKind`, `libKind`, `P11bLevel` | the concrete implementation's interface (§2.5, review H1) |
| E6 | `verdictA`, `verdictR` | verdicts, for equality up to certificates |
| E7 | `ImplDecidesC` | decisiveness over correct strategies (optional, §4.2) |

`MonoKind.general` is in E1, but its sign-off is deferred (§2.1).

**Notes:**
- **`LOk (.pld η α) .no` is conditional:** `IsRegularTower T → ¬ IsLogDerivRadical η → ¬
  IsExpLogDerivElt η α`. That is exactly what `combFam_correct` gives, so a recomputed `no` is
  sound. The pld questions the run asks have `η = D b` of an exp step of a regular tower, where
  both conditions hold. `Pess` (`¬ IsExpLogDerivElt`) is unconditional and in the tower's own data,
  as v1's `PLDQ.Holds` is.
- **`LA` is an `abbrev`,** so answers have their concrete types in meanings and checkers.
- **`libKind` is the refinement target.** It names the library's signed-off procedures (`runUW`,
  the drivers' `li`, `rdeFromParam`) with `combFam`, the oracle of `risch` (`rischB`), so it adds
  no trusted code. The `#guard`s in Appendix B show both outcomes for each implemented class (item
  12), so a constant cannot satisfy `refines`.
- **`P11bLevel.refines` compares outcome kinds, not certificates.** S23 claims verdicts only (ADR
  0034 §2.1–2.5).

## 4. Statements

| # | name | for | status |
|---|---|---|---|
| S13 | `MonoStep.extends` (with `hreg : s.Regular`) | — | **moved** (lead, 2026-11-16; §12.4): with `MonoKind.general`, to the first stage that needs extension over an abstract level (S3/S5); not in the library until then |
| S21 | `realization_real_inverse` | — | **proved** (`rfl`) |
| S22 | `exists_towerMono` | — | goal (log case: `logMono`, built) |
| — | `MonoStep.not_regular`, `Real.map`, `pld_okComplete` | — | **proved** |
| — | E2c: `real_base_nonempty`, `Real.map_id`, `lvl_gen`, `logMono_regular`, `logx_mono_regular`, `log2x_mono_irregular`, `real_x_not_const_nonvacuous`; v3: `not_isLogDerivRadical_D_x0`, `expMono_regular`, `expx_mono_regular`, `expx1_mono_irregular` | — | **proved** (review M1, re-review M2) |
| — | E3: `rdeCoeff_qlog` | — | **proved** (v3) |
| — | E3e: `rde_pess_fails`, `pld_pess_fails`, `li_pess_fails`, `int_pess_fails`; v3: `semantic_no_not_ok` | — | **proved** (`li`/`int`: review M3) |
| S23 | `risch_verdict_eq_spec` | **`p11bLevel`** (restated at M4, §14.12; was every `P11bLevel`) | proved at M4, by route (i) (re-review L3) |
| S24 | `specAnswer_sound` | every `LevelImpl` | proved at M4 (ADR 0034 S7 `report_sound` + the `ImplSound` fields via S3/S4 + `transfer_negative`) |
| S25 | `specAnswer_unknown_iff` | **`p11bLevel`** (restated at M4, §14.12) | **proved from S26** (`absurd h (specAnswer_ne_unknown T f qs)`) |
| S26 | `specAnswer_ne_unknown` | **`p11bLevel`** (restated at M4, §14.12) | proved at M4 (`implComp_lib_answered`: `step_qlog`, `b1At_qlog` + `combFam_decides`, `libOut_ne_open`/`libOut_checked` through `implComp_lib`; `cited_spec_nil`) |
| S27 | `exists_decisive_correct_leaves` | `LevelImpl` + `ImplDecidesC` | **optional** goal (review H2) |
| — | E8: `not_cited_of_qlog`, `int_descent`, `li_descent`, `rde_descent_qlog` | — | **proved** (route (d), §4.2) |
| S28 | E9: `comp_okComplete` (with `levelClass_okComplete`, `compBelow_okComplete`, `okComplete_plus`) | — | **proved** (v3, re-review M1) |

**Axioms of the proved items:** every proved item above uses `[propext, Classical.choice,
Quot.sound]` (`#print axioms` on each, 2026-11-16; §7.13). That includes `specAnswer_unknown_iff`,
whose axioms are those of the `sorry`'d S26 plus none of its own; its `#print axioms` shows
`sorryAx` through S26, by design.

### 4.1 How S23 puts P10/P11a behind verdict equalities

`risch` is `rischW`: the tower check, then `rischB`, which reads `runUW combFam` (`risch_eq_rischB`
on regular towers). `runUW` dispatches log towers to P10 (`runX`) and log-below-exp towers to P11a
(`runUcoreWith`). The specification's trees use the P11b steps everywhere.
- **On a regular tower both are decision procedures** for "is `f` elementary?":
  - `risch` through `risch_ne_unknown` and `runUW_int_iff_of_correct`;
  - the specification through S24 and S26.
- **S23's proof route is (i)** (re-review L3): `refines` at `int f` relates the composed tree's
  outcome to `runUW combFam`'s, and S26 rules out cited questions. The semantic route (ii) is not
  used: it needs a realization in `Type u`, and `exists_realization` gives one in `Type`.
- **On an irregular tower** both answer `invalidTower`: `spec`'s `| _ =>` arm is reached only on
  `.regular`, because `checkTower` is never `.failed` (`checkTower_ne_failed`, review L4).
- **No certificate equality is claimed:** the two may emit different valid certificates.
- **The inventory-A finding** (ARCHITECTURE v2 §2.1) is what makes the P11b-only route total on log
  towers: `stepLogW_total` is unconditional, and `PLDQ` is empty there.

### 4.2 ADR 0034's completeness obligation: met by route (d) (v3)

**The gap (v1).** ADR 0034 §4.1 obligation 2 (re-review H1) asks for `OkComplete` (every question has
a *true* answer) for **every class in `Comp T`**. With positive-only answers, that fails: `rde 0
(1/x)` has no solution. v1 proposed S27's route as ADR 0034 amendment A; v2 deferred it.

**Route (d), adopted in v3** (re-review M1; lead, 2026-11-16).
- **E8 (proved, v2):** v1's procedure specs give the descent lemma ("a solution in `Lvl n`, or none
  in any `MO C n`"):

| class | outcome | from v1's signed-off specs (all with `combFam`, on a regular tower) |
|---|---|---|
| `int a` | `int_descent` | `runUW_int_check` (a certificate), `runUW_no` (over every `MO C n`), `runUW_total`; `undecided` excluded by `not_cited_of_qlog` (K1-B3 `b1At_qlog` + `combFam_decides`, with `runUW_qlog_all` and `runUW_cited`) |
| `li α η` | `li_descent` | `drvs_li_total`, `drvs_li_spec`; its `no` is conditional on its cited questions, and those are ℚ-log (`drvs_qlog`, unconditionally) and cited (`drvs_allCited`), so there are none |
| `rde g g'` | `rde_descent_qlog`, **for a ℚ-log coefficient** | `rdeFromParam_spec`, `rdeFromParam_ne_err`, `drvs_param_ne_none`; `undecided` excluded only when `g` is ℚ-log (`drvs_qlog`'s first clause assumes it) |

- **E3 amended (v3):**
  - the implemented answer types carry a semantic no (`none`: `Ok := LPess`, `chk := false`);
  - `rde` is presented by ℚ-log data, so its coefficient is ℚ-log by construction (`rdeCoeff_qlog`).
- **E9 (proved, v3):** `levelClass_okComplete` per level and **S28 `comp_okComplete`**:
  `OkComplete (Comp T)` on every regular tower.
- **ADR 0034's S8 and S14 then apply as signed off.** Amendment A is not needed. Its file records
  this, and the review's H2 (a)–(b) for the record.
- **S25 is still proved from S26** (S1 never answers `unknown`). S28 matters for the stages where
  `unknown` is reachable (S5/S6). There, curve-level classes need their own `OkComplete`; route (d)
  settles only the transcendental classes.
- **What the semantic no changes in runs:** nothing. `chk` never accepts it, so a checked strategy
  (the library oracle's) never supplies it. It exists for correct strategies, i.e. for the meaning
  of completeness. The passed-through-no rules (§2.4) keep runs and trees consistent with it.
- **Evidence for S5** (the re-review, *its reading*): B90's radical-case coefficients have ℚ-log form
  ((S_exp2), p.152: `mᵢᵢ/e − m·η′`; (S_log2), p.146). Unverified here against the PDF; to be checked
  at S5.

**PessFaithful for implemented classes.** Relative to the positive `Ok`, `Pess q ↔ ¬ ∃ a, Ok q (some
a)`:
- ⇐ is E8;
- ⇒ is the checker's soundness carried to `MO C n`.

It is not needed in S1 (nothing is cited, by S26), and is built at S5/S6 when citations appear.
`semantic_no_not_ok` shows the semantic no is false on solvable questions (a "Pess fails" control
per class).

## 5. S0's obligations and debts, carried forward

| ADR 0034 obligation / debt | where in S1 |
|---|---|
| D11 sign-off with sanity tests and statement-level controls | E1/E2 + Appendix B: `x′ = 1`, constants `0`, `(log x)′ = 1/x`, `(eˣ)′ = eˣ`, `x` not constant (`#guard`s on real tower arithmetic); `real_x_not_const` and its non-vacuous companion; `irregular_real`; S21; **E2c (review M1, re-review M2):** `real_base_nonempty` (a `Real` of ℚ(x) with d/dx), `logx_mono_regular`, `log2x_mono_irregular`, `expx_mono_regular`, `expx1_mono_irregular`, `DiffHom.id`/`Real.map_id`; `general` deferred (§2.1) |
| P21 (`MonoStep.Regular := True` survived) | **caught:** `MonoStep.not_regular` and `log2x_mono_irregular` (§7.8 P5) |
| P22 (`DiffHom.deriv` dropped survived) | **caught:** `Real.map` breaks (§7.8 P6) |
| P20 (`Real.constants` caught only by arity) | now caught by meaning too: `realOfRealization`'s `constants` field (§7.8 P8) |
| The Pess descent lemma or its stated alternative | the stated alternative (E3c), and route (d): E8's descent from v1's specs, giving S28 (§4.2) |
| Positive meanings before any completeness claim | E3b, in the tower's own data, checked by differentiation; `checkTowerIntegral_sound_gen` carries `int`'s to realizations |
| `ImplSound` for explicit `no`s; `ImplDecides` per implementation | `LevelImpl`'s fields (E4); `ImplDecidesC` optional (E7); the passed-through-no rules (§2.4) |
| `ImplExact` | `LevelImpl`'s fields |
| Realization-independent, faithful `Pess` for every citable class | realization-independent: E3c. "Fails" cases proved for all four classes (`rde_pess_fails`, `pld_pess_fails`, `li_pess_fails`, `int_pess_fails`, `semantic_no_not_ok`). "Holds" cases: build tests (§7.6). **Faithfulness for implemented classes: ⇐ is E8; the full statement at S5/S6** (§4.2); `pld`'s is by its definition |
| Refinement per provenance body, case-split-first convention | M2 (§8), composed into `P11bLevel.refines`; the pilots are the first two |
| Linter cleanup when moving S0 into `Risch/Spec/` | M0 (§8) |
| Raw-metric estimates | §8, per body (review L3) |

## 6. Conservativity (item 11) and the corpus

- **S1 changes no routing and no existing definition.** `risch`, `runUW` and every provenance body
  are untouched. `specAnswer` is not an entry point (review M4).
- **Item 11 does not apply** (no routing change; review L2). The existing `Test/RouteCorpus*` guards
  test `risch`, which S1 does not change, and must still pass at every S1 merge. **v1's proposed
  `Test/S1Verdicts.lean` is dropped:** its inputs (ADR 0014's `g0` route) are algebraic, outside
  the specification's domain. M5 replaces it.
- **M5: refinement agreement on the corpus** (checklist item 9, measured through the Lean entry
  points; review M4). On all 173 exp/log corpus entries, a `Test/` harness evaluates a test-local
  copy of `specAnswer p11bLevel T f` (equal to it by `rfl`) beside `risch T f`, with `--no-lock`
  (correctness mode). It records:
  1. **agreement, split by route:** `verdictA = verdictR` on 173/173, reported per `runUW` route (P10
     log towers, P11a, P11b), where the bodies differ;
  2. **zero `unknown`** from the specification (S26 empirically, and H1's shape question);
  3. **time and peak RSS** per entry of both evaluations (memory note; the parallel cap). These are
     information, not a gate; any comparison that is to count as a timing measurement is re-run
     under the lock (rule 12);
  4. **every `integral` certificate re-checked** by `checkTowerIntegral`;
  5. **a negative control:** a perturbed `P11bLevel`-shaped implementation (one step returning `.no`
     falsely) changes at least one verdict, so the comparison can fail (item 12).

  **Results (M5, 2026-11-17; §12.21).** Run as a compiled corpus runner, as the lead asked
  (`lake exe speccorpus`, `scripts/run_speccorpus.py`: no lock, `nice -n 19`, 300 s per entry,
  6144 MB cap, 10 jobs), with one entry per route in `Test/SpecCorpusSubset.lean`:
  1. **agreement:** `spec = risch` on **172/172** entries that finished in 300 s: P10 57/57 (40
     integral, 17 notElementary), P11a 109/109 (80, 29), P11b 6/6 (2, 4). **One entry,
     `S-issue23948`, timed out at 300 s on all three paths, `risch` included** (a known slow input:
     `corpus/EXPLOG_TRIAGE.md`, `notes/p14-slow-inputs.md`). Re-run alone with a 1,200 s limit (the three paths in parallel, `nice -n 19`), all three timed out again (peak RSS 111–112 MB each); `risch` itself took 294–619 s in earlier runs (`corpus/ROUTE_RESULTS.md`, `ROUTE4_RESULTS.md`). **So agreement on it is not established** (a timeout is not agreement); it is a performance limit shared with `risch`, not a disagreement and not an `unknown`.
  2. **zero `unknown`** from the specification;
  3. **time and peak RSS** (information, not timing measurements): see §12.21's table;
  4. **all 244 `integral` certificates** (`risch`'s and the specification's) pass
     `checkTowerIntegral`;
  5. **the perturbed implementation** (the top `int` at an exp step answered `.no`) changed **80**
     verdicts (every `integral` on an exp-topped tower), so the comparison can fail.

## 7. Pre-sign-off checklist

### 7.1 Rule 9c table (as amended, v3.1)

| stage / checker | input | witness or problem data |
|---|---|---|
| `spec T f` | `T`, `f` | problem data; all questions computed by the trees from `f` and checked answers |
| `LChk` | answers | witnesses: `(b, c)`, `y`, a `TowerIntegralCert`, PLD answers |
| `LChk (.pld _ _) .no` | — | recomputation of `combFam` (canonical) |
| `libOracle` | — | the library's deterministic `combFam`: "computed from `f`" by `spec T f` with this fixed oracle |
| `LevelImpl.step` | lower answers | checked; outputs re-checked by `flatten` |
| `P11bLevel.refines`, `libKind` | — | no input: a property of the trees, against signed-off library procedures |
| `rde c hs g'` (v3) | the ℚ-log presentation `c`, `hs` | problem data computed by the trees from `f` and checked answers (as every question); the coefficient is computed from it by `rdeCoeff`, never supplied |
| the semantic no (v3) | — | not a witness: `chk` rejects it; only correct strategies (the meaning of completeness) supply it |
| S25's `τ` | correct strategies | any (the ∀-choice form, (a′)); vacuous in S1 (S26) |

### 7.2 Degenerate settings (machine-checked where feasible)

| setting | result | test |
|---|---|---|
| zero derivation on a level | an irregular level has a `Real` | `irregular_real` |
| a realization of ℚ(x) with d/dx | exists (so the universal controls are not vacuous) | `real_base_nonempty`, `real_x_not_const_nonvacuous` |
| a realization sending `x` to a constant | impossible | `real_x_not_const` |
| an irregular log step (`log 2x` after `log x`) | `¬ Regular` (a new constant) | `log2x_mono_irregular` |
| a regular log step (`log x`) | `Regular` | `logx_mono_regular` |
| an irregular exp step (`e^{x+1}` after `eˣ`) | `¬ Regular` (the quotient is a new constant) | `expx1_mono_irregular` |
| a regular exp step (`eˣ`) | `Regular` | `expx_mono_regular` |
| the semantic no as an answer | rejected by every implemented class's checker | `#guard`s (`li`, `rde`, `int`) |
| the semantic no on a solvable question | false (not a trivial meaning) | `semantic_no_not_ok` |
| a zero `hᵢ` in an `rde` presentation | contributes `0` (still ℚ-log) | `#guard` (`rdeCoeff … [(5, 0)] = 0`), `rdeCoeff_qlog` |
| a PLD `yes` with `z = 0` | rejected (the identity alone holds) | `#guard` |
| limited integration with a non-constant `c` | rejected (the identity alone holds) | `#guard` (`li x 1` with `(0, x)`) |
| a `no` the oracle did not give | rejected | `#guard` (`pld 1 1`) |
| a log certificate with a zero argument | rejected | `#guard` |
| `int 0` | the zero certificate accepted | `#guard` |
| `rde` with `g ≠ 0` | `g` matters | `#guard`s (`rde 1 (x+1)` vs `rde 1 1`) |
| an `undecided` PLD answer | rejected | `#guard` |
| a solvable question's `Pess` | fails, for each class | `rde_pess_fails`, `pld_pess_fails`, `li_pess_fails`, `int_pess_fails` |
| an `rde` coefficient not of ℚ-log form | not expressible (v3: `rde` is presented by ℚ-log data) | `rdeCoeff_qlog` |
| characteristic `p` | not applicable: constants ℚ; `Lev` has `CharZero` | by type |

### 7.3 Honest-input controls

Every checker has an accepted honest answer in Appendix B:
- `rde 0 [] 1` with `some x`; `rde x [] (x+1)` (coefficient `x′ = 1`) with `some x`; `rde x [(−1, x)] x`
  (coefficient `1 − 1/x`) with `some x`, where the log term matters;
- `li 1 0` with `(x, 0)`;
- `int 1` with `v = x`; `int 0`;
- `pld 1 1` with `yes 1 1`.

The refinement target `libKind` answers `some true` on solvable questions (`int 1`, `int x·eˣ`,
`li 1 0`, `rde 0 [] 1`, `rde x [(−1, x)] x`) and `some false` on unsolvable ones (`int eˣ/x`,
`li (1/x) 1`, `rde 0 [] (1/x)`).

### 7.4 No unstated signatures

Every definition has its statements; the goals S13, S22–S24, S26, S27 are stated. `MonoKind.general`
is not signed off here (§2.1).

### 7.5 Path coverage

- **The exit's target class is exp/log towers.** The two pilots show the two step kinds flowing
  through D1–D3, D7 and D12.
- **The end-to-end path test** (an exp tower, e.g. `∫ eˣ(1+x)` on `ℚ(x)(eˣ)`, through the
  specification) needs `p11bLevel`: M3's first test. Recorded as a stand-in (§7.6).

### 7.6 Stand-ins

- **The end-to-end path test** (above), at M3.
- **The "Pess holds" sanity cases** for `rde`, `li` and `int` (e.g. `rde 0 (1/x)`: no solution in
  any `MO C 0`). They need `MO C 0`'s derivation identified with `ratDerivation`, then
  `not_exists_deriv_eq_inv_X`. Due at M1. (E8 gives them on regular towers from v1's specs, e.g.
  `rde_descent_qlog` with `libKind`'s `some false`, so M1 may take that route.)

### 7.7 Failure-site table

| failure site | what would go wrong | excluded by | status |
|---|---|---|---|
| a realization of the tower's level not a v1 realization (or back) | two semantics drift | `realization_real_inverse` | proved |
| no realization exists (item 10) | every universal meaning vacuous | `real_base_nonempty`, `real_x_not_const_nonvacuous` | proved |
| a level sends `x` to a constant | a degenerate model | `real_x_not_const` | proved |
| an irregular step taken as regular | a wrong verdict | `MonoStep.not_regular`, `log2x_mono_irregular`, `expx1_mono_irregular` | proved |
| an irregular tower answered as if regular | a wrong verdict | `specAnswer_sound` (invalidTower is data-level), `checkTower_ne_failed` (the `spec` arm; the irregular_real control in Appendix B) | goal / proved |
| `spec` skips the tower check | `notElementary` on an irregular tower | `specAnswer_sound`, `risch_verdict_eq_spec` (mutant X1, a debt) | goal |
| a transported realization loses the derivation | a wrong meaning | `Real.map`, `Real.map_ρ`, `Real.map_id` | proved |
| a wrong positive answer accepted | a false `integral` | `LChk_sound`, `levelClass` (checkers verify by differentiation; the `#guard` controls) | proved |
| a `no` the oracle did not give accepted | a wrong `notElementary` | `LChk_sound`, `levelClass` (recomputation) | proved |
| an implemented class's `Pess` depends on the realization | an `unknown` whose meaning depends on R | `levelClass` (LPess over every model), `rde_pess_fails`, `li_pess_fails`, `int_pess_fails` | proved |
| an implemented question with no true answer (ADR 0034 obligation 2) | S8/S14 unusable as signed off | `comp_okComplete`, `levelClass_okComplete` (route (d) and the semantic no) | proved |
| an `rde` coefficient outside route (d)'s ℚ-log precondition | a question with no true answer | `rdeCoeff_qlog` (the presentation), `rde_descent_qlog` | proved |
| the semantic no accepted by a checker, or trivially true | a false `notElementary` from a correct strategy | `LChk_sound`, `semantic_no_not_ok` (and the `#guard`s) | proved |
| the iff vacuous because implemented classes are not answer-complete | a vacuous headline | `specAnswer_unknown_iff` (from S26: nothing is cited in S1), `comp_okComplete` | proved (from a goal) |
| the verdict mapping wrong | a changed answer reported equal | `risch_verdict_eq_spec`, `verdictA` (mutant X2, a debt) | goal |
| the specification disagrees with `risch` | a changed answer | `risch_verdict_eq_spec` | goal |
| a `pld` question outside `combFam`'s decided shape (review H1) | `unknown` from the specification | `specAnswer_ne_unknown`, `P11bLevel` (its step_qlog field), `not_cited_of_qlog` | goal / proved |
| an implementation never decides | `unknown` everywhere | `specAnswer_ne_unknown` (with `ImplDecides`, a `LevelImpl` field) | goal |
| an implementation claims `no` falsely | a wrong `notElementary` | `specAnswer_sound` (`ImplSound`, a `LevelImpl` field) | goal |

#### 7.7.1 Script output

```
ok   row a realization of the tower's level not a v1 realization (or back): realization_real_inverse
ok   row no realization exists (item 10): real_base_nonempty, real_x_not_const_nonvacuous
ok   row a level sends `x` to a constant: real_x_not_const
ok   row an irregular step taken as regular: MonoStep.not_regular, log2x_mono_irregular, expx1_mono_irregular
ok   row an irregular tower answered as if regular: specAnswer_sound, checkTower_ne_failed, spec
ok   row `spec` skips the tower check: specAnswer_sound, risch_verdict_eq_spec
ok   row a transported realization loses the derivation: Real.map, Real.map_ρ, Real.map_id
ok   row a wrong positive answer accepted: LChk_sound, levelClass
ok   row a `no` the oracle did not give accepted: LChk_sound, levelClass
ok   row an implemented class's `Pess` depends on the realization: levelClass, rde_pess_fails, li_pess_fails, int_pess_fails
ok   row an implemented question with no true answer (ADR 0034 obligation 2): comp_okComplete, levelClass_okComplete
ok   row an `rde` coefficient outside route (d)'s ℚ-log precondition: rdeCoeff_qlog, rde_descent_qlog
ok   row the semantic no accepted by a checker, or trivially true: LChk_sound, semantic_no_not_ok
ok   row the iff vacuous because implemented classes are not answer-complete: specAnswer_unknown_iff, comp_okComplete
ok   row the verdict mapping wrong: risch_verdict_eq_spec, verdictA
ok   row the specification disagrees with `risch`: risch_verdict_eq_spec
ok   row a `pld` question outside `combFam`'s decided shape (review H1): specAnswer_ne_unknown, P11bLevel, not_cited_of_qlog
ok   row an implementation never decides: specAnswer_ne_unknown, ImplDecides, LevelImpl
ok   row an implementation claims `no` falsely: specAnswer_sound, ImplSound, LevelImpl
failure-site check passed (19 rows, draft ~/scratch/adr36/Draft.lean)
exit 0
```

### 7.8 Mutation table (both modes; `main`'s harness)

Command: `python3 scripts/mutate_common.py notes/decisions/0036-mutants.json --root ~/scratch/wt-adr36`
(v3, on the final draft: 5 min 21 s; identical to the earlier v3 run). The spec includes the reviews' mutants (X1–X12, Y1–Y2) and the new definitions of v2 and v3.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 rde checker ignores g: 3 #guard failures, 1 other errors -> caught
M2 li checker drops constancy: 1 #guard failures, 1 other errors -> caught
M3 int checker accepts all: 2 #guard failures, 1 other errors -> caught
M4 pld yes drops z ≠ 0: 1 #guard failures, 1 other errors -> caught
M5 pld no accepted always: 1 #guard failures, 2 other errors -> caught
M6 towerLev with zero derivation: 4 #guard failures, 12 other errors -> caught
M7 pld undecided accepted: 1 #guard failures, 1 other errors -> caught
M8 libKind int verdicts swapped: 3 #guard failures, 0 other errors -> caught
M9 libKind li constant some true: 1 #guard failures, 0 other errors -> caught
M10 the semantic no accepted (li): 1 #guard failures, 1 other errors -> caught
M11 rdeCoeff drops the log terms: 2 #guard failures, 3 other errors -> caught
summary: 11 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 LOk rde wrong meaning: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 LPess rde := True: 0 #guard failures, 2 other errors -> caught (proofs on)
P3 LPess pld := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 LOk pld no unconditional True: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 MonoStep.Regular := True (P21's debt): 0 #guard failures, 4 other errors -> caught (proofs on)
P6 DiffHom.deriv dropped (P22's debt): 0 #guard failures, 5 other errors -> caught (proofs on)
P7 Real.deriv dropped: 0 #guard failures, 7 other errors -> caught (proofs on)
P8 Real.constants dropped: 0 #guard failures, 6 other errors -> caught (proofs on)
P9 Real.const dropped: 0 #guard failures, 5 other errors -> caught (proofs on)
P10 pld Ok yes drops z ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
P11 LPess li := True (review X6): 0 #guard failures, 2 other errors -> caught (proofs on)
P12 LPess int := True (review X7): 0 #guard failures, 2 other errors -> caught (proofs on)
P13 MonoStep.Regular := False (review X9): 0 #guard failures, 4 other errors -> caught (proofs on)
P14 logMono drops the log shape (θ := 0): 0 #guard failures, 6 other errors -> caught (proofs on)
X1 spec skips the tower check: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M3's end-to-end #guards on the spec's answer for an irregular tower (needs a P11bLevel) and M4's S24 proof (invalidTower is data-level))
X2 verdictA swaps integral/notElementary: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S23 proof (risch_verdict_eq_spec) and M5's corpus verdict comparison)
X3 levelOracle answers nothing: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S26 proof (combFam must decide the leaves) and M3's end-to-end #guards)
X4 LevelImpl.step_decides dropped: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S26 proof (no_passthrough needs step_decides))
X5 LevelImpl.step_sound dropped: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S24 proof (flatten_sound needs ImplSound))
X8 S27 hleaf dropped: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's proof of S27, if the optional lemma is built (review H2: S1 does not need it))
X10 QLogQ pld := True (H1): 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S26 proof (b1At_qlog needs the ℚ-log shape))
X11 P11bLevel.step_qlog dropped (H1): 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S26 proof (step_qlog is its leaf-decisiveness input))
X12 P11bLevel.refines dropped (H1): 0 #guard failures, 0 other errors -> survives (listed: milestone debt (review M2): M4's S23/S26 proofs (refines at int f) and M5's corpus comparison)
P15 LOk semantic no := True (int): 0 #guard failures, 2 other errors -> caught (proofs on)
P16 expMono drops the exp shape's θ (review Y1): 0 #guard failures, 6 other errors -> caught (proofs on)
Y2 MonoKind.general shape := True (review Y2): 0 #guard failures, 0 other errors -> survives (listed: general's sign-off is deferred to the stage that uses it (ADR 0028's nonlinear monomials; re-review M2): nothing in S1 uses the general shape)
proofs-on summary: 16 caught, 10 listed survivors, 0 unexplained survivors []
exit 0
```

- **P21 and P22, ADR 0034's survivors, are caught** (P5, P6), by `MonoStep.not_regular`,
  `log2x_mono_irregular` and `Real.map`.
- **The review's X6, X7 and X9 are now caught** by meaning: P11, P12 (`li_pess_fails`,
  `int_pess_fails`) and P13 (`logx_mono_regular`, no longer only by breaking a proof).
- **v3's additions are caught:**
  - M10: the semantic no accepted, caught by the `#guard`s;
  - M11: `rdeCoeff` drops the log terms;
  - P15: the semantic no's meaning becomes `True`, caught by `semantic_no_not_ok`;
  - P16: the re-review's Y1, the exp shape, caught by `expMono`.
- **X1's replacement uses v3's continuation.** With v2's it failed to type-check, a catch for an
  unrelated reason, so it is listed instead.
- **Y2** (`general`'s shape trivial) is listed: its sign-off is deferred (§2.1).
- **Milestone debts** (review M2): the nine listed survivors, each with the milestone that must
  catch it. All are on definitions whose only uses are the `sorry`'d goals S23, S24, S26, S27, or
  on `P11bLevel`'s fields:

| survivor | caught at |
|---|---|
| X1 `spec` skips the tower check | M3: end-to-end `#guard`s on an irregular tower; M4: S24 |
| X2 `verdictA` swaps the verdicts | M4: S23; M5: the corpus comparison |
| X3 `levelOracle` answers nothing | M4: S26; M3: end-to-end `#guard`s |
| X4 `step_decides` dropped | M4: S26 (`no_passthrough`) |
| X5 `step_sound` dropped | M4: S24 (`flatten_sound`) |
| X8 S27's `hleaf` dropped | M4, only if the optional S27 is built |
| X10 `QLogQ` trivial | M4: S26 (`b1At_qlog`'s precondition) |
| X11 `step_qlog` dropped | M4: S26 |
| X12 `refines` dropped | M4: S23/S26; M5 |
| Y2 `MonoKind.general`'s shape trivial | the stage that signs off `general` (ADR 0028's nonlinear monomials) |

### 7.9 Corpus reach

M5 (§6), through the Lean entry points. Not claimed in this draft.

### 7.10 Non-vacuity

- **Realizations:**
  - a realization of ℚ(x) with d/dx exists (`real_base_nonempty`, from `exists_realization` and
    S21);
  - S13 (regular monomial steps extend realizations), with `exists_realization` (v1);
  - the failure-site row "no realization exists" (§7.7).
- **The iff (S25):** holds vacuously in S1, because S26 gives no `unknown`. Its right-hand sides are
  not vacuous: S28 (`OkComplete (Comp T)`) gives, by ADR 0034's S9, a correct strategy decisive on
  every path. S5/S6 use this when `unknown` becomes reachable.

### 7.11 Routing conservativity

None (§6): no routing change. The `Test/RouteCorpus*` guards still apply; `Test/S1Verdicts.lean` is
dropped (review L2).

### 7.12 Items 12 and 13 (non-vacuous controls; ImplSound/ImplDecides)

**Item 12** (non-vacuous controls). Each control fails for a reason connected to what it tests. A
vacuous one (`(0, 0)` for limited integration, failing for an unrelated reason) was removed while
drafting v1. v2's `libKind` guards show both outcomes per class, so the refinement target is not
constant.

**Item 13** (`ImplSound`/`ImplDecides`). These are `LevelImpl`'s fields, discharged per
implementation at M3:
- **checkable negatives:** none exist for the transcendental core's implemented classes (no
  certificate of "no solution"), so explicit `.no`s with `ImplSound` are used, as item 13 allows;
- **producers:** none inside implementations. The library oracle is deterministic code, not a
  producer;
- **the semantic no:** never returned by implementations (`.ans none` would be passed through and
  cited). Negatives stay explicit `.no` under `ImplSound` (§2.4);
- **faithful `Pess`:** realization-independent for every class; faithfulness for the implemented
  classes deferred with H2 (§4.2).

### 7.13 Compilation and axioms

- `lake env lean` on Appendix A + B (Draft v3 + Tests), extracted from this file: no errors; every
  `#guard` passes. Six intended `sorry`s: S13, S22, S23, S24, S26, S27.
- `#print axioms` (2026-11-16), each `[propext, Classical.choice, Quot.sound]`:
  - `realization_real_inverse`, `MonoStep.not_regular`, `pld_okComplete`;
  - E2c: `real_base_nonempty`, `Real.map_id`, `logx_mono_regular`, `log2x_mono_irregular`,
    `real_x_not_const_nonvacuous`;
  - E3e: `li_pess_fails`, `int_pess_fails`;
  - E8: `int_descent`, `li_descent`, `rde_descent_qlog`;
  - v3: `rdeCoeff_qlog`, `expMono_regular`, `expx_mono_regular`, `expx1_mono_irregular`,
    `semantic_no_not_ok`, `comp_okComplete`.
- `specAnswer_unknown_iff` shows `sorryAx` through S26 only.

```
'Risch.S1.realization_real_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.MonoStep.not_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.pld_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.real_base_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.Real.map_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.logx_mono_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.log2x_mono_irregular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.real_x_not_const_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.not_isLogDerivRadical_D_x0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.expMono_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.expx_mono_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.expx1_mono_irregular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeCoeff_qlog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.li_pess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.int_pess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rde_pess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.pld_pess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.semantic_no_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.int_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.li_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rde_descent_qlog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.levelClass_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.comp_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.specAnswer_unknown_iff' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## 8. Milestones, estimates (raw metric) and stop triggers

| milestone | content | estimate (Lean lines) |
|---|---|---|
| **M0** | ADR 0034's build: D1–D10, D12, D13, S1–S10, S15–S20 into `Risch/Spec/`, **linter warnings cleaned** (about 59 in the draft), `Test/Spec*.lean` | 900–1,400 |
| **M1** | E1–E3 into `Risch/Spec/Tower/`: D11, towers as levels, the classes; S21, S22 (S13 moved, §12.4); the E2c controls; E8, E9; sanity tests, including the "Pess holds" cases (§7.6) | 800–1,500 |
| **M2** | the trees and `Refines` for the P11b bodies, **2.0–2.2× each body's existing spec** (table below; review L3); **`coreG` first** | 2,450–2,700 (stop above 2,700, cumulative) |
| **M3** | `p11bLevel : P11bLevel`: `ImplSound`/`ImplExact`/`ImplDecides` per implementation from the existing step lemmas; `step_qlog` from the site lemmas; `refines` composed from M2; the end-to-end path test. **Amendment B (draft v2, §13.7):** the value-level `step_decides` for `prde` (and `ld`'s `no`), `step_qlog_coeff`, `base`'s `prde`/`ld` answers, `refines` at `prde`/`ld` | 1,100–2,100; **with amendment B 1,750–3,500** (stop above 3,500, cumulative: trigger 10; **raised to 5,500 by the lead, 2026-11-16, for amendment C's scope; to 7,400 on 2026-11-17, composition actuals ~2× estimates; to 7,550 for refines' final stretch**) |
| **M4** | S23, S24, S26 (S25 is proved); S27 only if wanted | 900–1,800 |
| **M5** | the corpus refinement run (§6) | 200–400 |
| **total** | | **6,350–9,900** (ARCHITECTURE's S1 row: 5,000–10,000); **with amendment B 7,000–11,300** (§13.7) |

**M2 per body** (review L3). The existing spec is measured as the pilots measured it: the soundness
spec and its case lemmas, raw lines (`~/scratch/adr36/est/specsize.py`; it reproduces the pilots'
hand counts, 123 vs 125 for `stepLogW`, 90 vs 95 for `stepExpR`):

```
coreG           405  lo    810  hi    891  (3 decls)
expRounds        70  lo    140  hi    154  (2 decls)
primRounds       67  lo    134  hi    147  (2 decls)
paramPrimX0      76  lo    152  hi    167  (3 decls)
intLimFrom       69  lo    138  hi    152  (1 decls)
liFromParam     117  lo    234  hi    257  (1 decls)
rdeFromParam    146  lo    292  hi    321  (2 decls)
ippLoop3         60  lo    120  hi    132  (1 decls)
stepLogW        123  lo    246  hi    271  (3 decls)
stepExpR         90  lo    180  hi    198  (3 decls)
total          1223  lo   2446  hi   2691
```

- **Same lemma kinds for every body** (re-review L2, checked). The pilots counted the meaning of
  every answer kind the body returns:
  - for `stepLogW`/`stepExpR`: `_sound` plus the `no`/`undecided` case lemmas;
  - for the parametric bodies: the answer check plus the **spanning** lemmas (`_spans`, `_hvec`,
    the rounds' `_bwd`), which are their negative side, the counterpart of a `no`.

  `specsize.py` counts exactly these. Not counted: question lists (`_qs`), totality (`_isSome`,
  `_total`, `_ne_err`), equation lemmas, certificate checks.
- **One misattribution, corrected:** `coreG_ansCheck_prim` is "`paramPrimX0`'s answers pass
  `ansCheckX`" (`PrimLevel.lean`), so it now counts for `paramPrimX0`. `coreG`'s spec is
  `coreG_ansCheck`, `_spans`, `_hvec`: 405 lines. The total is unchanged.
- **`coreG` is built first** (the lead), which gives the projection early.

**Trigger 1, as decided by the lead (2026-11-16; re-review L2):**
- **per body:** up to **2.3×** its existing spec is accepted, with a stated cause; above 2.3×, stop;
- **cumulatively:** stop if M2's running total exceeds **2,700 lines**.

On either stop, the build reports the body's figures, the cause, and the remaining bodies'
projection at the observed ratio, and does not continue without the lead's decision.

**Stop triggers:**
1. an M2 body over 2.3× its existing spec, raw, or M2's running total over 2,700 lines (the lead's
   decision, above);
2. S23 false on any corpus entry (a verdict difference at M5);
3. **S26 failing on the corpus:** any `unknown` from the specification at M5 (review M4);
4. **H1's shape:** a P11b body asking a `pld` question not of ℚ-log shape (`step_qlog` unprovable),
   found at M3; **amendment B:** likewise a `prde`/`ld` coefficient that is not ℚ-log or that
   depends on an answer, asked from a question satisfying `QLogQ` (`step_qlog_coeff` unprovable;
   both fields assume `QLogQ (T.snoc s) q`, re-review H1);
5. **a timing or memory regression over 10%** (restored from ARCHITECTURE's S1 row; review M4):
   `risch`'s time or peak RSS on the corpus up more than 10% at any S1 merge (`risch` is unchanged,
   so this guards accidental coupling). The specification's own evaluation cost is reported
   at M5, not gated;
6. a provenance body needing a change to be refined (a signed-off definition);
7. any M0 proof failing when moved into the library;
8. **amendment B (the lead's H1 resolution; reduced to one case by the re-review's L1):** the
   value-level `step_decides` obligation for `prde` (or for `ld`'s `no`) unprovable at M3 because a
   tree's result depends on a non-canonical part of a checked answer (§13.7). Stop and report;
   option (c) only then, with the lead's sign-off;
9. **S1's total** (the lead, 2026-11-16, on amendment B draft v2): stop if S1's running total
   (M0–M5, raw Lean lines) exceeds **11,300**, its upper estimate (**raised to 13,000 by the lead,
   2026-11-17**, with trigger 10; reason under trigger 10). Report the projection: the
   milestones' figures so far and the remaining ones' estimate at the observed ratio;
10. **M3's total** (the lead, 2026-11-16, on the re-review's L3): stop if M3's running total
    exceeds **3,500** raw Lean lines, the top of its estimate with amendment B (§13.7). Report M3's
    figures by obligation and the remaining obligations' estimate at the observed ratio. Trigger 9
    (S1's total, 11,300) applies alongside it.
    **Raised to 5,500 by the lead (2026-11-16)**, M3's new upper estimate; reason: amendment C's
    added scope (§14.8, on branch `adr36-amendC`). Trigger 9 stays at 11,300. The lead's words:

    > Trigger 10: raised to 5,500 lines (M3's new upper estimate; reason: amendment C's added
    > scope), recorded in the ADR; trigger 9 stays at 11,300. Amendment C's review is starting;
    > continue M3's remaining independent work (obligations 1, 2, 5) meanwhile, but no rdeExp trees
    > before sign-off.

    **Raised to 7,400 by the lead (2026-11-17)**, with trigger 9 raised to 13,000, both still on
    running totals. **Reason:** M3's original composition work was underestimated; the actuals run
    at about 2× the estimates (amendment B's obligations 1,702 lines against 650–1,400; the other
    driver trees 609 against 250–500; one tree's C-5 150 lines; §12.12's projection for the rest of
    `p11bLevel` 1,350–2,550 against §12.5.1's 1,100–2,100 for the whole composition). M3 is not
    narrowed: without `p11bLevel`, S23–S26 would be statements about an interface with no instance.
    The lead's words:

    > Decision: don't narrow (S23–S26 would be vacuous without p11bLevel). (1) Merge M3's progress
    > so far through gate_merge.sh (sorry-free) as a milestone. (2) Raise trigger 10 to 7,400 and
    > trigger 9 to 13,000, both still on running totals; record the reason in the ADR (the original
    > composition work was underestimated; actuals ~2× estimates). (3) Record in ARCHITECTURE.md /
    > ADR 0034 §6.1 that later stages' estimates should apply this factor for composition proofs.
    > Then continue p11bLevel, stopping if a trigger fires again.

    **Raised to 7,550 by the lead (2026-11-17)** (running total; reason: the final stretch of
    `refines` and the end-to-end test, about 150 lines over §12.14's projection; §12.15).

(v1's trigger 3, "§4.2 unresolved at M4", is withdrawn: §4.2 is deferred to S5/S6.)

## 12. Review resolutions

### 12.1–12.2 The review of v1 (draft v2)

The review of v1: `notes/reviews/2026-11-16-adr36.md` (REPORT.md verbatim, with the provenance
check). The lead's instructions on it: §1.2.

| finding | resolution |
|---|---|
| **H1** S26/S23 false for an arbitrary `LevelImpl` | S23, S25 and S26 stated for **`P11bLevel`** (E5g): a `LevelImpl` whose trees ask only ℚ-log `pld` questions (`step_qlog`, the per-step K1-S) and refine the P11b bodies (`refines`, against `libKind`: `runUW`, the drivers' `li`, `rdeFromParam`, all with `combFam`). Soundness (S24) stays generic. S23's docstring states both proof routes, including the realization (`exists_realization`) for the semantic one. Failure-site row for a non-ℚ-log question; stop trigger 4 |
| **H2 (a)** S27 misses `ImplDecidesC` | added as hypotheses (`hdecB`, `hdecC`); S27 is optional |
| **H2 (b)** S27's route changes signed-off S8/S14 | recorded with amendment A, deferred to S5/S6 (§4.2) |
| **H2 (c)** S1 does not need it | **S25 proved from S26** (the review's one line); the amendment deferred to S5/S6; amendment A's status set to deferred |
| **H2 (d)** route (d) | **checked, proved** (E8): descent from v1's specs for `int` and `li`, and `rde` with a ℚ-log coefficient. ADR 0034 can stay unamended with a semantic `no` and a ℚ-log presentation of `rde` (§4.2, recommendation for S5/S6) |
| **M1** D11 non-vacuity | E2c, all proved: `real_base_nonempty` (`exists_realization` + S21), `real_x_not_const_nonvacuous`, `logMono` (S22's log case, with `lvl_gen` and `Lvl.transcendental_t`), `logx_mono_regular`, `log2x_mono_irregular` (by `MonoStep.not_regular`), `DiffHom.id` with `Real.map_id` |
| **M2** S1's definitions unmutated | the review's X1–X9 added to the spec, with X10–X12 for H1's fields: X6, X7, X9 caught (P11–P13); nine listed survivors as milestone debts (§7.8) |
| **M3** `li`/`int` "fails" cases; faithfulness overclaimed | `li_pess_fails`, `int_pess_fails` (proved); §5's row corrected: faithfulness for implemented classes deferred with H2 (§4.2), with route (d) supplying ⇐ |
| **M4** executable representation; M5's list | `integrateS1` → **`specAnswer`, `noncomputable`**, not an entry point; `risch` stays the run, S23 renamed `risch_verdict_eq_spec`; M5 (§6) measures agreement split by route, zero `unknown`, time and peak RSS, certificates re-checked, a perturbed-implementation control; stop triggers 2, 3, 5 |
| **L1** `LevelImpl` details | `base_pld_open` added; `ImplDecidesC` optional (H2); the QLog/refinement constraint is `P11bLevel` (H1) |
| **L2** the `S1Verdicts` guard | dropped (its inputs are algebraic, outside the domain); M5 replaces it (§6) |
| **L3** estimate | per-body: 2.0–2.2× each body's measured spec (§8); `coreG` dominates; how a repeat of trigger 1 is handled |
| **L4** failure-site rows | a status column (goal / proved); rows added for `spec` skipping the tower check (with `checkTower_ne_failed`), the verdict mapping, a non-ℚ-log `pld` question (H1), and "no realization exists" (item 10) |

**What changed in the statements** (for the targeted re-review):
- **Renames:** `integrateS1` → `specAnswer` (now `noncomputable`), and its four theorems likewise.
  S23 is now `risch_verdict_eq_spec`, with its sides swapped (`risch` first).
- **S23, S25 and S26 take `L : P11bLevel`.** S24 and S27 keep `LevelImpl`; S27 gains `hdecB` and
  `hdecC`.
- **S25's statement is unchanged apart from these.** It is now proved.
- **New definitions:** `QLogQ`, `ioutKind`, `libKind`, `P11bLevel`; `LevelImpl.base_pld_open`;
  E2c's helpers.
- **New lemmas (proved):** E2c, the two "fails" cases, and E8.

### 12.3 The targeted re-review of v2 (draft v3)

The re-review: `notes/reviews/2026-11-16-adr36v2.md` (REPORT.md verbatim, with the provenance check).
The lead's instructions on it: §1.3.

| finding | resolution |
|---|---|
| **M1** route (d) amends E3 | **E3 amended now:** the semantic no (`LA`'s `none`: `Ok := LPess`, `chk := false`) and `rde c hs g'` by ℚ-log data (`rdeCoeff`, `rdeCoeff_qlog`). **S28 `comp_okComplete` proved** (E9): ADR 0034's S8/S14 as signed off; amendment A not needed. The passed-through-no rules are recorded (§2.4, `LA`'s docstring) and `spec`'s continuation treats `some none` as negative. Controls: `semantic_no_not_ok`, the `#guard`s (semantic no rejected; `rdeCoeff`; a log term that matters); mutants M10, M11, P15 |
| **M2** `exp`/`general` untested | `expMono` (S22's exp case) with `expx_mono_regular` (`eˣ` over ℚ(x)) and `expx1_mono_irregular` (`e^{x+1}` after `eˣ`); Y1 caught (P16); `general`'s sign-off deferred to the stage that uses it (§2.1; Y2 listed) |
| **L1** | `step_qlog` over checked strategies |
| **L2** | the lead's decision (2.3× per body with a stated cause; 2,700 cumulative); `coreG` first; `specsize.py` checked for same kinds, one misattribution corrected (§8) |
| **L3** | S23 by route (i) |
| **L4** | S23/S25/S26's instance is an M3 deliverable (§2.5, `P11bLevel`'s docstring) |

**Definition changes from v2** (for the sign-off condition, §1.3):
1. **E3 (as instructed):**
   - `LQ.rde` takes `c hs g'`; `rdeCoeff` is new;
   - `LA`'s implemented answers are `Option`s;
   - `LOk`, `LChk` and `LPess` follow; `LPess` is reordered before `LOk`, which uses it.
2. **`expMono`** (as instructed).
3. **Forced by E3:**
   - `spec`'s continuation matches `some (some c)` / `some none` / `none`;
   - `libKind`'s `rde` case applies `rdeFromParam` to `rdeCoeff T c hs`.
4. **`P11bLevel.step_qlog` gains `Checked σ →`** (L1, as instructed).
5. **Docstrings only:** `MonoKind` (`general` deferred), S23, S25, S27, `P11bLevel`.

No other definition changed. New lemmas: `rdeCoeff_qlog`, `not_isLogDerivRadical_D_x0`, `expMono_regular`,
`expx_mono_regular`, `expx1_mono_irregular`, `semantic_no_not_ok`, E9.

### 12.4 The lead's decisions during the build (2026-11-16)

> S13: move it, with the general kind, to the first stage that needs extension over an abstract
> level (S3/S5); record the move in ADR 0036 and keep it out of the library until then. §12.3's
> three follow-on edits are covered by the E3 and L1 sign-offs. Continue M1, then the milestone
> gates.

- **S13 (`MonoStep.extends`) moves**, with `MonoKind.general`'s sign-off, to the first stage that
  needs extension of a realization over an abstract level (S3/S5).
  - **Why:** for an abstract level and an arbitrary realization, its proof needs a descent ("regular
    over `k` ⟹ no new constants over `C·k`") that the library has only for towers (`MO`), and its
    statement covers the deferred `general` kind.
  - **Nothing in S1 uses it:** S23–S28 work with `towerLev` and v1's `Realization` (S21).
  - **It stays in Appendix A as a goal.** It is not moved into the library (no `sorry` on `main`).
- **§12.3's three follow-on edits** (`rdeCoeff`, `spec`'s continuation and `libKind`'s `rde`
  case, and `step_qlog`'s `Checked σ`) are covered by the E3 and L1 sign-offs.
- **S22 (`exists_towerMono`) is proved at M1** by case split into `logMono` and `expMono` (standard
  axioms).
- **M1's "Pess holds" cases** (§7.6): `rde_pess_holds` (`y′ = 1/x`) and `li_pess_holds`
  (`1/x = b′ + c`) are proved through E8 (`Test/SpecTower.lean`). **`int`'s remains a stand-in:** the
  natural example, the Gaussian, needs a level-1 differential isomorphism between `MO C 1` and the
  Gaussian example's `MonomialExt (RatFunc C)` model, whose `Differential` instances differ. That
  is about 100 lines of instance work for a sanity test. It is due at M3, beside the end-to-end
  path test.

### 12.5 M2's log (2026-11-16)

> Continue with paramPrimX0's tree and the first end-to-end tests; M2 doesn't gate until each tree
> has an honest input and a near-honest negative control (items 12–13). The path lemma: record it
> as a known gap and prove it only if an M3 proof needs it (S26 means S1 cites nothing). At M2's
> end, re-estimate M2 and M3 together from the actuals, since some of the pilots' work moved to M3.

- **Design** (`Risch/Spec/Tower/Core.lean`). The trees are written generically over the bodies'
  own field and instance arguments, with each question as a primitive (`AskB`, `AskLi`, `AskLd`)
  and a hypothesis that it answers as the callback does (`AsksBelow`, `AsksLi`, `AsksLd`). A tree
  fixed at `Lvl n` could not be proved equal to its body (`coreG`'s instances at `Frac (Lvl n)`
  resolve differently). Each refinement lemma holds for **every** strategy, stronger than D7's
  checked, admissible ones. At a tower level the primitives ask the E3 questions (`askPrde`,
  `askLiT`, `askLdT`), and the callbacks are built from the strategy (`belowOf`, `liOf`, `ldOf`;
  `li`'s missing answer is read as `no`, passed-through-no rule 2).
- **The trees ask where the bodies call**, in the bodies' order: each tree keeps its body's gates
  before a question (`coreG`'s before the rounds; `paramPrimX0`'s `o1`, `oL`, `o2`).
- **Known gap: the path lemma** (that a tree's path is exactly the list of questions its body
  asks) is not proved. It is proved only if an M3 proof needs it: S26 says S1 cites nothing on a
  regular tower, so no `unknown` depends on where the cited questions come from (the lead,
  2026-11-16). The `#guard`s check the paths on the test inputs.
- **Tests** (`Test/SpecTowerCore.lean`, 13.5 s, 3.3 GB): every tree has an honest end-to-end input
  equal to the library run and a near-honest negative control (items 12–13):

| tree | honest input | negative control |
|---|---|---|
| `expRounds` (via `coreG .exp`) | `ℚ(x)(eˣ)`, LimitedIntegrate of `t`: two `prde` rounds | the round's `prde` with a shifted coefficient (differs); `prde` passed through (`none`) |
| `primRounds` (via `paramPrimX0`) | `ℚ(x)(log x)`, `f = 1/x`, `g = 1`: two `prde` rounds | the shifted-coefficient mutant (differs) |
| `coreG` | both of the above | both of the above |
| `paramPrimX0` | the same input: `ld (−1/x)`, `li`, then the rounds | the forged `ld` answer `yes x` next to the honest `yes (1/x)`: rejected by `LChk` and by the tree's own guard (`none`) |
| `intLimFrom` (`intLimProg`) | inside `paramPrimX0`'s honest run | — (one question; its value is the callback's) |

  A "skip `ld`" mutant is **not** used: with `deg a = 0`, `lcq = z′ + f·z = 0`, so the second `li`
  gives `m = 0` and `boundPrimX` keeps its default bound; the `ld` answer cannot change the result
  there, so the control would be vacuous (item 12). A correct, non-canonical `ld` answer
  (`yes (2/x)`) is accepted and leaves the result unchanged (§13.7, obligation 1's invariance).
- **Running figures** (raw lines, `Core.lean`): 370 for `coreG`, `expRounds`, `primRounds`,
  `paramPrimX0` and `intLimFrom`, against their specs' 405 + 70 + 67 + 76 + 69 = 687 (0.54×; trigger
  1's per-body cap is 2.3×, M2's cumulative cap 2,700). The pilots' ratios (2.0–2.2×) included
  soundness in the model, which here belongs to M3 (`ImplSound` per implementation); M2 and M3 are
  re-estimated together at M2's end, from the actuals.

#### 12.5.1 M2's end: actuals, and M2 and M3 re-estimated together (2026-11-16)

> Continue with the remaining M2 bodies (liFromParam, rdeFromParam, ippLoop3, stepLogW, stepExpR),
> each with a generic tree, refinement for every strategy, an honest input and a near-honest
> control. At M2's end: re-estimate M2 and M3 together from the actuals, then the milestone gate.

**The remaining trees** (`Risch/Spec/Tower/Steps.lean`): `liFromParamProg` and `rdeFromParamProg`
bind the same level's parametric tree (their bodies post-process `param`); `ippLoop3Prog` asks `li`
(generic, as the rounds); `stepLogWProg` asks `li` (through IPP) and `int`; `stepExpRProg` asks
`rde` presented by ℚ-log data `rde (i·b₀) [] (a i)` and `int`. Each has refinement for every
strategy; at a tower level `stepExpRProg_refines` needs `Db₀ ≠ 0` (true on every regular exp step)
to read the body's coefficient `i·Db₀` as the presentation `D(i·b₀)`. A missing `int`/`rde` answer is
read as `no` (passed-through-no rule 2).

**Tests** (`Test/SpecTowerSteps.lean`, 37.6 s, 3.3 GB):

| tree | honest input (= the library run; the body's questions in order) | near-honest negative control |
|---|---|---|
| `stepExpR` | `ℚ(x)(eˣ)`, `∫ x·eˣ`: `rde`, `int`; `t + x·t²`: `rde`, `rde`, `int` | the RDE `y′ + y = x` answered `y = x` (honest `x − 1`): `LChk` rejects, the integral changes; the RDE asked at `i + 1` (mutant) differs |
| `stepLogW`, `ippLoop3` | `ℚ(x)(eˣ)(log x)`: `∫ log x` (`li`, `int`; `int`), `∫ eˣ·log x` (`no`) | IPP's `li` (`1 = Db + c/x`) answered `b = 2x` (honest `x`): `LChk` rejects, `ippCheckX` makes it an internal error |
| `liFromParam` | `ℚ(x)(eˣ)`, `x·eˣ = Dv + c/x` through the exp core (`prde` only) | the core's `prde` asked with a shifted coefficient differs |
| `rdeFromParam` | `ℚ(x)(log x)`, `y′ − y/x = 1` (`y = x·log x`) through `paramPrimX0` (`ld`, `li`, …) | `ld (1/x)` answered `yes x²` (honest `yes x`): `LChk` rejects, the driver fails (`err`) |

A test fix found on the way: `Test/SpecTowerCore`'s exp input used `LvlK.x 1` (that is `x` lifted)
for `t`; it now uses `LvlK.t 0`, which asks two `prde` rounds (the guard and §12.5's row updated).

**M2's actuals** (raw lines): library 673 (`Core.lean` 370, `Steps.lean` 303) against the ten
bodies' specs, 1,223 (**0.55×**); with the tests (283), **956**. Trigger 1 (2.3× per body, 2,700
cumulative) was never near. **Cause:** the trees are transliterations of the bodies over question
primitives, so refinement is nearly definitional (a split-and-rewrite loop per body); the pilots'
2.0–2.2× included soundness in the model, which here is M3's `ImplSound`, obtained from the bodies'
existing soundness lemmas through `Refines` (S15 `refines_sound`).

**Found for M3: trees outside M2's list.** The implementations answer every class at every level,
so they also need trees for driver bodies that are not provenance bodies: `paramPrimX` (`viaWeak`),
`paramExpX0`/`paramExpX` with `sdStage`/`bdStage` (which ask `pld` leaves), `logDeriv3` (the `ld`
implementation), and question-free trees for `limitedIntegrateX` and `runX` on log towers (about 120
lines of body code in all). **And one design risk:** on towers with a log level below an exp level
(`isLogBelowExpB`) the library's `int` is `runUcoreWith` (P11a's run, `stepExpUWith` with
`rdeXWith orc`), which queries `combFam` for `pld` leaves deep inside its run. A tree for it means
either transliterating that run, or answering those towers' `int` with `stepExpR`'s tree and
proving the outcome kinds agree (`refines` compares kinds). This is decided at M3's start, before
building it.

**M2 and M3 together, re-estimated:**

| item | lines |
|---|---|
| M2 (actual, with tests) | 956 |
| M3: implementations per class (IOut wrappers; `ImplSound`/`ImplExact`/`ImplDecides` from the bodies' specs through `Refines`); `step_qlog`; `refines` composed; the end-to-end path test (the original M3 scope) | 1,100–2,100 |
| M3: amendment B's obligations 1–5 (§13.7) | 650–1,400 |
| M3: trees for the other driver bodies (above), at M2's observed ratio | 250–500 |
| M3: `runUcoreWith`'s `pld` leaves (transliteration, or `stepExpR` with an outcome-kind agreement) | 200–800 |
| **M3** | **2,200–4,800** |
| **M2 + M3** | **3,156–5,756** (was 4,200–6,200) |

M3's upper end exceeds trigger 10 (3,500): the trigger stops on the running total, so the M3 build
reports at 3,500 if reached. **S1's projection** (trigger 9): M0 1,072 + M1 834 + amendment B 451 +
M2 956 = **3,313 so far**; with M3 2,200–4,800, M4 900–1,800 and M5 200–400, **6,613–10,313**, under
11,300.

### 12.6 M3's start: `runUcoreWith` (2026-11-16)

> M3 design: transliterate runUcoreWith into a tree (mirroring the library run, so refinement stays
> near-definitional, as in M2); stop and report if that transliteration alone exceeds 800 lines, and
> we'll weigh the stepExpR alternative then. After the M2 gate passes, start M3 under triggers 8–10.

**Stopped before building: the transliteration needs questions that E3 does not have.**
`runUcoreWith`'s exp step is `stepExpUWith`, which has `stepExpR`'s shape with
`rde := rdeXWith orc T'`, so M2's `stepExpRProg` covers it. But `rdeXWith` is P11a's own RDE driver
(`rdeDWith`: `rdeExp`, `derivExp`, `rdeLog`, `derivLog`), a recursion separate from the `drvs`
drivers that M2's trees follow. One level down it calls:
- `rdeBelow β γ` with an **arbitrary** coefficient `β` (`cancelExpZeroX`, `intExpX`,
  `cancelPrimStageX`), whereas E3's `rde` is presented by ℚ-log data (v3);
- `derivBelow γ`, the **in-field derivative** (`Ans3`: `γ = Dv`?), for which E3 has no class;
- `elem`, the `pld` oracle (E3's leaf: fine).

A level-by-level tree therefore needs two more classes one level down, a definition change (E3).
Its size, measured: the callback-taking bodies are about 250 lines of code (`rdeExp` 58, `rdeLog` 71
with `spdeLoop`/`term`, `derivExp` 17, `derivLog` 8, `cancelExpZeroX` 15, `intExpX` 14,
`cancelPrimStageX` 14, `cancelPrimLoopX` 17, `runUcoreWith` 6; `stepExpUWith` reuses `stepExpRProg`).
At M2's ratio the trees are about 400–650 lines, plus the two classes about 150–250: under the
lead's 800-line cap, but only with a signed-off E3 extension.

### 12.7 M3's independent work (2026-11-16, alongside amendment C's draft)

The lead's instruction (§14.1): "Meanwhile, start M3's independent work: the trees for paramPrimX,
paramExpX0 and logDeriv3, and amendment B's obligations." On `s1-build`, pushed:

| commit | file | content | lines |
|---|---|---|---|
| `8457c9c2` | `Risch/Spec/Tower/Drivers.lean` | trees with refinement for every strategy and tower-level `_refines`: `viaWeak`, `paramPrimX`, `sdStage`, `bdStage`, `paramExpX0`, `paramExpX`, `logDeriv3`'s log and exp steps. The exp-level bodies call the oracle directly, so each has a form taking the oracle at `T'` as a callback (`sdStageE`, `bdStageE`, `paramExpX0E`, `paramExpXE`, `ldLogStep`, `ldExpStep`), **equal to the body by `rfl`**; the trees ask `pld` one level down (`askPldT`). No library definition changed | 444 |
| `83cd5e5b` | `Risch/Spec/Tower/Obligations.lean` | amendment B's **obligation 4** (`prdeLib_base`, `ldLib_base`, `_checked`) and **obligation 3 per tree** (`paramPrimXProg_qlog_coeff`, `paramExpXProg_qlog_coeff`, `ldLogProg_qlog_coeff`, `ldExpProg_qlog_coeff`, under every strategy, from path forms of `drvs_qlog`'s site lemmas: `PathGood`, `Asks*Good`, the `_good` chain), stated with `CoeffGood` (`QLogQ`'s non-`pld` cases; `QLogQ` enters the library with E5g) | 509 |
| `65828099`, `5779c4f9` | `Test/SpecTowerDrivers.lean` | honest inputs equal to the library with the body's question order (`paramPrimX` with and without a weak normalizer: `[prde1, prde3, prde5]`, `[ld, li, prde1, prde3]`; `paramExpX` at `f = 1/2`: `[pld, pld, prde2, prde3]`; `logDeriv3`'s steps), forged answers rejected that change the result, shifted-question mutants, a non-canonical `ld` `yes` accepted, obligation 3's spy (36.2 s, 3.28 GB) | 165 |

Axioms: standard for all 75 new declarations; no `sorry`. **M3 so far 1,118 lines** (953 library,
165 tests); **S1 so far 4,431.** No trigger fired. Not yet: obligation 1 (value-level invariance),
obligation 3's assembly into `step_qlog_coeff` (needs `p11bLevel`), obligations 2 and 5, `step_qlog`
for the `pld` leaves.

### 12.8 M3: amendment B's obligations 1, 2 and 5, per tree (2026-11-16)

The lead (2026-11-16): "continue M3's remaining independent work (obligations 1, 2, 5) meanwhile,
but no rdeExp trees before sign-off." (§12.7, M3's first independent work, is on branch
`adr36-amendC` with amendment C's draft.) Commit `9dad3fdc`, `Risch/Spec/Tower/Invariance.lean`
(1,193 lines, library; no new tests: the statements quantify over every input, and the existing
tests' forged-answer controls (`Test/SpecTower{Core,Drivers}.lean`) show the `Checked` hypothesis is
needed). Standard axioms (69 declarations: 56 `[propext, Classical.choice, Quot.sound]`, 2
`[propext, Quot.sound]`, 9 `[propext]`, 2 none); no `sorry`; `lake build` of the module passes.

Stated per tree, since `p11bLevel`/`implComp` do not exist yet. `libStrat T'` is the library's
checked answers as a strategy (`li` by `drvs`'s LimitedIntegrate uncited, `ld`/`prde` by
`ldLib`/`prdeLib`, the leaf by `combFam`).

| obligation | statements | extra hypotheses |
|---|---|---|
| **1** (value-level `step_decides` for `prde`) | `paramPrimXProg_inv`, `paramExpXProg_inv`: under every checked σ decisive on the tree, its value is its value under `libStrat`; `paramPrimXProg_decides`, `paramExpXProg_decides`: so its uncited answer is exactly `prdeLib`'s | regularity of the step `T'.snoc s` |
| **2** (`ld`'s `no`) | `ldLogProg_no` (any checked σ), `ldExpProg_no` (checked and decisive): a `no` cites nothing and is `ldLib`'s | none |
| **5** (`refines` at `prde`/`ld`, per tree) | `paramPrimXProg_lib` (with `prdeLib_log`), `paramExpXProg_lib`, `ldLogProg_lib`, `ldExpProg_lib`: under `libStrat` each tree's uncited answer is the library's | `paramPrimXProg_lib`: regularity of `T'` |

**Trigger 8 does not fire for these trees.** The bodies read each checked answer only through its
canonical part, as the re-review predicted: `li`'s `c` (unique at a regular log step:
`li_c_unique`, `li_rel`; `intLimFrom`'s `z` is ignored by `boundPrimX`, `boundPrimX_kind`), `ld`'s
`z` up to a constant factor (`ld_scale_inv`: the guard `r₁ = z′/z` and `−lcq/(z·lc a)` are invariant;
`ld_rel`), the leaf's `s` (unique at a regular exp step, `expLogDeriv_m_unique`; `pld_rel`, with
`pld_undecided_unanswerable` excluding a checked answer where `combFam` is undecided), and `prde`'s
whole answer (D12, `belowOf_extendL`). Method: a decisive σ agrees on its path with `extendL σ` (σ's
answers, the library's elsewhere; `eval_extendL`); its callbacks are related pointwise to
`libStrat`'s; the bodies are congruent under the relations (`paramPrimX0_congr` through `ppTail`,
`paramPrimX_congr`, `sdStageE_congr`, `bdStageE_congr`, `paramExpXE_congr`).
**Obligation 5's mechanism:** the bodies pass every callback citation into their result
(`expRounds_cut`, `primRounds_cut`, `coreG_cut` through `coreGT`/`coreGPost`, `paramPrimX0_cut`,
`viaWeak_cut`, `paramExpXE_cut`), so dropping cited callback answers (`cutO`, as the strategy-built
callbacks see the library) drops exactly the cited results; `logDeriv3`'s `yes` cites nothing
(`logDeriv3_yes_nil`).

**Not done, and why:**
- the composition into `P11bLevel.step_decides`/`refines` through `implComp` (needs `p11bLevel`);
- where `prdeLib` is `none` (a non-ℚ-log coefficient, where the library cites), the `_decides`
  statements say only that the tree's uncited answer is `none`: under a checked decisive σ the tree
  then fails or (at an exp level) cites. Whether that is `step_decides`' `.no` or a pass-through is
  fixed by the implementation's `IOut` wrapper, built with `p11bLevel`;
- trees other than `paramPrimX`/`paramExpX` (`liFromParam`, `rdeFromParam` and the `int` steps use
  these through `prde`; their own invariance follows the same pattern at composition).

**Lines:** M3 so far 1,118 + 1,193 = **2,311** (trigger 10: 5,500); S1 so far 4,431 + 1,193 =
**5,624** (trigger 9: 11,300).

### 12.9 M3: amendment C applied (2026-11-17)

The lead (2026-11-17): "Record amendment C as signed off by the lead on v2 (plus L1's factoring),
merge it (docs-only, under the lock), apply the step_decides change to s1-build, and build the
rdeExp trees and M3 under triggers 8–10." Amendment C was merged to `main` docs-only (`72bd4721`,
under the gate lock; `docs_only.sh` printed `docs-only`), and `main` merged into `s1-build`
(`4e3f45f8`; conflicts only in `Risch.lean`'s imports and in §12.7/§12.8, both sides kept).

**Applied on `s1-build`** (Appendix D.1 verbatim, split as amendment B's draft was):

| commit | content |
|---|---|
| `5effc5e2` | `Classes.lean`/`Descent.lean`: E3's `rdeE`/`dv` (C0–C7, `rdeELib_ne_none_logTower`), meanings and checkers, `chk_sound`, C-1's lemmas, S28 extended, `rdeE_no_models`/`dv_no_models` from `LOk`; the test helpers `nm` extended to the new constructors (no expectation changed) |
| `c88f986d` | `Test/SpecTowerC.lean` (Appendix D.2) |
| `a0f69a44` | **`Interface.lean`: E4–E5g**, built here for the first time: `QLogQ`, **`StepDecidesQ` and `LevelImpl` with `step_decides` assuming `QLogQ (T.snoc s) q` for every class** (amending amendment B's), `implComp`, `spec`, the library oracle, `libKind`, `P11bLevel`; `Test/SpecTowerB`'s `libKind` guards restored. (`c88f986d` imports this module and was meant to follow it: a `git add` slip, fixed forward, not rewritten) |

No proof on `s1-build` used `step_decides` (the re-check checked this), so nothing built changed.
Every module under `Risch/Spec/Tower/` builds; standard axioms (22 declarations checked); no `sorry`.
Tests (`lake env lean`, not timing measurements): `SpecTower` 2.3 s, `SpecTowerB` 10.6 s,
`SpecTowerC` 9.9 s, `SpecTowerCore` 14.4 s, `SpecTowerSteps` 37.9 s, `SpecTowerDrivers` 36.0 s; peak
RSS 3.28–3.31 GB each.

**Lines:** 779 added (library 529, tests 250). **M3 so far 2,311 + 779 = 3,090** (trigger 10:
5,500); **S1 so far 5,624 + 779 = 6,403** (trigger 9: 11,300). The triggers stay as they are (the
lead, 2026-11-17).

### 12.10 M3: P11a's exp-level RDE trees (2026-11-17)

`Risch/Spec/Tower/RdeExp.lean` (`1130bdad`, 500 lines) and `Test/SpecTowerRdeExp.lean`
(`8bb89505`, 115 lines). Each tree is the body verbatim, asking where it calls its callbacks, with a
refinement lemma for every strategy (ADR 0034 D7):

| body (lines) | tree, refinement |
|---|---|
| `cancelExpLoopX` (17), `cancelExpStageX` (19), `intExpX` (13), `cancelExpZeroX` (14), `spdeLoop` (17) | `…Prog`, `…Prog_eval`, generic in the field (`seqProg` runs a coefficient list in order) |
| `rdeExp` (57) | `rdeExpProg` asks `pld`, `rdeE`, `dv` one level down; `rdeExpProg_eval`, `rdeExpProg_refines` |
| `derivExp` (16) | `derivExpProg` asks `rdeE` at each exponent, then `dv`; `derivExpProg_eval`, `_refines` |
| `stepExpUWith` (27) | `stepExpUWith_eq` (`= stepExpR` with `rdeXWith orc T'`, `rfl`); its tree is `stepExpRProg` asking `rdeE (i·Db₀)` (`askRdeET`); `stepExpUProg_refines` |

Trees with refinement: 365 lines against 180 body lines (2.0×). Tower primitives and leaves: 135.
**A passed-through `rdeE`/`dv`** reads as `undecided []` (`rdeERet`, `dvRet`): it claims nothing
(`Pess := False`; a test shows the tree is then `undecided`, not `no`). **The question-free leaves**
(`rdeELeaf`, `dvLeaf`) return the library's answer: checked (`rdeELeaf_checked`, `dvLeaf_checked`),
never `.open_` at a regular log tower (every `β`) or, for `dv`, on a regular P11a tower
(`rdeELeaf_ne_open`, `dvLeaf_ne_open`: C-4), `.open_` off P11a's class (`leaf_off`). Standard axioms
(17 declarations; `seqProg_eval` none); no `sorry`; the module builds (8.1 s).

**Tests** (4.9 s, 3.26 GB; not a timing measurement): at `ℚ(x)(eˣ)` under the library's answers,
`rdeExp` (`y′ + y = x·eˣ` asks `pld`, then `rdeE 2 x`; `Ei`'s `no`; `b = 0` asks `rdeE` only),
`derivExp` (`(eˣ)′`, `eˣ/x` no, `x·eˣ` asks `rdeE` then `dv`) and the run's exp step (`∫ x·eˣ` asks
`rdeE` then `int`; `∫ eˣ/x` no) equal P11a's library runs (`rdeXWith`, `derivXWith`, `runUWith`
with `combFam`). Negative controls: a forged lower solution and a forged `no` are rejected by
`LChk` and change the tree's answer; a mutant asking exponent `i + 1` differs. Two deliberately false
`#guard`s fail in a probe copy.

**Trigger 8 did not fire:** refinement is per strategy, so no verdict was compared across checked
answers here; that is C-1's composition (amendment C made it the library-answer lemma). Triggers 9
and 10 did not fire.

**Lines:** 616 (library 501 with the import, tests 115). **M3 so far 3,706** (trigger 10: 5,500);
**S1 so far 7,019** (trigger 9: 11,300).

**Not done (M3's remainder):** `p11bLevel` (the implementations per class with their `IOut`
wrappers, including `rdeE`/`dv` at an exp step from these trees and at log levels/level 0 from the
leaves); C-1's composition (`step_decides` for `rdeE`/`dv` from the trees' soundness and
`rdeELib_eq_no_of_ok`); C-2 (`refines` against `libKind`); C-3 (`step_qlog`/`step_qlog_coeff` path
forms for these trees); C-5 (`ImplSound`/`ImplExact` for `int` at a P11a exp step); amendment B's
obligations composed through `implComp`; the original M3 scope and the end-to-end path test.

### 12.11 M3: amendment C's obligations C-1, C-3, C-5 per tree (2026-11-17)

`Risch/Spec/Tower/RdeExpObl.lean` (650 lines, library), stated per tree as §12.8 did for amendment
B (`p11bLevel`/`implComp` do not exist yet). Commits `7e39791e` (C-1), `de11d731` (C-3), `fa5e37a9`
(C-5). Standard axioms for all 33 declarations (`seqProg_good`: `[propext]`; the rest
`[propext, Classical.choice, Quot.sound]`); no `sorry`; the module builds; the import check passes.
No new tests: the statements quantify over every input and strategy.

| obligation | statements | hypotheses |
|---|---|---|
| **C-1** (`step_decides`' content) | `rdeExpProg_decides`: under a checked σ decisive on `rdeExp`'s tree, at a ℚ-log `f`, the tree answers `sol y` with `y` a solution, or `no` with `rdeELib`'s `no` (so accepted, `rdeE_dv_no_chk_iff_ok`); never `err`, never `undecided`. `derivExpProg_decides`: the same for `derivExp` with `dvLib`. `rdeExpProg_spec`: the tree is `rdeExp` with callbacks meeting `RdeSpec` | regular P11a exp step `T'.snoc (.exp b0)` (`T'.IsLogBelowExp`, `IsRegularTower`) |
| **C-3** (`step_qlog`/`step_qlog_coeff`'s shape) | `rdeExpProg_qlogq`, `derivExpProg_qlogq`: under EVERY strategy, every question on the path is `QLogQ` one level down (leaves at `Db₀` with ℚ-log `α`; `rdeE` at `i·η₀`, `β + k·η₀`; `dv`); generic stage path lemmas `cancelExpLoopXProg_good`, `cancelExpStageXProg_good`, `intExpXProg_good`, `cancelExpZeroXProg_good`, `spdeLoopProg_good`, `seqProg_good` | as C-1, and ℚ-log `f` for `rdeExp` |
| **C-5** (`ImplSound`/`ImplExact`'s content for `int`) | `stepExpUProg_sound`: under every CORRECT σ (so every checked one) admissible on the path of `stepExpUWith`'s tree, its `no` means no elementary integral in any model and its `undecided` cites questions with that meaning (`P11b.stepExpR_sound`), the RDE's every-model `no` coming from `rdeE_no_models` at `i·Db₀` | as C-1 |

**Method.** C-1: σ agrees on its path with `fillS σ` (σ's answers; off the path a TRUE `rdeE`/`dv`
answer and `combFam`'s leaf answer; `eval_fillS`), whose callbacks meet P11a's callback specs
(`rdeSpec_fillS`, `derivSpec_fillS`, `oracleCorrectAt_fillS`), so `rdeExp_spec`/`derivExp_spec`
apply; a cited question would be ℚ-log (`rdeExp_qlog_full`) and left undecided by `combFam`
(`fillS`'s leaves are undecided only where `combFam`'s are; `orcAt` makes P11a's family-indexed
`rdeExp_Q` applicable), which `not_cited_of_qlog` excludes; then `rdeELib_eq_no_of_ok`. C-3 is the
path form of `rdeExp_qlog_full`, stage by stage, with the SPDE invariant (`RatQ`/`PolQ`). C-5:
`fillI` (σ's answers; off the path true `rdeE`/`dv` answers and an `int` certificate where one
exists) agrees with an ADMISSIBLE σ on its path, since σ passes only pessimistic questions and
`rdeE`/`dv` have `Pess := False` (`eval_fillI`); `stepExpR_congr` (the body calls its RDE only at
`i·Db₀`) restricts the callback to ℚ-log coefficients for `stepExpR_sound`.

**The passed-through reading (`undecided []`, `RdeExp.lean`) is kept, and why.** The lead suggested
reading a passed-through `rdeE`/`dv` question as citing it; as the coordinator checked, that does
not typecheck (`RdeOutX`'s and `Ans3`'s lists hold `PLDQ`s, not `LQ` questions), and the specs' cited
lists must also satisfy `(∀ q ∈ qs, ¬ q.Good) → no solution`. No reading is needed for the
obligations: `StepDecidesQ` assumes σ decisive on the tree, and `ImplSound`/`ImplExact`/`Refines`
assume σ admissible on the path, which for `rdeE`/`dv` (`Pess := False`) means answered. So on every
path these statements consider, no `rdeE`/`dv` question is passed through, and the proofs replace σ
off its path by true answers (`fillS`, `fillI`). `undecided []` claims nothing (`Pess := False`)
and only arises for strategies no obligation quantifies over. Reading the pass-through as the
library's own answer (`rdeXWith combFam`, which cites its undecided leaves) would also meet the
specs, but it is not needed, so `RdeExp.lean` is unchanged.

**Triggers.** 8: no (no verdict compares different checked answers: C-1's `no` is shown TRUE, hence
the library's, for every checked decisive σ). 9, 10: no. Each obligation under 600 lines (C-1 300,
C-3 200, C-5 150).

**Lines:** 651 added (`RdeExpObl.lean` 650, `Risch.lean` 1). **M3 so far 3,706 + 651 = 4,357**
(trigger 10: 5,500); **S1 so far 7,019 + 651 = 7,670** (trigger 9: 11,300).

**Not done:** C-2 (`refines` against `libKind` at `rdeE`/`dv`, through `implComp`); `p11bLevel`
itself (the implementations per class with their `IOut` wrappers, `rdeE`/`dv` mapping `sol`/`no`
to `.ans` and `undecided`/`err` to `.open_`, never `.no`, as `Pess := False` requires), and the
composition of these per-tree statements into its fields; C-1 for the cancellation stages asked
directly (they are only reached through `rdeExp`); amendment B's obligations composed through
`implComp`; the original M3 scope (implementations for `li`, `rde`, `int` at log steps and level 0,
`refines` composed, the end-to-end path test).

### 12.12 M3: `p11bLevel`'s implementations and first fields; trigger 10 projected (2026-11-17)

`Risch/Spec/Tower/P11bLevel.lean` (418 lines; commits `79b25cd1`, `c42bb019`, `2e5b8468`, pushed).
Standard axioms (12 declarations checked); no `sorry`; the module builds.

**Built:**
- **The implementations** (`79b25cd1`): `IOut` wrappers per class (`intOut`, `liOut`, `rdeOut`,
  `prdeOut`, `ldOut`, `rdeEOut`, `dvOut`). `prde`/`ld`/`rdeE`/`dv` have `Pess := False`, so they
  never return `.no`: `ld`'s, `rdeE`'s and `dv`'s `no` is the answer `some .no`. `int`'s, `li`'s and
  `rde`'s uncited `no` is `.no`. Anything cited, failed or not implemented is `.open_`. `libOut T q`
  is the library's answer, asking nothing. `paramT` is `drvs`'s `param` tree at a step
  (`paramPrimXProg`/`paramExpXProg`). `stepImpl T s q` follows `runUW`/`drvs`/`logDeriv3`/P11a:
  - `int`: `runX` on log towers (question-free), `stepLogWProg` otherwise at a log step;
    `stepExpRProg` with `rdeE` on P11a towers, with `rde` otherwise;
  - `li`: question-free on log towers, `liFromParam` over `paramT` at other log steps, over
    `paramExpLI`'s `coreGProg` at exp steps;
  - `rde`: `rdeFromParam` over `paramT`; `prde`: `paramT`; `ld`: `ldLogProg`/`ldExpProg`;
  - `rdeE`/`dv`: the leaves at log steps (P11a's only when `T` is a log tower), `rdeExpProg`/
    `derivExpProg` at P11a exp steps, `.open_` off P11a's class; `pld`: `.open_`.
  `baseImpl` is `libOut Tower.base`. Fields `pld_open`, `base_pld_open` proved.
- **Level 0's fields** (`c42bb019`): `baseImpl_exact`, `baseImpl_sound`, `baseImpl_decides`, from
  `libOut_no` (the library's `no` is true in every model, on any regular tower), `libOut_checked`
  (its answers pass `LChk`, on any regular tower) and `libOut_base_ne_open` (level 0 answers every
  implemented question: `PLDQ Tower.base` is empty, obligations 4 and C7).
- **Amendment C's classes at a step** (`2e5b8468`): `stepImpl_rdeE_dv_ne_no` (exactness vacuous),
  `stepImpl_rdeE_decides`, `stepImpl_dv_decides` (`StepDecidesQ`, from C-1 and C-4),
  `stepImpl_rdeE_dv_qlogq` (`step_qlog`/`step_qlog_coeff`'s shape, every strategy, from C-3).

**Lines:** 419 added (library). **M3 so far 4,357 + 419 = 4,776** (trigger 10: 5,500); **S1 so far
7,670 + 419 = 8,089** (trigger 9: 11,300). No trigger fired on the running totals.

**Stopped on trigger 10's projection** (the lead's instruction: stop at a commit boundary before the
running total would exceed 5,500, and report the projection). What remains, estimated from the
pieces built so far (§12.8 to §12.11's ratios):

| remaining | lines |
|---|---|
| `step_exact`/`step_sound` for `int` (three trees; `stepExpUProg_sound` covers P11a exp steps), `li` (two), `rde` (two): `fillI` extended to `li`/`rde`/`prde`/`ld` with true answers, the callbacks' every-model specs (`LiSpec`, `BelowSpec`, `LdSpec`), and the trees' soundness through the bodies' specs | 400–700 |
| `step_decides` for `int`/`li`/`rde` (`QLogQ` is `True` for them) and `prde`/`ld` (from `Invariance.lean`'s `_decides`): invariance of the `int`/`li`/`rde` trees under checked decisive strategies (the IPP check, `stepExpR`'s RDE answers), as §12.8 did for `prde` | 300–600 |
| `step_qlog`/`step_qlog_coeff` for `int`/`li`/`rde`/`prde`/`ld`: path-good lemmas for `stepLogWProg`, `stepExpRProg`, `liFromParamProg`, `rdeFromParamProg`, `coreGProg` at exp; obligation 3 restated for `QLogQ` (its `CoeffGood` is `True` at `rdeE`/`dv`); the `pld` leaves' ℚ-log `α` under checked strategies (§12.7: not yet) | 250–450 |
| `refines` through `implComp` and `eval_flatten`, by induction on the tower: per-class `_lib` statements for the `int`/`li`/`rde` trees (obligation 5 covers `prde`/`ld`), and `runUW = runUcoreWith` on P11a towers | 300–600 |
| assembling `p11bLevel`, and the end-to-end path test through `specAnswer`'s test-local copy | 100–200 |
| **M3 remaining** | **1,350–2,550** |

**M3 projected: 4,776 + 1,350–2,550 = 6,126–7,326**, so above trigger 10 (5,500) over the whole
range; **S1 projected: 8,089 + 1,350–2,550 + M4 900–1,800 + M5 200–400 = 10,539–12,839**, reaching
trigger 9 (11,300) from the middle. The rise over §14.8's 4,761–6,461 is the original M3 scope's
composition (estimated 1,100–2,100 in §12.5.1), which no piece so far has reduced: each class's
fields need the fill-and-spec argument per tree (as C-5 did for one tree in 150 lines).

### 12.13 The lead's decision at trigger 10's projection (2026-11-17)

§12.12 stopped on trigger 10's projection (M3 4,776 so far, 6,126–7,326 projected). The lead:

> Decision: don't narrow (S23–S26 would be vacuous without p11bLevel). (1) Merge M3's progress
> so far through gate_merge.sh (sorry-free) as a milestone. (2) Raise trigger 10 to 7,400 and
> trigger 9 to 13,000, both still on running totals; record the reason in the ADR (the original
> composition work was underestimated; actuals ~2× estimates). (3) Record in ARCHITECTURE.md /
> ADR 0034 §6.1 that later stages' estimates should apply this factor for composition proofs.
> Then continue p11bLevel, stopping if a trigger fires again.

So: **trigger 10 = 7,400, trigger 9 = 13,000** (running totals; recorded under §8's triggers with the
reason); M3's progress so far merged to `main` as a milestone through `gate_merge.sh`; the factor
recorded for later stages in ADR 0034 §6.1 (and ARCHITECTURE.md's milestone table, on the spike
branch); `p11bLevel` continues.

### 12.14 M3: `p11bLevel`'s fields (2026-11-17)

After the lead's decision (§12.13; trigger 10 = 7,400, trigger 9 = 13,000), `p11bLevel` continued in
`Risch/Spec/Tower/P11bFields.lean` (2,211 lines) with a small change to `P11bLevel.lean` (M3's own
code: `paramT`'s log tree and `li`'s exp tree now ask with the level below's cited questions and lift
them, `liftAns`, exactly `drvs`'s shape, so P11b's specs and Invariance's per-tree lemmas apply).
Commits `47c69b01`, `18ea8694`, `3302145a`, `c35bdff6`, `e08da0ed`, `1c17a8a9`, `c39564e4`; no
`sorry`; every declaration checked depends on `[propext, Classical.choice, Quot.sound]` or a subset.

**Proved (every class, every step type):**

| field | statements | method |
|---|---|---|
| `step_exact`, `step_sound` | `stepImpl_exact`, `stepImpl_sound` (`stepImpl_int/li/rde_exact`) | `fillG`: σ's answers on `CoeffGood` questions, a true answer where σ passes a non-pessimistic one; its callbacks meet `LiSpec`/`LdSpec`/`BelowSpec`/`OracleCorrectAll` (via `orcAt`); `stepLogW_sound`, `stepExpR_sound` (RDE restricted to `i·Db₀`), `stepExpUProg_sound`, `liFromParam_spec`, `rdeFromParam_spec`, `paramPrimX_spec'`, `paramExpX_spec`, `paramExpLI_spec` |
| `step_decides` | `stepImpl_decides` (`StepDecidesQ`, every class) | `prde`: obligation 1 (`paramT_decides`); `rde`, `li` (log): the library's uncited answer; `li` (exp): totality through `fillD` (total callbacks) and `paramExpLI_isSome`, no citation (`coreG_qs`), the solution through `fillG` in a universe-`u` model; `ld`: `ldLogStep/ldExpStep_ne_none`, the explicit `yes` check, obligation 2; `int`: `stepLogW_total`/`stepExpR_total`, undecided excluded (the callbacks cite nothing), `*_int_check` |
| `step_qlog`, `step_qlog_coeff` | `stepImpl_qlogq` (under EVERY strategy, leaves included) | amendment B's generic path lemmas with `Good := QLogQ`; the leaves' `α` from `alphaSD_qlog`, `alphaDB_qlog`, `ldAlpha0_qlog` |
| the `LevelImpl` | `p11bImpl : LevelImpl` | assembled from the above |

**Trigger 8 did not fire:** only `prde`'s and `ld`'s `no` are canonical, and they come from the
per-tree value lemmas (Invariance).

**`refines`, partly done** (value-level, by induction on the tower: under the library oracle,
`(implComp p11bImpl T q).eval (stratOf (oracleBelow T)) = libOut T q`; `libKind` then follows):
- done: the library strategy one level down `libS` and its callbacks (`downOf = runUW`, using
  `runUW_ne_undecided`, S26's argument; `liOf = drvs`'s li; `belowOf`/`ldOf` = the library's with
  citations cut; `pldOf = combFam` at the asked leaves; the exp step's RDE at `i·Db₀`;
  `runUW_eq_core` on P11a towers), one level of the composition (`implComp_snoc_eval`), and the
  per-class step lemmas for `int` (every step type, P11a included), `prde`, `rde`, `ld`, `li` (exp:
  `coreG_cut`, the cut removing nothing because `libS` is checked and decides the tree);
- done: the kind-congruence of P11a's RDE stages (`cancelExpLoopX`, `cancelExpStageX`, `intExpX`,
  `cancelExpZeroX`, `spdeLoop`, `finishWith`);
- **not done:** `rdeE`/`dv` at a P11a exp step. There `libS` reads a lower `rdeE` the library cites
  as `undecided []` where the library sees `undecided qs`; the stages treat both alike (the lemmas
  above), but the congruence for `rdeExp`/`derivExp` themselves is not proved: unfolding `rdeExp`
  in one goal timed out (200,000 heartbeats); it needs `rdeExp`'s tail restated (about 100–150
  lines) or a higher heartbeat bound. Then: the induction, `ioutKind (libOut T q) = libKind T q`
  per class, and the `refines` field.

**Not done (M3 remaining):** `rdeE`/`dv` refines (above, 150–250 lines), the induction and the kinds
(60–90), assembling `p11bLevel : P11bLevel` (20–30), the end-to-end path test
`Test/SpecTowerP11b.lean` (100–150; not started, so no test times here).

**Lines:** 2,226 added since `1534332b` (library; no tests). **M3 so far 4,776 + 2,226 = 7,002**
(trigger 10: 7,400); **S1 so far 8,089 + 2,226 = 10,315** (trigger 9: 13,000). **Stopped on trigger
10's projection:** the remaining work is 330–520 lines, so **M3 is projected at 7,332–7,522**, over
7,400 from about the middle of the range; S1 at 10,645–10,835, under 13,000.

### 12.15 The lead's decision at §12.14's stop (2026-11-17)

§12.14 stopped on trigger 10's projection (M3 7,002 so far, 7,332–7,522 projected, limit 7,400).
M3's progress to `1534332b` was merged to `main` through the gate (merge `f9677bc`, record
`8ec4efa1`, passed in 36 min). The lead:

> Trigger 10 raised to 7,550 (running total; reason: the final stretch of refines and the
> end-to-end test, ~150 lines over the previous projection). For rdeExp/derivExp's congruence,
> restate rdeExp's tail rather than raising the heartbeat bound. Then finish refines, the induction
> and kinds, assemble p11bLevel, and write Test/SpecTowerP11b.lean. Before the milestone gate: a
> full lake build with P11bFields, and the end-to-end test's time and peak memory measured. Stop
> again if trigger 10 or 9 fires.

So trigger 10 is **7,550** (§8); trigger 9 stays at 13,000.

### 12.16 M3: `refines`, `p11bLevel`, the end-to-end test (2026-11-17)

Following §12.15. Commits on `s1-build`: `315eb448`, `91955d88` (`Risch/Spec/Tower/P11bRefines.lean`,
411 lines, and its import), `d6e762a8` (`Test/SpecTowerP11b.lean`, 96 lines).

**Built and proved:**
- **`rdeExp`'s tail restated** (as the lead asked, not a higher heartbeat bound): `rdeExpK` is
  `rdeExp`'s head verbatim with its tail as a continuation, `rdeExpTail` the tail verbatim, and
  `rdeExp_eq_K : rdeExp … = rdeExpK … (rdeExpTail …) …` holds by `rfl`. P11a's body in `Risch/Exp/`
  is unchanged. The congruence over the lower answers (equal, or `undecided` on both sides whatever
  a lower `undecided` cites) is then proved stage by stage: `rdeExpK_congr`, `rdeExpTail_congr`
  (from §12.14's stage lemmas), `rdeExp_congr`, `derivExp_congr`.
- **`refines` at `rdeE`/`dv`:** `rdeEOf_libS`, `dvOf_libS` (under `libS` the callbacks are P11a's
  driver and derivative oracle up to the cited questions), `stepImpl_rdeE_lib`, `stepImpl_dv_lib`.
- **The induction:** `implComp_lib`: on a regular tower, under the library oracle, every composed
  tree's value is `libOut T q` (base by `rfl`; a step by `implComp_snoc_eval` and the per-class step
  lemmas). **The kinds:** `ioutKind_libOut` (`libOut`'s kind is `libKind`'s; `li` via `drvs_li_nil`).
- **`p11bLevel : P11bLevel`**, assembled: `p11bImpl` (§12.14) with `step_qlog`/`step_qlog_coeff` from
  `stepImpl_qlogq` and `refines` from `implComp_lib` and `ioutKind_libOut`. **`#print axioms
  p11bLevel`: `[propext, Classical.choice, Quot.sound]`**; likewise for the 13 other new declarations
  checked, except `all_R3` (no axioms). No `sorry`.

**The end-to-end path test** (`Test/SpecTowerP11b.lean`, CLAUDE.md checklist item 5): `spec
p11bLevel` under the library oracle through E5f's test-local copy `specA` (`specA_eq : specA T f =
specAnswer p11bLevel.toLevelImpl T f` by `rfl`), at `ℚ(x)(eˣ)` (`∫ x·eˣ` integral, `∫ eˣ/x` not
elementary: the P11a exp step's `stepExpR` asking `rdeE` and `int` one level down), `ℚ(x)(log x)`
(`∫ log x` integral, `∫ 1/log x`: `stepLogW` asking `li` and `int`) and `ℚ(x)(eˣ)(log x)` (`∫ log x`:
a log step over the P11a exp level). Each answer's kind equals `risch`'s, and each certificate passes
`checkTowerIntegral`. Near-honest negative control: a forged lower `rdeE` solution (`y = x` for
`y′ + y = x`; honest `x − 1`) is rejected by `LChk`, and, consumed by the exp step's tree, gives a
certificate that fails (the honest strategy's passes). Two flipped guards fail in a probe copy.
**14.7 s, 3.28 GB peak RSS** (`lake env lean`; not a timing measurement).

**Full build:** `nice -n 19 lake build`: exit 0, 4,610 jobs. Warnings in the new files: only Lean's
module-system notice on `P11bFields.lean`'s import of `Mathlib.Algebra.Field.ULift` (as on other
files importing Mathlib).

**Lines:** 507 added (library 411, tests 96). **M3 = 7,002 + 507 = 7,509** (trigger 10: 7,550);
**S1 = 10,315 + 507 = 10,822** (trigger 9: 13,000). No trigger fired. **M3 is complete.**

**M3's actuals by piece against the estimates:**

| piece | § | actual | estimate |
|---|---|---|---|
| other driver trees (`Drivers.lean` + tests) | 12.7 | 609 | 250–500 (§12.5.1) |
| amendment B's obligations 3–4 (`Obligations.lean`) and 1, 2, 5 per tree (`Invariance.lean`) | 12.7–12.8 | 1,702 | 650–1,400 (§12.5.1) |
| amendment C applied (classes, E4–E5g `Interface.lean`, tests) | 12.9 | 779 | 600 (§14.8) |
| P11a's exp-level RDE trees (`RdeExp.lean` + tests) | 12.10 | 616 | 250–400 (§14.8) |
| C-1, C-3, C-5 per tree (`RdeExpObl.lean`) | 12.11 | 651 | 400–750 (§14.8: C-1 0–50, C-3 300–500, part of C-2/C-4/C-5 100–200) |
| `p11bLevel`: implementations, fields, `refines`, assembly, end-to-end test (`P11bLevel`, `P11bFields`, `P11bRefines`, `SpecTowerP11b`) | 12.12, 12.14, 12.16 | 3,152 | 1,200–2,400 (§12.5.1's original scope 1,100–2,100, plus amendment B's composition 100–300) |
| **M3** | | **7,509** | 3,350–6,050 (sum of the rows); §8's figure with amendment B 1,750–3,500 |

The composition (`p11bLevel`) ran at about 1.3–2.6× its estimate, the per-tree obligations at about
1.2–2.6×, as §12.13's factor recorded.

### 12.17 M4's start: estimates and the lead's decision (2026-11-17)

M3 was merged to `main` through the gate (merge `7d759cd4`, record `f77a9f6a`, passed in 35 min).
Estimates before M4 (raw; with the 2× composition factor of §12.13): S24 200–400 (400–800), S26
250–500 (500–1,000), S23 100–200 (200–400), S25's move with controls and tests 100–200; **M4
650–1,300 raw, 1,200–2,400 with the factor**; M5 200–400. S1 is 10,822: after M4 12,022–13,222,
after M5 12,222–13,622, so trigger 9 (13,000) is crossed at the upper end. The lead:

> Option 1: start M4 now; trigger 9 stays at 13,000 on the running total. After M4, re-estimate M5
> from M4's actuals before starting it. Merge M4 through gate_merge.sh as its own milestone.

### 12.18 M4: S24 proved; stopped at a gap in S26/S23 (2026-11-17)

**Done** (`s1-build`, pushed):

| commit | content |
|---|---|
| `1d704bf9` | S0 (`Risch/Spec/Complete.lean`): `ImplDecidesOn` and `no_passthrough_on` (§14.9's M4 note; the re-check reviewer's proof), beside S20, which is unchanged. Axioms `[propext, Quot.sound]` |
| `fbe26aab` | `Risch/Spec/Tower/Headlines.lean`: **S24 `specAnswer_sound` proved for every `LevelImpl`**, statement verbatim from Appendix A: `report_sound` and `flatten_sound`, with `implComp_sound` (S4 `implSound_comp`, level by level) and `intProg_sound` (a positive rests on a checked certificate; a negative on `int f`'s `Pess`, carried to the realization by `transfer_negative`); `invalidTower` from `TowerRelation.not_isRegularTower`. `verdictA`/`verdictR` (E6) moved in. Standard axioms |

**Stopped: S26 `specAnswer_ne_unknown` (and so S23 `risch_verdict_eq_spec`) is not derivable from
`P11bLevel`'s fields as signed off.** `LevelImpl.base_decides` states only that level 0's tree for a
non-`pld` question is **not `.open_`**; unlike `step_decides` (`StepDecidesQ`: a **checked** answer
or `.no`), it allows an answer the checker rejects. `flatten` passes such an answer through, the
library oracle has no answer for an implemented question, and the question is cited. At level 0
this gives `unknown` directly, and `refines` does not exclude it there, because it compares only
outcome kinds (`.ans a` has kind `some true` whatever `a` is). Machine-checked in scratch
(`~/scratch/adr36/m4/Gap.lean`, standard axioms):
- `base_unchecked_unknown`: for any `LevelImpl L`, if `implComp L Tower.base (int f)` returns `.ans a`
  with `chk = false`, then `specAnswer L Tower.base f = .unknown qs` for some `qs`;
- `baseImpl_decides_checked`: `p11bLevel`'s base already returns only checked answers or `.no` (from
  `libOut_checked`), so it is not affected.
Whether `refines` at higher levels forces checked base answers depends on the step trees, which are
arbitrary in a `P11bLevel`; no argument from the fields was found, and no counterexample
`P11bLevel` was built (it would need a full alternative instance).

**Options (a definition or statement change, for the lead):**
1. **Strengthen `base_decides` to the `ImplDecides` form** (`∀ q, non-pld → ∀ σ, (∃ a, (base q).eval σ
   = .ans a ∧ chk q a) ∨ (base q).eval σ = .no`), matching `step_decides`; `p11bLevel` satisfies it
   (`baseImpl_decides_checked`). Recommended.
2. Add a `base_checked` field to `P11bLevel` only.
3. State S23/S25/S26 for `p11bLevel` instead of every `P11bLevel`.

**Lines:** 161 added (S0 49, `Headlines.lean` 111, `Risch.lean` 1). **M4 so far 161; S1 10,983**
(trigger 9: 13,000). S24 took 111 lines against 200–400 (400–800 with the factor). **Remaining M4,
after a fix:** S26 250–500, S23 100–250, S25's move with controls and tests 100–200: 450–950 (S1
11,433–11,933). **M5** (not re-based: M4 is incomplete): 200–400, so S1 11,633–12,333 after both.

### 12.19 M4: the base amendment applied; S26 stopped again at the step fields (2026-11-17)

`main` merged into `s1-build` (`6473c65e`; no conflicts). **The amendment found during M4** (§14.11,
signed off by the lead) is applied (`ca418104`): `LevelImpl.base_decides` in `step_decides`' form;
`baseImpl_decides` re-proved (`libOut_checked`, `libOut_base_ne_open`); `base_unchecked_unknown`
(the reason) and the control `forged_base_old_field`/`forged_base_rejected` in `Headlines.lean`.
`p11bLevel`, S24 and the new declarations build; standard axioms (`base_unchecked_unknown`,
`forged_base_rejected`, `forged_base_old_field`, `p11bLevel`, `specAnswer_sound`). ADR record:
§14.11 (`f8b837fb`).

**S26 (and S23) still do not follow from `P11bLevel`'s fields: the same gap one level up.**
- `lift` reads an implementation's `.no` as `none` (S0, D5: `| .no => none`). So under the library
  strategy, a step tree that asks a lower question whose composed implementation says `.no` (an
  `int`, `li` or `rde` with no solution) is **not** `DecisiveOn` the lifted strategy, and
  `step_decides` (`StepDecidesQ`: checked, DECISIVE strategies) says nothing about it.
- Then nothing in the fields makes such a tree's `.ans` a checked one: `step_sound`/`step_exact`
  constrain only `.no` outputs, `step_qlog(_coeff)` only the questions asked, and `refines` only
  the outcome KIND (`.ans a` has kind `some true` whatever `a` is). An unchecked `.ans` is passed
  through by `flatten` (`inr q`), the library oracle has no answer for an implemented question, and
  the report is `unknown` as soon as the run is negative (`base_unchecked_unknown`'s mechanism, at a
  step).
- **The case is real** (probe `~/scratch/adr36/m4/Probe26.lean`, `#eval`, not committed): at
  `ℚ(x)(eˣ)(log x)`, `p11bLevel`'s step tree for `int (eˣ·log x)` asks `li` (composed answer `.ans`,
  lifted `some`) and `int` one level down, whose composed implementation answers `.no`; the lifted
  library strategy is `none` there (output `[("li", "ans", false), ("int", "no", true)]`). For
  `int (log x)` the path is decisive (`[("li", "ans", false), ("int", "ans", false)]`).
- `p11bLevel` itself is not affected: its composed trees compute `libOut` under the library
  strategy (`implComp_lib`, value-level), and `libOut`'s answers are checked (`libOut_checked`). So
  S26 and S23 are provable for `p11bLevel`; what is missing is a field carrying this to every
  `P11bLevel`.
- No full counterexample instance was built (a deviant tree that asks an extra lower question with no
  checked answer and returns a garbage `.ans` when it is unanswered meets every field, but its
  fields' proofs were not written).

**Options for the lead:**
1. **(Recommended) A `P11bLevel` field `lib_decides`:** on a regular tower, for every non-`pld`
   question with `QLogQ`, the composed tree under the library strategy returns a checked answer or
   `.no`: `∀ {n} (T : Tower n), IsRegularTower T → ∀ q, QLogQ T q → (∀ η α, q ≠ LQ.pld η α) → (∃ a,
   (implComp toLevelImpl T q).eval (stratOf (oracleBelow T)) = .ans a ∧ (levelClass T).chk q a =
   true) ∨ (implComp toLevelImpl T q).eval (stratOf (oracleBelow T)) = .no`. `p11bLevel` meets it
   (`implComp_lib`, `libOut_checked`, the library answering `QLogQ` questions). S26 then follows
   with `step_qlog` and the `pld` leaves decided (`b1At_qlog`, `combFam_decides`). Estimate: field
   and its `p11bLevel` proof 60–120 lines; S26 200–400; S23 100–250.
2. Strengthen `step_decides` to strategies decisive except where a lower implementation says `.no`
   (a new strategy predicate in S0 or E4): larger, and touches S0's vocabulary.
3. State S23, S25, S26 for `p11bLevel` (a change to signed-off statements).

**Lines:** 77 added since the merge of `main` (library: `Interface` +6, `P11bLevel` +10, `Headlines`
+57, net of 4 deleted). **M4 so far 238; S1 so far 11,060** (trigger 9: 13,000). Remaining M4 with
option 1: 360–770 (S1 11,420–11,830), plus the statement check and headline tests (100–200).
**Not done:** S26, S23, S25's move; `Test/Adr36Statements.lean`, its negative-control script and the
`fullsuite.sh`/`ci.yml` lines (added with the headlines, so the check covers the final statements);
the headline tests; the full `lake build`. M5's re-estimate waits for M4's actuals.

### 12.20 M4 complete: S23–S26, the statement check, the headline tests (2026-11-17)

After the lead's option 3 (§14.12: S23, S25, S26 stated for `p11bLevel`; S24 generic), M4 is done
on `s1-build`:

| commit | content |
|---|---|
| `e87c6422` | docs: ADR 0036 §14.12 (the second amendment found during M4) and ADR 0034 §6.4 (the known limitation) |
| `6fbce7c3` | `Headlines.lean`: **S26** `specAnswer_ne_unknown`, **S23** `risch_verdict_eq_spec` (route (i)), **S25** `specAnswer_unknown_iff` (from S26), for `p11bLevel`; helpers `mem_path_flatten` (the converse of S0's `path_flatten`), `b1At_yes`/`combFam_yes` (a `yes` always solves), `stratOf_pld_ne_none` (a ℚ-log leaf has a checked library answer on a regular tower), `libOut_ne_open`, `implComp_lib_answered` (under the library oracle the composed tree asks only answered questions; induction on the tower with `step_qlog`), `libOracle_left`, `cited_spec_nil` |
| `efe5b4e1` | **ADR 0036's statement check** (checklist item 14): `Test/Adr36Statements.lean` (S23–S26 as amended, S28 `comp_okComplete`, `levelClass_okComplete`; verbatim copies with `type_of%` `rfl` and `#same_binders`), `scripts/test_adr36_statements.py`, the `fullsuite.sh` step, the `ci.yml` self-test line, lemma-map rows RISCH-0036-1..3 |
| `80b6ad55` | `Test/SpecTowerHeadlines.lean`: S23/S26 at `p11bLevel` on `ℚ(x)(eˣ)`, `ℚ(x)(log x)`, `ℚ(x)(eˣ)(log x)` (verdicts computed, both kinds, equal to `risch`'s), S24 at an arbitrary `LevelImpl`, the §14.12 case as a permanent `#guard` |

**S23's proof (route (i)):** on an irregular tower both answer `invalidTower`; on a regular one
`risch = rischB` reads `runUW combFam`, the specification's `int f` is answered by `libOut`
(`implComp_lib`), checked (`libOut_checked`), and nothing is cited (`cited_spec_nil`), so `int`
gives `integral` and `no` gives `notElementary` on both sides. **S26's:** `cited_spec_nil`: a
question on the flattened path is asked inside a composed implementation (answered, by
`implComp_lib_answered`) or is `int f` passed through (impossible: `libOut` is never `.open_` at a
`QLogQ` implemented question on a regular tower, and its answers are checked).

**Axioms:** S23, S24, S25, S26, `cited_spec_nil`, `implComp_lib_answered`, `combFam_yes`
`[propext, Classical.choice, Quot.sound]`; `mem_path_flatten` `[propext, Quot.sound]`. No `sorry`.

**Statement check:** `lake env lean Test/Adr36Statements.lean` passes (2.4 s, 4.40 GB peak RSS, with
`import Risch`); `python3 scripts/test_adr36_statements.py`: "Adr36Statements negative control
passed (2 positive, 8 negative controls)", exit 0, 25.5 s. The negatives: S26 over every
`P11bLevel`; S23 "every verdict integral"; S23 with `f` implicit; S24 with `Pess` replaced by `True`;
S24 with `invalidTower` read as regularity; S25 without decisiveness; S28 without regularity;
`levelClass_okComplete` with `T` implicit. `check_lemma_map.py` (full): passed (253 proved rows, 487
signed-off statements). After the `ci.yml` change (rule 12): `test_docs_only.sh`,
`test_gate_merge.sh`, `test_preflight.sh` (after the lemma-map rows), `test_ci_local.sh` all pass.
Pre-flight: passed.

**Headline tests:** `Test/SpecTowerHeadlines.lean` 30.9 s, 3.28 GB peak RSS; two flipped guards
(a verdict, the Probe26 lift) fail in a probe copy.

**Full build:** `lake build` exit 0, 4,613 jobs (69.3 s, after the headline proofs; the only warning
in the new files is the module-system notice on `P11bFields.lean`'s `Mathlib.Algebra.Field.ULift`
import, as before).

**Lines** (raw Lean, library + tests): M4 238 (§12.18–§12.19) + 520 (library 305, tests 215) =
**758**, inside its raw estimate 650–1,300 (§12.17; the 2× factor was not needed here). **S1 so far
11,060 + 520 = 11,580** (trigger 9: 13,000).

**M5 re-estimate from M4's actuals.** M5 = a Lean harness comparing `specA` (the test-local copy of
`specAnswer p11bLevel`) with `risch` on the 173 exp/log entries, split by route (P10 log towers,
P11a, P11b), zero `unknown`, time and peak RSS of the specification path against `risch`, every
integral certificate re-checked by `checkTowerIntegral`, and a perturbed-implementation control that
changes at least one verdict. M4 came in at its raw estimate, and M5 is measurement rather than
composition, so: **M5 200–400 Lean lines** (generated per-entry guards and the perturbed
`LevelImpl`; the Python driver is not counted), **S1 after M5 11,780–11,980**, under trigger 9. Risk
(not lines): the specification path's run time on the larger entries (the headline tests' three
towers take 31 s in all); entries over budget would be reported, not dropped.

### 12.21 M5: the specification path against `risch` on the corpus (2026-11-17)

The lead (2026-11-17): "After M4's gate passes, start M5 as a compiled corpus runner (not 173
entries in Test/): no lock, nice 19, a per-entry limit; record the M5 measurements as planned (split
by route, zero unknown, time and peak RSS of the specification path against risch, certificates
re-checked, the perturbed-implementation control) in the ADR, with a small Test/ subset (one entry
per route). Trigger 9 still applies. Merge M5 through gate_merge.sh as S1's final milestone." M4 was
merged first (merge `f16b4676`, record `7d3acdf3`; the first attempt pushed nothing because `main`
had moved: `ci.yml`/`fullsuite.sh` conflicted with ADR 0026's `test_const_frontend.py` lines, both
kept, `df48085c`).

**Built** (`a48bb4e7`):
- `Scripts/SpecCorpus.lean`, the compiled runner (`[[lean_exe]] speccorpus`, a new stanza in
  `lakefile.toml` mirroring `expcorpus`'s; nothing else in the file changed). Per entry it evaluates
  `risch T f`, `specA T f` (E5f's computable copy of `specAnswer p11bLevel`, `specA_eq` by `rfl`) and
  the perturbed implementation `pertA` (`spec`'s program with the top `int` at an exp step replaced
  by `.ret .no`; `specWith_eq` shows the unperturbed program is `spec`'s by `rfl`), each timed in
  process; the route is `runUW`'s top dispatch (`isLogB` → P10, `isLogBelowExpB` → P11a, else P11b).
- `scripts/run_speccorpus.py`: one process per path per entry (`risch`, `spec`, `pert`), exact peak
  RSS from `/usr/bin/time -f %M`, `proclimit` limits, no lock; `--selftest` passes (1 honest table,
  5 negative controls: a disagreement, a spec `unknown`, a failing certificate, a timeout and a
  perturbation that changes nothing each fail the run).
- `Test/SpecCorpusSubset.lean`: `S-prim-log` (P10), `X-expx-1x` (P11a, with the perturbation
  flipping it), `H-log-over-exp` (P11b); 21.4 s, 3.28 GB peak RSS; two flipped guards fail in a probe
  copy.

**Results** (`corpus/SPECCORPUS.md`, `corpus/speccorpus_results.json`; 173 entries, 904 s wall):

| route | entries | spec = risch | integral | notElementary |
|---|---|---|---|---|
| P10 | 57 | 57 | 40 | 17 |
| P11a | 109 | 109 | 80 | 29 |
| P11b | 6 | 6 | 2 | 4 |
| (timed out) | 1 | — | — | — |

| route | risch ms (median, max) | spec ms (median, max) | risch peak RSS MB (median, max) | spec peak RSS MB (median, max) |
|---|---|---|---|---|
| P10 | (23.713, 1906.563) | (23.494, 1781.906) | (81.4, 83.1) | (81.5, 82.9) |
| P11a | (31.244, 98754.273) | (30.266, 98638.888) | (81.5, 84.6) | (81.8, 84.6) |
| P11b | (511.943, 947.213) | (523.12, 1062.985) | (82.35, 82.9) | (82.2, 83.0) |

- zero `unknown` from the specification; 244 `integral` certificates re-checked, all pass;
- the perturbation changed 80 verdicts;
- **`S-issue23948` (P11b by its tower) timed out at 300 s on all three paths.** Re-run alone with a 1,200 s limit (the three paths in parallel, `nice -n 19`), all three timed out again (peak RSS 111–112 MB each); `risch` itself took 294–619 s in earlier runs (`corpus/ROUTE_RESULTS.md`, `ROUTE4_RESULTS.md`). **So agreement on it is not established** (a timeout is not agreement); it is a performance limit shared with `risch`, not a disagreement and not an `unknown`.

The specification path costs what `risch` does, route by route (medians within a few percent;
P11a's maximum, about 99 s for both, is one entry). Full `lake build`: 4,615 jobs, exit 0
(`speccorpus` also builds).

**Lines:** M5 301 Lean lines (`Scripts/SpecCorpus.lean` 198, `Test/SpecCorpusSubset.lean` 103;
estimate 200–400), plus 182 lines of Python. **S1 total 11,881** (trigger 9: 13,000). S1's
milestones: M0 1,072, M1 834, amendment B 451, M2 956, M3 7,509, M4 758, M5 301.

## Appendix A: `Draft.lean`

```lean
/-
ADR 0036 (S1) draft v3 (signed off by the lead, 2026-11-16): the transcendental core over an
abstract level. DRAFT Lean, not for `main` as is (the build moves it into `Risch/Spec/`).
Part 1 (verbatim from ADR 0034 v2.2, signed off): the S0 specification layer, namespace `Risch.S0`.
Part 2 (for sign-off here): D11 final (universe-polymorphic) with its non-vacuity controls, towers
as levels, the level's question classes, the soundness contract `LevelImpl` and the concrete
implementation's interface `P11bLevel`, the composed class and the specification program, the S1
statements, route (d) (E8, proved) and `OkComplete (Comp T)` (E9, S28, proved). Proofs of the obligations (`P11bLevel`'s fields for the
P11b bodies) are the build's (sorry-free there); statements here marked `sorry` are goals.
-/
import Risch

open scoped Differential

namespace Risch.S0

/-- A question class with Spec-typed, checked answers. -/
structure Problems where
  Q : Type
  /-- The answer type: may carry a yes-certificate, a no-certificate, a basis, … -/
  A : Q → Type
  /-- What a (checked) answer claims, e.g. "the basis spans all solutions", "f is not elementary". -/
  Ok : (q : Q) → A q → Prop
  chk : (q : Q) → A q → Bool
  chk_sound : ∀ q a, chk q a = true → Ok q a
  /-- The assumption a program continues under when no checked answer is available. -/
  Pess : Q → Prop
  /-- Decidable equality of questions (review M2: executable reports and leaf sums need it). -/
  [decQ : DecidableEq Q]

attribute [instance] Problems.decQ

inductive Prog (P : Problems) (R : Type) where
  | ret : R → Prog P R
  | ask : (q : P.Q) → (Option (P.A q) → Prog P R) → Prog P R

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

abbrev Strategy (P : Problems) := (q : P.Q) → Option (P.A q)

namespace Prog
def eval (σ : Strategy P) : Prog P R → R
  | ret r => r
  | ask q k => eval σ (k (σ q))
def path (σ : Strategy P) : Prog P R → List P.Q
  | ret _ => []
  | ask q k => q :: path σ (k (σ q))
def bind : Prog P R → (R → Prog P S) → Prog P S
  | ret r, f => f r
  | ask q k, f => ask q (fun o => bind (k o) f)
theorem eval_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).eval σ = (f (p.eval σ)).eval σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ q)
theorem path_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).path σ = p.path σ ++ (f (p.eval σ)).path σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => simp [bind, path, eval, ih]
/-- Two strategies that agree on the path give the same path and result. -/
theorem eval_path_congr (σ τ : Strategy P) (p : Prog P R) (h : ∀ q ∈ p.path σ, σ q = τ q) :
    p.eval σ = p.eval τ ∧ p.path σ = p.path τ := by
  induction p with
  | ret r => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    have hq : σ q = τ q := h q (List.mem_cons_self ..)
    have := ih (σ q) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [eval, path, hq] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩
end Prog

def Checked (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.chk q a = true
def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → P.Pess q

structure Spec (R : Type) where
  isNeg : R → Prop
  Ok : R → Prop

/-- Positive results rest on checked answers only; negative results also on the pessimistic
assumptions taken on the path. -/
def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

/-! ### The driver: an untrusted oracle, re-checked -/

/-- An oracle proposes an answer or nothing; nothing it says is trusted. -/
abbrev Oracle (P : Problems) := (q : P.Q) → Option (P.A q)

def stratOf (O : Oracle P) : Strategy P := fun q =>
  match O q with
  | some a => if P.chk q a then some a else none
  | none => none

theorem stratOf_checked (O : Oracle P) : Checked (stratOf O) := by
  intro q a h
  unfold stratOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Cited questions: on the path, with no checked answer. Computable (review L2). -/
def cited (O : Oracle P) (p : Prog P R) : List P.Q :=
  (p.path (stratOf O)).filter (fun q => (stratOf O q).isNone)

theorem mem_cited {O : Oracle P} {p : Prog P R} {q : P.Q} :
    q ∈ cited O p ↔ q ∈ p.path (stratOf O) ∧ stratOf O q = none := by
  simp [cited, Option.isNone_iff_eq_none]

/-- Positive answers hold, whatever the oracle. -/
theorem run_pos {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hneg : ¬ sp.isNeg (p.eval (stratOf O))) : sp.Ok (p.eval (stratOf O)) :=
  hp.1 _ (stratOf_checked O) hneg

/-- **The `unknown` meaning, with no trusted oracle** (review H2): if the pessimistic assumption
holds for every cited question, the run's result holds. With no cited question, this is plain
soundness: every negative answer then rests on checked no-certificates. -/
theorem run_sound_of_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hc : ∀ q ∈ cited O p, P.Pess q) : sp.Ok (p.eval (stratOf O)) :=
  hp.2 _ (stratOf_checked O) (fun q hq hn => hc q (mem_cited.2 ⟨hq, hn⟩))

theorem run_sound_of_no_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (h : cited O p = []) : sp.Ok (p.eval (stratOf O)) :=
  run_sound_of_cited hp O (by simp [h])

/-! ### H3: what `cited` depends on -/

/-- `cited` is a function of the program (computed from `f`) and of the *checked* answers on its
path: two oracles whose checked answers agree there cite the same questions. This is all rule 9c
gets without canonical witnesses: the cited questions may depend on which checked witness an
oracle chose (option (b), for sign-off). -/
theorem cited_congr (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q ∈ p.path (stratOf O), stratOf O q = stratOf O' q) : cited O p = cited O' p := by
  have := Prog.eval_path_congr _ _ p h
  unfold cited
  rw [← this.2]
  exact List.filter_congr (fun q hq => by rw [h q hq])

/-- Checked answers are canonical when the checker accepts at most one answer per question
(e.g. a reduced row-echelon basis, a normalized log part). -/
def Canonical (P : Problems) : Prop := ∀ q (a b : P.A q), P.chk q a = true → P.chk q b = true → a = b

/-- **Invariance (option (a))**: with canonical answers, `cited` depends only on the program and on
*which* questions each oracle answers, not on how. Rule 9c's "computed from `f`" then holds up to
the oracle's power, which is inherent (a stronger oracle answers more). -/
theorem cited_invariant (hcan : Canonical P) (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q, (stratOf O q).isSome = (stratOf O' q).isSome) : cited O p = cited O' p := by
  apply cited_congr
  intro q _
  have h1 := stratOf_checked O q
  have h2 := stratOf_checked O' q
  cases hs : stratOf O q with
  | none =>
    cases hs' : stratOf O' q with
    | none => rfl
    | some b => have := h q; rw [hs, hs'] at this; cases this
  | some a =>
    cases hs' : stratOf O' q with
    | none => have := h q; rw [hs, hs'] at this; cases this
    | some b => rw [hcan q a b (h1 a hs) (h2 b hs')]

/-! ### Composition, with pass-through citation (lead, 2026-11-16; review M3's option) -/

/-- **D5a.** What an implementation of a level-1 question returns: a candidate answer (re-checked
by level 1's checker), an explicit `no` (justified only by `ImplSound`), or `open` (it cannot
decide). -/
inductive IOut (A : Type) where
  | ans (a : A)
  | no
  | open_

/-- An implementation of level 1's questions by programs over level 0. -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (IOut (P₁.A q))

/-- **D5b.** The composed class: level-0 questions (`inl`) and level-1 **pass-through** questions
(`inr`). A level-1 question is asked here when its implementation gives `open` or an answer that
fails level 1's checker; unanswered, it is cited. -/
abbrev Problems.plus (P₀ P₁ : Problems) : Problems where
  Q := P₀.Q ⊕ P₁.Q
  A := fun q => match q with | .inl q => P₀.A q | .inr q => P₁.A q
  Ok := fun q a => match q, a with | .inl q, a => P₀.Ok q a | .inr q, a => P₁.Ok q a
  chk := fun q a => match q, a with | .inl q, a => P₀.chk q a | .inr q, a => P₁.chk q a
  chk_sound := by
    intro q a h
    cases q with
    | inl q => exact P₀.chk_sound q a h
    | inr q => exact P₁.chk_sound q a h
  Pess := fun q => match q with | .inl q => P₀.Pess q | .inr q => P₁.Pess q

/-- A level-0 program, read over the composed class. -/
def Prog.mapL : Prog P₀ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => .ask (.inl q) (fun o => Prog.mapL (k o))

/-- The level-0 part of a composed strategy. -/
def Strategy.left (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₀ := fun q => σ (.inl q)

theorem eval_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).eval σ = p.eval σ.left := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ (.inl q))

theorem path_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).path σ = (p.path σ.left).map Sum.inl := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    exact congrArg (List.cons (Sum.inl q)) (ih _)

/-- **D5c.** Flatten a level-1 program: run each question's implementation over level 0; on
`open`, or on an answer level 1's checker rejects, ask the question itself (pass-through). -/
def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => (Prog.mapL (impl q)).bind fun o => match o with
    | .ans a => if P₁.chk q a then flatten impl (k (some a))
        else .ask (.inr q) (fun o' => flatten impl (k o'))
    | .no => flatten impl (k none)
    | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The level-1 strategy a composed strategy induces. -/
def lift (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₁ := fun q =>
  match (impl q).eval σ.left with
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

/-- The continuation `flatten` runs after an implementation's output. -/
def cont (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    IOut (P₁.A q) → Prog (Problems.plus P₀ P₁) R
  | .ans a => if P₁.chk q a then flatten impl (k (some a))
      else .ask (.inr q) (fun o' => flatten impl (k o'))
  | .no => flatten impl (k none)
  | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The lift's value from an implementation output. -/
def liftOut (q : P₁.Q) (σ : Strategy (Problems.plus P₀ P₁)) : IOut (P₁.A q) → Option (P₁.A q)
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

theorem flatten_ask (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    flatten impl (.ask q k) = (Prog.mapL (impl q)).bind (cont impl q k) := by
  simp only [flatten]
  first | rfl | (congr 1; funext o; cases o <;> rfl)

theorem lift_eq (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q) :
    lift impl σ q = liftOut q σ ((impl q).eval σ.left) := by
  unfold lift liftOut; cases (impl q).eval σ.left <;> rfl

/-- The key step: the continuation's run is the run of `k` at the lifted answer, and its path
contains `k`'s flattened path (plus `inr q` when the output is passed through). -/
theorem cont_eval_path (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q)
    (k : Option (P₁.A q) → Prog P₁ R) (o : IOut (P₁.A q)) :
    (cont impl q k o).eval σ = (flatten impl (k (liftOut q σ o))).eval σ ∧
    (flatten impl (k (liftOut q σ o))).path σ ⊆ (cont impl q k o).path σ ∧
    ((∀ a, o = .ans a → P₁.chk q a = false) → o ≠ .no → Sum.inr q ∈ (cont impl q k o).path σ) := by
  cases o with
  | ans a =>
    by_cases h : P₁.chk q a = true
    · simp only [cont, liftOut, h, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | trivial
      · first | exact List.Subset.refl _ | trivial
      · intro hr _; exact absurd (hr a rfl) (by simp [h])
    · simp only [cont, liftOut, h, Bool.false_eq_true, ↓reduceIte, Prog.path]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | trivial
      · first | exact List.subset_cons_self _ _ | trivial | simp
      · intro _ _; first | exact List.mem_cons_self .. | simp
  | no =>
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | trivial
    · first | exact List.Subset.refl _ | trivial | simp [cont, liftOut]
    · intro _ h; exact absurd rfl h
  | open_ =>
    simp only [cont, liftOut, Prog.path]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | trivial
    · first | exact List.subset_cons_self _ _ | trivial | simp
    · intro _ _; first | exact List.mem_cons_self .. | simp

theorem eval_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    (flatten impl p).eval σ = p.eval (lift impl σ) := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    rw [flatten_ask, Prog.eval_bind, eval_mapL, (cont_eval_path impl σ q k _).1]
    show _ = (k (lift impl σ q)).eval (lift impl σ)
    rw [lift_eq]
    exact ih _

/-- Every level-1 question on the lifted path had its implementation run (as `inl` questions) and,
when the lift is not a checked implementation answer, was itself asked (`inr q`). -/
theorem path_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    ∀ q ∈ p.path (lift impl σ),
      ((impl q).path σ.left).map Sum.inl ⊆ (flatten impl p).path σ ∧
      ((∀ a, (impl q).eval σ.left = .ans a → P₁.chk q a = false) →
        (impl q).eval σ.left ≠ .no → Sum.inr q ∈ (flatten impl p).path σ) := by
  induction p with
  | ret r => intro q hq; cases hq
  | ask q₀ k ih =>
    intro q hq
    have hq' : q = q₀ ∨ q ∈ (k (lift impl σ q₀)).path (lift impl σ) := by
      simpa [Prog.path] using hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL]
    obtain ⟨-, hsub, hin⟩ := cont_eval_path impl σ q₀ k ((impl q₀).eval σ.left)
    rcases hq' with rfl | hq'
    · exact ⟨List.subset_append_left _ _, fun hr hn => List.mem_append_right _ (hin
        (fun a ha => hr a ha) hn)⟩
    · rw [lift_eq] at hq'
      obtain ⟨h1, h2⟩ := ih _ q hq'
      exact ⟨fun x hx => List.mem_append_right _ (hsub (h1 hx)),
        fun hr hn => List.mem_append_right _ (hsub (h2 hr hn))⟩

theorem lift_checked (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) :
    Checked (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **D5d.** Soundness of an implementation: under a checked, admissible level-0 strategy, an
explicit `no` is true. (`open` needs no justification: it is passed through and cited.) -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

/-- Admissibility lifts through a sound implementation, with pass-through questions. -/
theorem admissible_lift {impl : Impl P₀ P₁} (hi : ImplSound impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hadm : AdmissibleOn σ ((flatten impl p).path σ)) :
    AdmissibleOn (lift impl σ) (p.path (lift impl σ)) := by
  intro q hq hnone
  obtain ⟨h1, h2⟩ := path_flatten impl σ p q hq
  unfold lift at hnone
  cases he : (impl q).eval σ.left with
  | ans a =>
    rw [he] at hnone
    by_cases hc : P₁.chk q a = true
    · simp [hc] at hnone
    · simp [hc] at hnone
      exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb; simpa using hc)
        (by rw [he]; exact nofun)) hnone
  | no =>
    refine hi q σ.left (fun x b hb => hσ (.inl x) b hb) (fun x hx hn => ?_) he
    exact hadm (.inl x) (h1 (List.mem_map_of_mem hx)) hn
  | open_ =>
    rw [he] at hnone
    exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb) (by rw [he]; exact nofun)) hnone

/-- **S3.** Soundness composes through a sound implementation (pass-through included). -/
theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl hσ) hneg
  · rw [eval_flatten]
    exact hp.2 _ (lift_checked impl hσ) (admissible_lift hi hσ p hadm)

/-- **S4.** Implementations compose (the composed one runs over `plus (plus …)`). -/
theorem implSound_comp {i01 : Impl P₀ P₁} {i12 : Impl P₁ P₂} (h01 : ImplSound i01)
    (h12 : ImplSound i12) : ImplSound (fun q => flatten i01 (i12 q)) := by
  intro q σ hσ hadm hno
  rw [eval_flatten] at hno
  exact h12 q (lift i01 σ) (lift_checked i01 hσ) (admissible_lift h01 hσ (i12 q) hadm) hno

/-! ## D7: refinement of a concrete run by its tree -/

/-- **D7.** A concrete run (a function of the answers it receives) refines a tree when, under every
checked strategy admissible on the tree's path, they agree. Each S1 provenance body proves this
(the pilots' `eval_eq`); it closes the gap between the spec and the library run (review §10). -/
def Refines (p : Prog P R) (run : Strategy P → R) : Prop :=
  ∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → p.eval σ = run σ

/-- **S15.** A refined run inherits the tree's soundness. -/
theorem refines_sound {sp : Spec R} {p : Prog P R} {run : Strategy P → R} (hr : Refines p run)
    (hp : SoundProg sp p) (σ : Strategy P) (hσ : Checked σ) (hadm : AdmissibleOn σ (p.path σ)) :
    sp.Ok (run σ) := by
  rw [← hr σ hσ hadm]; exact hp.2 σ hσ hadm

/-! ## D12: classes checked by recomputation (the S1 template; review H3) -/

/-- **D12.** A class whose checker recomputes a verified procedure `f` (positives AND negatives):
it accepts exactly `f q`. `hf` is the procedure's correctness. -/
def recomputeClass (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Problems where
  Q := Q
  A := A
  Ok := Ok
  chk := fun q a => decide (a = f q)
  chk_sound := by intro q a h; rw [of_decide_eq_true h]; exact hf q
  Pess := Pess

/-- **S16.** Recomputation classes are canonical (rule 9c (a) holds for them). -/
theorem recomputeClass_canonical (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Canonical (recomputeClass Q A f Ok hf Pess) := by
  intro q a b ha hb
  simp only [recomputeClass, decide_eq_true_eq] at ha hb
  rw [ha, hb]

/-! ## D8: reports, answers and their meaning -/

/-- **D8a.** What a level's program returns: a certificate, an invalid-tower witness, or a negative
verdict. -/
inductive Res (Cert W : Type) where
  | pos (c : Cert)
  | invalid (w : W)
  | neg
  deriving DecidableEq

/-- **D8b.** The answer type of every level. `refused` is produced by front ends (a presentation
outside a class, a failed parse), never by `report`. -/
inductive Answer (Cert W Q Ref : Type) where
  | integral (c : Cert)
  | notElementary
  | invalidTower (w : W)
  | unknown (qs : List Q)
  | refused (r : Ref)
  deriving DecidableEq

/-- **D8c.** What a result claims, from the level's meanings: `IntHolds c` (F3: the certificate's
identity in the realization), `NotElem` (no elementary integral, any constants), and
`Invalid w` (review H2): the relation witness's **data-level** claim (as v1's
`rischV_invalidTower_iff`: the tower is not regular), stated without any realization. Irregular
towers CAN have realizations over an algebraically closed `C` (Appendix B's `irregular_real`). -/
def resSpec {Cert W : Type} (IntHolds : Cert → Prop) (NotElem : Prop) (Invalid : W → Prop) :
    Spec (Res Cert W) where
  isNeg := fun r => match r with | .neg => True | _ => False
  Ok := fun r => match r with
    | .pos c => IntHolds c
    | .invalid w => Invalid w
    | .neg => NotElem

/-- **D8d.** The report of a run: a negative verdict with cited questions is `unknown`. -/
def report {Cert W Ref : Type} (O : Oracle P) (p : Prog P (Res Cert W)) : Answer Cert W P.Q Ref :=
  match p.eval (stratOf O) with
  | .pos c => .integral c
  | .invalid w => .invalidTower w
  | .neg => if (cited O p).isEmpty then .notElementary else .unknown (cited O p)

/-- **D8e.** The meaning of an answer (`IntHolds`/`NotElem` in one realization; `Invalid` and
`Pess` realization-independent; `refused` claims nothing). -/
def Answer.Holds {Cert W Q Ref : Type} (IntHolds : Cert → Prop) (NotElem : Prop)
    (Invalid : W → Prop) (Pess : Q → Prop) : Answer Cert W Q Ref → Prop
  | .integral c => IntHolds c
  | .notElementary => NotElem
  | .invalidTower w => Invalid w
  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem
  | .refused _ => True

/-- **S7 (report soundness).** -/
theorem report_sound {Cert W Ref : Type} {IntHolds : Cert → Prop} {NotElem : Prop}
    {Invalid : W → Prop} {p : Prog P (Res Cert W)}
    (hp : SoundProg (resSpec IntHolds NotElem Invalid) p) (O : Oracle P) :
    (report (Ref := Ref) O p).Holds IntHolds NotElem Invalid P.Pess := by
  unfold report
  cases hr : p.eval (stratOf O) with
  | pos c =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | invalid w =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | neg =>
    by_cases he : (cited O p).isEmpty
    · simp only [he, ite_true, Answer.Holds]
      have := run_sound_of_cited hp O (by
        intro q hq; simp [List.isEmpty_iff.mp he] at hq)
      rw [hr] at this; exact this
    · simp only [he, Bool.false_eq_true, ite_false, Answer.Holds]
      intro hc
      have := run_sound_of_cited hp O hc
      rw [hr] at this; exact this

/-! ## D13: faithful pessimistic assumptions (review M7) -/

/-- **D13.** A yes/no class's pessimistic assumption is faithful when it is exactly "the question
has no positive answer" for a stated meaning `Holds`. Every stage ADR proves it per class, with a
question where `Pess` holds and one where it fails (Appendix B does so for the toy classes). -/
def PessFaithful (P : Problems) (Holds : P.Q → Prop) : Prop := ∀ q, P.Pess q ↔ ¬ Holds q

/-- **S17.** With faithful `Pess`, an `unknown`'s premise is exactly "every cited question is false". -/
theorem unknown_premise_faithful {P : Problems} {Holds : P.Q → Prop} (h : PessFaithful P Holds)
    (qs : List P.Q) : (∀ q ∈ qs, P.Pess q) ↔ ∀ q ∈ qs, ¬ Holds q :=
  ⟨fun hq q hm => (h q).1 (hq q hm), fun hq q hm => (h q).2 (hq q hm)⟩

/-! ## D9: completeness in the correct-answer form, and the `unknown`-iff (review H1) -/

/-- **D9a.** A strategy whose every answer is TRUE (semantic; not necessarily checkable). -/
def Correct (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.Ok q a

theorem checked_correct {σ : Strategy P} (h : Checked σ) : Correct σ :=
  fun q a hs => P.chk_sound q a (h q a hs)

/-- **D9b.** Answers every question on the program's own path (path-local; review H1). -/
def DecisiveOn (σ : Strategy P) (p : Prog P R) : Prop := ∀ q ∈ p.path σ, σ q ≠ none

/-- **D9c.** Completeness: under every correct strategy decisive on its path, `pos` iff the goal. -/
def CompleteProg {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)

/-- **D9d.** Every question has a true answer (semantic completeness of the answer type: excluded
middle for yes/no classes, finite-dimensionality for basis classes). The hypothesis of S9. -/
def OkComplete (P : Problems) : Prop := ∀ q, ∃ a, P.Ok q a

/-- **S9 (non-vacuity).** With `OkComplete`, a correct strategy answering every question and
agreeing with every checked answer of the run exists. -/
theorem exists_decisive_correct (hok : OkComplete P) (O : Oracle P) :
    ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      ∀ q, stratOf O q ≠ none → τ q = stratOf O q := by
  classical
  refine ⟨fun q => match stratOf O q with
    | some a => some a
    | none => some (Classical.choose (hok q)), ?_, ?_, ?_⟩
  · intro q a h
    cases hs : stratOf O q with
    | none => simp only [hs] at h; cases h; exact Classical.choose_spec (hok q)
    | some b => simp only [hs] at h; cases h; exact P.chk_sound q _ (stratOf_checked O q _ hs)
  · intro q; cases hs : stratOf O q <;> simp [hs]
  · intro q hq
    cases hs : stratOf O q with
    | none => exact absurd hs hq
    | some b => simp [hs]

/-- **S8 (the generic `unknown`-iff, both forms; review H1, M6).** For a complete program over an
`OkComplete` class: the goal holds iff the program answers `pos` under EVERY correct strategy
decisive on its path (first form, the ∀-choice form of rule 9c (a′)), iff it does under SOME correct,
everywhere-decisive strategy that agrees with the run's checked answers ("the same run with the cited
questions answered truthfully"; second form). The first form's ← needs S9 (v1's sketch missed it). -/
theorem unknown_iff {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (hc : CompleteProg Goal p) (hok : OkComplete P) (O : Oracle P) :
    (Goal ↔ ∀ τ : Strategy P, Correct τ → DecisiveOn τ p → ∃ c, p.eval τ = .pos c) ∧
    (Goal ↔ ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      (∀ q, stratOf O q ≠ none → τ q = stratOf O q) ∧ ∃ c, p.eval τ = .pos c) := by
  obtain ⟨τ₀, hc₀, hd₀, hag₀⟩ := exists_decisive_correct hok O
  have hd₀' : DecisiveOn τ₀ p := fun q _ => hd₀ q
  refine ⟨⟨fun hg τ hτ hd => (hc τ hτ hd).1 hg, fun h => (hc τ₀ hc₀ hd₀').2 (h τ₀ hc₀ hd₀')⟩,
    ⟨fun hg => ⟨τ₀, hc₀, hd₀, hag₀, (hc τ₀ hc₀ hd₀').1 hg⟩, ?_⟩⟩
  rintro ⟨τ, hτ, hd, -, hpos⟩
  exact (hc τ hτ (fun q _ => hd q)).2 hpos

/-! ## D5′: completeness through composition (review M3) -/

/-- **D5′.** An implementation is exact when, under every CORRECT lower strategy admissible on its
path, an explicit `no` is true. With pass-through, `open` and rejected answers need nothing: they
are asked as level-1 questions, which a correct strategy answers (or leaves to a true `Pess`). So an
implementation that never claims `no` is exact, and an internal class may check by recomputation
without losing completeness (a correct answer it rejects is passed through). -/
def ImplExact (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Correct σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

theorem ImplExact.toSound {impl : Impl P₀ P₁} (h : ImplExact impl) : ImplSound impl :=
  fun q σ hσ hadm hn => h q σ (checked_correct hσ) hadm hn

/-- Completeness under exact strategies (correct answers; missing answers truthful). -/
def CompleteProgE {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → AdmissibleOn σ (p.path σ) → (Goal ↔ ∃ c, p.eval σ = .pos c)

theorem completeE_toComplete {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (h : CompleteProgE Goal p) : CompleteProg Goal p :=
  fun σ hσ hd => h σ hσ (fun q hq hn => absurd hn (hd q hq))

theorem lift_correct (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Correct σ) :
    Correct (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact P₁.chk_sound q _ hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **S18 (`flatten_complete`).** Completeness composes through an exact implementation. -/
theorem flatten_complete {Cert W : Type} {Goal : Prop} {p : Prog P₁ (Res Cert W)}
    (hp : CompleteProgE Goal p) {impl : Impl P₀ P₁} (hi : ImplExact impl) :
    CompleteProgE Goal (flatten impl p) := by
  intro σ hσ hadm
  rw [eval_flatten]
  refine hp _ (lift_correct impl hσ) ?_
  intro q hq hnone
  obtain ⟨h1, h2⟩ := path_flatten impl σ p q hq
  unfold lift at hnone
  cases he : (impl q).eval σ.left with
  | ans a =>
    rw [he] at hnone
    by_cases hc : P₁.chk q a = true
    · simp [hc] at hnone
    · simp [hc] at hnone
      exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb; simpa using hc)
        (by rw [he]; exact nofun)) hnone
  | no =>
    refine hi q σ.left (fun x b hb => hσ (.inl x) b hb) (fun x hx hn => ?_) he
    exact hadm (.inl x) (h1 (List.mem_map_of_mem hx)) hn
  | open_ =>
    rw [he] at hnone
    exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb) (by rw [he]; exact nofun)) hnone


/-- **D5″ (review of v2.1, H2).** An implementation DECIDES when, with the level below answered on
its path, it returns a checked answer or an explicit `no`. Without it, a do-nothing implementation
(always `open`) is `ImplExact` and its composition "complete" (S18), yet every run cites the level-1
question itself. Per-stage obligation beside `ImplExact` for any completeness, iff or never-`unknown`
claim. -/
def ImplDecides (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.chk q a = true) ∨ (impl q).eval σ = .no

/-- **S20 (`no_passthrough`; the reviewer's proof).** Under `ImplDecides`, if every level-0 question
on the composed path is answered, no level-1 question is passed through. Equivalently, an `unknown`
citing an internal question also cites an unanswered lower question. -/
theorem no_passthrough {impl : Impl P₀ P₁} (hd : ImplDecides impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hall : ∀ x, Sum.inl x ∈ (flatten impl p).path σ → σ (.inl x) ≠ none) :
    ∀ q, Sum.inr q ∉ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q h; cases h
  | ask q₀ k ih =>
    intro q hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL] at hq
    have hdec : DecisiveOn σ.left (impl q₀) := by
      intro x hx
      apply hall x
      rw [flatten_ask, Prog.path_bind, path_mapL]
      exact List.mem_append_left _ (List.mem_map_of_mem hx)
    have hσl : Checked σ.left := fun x b hb => hσ (.inl x) b hb
    rcases hd q₀ σ.left hσl hdec with ⟨a, ha, hc⟩ | hno
    · rw [ha] at hq
      simp only [cont, hc, ↓reduceIte] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih (some a) (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, ha]
        simp only [cont, hc, ↓reduceIte]
        exact List.mem_append_right _ hx
    · rw [hno] at hq
      simp only [cont] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih none (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, hno]
        simp only [cont]
        exact List.mem_append_right _ hx

/-! ## D10: the leaf classes as one sum class, indexed by presentations (review M2) -/

/-- **D10.** The sum of a family of question classes indexed by a `Type` of data (presentations:
level presentations are data in `Type`, while `Lev : Type 1`, so indexing by levels fails). -/
def Problems.sum {ι : Type} [DecidableEq ι] (Ps : ι → Problems) : Problems where
  Q := Σ i, (Ps i).Q
  A := fun q => (Ps q.1).A q.2
  Ok := fun q a => (Ps q.1).Ok q.2 a
  chk := fun q a => (Ps q.1).chk q.2 a
  chk_sound := fun q a h => (Ps q.1).chk_sound q.2 a h
  Pess := fun q => (Ps q.1).Pess q.2

/-- **D10b.** A leaf family: presentations `Idx` (data), their classes, and a rank (transcendence
degree of the presentation's level). The spec program is defined by recursion on rank: every O0
call (a constant extension, `k(α)`, or `k′` from O0r) asks into a presentation of rank STRICTLY
below the asking level's, so the recursion terminates (review M2). -/
structure LeafFamily where
  Idx : Type
  [decIdx : DecidableEq Idx]
  cls : Idx → Problems
  rank : Idx → ℕ

def Prog.inj {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) :
    Prog (Ps i) R → Prog (Problems.sum Ps) R
  | .ret r => .ret r
  | .ask q k => .ask ⟨i, q⟩ (fun o => Prog.inj i (k o))

/-- **S10.** Injection into the sum preserves soundness. -/
theorem inj_sound {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) {sp : Spec R}
    {p : Prog (Ps i) R} (hp : SoundProg sp p) : SoundProg sp (Prog.inj i p) := by
  have he : ∀ (σ : Strategy (Problems.sum Ps)) (p : Prog (Ps i) R),
      (Prog.inj i p).eval σ = p.eval (fun q => σ ⟨i, q⟩) ∧
      (Prog.inj i p).path σ = (p.path (fun q => σ ⟨i, q⟩)).map (fun q => ⟨i, q⟩) := by
    intro σ p
    induction p with
    | ret r => exact ⟨rfl, rfl⟩
    | ask q k ih =>
      obtain ⟨h1, h2⟩ := ih (σ ⟨i, q⟩)
      exact ⟨h1, by simp only [Prog.inj, Prog.path]; rw [h2]; rfl⟩
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [(he σ p).1] at hneg ⊢
    exact hp.1 _ (fun q a h => hσ _ _ h) hneg
  · rw [(he σ p).1]
    refine hp.2 _ (fun q a h => hσ _ _ h) (fun q hq hn => ?_)
    exact hadm ⟨i, q⟩ (by rw [(he σ p).2]; exact List.mem_map_of_mem hq) hn

end Risch.S0


/-! # Part 2: S1 -/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

universe u

/-! ## E1: D11, final (sign-off moved here from ADR 0034; universe-polymorphic, review M1) -/

structure Lev where
  E : Type
  [fld : Field E]
  [deq : DecidableEq E]
  [cz : CharZero E]
  D : Derivation ℤ E E

attribute [instance] Lev.fld Lev.deq Lev.cz

/-- **E1a.** A realization of a level, in any universe (so that v1's `Realization` is an instance). -/
structure Real (k : Lev) (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L] where
  ρ : k.E →+* L
  deriv : ∀ a, ρ (k.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

structure DiffHom (C L L' : Type u) [Field C] [Field L] [Differential L] [Algebra C L] [Field L']
    [Differential L'] [Algebra C L'] where
  toAlgHom : L →ₐ[C] L'
  deriv : ∀ a, toAlgHom (a′) = (toAlgHom a)′

/-- **E1b.** Transport of a realization along a differential `C`-algebra map onto a field with the same
constants and generated by the image (uses `DiffHom.deriv`: P22's debt). -/
def Real.map {k : Lev} {C L L' : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    [Field L'] [Differential L'] [Algebra C L'] (R : Real k C L) (ι : DiffHom C L L')
    (hconst : ∀ z : L', z′ = 0 → z ∈ Set.range (algebraMap C L'))
    (hgen : IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ)) = ⊤) :
    Real k C L' where
  ρ := ι.toAlgHom.toRingHom.comp R.ρ
  deriv a := by
    show ι.toAlgHom (R.ρ (k.D a)) = (ι.toAlgHom (R.ρ a))′
    rw [R.deriv, ι.deriv]
  const c := by
    rw [← ι.toAlgHom.commutes c, ← ι.deriv, R.const c, map_zero]
  constants := hconst
  gen := hgen

/-- The monomial kinds. `log` and `exp` are signed off here, with instances and controls (`logMono`,
`expMono`, E2c). **`general`'s sign-off is deferred to the stage that uses it** (ADR 0028's
nonlinear monomials), as ADR 0034 deferred D11 to S1 (re-review M2): nothing in S1 uses it. -/
inductive MonoKind (k : Lev) where
  | log (u : k.E) (hu : u ≠ 0)
  | exp (b : k.E)
  | general (η : Polynomial k.E)

structure MonoStep (k : Lev) where
  kind : MonoKind k
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  θ : up.E
  shape : match kind with
    | .log u _ => up.D θ = emb (k.D u / u)
    | .exp b => up.D θ = emb (k.D b) * θ
    | .general η => up.D θ = η.eval₂ emb θ
  transc : ∀ p : Polynomial k.E, p.eval₂ emb θ = 0 → p = 0
  gen : ∀ z : up.E, ∃ p q : Polynomial k.E, q.eval₂ emb θ ≠ 0 ∧ z = p.eval₂ emb θ / q.eval₂ emb θ

def MonoStep.Regular {k : Lev} (s : MonoStep k) : Prop :=
  ∀ a : s.up.E, s.up.D a = 0 → ∃ b : k.E, k.D b = 0 ∧ a = s.emb b

/-- **E1c (P21's debt).** A witness of a new constant refutes regularity. -/
theorem MonoStep.not_regular {k : Lev} (s : MonoStep k) (a : s.up.E) (ha : s.up.D a = 0)
    (hnew : ∀ b : k.E, k.D b = 0 → a ≠ s.emb b) : ¬ s.Regular := by
  intro h
  obtain ⟨b, hb, rfl⟩ := h a ha
  exact hnew b hb rfl

/-- **S13 (now with its hypothesis; proved in the build from ADR 0005's `MO`).** -/
theorem MonoStep.extends {k : Lev} (s : MonoStep k) (hreg : s.Regular) {C L : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type u) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (R' : Real s.up C L'), ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

/-! ## E2: towers as levels -/

/-- **E2a.** The level of a tower: `Lvl n` with the tower's derivation. -/
def towerLev {n : ℕ} (T : Tower n) : Lev := { E := Lvl n, D := T.D }

/-- **E2b.** v1's realizations ARE realizations of the tower's level (and back): S21. -/
def realOfRealization {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : Realization T C L) : Real (towerLev T) C L where
  ρ := R.ρ
  deriv := R.deriv
  const := R.const
  constants z hz := RingHom.mem_range.mp (R.constants z hz)
  gen := R.gen

def realizationOfReal {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : Real (towerLev T) C L) : Realization T C L where
  ρ := R.ρ
  deriv := R.deriv
  const := R.const
  constants z hz := RingHom.mem_range.mpr (R.constants z hz)
  gen := R.gen

/-- **S21.** The two are inverse: D11's `Real` specializes exactly to v1's `Realization`. -/
theorem realization_real_inverse {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] :
    (∀ R : Realization T C L, realizationOfReal (realOfRealization R) = R) ∧
    (∀ R : Real (towerLev T) C L, realOfRealization (realizationOfReal R) = R) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **S22 (goal).** A tower step is a monomial step, regular iff the tower is (given the tower below
is), and its realizations extend (S13). -/
theorem exists_towerMono {n : ℕ} (T : Tower n) (s : Step n) :
    ∃ m : MonoStep (towerLev T), m.up = towerLev (T.snoc s) ∧
      (IsRegularTower T → (m.Regular ↔ IsRegularTower (T.snoc s))) := by
  sorry

/-! ## E2c: D11 non-vacuity (review M1) -/

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide

/-- **A realization of ℚ(x) with d/dx exists** (v1's `exists_realization` + S21's `realOfRealization`). -/
theorem real_base_nonempty :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L),
      Nonempty (Real (towerLev Tower.base) (AlgebraicClosure ℚ) L) := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ :=
    exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
  exact ⟨L, i1, i2, i3, ⟨realOfRealization R⟩⟩

/-- **The identity `DiffHom`.** -/
def DiffHom.id (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L] : DiffHom C L L where
  toAlgHom := AlgHom.id C L
  deriv _ := rfl

/-- `Real.map` along the identity is the realization itself (a `DiffHom` and `Real.map` used). -/
theorem Real.map_id {k : Lev} {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    (R : Real k C L) : (R.map (DiffHom.id C L) R.constants R.gen).ρ = R.ρ := rfl

/-- `Lvl (n+1)` is `Lvl n (t)`: every element is a quotient of polynomials in `t`. -/
theorem lvl_gen {n : ℕ} (z : Lvl (n + 1)) :
    ∃ p q : Polynomial (Lvl n), q.eval₂ Lvl.up (Lvl.t n) ≠ 0 ∧
      z = p.eval₂ Lvl.up (Lvl.t n) / q.eval₂ Lvl.up (Lvl.t n) := by
  let φ : Lvl (n + 1) →+* RatFunc (Lvl n) := Frac.toRFHom
  have hφ : ∀ p : Polynomial (Lvl n), φ (p.eval₂ Lvl.up (Lvl.t n)) =
      algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n)) p := by
    intro p
    rw [Polynomial.hom_eval₂]
    have h1 : φ.comp Lvl.up = RatFunc.C := by
      ext c; exact Frac.toRF_C c
    have h2 : φ (Lvl.t n) = RatFunc.X := Frac.toRF_X
    rw [h1, h2]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
    | monomial k a =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  obtain ⟨p, q, hq, hz⟩ : ∃ p q : Polynomial (Lvl n), q ≠ 0 ∧
      φ z = algebraMap _ (RatFunc (Lvl n)) p / algebraMap _ _ q :=
    ⟨_, _, (φ z).denom_ne_zero, (RatFunc.num_div_denom (φ z)).symm⟩
  have hq' : q.eval₂ Lvl.up (Lvl.t n) ≠ 0 := by
    intro h0
    have := hφ q
    rw [h0, map_zero] at this
    exact hq ((IsFractionRing.injective (Polynomial (Lvl n)) (RatFunc (Lvl n))) (by rw [← this, map_zero]))
  refine ⟨p, q, hq', Frac.toRFHom_injective ?_⟩
  show φ z = φ _
  rw [map_div₀, hφ, hφ, hz]

/-- **A log step of a tower as a `MonoStep`** (S22's log case; the M1 controls use it). -/
def logMono {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) : MonoStep (towerLev T) where
  kind := .log u hu
  up := towerLev (T.snoc (.log u hu))
  emb := Lvl.up
  emb_deriv a := (Tower.D_up T _ a).symm
  θ := Lvl.t n
  shape := Tower.D_log_t T u hu
  transc p hp := by
    letI : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
    by_contra hne
    exact Lvl.transcendental_t n ⟨p, hne, hp⟩
  gen := lvl_gen

/-- A regular tower's log step is a regular `MonoStep`: its constants are rationals, which come
from below. -/
theorem logMono_regular {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u hu))) : (logMono T u hu).Regular := by
  intro a ha
  obtain ⟨q, rfl⟩ := hreg a ha
  refine ⟨(q : Lvl n), ?_, (map_ratCast Lvl.up q).symm⟩
  letI : Differential (Lvl n) := ⟨T.D⟩
  exact QLog.deriv_ratCast (k := Lvl n) q

/-- **Regular control (M1):** `log x` over ℚ(x) is a regular `MonoStep`. -/
theorem logx_mono_regular : (logMono Tower.base x0 x0_ne).Regular :=
  logMono_regular _ _ _ (IsRegularTower.base.snoc_log x0_ne fun v => by
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    rw [hx]; exact Tower.base_D_ne_inv_x v)

/-- The argument `2x` of the second logarithm, at level 1. -/
theorem two_x_ne : Lvl.up (2 * x0) ≠ (0 : Lvl 1) := by
  exact (map_ne_zero _).mpr (mul_ne_zero two_ne_zero x0_ne)

/-- **Irregular control (M1):** `log(2x)` after `log x` is not a regular `MonoStep`: `θ − log x` is
a new constant (`MonoStep.not_regular`, with the witness checked against every lower element). -/
theorem log2x_mono_irregular :
    ¬ (logMono (Tower.base.snoc (.log x0 x0_ne)) (Lvl.up (2 * x0)) two_x_ne).Regular := by
  refine MonoStep.not_regular _ (Lvl.t 1 - Lvl.up (Lvl.t 0) : Lvl 2) ?_ fun b _ hb => ?_
  · show ((Tower.base.snoc (.log x0 x0_ne)).snoc (.log _ two_x_ne)).D
      (Lvl.t 1 - Lvl.up (Lvl.t 0)) = 0
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    have h2 : Tower.base.D (2 * x0) = 2 := by rw [two_mul, map_add, hx]; norm_num
    have hq : (2 : Lvl 0) / (2 * x0) = 1 / x0 := by field_simp [x0_ne]
    rw [map_sub, Tower.D_log_t, Tower.D_up, Tower.D_up, Tower.D_log_t, h2, hx, ← map_div₀, hq,
      sub_self]
  · let b' : Lvl 1 := b
    have hb' : (Lvl.t 1 : Lvl 2) - Lvl.up (Lvl.t 0) = Lvl.up b' := hb
    exact Lvl.t_ne_up (b' + Lvl.t 0) (by rw [map_add, ← hb']; ring)

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)` (Bronstein SI-I Def. 3.4.3,
p.97; via `not_isLogDerivRadical_algebraMap_polynomial`). -/
theorem not_isLogDerivRadical_D_x0 :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsLogDerivRadical (Tower.base.D x0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (Tower.base.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (Tower.base.D x0) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = Frac.toRF (Tower.base.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * Tower.base.D x0) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (Tower.base.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

/-- **An exp step of a tower as a `MonoStep`** (S22's exp case; re-review M2). -/
def expMono {n : ℕ} (T : Tower n) (b : Lvl n) : MonoStep (towerLev T) where
  kind := .exp b
  up := towerLev (T.snoc (.exp b))
  emb := Lvl.up
  emb_deriv a := (Tower.D_up T _ a).symm
  θ := Lvl.t n
  shape := Tower.D_exp_t T b
  transc p hp := by
    letI : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
    by_contra hne
    exact Lvl.transcendental_t n ⟨p, hne, hp⟩
  gen := lvl_gen

/-- A regular tower's exp step is a regular `MonoStep`. -/
theorem expMono_regular {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) : (expMono T b).Regular := by
  intro a ha
  obtain ⟨q, rfl⟩ := hreg a ha
  refine ⟨(q : Lvl n), ?_, (map_ratCast Lvl.up q).symm⟩
  letI : Differential (Lvl n) := ⟨T.D⟩
  exact QLog.deriv_ratCast (k := Lvl n) q

/-- **Regular control (re-review M2):** `eˣ` over ℚ(x) is a regular `MonoStep`. -/
theorem expx_mono_regular : (expMono Tower.base x0).Regular :=
  expMono_regular _ _ (IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x0)

/-- **Irregular control (re-review M2):** `e^{x+1}` after `eˣ` is not a regular `MonoStep`:
`θ / eˣ` is a new constant (`MonoStep.not_regular`, checked against every lower element). -/
theorem expx1_mono_irregular :
    ¬ (expMono (Tower.base.snoc (.exp x0)) (Lvl.up (x0 + 1))).Regular := by
  have ht0 : (Lvl.t 0 : Lvl 1) ≠ 0 := fun h => Lvl.t_ne_up 0 (by rw [h, map_zero])
  have hu : Lvl.up (Lvl.t 0) ≠ (0 : Lvl 2) := (map_ne_zero _).mpr ht0
  refine MonoStep.not_regular _ (Lvl.t 1 / Lvl.up (Lvl.t 0) : Lvl 2) ?_ fun b _ hb => ?_
  · show ((Tower.base.snoc (.exp x0)).snoc (.exp (Lvl.up (x0 + 1)))).D
      (Lvl.t 1 / Lvl.up (Lvl.t 0)) = 0
    have hx : Tower.base.D x0 = 1 := Tower.D_base_x
    have h1 : (Tower.base.snoc (.exp x0)).D (Lvl.up (x0 + 1)) = 1 := by
      rw [Tower.D_up, map_add, hx, Derivation.map_one_eq_zero, add_zero, map_one]
    rw [Derivation.leibniz_div, Tower.D_exp_t, h1, Tower.D_up, Tower.D_exp_t, hx]
    simp [mul_comm]
  · let b' : Lvl 1 := b
    have hb' : (Lvl.t 1 : Lvl 2) / Lvl.up (Lvl.t 0) = Lvl.up b' := hb
    exact Lvl.t_ne_up (b' * Lvl.t 0) (by
      rw [map_mul, ← hb', div_mul_cancel₀ _ hu])

/-! ## E3: the level's question classes (ADR 0034 §6.1's O2, O3, O4, O5; amended in v3, re-review M1) -/

/-- **E3a.** The questions about level `n`: limited integration (O3), the Risch DE (O4, its `m = 1`
form; the parametric form is the build's), integration (O2), and the PLD leaf question (O5).
**`rde` is presented by ℚ-log data** (v3): `rde c hs g'` asks `y′ + g·y = g'` for the coefficient
`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`). -/
inductive LQ (n : ℕ) where
  | li (α η : Lvl n)
  | rde (c : Lvl n) (hs : List (ℚ × Lvl n)) (g' : Lvl n)
  | int (a : Lvl n)
  | pld (η α : Lvl n)
  deriving DecidableEq

/-- The `rde` coefficient of a ℚ-log presentation (a zero `hᵢ` contributes `0′/0 = 0`). -/
def rdeCoeff {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) : Lvl n :=
  T.D c + (hs.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

/-- **The presented coefficient has ℚ-log form** (zero arguments dropped). -/
theorem rdeCoeff_qlog {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm (rdeCoeff T c hs) := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  refine ⟨c, hs.filter (fun p => p.2 ≠ 0), fun p hp => by simpa using (List.mem_filter.mp hp).2, ?_⟩
  unfold rdeCoeff
  congr 1
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    by_cases hp : p.2 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, ih, map_zero, div_zero, mul_zero, zero_add]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, ih]

/-- **Their answers** (v3). Implemented classes (`li`, `rde`, `int`): `some` a solution, checked; or
`none`, the **semantic no**, meaning `Pess` and NEVER accepted by the checker. The leaf `pld` has
both (a negative is the library oracle's `no`, re-checked by recomputation, D12).
**The passed-through-no rules** (re-review M1):
1. implementations never return `.ans none` (its `chk` is false, so it would be passed through and
   cited); their negatives stay explicit `.no` under `ImplSound`;
2. trees and continuations treat a passed-through semantic no (`some none`, from a correct
   strategy) as negative, as they treat `none` (see `spec`). -/
abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
  | .li _ _ => Option (Lvl n × Lvl n)
  | .rde _ _ _ => Option (Lvl n)
  | .int a => Option (TowerIntegralCert T a)
  | .pld _ _ => ExpLogDerivAns (Lvl n)

/-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
model `MO C n` (no realization appears). `pld` is in the tower's own data. -/
def LPess {n : ℕ} (T : Tower n) : LQ n → Prop
  | .li α η => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η
  | .rde c hs g' => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n (rdeCoeff T c hs) * y = emb C n g'
  | .int a => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α

/-- **E3b. Meanings** (ADR 0034 §6.3: positive meanings stated before any completeness claim, in
the tower's own data, exactly what the checkers decide; `checkTowerIntegral_sound_gen` carries
`int`'s to every realization). The semantic no means `Pess` (v3). -/
def LOk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Prop
  | .li α η, some (b, c) => T.D c = 0 ∧ α = T.D b + c * η
  | .rde c hs g', some y => T.D y + rdeCoeff T c hs * y = g'
  | .int a, some c => checkTowerIntegral T a c = true
  | .li α η, none => LPess.{u} T (.li α η)
  | .rde c hs g', none => LPess.{u} T (.rde c hs g')
  | .int a, none => LPess.{u} T (.int a)
  | .pld η α, .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | .pld η α, .no => IsRegularTower T →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α)
  | .pld _ _, .undecided => False

def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
  | .li α η, some (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
  | .rde c hs g', some y => decide (T.D y + rdeCoeff T c hs * y = g')
  | .int a, some c => checkTowerIntegral T a c
  | .li _ _, none => false
  | .rde _ _ _, none => false
  | .int _, none => false
  | .pld η α, .yes m z => decide (z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z)
  | .pld η α, .no => match combFam T η α with | .no => true | _ => false
  | .pld _ _, .undecided => false

/-- **E3d.** The level's question class. -/
def levelClass {n : ℕ} (T : Tower n) : Problems where
  Q := LQ n
  A := LA T
  Ok := LOk.{u} T
  chk := LChk T
  chk_sound := by
    intro q a h
    cases q with
    | li α η =>
      rcases a with _ | ⟨b, c⟩
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | rde c hs g' =>
      rcases a with _ | y
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | int x =>
      rcases a with _ | c
      · cases h
      · exact h
    | pld η α =>
      cases a with
      | yes m z => simp only [LChk, decide_eq_true_eq] at h; exact h
      | no =>
        intro hreg hη
        have hc := combFam_correct T hreg η α hη
        dsimp only at hc
        cases hcf : combFam T η α with
        | no => rw [hcf] at hc; exact hc
        | yes m z => simp [LChk, hcf] at h
        | undecided => simp [LChk, hcf] at h
      | undecided => cases h
  Pess := LPess.{u} T

/-! ## E4: the per-level implementation contract (what the build provides) -/

/-- The empty class (below level 0). -/
def emptyClass : Problems where
  Q := Empty
  A := fun e => e.elim
  Ok := fun e => e.elim
  chk := fun e => e.elim
  chk_sound := fun e => e.elim
  Pess := fun e => e.elim

/-- **E4a. `LevelImpl`.** For every regular tower step `T.snoc s`, an implementation of the step's
level questions by programs over the level below; and of level 0's by computation. The fields
are S1's per-implementation obligations (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are
always `open` (passed through to the oracle): they are the leaves, at level 0 too (review L1).
`LevelImpl` is the contract SOUNDNESS needs (S24 holds for every `LevelImpl`). The never-`unknown`
and verdict statements (S23, S25, S26) need more, and are stated for `P11bLevel` (E5g, review
H1): implementations whose trees refine the P11b provenance bodies and ask only ℚ-log `pld`
questions. -/
structure LevelImpl where
  base : Impl emptyClass (levelClass.{u} Tower.base)
  step : ∀ {n : ℕ} (T : Tower n) (s : Step n), Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  base_sound : ImplSound base
  step_sound : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplSound (step T s)
  base_exact : ImplExact base
  step_exact : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplExact (step T s)
  base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, (base q).eval σ ≠ .open_
  step_decides : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
      ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (step T s q) →
        (∃ a, (step T s q).eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨
          (step T s q).eval σ = .no
  pld_open : ∀ {n} (T : Tower n) (s : Step n) η α σ, (step T s (LQ.pld η α)).eval σ = .open_
  base_pld_open : ∀ η α σ, (base (LQ.pld η α)).eval σ = .open_

/-! ## E5: the composed class and the specification program -/

/-- **E5a.** Everything below level `n`: every lower level's class, nested by `Problems.plus`. -/
def CompBelow : {n : ℕ} → Tower n → Problems
  | 0, .base => emptyClass
  | _, .snoc T _ => Problems.plus (CompBelow T) (levelClass.{u} T)

/-- **E5b.** The composed implementation of a level's questions over everything below
(S0's `flatten`, iterated; `implSound_comp` and `flatten_complete` compose its obligations). -/
def implComp (L : LevelImpl.{u}) : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{u} T) (levelClass.{u} T)
  | 0, .base => L.base
  | _, .snoc T s => fun q => flatten (implComp L T) (L.step T s q)

/-- **E5c. The composed class** of `T` (ADR 0034 §4.1's `Comp T`): citations range over it. -/
abbrev Comp {n : ℕ} (T : Tower n) : Problems := Problems.plus (CompBelow.{u} T) (levelClass.{u} T)

/-- **E5d. The specification program** for `∫ f` on `T`: the tower check (data-level
`invalidTower`), then the level question `int f`, flattened through every level below. -/
def spec (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Prog (Comp.{u} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  match checkTower T with
  | .relation w => .ret (.invalid w)
  | _ => flatten (implComp L T) (.ask (LQ.int f) fun o => match o with
      | some (some c) => .ret (.pos c)
      | some none => .ret .neg   -- a passed-through semantic no is negative (rule 2, E3)
      | none => .ret .neg)

/-- **E5e. The library oracle:** the deterministic `combFam` answers `pld` questions (the leaves);
nothing else is asked of an oracle (every other question is implemented). -/
def levelOracle {n : ℕ} (T : Tower n) : Oracle (levelClass.{u} T) := fun q => match q with
  | .pld η α => some (combFam T η α)
  | _ => none

def oracleBelow : {n : ℕ} → (T : Tower n) → Oracle (CompBelow.{u} T)
  | 0, .base => fun e => e.elim
  | _, .snoc T _ => fun q => match q with
    | .inl q => oracleBelow T q
    | .inr q => levelOracle T q

def libOracle {n : ℕ} (T : Tower n) : Oracle (Comp.{u} T) := fun q => match q with
  | .inl q => oracleBelow T q
  | .inr q => levelOracle T q

/-- **E5f. The specification's answer** (review M4: for proofs and M5's measurement only, NOT an
entry point). S0's report of the specification program under the library oracle. The user-facing
run stays `risch`, proved to refine this tree on verdicts (S23); ARCHITECTURE v2 §2.7's decision
("`Prog` is not adopted as the executable representation") stands. `noncomputable` keeps it out
of compiled code; M5's harness evaluates a test-local copy, checked equal by `rfl`. -/
noncomputable def specAnswer (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{u} T).Q Unit :=
  report (libOracle T) (spec L T f)

/-! ## E5g: the concrete implementation's interface (review H1) -/

/-- The ℚ-log shape of a `pld` question at level `T` (`b1At_qlog`'s precondition: `η = Db`, `α` of
ℚ-log form). Other questions are unconstrained. -/
def QLogQ {n : ℕ} (T : Tower n) : LQ n → Prop
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ∃ b, η = T.D b ∧ QLog.IsQLogForm α
  | _ => True

/-- Outcome kinds, to compare a composed implementation with a library procedure. -/
def ioutKind {A : Type} : IOut A → Option Bool
  | .ans _ => some true
  | .no => some false
  | .open_ => none

/-- The library's outcome on a level question, with the library oracle `combFam`: `int` by
`runUW`, `li` by the drivers' LimitedIntegrate, `rde` by `rdeFromParam`; `pld` is a leaf (`none`:
never implemented). -/
def libKind {n : ℕ} (T : Tower n) : LQ n → Option Bool
  | .int a => match runUW combFam T a with
    | .int .. => some true
    | .no => some false
    | _ => none
  | .li α η => match (drvs combFam T).li α η with
    | some (.sol _ _, _) => some true
    | some (.no, _) => some false
    | _ => none
  | .rde c hs g' => match rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' with
    | .sol _ => some true
    | .no => some false
    | _ => none
  | .pld _ _ => none

/-- **E5g. `P11bLevel`: the concrete implementation's interface** (review H1). A `LevelImpl`
whose trees
- **ask only ℚ-log `pld` questions** (`step_qlog`: the per-step analogue of K1-S `runUW_qlog`,
  proved in the build from the site lemmas, as `runUW_qlog_all` is), and
- **refine the P11b provenance bodies** (`refines`: under the library oracle, every level question's
  composed tree has the library's outcome; the build proves it from each body's `Refines` lemma
  (D7, the pilots' `eval_eq`) by `eval_flatten`, level by level).

The build provides one, `p11bLevel`, whose trees are the P11b bodies'. S23, S25 and S26 are stated
for every `P11bLevel`, so they use nothing of `p11bLevel` beyond these fields; until M3 delivers it
they are statements about an interface with no instance yet (re-review L4; triggers 4 and 6 guard
its construction). `step_qlog` is over CHECKED strategies (re-review L1), all S26 needs. -/
structure P11bLevel extends LevelImpl.{u} where
  step_qlog : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
    ∀ q (σ : Strategy (levelClass.{u} T)), Checked σ → ∀ q' ∈ (step T s q).path σ, QLogQ T q'
  refines : ∀ {n} (T : Tower n), IsRegularTower T → ∀ q : LQ n,
    ioutKind ((implComp toLevelImpl T q).eval (stratOf (oracleBelow T))) = libKind T q

/-! ## E6: S1's statements (goals for the build) -/

/-- Verdicts, to compare runs whose certificates may differ (ADR 0034 §2.1–2.5's decision). -/
def verdictA {Cert W Q R : Type} : Answer Cert W Q R → Option Bool
  | .integral _ => some true
  | .notElementary => some false
  | _ => none

def verdictR {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Option Bool
  | .integral _ _ => some true
  | .notElementary => some false
  | _ => none

/-- **S23 (goal; `risch` refines the specification on verdicts).** For the concrete implementation
(any `P11bLevel`, review H1), `risch`'s verdict is the specification's. Through `runUW`'s dispatch
this covers P10 (`runX`, log towers) and P11a (`runUcoreWith`) behind verdict equalities. **Proof
route (i)** (re-review L3): `refines` at `int f` plus S26 (no cited question), with
`risch_eq_rischB` on regular towers; on an irregular one both answer `invalidTower`
(`checkTower_ne_failed`). (The semantic route through a realization is not used: `exists_realization`
gives one in `Type`, while this statement is universe-polymorphic.) Its instance, `p11bLevel`, is an
M3 deliverable (re-review L4). -/
theorem risch_verdict_eq_spec (L : P11bLevel.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    verdictR (risch T f) = verdictA (specAnswer L.toLevelImpl T f) := by
  sorry

/-- **S24 (goal; soundness, for EVERY `LevelImpl`).** Every answer holds in every realization:
`integral` as its certificate's identity, `notElementary` as non-elementarity with any constants,
`invalidTower` as the data-level `¬ IsRegularTower T`, `unknown` through the cited questions'
`Pess`. -/
theorem specAnswer_sound (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (specAnswer L T f).Holds (fun c => checkTowerIntegral T f c = true)
      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T)
      (Comp.{u} T).Pess := by
  sorry

/-- **S26 (goal; never `unknown`, v1's `risch_ne_unknown` carried over), for the concrete
implementation.** From `step_qlog` + K1-B3 `b1At_qlog` + `combFam_decides` (no `pld` question is
left undecided), `step_decides` + S20 `no_passthrough` (no implemented question is passed
through), and `refines` at `int f` (`runUW combFam` never `undecided` on a regular tower:
E8's `not_cited_of_qlog`). False for an arbitrary `LevelImpl` (review H1). -/
theorem specAnswer_ne_unknown (L : P11bLevel.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    ∀ qs, specAnswer L.toLevelImpl T f ≠ .unknown qs := by
  sorry

/-- **S25 (PROVED from S26; ADR 0034's S14 instantiated: `integrate_unknown_iff` for S1).** The
review's `S25.lean`: the hypothesis contradicts S26, so the iff holds vacuously in S1. ADR 0034's
S8/S14 apply as signed off in any case: `OkComplete (Comp T)` is S28 (E9), so amendment A is not
needed (v3, re-review M1). -/
theorem specAnswer_unknown_iff (L : P11bLevel.{u}) {n : ℕ} (T : Tower n) (f : Lvl n)
    {qs : List (Comp.{u} T).Q} (h : specAnswer L.toLevelImpl T f = .unknown qs) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec L.toLevelImpl T f) →
        ∃ c, (spec L.toLevelImpl T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q) ∧
        ∃ c, (spec L.toLevelImpl T f).eval τ = .pos c) :=
  absurd h (specAnswer_ne_unknown L T f qs)

/-! ## E3e: statement-level controls (moved from the tests: the failure-site table cites them) -/

/-- Checker soundness, as a named lemma (`levelClass`'s field). -/
theorem LChk_sound {n : ℕ} (T : Tower n) (q : LQ n) (a : LA T q) (h : LChk T q a = true) :
    LOk.{0} T q a :=
  (levelClass.{0} T).chk_sound q a h

/-- `Real.map`'s embedding is the composite (P22's debt: its `deriv` field uses `DiffHom.deriv`). -/
theorem Real.map_ρ {k : Lev} {C L L' : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    [Field L'] [Differential L'] [Algebra C L'] (R : Real k C L) (ι : DiffHom C L L') (h1 h2) :
    (R.map ι h1 h2).ρ = ι.toAlgHom.toRingHom.comp R.ρ := rfl

/-- **Pess fails** where a solution exists (item 13: a question where `Pess` fails). -/
theorem rde_pess_fails : ¬ LPess.{0} Tower.base (.rde 0 [] 1) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  letI : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine ⟨emb (AlgebraicClosure ℚ) 0 x0, ?_⟩
  show MD _ Tower.base (emb _ 0 x0) + _ = _
  rw [← emb_D, Tower.D_base_x]; simp [rdeCoeff]

theorem pld_pess_fails : ¬ LPess.{0} Tower.base (.pld 1 1) := by
  intro h
  apply h
  exact ⟨1, 1, one_ne_zero, by simp⟩

/-- **Pess fails** for `li` and `int` too (review M3): `1 = x′ + 0·0`; `∫ 1 = x`. -/
theorem li_pess_fails : ¬ LPess.{0} Tower.base (.li 1 0) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  letI : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine ⟨emb (AlgebraicClosure ℚ) 0 x0, 0, map_zero _, ?_⟩
  show _ = MD _ Tower.base (emb _ 0 x0) + _
  rw [← emb_D, Tower.D_base_x]; simp

theorem int_pess_fails : ¬ LPess.{0} Tower.base (.int 1) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  letI : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine (hasElementaryIntegral_of_eq_deriv (v := emb (AlgebraicClosure ℚ) 0 x0) ?_).anyConstants
  show MD _ Tower.base (emb _ 0 x0) = _
  rw [← emb_D, Tower.D_base_x]

/-- **The semantic no is not trivially true** (v3): on a solvable question it is false, for each
implemented class, so a correct strategy cannot answer `none` there. -/
theorem semantic_no_not_ok :
    ¬ LOk.{0} Tower.base (.li 1 0) none ∧ ¬ LOk.{0} Tower.base (.rde 0 [] 1) none ∧
      ¬ LOk.{0} Tower.base (.int 1) none :=
  ⟨li_pess_fails, rde_pess_fails, int_pess_fails⟩

/-- **Realization control:** no realization of level 0 sends `x` to a constant (`deriv`). -/
theorem real_x_not_const {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    (R : Real (towerLev Tower.base) C L) : (R.ρ x0)′ = 1 := by
  have h := R.deriv x0
  have hx : (towerLev Tower.base).D x0 = 1 := Tower.D_base_x
  rw [hx, map_one] at h
  exact h.symm

/-- **`real_x_not_const` is not vacuous** (review M1): a realization of level 0 exists, and it sends
`x` to an element with derivative `1`. -/
theorem real_x_not_const_nonvacuous :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (R : Real (towerLev Tower.base) (AlgebraicClosure ℚ) L), (R.ρ x0)′ = 1 := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ := real_base_nonempty
  exact ⟨L, i1, i2, i3, R, real_x_not_const R⟩


/-! ## E7: decisiveness in the correct-answer form, and non-vacuity from leaves (S1 finding) -/

/-- **E7a.** ADR 0034's `ImplDecides` quantifies over CHECKED lower strategies. The iff's
strategies are only CORRECT (a correct leaf `no` may fail the recomputing checker), so S1 needs
decisiveness over correct strategies too. -/
def ImplDecidesC {P₀ P₁ : Problems} (impl : Impl P₀ P₁) (leaf : P₁.Q → Prop) : Prop :=
  ∀ q, ¬ leaf q → ∀ σ : Strategy P₀, Correct σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.Ok q a) ∨ (impl q).eval σ = .no

/-- **S27 (OPTIONAL goal; review H2: kept as an S1 lemma, not a route S1 needs).** If every LEAF
(`pld`) question has a true answer and every implementation decides over CORRECT strategies
(`ImplDecidesC`, now a hypothesis: review H2 (a)), a correct strategy decisive on the
specification program's path exists, agreeing with the library oracle's checked answers. With S28
(E9) ADR 0034's S9 gives such a strategy directly; S27 is kept only as the leaf-only variant. -/
theorem exists_decisive_correct_leaves (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n)
    (hleaf : ∀ {m} (T' : Tower m) η α, ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a)
    (hdecB : ImplDecidesC L.base (fun q => ∃ η α, q = LQ.pld η α))
    (hdecC : ∀ {m} (T' : Tower m) (s : Step m), IsRegularTower (T'.snoc s) →
      ImplDecidesC (L.step T' s) (fun q => ∃ η α, q = LQ.pld η α)) :
    ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ DecisiveOn τ (spec L T f) ∧
      ∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q := by
  sorry

/-- The leaf hypothesis of S27 holds: every `pld` question has a true answer (excluded middle). -/
theorem pld_okComplete {m : ℕ} (T' : Tower m) (η α : Lvl m) :
    ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a := by
  classical
  letI : Differential (Lvl m) := ⟨T'.D⟩
  by_cases h : IsExpLogDerivElt η α
  · obtain ⟨k, z, hz, he⟩ := h
    exact ⟨.yes k z, hz, he⟩
  · exact ⟨.no, fun _ _ => h⟩

/-! ## E8: route (d), checked (review H2 (d)): v1's procedure specs give the descent lemma

For each implemented class on a regular tower: a solution in the tower's own data `Lvl n`, or none
in ANY model `MO C n` (exactly `LPess`). From v1's signed-off procedure specs with the library
oracle `combFam`; `rde` only for a ℚ-log coefficient (`DrvQ`'s first clause assumes it). -/

section RouteD
open Risch.QLog

/-- The key step: on a regular tower, `combFam` leaves no ℚ-log question undecided, so a cited
ℚ-log question is impossible (K1-B3 `b1At_qlog` + `combFam_decides`). -/
theorem not_cited_of_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : PLDQ T)
    (hq : q.QLog) : ¬ CitedBy combFam q := by
  intro hc
  have hreg' := isRegularTower_prefix T hreg q.j (by have := q.hj; omega)
  have hb := b1At_qlog _ hreg' q.b q.α hq
  exact (combFam_decides _ _ _).2 (Or.inr hb) hc

/-- **`int`: descent from v1.** -/
theorem int_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (a : Lvl n) :
    (∃ c : TowerIntegralCert T a, checkTowerIntegral T a c = true) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a) := by
  cases h : runUW combFam T a with
  | int v logs roots => exact .inl ⟨_, runUW_int_check combFam T a v logs roots h⟩
  | no => exact .inr fun C _ _ _ => runUW_no C combFam combFam_correct T hreg a h
  | undecided qs =>
    exfalso
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
      (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct T hreg a qs h).1
    exact not_cited_of_qlog T hreg q (runUW_qlog_all combFam T hreg a qs h q hq)
      (runUW_cited combFam T a qs h q hq)
  | internalError => exact absurd h (runUW_total combFam combFam_correct T hreg a).1
  | notYetImplemented => exact absurd h (runUW_total combFam combFam_correct T hreg a).2

/-- **`li`: descent from v1** (its questions are ℚ-log unconditionally, `drvs_qlog`). -/
theorem li_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α η : Lvl n) :
    (∃ b c : Lvl n, T.D c = 0 ∧ α = T.D b + c * η) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η := by
  obtain ⟨r, qs, hli, hr⟩ := drvs_li_total combFam combFam_correct T hreg α η
  have hnil : ∀ q ∈ qs, False := fun q hq =>
    not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).2.1 α η r qs hli q hq)
      ((drvs_allCited combFam T).2.1 α η r qs hli q hq)
  cases r with
  | sol b c =>
    left
    have := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg α η
    rw [hli] at this
    exact ⟨b, c, this⟩
  | no =>
    right
    intro C _ _ _
    have := drvs_li_spec C combFam combFam_correct T hreg α η
    rw [hli] at this
    exact this (fun q hq => (hnil q hq).elim)
  | fail => exact absurd rfl hr

/-- **`rde`: descent from v1 only for a ℚ-log coefficient** (`DrvQ`'s first clause assumes it). -/
theorem rde_descent_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (g g' : Lvl n)
    (hg : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    (∃ y : Lvl n, T.D y + g * y = g') ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g' := by
  have hspec := fun (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] =>
    rdeFromParam_spec T hreg C (drvs combFam T).param
      (drvs_spec C combFam combFam_correct T hreg).1 g g'
  cases h : rdeFromParam (drvs combFam T).param g g' with
  | sol y =>
    have := rdeFromParam_spec T hreg (AlgebraicClosure ℚ) (drvs combFam T).param
      (drvs_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg).1 g g'
    rw [h] at this; exact .inl ⟨y, this⟩
  | no => exact .inr fun C _ _ _ => by have := hspec C; rw [h] at this; exact this
  | undecided qs =>
    exfalso
    obtain ⟨hne, a, ha⟩ := rdeFromParam_qs _ g g' qs h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    exact not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).1 g 1 ![g'] a qs hg ha q hq)
      ((drvs_allCited combFam T).1 g 1 ![g'] a qs ha q hq)
  | err =>
    exact absurd h (rdeFromParam_ne_err _ g g'
      (drvs_param_ne_none combFam combFam_correct T hreg g ![g']))

end RouteD

/-! ## E9: `OkComplete (Comp T)` on regular towers (v3; re-review M1) -/

/-- **Every level question has a true answer on a regular tower**, from route (d) (E8) and the
semantic no (E3): ADR 0034's S8 and S14 then apply as signed off, with no amendment. -/
theorem levelClass_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (levelClass.{u} T) := by
  intro q
  cases q with
  | li α η =>
    rcases li_descent.{u} T hreg α η with ⟨b, c, hc, he⟩ | h
    · exact ⟨some (b, c), hc, he⟩
    · exact ⟨none, h⟩
  | rde c hs g' =>
    rcases rde_descent_qlog.{u} T hreg (rdeCoeff T c hs) g' (rdeCoeff_qlog T c hs) with
      ⟨y, hy⟩ | h
    · exact ⟨some y, hy⟩
    · exact ⟨none, h⟩
  | int a =>
    rcases int_descent.{u} T hreg a with ⟨c, hc⟩ | h
    · exact ⟨some c, hc⟩
    · exact ⟨none, h⟩
  | pld η α => exact pld_okComplete T η α

theorem okComplete_plus {P₀ P₁ : Problems} (h₀ : OkComplete P₀) (h₁ : OkComplete P₁) :
    OkComplete (Problems.plus P₀ P₁) := by
  intro q
  cases q with
  | inl q => exact h₀ q
  | inr q => exact h₁ q

theorem compBelow_okComplete : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    OkComplete (CompBelow.{u} T)
  | 0, .base, _ => fun e => e.elim
  | _, .snoc T _, hreg =>
    okComplete_plus (compBelow_okComplete T hreg.of_snoc) (levelClass_okComplete T hreg.of_snoc)

/-- **S28 (`OkComplete (Comp T)` on regular towers; ADR 0034 §4.1 obligation 2, met as signed
off).** -/
theorem comp_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (Comp.{u} T) :=
  okComplete_plus (compBelow_okComplete T hreg) (levelClass_okComplete T hreg)

end Risch.S1
```

## Appendix B: `Tests.lean`

```lean

/-! # S1 tests (Appendix B): sanity tests, controls, and the "Pess fails" cases -/
namespace Risch.S1.T
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.B1
open scoped Differential


/-- `ℚ(x)(log x)` and `ℚ(x)(eˣ)`. -/
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)

-- E2 sanity (towers as levels): `x′ = 1`, constants have derivative 0, `(log x)′ = 1/x`, `(eˣ)′ = eˣ`
#guard (towerLev Tower.base).D x0 == 1
#guard (towerLev Tower.base).D (5 : Lvl 0) == 0
#guard (towerLev Tlog).D (LvlK.t 0) == LvlK.up (1 / x0)
#guard (towerLev Texp).D (LvlK.t 0) == LvlK.t 0
-- a non-constant: `x` is not a constant of level 0
#guard (towerLev Tower.base).D x0 != 0

-- E3 checkers: honest positives accepted, wrong positives rejected (item 12/13 controls)
#guard LChk Tower.base (.rde 0 [] 1) (some x0)                      -- y = x solves y′ = 1
#guard !LChk Tower.base (.rde 0 [] 1) (some 1)                     -- y = 1 does not
#guard LChk Tower.base (.rde x0 [] (x0 + 1)) (some x0)            -- g = x′ = 1: y = x solves y′ + y = x + 1
#guard !LChk Tower.base (.rde x0 [] 1) (some x0)                     -- but not y′ + y = 1 (g matters)
#guard LChk Tower.base (.li 1 0) (some (x0, 0))         -- 1 = (x)′ + 0·0
#guard !LChk Tower.base (.li 1 0) (some (0, 0))
#guard !LChk Tower.base (.li 1 1) (some (0, x0))         -- c = x is not a constant
#guard !LChk Tower.base (.li x0 1) (some (0, x0))        -- x = 0′ + x·1 holds, but c = x is not constant
#guard LChk Tower.base (.int 1) (some { v := x0, logs := [], roots := [] })
#guard !LChk Tower.base (.int 1) (some { v := 1, logs := [], roots := [] })
#guard LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 1)          -- 1 = 1·1 + (1)′/1
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 2 1)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.undecided
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 0)          -- `z = 0` rejected (the identity alone holds)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.no                 -- a `no` the oracle did not give (it says yes 1)
#guard LChk Tower.base (.int 0) (some { v := 0, logs := [], roots := [] })
#guard !LChk Tower.base (.int 1) (some { v := x0, logs := [((1 : ℚ), (0 : Lvl 0))], roots := [] })  -- a zero log argument

-- E3 (v3): the semantic no is never accepted, for each implemented class (rule 1: an implementation
-- returning `.ans none` would be passed through and cited, never trusted)
#guard !LChk Tower.base (.li 1 0) none
#guard !LChk Tower.base (.rde 0 [] (1 / x0)) none
#guard !LChk Tower.base (.int 1) none
-- the ℚ-log presentation: `rdeCoeff` computes the coefficient (`x′ + 2·x′/x = 1 + 2/x`), and a zero
-- `hᵢ` contributes nothing
#guard rdeCoeff Tower.base x0 [(2, x0)] == 1 + 2 / x0
#guard rdeCoeff Tower.base 0 [(5, 0)] == 0
#guard libKind Tower.base (.rde x0 [(-1, x0)] x0) == some true     -- y′ + (1 − 1/x)·y = x: y = x
#guard LChk Tower.base (.rde x0 [(-1, x0)] x0) (some x0)
#guard !LChk Tower.base (.rde x0 [] x0) (some x0)                  -- the log term matters

-- E5g: the refinement target `libKind` (the library's outcomes, with `combFam`): both outcomes
-- occur for each implemented class, so `P11bLevel.refines` is not satisfied by a constant (item 12)
#guard libKind Tower.base (.int 1) == some true                     -- ∫ 1 = x
#guard libKind Texp (.int (LvlK.t 0 * LvlK.up x0)) == some true    -- ∫ x eˣ = (x − 1) eˣ
#guard libKind Texp (.int (LvlK.t 0 / LvlK.up x0)) == some false   -- ∫ eˣ/x is not elementary
#guard libKind Tower.base (.li 1 0) == some true                    -- 1 = x′ + c·0
#guard libKind Tower.base (.li (1 / x0) 1) == some false            -- 1/x = b′ + c: no
#guard libKind Tower.base (.rde 0 [] 1) == some true                   -- y′ = 1: y = x
#guard libKind Tower.base (.rde 0 [] (1 / x0)) == some false           -- y′ = 1/x: no y in ℚ(x)
#guard libKind Tower.base (.pld 1 1) == none                        -- a leaf: never implemented

/-- **Irregular control (ADR 0034's `irregular_real`, at D11's final universe-polymorphic `Real`):**
an irregular level has a realization; `invalidTower` stays data-level. -/
noncomputable def kConst : Lev :=
  letI : DecidableEq (RatFunc ℚ) := Classical.decEq _
  { E := RatFunc ℚ, D := 0 }

abbrev C0 := AlgebraicClosure (RatFunc ℚ)

theorem irregular_real :
    letI : Differential C0 := ⟨0⟩
    Nonempty (Real kConst C0 C0) ∧
      ∃ a : kConst.E, kConst.D a = 0 ∧ ∀ q : ℚ, a ≠ RatFunc.C q := by
  letI : Differential C0 := ⟨0⟩
  refine ⟨⟨Real.mk (algebraMap (RatFunc ℚ) C0) ?_ ?_ ?_ ?_⟩, ⟨RatFunc.X, rfl, fun q h => ?_⟩⟩
  · intro a
    change algebraMap (RatFunc ℚ) C0 0 = 0
    exact map_zero _
  · intro c; rfl
  · intro z _; exact ⟨z, rfl⟩
  · refine eq_top_iff.mpr (fun x _ => ?_)
    exact IntermediateField.algebraMap_mem _ x
  · have := congrArg RatFunc.intDegree h
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact one_ne_zero this

end Risch.S1.T
```

## 13. Amendment B (signed off by the lead, 2026-11-16, on draft v3): the `prde` and `ld` classes

**Status:** **signed off by the lead (2026-11-16) on draft v3**, under the condition in the lead's
re-review instruction (§13.1c): the only definition changes after the re-review are the two
`P11bLevel` fields' added hypothesis (and `libKind`'s `prde`/`ld` cases, from v2). Checked by
`diff` against v2's `AmendB.lean` (§13.9). Branch `adr36-amendB`. v1 (`e82f11c`) was reviewed
(`notes/reviews/2026-11-16-adr36B.md`); v2 (`931b166`) applied the lead's resolutions (§13.1b,
§13.8) and was re-reviewed (`notes/reviews/2026-11-16-adr36Bv2.md`); v3 applies the lead's
resolutions of the re-review (§13.1c, §13.9). E3's amendment enters M1's
`Risch/Spec/Tower/Classes.lean` and `Descent.lean` before M2; E4–E5g's at M3. Draft Lean: `~/scratch/adr36/amendB/AmendB.lean`
(Appendix C.1) and `T.lean` (Appendix C.2), compiled against M1's library (`~/scratch/wt-s1build`,
`ab40330`, whose `Risch/` equals `main`'s). v1's and v2's files are kept in
`~/scratch/adr36/amendB/v1/` and `v2/`.

### 13.1 The lead's instruction (2026-11-16)

> Draft amendment B as an ADR 0036 section (prde and ld classes in the D12 recomputation template;
> S28 extended via drvs_param_ne_none, drvs_qlog and drvs_allCited; canonical answers for rule 9c
> (a)), with its tests and controls, and stop for a short targeted review.

### 13.1b The lead's resolutions of the review (2026-11-16)

> - H1: ld checked like pld (option a): yes accepted semantically (decide (z ≠ 0 ∧ α = T.D z / z)),
>   no by recomputation (ldLib = some .no), none rejected; LOk ld (some (yes z)) unconditional; ld's
>   yes under rule 9c (a′). For prde: keep recomputation, and record the value-level step_decides
>   obligation (each tree equals prdeLib under every checked σ) in M3's scope and estimate, with a
>   stop trigger if unprovable; option (c) only if that trigger fires.
> - M1: the compiled none fix (Fix.lean) for prde and ld; restate BM3's note; add Z3 with the same
>   note.
> - M2: state step_qlog for prde/ld as "coefficients are a function of the question"
>   (answer-independent), covering correct strategies.
> - M3: libKind's prde/ld cases (a definition change for sign-off); state that prde and ld are
>   implemented questions (base_decides / step_decides apply; base produces prdeLib/ldLib); compile
>   QLogQ's new cases now.
> - L1 (record the degenerate implementation and how provenance is ensured), L2 (the level-1
>   forgery, the ansCheckX #guard, the rescaled-basis control as permanent tests), L3 (note the
>   check cost for M5).

### 13.1c The lead's resolutions of the re-review (2026-11-16)

> Amendment B re-review: copy ~/scratch/review-adr36Bv2/REPORT.md verbatim into notes/reviews/
> with the provenance check. Then:
> - H1: add QLogQ (T.snoc s) q → to step_qlog and step_qlog_coeff; BP14 (the hypothesis dropped)
>   with M3's debt note; the spy #guard (Probe5.lean) as a permanent test.
> - L1: add pld_undecided_unanswerable (Lemma.lean) to C.1 with its statement; reduce trigger 8
>   to its first bullet.
> - L2: cite drvs_qlog's base case and drvs_param_ne_none / logDeriv3_ne_none for obligation 4.
> - L3: a cumulative trigger for M3 at 3,500 lines (with S1's total trigger at 11,300).
>
> Re-run the checklist. If the only definition changes are the two fields' added hypothesis and
> libKind's prde/ld cases, record amendment B as signed off by the lead, merge it (docs-only,
> under the lock), apply it to M1's Classes and Descent files, and start M2 with coreG, under the
> per-body and cumulative triggers.

### 13.2 The gap

M2 builds trees for the P11b bodies. Their questions to the level below include two that E3 lacks:
- **the parametric Risch DE:** `coreG`, `expRounds` and `primRounds` call `below b M rhs`, answered by
  a `ParamRdeAns` basis (P11b's `BelowP`);
- **the log-derivative question:** `paramPrimX0` calls `ld α` (`logDeriv3`).

ADR 0036 said "the parametric form is the build's". Adding a class to `levelClass` is a definition
change, so it comes here for sign-off.

**Why `prde` is checked by recomputation (D12).** A parametric answer means "passes the check and
**spans** every solution, in every model". A checker cannot verify spanning from the answer:
- Appendix C.2's level-0 forgery `forged` passes `Check` (`forged_checks`) but does not span
  (`forged_not_means`);
- v2's level-1 forgery `forged1` (the basis for `y′ = c/x` over `ℚ(x)(log x)` with the `log x`
  element dropped) does the same (`ansCheckX` `#guard`, `forged1_not_means`).

So the `prde` checker accepts **exactly the library's answer**, as `pld`'s `no` is checked. Its
answers are canonical, which is rule 9c's form (a).

**Why `ld` is split (v2, review H1).** v1 recomputed `ld` too. But `ld` is an implemented question,
so `step_decides` needs every tree to give a checked answer under every checked lower strategy.
At an exp level, `logDeriv3` builds its `yes` from the leaf answer's `w`, which `pld`'s checker
accepts for any correct `w`. A checked strategy with `w ↦ 2w` therefore gives a correct `yes` that
v1 rejected (the review's control, now permanent in C.2: `orc2`). v2 checks `ld` as `pld` is checked:
- **`yes z`** semantically: `decide (z ≠ 0 ∧ α = T.D z / z)`, any correct `z` (rule 9c (a′));
- **`no`** by recomputation: `ldLib T α = some .no` (canonical);
- **`none`** never.

`ld`'s meaning is ℚ-log-conditional for `no` and `none` only: every `z′/z` has ℚ-log form, so a
`yes` needs no condition.

### 13.3 The definitions (Appendix C.1; changes to E3, and to E5g's `QLogQ`, `libKind`, `P11bLevel`)

| # | names | content |
|---|---|---|
| B0 | `LQ.prde (g) (M) (rhs : Fin M → Lvl n)`, `LQ.ld (α)` | the questions: `y′ + g·y = Σ cᵢ·rhsᵢ` with constant `cᵢ`; is `α = z′/z`? |
| B1 | `prdeLib T g M rhs` | `(drvs combFam T).param g M rhs` when it cites no question, else `none` |
| B2 | `ldLib T α` | `logDeriv3 combFam T α` when it cites no question, else `none` |
| B3 | `PrdeMeans` | over every model `MO C n`: the mapped answer passes `Check` and `Spans` (P11b's `BelowSpec`, per question) |
| B4 | `LdMeans` | in the tower's own data: `yes z` means `z ≠ 0 ∧ α = z′/z`, `no` means none exists (P11b's `LdSpec`) |
| — | `LA` | `Option` of the library's answer type |
| — | `LOk` | **`prde`:** on a regular tower, if `g` has ℚ-log form, the answer is `some a` with B3. **`ld` (v2):** `some (yes z)` means `z ≠ 0 ∧ α = z′/z` (**unconditional**); `some no` means B4's `no` on a regular tower for ℚ-log `α`; `none` means "not (regular and ℚ-log)" |
| — | `LChk` | **`prde`:** `some a` iff `some a = prdeLib …`; `none` false (v2, review M1). **`ld` (v2):** `yes z` by `decide (z ≠ 0 ∧ α = T.D z / z)`; `no` iff `ldLib T α = some .no`; `none` false |
| — | `LPess` | `False` for both |
| — | `prde_ld_none_rejected` | statement of rule 1 for the new classes (v2): `LChk T (.prde …) none = false ∧ LChk T (.ld α) none = false`, by `rfl` |
| — | E5g's `QLogQ` (now compiled; v2, review M3) | `prde g _ _` needs `IsQLogForm g`, `ld α` needs `IsQLogForm α` |
| — | E5g's `libKind` (**a definition change for sign-off**; v2, review M3) | `prde`: `some true` iff `prdeLib` is `some`, else `none` (passed through); `ld`: the same with `ldLib` |
| — | `P11bLevel.step_qlog_coeff` (**new field**; v2, review M2; **v3, re-review H1**) | for every step, every question `q` **with `QLogQ (T.snoc s) q`** (v3) and **every** strategy σ (no hypothesis on σ), every non-`pld` question on the tree's path satisfies `QLogQ`: the `prde`/`ld` coefficients are a function of the question, not of the answers |
| — | `P11bLevel.step_qlog` (**a signed-off field, changed**; v3, re-review H1) | gains the same hypothesis `QLogQ (T.snoc s) q`. Without it neither field is provable for a tree that follows the P11b bodies: `prde (1/(x²+1)) 1 ![1]` at `ℚ(x)(log x)` makes `paramPrimX` ask `ld (−1/(x²+1))`, not of ℚ-log form (the spy `#guard`s, C.2). Nothing is lost: S26 starts at `int f`, where `QLogQ` is `True`, and each asked question satisfies `QLogQ` by its parent's field, by induction along `implComp` |
| — | E4's `LevelImpl` (doc only; v2, review M3) | `prde` and `ld` are **implemented** questions, not leaves: `base_decides`/`step_decides` apply; `levelOracle`, `pld_open` and `base_pld_open` are unchanged; `base` answers them at level 0 with a checked answer (exactly `prdeLib Tower.base …`; for `ld`, a correct `yes` or `ldLib`'s `no`) |

Appendix C.1 now also contains E4–E5g, verbatim from Appendix A except the marked amendment-B edits
(`QLogQ`, `libKind`, `P11bLevel`, `LevelImpl`'s doc), so these compile now (review M3).

**Why the ℚ-log condition is in the meaning, not in the question's data** (*our reading*; the review
found it right, at the cost of H1, M1 and M2, all resolved here).
- **E3's `rde` is presented by ℚ-log data** (`rde c hs g'`). That works because `stepExpR` asks it
  with coefficient `i·Db₀ = D(i·b₀)`, whose presentation `(i·b₀, [])` a tree can compute.
- **For `prde` and `ld` a presentation is not computable.** The library proves `coreG`'s
  coefficients `b₀ + j·η₀` (and `paramPrimX0`'s `α`s) ℚ-log only **non-constructively**: by descent
  from the level above (`qlog_log_descent`, signed off 2026-11-09, and `ev0_qlog`). A tree would need
  a constructive descent to produce `(c, hs)`.
- **So the meaning is conditional on `IsQLogForm`,** as `pld`'s `no` is conditional on regularity.
  **v2 (review M2):** the conditional meanings need ℚ-log questions under correct strategies too,
  because `step_exact` (`ImplExact`) and `CompleteProg` quantify over them. `step_qlog_coeff`
  therefore quantifies over **every** strategy. That is the answer-independent form: the
  coefficients `b₀ + j·η₀` come from the tower, and `paramPrimX0`'s `α`s from the question's own
  data. It covers the correct strategies of `step_exact`/`CompleteProg` and the checked ones of
  `step_sound`. M3 proves it from the site lemmas (§13.7).
- A first draft with presentations (`AmendB-presented.lean`) compiled. It was set aside for this
  reason, not for a failure.

`Pess := False` is faithful (D13): on a regular tower every `prde`/`ld` question with a ℚ-log
coefficient has a true answer (B5, B6), and the others have a vacuous `none`.

**The passed-through-no rules hold as written** (v2, review M1). In v1, `decide (x = prdeLib …)`
accepted `none` wherever `prdeLib` was `none`. A tree meeting such a question could then read a
*checked* `none` as a negative and cite nothing. v2 never accepts `none`
(`prde_ld_none_rejected`). A question that the library cannot answer uncited is therefore passed
through and **cited**, and with `Pess := False` the resulting `unknown` claims nothing.

### 13.4 Statements (all proved; `[propext, Classical.choice, Quot.sound]`)

| # | name | content |
|---|---|---|
| B5 | `prdeLib_spec` | regular `T`, ℚ-log `g` ⟹ `prdeLib` answers and B3 holds: `drvs_param_ne_none`; the cited questions are ℚ-log (`drvs_qlog`) and undecided by `combFam` (`drvs_allCited`), so none (`not_cited_of_qlog`); `drvs_spec` |
| B6 | `ldLib_spec` | the same for `ld`: `logDeriv3_ne_none`, `drvs_qlog`'s and `drvs_allCited`'s third clauses, `logDeriv3_spec` |
| — | `levelClass.chk_sound` | extended: B5 for `prde`; for `ld`, `yes` is its own check and `no` comes from B6 |
| — | `prde_ld_none_rejected` | rule 1 (v2) |
| — | `pld_undecided_unanswerable` (v3, re-review L1; the reviewer's `Lemma.lean`) | on a regular tower, if `combFam T (T.D b) α = .undecided`, then `LChk T (.pld (T.D b) α) a = false` for every `a`: a leaf the library cites has no checked answer, so no checked σ is decisive through it |
| — | `ld_no_rejected_of_lib_none` (v3, the same file's second part) | `ldLib T α = none → LChk T (.ld α) (some .no) = false` |
| S28 | `levelClass_okComplete`, `comp_okComplete` | **extended to `prde`, `ld`**: B5/B6 when the coefficient is ℚ-log (for `ld`, the library's `yes` or `no`), `none` otherwise |
| — | `prde_canonical` (C.2) | the `prde` checker accepts at most one answer (rule 9c (a)) |
| — | `ld_no_canonical`, `ld_no_excludes_yes` (C.2) | `ld`'s accepted `no` is the library's; on a regular tower with ℚ-log `α`, an accepted `no` excludes every accepted `yes`, so `ld`'s outcome kind is canonical there |
| — | `ld_ok_nonvacuous`, `prde_none_not_ok`, `forged_not_ok`, `forged1_not_means` (C.2) | the meanings are not vacuous: each `ld` case (a false `yes`, `yes 0`, a false `no`, an unjustified `none`), `prde`'s `none`, and both forgeries are not true answers |

### 13.5 Checklist (re-run on v3)

**Rule 9c table.**

| input | witness or problem data |
|---|---|
| `prde g M rhs`, `ld α` | problem data, computed by the trees from `f` and checked answers; the coefficients `g`, `α` are a function of the question (`step_qlog_coeff`) |
| `prde`'s answers | canonical: exactly the library's (`prde_canonical`); rule 9c (a) |
| `ld`'s `yes z` | a witness, checked semantically (any correct `z`); rule 9c (a′), as `pld`'s `yes` (v2, review H1) |
| `ld`'s `no` | canonical: the library's (`ld_no_canonical`) |
| `none` | never accepted (`prde_ld_none_rejected`) |

Under rule 9c (a′), `ld`'s `yes` joins `li`, `rde`, `int` and `pld`'s `yes` as a non-canonical
checked answer. S1 claims no cited-set invariance for `Comp T`: S25 follows from S26, and S26 says
no question is cited on a regular tower at all. So nothing in S1 rests on `Canonical (Comp T)`; the
review's H1 (2) is recorded, not needed.

**Degenerate settings (machine-checked).**

| setting | result | test |
|---|---|---|
| no right-hand side (`M = 0`) | answered, accepted | `#guard`s |
| `α = 0` (`1′/1`) | `yes` | `#guard` |
| the degenerate witness `yes 0` for `α = 0` (`0′/0 = 0` in Lean; rule 9b) | rejected; not a true answer | `#guard`s, `ld_ok_nonvacuous` |
| `none` (v2, review M1) | rejected for both, on every tower | `prde_ld_none_rejected`, `#guard`s; `prde_none_not_ok`, `ld_ok_nonvacuous` (not a true answer where the meaning applies) |
| a passing but non-spanning answer (adversarial forgery, rule 9b), level 0 | rejected by the checker, false in meaning | `forged_checks`, `forged_not_means`, `forged_not_ok`, `#guard`s |
| the same at level 1 (`log x` dropped; v2, review L2) | passes `Check`, rejected, false in meaning | `#guard`s (`ansCheckX`, `LChk`), `forged1_not_means` |
| a correct but rescaled `prde` basis (v2, review L2) | passes `Check`, rejected (canonical) | `#guard`s (`scale2`) |
| a correct but non-canonical `ld` `yes` (`(2x)′/(2x) = 1/x`) | **accepted** (v2; v1 rejected it) | `#guard` |
| H1's control: `logDeriv3` under the checked oracle `w ↦ 2w` at `ℚ(x)(eˣ)` | a correct, uncited `yes` differing from `ldLib`'s: **accepted** (v2; v1 rejected it) | `#guard`s (`orc2`) |
| a false `ld` `no` / `yes` | rejected | `#guard`s, `ld_ok_nonvacuous` |
| a non-ℚ-log coefficient | meaning vacuous (`none` is the true answer); never asked from a `QLogQ` question (`step_qlog_coeff`, M3) | `levelClass_okComplete`'s case split |
| a non-ℚ-log `prde` question (v3, re-review H1) | the library asks a non-ℚ-log `ld` one level down; hence the fields' `QLogQ (T.snoc s) q` hypothesis | `#guard`s (the spy `ldSpy`, with the ℚ-log control `1/x`) |
| a `pld` leaf `combFam` leaves undecided (v3, re-review L1) | no checked answer at all | `pld_undecided_unanswerable` |
| characteristic `p`, zero derivation | not applicable (as E3) | — |

**Honest-input controls:**
- `prde 0 1 ![1]` and `prde 0 0 ![]` (level 0), and `prde 0 1 ![1/x]` at `ℚ(x)(log x)`, are answered
  and accepted. The library's answers pass `ansCheckX` itself (v2, review L2), and the level-1
  basis contains `log x`;
- `ld 1` (`no`) and `ld (1/x)` (`yes`) are answered and accepted, and so are the correct
  non-canonical `yes (2x)` and `orc2`'s `yes`;
- the question's data matter: `ld (1/x)` ≠ `ld 0`, and the coefficient `1 − 1/x` ≠ `1`;
- `libKind`'s new cases: `some true` on these inputs (`#guard`s).

**Path coverage.**
- `coreG`, `expRounds` and `primRounds` ask `prde`.
- `paramPrimX0` asks `ld`, and `li` (E3).
- `rdeFromParam` asks its own level's `param`, so it is a body of `prde`'s implementation, not a
  question.
- The trees' coefficients are ℚ-log whatever the answers, for a `QLogQ` question (v3). That is M3's
  `step_qlog_coeff` obligation (trigger 4).

**Failure-site table.**

| failure site | what would go wrong | excluded by |
|---|---|---|
| a non-spanning parametric answer accepted | a false `no` downstream (a missed solution) | `prdeLib_spec`, `levelClass` (recomputation; the forged and forged1 controls) |
| a correct but non-canonical `prde` answer changes what is cited | rule 9c (a) fails | `levelClass` (recomputation), `prdeLib_spec` (and the test prde_canonical; the scale2 control) |
| a correct `ld` `yes` rejected (review H1) | `step_decides` fails at exp steps; the cited set depends on the oracle's `w` | `levelClass` (ld's yes checked semantically), `LChk_sound` (the orc2 control) |
| an accepted `none` read as a negative (review M1) | a `notElementary` that cites nothing | `prde_ld_none_rejected` |
| a false or degenerate `ld` `yes` accepted (`z = 0`) | a wrong log part downstream | `LChk_sound` (the test ld_ok_nonvacuous) |
| a `prde`/`ld` question with no true answer | S28 and ADR 0034's S8/S14 unusable | `levelClass_okComplete`, `comp_okComplete` |
| the library's answer cites a question | an answer conditional on an unchecked `PLDQ` | `prdeLib_spec`, `ldLib_spec`, `not_cited_of_qlog` |
| a non-ℚ-log coefficient asked | a vacuous meaning used downstream | `prdeLib_spec` (its hypothesis), `levelClass_okComplete`; the P11bLevel field step_qlog_coeff at M3 |
| a checked σ decisive through a cited leaf (v3, re-review L1) | value-level `step_decides` unprovable (v2's second trigger-8 case) | `pld_undecided_unanswerable` |
| an `ld` `no` that is false | a wrong log part downstream | `ldLib_spec` (`logDeriv3_spec`) |

Script output (`check_failure_sites.py … --section "13.5 Checklist (re-run on v3)" --draft AmendB.lean --root ~/scratch/wt-s1build`):

```
ok   row a non-spanning parametric answer accepted: prdeLib_spec, levelClass
ok   row a correct but non-canonical `prde` answer changes what is cited: levelClass, prdeLib_spec
ok   row a correct `ld` `yes` rejected (review H1): levelClass, LChk_sound
ok   row an accepted `none` read as a negative (review M1): prde_ld_none_rejected
ok   row a false or degenerate `ld` `yes` accepted (`z = 0`): LChk_sound
ok   row a `prde`/`ld` question with no true answer: levelClass_okComplete, comp_okComplete
ok   row the library's answer cites a question: prdeLib_spec, ldLib_spec, not_cited_of_qlog
ok   row a non-ℚ-log coefficient asked: prdeLib_spec, levelClass_okComplete
ok   row a checked σ decisive through a cited leaf (v3, re-review L1): pld_undecided_unanswerable
ok   row an `ld` `no` that is false: ldLib_spec, logDeriv3_spec
failure-site check passed (10 rows, draft /home/claude/scratch/adr36/amendB/AmendB.lean)
exit 0
```

**Mutation table** (`main`'s harness, `scripts/mutate_common.py` at `origin/main`; spec
`~/scratch/adr36/amendB/mutants.json`, also `notes/decisions/0036-amendB-mutants.json`; root
`~/scratch/wt-s1build`; both modes):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
BM1 prde checker accepts every answer: 3 #guard failures, 2 other errors -> caught
BM2 ld checker accepts every yes: 2 #guard failures, 2 other errors -> caught
BM2b ld checker accepts every no: 1 #guard failures, 3 other errors -> caught
BM3 prdeLib keeps answers that cite questions: 0 #guard failures, 0 other errors -> survives (equivalent: prdeLib keeping answers that cite questions differs from the draft only off the domain where the meaning is non-vacuous (an irregular tower or a non-Q-log coefficient g): on a regular tower with a Q-log coefficient g, prdeLib_spec shows the library cites nothing (drvs_qlog + drvs_allCited + not_cited_of_qlog), so the mutant and the draft accept the same answers there. RESTATED (v2, review M1): off that domain the mutant accepts an answer resting on hidden cited PLDQs, which the draft rejects (the question is then passed through and cited; with Pess := False the unknown claims nothing). It is a rule-9c provenance difference, not a meaning difference; it is excluded at the call sites by M3's step_qlog_coeff (every prde/ld question a tree asks has a Q-log coefficient, whatever the answers), and no #guard can catch it on a regular tower. (No cited question found in the probes at levels 0-2, §13.8.))
BM4 ldLib answers nothing: 9 #guard failures, 1 other errors -> caught
BM5 ldLib ignores α: 5 #guard failures, 1 other errors -> caught
BM6 prdeLib ignores the coefficient: 4 #guard failures, 1 other errors -> caught
BM7 ld yes drops z ≠ 0 (rule 9b: z = 0): 1 #guard failures, 2 other errors -> caught
BM8 prde accepts none (v1, review M1): 0 #guard failures, 4 other errors -> survives (required by prde_ld_none_rejected: rule 1 (amendment B v2, review M1): the prde/ld checker never accepts none; the v1 checker accepted none exactly where the library has no uncited answer, which no #guard can reach on a regular tower (the library always answers there, B5/B6))
BM9 ld accepts none (v1, review M1): 0 #guard failures, 2 other errors -> survives (required by prde_ld_none_rejected: rule 1 (amendment B v2, review M1): the prde/ld checker never accepts none; the v1 checker accepted none exactly where the library has no uncited answer, which no #guard can reach on a regular tower (the library always answers there, B5/B6))
BM10 prde accepts none always: 2 #guard failures, 4 other errors -> caught
BM11 ld accepts none always: 2 #guard failures, 2 other errors -> caught
Z3 ldLib keeps answers that cite questions: 0 #guard failures, 0 other errors -> survives (equivalent: ldLib keeping answers that cite questions differs from the draft only off the domain where the meaning is non-vacuous (an irregular tower or a non-Q-log α): on a regular tower with a Q-log α, ldLib_spec shows the library cites nothing (drvs_qlog + drvs_allCited + not_cited_of_qlog), so the mutant and the draft accept the same answers there. RESTATED (v2, review M1): off that domain the mutant accepts an answer resting on hidden cited PLDQs, which the draft rejects (the question is then passed through and cited; with Pess := False the unknown claims nothing). It is a rule-9c provenance difference, not a meaning difference; it is excluded at the call sites by M3's step_qlog_coeff (every prde/ld question a tree asks has a Q-log coefficient, whatever the answers), and no #guard can catch it on a regular tower. (No cited question found in the probes at levels 0-2, §13.8.) Under v2 it reaches only ld's no: ld's yes is checked semantically.)
Z4 prde checker compares only the basis size: 1 #guard failures, 2 other errors -> caught
summary: 10 caught, 2 equivalent, 2 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
BP1 PrdeMeans drops Spans: 0 #guard failures, 5 other errors -> caught (proofs on)
BP2 LdMeans no := True: 0 #guard failures, 3 other errors -> caught (proofs on)
BP3 LPess prde := True: 0 #guard failures, 1 other errors -> caught (proofs on)
BP4 LOk prde := True: 0 #guard failures, 8 other errors -> caught (proofs on)
BP6 LPess ld := True: 0 #guard failures, 1 other errors -> caught (proofs on)
BP7 LOk prde drops the ℚ-log hypothesis: 0 #guard failures, 8 other errors -> caught (proofs on)
BP5 LOk ld yes := True: 0 #guard failures, 4 other errors -> caught (proofs on)
BP5b LOk ld no := True: 0 #guard failures, 5 other errors -> caught (proofs on)
BP5c LOk ld none := True: 0 #guard failures, 2 other errors -> caught (proofs on)
BP8 LOk ld yes drops z ≠ 0: 0 #guard failures, 4 other errors -> caught (proofs on)
BP9 LOk ld no drops the Q-log hypothesis (review ZP3): 0 #guard failures, 6 other errors -> caught (proofs on)
BP10 LOk prde drops regularity (review ZP4): 0 #guard failures, 8 other errors -> caught (proofs on)
BP11 PrdeMeans drops Check (review ZP1): 0 #guard failures, 1 other errors -> caught (proofs on)
BP12 QLogQ prde := True: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (amendment B, review M2): M3's proof of step_qlog_coeff for the coreG/paramPrimX0 trees and M4's S24/S26 proofs (the conditional meanings need Q-log coefficients); QLogQ has no consumer before M3)
BP13 P11bLevel.step_qlog_coeff dropped: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (amendment B, review M2): as X11 (step_qlog dropped): M3 builds p11bLevel with the field, M4's S24/S26 proofs consume it)
BP14 step_qlog and step_qlog_coeff drop the hypothesis QLogQ (T.snoc s) q (re-review H1): 0 #guard failures, 0 other errors -> survives (listed: milestone debt (amendment B, re-review H1): M3's construction of p11bLevel; without the hypothesis neither field is provable for a tree that follows the P11b bodies (the spy #guards in C.2: prde (1/(x^2+1)) 1 ![1] at Q(x)(log x) asks ld (-1/(x^2+1)), not of Q-log form), so M3 would stop at trigger 4; M4's S26 proof consumes the fields with the hypothesis, discharged by induction along implComp from int f (QLogQ True there); no consumer before M3)
BM12 libKind prde always answers: 0 #guard failures, 0 other errors -> survives (listed: milestone debt (amendment B, review M3): M3's proof of P11bLevel.refines at prde (a tree passes through exactly where the library cites); libKind's none case needs a question the library cites, and none was found at levels 0-2 (§13.8), so only the some-true cases are #guarded)
proofs-on summary: 13 caught, 4 listed survivors, 0 unexplained survivors []

real	6m10.740s
user	6m25.582s
sys	0m24.847s
exit 0
```

- **BM3 and Z3 are argued equivalent**, with the note restated as the review asked (M1). On a
  regular tower with a ℚ-log coefficient, the library cites nothing (B5/B6), so the mutants accept
  the same answers as the draft. Off that domain, the mutant accepts an answer resting on hidden
  cited `PLDQ`s, where the draft passes the question through and cites it. So it is a rule-9c
  provenance difference, not a difference in meaning. `step_qlog_coeff` (M3) keeps such questions
  from being asked.
- **The probes found no question the library cites,** at levels 0–2 (§13.8, `probe2`/`probe3`). So no
  `#guard` can catch BM3/Z3, and none can produce `libKind`'s `none` case (BM12, a listed M3 debt).
- **BM8/BM9 are v1's checkers** (accepting `none` where the library has no uncited answer). They
  survive the `#guard`s for the same reason, and are **required by `prde_ld_none_rejected`**
  (rule 1).
- **Executable-mode survivors: none unexplained.**
- **Proofs on (v3):** BP14 (re-review H1: the hypothesis `QLogQ (T.snoc s) q` dropped from both
  fields) survives, listed as M3's debt: the fields have no consumer before M3, and M3 builds
  `p11bLevel` with the hypothesis (without it the spy `#guard`s show the fields unprovable).

**Non-vacuity:** B5 and B6 give answers on every regular tower with a ℚ-log coefficient. The
`#guard`s show them computed at levels 0 and 1, and `ld_ok_nonvacuous`/`prde_none_not_ok` show that
each meaning excludes something.

**Compilation and axioms:** Appendix C.1 + C.2 compile with 0 errors and 0 warnings, and every
`#guard` passes (v3: 11.1 s, 3.3 GB peak RSS; the axiom audit appended, 21 declarations):

```
'Risch.S1.prdeLib_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.ldLib_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.not_cited_of_qlog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.LChk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.prde_ld_none_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.levelClass_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.comp_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.forged_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.forged_not_means' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.forged_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.forged1_not_means' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.ld_no_means_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.qlog_inv_x0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.ld_ok_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.prde_none_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.prde_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.ld_no_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.ld_no_excludes_yes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TB.prde_ld_pess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.pld_undecided_unanswerable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.ld_no_rejected_of_lib_none' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 13.6 What it changes

- **E3:**
  - `LQ` gains `prde` and `ld`;
  - `LA`, `LOk`, `LChk` and `LPess` gain their cases (v2: `ld` split, `none` rejected);
  - `chk_sound` gains B5 and B6;
  - `prde_ld_none_rejected` is added;
  - `deriving DecidableEq` for `ParamRdeAns` and `LogDerivAns`.
- **E4:** `LevelImpl`'s docstring states that `prde`/`ld` are implemented questions. No field
  changes.
- **E5g:**
  - `QLogQ` gains the `prde`/`ld` cases;
  - **`libKind` gains the `prde`/`ld` cases** (a definition change, review M3);
  - **`P11bLevel` gains `step_qlog_coeff`** (review M2), and **both `step_qlog` and
    `step_qlog_coeff` assume `QLogQ (T.snoc s) q`** (v3, re-review H1; `step_qlog` is a signed-off
    field, so this is part of the sign-off).
  All three are compiled now, in C.1.
- **New lemmas** (v3, re-review L1): `pld_undecided_unanswerable`, `ld_no_rejected_of_lib_none`.
- **S28:** extended (proved).
- **M3's scope, estimate and stop triggers:** §13.7, and §8 as amended below.
- **Unchanged:** every other definition and statement; the library's P11b code; ADR 0034.
- **M1's library** (`Risch/Spec/Tower/Classes.lean`, `Descent.lean`) takes the amended E3 before M2
  starts. E4–E5g enter the library at M3 as planned.

### 13.7 M3's new obligations, estimate and trigger (v2; review H1, M2, M3, L1, L3)

**Obligations** (all on `p11bLevel`, built at M3):

1. **Value-level `step_decides` for `prde`** (review H1, the lead: "record"). A `prde` tree must equal
   `prdeLib` **value by value** under every checked, decisive lower strategy σ, since the checker
   accepts only the library's answer. `refines` compares only kinds, so this is new.
   - The review's analysis says the bodies use only the canonical parts of non-canonical answers:
     `sdStage`/`bdStage` use `s`; `intLimFrom` uses `c` and `boundPrimX` ignores `z`;
     `paramPrimX0` uses `ld`'s `z` only in `lcq/(z·lc a)`, which is invariant under constant scaling.
   - Its `liShift` probe agrees on 12 inputs.
   - M3 proves it per body as an invariance lemma: the tree's result depends on each checked
     answer only through its canonical part.
   - **The risk v2 recorded here is closed** (re-review L1, answer 2). `step_decides` quantifies over
     every `prde` question, including those with a non-ℚ-log coefficient, where the library might
     cite a leaf. But the library cites only through `pld` leaves that `combFam` leaves undecided,
     and such a leaf has **no checked answer at all** (`pld_undecided_unanswerable`, C.1, proved):
     a checked `yes m z` makes `α = D(m·b) + z′/z` ℚ-log, which `combFam` decides (`b1At_qlog`), and
     a checked `no` is `combFam`'s own. So no checked σ is decisive on a path through such a leaf,
     and `step_decides` holds vacuously there. M3's proofs of obligations 1 and 2 use this lemma.
   - The re-review reads the trees and finds obligation 1 provable (answer 1): `pld` `yes s w` → `s`
     (unique on a regular exp step), `li` → `c` (unique on a regular log step), `ld` `yes z` → `z`
     up to a constant factor, `prde` children canonical; `coreG`/`expRounds`/`primRounds` call only
     `below`.
2. **`ld`'s `no` under `step_decides`.** An `ld` tree's `no` must be `ldLib`'s (its `yes` is checked
   semantically).
   - For ℚ-log `α` on a regular tower this follows from the tree's soundness: B6 answers, and a
     correct `no` excludes the library's `yes` (`ld_no_excludes_yes`).
   - For non-ℚ-log `α`: a checked `no` exists only where `ldLib = some .no`
     (`ld_no_rejected_of_lib_none`, C.1), so a `no` cannot be forced, and a cited leaf below is
     unanswerable as in 1 (re-review answer 2).
3. **`step_qlog_coeff`** (review M2). The `prde`/`ld` coefficients are ℚ-log **whatever the
   answers**, for a question `q` with `QLogQ (T.snoc s) q` (re-review H1: both `step_qlog` and
   `step_qlog_coeff` assume it; without it neither is provable, by the spy `#guard`s in C.2). M3
   proves this from the site lemmas behind `drvs_qlog` (`coreG`'s `b₀ + j·η₀`, `paramPrimX0`'s
   `α`s). If a coefficient turns out to depend on an answer, trigger 4 fires.
4. **`base`** (review M3). At level 0, `base` answers `prde` with exactly `prdeLib Tower.base …`, and
   `ld` with a correct `yes` or `ldLib`'s `no`.
   - It must do so for every question, so M3 shows that the library cites nothing at level 0.
     This is already in the library (re-review L2): `drvs_qlog`'s base case (`Risch/QLog/Drv.lean`)
     reduces the cited list `qs` to `[]` for `param` and `logDeriv3` without using the ℚ-log
     hypothesis, and `drvs_param_ne_none` / `logDeriv3_ne_none` give `some`. So `base` answering
     `prdeLib Tower.base …` (and `ldLib Tower.base …`) for every question is immediate.
5. **`refines` at `prde`/`ld`** against the new `libKind` cases (from M2's `Refines` lemmas, as for
   the other classes).
6. **Provenance** (review L1, recorded). A degenerate implementation meets every `LevelImpl`/
   `P11bLevel` field: `prde q := .ret (.ans (prdeLib …))` asks nothing. `refines` compares only
   kinds, so it does not force the trees to ask the bodies' questions.
   - In S1 this is harmless: B5 says that no question is cited on a regular tower with a ℚ-log
     coefficient, so no `unknown` depends on where the `prde` sub-questions come from.
   - **How provenance is ensured:** `p11bLevel`'s trees are M2's transliterations of the signed-off
     P11b provenance bodies (the sign-off list in CLAUDE.md). Each tree is tied to its body by its
     `Refines` lemma (D7), which is **value-level**: under every oracle-built strategy, the tree's
     result equals the body's (the pilots' `eval_eq`).
   - So rule 9c's provenance for `prde`'s sub-questions rests on M2's per-body `Refines` lemmas and
     the body sign-off, **not** on a `P11bLevel` field.
   - Making `refines` value-level for `prde`/`ld` is not needed for S1. It is option (c)'s natural
     companion if trigger 8 fires.
7. **Check cost** (review L3, for M5). Each `prde`/`ld` check re-runs the whole driver, including
   every level below, whereas `pld`'s check costs one `combFam` call. M5 reports `specAnswer`'s cost
   with this noted; it is reported, not gated (trigger 5 gates `risch` only).

**Estimate.**

| item | lines |
|---|---|
| obligation 1 (four bodies' invariance lemmas, 100–200 each) | 400–800 |
| obligation 2 | 50–150 |
| obligation 3 (four bodies × 25–60) | 100–250 |
| obligations 4–5 | 100–200 |
| **M3's addition** | **650–1,400** |

M3 becomes **1,750–3,500**, and the total **7,000–11,300**. The top end exceeds ARCHITECTURE's S1 row
(5,000–10,000). **Trigger 9** (the lead, 2026-11-16) stops the build if S1's running total exceeds
11,300 lines, and **trigger 10** (the lead, on the re-review's L3) if M3's running total exceeds
3,500, each with the projection reported (§8).

**Trigger 8 (the lead's H1 resolution; reduced by the re-review's L1).** If obligation 1 or 2 is
unprovable, stop and report before taking option (c):
- a tree's result depends on a non-canonical part of a checked answer.

(v2's second case, a non-ℚ-log question where the library cites a leaf that a decisive, checked σ
can answer, is excluded by `pld_undecided_unanswerable`: no checked σ answers such a leaf.)

**Option (c)** restricts `step_decides` for `prde`/`ld` to strategies that agree with the library
oracle on leaves, which is all S26 uses. It changes E4's signed-off field, so it needs the lead's
sign-off.

### 13.8 Review resolutions, and the probes

| finding | resolution (v2) |
|---|---|
| **H1** `ld` by recomputation breaks `step_decides` at exp steps | **Option (a)** for `ld`: `yes` semantic, `no` recomputed, `none` rejected; `LOk ld (some (yes z))` unconditional; rule 9c (a′) (§13.2, §13.5). The review's control is permanent and now **accepted** (`orc2` `#guard`s). For `prde`: recomputation kept; the value-level `step_decides` obligation is in M3's scope and estimate, with trigger 8 (§13.7) |
| **M1** `none` accepted where the library has no uncited answer | Fixed as in `Fix.lean`, for both classes; `prde_ld_none_rejected` states rule 1; BM3's note restated; Z3 added with the same note; v1's checkers are BM8/BM9, required by `prde_ld_none_rejected` |
| **M2** conditional meanings need ℚ-log questions under correct σ | `P11bLevel.step_qlog_coeff`, over every strategy (answer-independent), covering correct and checked σ (§13.3); its proof is in M3's scope (§13.7, obligation 3) |
| **M3** §13.6 incomplete | `libKind`'s `prde`/`ld` cases (for sign-off); `prde`/`ld` stated as implemented (E4's doc); `QLogQ`, `libKind`, `P11bLevel` compiled now (C.1); §13.6 rewritten |
| **L1** a degenerate implementation meets every field | Recorded, with how provenance is ensured (§13.7, obligation 6) |
| **L2** three more controls | The level-1 forgery (`forged1`, `forged1_not_means`), the `ansCheckX` `#guard`s, and `scale2` are permanent tests (C.2) |
| **L3** check cost | Noted for M5 (§13.7, obligation 7) |

The review's mutants:
- **Z1** is v2's design;
- **Z3** is listed equivalent (with BM3);
- **Z4** is kept and caught (`scale2`);
- **Z5** is the fix;
- **ZP1–ZP4** are BP11, BP9, BP10 and v1's BP7, all caught.

**Probes for a question the library cites** (scratch, `#eval`; they back the BM3/Z3 note and the
risk in obligation 1). `(drvs combFam T).param` and `logDeriv3 combFam T` were evaluated:
- at `ℚ(x)(log x)`, `ℚ(x)(eˣ)` and the irregular `ℚ(x)(eˣ)(e^{x+1})`, with ℚ-log and non-ℚ-log
  coefficients (`g = log x`, `(log x)²`, `eˣ`, `x`; `α = log x`, `x·eˣ`, …);
- all of these gave **0** cited questions;
- **the irregular log tower `ℚ(x)(log x)(log 2x)` gave no result:** its first interpreted evaluation
  did not finish within the probe's 1,200 s limit (`probe3`, exit 124). So the irregular-log case is
  untested, not cleared.

The "levels 0–2" in the notes above means these inputs: level 2 is the exp tower only.


### 13.9 Re-review resolutions (draft v3)

The targeted re-review of v2 (`931b166`) is `notes/reviews/2026-11-16-adr36Bv2.md` (REPORT.md
verbatim, provenance checked). It closed v1's H1 (`ld`), M1, M3 and L1–L3, recorded `prde`'s H1 as
instructed, and found:

| finding | resolution (v3) |
|---|---|
| **H1** `step_qlog`/`step_qlog_coeff` unprovable for non-ℚ-log `prde`/`ld` questions | Both fields assume `QLogQ (T.snoc s) q` (§13.3; C.1). BP14 (the hypothesis dropped from both) is a listed proofs-on survivor with M3's debt note. The reviewer's spy (`ldSpy`, `pp`: `prde (1/(x²+1)) 1 ![1]` at `ℚ(x)(log x)` asks `ld (−1/(x²+1))`; control `1/x`) is a permanent `#guard` (C.2) |
| **L1** trigger 8's second case is a lemma | `pld_undecided_unanswerable` (and `ld_no_rejected_of_lib_none`) added to C.1 with their statements (§13.4); trigger 8 reduced to its first case (§8, §13.7); obligations 1 and 2 use the lemma |
| **L2** obligation 4 is in the library | Cited: `drvs_qlog`'s base case, `drvs_param_ne_none`, `logDeriv3_ne_none` (§13.7, obligation 4) |
| **L3** total estimate | Trigger 10: M3's running total above 3,500 lines; trigger 9 (S1's total, 11,300) alongside (§8) |

The reviewer's answers 1 (obligation 1 provable as the trees read) and 2 (no checked strategy can
force a rejected `prde` answer, by L1's lemma) are recorded in §13.7. The irregular `log 2x` probe
stays "untested, not cleared" (answer 4, accepted as recorded).

**Definition changes in v3** (checked against the reviewed v2 by `diff`): `P11bLevel`'s two fields'
added hypothesis, and nothing else. `libKind`'s `prde`/`ld` cases are v2's (reviewed, closed by
the re-review's M3). The other Lean changes are the two new lemmas, `P11bLevel`'s docstring, a
`letI` → `let` in the lemma's proof (linter), and the spy `#guard`s.


## 14. Amendment C (signed off on v2): P11a's `rdeE` and `dv` classes

**Status:** **signed off by the lead (2026-11-17) on draft v2, plus the re-check's L1 factoring**
(§14.10; `notes/reviews/2026-11-17-adr36Cv2.md`). v2 answers the targeted review of v1 (`2f2f8126`;
`notes/reviews/2026-11-17-adr36C.md`) with the lead's decisions (§14.9): H1 (`step_decides` assumes
`QLogQ`, for every class, amending amendment B's too; `IsLogBelowExp` folded into `QLogQ` for
`rdeE`/`dv`), M1 (`rdeE_no_models`/`dv_no_models` from `LOk`), L1 (`rdeELib_ne_none_logTower`),
L2 (the estimate). Sections 14.2 and 14.4–14.8 are updated in place; v1's text is in `2f2f8126`. Branch `adr36-amendC` (documentation only, from
`s1-build` at `4254ab35`). Draft Lean: `~/scratch/adr36/amendC/AmendC.lean` (amendment B's signed-off
v3 file with every amendment-C edit marked; Appendix D.1 is its diff against v3) and `TC.lean`
(Appendix D.2), compiled with amendment B's tests (`T-B.lean`, Appendix C.2) against `s1-build`
(`4254ab35`, whose `Risch/` equals `main`'s). Mutation spec: `~/scratch/adr36/amendC/mutants.json`,
also `notes/decisions/0036-amendC-mutants.json`.

### 14.1 The lead's instruction (2026-11-16)

> Option 1: draft amendment C (P11a's rde with any coefficient, and the in-field derivative Dv = γ),
> checked by recomputation as amendment B does, with solutions also checked directly. Address
> explicitly: (a) whether the coefficients P11a actually asks are of ℚ-log form (if so, present
> them, as for E3's rde); (b) otherwise, each class's meaning, Pess and OkComplete (S28) outside
> route (d)'s ℚ-log domain, e.g. amendment B's conditional meaning with "never no"; (c) the QLogQ
> fields' hypotheses. Full checklist; stop for a short targeted review. Meanwhile, start M3's
> independent work: the trees for paramPrimX, paramExpX0 and logDeriv3, and amendment B's
> obligations.

### 14.2 The gap (§12.6), narrowed

`runUcoreWith`'s exp step `stepExpUWith` calls `rdeXWith orc T'` (P11a's RDE driver `rdeDWith`). At
an exp level `T'.snoc (.exp b₀)` the driver's bodies `rdeExp` and `derivExp` call, one level down:
- `rdeBelow β γ`, the RDE `y′ + β·y = γ` with the coefficient as an element (from `rdeExp`'s
  cancellation stages and `derivExp`);
- `derivBelow γ`, "is `γ = v′` for some `v`";
- `elem η₀ α`, the `pld` leaf (E3 has it).

**Narrowed since §12.6: P11a's log levels need no tree that asks.** On a P11a tower every log step
is over a log tower (`isLogBelowExpB`), and there P11a's driver cites nothing and never fails
(`rdeDWith_spec`'s third clause, `rdeXWith_ne_err`). So at a log level, and at level 0 (C7), the
`rdeE`/`dv` implementations ask nothing and return the library's answer, as M3's question-free
trees for `limitedIntegrateX`/`runX` on log towers do (§12.5.1). `rdeLog`, `derivLog`,
`cancelPrimStageX` and `cancelPrimLoopX` (110 of §12.6's 250 body lines) are not transliterated.
The trees cover `rdeExp`, `derivExp`, `cancelExpZeroX`, `intExpX`, `cancelExpStageX`/`LoopX` and
`runUcoreWith`'s dispatch (`stepExpUWith` reuses `stepExpRProg`, §12.6).

**Off P11a's class (v2, review H1)** the `rdeE`/`dv` trees return `.open_` (`libKind` is `none`
there, so `refines` asks for it). Those questions fail `QLogQ` (§14.6), so `step_decides` does not
apply to them; P11a's trees never ask them there (P11a towers are closed under taking prefixes).

### 14.3 (a) Are the coefficients P11a asks of ℚ-log form? Partly presentable

Every coefficient `rdeExp`/`derivExp` pass down, from a ℚ-log top coefficient on a regular tower:

| site | coefficient one level down | ℚ-log? | presentation computable? |
|---|---|---|---|
| `stepExpUWith` (`int`'s exp step) | `i·Db₀` | yes: `D(i·b₀)` | yes: `(i·b₀, [])` (what `stepExpRProg` asks, E3's `rde`) |
| `derivExp`, `cancelExpZeroX` | `i·η₀`, `η₀ = Db₀` | yes (`qlog_int_mul_deriv`) | yes: `(i·b₀, [])` |
| `intExpX` (`cancelExpStageX`'s `yes m z` branch) | `(i + m)·η₀`, `m` from the `pld` answer | yes, for every `m` | yes: `((i + m)·b₀, [])` |
| `cancelExpLoopX` (`cancelExpStageX`'s `no`/`undecided` branches) | `β + k·η₀`, `β = b(0)` of the SPDE-reduced `b` | yes on a regular tower: `qlog_beta`, from the `PolQ` invariant carried from the ℚ-log top coefficient through weak normalization, the normal and special denominators and SPDE (`rdeExp_qlog_full`) | **no**: `qlog_beta` is non-constructive (Laurent evaluation at `0`, as `coreG`'s `b₀ + j·η₀` in amendment B's §13.3) |
| `derivBelow` (`derivExp`, `cancelExpZeroX`, `intExpX` at `i + m = 0`) | `0` (the question `γ = v′`) | yes | yes: `(0, [])` |

**So: all ℚ-log, but not all presentable.** The cancellation coefficient `β + k·η₀` is ℚ-log only
by `qlog_beta`, so E3's presented `rde` cannot ask it. Two further reasons not to use E3's `rde` even
at the presentable sites:
- **near-definitional refinement** (the lead's M3 design): E3's `rde` is answered by P11b's
  `rdeFromParam (drvs …)`, so composed answers would be P11b's values, not `rdeXWith`'s. They agree
  where the solution is unique (`i·η₀ ≠ 0` on a regular step), but proving that is the
  outcome-agreement work the `stepExpR` alternative needed;
- **`dv` as `rde 0 [] γ`** would be the same question, but its solutions are unique only up to a
  constant, and P11b's and P11a's procedures pick different constants.

**Proposed:** one class `rdeE β γ` for every P11a site (coefficient as an element, not presented)
and one class `dv γ`, both recomputed against P11a's own procedures (`rdeXWith combFam`,
`derivXWith combFam`). Under the library oracle the composed trees then reproduce P11a's values
exactly, as M2's do for P11b.

### 14.4 The definitions (Appendix D.1; changes to E3, and to E5g's `QLogQ`, `libKind`, `LevelImpl`'s doc)

| # | names | content |
|---|---|---|
| C0 | `LQ.rdeE (β γ)`, `LQ.dv (γ)`; `SolNo K` (`sol y` \| `no`) | the questions: `y′ + β·y = γ`; is `γ = v′`? Their answer type |
| C1 | `rdeELib T β γ` | on a P11a tower (`T.isLogBelowExpB`), `rdeXWith combFam T β γ` read as `sol`/`no`; `none` when it cites a question (or fails), and on every other tower |
| C2 | `dvLib T γ` | the same with `derivXWith combFam T γ` (`some v` / `none` / `undecided`) |
| — | `LA` | `Option (SolNo (Lvl n))` for both |
| — | `LOk` | **`sol y`:** `T.D y + β·y = γ` (resp. `T.D v = γ`), unconditional. **`no`:** `IsRegularTower T → ¬ ∃ y : Lvl n, …`, in the tower's own data, **no ℚ-log condition**. **`none`:** `IsRegularTower T → T.IsLogBelowExp → False` (never true where the library is specified) |
| — | `LChk` | **`sol`:** directly, `decide (T.D y + β·y = γ)` (any correct solution, rule 9c (a′), as `ld`'s `yes`). **`no`:** by recomputation, `decide (rdeELib T β γ = some .no)` (canonical, rule 9c (a)). **`none`:** `false` (rule 1 as written) |
| — | `LPess` | `False` for both (faithful, C8) |
| — | `levelClass.chk_sound` | extended: `sol` is its own check; `no` from C3/C4 |
| — | E5g's `QLogQ` (v2: moved above `LevelImpl`) | `rdeE β _`: `T.IsLogBelowExp ∧ IsQLogForm β`; `dv _`: `T.IsLogBelowExp` (v2, review H1) |
| — | E5g's `libKind` (**a definition change for sign-off**) | `rdeE`/`dv`: `some true` iff `rdeELib`/`dvLib` is `some`, else `none` (passed through), as `prde`/`ld` |
| — | E4's `LevelImpl` doc | `rdeE`, `dv` are **implemented** questions: at an exp step of a P11a tower their trees are `rdeExp`/`derivExp`'s; at a P11a log step and at level 0 they ask nothing and return `rdeELib`/`dvLib`; off P11a's class they return `.open_`; `levelOracle` and `pld_open` unchanged |
| — | E4's `LevelImpl.step_decides` (**v2, a definition change for sign-off; review H1, the lead 2026-11-17**) | gains the hypothesis `QLogQ (T.snoc s) q →`, **for every class**: this also amends amendment B's `step_decides` for `prde`/`ld` (§14.9). **Re-check L1:** factored through `StepDecidesQ T s q t` (the per-question, per-tree proposition, defined before `LevelImpl`); the field is `∀ T s, IsRegularTower (T.snoc s) → ∀ q, StepDecidesQ T s q (step T s q)`, the same proposition |
| — | `P11bLevel.step_qlog`, `step_qlog_coeff` | **unchanged** (§14.6) |

### 14.5 (b) Meaning, `Pess` and `OkComplete` outside route (d)'s ℚ-log domain

**The meanings need no ℚ-log condition.** Unlike `prde` (its answers mean spanning **in every
model**, which the library proves only for ℚ-log coefficients) and `ld`'s `no` (likewise), P11a's
driver spec is in the tower's own data and holds **for every coefficient** on a regular P11a
tower: `rdeXWith_no` (no solution in `Lvl n`) and `DerivSpec` (`rdeDWith_spec`), signed off with
P11a. So:
- **`sol`** means the equation holds (checked directly: any correct solution);
- **`no`** means "no solution in `Lvl n`" on a regular tower, for **every** `β`, and `chk_sound` proves
  it from the driver's spec (C3 `rdeELib_no`, C4 `dvLib_no`). C1/C2 answer only on P11a towers, where
  that spec holds, so off P11a's class no `no` is ever accepted (the `Tnp` guards);
- **the every-model `no`** that `int` needs at a P11a exp level (as E3's `rde` semantic no gives
  `stepExpR`) is a **lemma, not the meaning**: at a ℚ-log coefficient a **true** `no` (`LOk`) holds
  in every model `MO C n`, by route (d) (`rdeE_no_models`, `dv_no_models`, from `rde_descent_qlog`).
  **v2 (review M1):** stated from `LOk`, since `step_exact` (`ImplExact`) and `CompleteProg`
  quantify over correct strategies, not only checked ones; the accepted forms, for `step_sound`,
  are `rdeE_no_models_of_chk`/`dv_no_models_of_chk`. `stepExpUWith`'s coefficients `i·Db₀` are
  ℚ-log, so this covers soundness, exactness and completeness.
  The variant whose `no` meaning is conditional on ℚ-log `β` (amendment B's form) is strictly weaker.
  The proofs-on run catches it (CP9) only because proofs use the stronger meaning (C8's `no` case,
  `rdeE_ok_nonvacuous`, `rdeE_no_models`); nothing downstream needs the weaker one;
- **`none`** is never accepted (rule 1, `rdeE_dv_none_rejected`). Where the library cites a question
  (possible only for a non-ℚ-log `β`, C5), the question is passed through and cited; with
  `Pess := False` the `unknown` claims nothing.

**`Pess := False` is faithful (D13), and `OkComplete` holds on every regular tower with no ℚ-log
condition and no library proof** (C8, in `levelClass_okComplete`): by excluded middle in `Lvl n`,
either a solution exists (`sol`) or none does (`no`, whose meaning is exactly that). So S28
(`comp_okComplete`) extends with no new hypothesis. The meanings quantify over no realization, so
item 10's non-vacuity row is not needed for them; `rdeE_no_models` quantifies over models as E3's
`rde`'s `Pess` does (§7.10 covers that).

**The outcome kind is canonical for every `β`:** on a regular tower an accepted `no` excludes every
accepted `sol` (`rdeE_no_excludes_sol`, `dv_no_excludes_sol`), and an accepted `no` is the library's
(`rdeE_dv_no_rejected_of_lib`, `rdeE_dv_no_canonical`).

**Why `sol` is checked directly, not also by recomputation** (the lead asked for recomputation
"with solutions also checked directly"; recomputing `sol` too fails `step_decides`, as v1 of
amendment B's `ld` did; review H1 there). Solutions are not unique in general: `dv`'s up to a
constant, and `rdeE`'s whenever `−β` is a log-derivative (the `cancelExpStageX` `yes` branch). A
checked lower answer that is correct but not the library's then yields a correct top answer that is
not the library's. Permanent controls (D.2): at `ℚ(x)(eˣ)`, `derivExp` with `dv 1` answered `x + 1`
(checked) returns a correct `v` with `v ≠ dvLib`'s, and `rdeExp` with `β = 0` likewise; mutants CM13
and CM14 (recompute `sol`) are caught by them. The `no` is recomputed, so the verdict stays the
library's where the library decides.

### 14.6 (c) The `QLogQ` fields' hypotheses

- **v2 (review H1): `QLogQ (rdeE β γ) := T.IsLogBelowExp ∧ IsQLogForm β`, `QLogQ (dv γ) :=
  T.IsLogBelowExp`, and `step_decides` assumes `QLogQ (T.snoc s) q` for every class.** In v1,
  off P11a's class `libKind` is `none` for every `rdeE`/`dv` question, so `refines` forces `.open_`,
  while `step_decides` (over every question) forbids `.open_` for a question-free tree: the empty
  strategy is checked and decisive on its empty path. The reviewer proved the contradiction
  (`no_question_free_open`, now a permanent control in D.2 with the `QLogQ` hypothesis), and showed
  the case is real (`Tnp = ℚ(x)(eˣ)(log x)` passes the tower check). With the fix, those questions
  fail `QLogQ` (`rdeE_dv_off_not_qlogq`), and `step_decides` does not apply to them.
- **`step_qlog` and `step_qlog_coeff` are unchanged**: their hypothesis `QLogQ (T.snoc s) q`
  (amendment B v3) now ranges over the new questions too, and `IsLogBelowExp` holds for every
  question a P11a tree asks (P11a towers are closed under prefixes).
- **Provable for the P11a trees, answer-independently** (M3, obligation C-3): an `rdeExp` tree asked
  at a ℚ-log `β` asks `rdeE` only at `i·η₀`, `(i + m)·η₀` (ℚ-log for **every** `m` the `pld` answer
  gives) and `β' + k·η₀` (`qlog_beta`; `β'` is computed from `β`, `γ` and the tower, and
  `qlog_ratioDB` holds for every special-denominator answer), and `dv` (`True`). Its `pld` leaves
  have ℚ-log `α` (`qlog_alphaSDX`, `qlog_alphaDB`, `qlog_beta` via `qlog_askAt`). These are
  `rdeExp_qlog_full`'s site lemmas (`Risch/QLog/Run.lean`). `derivExp` asks `rdeE (i·η₀)` and `dv`.
  `int`'s P11a exp step asks `rdeE (i·Db₀)` and `int`.
- **The hypothesis is needed** (as amendment B's spy): with `β = 1/(x² + 1)` at `ℚ(x)(eˣ)`,
  `rdeExp` asks the `pld` question `α = 1/(x² + 1)`, not ℚ-log (D.2's spy `#guard`; its contrast
  with `β = 1` does not ask it).
- **Where it is used:** `step_decides` (v2: C-1's argument, `rdeELib_eq_no_of_ok`, needs C5), S26
  (the library cites nothing: C5 needs ℚ-log `β`) and `step_qlog` for the `pld` leaves. The
  meanings do not use it (§14.5).

### 14.7 Checklist

**Rule 9c table.**

| input | witness or problem data |
|---|---|
| `rdeE β γ`, `dv γ` (questions) | problem data, computed by the trees from `f`, the tower and checked answers (the `rdeExp`/`derivExp` bodies, signed off with P11a); `β` is a function of the question and the tower, not of the answers (C-3), except `m` in `(i + m)·η₀`, which is ℚ-log for every `m` |
| `sol y` | a witness, checked directly (rule 9c (a′); any correct solution) |
| `no` | canonical: the library's (rule 9c (a)) |
| C1/C2's library runs | computed by the checker from the question (D12), with the library oracle `combFam` |

**Degenerate settings** (machine-checked in D.2 unless stated).

| setting | result |
|---|---|
| `γ = 0` | `y = 0` solves; the library answers `sol 0`; `no` rejected (`#guard`) |
| `β = 0` | `rdeE 0 γ` and `dv γ` agree in kind (`#guard`s at `γ = 1`, `1/x`) |
| degenerate witness `y = 0` for `γ ≠ 0` | rejected (`#guard`) |
| homogeneous solutions (`y′ − y/x = 0`) | every correct `y` accepted (`x`, `3x`); `no` rejected (`#guard`s) |
| a near miss (`y = x + 1` for `y′ + y = x + 1`) | rejected (`#guard`) |
| a tower outside P11a's class (`ℚ(x)(eˣ)(log x)`) | C1/C2 are `none`; `no` rejected; `libKind` passes through (`#guard`s). The driver is indeed unspecified there: it fails (`err`) on `y′ = 0`, and answers `y′ + y = 0` and `v′ = 0`, which C1/C2 do not pass on (`#guard`s; they catch CM7/CM8). **v2:** the questions fail `QLogQ` (`rdeE_dv_off_not_qlogq`), so `step_decides` does not apply; the tower is regular (`#guard`: `risch Tnp 0` is not `invalidTower`) |
| level 0 | the library answers every question (C7, `rdeE_dv_base_answers`) |
| irregular tower | `no`'s meaning assumes regularity (as `pld`'s); `sol` is unconditional |
| characteristic `p`, the zero derivation | not reachable: towers are over `ℚ(x)` with `x′ = 1` (E2) |
| a non-ℚ-log `β` | meanings unchanged (§14.5); the library may cite: passed through (C5; no example found at level 1: `combFam` with B1 decided `1/(x²+1)` and `1/(x²+1) + t`) |
| `none` | rejected for both (`rdeE_dv_none_rejected`, `#guard`s) |

**Honest-input controls** (for each `no`/reject exit, a solvable input not rejected): `y′ + y = x + 1`
(`sol x`), `1 = x′` (`sol x`), `y′ + y = x·eˣ` (`sol (x/2 − 1/4)·eˣ`), `eˣ = (eˣ)′`; the honest `no`s
are `y′ = 1/x` at level 0 and `eˣ/x` (Ei) at level 1.

**No unstated signatures.** C1–C8 and every lemma below are stated and proved in D.1.

**Statements** (all proved; `[propext, Classical.choice, Quot.sound]`):

| # | name | content |
|---|---|---|
| — | `combFam_oc` | `combFam` is `OracleCorrect` (from `OracleCorrectAll`) |
| C3 | `rdeELib_no` | regular tower, `rdeELib = some .no` ⟹ no solution in `Lvl n` (`rdeXWith_no`), any `β` |
| C4 | `dvLib_no` | the same for `dv` (`rdeDWith_spec`'s `DerivSpec`) |
| C5 | `rdeELib_ne_none` | regular P11a tower, ℚ-log `β` ⟹ the library answers (`rdeXWith_ne_err`; `rdeDWith_qlog`, `rdeDWith_Q`, `not_cited_of_qlog`) |
| C5a | `rdeELib_ne_none_logTower` (v2, L1) | regular log tower ⟹ the library answers, **any** `β` (`rdeDWith_spec`'s `NoUndec`) |
| C6 | `dvLib_ne_none` | regular P11a tower ⟹ `dvLib` answers, any `γ` |
| C7 | `rdeE_dv_base_answers` | level 0: both answer, no hypothesis |
| C8 | `levelClass_okComplete` (extended), `comp_okComplete` | every `rdeE`/`dv` question has a true answer on a regular tower |
| — | `levelClass.chk_sound`, `LChk_sound` | extended |
| — | `rdeE_dv_none_rejected` | rule 1 |
| — | `rdeE_no_excludes_sol`, `dv_no_excludes_sol` | the outcome kind is canonical, any `β` |
| — | `rdeE_dv_no_rejected_of_lib` | `no` is checked only where the library says `no` |
| — | `rdeE_no_models`, `dv_no_models` (v2, M1: from `LOk`); `rdeE_no_models_of_chk`, `dv_no_models_of_chk` | at ℚ-log `β`, a true (resp. accepted) `no` holds in every model (route (d)) |
| — | `rdeELib_eq_no_of_ok`, `dvLib_eq_no_of_ok`, `rdeE_dv_no_chk_iff_ok` (v2, H1) | regular P11a tower, ℚ-log `β`: a **true** `no` is the library's, so under `QLogQ` a `no` is accepted iff it is true (C-1's argument) |
| — | `rdeE_dv_no_canonical`, `rdeE_ok_nonvacuous`, `dv_ok_nonvacuous`, `rdeE_dv_pess_false` (D.2) | canonical `no`; each `LOk` case is not vacuous (a false `sol`, a false `no`, `none`); `Pess` is `False` |
| — | `no_question_free_open`, `libKind_off`, `rdeE_dv_off_not_qlogq` (D.2; v2, H1) | a `QLogQ` question with library kind `none` has no question-free tree in any `P11bLevel`; off P11a's class `rdeE`/`dv` have library kind `none` and fail `QLogQ` |
| — | `open_ok_off`, `open_bad_mut` (D.2; re-check L1, the reviewer's) | the off-class `.open_` tree that `refines` asks for satisfies `StepDecidesQ`; without the `QLogQ` antecedent it would not |

**Path coverage.** On P11a towers (the target class): `int`'s exp step asks `rdeE (i·Db₀)` and
`int`; `rdeE` at an exp level asks `pld` leaves, `rdeE` and `dv`; `dv` at an exp level asks `rdeE`
and `dv`; at log levels and level 0 nothing is asked (C7, §14.2). Every branch lands in a class of
E3 with this amendment. The end-to-end path test is M3's (the trees); D.2's controls run the
library bodies at `ℚ(x)(eˣ)` with checked, perturbed callbacks.

**Stand-ins.** None.

**Failure-site table** (section "14.7 Checklist").

| failure site | consequence | excluded by |
|---|---|---|
| a false `rdeE`/`dv` solution accepted | a wrong solution or integral downstream | `LChk_sound`, `levelClass` |
| a false `no` accepted | a wrong `no` downstream | `rdeELib_no`, `dvLib_no`, `LChk_sound` |
| a `no` accepted off P11a's class, where the driver is unspecified | an unproved `no` | `rdeE_dv_no_rejected_of_lib`, `rdeELib_no` |
| an accepted `none` read as a negative | an uncited, unproved negative | `rdeE_dv_none_rejected` |
| a correct, non-canonical solution rejected | `step_decides` fails | `levelClass`, `LChk_sound` |
| an accepted `no` and an accepted solution for one question | a verdict depending on which checked answer arrived | `rdeE_no_excludes_sol`, `dv_no_excludes_sol` |
| a question with no true answer | S28, S8, S14 unusable | `levelClass_okComplete`, `comp_okComplete` |
| the library's answer cites a question at a ℚ-log `β` | an answer conditional on an unchecked `PLDQ` | `rdeELib_ne_none`, `dvLib_ne_none`, `not_cited_of_qlog` |
| an own-data `no` used where every model is needed (`int`'s soundness, exactness and completeness) | `int`'s semantic no unjustified | `rdeE_no_models`, `dv_no_models`, `rdeE_no_models_of_chk`, `dv_no_models_of_chk` |
| level 0 or a log level unanswered | `base_decides`/`step_decides` fail at the question-free trees | `rdeE_dv_base_answers`, `dvLib_ne_none`, `rdeELib_ne_none_logTower` |
| a tree's true `no` at a `QLogQ` question rejected | `step_decides` fails (C-1) | `rdeELib_eq_no_of_ok`, `dvLib_eq_no_of_ok`, `rdeE_dv_no_chk_iff_ok` |
| `step_decides` asked where `libKind` is `none` (off P11a's class; a non-ℚ-log coefficient) | no `P11bLevel` exists (review H1) | `QLogQ`, `StepDecidesQ`, `LevelImpl`, `rdeELib_ne_none`, `dvLib_ne_none`, `prdeLib_spec`, `ldLib_spec` |

Script outputs, the mutation table, non-vacuity, routing, items 12–13, compilation and axioms: §14.7.1.


#### 14.7.1 Script outputs (re-run on v2 with the re-check's L1 factoring)

**Failure sites** (`main`'s `scripts/check_failure_sites.py … --section "14.7 Checklist" --draft
~/scratch/adr36/amendC/AmendC.lean --root ~/scratch/wt-s1build`):

```
ok   row a false `rdeE`/`dv` solution accepted: LChk_sound, levelClass
ok   row a false `no` accepted: rdeELib_no, dvLib_no, LChk_sound
ok   row a `no` accepted off P11a's class, where the driver is unspecified: rdeE_dv_no_rejected_of_lib, rdeELib_no
ok   row an accepted `none` read as a negative: rdeE_dv_none_rejected
ok   row a correct, non-canonical solution rejected: levelClass, LChk_sound
ok   row an accepted `no` and an accepted solution for one question: rdeE_no_excludes_sol, dv_no_excludes_sol
ok   row a question with no true answer: levelClass_okComplete, comp_okComplete
ok   row the library's answer cites a question at a ℚ-log `β`: rdeELib_ne_none, dvLib_ne_none, not_cited_of_qlog
ok   row an own-data `no` used where every model is needed (`int`'s soundness, exactness and completeness): rdeE_no_models, dv_no_models, rdeE_no_models_of_chk, dv_no_models_of_chk
ok   row level 0 or a log level unanswered: rdeE_dv_base_answers, dvLib_ne_none, rdeELib_ne_none_logTower
ok   row a tree's true `no` at a `QLogQ` question rejected: rdeELib_eq_no_of_ok, dvLib_eq_no_of_ok, rdeE_dv_no_chk_iff_ok
ok   row `step_decides` asked where `libKind` is `none` (off P11a's class; a non-ℚ-log coefficient): QLogQ, StepDecidesQ, LevelImpl, rdeELib_ne_none, dvLib_ne_none, prdeLib_spec, ldLib_spec
failure-site check passed (12 rows, draft AmendC.lean)
exit 0
```

**Mutation table** (`main`'s harness, `scripts/mutate_common.py` at `origin/main`, checked equal;
spec `~/scratch/adr36/amendC/mutants.json`, also `notes/decisions/0036-amendC-mutants.json`; root
`~/scratch/wt-s1build`; both modes). v2 adds CP14 (`QLogQ rdeE` without `IsLogBelowExp`), CP15
(`QLogQ dv := True`) and CP16 (`StepDecidesQ` without the `QLogQ` antecedent; re-check L1), and updates CP10's
pattern to the new `QLogQ` line; CP10 is no longer listed as a survivor. v1's run (exit 0; 15 caught
+ 1 equivalent, proofs on 11 caught + 1 listed) is in `2f2f8126`.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
CM1 rdeE checker accepts every sol: 3 #guard failures, 2 other errors -> caught
CM2 rdeE checker accepts every no: 5 #guard failures, 6 other errors -> caught
CM3 rdeE accepts none: 1 #guard failures, 2 other errors -> caught
CM4 dv checker accepts every sol: 1 #guard failures, 2 other errors -> caught
CM5 dv checker accepts every no: 4 #guard failures, 6 other errors -> caught
CM6 dv accepts none: 1 #guard failures, 2 other errors -> caught
CM7 rdeELib on every tower (drops the P11a test): 1 #guard failures, 2 other errors -> caught
CM8 dvLib on every tower (drops the P11a test): 2 #guard failures, 2 other errors -> caught
CM9 rdeELib keeps answers that cite questions (undecided read as no): 0 #guard failures, 3 other errors -> survives (equivalent: rdeELib reading a cited (undecided) driver answer as no differs from the draft only where rdeXWith combFam cites a question: on a regular P11a tower with a Q-log coefficient it cites none (rdeELib_ne_none: rdeDWith_qlog + rdeDWith_Q + not_cited_of_qlog), so the two accept the same answers there; and combFam (with B1) decided every non-Q-log probe at level 1 (1/(x^2+1), 1/(x^2+1)+t: 'no'), so no #guard reaches it. Off that domain the mutant would accept an unproved no (the draft passes the question through and cites it; with Pess := False the unknown claims nothing): a soundness difference that chk_sound excludes (its proof of the no case, rdeELib_no, needs the driver's own no) - the proofs-on run of the same edit (CP13) shows rdeELib_no's proof breaking.)
CM10 rdeELib ignores β: 2 #guard failures, 9 other errors -> caught
CM11 dvLib ignores γ: 7 #guard failures, 5 other errors -> caught
CM12 dvLib reads the driver's none as a solution 0: 5 #guard failures, 1 other errors -> caught
CM13 rdeE sol checked by recomputation too: 2 #guard failures, 2 other errors -> caught
CM14 dv sol checked by recomputation too: 3 #guard failures, 2 other errors -> caught
CM15 rdeE sol drops the coefficient: 5 #guard failures, 2 other errors -> caught
CM16 libKind rdeE always answers: 1 #guard failures, 1 other errors -> caught
summary: 15 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
CP1 LOk rdeE sol := True: 0 #guard failures, 3 other errors -> caught (proofs on)
CP2 LOk rdeE no := True: 0 #guard failures, 8 other errors -> caught (proofs on)
CP3 LOk rdeE none := True: 0 #guard failures, 1 other errors -> caught (proofs on)
CP4 LOk dv sol := True: 0 #guard failures, 3 other errors -> caught (proofs on)
CP5 LOk dv no := True: 0 #guard failures, 9 other errors -> caught (proofs on)
CP6 LOk dv none := True: 0 #guard failures, 1 other errors -> caught (proofs on)
CP7 LPess rdeE := True: 0 #guard failures, 1 other errors -> caught (proofs on)
CP8 LPess dv := True: 0 #guard failures, 1 other errors -> caught (proofs on)
CP9 LOk rdeE no gains a Q-log hypothesis (conditional meaning): 0 #guard failures, 7 other errors -> caught (proofs on)
CP10 QLogQ rdeE := True: 0 #guard failures, 3 other errors -> caught (proofs on)
CP12 LOk rdeE no drops regularity: 0 #guard failures, 8 other errors -> caught (proofs on)
CP13 (= CM9, proofs on) rdeELib reads a cited answer as no: 0 #guard failures, 3 other errors -> caught (proofs on)
CP14 QLogQ rdeE drops IsLogBelowExp (review H1): 0 #guard failures, 1 other errors -> caught (proofs on)
CP15 QLogQ dv := True (review H1): 0 #guard failures, 1 other errors -> caught (proofs on)
CP16 StepDecidesQ drops the antecedent QLogQ (T.snoc s) q (review H1; re-check L1): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 15 caught, 0 listed survivors, 0 unexplained survivors []

real	13m33.295s
user	14m27.129s
sys	0m30.510s
exit 0
```

CM9 is argued equivalent in the spec (as amendment B's BM3/Z3): it differs only where the driver
cites a question, which C5 excludes at ℚ-log `β`, and no non-ℚ-log probe at level 1 made `combFam`
leave a question undecided; its proofs-on twin CP13 breaks `rdeELib_no`. **How CP14–CP16 are
caught:** CP10, CP14 and CP15 break `rdeE_dv_off_not_qlogq` (off P11a's class `QLogQ` must fail);
CP16 (re-check L1: now deleting `StepDecidesQ`'s `QLogQ` antecedent) is caught **by meaning**:
`open_ok_off` (the off-class `.open_` tree satisfies `StepDecidesQ`) becomes false, as
`open_bad_mut` proves of the mutant's form; it also breaks `no_question_free_open`'s argument.

**Non-vacuity (item 10):** the meanings are in the tower's own data (§14.5). **Routing (item 11):**
no routing change. **Corpus reach (item 9):** none claimed. **Items 12–13:** every `no`/reject exit
has an honest input that passes and a near-honest forgery that is rejected (D.2); `ImplSound`/
`ImplDecides` are M3's (C-1 to C-6).

**Compilation and axioms:** D.1 (with C.1's unchanged parts) + C.2 + D.2 compile with 0 errors and
0 warnings, and every `#guard` passes (31.0 s, 3.36 GB peak RSS; not a timing measurement). The axiom audit (30
declarations):

```
'Risch.S1.combFam_oc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeELib_no' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dvLib_no' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeELib_ne_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dvLib_ne_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeELib_ne_none_logTower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_dv_base_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.LChk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_dv_none_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_no_excludes_sol' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dv_no_excludes_sol' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_dv_no_rejected_of_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeELib_eq_no_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dvLib_eq_no_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_dv_no_chk_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.levelClass_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.comp_okComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_no_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dv_no_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.rdeE_no_models_of_chk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.dv_no_models_of_chk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.rdeE_dv_no_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.rdeE_ok_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.dv_ok_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.rdeE_dv_pess_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.no_question_free_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.libKind_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.rdeE_dv_off_not_qlogq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.open_ok_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.S1.TC.open_bad_mut' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 14.8 M3's obligations, and the estimate (trigger 10)

**Obligations** (on `p11bLevel`, at M3; v2):
- **C-1. `step_decides` for `rdeE`/`dv`** (now under `QLogQ`: a regular P11a tower, ℚ-log `β`): a
  tree's `no` under a checked, decisive σ must be the library's (its `sol` is checked directly).
  **v2: the argument is proved in the draft** (`rdeELib_eq_no_of_ok`, `dvLib_eq_no_of_ok`,
  `rdeE_dv_no_chk_iff_ok`): a true `no` is the library's. M3 supplies only that the tree's `no` is
  true, from its soundness: P11a's stage specs are generic in the callbacks (`rdeExp_spec`,
  `derivExp_spec` take any `rde`/`deriv` meeting `RdeSpec`/`DerivSpec` and any correct `elem`), and
  checked answers meet them (C3, C4, `pld`'s checker). **v1's second bullet (non-ℚ-log `β`, path
  invariance per stage, trigger 8) is gone**: `step_decides` no longer covers those questions.
- **C-2. `refines` at `rdeE`/`dv`** against the new `libKind` cases: near-definitional (the trees
  transliterate `rdeExp`/`derivExp`; the question-free trees return C1/C2; off P11a's class the trees
  return `.open_`, matching `libKind`'s `none`).
- **C-3. `step_qlog`, `step_qlog_coeff`** for the `rdeExp`/`derivExp`/P11a-`int` trees (§14.6), in
  **path** form over every strategy: `rdeExp_qlog_full`'s site lemmas are stated for cited
  questions, so they need path forms, as amendment B's obligation 3 did (review L2).
- **C-4. Question-free trees** at P11a log levels and level 0 answer every question (C6, C7,
  `rdeELib_ne_none_logTower`).
- **C-5. `ImplSound`/`ImplExact` for `int` at a P11a exp step:** `stepExpUWith` is `stepExpR` with
  `rde := rdeXWith`; `stepExpR`'s model-generic soundness with `rdeE_no_models` at `i·Db₀` (from
  `LOk`, so exactness and completeness too: review M1).
- **C-6 (v2). Amendment B's `step_decides` change on `s1-build`:** the field in `Descent.lean` gains
  the hypothesis; `Invariance.lean`'s per-tree statements (§12.8 on `s1-build`) do not use the field
  and are unaffected. Their non-ℚ-log case (`prdeLib = none`) is no longer needed for
  `step_decides`.

**Estimate (v2; review L2).** Trigger 10 is **5,500** (the lead, 2026-11-16, recorded in §8 on
`s1-build` at `dee01454`; this branch was cut before it). M3's running total is **2,311** (§12.7 and
§12.8 on `s1-build`: `Drivers.lean` 444, `Obligations.lean` 509, `Test/SpecTowerDrivers.lean` 165,
`Invariance.lean` 1,193). Amendment C's draft is now 348 added lines against amendment B v3, plus
218 lines of tests (566; v1 393).

| item (M3, remaining) | lines |
|---|---|
| the original M3 scope (implementations per class, `ImplSound`/`ImplExact`/`ImplDecides`, `step_qlog`, `refines` composed, the end-to-end path test; §12.5.1) | 1,100–2,100 |
| amendment B's obligations: the composition into `P11bLevel` (obligations 1–5 are proved per tree) | 100–300 |
| amendment C into `Classes.lean`/`Descent.lean` + tests (this draft; with C-6) | 600 |
| trees: `rdeExp`, `derivExp`, the cancellation stages, the dispatch (about 150 body lines, M2's ratio 1.5–2.5×) | 250–400 |
| C-1 (the argument is in the draft) | 0–50 |
| C-3 (path forms) | 300–500 |
| C-2, C-4, C-5 | 100–200 |
| **M3 remaining** | **2,450–4,150** |

**M3 projected: 2,311 + 2,450–4,150 = 4,761–6,461**, so **above trigger 10 (5,500) from its
middle.** The rise from v1's 2,950–5,500 comes from the actuals, not from v2: amendment B's
obligations took 1,702 lines against §12.5.1's 650–1,400, the other driver trees 609 against
250–500, and v1's C-3 budget was low (review L2); v2's H1 fix removes v1's C-1 path invariance
(150–400). **S1 projected:** 5,624 so far (§12.8) + M3's remaining 2,450–4,150 + M4 900–1,800 + M5
200–400 = **9,174–11,974**, so trigger 9 (11,300) is reached at the upper end. Neither trigger fires
now (both stop on running totals); this is the projection the triggers ask to report.

### 14.9 The review of v1 and the lead's decisions (draft v2)

The targeted review of v1 (`notes/reviews/2026-11-17-adr36C.md`, verbatim, with the provenance
check) recommended not signing off v1, and signing off v2 once H1 and M1 are fixed. The lead
(2026-11-17):

> Decisions: (1) H1: the reviewer's recommended fix (IsLogBelowExp folded into QLogQ for rdeE/dv;
> QLogQ (T.snoc s) q → on step_decides). (2) Scope: the hypothesis covers every class, including
> amendment B's prde/ld (consistent with step_qlog/step_qlog_coeff; S26 starts at int f and asks
> only QLogQ questions). Record in amendment C v2 that this also amends amendment B's
> step_decides, with the agent's finding as the reason. Draft v2 with H1, M1, L1, L2, re-run the
> checklist, and stop for the short re-check.

**This amends amendment B's `step_decides`** (§13, signed off on its v3), as well as covering the new
classes. **The reason** is M3's obligation-1 work (§12.8 on `s1-build`, `9dad3fdc`): where `prdeLib`
is `none` (a `prde` question with a non-ℚ-log coefficient, where the library cites a leaf), the
`paramPrimX`/`paramExpX` trees under a checked, decisive strategy either fail or cite, and
`step_decides` as signed off would demand a checked answer or `.no` there. `prde`'s `none` is never
checked, and with `Pess := False` a `.no` is not sound. That is H1's mechanism at a non-ℚ-log
coefficient instead of off P11a's class. With `QLogQ (T.snoc s) q →` on `step_decides`, as on
`step_qlog`/`step_qlog_coeff` since amendment B v3, `step_decides` covers only questions where the
library answers (C5, C6, `prdeLib_spec`, `ldLib_spec`). Nothing is lost: S26 starts at `int f`
(`QLogQ` is `True`) and every question it reaches satisfies `QLogQ` by its parent's `step_qlog`, by
induction along `implComp`; S26 and S20's composition relativize their decisiveness induction to
`QLogQ`, as `step_qlog` already does. S26 is not yet proved (M4), so nothing proved is lost.

| finding | v2 |
|---|---|
| **H1** (high): off P11a's class `refines` and `step_decides` cannot both hold | `QLogQ` for `rdeE`/`dv` includes `T.IsLogBelowExp`; `step_decides` assumes `QLogQ (T.snoc s) q` for every class (amending amendment B's); C-1 reduced to its first bullet, proved in the draft (`rdeELib_eq_no_of_ok`, `dvLib_eq_no_of_ok`, `rdeE_dv_no_chk_iff_ok`); controls `no_question_free_open`, `libKind_off`, `rdeE_dv_off_not_qlogq` and `Tnp`'s regularity `#guard`s (D.2); mutants CP14–CP16, and CP10 now caught |
| **M1** (medium): `rdeE_no_models`/`dv_no_models` from an accepted `no` only | restated from `LOk` (the reviewer's proof); `_of_chk` forms added; failure-site row extended to exactness and completeness |
| **L1** (low): the log-level answers rest on an unstated lemma | `rdeELib_ne_none_logTower` (the reviewer's proof) in D.1, cited by the failure-site row |
| **L2** (low): estimate and trigger 10 | §14.8 restated: trigger 10 = 5,500, C-3 300–500, C-1's path invariance removed, M3 re-projected from actuals |

**M4 note (the re-check's L2; the lead, 2026-11-17): S20 relativizes, as an added S0 lemma.** S26's
decisiveness induction runs only over `QLogQ` questions, so S20 (`no_passthrough`) is used in a form
restricted to a predicate on the questions asked. **M4 adds this lemma to S0's lemmas and does not
edit S20.** The reviewer proved it (`~/scratch/review-adr36Cv2/Rel.lean`; `[propext, Quot.sound]`):

```lean
/-- `ImplDecides` restricted to the questions satisfying `G`. -/
def ImplDecidesOn (G : P₁.Q → Prop) (impl : Impl P₀ P₁) : Prop :=
  ∀ q, G q → ∀ (σ : Strategy P₀), Checked σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.chk q a = true) ∨ (impl q).eval σ = .no

/-- **S20 relativized**: it suffices that the level-1 program asks only `G`-questions under the
lifted strategy (what `step_qlog` supplies, `lift_checked`). -/
theorem no_passthrough_on (G : P₁.Q → Prop) {impl : Impl P₀ P₁} (hd : ImplDecidesOn G impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hG : ∀ q ∈ p.path (lift impl σ), G q)
    (hall : ∀ x, Sum.inl x ∈ (flatten impl p).path σ → σ (.inl x) ≠ none) :
    ∀ q, Sum.inr q ∉ (flatten impl p).path σ
```

Its proof is S20's plus two lines per branch. The path hypothesis `hG` has `step_qlog`'s shape
(checked strategies; `lift impl σ` is checked by `lift_checked`).

### 14.10 The re-check of v2, and sign-off (2026-11-17)

The re-check (`notes/reviews/2026-11-17-adr36Cv2.md`, verbatim, with the provenance check) found no
high or medium findings, closed H1, M1, L1 and L2 of v1, and recommended signing off v2 as drafted.
The lead:

> Amendment C re-check: copy ~/scratch/review-adr36Cv2/REPORT.md verbatim into notes/reviews/ with
> the provenance check. Then:
> - L1: factor step_decides through StepDecidesQ and add the reviewer's open_ok_off control with
>   open_bad_mut's refutation (SDQ.lean), so CP16 is caught by meaning.
> - L2: record no_passthrough_on's statement (Rel.lean) in §14.9 as an M4 note: add it to S0's
>   lemmas rather than editing S20.
> Record amendment C as signed off by the lead on v2 (plus L1's factoring), merge it (docs-only,
> under the lock), apply the step_decides change to s1-build, and build the rdeExp trees and M3
> under triggers 8–10.

And, on §14.8's projection: "Triggers 9 and 10 stay as they are (this projection rose from earlier
work exceeding its estimates, which is what the triggers exist to catch)."

| re-check finding | resolution |
|---|---|
| **L1** CP16 caught only by an argument mismatch | `StepDecidesQ` factored out (E4, §14.4); `open_ok_off`/`open_bad_mut` added to D.2; CP16 now deletes `StepDecidesQ`'s antecedent and is caught by `open_ok_off` failing (§14.7.1) |
| **L2** say how S20 relativizes | the M4 note above |

**The only definition change after v2 is L1's factoring** (`StepDecidesQ`, the same proposition).
The checklist re-run on it is in §14.7.1.

### 14.11 Amendment found during M4: `base_decides` in `step_decides`' form (2026-11-17)

**Found at M4** (§12.18): S26 (`specAnswer_ne_unknown`), and S23 with it, did not follow from
`P11bLevel`'s fields as signed off. E4's `base_decides` said only that level 0's tree for a non-`pld`
question is not `.open_`, so it allowed an answer the checker rejects. `flatten` passes such an
answer through, the library oracle does not answer implemented questions, and the specification
answers `unknown` at level 0. `refines` does not exclude it (it compares outcome kinds only).
**Reason lemma** (`Risch/Spec/Tower/Headlines.lean`, standard axioms):
`base_unchecked_unknown (L : LevelImpl) (f : Lvl 0) a (ha : ∀ σ, (implComp L Tower.base (LQ.int f)).eval σ = .ans a) (hc : chk (LQ.int f) a = false) : ∃ qs, specAnswer L Tower.base f = .unknown qs`.

The lead (2026-11-17):

> Option 1, signed off: strengthen LevelImpl.base_decides to step_decides' form (a checked answer
> or .no), with the control: a forged unchecked base answer is rejected by the new field. Record it
> in the ADR as an amendment found during M4, with base_unchecked_unknown as the reason. Then finish
> S26, S23 and S25. Before M4's milestone merge: add ADR 0036's statement check
> (Test/Adr36Statements.lean, its negative-control script, fullsuite.sh and ci.yml lines, per
> checklist item 14), a full lake build, and the headline tests with measured time and peak
> memory. Trigger 9 still applies.

**The changed field** (`Risch/Spec/Tower/Interface.lean`, commit `ca418104`):

```lean
  base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (base q) →
      (∃ a, (base q).eval σ = .ans a ∧ (levelClass.{u} Tower.base).chk q a = true) ∨
        (base q).eval σ = .no  -- amendment found during M4 (§14.11): `step_decides`' form
```

(was: `base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, (base q).eval σ ≠ .open_`). No `QLogQ`
antecedent: level 0 answers every implemented question (C7, amendment B's obligation 4).
**Consequences:** S24 holds for every `LevelImpl` and is unaffected (a stronger field narrows the
class). `p11bLevel`'s base meets it (`baseImpl_decides`, from `libOut_checked` and
`libOut_base_ne_open`). **Control:** the forged level-0 tree `.ret (.ans none)` for `int f` (the
semantic no returned as an answer, which `LChk` never accepts) satisfies the old field
(`forged_base_old_field`) and is rejected by the new one (`forged_base_rejected`).

### 14.12 Second amendment found during M4: S23, S25, S26 stated for `p11bLevel` (2026-11-17)

**Found at M4** (§12.19), after §14.11's amendment: S26 (and S23 with it) still did not follow from
`P11bLevel`'s fields. **S0's `lift` reads an implementation's `.no` as no answer** (`none`), so under
the library strategy a step tree that asks a lower question whose composed implementation says
`.no` is not decisive on the lifted strategy, and `step_decides` says nothing about that tree. No
other field excludes an unchecked `.ans` from it (`step_sound`/`step_exact` constrain only `.no`,
the `step_qlog` fields only the questions asked, `refines` only outcome kinds); an unchecked `.ans`
is passed through and cited, so the report would be `unknown`. **The case is real**
(`~/scratch/adr36/m4/Probe26.lean`, now a permanent `#guard` in `Test/SpecTowerHeadlines.lean`): at
`ℚ(x)(eˣ)(log x)`, `p11bLevel`'s step tree for `int (eˣ·log x)` asks `li` and then `int` one level
down; the lower `int` is `.no`, so the lifted strategy is `none` there:
`[("li","ans",false),("int","no",true)]`. `p11bLevel` itself is unaffected: under the library
oracle its composed trees compute the library's outcome exactly (`implComp_lib`), whose answers are
checked (`libOut_checked`).

**Options considered:** a `P11bLevel` field `lib_decides` (the composed tree under the library
oracle gives a checked answer or `.no` at every `QLogQ` question) — **rejected as near-circular**,
since it restates S26 at the composed level; a change to S0's vocabulary (decisiveness composed
through a lower `.no`) — **deferred** (known limitation below); stating S23, S25 and S26 for the
concrete `p11bLevel` — **adopted**. The lead (2026-11-17):

> Option 3: restate S23, S25 and S26 for p11bLevel (signed-off statement changes, signed off
> here); S24 stays generic over every LevelImpl. Record in the ADR, as an amendment found during
> M4, why: P11bLevel's fields do not compose decisiveness through a lower .no (S0's lift reads it
> as no answer; Probe26's ℚ(x)(eˣ)(log x) case), so generic forms would need either a field that
> restates S26 (rejected as near-circular) or a change to S0's vocabulary. Record the latter as a
> known limitation to address when a second instance needs generic headlines (S3 or later), in
> ADR 0034 §6 as well. Then finish S26, S23 and S25, the statement check (item 14), the full build
> and the headline tests, under trigger 9.

**The restated statements** (`Risch/Spec/Tower/Headlines.lean`; Appendix A's with `(L : P11bLevel)`
removed and `L.toLevelImpl` replaced by `p11bLevel.toLevelImpl`; nothing else changed):

```lean
theorem risch_verdict_eq_spec {n : ℕ} (T : Tower n) (f : Lvl n) :
    verdictR (risch T f) = verdictA (specAnswer p11bLevel.{u}.toLevelImpl T f)

theorem specAnswer_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) :
    ∀ qs, specAnswer p11bLevel.{u}.toLevelImpl T f ≠ .unknown qs

theorem specAnswer_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    {qs : List (Comp.{u} T).Q} (h : specAnswer p11bLevel.{u}.toLevelImpl T f = .unknown qs)
    {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec p11bLevel.{u}.toLevelImpl T f) →
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q) ∧
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c)
```

**S24 `specAnswer_sound` stays generic over every `LevelImpl`** (proved at M4, §12.18).

**Known limitation** (also ADR 0034 §6.4): headlines in S26's and S23's style cannot be stated over
an interface of per-level fields until S0 can compose decisiveness through a lower `.no` (S0's
`lift` reads `.no` as `none`, so `step_decides`' decisiveness hypothesis fails on paths that pass a
lower `no` up). To address when a second instance needs generic headlines (S3 or later): either a
`lift` variant that records a lower `.no` as a decided answer for decisiveness, or a field form of
`step_decides` over strategies decisive except at lower `.no`s.

## Appendix C.1: `AmendB.lean` (amendment B draft v3, signed off)

```lean
import Risch.Spec.Tower.Level
import Risch.Tower.ModelOver
import Risch.B1.Comb
import Risch.Run.S14
import Risch.Run.Question
import Risch.DifferentialAlgebra.Elementary
import Risch.QLog.Headline
import Risch.QLog.Drv
import Risch.P11b.Spec.RunWAll
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.DrvsTotal
import Risch.P11b.Spec.DrvsQs
import Risch.P11b.Spec.RdeFromParam
import Risch.P11b.Spec.LogDeriv3Spec
import Risch.P11b.Spec.LogDeriv3Total
import Risch.Run.CitedUndecided

/-!
# ADR 0036 amendment B (DRAFT): the `prde` and `ld` classes

M1's `Risch/Spec/Tower/Classes.lean` and `Descent.lean` with amendment B applied (E3a/E3 answers,
meanings, checkers, `levelClass.chk_sound`; S28 extended). Draft only, compiled against M1.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open scoped Differential

universe u

/-! ## E3: the level's question classes (ADR 0034 §6.1's O2, O3, O4, O5; amended in v3, re-review M1) -/

/-- **E3a.** The questions about level `n`: limited integration (O3), the Risch DE (O4, its `m = 1`
form), integration (O2), and the PLD leaf question (O5). **Amendment B:** the parametric Risch DE
`prde g M rhs` (O4's parametric form: `y′ + g·y = Σ cᵢ·rhsᵢ`, `cᵢ` constant) and the log-derivative
question `ld α` (is `α` a `z′/z`?), checked by recomputation (D12). Their meanings are conditional on
`g` (resp. `α`) having ℚ-log form, `drvs_qlog`'s precondition, as `pld`'s `no` is conditional on
regularity: the bodies ask them with coefficients proved ℚ-log only non-constructively
(`qlog_log_descent`, `ev0_qlog`), so a presentation is not computable (amendment B, §13.3).
**`rde` is presented by ℚ-log data** (v3): `rde c hs g'` asks `y′ + g·y = g'` for the coefficient
`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`). -/
inductive LQ (n : ℕ) where
  | li (α η : Lvl n)
  | rde (c : Lvl n) (hs : List (ℚ × Lvl n)) (g' : Lvl n)
  | int (a : Lvl n)
  | pld (η α : Lvl n)
  | prde (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
  | ld (α : Lvl n)
  deriving DecidableEq

/-- The `rde` coefficient of a ℚ-log presentation (a zero `hᵢ` contributes `0′/0 = 0`). -/
def rdeCoeff {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) : Lvl n :=
  T.D c + (hs.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

/-- **The presented coefficient has ℚ-log form** (zero arguments dropped). -/
theorem rdeCoeff_qlog {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm (rdeCoeff T c hs) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  refine ⟨c, hs.filter (fun p => p.2 ≠ 0), fun p hp => by simpa using (List.mem_filter.mp hp).2, ?_⟩
  unfold rdeCoeff
  congr 1
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    by_cases hp : p.2 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, ih, map_zero, div_zero, mul_zero, zero_add]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, ih]

/-! ### Amendment B: the library procedures the `prde` and `ld` classes recompute (D12) -/

section AmendB
open Risch.QLog

deriving instance DecidableEq for Risch.Rde.ParamRdeAns
deriving instance DecidableEq for Risch.Rde.LogDerivAns

/-- The key step: on a regular tower, `combFam` leaves no ℚ-log question undecided, so a cited
ℚ-log question is impossible (K1-B3 `b1At_qlog` + `combFam_decides`). -/
theorem not_cited_of_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : PLDQ T)
    (hq : q.QLog) : ¬ CitedBy combFam q := by
  intro hc
  have hreg' := isRegularTower_prefix T hreg q.j (by have := q.hj; omega)
  have hb := b1At_qlog _ hreg' q.b q.α hq
  exact (combFam_decides _ _ _).2 (Or.inr hb) hc

/-- **B1.** The library's parametric RDE answer (`(drvs combFam T).param`, P11b's driver) when it
cites no question; `none` otherwise. The `prde` checker accepts exactly this (D12). -/
def prdeLib {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n) :
    Option (ParamRdeAns (Lvl n) M) :=
  match (drvs combFam T).param g M rhs with
  | some (a, []) => some a
  | _ => none

/-- **B2.** The library's log-derivative answer (`logDeriv3 combFam`) when it cites no question. -/
def ldLib {n : ℕ} (T : Tower n) (α : Lvl n) : Option (LogDerivAns (Lvl n)) :=
  match logDeriv3 combFam T α with
  | some (a, []) => some a
  | _ => none

/-- **B3. What a parametric answer means**, over every model (P11b's `BelowSpec`, per question):
it passes the check and spans every solution with constant coefficients. -/
def PrdeMeans {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (a : ParamRdeAns (Lvl n) M) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n g) (fun i => emb C n (rhs i)) ∧
      (ParamRdeAns.map (emb C n) a).Spans (emb C n g) (fun i => emb C n (rhs i))

/-- **B4. What a log-derivative answer means**, in the tower's own data (P11b's `LdSpec`). -/
def LdMeans {n : ℕ} (T : Tower n) (α : Lvl n) : LogDerivAns (Lvl n) → Prop
  | .yes z => z ≠ 0 ∧ α = T.D z / z
  | .no => ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z

/-- **B5. `prdeLib` answers on a regular tower, and its answer means what it says**: the driver
never fails (`drvs_param_ne_none`), cites only ℚ-log questions (`drvs_qlog`, the presentation
supplying its precondition), each cited question undecided by `combFam` (`drvs_allCited`), which
`not_cited_of_qlog` excludes; so it cites none, and `drvs_spec` gives the meaning. -/
theorem prdeLib_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (g : Lvl n) (M : ℕ)
    (rhs : Fin M → Lvl n) (hg : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    ∃ a, prdeLib T g M rhs = some a ∧ PrdeMeans.{u} T g M rhs a := by
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp
    (drvs_param_ne_none combFam combFam_correct T hreg g rhs)
  have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T hreg q
      ((drvs_qlog combFam T hreg).1 _ _ _ a qs hg hp q hq)
      ((drvs_allCited combFam T).1 _ _ _ a qs hp q hq)
  subst hnil
  refine ⟨a, by unfold prdeLib; rw [hp], fun C _ _ _ => ?_⟩
  obtain ⟨h1, h2⟩ := (drvs_spec C combFam combFam_correct T hreg).1 _ _ _ a [] hp
  exact ⟨h1, h2 (fun q hq => by cases hq)⟩

/-- **B6. `ldLib` answers on a regular tower, and its answer means what it says** (as B5, with
`logDeriv3_ne_none`, `drvs_qlog`'s and `drvs_allCited`'s third clauses, and `logDeriv3_spec`). -/
theorem ldLib_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n)
    (hα : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α) :
    ∃ a, ldLib T α = some a ∧ LdMeans T α a := by
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp
    (logDeriv3_ne_none combFam combFam_correct T hreg α)
  have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T hreg q
      ((drvs_qlog combFam T hreg).2.2 _ a qs hα hp q hq)
      ((drvs_allCited combFam T).2.2 _ a qs hp q hq)
  subst hnil
  refine ⟨a, by unfold ldLib; rw [hp], ?_⟩
  have hs' := logDeriv3_spec combFam combFam_correct T hreg α
  rw [hp] at hs'
  cases a with
  | yes z => exact hs'
  | no => exact hs' (fun q hq => by cases hq)

end AmendB

/-- **Their answers** (v3). Implemented classes (`li`, `rde`, `int`): `some` a solution, checked; or
`none`, the **semantic no**, meaning `Pess` and NEVER accepted by the checker. The leaf `pld` has
both (a negative is the library oracle's `no`, re-checked by recomputation, D12).
**The passed-through-no rules** (re-review M1):
1. implementations never return `.ans none` (its `chk` is false, so it would be passed through and
   cited); their negatives stay explicit `.no` under `ImplSound`;
2. trees and continuations treat a passed-through semantic no (`some none`, from a correct
   strategy) as negative, as they treat `none` (see `spec`).
**Amendment B (v2):** `prde` answers `some` the library's basis (D12, canonical) and `ld` answers
`some yes z` (checked semantically, as `pld`'s yes: any correct `z`, rule 9c (a′); review H1) or
`some no` (the library's, by recomputation, canonical). `none` is the semantic no of the
non-ℚ-log case and is NEVER accepted (review M1), so rule 1 holds for them as written: a question
the library cannot answer uncited is passed through and cited, and with `Pess := False` the
resulting `unknown` claims nothing. -/
abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
  | .li _ _ => Option (Lvl n × Lvl n)
  | .rde _ _ _ => Option (Lvl n)
  | .int a => Option (TowerIntegralCert T a)
  | .pld _ _ => ExpLogDerivAns (Lvl n)
  | .prde _ M _ => Option (ParamRdeAns (Lvl n) M)
  | .ld _ => Option (LogDerivAns (Lvl n))

/-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
model `MO C n` (no realization appears). `pld` is in the tower's own data. -/
def LPess {n : ℕ} (T : Tower n) : LQ n → Prop
  | .li α η => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η
  | .rde c hs g' => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n (rdeCoeff T c hs) * y = emb C n g'
  | .int a => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α
  | .prde _ _ _ => False   -- always answered on a regular tower (B5): faithful (D13)
  | .ld _ => False         -- always answered on a regular tower (B6): faithful (D13)

/-- **E3b. Meanings** (ADR 0034 §6.3: positive meanings stated before any completeness claim, in
the tower's own data, exactly what the checkers decide; `checkTowerIntegral_sound_gen` carries
`int`'s to every realization). The semantic no means `Pess` (v3). -/
def LOk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Prop
  | .li α η, some (b, c) => T.D c = 0 ∧ α = T.D b + c * η
  | .rde c hs g', some y => T.D y + rdeCoeff T c hs * y = g'
  | .int a, some c => checkTowerIntegral T a c = true
  | .li α η, none => LPess.{u} T (.li α η)
  | .rde c hs g', none => LPess.{u} T (.rde c hs g')
  | .int a, none => LPess.{u} T (.int a)
  | .pld η α, .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | .pld η α, .no => IsRegularTower T →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α)
  | .pld _ _, .undecided => False
  | .prde g M rhs, x => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g) →
      ∃ a, x = some a ∧ PrdeMeans.{u} T g M rhs a
  | .ld α, some (.yes z) => z ≠ 0 ∧ α = T.D z / z          -- v2 (review H1): unconditional
  | .ld α, some .no => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) →
      LdMeans T α .no
  | .ld α, none => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) →
      False

def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
  | .li α η, some (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
  | .rde c hs g', some y => decide (T.D y + rdeCoeff T c hs * y = g')
  | .int a, some c => checkTowerIntegral T a c
  | .li _ _, none => false
  | .rde _ _ _, none => false
  | .int _, none => false
  | .pld η α, .yes m z => decide (z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z)
  | .pld η α, .no => match combFam T η α with | .no => true | _ => false
  | .pld _ _, .undecided => false
  | .prde _ _ _, none => false                                  -- v2 (review M1): rule 1
  | .prde g M rhs, some a => decide (some a = prdeLib T g M rhs)  -- D12: the library's answer
  | .ld α, some (.yes z) => decide (z ≠ 0 ∧ α = T.D z / z)       -- v2 (review H1): as `pld`'s yes
  | .ld α, some .no => decide (ldLib T α = some .no)             -- D12: the library's no
  | .ld _, none => false                                         -- v2 (review M1): rule 1

/-- **E3d.** The level's question class. -/
def levelClass {n : ℕ} (T : Tower n) : Problems where
  Q := LQ n
  A := LA T
  Ok := LOk.{u} T
  chk := LChk T
  chk_sound := by
    intro q a h
    cases q with
    | li α η =>
      rcases a with _ | ⟨b, c⟩
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | rde c hs g' =>
      rcases a with _ | y
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | int x =>
      rcases a with _ | c
      · cases h
      · exact h
    | pld η α =>
      cases a with
      | yes m z => simp only [LChk, decide_eq_true_eq] at h; exact h
      | no =>
        intro hreg hη
        have hc := combFam_correct T hreg η α hη
        dsimp only at hc
        cases hcf : combFam T η α with
        | no => rw [hcf] at hc; exact hc
        | yes m z => simp [LChk, hcf] at h
        | undecided => simp [LChk, hcf] at h
      | undecided => cases h
    | prde g M rhs =>
      rcases a with _ | a
      · cases h
      · intro hreg hg
        simp only [LChk, decide_eq_true_eq] at h
        rw [h]; exact prdeLib_spec T hreg g M rhs hg
    | ld α =>
      rcases a with _ | (z | _)
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
      · intro hreg hα
        simp only [LChk, decide_eq_true_eq] at h
        obtain ⟨a, ha, hm⟩ := ldLib_spec T hreg α hα
        rw [h] at ha; cases ha; exact hm
  Pess := LPess.{u} T

/-- Checker soundness, as a named lemma (`levelClass`'s field). -/
theorem LChk_sound {n : ℕ} (T : Tower n) (q : LQ n) (a : LA T q) (h : LChk T q a = true) :
    LOk.{0} T q a :=
  (levelClass.{0} T).chk_sound q a h

/-- **`none` is never accepted** for `prde` or `ld` (amendment B v2, review M1), on any tower: the
passed-through-no rule 1 holds as written for them (a semantic no is never a checked answer). -/
theorem prde_ld_none_rejected {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (α : Lvl n) : LChk T (.prde g M rhs) none = false ∧ LChk T (.ld α) none = false :=
  ⟨rfl, rfl⟩

/-- The empty class (below level 0). -/
def emptyClass : Problems where
  Q := Empty
  A := fun e => e.elim
  Ok := fun e => e.elim
  chk := fun e => e.elim
  chk_sound := fun e => e.elim
  Pess := fun e => e.elim

/-- **E5a.** Everything below level `n`: every lower level's class, nested by `Problems.plus`. -/
def CompBelow : {n : ℕ} → Tower n → Problems
  | 0, .base => emptyClass
  | _, .snoc T _ => Problems.plus (CompBelow T) (levelClass.{u} T)

/-- **E5c. The composed class** of `T` (ADR 0034 §4.1's `Comp T`): citations range over it. -/
abbrev Comp {n : ℕ} (T : Tower n) : Problems := Problems.plus (CompBelow.{u} T) (levelClass.{u} T)

/-- The leaf hypothesis of S27 holds: every `pld` question has a true answer (excluded middle). -/
theorem pld_okComplete {m : ℕ} (T' : Tower m) (η α : Lvl m) :
    ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a := by
  classical
  let _ : Differential (Lvl m) := ⟨T'.D⟩
  by_cases h : IsExpLogDerivElt η α
  · obtain ⟨k, z, hz, he⟩ := h
    exact ⟨.yes k z, hz, he⟩
  · exact ⟨.no, fun _ _ => h⟩

/-! ## E8: route (d), checked (review H2 (d)): v1's procedure specs give the descent lemma

For each implemented class on a regular tower: a solution in the tower's own data `Lvl n`, or none
in ANY model `MO C n` (exactly `LPess`). From v1's signed-off procedure specs with the library
oracle `combFam`; `rde` only for a ℚ-log coefficient (`DrvQ`'s first clause assumes it). -/

section RouteD
open Risch.QLog

/-- **`int`: descent from v1.** -/
theorem int_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (a : Lvl n) :
    (∃ c : TowerIntegralCert T a, checkTowerIntegral T a c = true) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a) := by
  cases h : runUW combFam T a with
  | int v logs roots => exact .inl ⟨_, runUW_int_check combFam T a v logs roots h⟩
  | no => exact .inr fun C _ _ _ => runUW_no C combFam combFam_correct T hreg a h
  | undecided qs =>
    exfalso
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
      (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct T hreg a qs h).1
    exact not_cited_of_qlog T hreg q (runUW_qlog_all combFam T hreg a qs h q hq)
      (runUW_cited combFam T a qs h q hq)
  | internalError => exact absurd h (runUW_total combFam combFam_correct T hreg a).1
  | notYetImplemented => exact absurd h (runUW_total combFam combFam_correct T hreg a).2

/-- **`li`: descent from v1** (its questions are ℚ-log unconditionally, `drvs_qlog`). -/
theorem li_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α η : Lvl n) :
    (∃ b c : Lvl n, T.D c = 0 ∧ α = T.D b + c * η) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η := by
  obtain ⟨r, qs, hli, hr⟩ := drvs_li_total combFam combFam_correct T hreg α η
  have hnil : ∀ q ∈ qs, False := fun q hq =>
    not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).2.1 α η r qs hli q hq)
      ((drvs_allCited combFam T).2.1 α η r qs hli q hq)
  cases r with
  | sol b c =>
    left
    have := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg α η
    rw [hli] at this
    exact ⟨b, c, this⟩
  | no =>
    right
    intro C _ _ _
    have := drvs_li_spec C combFam combFam_correct T hreg α η
    rw [hli] at this
    exact this (fun q hq => (hnil q hq).elim)
  | fail => exact absurd rfl hr

/-- **`rde`: descent from v1 only for a ℚ-log coefficient** (`DrvQ`'s first clause assumes it). -/
theorem rde_descent_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (g g' : Lvl n)
    (hg : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    (∃ y : Lvl n, T.D y + g * y = g') ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g' := by
  have hspec := fun (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] =>
    rdeFromParam_spec T hreg C (drvs combFam T).param
      (drvs_spec C combFam combFam_correct T hreg).1 g g'
  cases h : rdeFromParam (drvs combFam T).param g g' with
  | sol y =>
    have := rdeFromParam_spec T hreg (AlgebraicClosure ℚ) (drvs combFam T).param
      (drvs_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg).1 g g'
    rw [h] at this; exact .inl ⟨y, this⟩
  | no => exact .inr fun C _ _ _ => by have := hspec C; rw [h] at this; exact this
  | undecided qs =>
    exfalso
    obtain ⟨hne, a, ha⟩ := rdeFromParam_qs _ g g' qs h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    exact not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).1 g 1 ![g'] a qs hg ha q hq)
      ((drvs_allCited combFam T).1 g 1 ![g'] a qs ha q hq)
  | err =>
    exact absurd h (rdeFromParam_ne_err _ g g'
      (drvs_param_ne_none combFam combFam_correct T hreg g ![g']))

end RouteD

/-! ## E9: `OkComplete (Comp T)` on regular towers (v3; re-review M1) -/

/-- **Every level question has a true answer on a regular tower**, from route (d) (E8) and the
semantic no (E3): ADR 0034's S8 and S14 then apply as signed off, with no amendment. -/
theorem levelClass_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (levelClass.{u} T) := by
  intro q
  cases q with
  | li α η =>
    rcases li_descent.{u} T hreg α η with ⟨b, c, hc, he⟩ | h
    · exact ⟨some (b, c), hc, he⟩
    · exact ⟨none, h⟩
  | rde c hs g' =>
    rcases rde_descent_qlog.{u} T hreg (rdeCoeff T c hs) g' (rdeCoeff_qlog T c hs) with
      ⟨y, hy⟩ | h
    · exact ⟨some y, hy⟩
    · exact ⟨none, h⟩
  | int a =>
    rcases int_descent.{u} T hreg a with ⟨c, hc⟩ | h
    · exact ⟨some c, hc⟩
    · exact ⟨none, h⟩
  | pld η α => exact pld_okComplete T η α
  | prde g M rhs =>
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    by_cases hg : QLog.IsQLogForm g
    · obtain ⟨a, -, hm⟩ := prdeLib_spec.{u} T hreg g M rhs hg
      exact ⟨some a, fun _ _ => ⟨a, rfl, hm⟩⟩
    · exact ⟨none, fun _ hg' => absurd hg' hg⟩
  | ld α =>
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    by_cases hα : QLog.IsQLogForm α
    · obtain ⟨a, -, hm⟩ := ldLib_spec T hreg α hα
      cases a with
      | yes z => exact ⟨some (.yes z), hm⟩
      | no => exact ⟨some .no, fun _ _ => hm⟩
    · exact ⟨none, fun _ hα' => absurd hα' hα⟩

theorem okComplete_plus {P₀ P₁ : Problems} (h₀ : OkComplete P₀) (h₁ : OkComplete P₁) :
    OkComplete (Problems.plus P₀ P₁) := by
  intro q
  cases q with
  | inl q => exact h₀ q
  | inr q => exact h₁ q

theorem compBelow_okComplete : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    OkComplete (CompBelow.{u} T)
  | 0, .base, _ => fun e => e.elim
  | _, .snoc T _, hreg =>
    okComplete_plus (compBelow_okComplete T hreg.of_snoc) (levelClass_okComplete T hreg.of_snoc)

/-- **S28 (`OkComplete (Comp T)` on regular towers; ADR 0034 §4.1 obligation 2, met as signed
off).** -/
theorem comp_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (Comp.{u} T) :=
  okComplete_plus (compBelow_okComplete T hreg) (levelClass_okComplete T hreg)

/-! ## E4–E5g with amendment B (v2, review M3): compiled here so `QLogQ`'s and `libKind`'s new
cases are checked now. Verbatim from v3's Appendix A except the marked amendment-B edits;
`emptyClass`, `CompBelow` and `Comp` are above. -/

/-- **E4a. `LevelImpl`.** For every regular tower step `T.snoc s`, an implementation of the step's
level questions by programs over the level below; and of level 0's by computation. The fields
are S1's per-implementation obligations (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are
always `open` (passed through to the oracle): they are the leaves, at level 0 too (review L1).
`LevelImpl` is the contract SOUNDNESS needs (S24 holds for every `LevelImpl`). The never-`unknown`
and verdict statements (S23, S25, S26) need more, and are stated for `P11bLevel` (E5g, review
H1): implementations whose trees refine the P11b provenance bodies and ask only ℚ-log `pld`
questions.
**Amendment B (v2, review M3): `prde` and `ld` are IMPLEMENTED questions, not leaves.** So
`base_decides`/`step_decides` apply to them, `levelOracle` still answers only `pld`, and
`pld_open`/`base_pld_open` are unchanged. `base` answers them at level 0 by computation, with an
answer its checker accepts: exactly `prdeLib Tower.base …` for `prde`, and a correct `yes` or
`ldLib Tower.base α`'s `no` for `ld`. Their trees at a step are the P11b bodies that run `param`
and `logDeriv3` (M2), so under `step_decides` a `prde` tree must equal `prdeLib` **value by
value** under every checked, decisive strategy, and an `ld` tree's `no` must be `ldLib`'s (its
`yes` is checked semantically): M3's value-level obligations (§13.7). -/
structure LevelImpl where
  base : Impl emptyClass (levelClass.{u} Tower.base)
  step : ∀ {n : ℕ} (T : Tower n) (s : Step n), Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  base_sound : ImplSound base
  step_sound : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplSound (step T s)
  base_exact : ImplExact base
  step_exact : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplExact (step T s)
  base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, (base q).eval σ ≠ .open_
  step_decides : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
      ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (step T s q) →
        (∃ a, (step T s q).eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨
          (step T s q).eval σ = .no
  pld_open : ∀ {n} (T : Tower n) (s : Step n) η α σ, (step T s (LQ.pld η α)).eval σ = .open_
  base_pld_open : ∀ η α σ, (base (LQ.pld η α)).eval σ = .open_

/-! ## E5: the composed class and the specification program -/

/-- **E5b.** The composed implementation of a level's questions over everything below
(S0's `flatten`, iterated; `implSound_comp` and `flatten_complete` compose its obligations). -/
def implComp (L : LevelImpl.{u}) : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{u} T) (levelClass.{u} T)
  | 0, .base => L.base
  | _, .snoc T s => fun q => flatten (implComp L T) (L.step T s q)

/-- **E5d. The specification program** for `∫ f` on `T`: the tower check (data-level
`invalidTower`), then the level question `int f`, flattened through every level below. -/
def spec (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Prog (Comp.{u} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  match checkTower T with
  | .relation w => .ret (.invalid w)
  | _ => flatten (implComp L T) (.ask (LQ.int f) fun o => match o with
      | some (some c) => .ret (.pos c)
      | some none => .ret .neg   -- a passed-through semantic no is negative (rule 2, E3)
      | none => .ret .neg)

/-- **E5e. The library oracle:** the deterministic `combFam` answers `pld` questions (the leaves);
nothing else is asked of an oracle (every other question is implemented). -/
def levelOracle {n : ℕ} (T : Tower n) : Oracle (levelClass.{u} T) := fun q => match q with
  | .pld η α => some (combFam T η α)
  | _ => none

def oracleBelow : {n : ℕ} → (T : Tower n) → Oracle (CompBelow.{u} T)
  | 0, .base => fun e => e.elim
  | _, .snoc T _ => fun q => match q with
    | .inl q => oracleBelow T q
    | .inr q => levelOracle T q

def libOracle {n : ℕ} (T : Tower n) : Oracle (Comp.{u} T) := fun q => match q with
  | .inl q => oracleBelow T q
  | .inr q => levelOracle T q

/-- **E5f. The specification's answer** (review M4: for proofs and M5's measurement only, NOT an
entry point). S0's report of the specification program under the library oracle. The user-facing
run stays `risch`, proved to refine this tree on verdicts (S23); ARCHITECTURE v2 §2.7's decision
("`Prog` is not adopted as the executable representation") stands. `noncomputable` keeps it out
of compiled code; M5's harness evaluates a test-local copy, checked equal by `rfl`. -/
noncomputable def specAnswer (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{u} T).Q Unit :=
  report (libOracle T) (spec L T f)

/-! ## E5g: the concrete implementation's interface (review H1) -/

/-- The ℚ-log shape of a `pld` question at level `T` (`b1At_qlog`'s precondition: `η = Db`, `α` of
ℚ-log form). Other questions are unconstrained. -/
def QLogQ {n : ℕ} (T : Tower n) : LQ n → Prop
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ∃ b, η = T.D b ∧ QLog.IsQLogForm α
  | .prde g _ _ => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g  -- amendment B
  | .ld α => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α        -- amendment B
  | _ => True

/-- Outcome kinds, to compare a composed implementation with a library procedure. -/
def ioutKind {A : Type} : IOut A → Option Bool
  | .ans _ => some true
  | .no => some false
  | .open_ => none

/-- The library's outcome on a level question, with the library oracle `combFam`: `int` by
`runUW`, `li` by the drivers' LimitedIntegrate, `rde` by `rdeFromParam`; `pld` is a leaf (`none`:
never implemented). -/
def libKind {n : ℕ} (T : Tower n) : LQ n → Option Bool
  | .int a => match runUW combFam T a with
    | .int .. => some true
    | .no => some false
    | _ => none
  | .li α η => match (drvs combFam T).li α η with
    | some (.sol _ _, _) => some true
    | some (.no, _) => some false
    | _ => none
  | .rde c hs g' => match rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' with
    | .sol _ => some true
    | .no => some false
    | _ => none
  | .pld _ _ => none
  -- amendment B (v2, review M3; a definition change for sign-off): an answer iff the library
  -- answers with no cited question (`prdeLib`/`ldLib`); otherwise the question is passed through
  | .prde g M rhs => match prdeLib T g M rhs with
    | some _ => some true
    | none => none
  | .ld α => match ldLib T α with
    | some _ => some true
    | none => none

/-- **E5g. `P11bLevel`: the concrete implementation's interface** (review H1). A `LevelImpl`
whose trees
- **ask only ℚ-log `pld` questions** (`step_qlog`: the per-step analogue of K1-S `runUW_qlog`,
  proved in the build from the site lemmas, as `runUW_qlog_all` is), and
- **refine the P11b provenance bodies** (`refines`: under the library oracle, every level question's
  composed tree has the library's outcome; the build proves it from each body's `Refines` lemma
  (D7, the pilots' `eval_eq`) by `eval_flatten`, level by level).

The build provides one, `p11bLevel`, whose trees are the P11b bodies'. S23, S25 and S26 are stated
for every `P11bLevel`, so they use nothing of `p11bLevel` beyond these fields; until M3 delivers it
they are statements about an interface with no instance yet (re-review L4; triggers 4 and 6 guard
its construction). `step_qlog` is over CHECKED strategies (re-review L1), all S26 needs.
**Amendment B (v2, review M2):** `step_qlog_coeff` asks the `prde`/`ld` questions' coefficients to
be of ℚ-log form whatever answers the tree receives (over EVERY strategy): their coefficients are a
function of the question and the tower, not of the answers (`coreG`'s `b₀ + j·η₀`, `paramPrimX0`'s
`α`s). So it covers the CORRECT strategies that `step_exact` (`ImplExact`) and `CompleteProg`
quantify over, as well as the checked ones of `step_sound`, where the conditional meanings
(`LOk`'s ℚ-log hypothesis) need it.
**Amendment B (re-review H1): both fields assume `QLogQ (T.snoc s) q`.** A `prde`/`ld` question
with a non-ℚ-log coefficient makes the library ask non-ℚ-log questions one level down (the
re-review's spy: `prde (1/(x²+1)) 1 ![1]` at `ℚ(x)(log x)` asks `ld (−1/(x²+1))`), so without the
hypothesis neither field is provable for a tree that follows the P11b bodies. Nothing is lost:
S26's composed argument starts at `int f` (`QLogQ` is `True` there), and each asked question
satisfies `QLogQ` by its parent's field, by induction along `implComp`. -/
structure P11bLevel extends LevelImpl.{u} where
  step_qlog : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
    ∀ q, QLogQ (T.snoc s) q →
      ∀ (σ : Strategy (levelClass.{u} T)), Checked σ → ∀ q' ∈ (step T s q).path σ, QLogQ T q'
  step_qlog_coeff : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
    ∀ q, QLogQ (T.snoc s) q →
      ∀ (σ : Strategy (levelClass.{u} T)), ∀ q' ∈ (step T s q).path σ,
        (∀ η α, q' ≠ LQ.pld η α) → QLogQ T q'
  refines : ∀ {n} (T : Tower n), IsRegularTower T → ∀ q : LQ n,
    ioutKind ((implComp toLevelImpl T q).eval (stratOf (oracleBelow T))) = libKind T q

/-! ## Amendment B (re-review L1): undecided leaves have no checked answer -/

section Undecided
open Risch.QLog

/-- **A leaf that `combFam` leaves undecided has NO checked answer** on a regular tower (the
re-review's `Lemma.lean`, L1): a checked `yes` would make `α` ℚ-log (`α = D(m·b) + z′/z`), which
`combFam` decides (`b1At_qlog`); a checked `no` is `combFam`'s own `no`; `undecided` is never
checked. So no checked strategy is decisive on a path through such a leaf, and the value-level
`step_decides` (§13.7, obligation 1) holds vacuously there. -/
theorem pld_undecided_unanswerable {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hc : combFam T (T.D b) α = .undecided) (a : ExpLogDerivAns (Lvl j)) :
    LChk T (.pld (T.D b) α) a = false := by
  let : Differential (Lvl j) := ⟨T.D⟩
  cases a with
  | yes m z =>
    by_contra h
    simp only [LChk, Bool.not_eq_false, decide_eq_true_eq] at h
    obtain ⟨hz, he⟩ := h
    have hq : IsQLogForm α := by
      rw [he]
      have h1 := (IsQLogForm.deriv (k := Lvl j) b).qsmul (m : ℚ)
      have h2 := IsQLogForm.logDeriv (k := Lvl j) (1 : ℚ) hz
      simp only [Rat.cast_intCast, Rat.cast_one, one_mul] at h1 h2
      exact h1.add h2
    exact (combFam_decides _ _ _).2 (Or.inr (b1At_qlog _ hreg b α hq)) hc
  | no => simp [LChk, hc]
  | undecided => rfl

/-- **`ld`'s `no` is checked only where the library answers `no`** (the re-review's `Lemma.lean`,
second part): with no library answer, `no` is rejected. -/
theorem ld_no_rejected_of_lib_none {n : ℕ} (T : Tower n) (α : Lvl n) (h : ldLib T α = none) :
    LChk T (.ld α) (some .no) = false := by simp [LChk, h]

end Undecided

end Risch.S1
```

## Appendix C.2: `T.lean` (amendment B tests, v3)

```lean

/-! # Amendment B tests and controls -/
namespace Risch.S1.TB
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide

/-- A forged parametric answer for `y′ = c·1` at level 0: no basis, one constraint row `c = 0`.
It passes `Check` (rule 9b: built to satisfy the checked identity) but claims the only solution is
`c = 0`, while `y = x, c = 1` solves it: it does not span. -/
def forged : ParamRdeAns (Lvl 0) 1 := ⟨0, Fin.elim0, 1, fun _ _ => 1, fun _ => -1⟩

-- the library computes an answer; the checker accepts exactly it (honest control, item 12) and
-- rejects `none` and the forgery
#guard (prdeLib Tower.base 0 1 ![1]).isSome
#guard LChk Tower.base (.prde 0 1 ![1]) (prdeLib Tower.base 0 1 ![1])
#guard !LChk Tower.base (.prde 0 1 ![1]) none
-- the library's answer passes the checked identity itself (review L2: honest acceptance is not
-- only "equal to itself"), and so does the forgery (a checker reading `Check` alone accepts it)
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  (prdeLib Tower.base 0 1 ![1]).any (ansCheckX 0 ![1]))
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; ansCheckX 0 ![1] forged)
#guard !LChk Tower.base (.prde 0 1 ![1]) (some forged)
-- the forgery is not the library's: the library's basis is not empty (it contains a solution)
#guard (prdeLib Tower.base 0 1 ![1]).map (·.r) != some 0
-- `ld`: `1 = z′/z` has no solution in ℚ(x) (`no`); `1/x = x′/x` has one (`yes`)
#guard ldLib Tower.base 1 == some .no
#guard (match ldLib Tower.base (1 / x0) with | some (.yes _) => true | _ => false)
#guard LChk Tower.base (.ld (1 / x0)) (ldLib Tower.base (1 / x0))
#guard LChk Tower.base (.ld 1) (ldLib Tower.base 1)                  -- the library's `no`
#guard !LChk Tower.base (.ld (1 / x0)) (some .no)                    -- a false `no`
#guard !LChk Tower.base (.ld 1) (some (.yes 1))                      -- a false `yes`
-- v2 (review H1): `ld`'s `yes` is checked SEMANTICALLY, as `pld`'s: a correct, non-canonical `yes`
-- is accepted (`(2x)′/(2x) = 1/x`; rule 9c (a′)) ...
#guard ldLib Tower.base (1 / x0) != some (.yes (2 * x0))
#guard LChk Tower.base (.ld (1 / x0)) (some (.yes (2 * x0)))
-- ... and the degenerate witness `z = 0` is rejected although `0′/0 = 0` (rule 9b: `α = 0`)
#guard Tower.base.D 0 / 0 = (0 : Lvl 0)
#guard !LChk Tower.base (.ld 0) (some (.yes 0))
-- `none` is never accepted (review M1; rule 1 as written)
#guard !LChk Tower.base (.ld 1) none
#guard !LChk Tower.base (.ld (1 / x0)) none

-- degenerate settings (item 2): no right-hand side (`M = 0`, homogeneous); `α = 0` (`1′/1`, a `yes`)
#guard (prdeLib Tower.base 0 0 ![]).isSome
#guard LChk Tower.base (.prde 0 0 ![]) (prdeLib Tower.base 0 0 ![])
#guard (match ldLib Tower.base 0 with | some (.yes _) => true | _ => false)
-- the question's data matter (`1/x` vs `0`; coefficient `1 − 1/x` vs `1`)
#guard ldLib Tower.base (1 / x0) != ldLib Tower.base 0
#guard prdeLib Tower.base (1 - 1 / x0) 1 ![x0] != prdeLib Tower.base 1 1 ![x0]

/-! ### Level 1 (review L2): a forgery, the rescaled basis, and H1's exp-level control -/

theorem x0_ne' : x0 ≠ 0 := x0_ne
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a

/-- **A level-1 forgery** (review L2) for `y′ = c/x` over `ℚ(x)(log x)`: the basis `{1}` (the
`log x` element dropped) and the constraint row `c = 0`. It passes `Check`, but misses
`y = log x, c = 1`: it does not span. -/
def forged1 : ParamRdeAns (Lvl 1) 1 := ⟨1, ![1], 1, fun _ => ![1, 0], fun _ => -u (1 / x0)⟩

#guard (letI : Differential (Lvl 1) := ⟨Tlog.D⟩; ansCheckX 0 ![u (1 / x0)] forged1)
#guard (letI : Differential (Lvl 1) := ⟨Tlog.D⟩
  (prdeLib Tlog 0 1 ![u (1 / x0)]).any (ansCheckX 0 ![u (1 / x0)]))
#guard LChk Tlog (.prde 0 1 ![u (1 / x0)]) (prdeLib Tlog 0 1 ![u (1 / x0)])
#guard !LChk Tlog (.prde 0 1 ![u (1 / x0)]) (some forged1)
#guard !LChk Tlog (.prde 0 1 ![u (1 / x0)]) none
-- the library's basis contains `log x` (the element the forgery drops)
#guard (prdeLib Tlog 0 1 ![u (1 / x0)]).any fun a => (List.ofFn a.f).contains t1

/-- A correct but rescaled basis (`f` and its columns of `A` doubled; review L2's `scale2`). -/
def scale2 {k : Type} [Field k] {m : ℕ} (a : ParamRdeAns k m) : ParamRdeAns k m :=
  ⟨a.r, fun j => 2 * a.f j, a.s, fun l j => Fin.addCases (fun i => a.A l (Fin.castAdd a.r i))
    (fun j' => 2 * a.A l (Fin.natAdd m j')) j, a.W⟩

-- it passes `Check` (it is a correct basis) and differs from the library's, so canonicity rejects it
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  ((prdeLib Tower.base 0 1 ![1]).map scale2).any (ansCheckX 0 ![1]))
#guard (prdeLib Tower.base 0 1 ![1]).map scale2 != prdeLib Tower.base 0 1 ![1]
#guard !LChk Tower.base (.prde 0 1 ![1]) ((prdeLib Tower.base 0 1 ![1]).map scale2)

/-- `combFam` with every `yes s w` replaced by the equally correct `yes s (2·w)` (review H1). -/
def orc2 : ElemOracleFam := fun T η α => match combFam T η α with
  | .yes s w => .yes s (2 * w)
  | a => a

/-- `α = (x·eˣ)′/(x·eˣ) = 1 + 1/x` at the exp level. -/
abbrev αe : Lvl 1 := u (1 + 1 / x0)

-- **H1's control, now accepted (v2):** the level-0 `pld` question `logDeriv3` asks, answered by
-- `combFam` and by the doubled oracle: both checked ...
#guard (match combFam Tower.base 1 (1 + 1 / x0) with | .yes 1 _ => true | _ => false)
#guard LChk Tower.base (.pld 1 (1 + 1 / x0)) (combFam Tower.base 1 (1 + 1 / x0))
#guard LChk Tower.base (.pld 1 (1 + 1 / x0)) (orc2 Tower.base 1 (1 + 1 / x0))
-- ... `logDeriv3` under the doubled answer gives an uncited `yes` that differs from the library's,
-- and the `ld` checker now ACCEPTS it (v1 rejected it: `step_decides` failed for this σ)
#guard (match logDeriv3 orc2 Texp αe with | some (.yes _, []) => true | _ => false)
#guard (logDeriv3 orc2 Texp αe).map (·.1) != ldLib Texp αe
#guard LChk Texp (.ld αe) ((logDeriv3 orc2 Texp αe).map (·.1))
#guard LChk Texp (.ld αe) (ldLib Texp αe)

/-- **The level-1 forgery's meaning is false**: `y = log x, c = 1` solves `y′ = c/x` in every
model, and no `d` meets the forgery's constraint row `c = 0`. -/
theorem forged1_not_means : ¬ PrdeMeans.{0} Tlog 0 1 ![u (1 / x0)] forged1 := by
  intro h
  obtain ⟨-, hs⟩ := h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 1) := ⟨MD (AlgebraicClosure ℚ) Tlog⟩
  obtain ⟨d, -, hrow, -⟩ := hs (fun _ => 1) (emb (AlgebraicClosure ℚ) 1 t1)
    (fun _ => by simp) (by
      show MD _ Tlog (emb _ 1 t1) + _ = _
      rw [← emb_D, Tower.D_log_t, Tower.D_base_x]; simp)
  have := hrow ⟨0, by show 0 < 1; omega⟩
  rw [Fin.sum_univ_add] at this
  simp [ParamRdeAns.map, forged1, Fin.append, Fin.addCases] at this

/-- **The forgery passes `Check`** (so a checker reading `Check` alone would accept it). -/
theorem forged_checks : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    forged.Check 0 (fun _ => 1) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨fun _ _ => ?_, fun j => ?_⟩
  · show Tower.base.D 1 = 0
    exact Tower.base.D.map_one_eq_zero
  · refine Fin.addCases (fun i => ?_) (fun j => j.elim0) j
    simp [forged, Fin.addCases]
    exact Finset.card_univ.trans (Fintype.card_fin 1)

/-- **The forgery's meaning is false** (it does not span): so the semantic `Ok` excludes it, and
only recomputation, not `Check`, can reject it. -/
theorem forged_not_means : ¬ PrdeMeans.{0} Tower.base 0 1 ![1] forged := by
  intro h
  obtain ⟨-, hs⟩ := h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  obtain ⟨d, -, hrow, -⟩ := hs (fun _ => 1) (emb (AlgebraicClosure ℚ) 0 x0)
    (fun _ => by simp) (by
      show MD _ Tower.base (emb _ 0 x0) + _ = _
      rw [← emb_D, Tower.D_base_x]; simp)
  have := hrow ⟨0, by show 0 < 1; omega⟩
  rw [Fin.sum_univ_add] at this
  simp [ParamRdeAns.map, forged, Fin.append] at this
  simp [Fin.addCases] at this
  norm_cast at this
  have hcz : CharZero (MO (AlgebraicClosure ℚ) 0) :=
    charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) _).injective
  have hn := Nat.cast_eq_zero.mp this
  omega

/-- **The forgery is not a true answer** (`Ok`, on the regular base tower). -/
theorem forged_not_ok : ¬ LOk.{0} Tower.base (.prde 0 1 ![1]) (some forged) := by
  intro h
  obtain ⟨a, ha, hm⟩ := h IsRegularTower.base (by
    let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
    simpa using QLog.qlog_deriv (0 : Lvl 0))
  cases ha
  exact forged_not_means hm

/-- **`ld`'s `no` means something:** it is false for `1/x` (`x′/x`). -/
theorem ld_no_means_fails : ¬ LdMeans Tower.base (1 / x0) .no := by
  intro h
  apply h
  refine ⟨x0, x0_ne, ?_⟩
  have hx : Tower.base.D x0 = 1 := Tower.D_base_x
  rw [hx]

/-- **Canonical** (rule 9c (a)): the `prde` checker accepts at most one answer, the library's.
`ld`'s `yes` is checked semantically (rule 9c (a′), as `pld`'s; v2, review H1); its `no` is the
library's. -/
theorem prde_canonical {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (a b : LA T (.prde g M rhs)) (ha : LChk T (.prde g M rhs) a = true)
    (hb : LChk T (.prde g M rhs) b = true) : a = b := by
  rcases a with _ | a
  · cases ha
  rcases b with _ | b
  · cases hb
  simp only [LChk, decide_eq_true_eq] at ha hb
  rw [ha, hb]

/-- `ld`'s accepted `no` is the library's, and an accepted `no` excludes an accepted `yes` on a
regular tower for a ℚ-log `α` (so `ld`'s outcome kind is canonical there). -/
theorem ld_no_canonical {n : ℕ} (T : Tower n) (α : Lvl n)
    (h : LChk T (.ld α) (some .no) = true) : ldLib T α = some .no := by
  simpa [LChk] using h

theorem ld_no_excludes_yes {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n)
    (hα : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) (z : Lvl n)
    (hn : LChk T (.ld α) (some .no) = true) : LChk T (.ld α) (some (.yes z)) = false := by
  have hno := LChk_sound T (.ld α) (some .no) hn hreg hα
  simp only [LChk, decide_eq_false_iff_not]
  exact fun hz => hno ⟨z, hz⟩

/-- `1/x` has ℚ-log form (it is `x′/x`). -/
theorem qlog_inv_x0 : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; QLog.IsQLogForm (1 / x0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  have h := QLog.qlog_logDeriv (1 : ℚ) x0 x0_ne
  have hx : Tower.base.D x0 = 1 := Tower.D_base_x
  have hx' : (x0′ : Lvl 0) = 1 := hx
  simpa [hx'] using h

/-- **`ld`'s meanings are not vacuous** (v2; each case of `LOk` for `ld`): a false `yes`, the
degenerate `yes 0`, a false `no`, and an unjustified `none` (regular tower, ℚ-log `α`) are not
true answers. -/
theorem ld_ok_nonvacuous : ¬ LOk.{0} Tower.base (.ld 1) (some (.yes 1)) ∧
    ¬ LOk.{0} Tower.base (.ld 0) (some (.yes 0)) ∧
    ¬ LOk.{0} Tower.base (.ld (1 / x0)) (some .no) ∧
    ¬ LOk.{0} Tower.base (.ld (1 / x0)) none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨-, h⟩
    rw [Tower.base.D.map_one_eq_zero] at h
    simp at h
  · rintro ⟨h, -⟩
    exact h rfl
  · intro h
    exact ld_no_means_fails (h IsRegularTower.base qlog_inv_x0)
  · intro h
    exact h IsRegularTower.base qlog_inv_x0

/-- **`prde`'s `none` is not a true answer** on a regular tower for a ℚ-log coefficient. -/
theorem prde_none_not_ok : ¬ LOk.{0} Tower.base (.prde 0 1 ![1]) none := by
  intro h
  obtain ⟨a, ha, -⟩ := h IsRegularTower.base (by
    let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
    simpa using QLog.qlog_deriv (0 : Lvl 0))
  cases ha

-- `libKind`'s new cases (v2, review M3): the library answers these questions uncited
#guard libKind Tower.base (.prde 0 1 ![1]) == some true
#guard libKind Tlog (.prde 0 1 ![u (1 / x0)]) == some true
#guard libKind Tower.base (.ld 1) == some true
#guard libKind Texp (.ld αe) == some true


/-- `Pess` for the recomputed classes is `False`: faithful (D13), since every question is answered
on a regular tower (B5, B6); a "Pess fails" case for each. -/
theorem prde_ld_pess_fails : ¬ LPess.{0} Tower.base (.prde 0 1 ![1]) ∧
    ¬ LPess.{0} Tower.base (.ld 1) := ⟨id, id⟩

/-! ### The re-review's spy (H1; permanent): a `prde` question with a non-ℚ-log coefficient makes
the library ask a non-ℚ-log `ld` question one level down, so `step_qlog`/`step_qlog_coeff` need the
hypothesis `QLogQ (T.snoc s) q` (the re-review's `Probe5.lean`). -/

abbrev g0 : Lvl 0 := 1 / (x0 ^ 2 + 1)
/-- `logDeriv3` at level 0, except that it fails exactly at `α = −1/(x²+1)`: a spy. -/
def ldSpy : Lvl 0 → Option (LogDerivAns (Lvl 0) × List (PLDQ Tower.base)) := fun α =>
  if α = -g0 then none else logDeriv3 combFam Tower.base α
/-- `paramPrimX` at `ℚ(x)(log x)` (`η = 1/x`) with a given level-0 `ld`. -/
def pp (ld : Lvl 0 → Option (LogDerivAns (Lvl 0) × List (PLDQ Tower.base))) (f g : Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  (paramPrimX (Tower.base.D x0 / x0) (drvs combFam Tower.base).li ld
      (drvs combFam Tower.base).param (ofL f) ![ofL g]).map (·.1)
-- the parametric RDE at `ℚ(x)(log x)` with coefficient `1/(x²+1)` answers with the library's `ld` ...
#guard (pp (logDeriv3 combFam Tower.base) (u g0) (u 1)).isSome
-- ... and fails with the spy: so it asks `ld (−1/(x²+1))` one level down
#guard (pp ldSpy (u g0) (u 1)).isNone
-- control: with the ℚ-log coefficient `1/x` the spy changes nothing
#guard (pp ldSpy (u (1 / x0)) (u 1)) == (pp (logDeriv3 combFam Tower.base) (u (1 / x0)) (u 1))


end Risch.S1.TB
```

## Appendix D.1: `AmendC.lean` (amendment C, signed off: draft v2 with the re-check's L1 factoring), as a diff against amendment B v3 (`AmendB.lean`, Appendix C.1)

Produced by `diff -u ~/scratch/adr36/amendB/AmendB.lean ~/scratch/adr36/amendC/AmendC.lean`
(`AmendC.lean`'s sha256: `5f6c94a2061c8f4354d74c9f75ba4101f9ea51b57149a84f214ee65499bdbe00`). v1's diff is in `2f2f8126`, v2's in `df6122d1`.

```diff
--- ../amendB/AmendB.lean	2026-11-16 17:47:44.755526876 -0500
+++ AmendC.lean	2026-11-17 08:02:05.447741567 -0500
@@ -14,12 +14,18 @@
 import Risch.P11b.Spec.LogDeriv3Spec
 import Risch.P11b.Spec.LogDeriv3Total
 import Risch.Run.CitedUndecided
+import Risch.Exp.Spec.RdeX
+import Risch.Exp.Spec.RunU
+import Risch.QLog.Run
 
 /-!
-# ADR 0036 amendment B (DRAFT): the `prde` and `ld` classes
+# ADR 0036 amendment C (DRAFT): P11a's `rdeE` and `dv` classes
 
-M1's `Risch/Spec/Tower/Classes.lean` and `Descent.lean` with amendment B applied (E3a/E3 answers,
-meanings, checkers, `levelClass.chk_sound`; S28 extended). Draft only, compiled against M1.
+Amendment B's signed-off v3 file (`AmendB.lean`, Appendix C.1) with amendment C applied, every edit
+marked "amendment C": the questions P11a's RDE driver (`rdeXWith`) asks one level down, an RDE
+`y′ + β·y = γ` with an element coefficient `β` (`rdeE`) and the in-field derivative `γ = v′`
+(`dv`), with their library procedures (C1, C2), answers, meanings, checkers, `chk_sound`, S28,
+`QLogQ`, `libKind`. Draft only, compiled against `s1-build` (M2 on `main`).
 -/
 
 namespace Risch.S1
@@ -39,7 +45,12 @@
 regularity: the bodies ask them with coefficients proved ℚ-log only non-constructively
 (`qlog_log_descent`, `ev0_qlog`), so a presentation is not computable (amendment B, §13.3).
 **`rde` is presented by ℚ-log data** (v3): `rde c hs g'` asks `y′ + g·y = g'` for the coefficient
-`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`). -/
+`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`).
+**Amendment C:** the questions P11a's RDE driver `rdeXWith` asks one level down (`rdeExp`,
+`derivExp`, the cancellation stages): `rdeE β γ`, the RDE `y′ + β·y = γ` with the coefficient as an
+element (`β + k·η₀` is ℚ-log only by `qlog_beta`, non-constructively, so it is not presented), and
+`dv γ`, is `γ = v′` for some `v`. Their `no`s are checked by recomputation against P11a's own
+procedures (C1, C2), their solutions directly (any correct solution). -/
 inductive LQ (n : ℕ) where
   | li (α η : Lvl n)
   | rde (c : Lvl n) (hs : List (ℚ × Lvl n)) (g' : Lvl n)
@@ -47,6 +58,9 @@
   | pld (η α : Lvl n)
   | prde (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
   | ld (α : Lvl n)
+  -- amendment C: P11a's RDE with an element coefficient, and the in-field derivative
+  | rdeE (β γ : Lvl n)
+  | dv (γ : Lvl n)
   deriving DecidableEq
 
 /-- The `rde` coefficient of a ℚ-log presentation (a zero `hᵢ` contributes `0′/0 = 0`). -/
@@ -153,6 +167,143 @@
 
 end AmendB
 
+/-! ### Amendment C: P11a's RDE and derivative questions, and the library procedures they recompute -/
+
+section AmendC
+open Risch.QLog
+
+/-- **C0.** An answer to `rdeE` or `dv`: a solution, or "no". -/
+inductive SolNo (K : Type) where
+  | sol (y : K)
+  | no
+  deriving DecidableEq
+
+/-- `combFam` is a correct element-form oracle in P11a's sense (`OracleCorrectAll` is stronger). -/
+theorem combFam_oc : OracleCorrect combFam := combFam_correct.toOracleCorrect
+
+/-- **C1.** The library's answer to `rdeE β γ`: P11a's RDE driver with the library oracle
+(`rdeXWith combFam`, the driver `runUcoreWith combFam` calls), on a P11a tower, when it cites no
+question; `none` otherwise (and on every other tower, where `rdeXWith` is not specified). -/
+def rdeELib {n : ℕ} (T : Tower n) (β γ : Lvl n) : Option (SolNo (Lvl n)) :=
+  if T.isLogBelowExpB then
+    match rdeXWith combFam T β γ with
+    | .sol y => some (.sol y)
+    | .no => some .no
+    | _ => none
+  else none
+
+/-- **C2.** The library's answer to `dv γ`: P11a's derivative oracle `derivXWith combFam`, on a
+P11a tower, when it cites no question; `none` otherwise. -/
+def dvLib {n : ℕ} (T : Tower n) (γ : Lvl n) : Option (SolNo (Lvl n)) :=
+  if T.isLogBelowExpB then
+    match derivXWith combFam T γ with
+    | .some v => some (.sol v)
+    | .none => some .no
+    | .undecided _ => none
+  else none
+
+/-- **C3. `rdeELib`'s `no` is true** in the tower's own data, on a regular tower (any coefficient:
+`rdeXWith_no`, P11a's signed-off driver spec). -/
+theorem rdeELib_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
+    (h : rdeELib T β γ = some .no) : ¬ ∃ y : Lvl n, T.D y + β * y = γ := by
+  unfold rdeELib at h
+  split_ifs at h with hT
+  split at h
+  · cases h
+  · exact rdeXWith_no combFam combFam_oc T ((isLogBelowExpB_iff T).mp hT) hreg β γ ‹_›
+  · cases h
+
+/-- **C4. `dvLib`'s `no` is true** in the tower's own data, on a regular tower (`rdeDWith_spec`'s
+`DerivSpec`). -/
+theorem dvLib_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
+    (h : dvLib T γ = some .no) : ¬ ∃ v : Lvl n, T.D v = γ := by
+  unfold dvLib at h
+  split_ifs at h with hT
+  have hs := (rdeDWith_spec combFam combFam_oc T ((isLogBelowExpB_iff T).mp hT) hreg).2.1 γ
+  revert hs
+  change Ans3.Spec _ _ _ (derivXWith combFam T γ) → _
+  split at h
+  · cases h
+  · rename_i hd; rw [hd]; exact id
+  · cases h
+
+/-- **C5. `rdeELib` answers** on a regular P11a tower when `β` has ℚ-log form: the driver never
+fails (`rdeXWith_ne_err`), cites only ℚ-log questions (`rdeDWith_qlog`), each undecided by
+`combFam` (`rdeDWith_Q`), which `not_cited_of_qlog` excludes. -/
+theorem rdeELib_ne_none {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
+    (β γ : Lvl n) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β) :
+    rdeELib T β γ ≠ none := by
+  unfold rdeELib
+  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte]
+  cases h : rdeXWith combFam T β γ with
+  | sol y => simp
+  | no => simp
+  | err => exact absurd h (rdeXWith_ne_err combFam combFam_oc T hT hreg β γ)
+  | undecided qs =>
+    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
+      (rdeXWith_undecided combFam combFam_oc T hT hreg β γ qs h).1
+    exact absurd ((rdeDWith_Q combFam T).1 β γ qs h q hq)
+      (not_cited_of_qlog T hreg q ((rdeDWith_qlog combFam T hreg).1 β hβ γ qs h q hq))
+
+/-- **C6. `dvLib` answers** on a regular P11a tower, for every `γ` (the coefficient `0` is ℚ-log:
+`rdeDWith_qlog`'s second clause is unconditional). -/
+theorem dvLib_ne_none {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
+    (γ : Lvl n) : dvLib T γ ≠ none := by
+  unfold dvLib
+  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte]
+  have hs := (rdeDWith_spec combFam combFam_oc T hT hreg).2.1 γ
+  cases h : derivXWith combFam T γ with
+  | some v => simp
+  | none => simp
+  | undecided qs =>
+    change Ans3.Spec _ _ _ (derivXWith combFam T γ) at hs
+    rw [h] at hs
+    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hs.1
+    exact absurd ((rdeDWith_Q combFam T).2 γ qs h q hq)
+      (not_cited_of_qlog T hreg q ((rdeDWith_qlog combFam T hreg).2 γ qs h q hq))
+
+/-- **C6a (amendment C v2, review L1). At a log tower (P11a's log levels) `rdeELib` answers EVERY
+`rdeE` question**, with no ℚ-log hypothesis (`rdeDWith_spec`'s third clause, `NoUndec`, and
+`rdeXWith_ne_err`; the reviewer's lemma). -/
+theorem rdeELib_ne_none_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
+    (hreg : IsRegularTower T) (β γ : Lvl n) : rdeELib T β γ ≠ none := by
+  have hT' := Tower.isLogBelowExp_of_isLogTower T hT
+  unfold rdeELib
+  simp only [(isLogBelowExpB_iff T).mpr hT', ↓reduceIte]
+  cases h : rdeXWith combFam T β γ with
+  | sol y => simp
+  | no => simp
+  | err => exact absurd h (rdeXWith_ne_err combFam combFam_oc T hT' hreg β γ)
+  | undecided qs => exact absurd h ((rdeDWith_spec combFam combFam_oc T hT' hreg).2.2 hT β γ qs)
+
+/-- **C7. Level 0 (M3's `base`):** the library answers every `rdeE` and `dv` question at
+`ℚ(x)`, with no hypothesis (`rdeBase` cites nothing and never fails; `derivXWith`'s base case
+cites nothing). -/
+theorem rdeE_dv_base_answers (β γ : Lvl 0) :
+    rdeELib Tower.base β γ ≠ none ∧ dvLib Tower.base γ ≠ none := by
+  refine ⟨?_, ?_⟩
+  · unfold rdeELib
+    simp only [show Tower.base.isLogBelowExpB = true from rfl, ↓reduceIte]
+    have h1 := (rdeBase_spec.1 β γ).1
+    have h2 := rdeBase_spec.2 β γ
+    change ¬ rdeBase β γ = .err at h1
+    have he : rdeXWith combFam Tower.base β γ = rdeBase β γ := rfl
+    rw [he]
+    cases h : rdeBase β γ with
+    | sol y => simp
+    | no => simp
+    | err => exact absurd h h1
+    | undecided qs => exact absurd h (h2 qs)
+  · unfold dvLib
+    simp only [show Tower.base.isLogBelowExpB = true from rfl, ↓reduceIte]
+    simp only [derivXWith, rdeDWith]
+    split
+    · simp
+    · simp
+    · rename_i heq; split at heq <;> cases heq
+
+end AmendC
+
 /-- **Their answers** (v3). Implemented classes (`li`, `rde`, `int`): `some` a solution, checked; or
 `none`, the **semantic no**, meaning `Pess` and NEVER accepted by the checker. The leaf `pld` has
 both (a negative is the library oracle's `no`, re-checked by recomputation, D12).
@@ -166,7 +317,10 @@
 `some no` (the library's, by recomputation, canonical). `none` is the semantic no of the
 non-ℚ-log case and is NEVER accepted (review M1), so rule 1 holds for them as written: a question
 the library cannot answer uncited is passed through and cited, and with `Pess := False` the
-resulting `unknown` claims nothing. -/
+resulting `unknown` claims nothing.
+**Amendment C:** `rdeE` and `dv` answer as `ld` does: `some (sol y)` checked directly (any
+correct solution, rule 9c (a′)), `some no` the library's (C1, C2, by recomputation, canonical),
+`none` NEVER accepted (rule 1 as written). -/
 abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
   | .li _ _ => Option (Lvl n × Lvl n)
   | .rde _ _ _ => Option (Lvl n)
@@ -174,6 +328,8 @@
   | .pld _ _ => ExpLogDerivAns (Lvl n)
   | .prde _ M _ => Option (ParamRdeAns (Lvl n) M)
   | .ld _ => Option (LogDerivAns (Lvl n))
+  | .rdeE _ _ => Option (SolNo (Lvl n))   -- amendment C
+  | .dv _ => Option (SolNo (Lvl n))       -- amendment C
 
 /-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
 implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
@@ -191,6 +347,8 @@
   | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α
   | .prde _ _ _ => False   -- always answered on a regular tower (B5): faithful (D13)
   | .ld _ => False         -- always answered on a regular tower (B6): faithful (D13)
+  | .rdeE _ _ => False     -- amendment C: a true answer always exists (C8): faithful (D13)
+  | .dv _ => False         -- amendment C: likewise (C8)
 
 /-- **E3b. Meanings** (ADR 0034 §6.3: positive meanings stated before any completeness claim, in
 the tower's own data, exactly what the checkers decide; `checkTowerIntegral_sound_gen` carries
@@ -214,6 +372,13 @@
       LdMeans T α .no
   | .ld α, none => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) →
       False
+  -- amendment C: in the tower's own data, with no ℚ-log condition (C3, C4 hold for every `β`)
+  | .rdeE β γ, some (.sol y) => T.D y + β * y = γ
+  | .rdeE β γ, some .no => IsRegularTower T → ¬ ∃ y : Lvl n, T.D y + β * y = γ
+  | .rdeE _ _, none => IsRegularTower T → T.IsLogBelowExp → False
+  | .dv γ, some (.sol v) => T.D v = γ
+  | .dv γ, some .no => IsRegularTower T → ¬ ∃ v : Lvl n, T.D v = γ
+  | .dv _, none => IsRegularTower T → T.IsLogBelowExp → False
 
 def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
   | .li α η, some (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
@@ -230,6 +395,13 @@
   | .ld α, some (.yes z) => decide (z ≠ 0 ∧ α = T.D z / z)       -- v2 (review H1): as `pld`'s yes
   | .ld α, some .no => decide (ldLib T α = some .no)             -- D12: the library's no
   | .ld _, none => false                                         -- v2 (review M1): rule 1
+  -- amendment C: solutions directly (any correct one), `no` by recomputation, `none` never
+  | .rdeE β γ, some (.sol y) => decide (T.D y + β * y = γ)
+  | .rdeE β γ, some .no => decide (rdeELib T β γ = some .no)
+  | .rdeE _ _, none => false
+  | .dv γ, some (.sol v) => decide (T.D v = γ)
+  | .dv γ, some .no => decide (dvLib T γ = some .no)
+  | .dv _, none => false
 
 /-- **E3d.** The level's question class. -/
 def levelClass {n : ℕ} (T : Tower n) : Problems where
@@ -278,6 +450,20 @@
         simp only [LChk, decide_eq_true_eq] at h
         obtain ⟨a, ha, hm⟩ := ldLib_spec T hreg α hα
         rw [h] at ha; cases ha; exact hm
+    | rdeE β γ =>   -- amendment C
+      rcases a with _ | (y | _)
+      · cases h
+      · simp only [LChk, decide_eq_true_eq] at h; exact h
+      · intro hreg
+        simp only [LChk, decide_eq_true_eq] at h
+        exact rdeELib_no T hreg β γ h
+    | dv γ =>       -- amendment C
+      rcases a with _ | (v | _)
+      · cases h
+      · simp only [LChk, decide_eq_true_eq] at h; exact h
+      · intro hreg
+        simp only [LChk, decide_eq_true_eq] at h
+        exact dvLib_no T hreg γ h
   Pess := LPess.{u} T
 
 /-- Checker soundness, as a named lemma (`levelClass`'s field). -/
@@ -291,6 +477,68 @@
     (α : Lvl n) : LChk T (.prde g M rhs) none = false ∧ LChk T (.ld α) none = false :=
   ⟨rfl, rfl⟩
 
+/-- **Amendment C: `none` is never accepted** for `rdeE` or `dv` (rule 1 as written). -/
+theorem rdeE_dv_none_rejected {n : ℕ} (T : Tower n) (β γ : Lvl n) :
+    LChk T (.rdeE β γ) none = false ∧ LChk T (.dv γ) none = false :=
+  ⟨rfl, rfl⟩
+
+/-- **Amendment C: an accepted `no` excludes every accepted solution** on a regular tower, for
+every `β` (no ℚ-log condition): the outcome kind of `rdeE`/`dv` is canonical. -/
+theorem rdeE_no_excludes_sol {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ y : Lvl n)
+    (hn : LChk T (.rdeE β γ) (some .no) = true) : LChk T (.rdeE β γ) (some (.sol y)) = false := by
+  simp only [LChk, decide_eq_true_eq, decide_eq_false_iff_not] at hn ⊢
+  exact fun hy => rdeELib_no T hreg β γ hn ⟨y, hy⟩
+
+theorem dv_no_excludes_sol {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ v : Lvl n)
+    (hn : LChk T (.dv γ) (some .no) = true) : LChk T (.dv γ) (some (.sol v)) = false := by
+  simp only [LChk, decide_eq_true_eq, decide_eq_false_iff_not] at hn ⊢
+  exact fun hv => dvLib_no T hreg γ hn ⟨v, hv⟩
+
+/-- **Amendment C: `no` is checked only where the library answers `no`.** -/
+theorem rdeE_dv_no_rejected_of_lib {n : ℕ} (T : Tower n) (β γ : Lvl n) :
+    (rdeELib T β γ ≠ some .no → LChk T (.rdeE β γ) (some .no) = false) ∧
+      (dvLib T γ ≠ some .no → LChk T (.dv γ) (some .no) = false) := by
+  constructor <;> intro h <;> simpa [LChk] using h
+
+/-- **Amendment C v2 (review H1): C-1's argument.** On a regular P11a tower at a ℚ-log `β` (that
+is, under `QLogQ`), a TRUE `no` is the library's: the library answers (C5), and its answer is not a
+solution, which the true `no` excludes (`rdeXWith_sol`). So a `step_decides` tree's `no`, true by
+`step_sound`, is accepted: no path invariance is needed. -/
+theorem rdeELib_eq_no_of_ok {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
+    (β γ : Lvl n) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β)
+    (hn : LOk.{u} T (.rdeE β γ) (some .no)) : rdeELib T β γ = some .no := by
+  have hne := rdeELib_ne_none T hT hreg β γ hβ
+  unfold rdeELib at hne ⊢
+  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte] at hne ⊢
+  cases h : rdeXWith combFam T β γ with
+  | sol y => exact absurd ⟨y, rdeXWith_sol combFam T β γ y h⟩ (hn hreg)
+  | no => rfl
+  | err => rw [h] at hne; exact absurd rfl hne
+  | undecided qs => rw [h] at hne; exact absurd rfl hne
+
+/-- **Amendment C v2: `dv`'s C-1 argument** (C6 needs no ℚ-log hypothesis). -/
+theorem dvLib_eq_no_of_ok {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
+    (γ : Lvl n) (hn : LOk.{u} T (.dv γ) (some .no)) : dvLib T γ = some .no := by
+  have hne := dvLib_ne_none T hT hreg γ
+  have hs := (rdeDWith_spec combFam combFam_oc T hT hreg).2.1 γ
+  unfold dvLib at hne ⊢
+  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte] at hne ⊢
+  change Ans3.Spec _ _ _ (derivXWith combFam T γ) at hs
+  cases h : derivXWith combFam T γ with
+  | some v => rw [h] at hs; exact absurd ⟨v, hs⟩ (hn hreg)
+  | none => rfl
+  | undecided qs => rw [h] at hne; exact absurd rfl hne
+
+/-- **So under `QLogQ`'s conditions an `rdeE`/`dv` `no` is accepted iff it is true** (canonical, rule 9c (a)). -/
+theorem rdeE_dv_no_chk_iff_ok {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
+    (hT : T.IsLogBelowExp) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β) :
+    (LChk T (.rdeE β γ) (some .no) = true ↔ LOk.{u} T (.rdeE β γ) (some .no)) ∧
+      (LChk T (.dv γ) (some .no) = true ↔ LOk.{u} T (.dv γ) (some .no)) := by
+  refine ⟨⟨fun h _ => rdeELib_no T hreg β γ (by simpa [LChk] using h),
+    fun h => by simpa [LChk] using rdeELib_eq_no_of_ok T hT hreg β γ hβ h⟩,
+    ⟨fun h _ => dvLib_no T hreg γ (by simpa [LChk] using h),
+    fun h => by simpa [LChk] using dvLib_eq_no_of_ok T hT hreg γ h⟩⟩
+
 /-- The empty class (below level 0). -/
 def emptyClass : Problems where
   Q := Empty
@@ -395,6 +643,52 @@
     exact absurd h (rdeFromParam_ne_err _ g g'
       (drvs_param_ne_none combFam combFam_correct T hreg g ![g']))
 
+/-- **Amendment C: at a ℚ-log coefficient a TRUE `no` holds in every model** (route (d):
+`rde_descent_qlog`), as E3's `rde` semantic no does. **v2 (review M1): stated from the meaning
+(`LOk`)**, which is what `step_exact` (`ImplExact`) and `CompleteProg` give (they quantify over
+CORRECT strategies); `int`'s soundness, exactness and completeness at a P11a exp level use it (the
+coefficients `i·Db₀` there are ℚ-log). The accepted form is `rdeE_no_models_of_chk`. -/
+theorem rdeE_no_models {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
+    (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β)
+    (hn : LOk.{u} T (.rdeE β γ) (some .no)) :
+    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
+      letI : Differential (MO C n) := ⟨MD C T⟩
+      ¬ ∃ y : MO C n, y′ + emb C n β * y = emb C n γ := by
+  rcases rde_descent_qlog.{u} T hreg β γ hβ with h | h
+  · exact absurd h (hn hreg)
+  · exact h
+
+/-- **Amendment C: `dv`'s true `no` holds in every model** (coefficient `0`, ℚ-log; v2, M1: from
+`LOk`). -/
+theorem dv_no_models {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
+    (hn : LOk.{u} T (.dv γ) (some .no)) :
+    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
+      letI : Differential (MO C n) := ⟨MD C T⟩
+      ¬ ∃ v : MO C n, v′ = emb C n γ := by
+  have h0 : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm (0 : Lvl n) := by
+    have := rdeCoeff_qlog T 0 []
+    simpa [rdeCoeff] using this
+  rcases rde_descent_qlog.{u} T hreg 0 γ h0 with ⟨v, hv⟩ | h
+  · exact absurd ⟨v, by simpa using hv⟩ (hn hreg)
+  · intro C _ _ _ ⟨v, hv⟩
+    exact h C ⟨v, by simpa using hv⟩
+
+/-- The accepted forms (soundness, over checked strategies): an accepted `no` is true (C3, C4). -/
+theorem rdeE_no_models_of_chk {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
+    (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β)
+    (hn : LChk T (.rdeE β γ) (some .no) = true) :
+    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
+      letI : Differential (MO C n) := ⟨MD C T⟩
+      ¬ ∃ y : MO C n, y′ + emb C n β * y = emb C n γ :=
+  rdeE_no_models T hreg β γ hβ fun h => rdeELib_no T h β γ (by simpa [LChk] using hn)
+
+theorem dv_no_models_of_chk {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
+    (hn : LChk T (.dv γ) (some .no) = true) :
+    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
+      letI : Differential (MO C n) := ⟨MD C T⟩
+      ¬ ∃ v : MO C n, v′ = emb C n γ :=
+  dv_no_models T hreg γ fun h => dvLib_no T h γ (by simpa [LChk] using hn)
+
 end RouteD
 
 /-! ## E9: `OkComplete (Comp T)` on regular towers (v3; re-review M1) -/
@@ -435,6 +729,16 @@
       | yes z => exact ⟨some (.yes z), hm⟩
       | no => exact ⟨some .no, fun _ _ => hm⟩
     · exact ⟨none, fun _ hα' => absurd hα' hα⟩
+  | rdeE β γ =>   -- amendment C (C8): excluded middle in the tower's own data
+    classical
+    by_cases h : ∃ y : Lvl n, T.D y + β * y = γ
+    · obtain ⟨y, hy⟩ := h; exact ⟨some (.sol y), hy⟩
+    · exact ⟨some .no, fun _ => h⟩
+  | dv γ =>       -- amendment C (C8)
+    classical
+    by_cases h : ∃ v : Lvl n, T.D v = γ
+    · obtain ⟨v, hv⟩ := h; exact ⟨some (.sol v), hv⟩
+    · exact ⟨some .no, fun _ => h⟩
 
 theorem okComplete_plus {P₀ P₁ : Problems} (h₀ : OkComplete P₀) (h₁ : OkComplete P₁) :
     OkComplete (Problems.plus P₀ P₁) := by
@@ -459,6 +763,32 @@
 cases are checked now. Verbatim from v3's Appendix A except the marked amendment-B edits;
 `emptyClass`, `CompBelow` and `Comp` are above. -/
 
+/-- The ℚ-log shape of a `pld` question at level `T` (`b1At_qlog`'s precondition: `η = Db`, `α` of
+ℚ-log form). Other questions are unconstrained.
+**Amendment C v2 (review H1):** moved above `LevelImpl`, whose `step_decides` now assumes it; an
+`rdeE`/`dv` question is ℚ-log only on a P11a tower (`T.IsLogBelowExp`, where `rdeELib`/`dvLib`
+are specified), with a ℚ-log coefficient for `rdeE`. P11a's trees ask them only there (P11a towers
+are closed under prefixes), so `step_qlog`/`step_qlog_coeff` stay provable. -/
+def QLogQ {n : ℕ} (T : Tower n) : LQ n → Prop
+  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ∃ b, η = T.D b ∧ QLog.IsQLogForm α
+  | .prde g _ _ => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g  -- amendment B
+  | .ld α => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α        -- amendment B
+  -- amendment C v2 (review H1): `IsLogBelowExp` folded in
+  | .rdeE β _ => T.IsLogBelowExp ∧ (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β)
+  | .dv _ => T.IsLogBelowExp
+  | _ => True
+
+/-- **`step_decides` for one question and one tree** (amendment C v2; factored out at the re-check,
+L1, so its controls can state it for a single tree). **The `QLogQ (T.snoc s) q` antecedent is
+amendment C v2's (review H1), for every class**, amending amendment B's `step_decides` too: a
+non-`pld` `QLogQ` question's tree, under a checked strategy decisive on it, gives a checked answer
+or `.no`. -/
+def StepDecidesQ {n : ℕ} (T : Tower n) (s : Step n) (q : LQ (n + 1))
+    (t : Prog (levelClass.{u} T) (IOut ((levelClass.{u} (T.snoc s)).A q))) : Prop :=
+  QLogQ (T.snoc s) q →  -- amendment C v2 (review H1), every class
+  (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ t →
+    (∃ a, t.eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨ t.eval σ = .no
+
 /-- **E4a. `LevelImpl`.** For every regular tower step `T.snoc s`, an implementation of the step's
 level questions by programs over the level below; and of level 0's by computation. The fields
 are S1's per-implementation obligations (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are
@@ -474,7 +804,21 @@
 `ldLib Tower.base α`'s `no` for `ld`. Their trees at a step are the P11b bodies that run `param`
 and `logDeriv3` (M2), so under `step_decides` a `prde` tree must equal `prdeLib` **value by
 value** under every checked, decisive strategy, and an `ld` tree's `no` must be `ldLib`'s (its
-`yes` is checked semantically): M3's value-level obligations (§13.7). -/
+`yes` is checked semantically): M3's value-level obligations (§13.7).
+**Amendment C: `rdeE` and `dv` are implemented questions** too. At an exp step of a P11a tower
+their trees are P11a's `rdeExp`/`derivExp` (asking `pld` leaves and `rdeE`/`dv` one level down); at
+a log step of a P11a tower and at level 0 they ask nothing (P11a's driver cites nothing there,
+`rdeELib_ne_none_logTower`, C7) and return `rdeELib`'s/`dvLib`'s answer; off P11a's class they
+return `.open_` (`libKind` is `none` there, so `refines` asks for it).
+**Amendment C v2 (review H1): `step_decides` assumes `QLogQ (T.snoc s) q`, for EVERY class.**
+Without it, off P11a's class `refines` forces `.open_` while `step_decides` forbids it for a
+question-free tree (`no_question_free_open`, D.2); and a `prde` question with a non-ℚ-log
+coefficient, where `prdeLib` is `none`, may have no checked answer at all (M3's obligation-1 work,
+§12.8). So this also amends amendment B's `step_decides` for `prde`/`ld`, consistently with
+`step_qlog`/`step_qlog_coeff` (amendment B v3). Nothing is lost: S26 starts at `int f` (`QLogQ`
+`True`) and asks only `QLogQ` questions, by induction along `implComp`. Under `step_decides` an
+`rdeE`/`dv` tree's `no` is true, hence the library's (`rdeELib_eq_no_of_ok`,
+`dvLib_eq_no_of_ok`; its `sol` is checked directly): M3's obligation C-1 (§14.8). -/
 structure LevelImpl where
   base : Impl emptyClass (levelClass.{u} Tower.base)
   step : ∀ {n : ℕ} (T : Tower n) (s : Step n), Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
@@ -484,9 +828,7 @@
   step_exact : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplExact (step T s)
   base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, (base q).eval σ ≠ .open_
   step_decides : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
-      ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (step T s q) →
-        (∃ a, (step T s q).eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨
-          (step T s q).eval σ = .no
+      ∀ q, StepDecidesQ.{u} T s q (step T s q)  -- amendment C v2 (re-check L1: factored)
   pld_open : ∀ {n} (T : Tower n) (s : Step n) η α σ, (step T s (LQ.pld η α)).eval σ = .open_
   base_pld_open : ∀ η α σ, (base (LQ.pld η α)).eval σ = .open_
 
@@ -536,14 +878,6 @@
 
 /-! ## E5g: the concrete implementation's interface (review H1) -/
 
-/-- The ℚ-log shape of a `pld` question at level `T` (`b1At_qlog`'s precondition: `η = Db`, `α` of
-ℚ-log form). Other questions are unconstrained. -/
-def QLogQ {n : ℕ} (T : Tower n) : LQ n → Prop
-  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ∃ b, η = T.D b ∧ QLog.IsQLogForm α
-  | .prde g _ _ => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g  -- amendment B
-  | .ld α => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α        -- amendment B
-  | _ => True
-
 /-- Outcome kinds, to compare a composed implementation with a library procedure. -/
 def ioutKind {A : Type} : IOut A → Option Bool
   | .ans _ => some true
@@ -575,6 +909,13 @@
   | .ld α => match ldLib T α with
     | some _ => some true
     | none => none
+  -- amendment C (a definition change for sign-off): as `prde`/`ld`, with P11a's procedures
+  | .rdeE β γ => match rdeELib T β γ with
+    | some _ => some true
+    | none => none
+  | .dv γ => match dvLib T γ with
+    | some _ => some true
+    | none => none
 
 /-- **E5g. `P11bLevel`: the concrete implementation's interface** (review H1). A `LevelImpl`
 whose trees
```

## Appendix D.2: `TC.lean` (amendment C tests, signed off)

Run after `AmendC.lean` and amendment B's `T.lean` (Appendix C.2), concatenated (`T-B.lean` is a copy
of C.2).

```lean
/-! # Amendment C tests and controls (`rdeE`, `dv`) -/
namespace Risch.S1.TC
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev B := Tower.base
abbrev Texp : Tower 1 := B.snoc (.exp x0)

theorem x0_ne : x0 ≠ 0 := by decide
theorem ux_ne : Lvl.up x0 ≠ (0 : Lvl 1) := (map_ne_zero _).mpr x0_ne
/-- `ℚ(x)(eˣ)(log x)`: a log step over an exp step, outside P11a's class. -/
abbrev Tnp : Tower 2 := Texp.snoc (.log (Lvl.up x0) ux_ne)

def kind {K : Type} : Option (SolNo K) → String
  | some (.sol _) => "sol" | some .no => "no" | none => "none"

/-! ## Level 0: honest answers accepted, forgeries rejected -/

-- `y′ + y = x + 1`: `y = x` (honest control for the `no` exit, checklist item 3)
#guard rdeELib B 1 (x0 + 1) == some (.sol x0)
#guard LChk B (.rdeE 1 (x0 + 1)) (some (.sol x0))
#guard !LChk B (.rdeE 1 (x0 + 1)) (some .no)                    -- a false `no`
#guard !LChk B (.rdeE 1 (x0 + 1)) (some (.sol 0))               -- degenerate witness `y = 0`
#guard !LChk B (.rdeE 1 (x0 + 1)) (some (.sol (x0 + 1)))        -- a near miss (`y′ + y = x + 2`)
#guard !LChk B (.rdeE 1 (x0 + 1)) none                          -- rule 1
-- `y′ = 1/x` has no solution in `ℚ(x)` (`log x`): the library's `no`, accepted
#guard rdeELib B 0 (1 / x0) == some .no
#guard LChk B (.rdeE 0 (1 / x0)) (some .no)
#guard dvLib B (1 / x0) == some .no
#guard LChk B (.dv (1 / x0)) (some .no)
-- `dv`: `1 = x′`; a correct, NON-CANONICAL solution `x + 5` is accepted (rule 9c (a′)) ...
#guard dvLib B 1 == some (.sol x0)
#guard LChk B (.dv 1) (some (.sol x0))
#guard LChk B (.dv 1) (some (.sol (x0 + 5)))
#guard dvLib B 1 != some (.sol (x0 + 5))
-- ... a wrong one, a false `no` and `none` are not
#guard !LChk B (.dv 1) (some (.sol (2 * x0)))
#guard !LChk B (.dv 1) (some .no)
#guard !LChk B (.dv 1) none
-- `γ = 0` (degenerate input): `y = 0` solves, `no` is rejected
#guard rdeELib B (1 / x0) 0 == some (.sol 0)
#guard LChk B (.rdeE (1 / x0) 0) (some (.sol 0))
#guard !LChk B (.rdeE (1 / x0) 0) (some .no)
#guard dvLib B 0 == some (.sol 0)
#guard !LChk B (.dv 0) (some .no)
-- `β = 0`: `rdeE 0 γ` and `dv γ` ask the same thing and agree in kind
#guard kind (rdeELib B 0 1) == kind (dvLib B 1)
#guard kind (rdeELib B 0 (1 / x0)) == kind (dvLib B (1 / x0))
-- a homogeneous solution exists (`y′ − y/x = 0`, `y = c·x`): every correct `y` is accepted
#guard LChk B (.rdeE (-(1 / x0)) 0) (some (.sol x0))
#guard LChk B (.rdeE (-(1 / x0)) 0) (some (.sol (3 * x0)))
#guard !LChk B (.rdeE (-(1 / x0)) 0) (some .no)

/-! ## Level 1 (`ℚ(x)(eˣ)`, P11a): the exp-level driver -/

-- `y′ + y = x·eˣ`: `y = (x/2 − 1/4)·eˣ`
#guard kind (rdeELib Texp 1 (u x0 * t1)) == "sol"
#guard LChk Texp (.rdeE 1 (u x0 * t1)) (rdeELib Texp 1 (u x0 * t1))
#guard LChk Texp (.rdeE 1 (u x0 * t1)) (some (.sol ((u x0 / 2 - 1 / 4) * t1)))
#guard !LChk Texp (.rdeE 1 (u x0 * t1)) (some (.sol (u x0 * t1)))
#guard !LChk Texp (.rdeE 1 (u x0 * t1)) (some .no)
-- `eˣ/x` is not a derivative in `ℚ(x)(eˣ)` (`Ei`): the library's `no`; `eˣ` is (`(eˣ)′`)
#guard dvLib Texp (u (1 / x0) * t1) == some .no
#guard LChk Texp (.dv (u (1 / x0) * t1)) (some .no)
#guard dvLib Texp t1 == some (.sol t1)
#guard !LChk Texp (.dv t1) (some .no)

/-! ## Outside P11a's class: `no` is never accepted (the library is not specified there) -/

#guard rdeELib Tnp 0 1 == none
#guard dvLib Tnp 1 == none
-- off P11a's class the driver is unspecified: it FAILS on `y′ = 0` (`err`), and answers `y′ + y = 0`
-- and `v′ = 0` (`sol`), which C1/C2 do not pass on
#guard (match rdeXWith combFam Tnp 0 0 with | .err => true | _ => false)
#guard (match rdeXWith combFam Tnp 1 0 with | .sol _ => true | _ => false)
#guard rdeELib Tnp 1 0 == none
#guard (match derivXWith combFam Tnp 0 with | .some _ => true | _ => false)
#guard dvLib Tnp 0 == none
#guard !LChk Tnp (.rdeE 0 1) (some .no)
#guard !LChk Tnp (.dv 1) (some .no)

/-! ## Why `sol` is checked directly, not by recomputation (as `ld`'s `yes`; amendment B H1)

At `ℚ(x)(eˣ)`, `derivExp` with a CHECKED lower answer that is correct but not the library's (`dv 1`
answered `x + 1` instead of `x`) returns a correct solution that differs from `dvLib`'s. A
recomputation check of `sol` would reject what the tree computes under a checked strategy, so
`step_decides` would fail; `rdeExp`'s `b = 0` branch (`cancelExpZeroX`) does the same for `rdeE`. -/

def dvPert : Lvl 0 → Ans3 (Lvl 0) (PLDQ B) := fun γ =>
  Ans3.map (fun v => v + 1) (derivXWith combFam B γ)
-- the perturbed lower answer is checked (semantically)
#guard LChk B (.dv 1) (some (.sol (x0 + 1)))
def dvTop : Ans3 (Lvl 1) (PLDQ Texp) := derivExp B x0 (rdeDWith combFam B).1 dvPert (u 1)
#guard (match dvTop with | .some v => Texp.D v == u 1 | _ => false)          -- correct
#guard (match dvTop, dvLib Texp (u 1) with
  | .some v, some (.sol w) => v != w | _, _ => false)                          -- not the library's
#guard (match dvTop with | .some v => LChk Texp (.dv (u 1)) (some (.sol v)) | _ => false)
def rdeTop : RdeOutX Texp := rdeExp B x0 (combFam B) (rdeDWith combFam B).1 dvPert 0 (u 1)
#guard (match rdeTop, rdeELib Texp 0 (u 1) with
  | .sol v, some (.sol w) => Texp.D v == u 1 && v != w | _, _ => false)

/-! ## The `QLogQ` hypothesis is needed (re-review H1's spy, for `rdeE`)

With a non-ℚ-log coefficient `β = 1/(x² + 1)` at `ℚ(x)(eˣ)`, `rdeExp` asks the `pld` question
`α = 1/(x² + 1)` (cancellation, `b ∈ K`), not of ℚ-log form: with an oracle that decides nothing,
the run cites it. With `β = 1` (ℚ-log) it asks `α = 1`. -/

def orcU : ElemOracleFam := fun _ _ _ => .undecided
def alpha0 (q : PLDQ Texp) : Option (Lvl 0) :=
  if h : q.j = 0 then some (cast (congrArg Lvl h) q.α) else none
def spy (β γ : Lvl 1) : List (Option (Lvl 0)) := match rdeXWith orcU Texp β γ with
  | .undecided qs => qs.map alpha0
  | _ => []
#guard (spy (u (1 / (x0 ^ 2 + 1))) (u 1)).contains (some (1 / (x0 ^ 2 + 1)))
#guard !(spy (u 1) (u (1 / x0))).contains (some (1 / (x0 ^ 2 + 1)))

-- `libKind`'s new cases: the library answers these questions uncited (P11a, ℚ-log `β`)
#guard libKind B (.rdeE 1 x0) == some true
#guard libKind B (.dv (1 / x0)) == some true
#guard libKind Texp (.rdeE 1 (u x0 * t1)) == some true
#guard libKind Texp (.dv (u (1 / x0) * t1)) == some true
#guard libKind Tnp (.rdeE 0 1) == none

/-! ## Statements -/

/-- `rdeE`'s and `dv`'s accepted `no` is the library's (canonical, rule 9c (a)). -/
theorem rdeE_dv_no_canonical {n : ℕ} (T : Tower n) (β γ : Lvl n) :
    (LChk T (.rdeE β γ) (some .no) = true → rdeELib T β γ = some .no) ∧
      (LChk T (.dv γ) (some .no) = true → dvLib T γ = some .no) := by
  constructor <;> intro h <;> simpa [LChk] using h

theorem B_logBelowExp : B.IsLogBelowExp := (isLogBelowExpB_iff B).mp rfl

/-- **The meanings are not vacuous** (item 12): a false solution, a false `no` and `none` are not
true answers at level 0. -/
theorem rdeE_ok_nonvacuous : ¬ LOk.{0} B (.rdeE 1 x0) (some (.sol 0)) ∧
    ¬ LOk.{0} B (.rdeE 1 x0) (some .no) ∧ ¬ LOk.{0} B (.rdeE 1 x0) none := by
  have hD : B.D x0 = 1 := Tower.D_base_x
  have hx : B.D (x0 - 1) + 1 * (x0 - 1) = x0 := by
    rw [map_sub, hD, B.D.map_one_eq_zero]; ring
  refine ⟨fun h => ?_, fun h => h IsRegularTower.base ⟨x0 - 1, hx⟩,
    fun h => h IsRegularTower.base B_logBelowExp⟩
  have h' : B.D 0 + 1 * 0 = x0 := h
  rw [map_zero] at h'
  exact x0_ne (by simpa using h'.symm)

theorem dv_ok_nonvacuous : ¬ LOk.{0} B (.dv 1) (some (.sol 0)) ∧
    ¬ LOk.{0} B (.dv 1) (some .no) ∧ ¬ LOk.{0} B (.dv 1) none := by
  have hx : B.D x0 = 1 := Tower.D_base_x
  refine ⟨fun h => ?_, fun h => h IsRegularTower.base ⟨x0, hx⟩,
    fun h => h IsRegularTower.base B_logBelowExp⟩
  have h' : B.D 0 = (1 : Lvl 0) := h
  rw [map_zero] at h'
  exact zero_ne_one h'

/-- `Pess` is `False` for both classes (CP7/CP8: `Pess := True` would let a passed-through question
claim a negative). -/
theorem rdeE_dv_pess_false : ¬ LPess.{0} B (.rdeE 1 x0) ∧ ¬ LPess.{0} B (.dv 1) :=
  ⟨fun h => h, fun h => h⟩

/-- `Pess := False` is faithful: every `rdeE`/`dv` question has a true answer (C8). -/
example {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n) :
    (∃ a, LOk.{0} T (.rdeE β γ) a) ∧ ∃ a, LOk.{0} T (.dv γ) a :=
  ⟨levelClass_okComplete.{0} T hreg (.rdeE β γ), levelClass_okComplete.{0} T hreg (.dv γ)⟩

/-! ## v2 (review H1): `step_decides` assumes `QLogQ`; the reviewer's contradiction as a control

`no_question_free_open` (the reviewer's `Off.lean`, now with the `QLogQ` hypothesis that
`step_decides` takes): at a regular step, a `QLogQ` question whose library kind is `none` cannot
have a question-free tree. Off P11a's class `rdeE`/`dv` questions fail `QLogQ`
(`rdeE_dv_off_not_qlogq`), so `step_decides` no longer applies to them and a question-free `.open_`
tree, which `refines` asks for (`libKind_off`), is allowed. `Tnp` is such a step and is regular. -/

/-- A `QLogQ` question with library kind `none` has no question-free tree in any `P11bLevel`. -/
theorem no_question_free_open (L : P11bLevel.{0}) {n : ℕ} (T : Tower n) (s : Step n)
    (hreg : IsRegularTower (T.snoc s)) (q : LQ (n + 1)) (hqq : QLogQ (T.snoc s) q)
    (hq : ∀ η α, q ≠ LQ.pld η α) (hlib : libKind (T.snoc s) q = none)
    (r : IOut ((levelClass.{0} (T.snoc s)).A q)) (hr : L.step T s q = .ret r) : False := by
  have href := L.refines (T.snoc s) hreg q
  have hc : implComp L.toLevelImpl (T.snoc s) q = .ret r := by
    show flatten (implComp L.toLevelImpl T) (L.step T s q) = .ret r
    rw [hr]; rfl
  rw [hc, hlib] at href
  have hd := L.step_decides T s hreg q hqq hq (fun _ => none) (fun _ _ h => by cases h)
    (by intro q' hq'; rw [hr] at hq'; cases hq')
  rw [hr] at hd
  rcases hd with ⟨a, ha, -⟩ | ha <;> simp [Prog.eval] at ha <;> subst ha <;> cases href

/-- Off P11a's class every `rdeE`/`dv` question has library kind `none` ... -/
theorem libKind_off {n : ℕ} (T : Tower n) (h : T.isLogBelowExpB = false) (β γ : Lvl n) :
    libKind T (.rdeE β γ) = none ∧ libKind T (.dv γ) = none := by
  simp [libKind, rdeELib, dvLib, h]

/-- ... and fails `QLogQ` (v2: `IsLogBelowExp` folded in), so `step_decides` does not apply. -/
theorem rdeE_dv_off_not_qlogq {n : ℕ} (T : Tower n) (h : T.isLogBelowExpB = false) (β γ : Lvl n) :
    ¬ QLogQ T (.rdeE β γ) ∧ ¬ QLogQ T (.dv γ) := by
  have hn : ¬ T.IsLogBelowExp := fun h' => by rw [(isLogBelowExpB_iff T).mpr h'] at h; cases h
  exact ⟨fun hq => hn hq.1, fun hq => hn hq⟩

/-- **Re-check L1 (the reviewer's `SDQ.lean`): CP16's control by meaning.** The off-class `.open_`
tree that `refines` asks for satisfies `StepDecidesQ` (it would fail without the `QLogQ`
antecedent) ... -/
theorem open_ok_off : StepDecidesQ.{0} Texp (.log (Lvl.up x0) ux_ne) (.rdeE 1 1) (.ret .open_) :=
  fun h => absurd h (rdeE_dv_off_not_qlogq Tnp rfl 1 1).1

/-- ... and the mutant's form (no `QLogQ` antecedent) is false for that tree. -/
theorem open_bad_mut : ¬ ((∀ η α, (LQ.rdeE 1 1 : LQ 2) ≠ LQ.pld η α) → ∀ σ, Checked σ →
    DecisiveOn σ (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))) →
    (∃ a, (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))).eval σ = .ans a ∧
      (levelClass.{0} Tnp).chk (.rdeE 1 1) a = true) ∨
    (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))).eval σ = .no) := by
  intro h
  rcases h (by intro _ _ h; cases h) (fun _ => none) (fun _ _ h => by cases h) (by intro _ h; cases h)
    with ⟨a, ha, -⟩ | ha <;> simp [Prog.eval] at ha

-- The off-class case is real: `Tnp` is outside P11a's class and passes the tower check.
#guard Tnp.isLogBelowExpB == false
#guard (match risch Tnp 0 with | .invalidTower _ => false | _ => true)
example : ¬ QLogQ Tnp (.rdeE 1 1) := (rdeE_dv_off_not_qlogq Tnp rfl 1 1).1

/-- On P11a towers the questions P11a asks keep `QLogQ` (ℚ-log `β = 1` at `ℚ(x)(eˣ)`; `dv`
anywhere in the class): the hypothesis loses nothing there. -/
example : QLogQ Texp (.rdeE 1 (u x0 * t1)) ∧ QLogQ Texp (.dv (u (1 / x0) * t1)) := by
  have hT : Texp.IsLogBelowExp := (isLogBelowExpB_iff Texp).mp rfl
  refine ⟨⟨hT, ?_⟩, hT⟩
  have h1 : Texp.D (Lvl.up x0) = 1 := by
    rw [Tower.D_up, Tower.D_base_x, map_one]
  have := rdeCoeff_qlog Texp (Lvl.up x0) []
  simpa [rdeCoeff, h1] using this

end Risch.S1.TC
```
