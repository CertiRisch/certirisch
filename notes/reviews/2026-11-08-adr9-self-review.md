# Author self-review: ADR 0009 draft v1 (G0-Q), NOT INDEPENDENT

> **Not an independent review.** It ran in the session that wrote ADR 0009 (the same
> conversation, after a context summary), at the lead's request, as a top-level session. It does
> not count as the gating review of CLAUDE.md rule 10: an independent review of draft v2 follows.

The report below is `~/scratch/review-adr9/REPORT.md`, copied verbatim (checked: its full text occurs unchanged in this note). It
reviews draft v1 (`8af87db`). The resolutions are draft v2's (same branch, `adr9-g0q`).

---

# Review: ADR 0009 draft v1 (G0-Q, genus-0 radicals), for sign-off

**Reviewed:** `notes/decisions/0009-g0q-genus0-radicals.md` at `8af87db` (branch `adr9-g0q`), with
Appendices A–B (`~/scratch/adr9/Draft.lean`, `Tests.lean`; verbatim, checked below),
`notes/research/v2-scope.md` (§7, the lead's decisions) and CLAUDE.md.
**Worktree:** `~/scratch/wt-review-adr9` (detached at `8af87db`; removed at the end).
**Scratch:** `~/scratch/review-adr9/` (probes `Probe.lean`, `Probe2.lean`, `Probe3.lean`,
`Names.lean`, `rubi24.py`, and their outputs). **No repo file changed.**

**Independence disclosure.** This review ran in the session that wrote ADR 0009 (the same
conversation, after a context summary). It is a top-level session, but not independent of the
author. The lead should weigh it accordingly. If an independent read is wanted for the gate, the
findings below can serve as a checklist for a fresh reviewer.

## Verdict

**Not ready for sign-off.**
- **Two findings need changes to the ADR:**
  - F1: the guarantee stops at the stored problem.
  - F2: the corpus expectation and T4 are wrong for 2 of the 24 entries.
- **Two more need changes before the D7 sign-off and the checklist close:** F3 and F4.
- **The statements G1–G10 survived every counterexample attempt.** They are true as written, as
  far as this review could tell.

## Findings, by severity

### F1 (HIGH). Nothing links the stored problem to the user's integrand; front-end choices flip answers while every check passes

**What is checked.**
- `checkParam` checks the certificate against `n`, `a` and `coord` only.
- `inp.T` and `inp.f` are taken as given.
- `OrigRealization` (D4) interprets `f` through `ρ`, whose level 0 is `t`.

So G4's "original integrand" is `ρ.ρ inp.f`: the **stored** t-form, read in `L`. It is not the
user's `f(x, y)`. G4 is honest about this, but given G1 and G2 it is a short corollary. The
substance of decision 2 ("the original integrand has an elementary integral iff the transformed
one does") does not reach the user's input. The ADR says so ("What the theorems do not cover").

The argument that this is "the same caveat as v1's towers" understates it. Here the front end
does more than build a tower:
- it rewrites radicals and logarithms in terms of `t`;
- those rewrites choose branches and constants;
- and those choices change answers.

**Machine-checked demonstrations** (`Probe.lean`, against the draft). Every input passes
`checkParam`.

| user integrand | front-end choice | stored `f` | `rischG0With` |
|---|---|---|---|
| `∫ eˣ/√x` (the ADR's PGauss, `notElementary`) | a bug drops `/√x` (`f = e^{t²}`) | `θ` | **`integral`** |
| `eˣ/x − eˣ/(x + log x − 3·log x^{1/3})`, `y³ = x`, `t = y` | P468's convention: `log x ↦ 3·log t`, `log y ↦ log t` | `0` | **`integral`** |
| same | literal steps: `log x ↦ log(t³)`, `log y ↦ log t` | as written | **`invalidTower`** |
| `eˣ/x − eˣ/(x + √(x(x+1)) − x·√((x+1)/x))`, `y² = (x+1)/x`, `t = y` | `√(x(x+1)) ↦ +x·y` | `0` | **`integral`** |
| same | `√(x(x+1)) ↦ −x·y` | `θ/x − θ/(x + 2xy)` | **`notElementary`** |

**On the last pair.** Under principal branches, `√(x(x+1)) = x·√((x+1)/x)` for `x > 0` and
`= −x·√((x+1)/x)` for every `x < 0` (checked numerically at −0.25, −0.5 and −2 with `cmath`).
- With the `+` merge, the integrand is `0` on `x > 0` and not 0 on `x < 0`.
- Either merge makes `integral` versus `notElementary` a front-end decision.

This is the analogue of ADR 0008's trap ("a realization fixes each generator only up to a
constant, so … accepts `log(2x) ↦ log x`"; its `eˣ/x − eˣ/(x + log(2x) − log x)` example).
**The ADR's own path test P468 uses exactly that kind of rewrite** (`log x ↦ 3θ` with `θ = log t`,
dropping the constant). It does not record it as a choice.

**Smallest change that makes the guarantee reach the user's input** (proposal):
1. **Store the user's problem in `(x, y)` and check the stored t-form against it.** Add to
   `G0Input`:
   - `src : XYExpr`, the integrand;
   - one `XYExpr` per tower step's argument.

   `XYExpr` has leaves `x`, `y`, `gen i` (an earlier step's generator) and rationals, and the
   nodes `+ − ·`, inverse and natural power. `checkParam` gains:
   - `toT c e : Lvl m`, computed with `x ↦ X(t)`, `y ↦ Y(t)`, `gen i ↦ θᵢ`;
   - the checks: each inverse's argument is nonzero; `toT c src = inp.f`; step `k`'s stored
     argument is `toT c` of its source argument, with the same kind.
2. **No rewriting of step arguments.** `log x` becomes the step `log(X(t))`, for example
   `log(t³)`, never `3·log t`. A log identity then shows up as an irregular tower
   (`invalidTower`), or later as an ADR 0008 checked rewrite. It is never a silent constant.
3. **Restate D4 in user terms.** `x′ = 1`, `yⁿ = a(x)`, and each `θ_k` satisfies the exp or log
   equation of its source argument. Prove the meaning lemma `ρ (toT c e) = ⟦e⟧`. Then G3 and G4
   speak about `⟦src⟧`, and the `deriv` (chain-rule) field becomes a consequence instead of a
   definition.
4. **What stays untrusted, stated as such:** translating SymPy's radical subterms into powers of
   the one `y`. The front end should **merge only powers of the same radicand** (`√a`,
   `(√a)³ = a·√a`) and refuse two different radicands as a compositum. With that rule, the
   sign-merge example is refused. Keep `coord` as problem data: otherwise `unknown`'s cited
   questions depend on the witness's coordinate, against rule 9c.

**Options for where `XYExpr` comes from:**
- ADR 0008's `Expr` with a `y` leaf. This shares semantics with ADR 0008, but depends on a draft
  that is not signed off.
- A minimal own type: no exp/log nodes, since the tower is given step by step.

**Cost:** not in the estimate. Guess 400–1,200 Lean lines (the type, `toT`, the meaning lemma, the
D4 restatement), and the front end gets simpler. Decision 2's "store the transformed tower" is
kept: it is stored and checked. Computing `T` and `f` from `src` and the certificate would be
cleaner, and would need the lead to amend the decision.

### F2 (HIGH). Two of the 24 entries have no elementary Rubi antiderivative; T4 would stop on correct answers

The ADR says "Rubi supplies an antiderivative for each, so the expected answer is `integral`". It
does not. These are the Rubi lines (`rubi24.py` over `~/scratch/exit/rubi/`):
- **R-log-225**, `Log[-1 + 4x + 4 Sqrt[(-1+x) x]]/x`: Rubi's answer is
  `CannotIntegrate[…]`.
- **R-log-524**, `Log[1 + Sqrt[x] - x]/x`: Rubi's antiderivative contains `PolyLog[2, …]`.

The project's own rule (`scripts/make_expcorpus.py`, `rubi_expected`) gives `notElementary`
(presumed) for both. I ran both through the draft's path with hand certificates (`Probe3.lean`).
Both pass `checkParam`, both answer **`notElementary`**.
- In `t`, both are dilogarithms: `2∫ log(1+t−t²)/t dt`, and `∫ log(4t−1)(2/t − 2/(2t−1)) dt`
  with `t = x + y`, `x = t²/(2t−1)`, `4x − 1 + 4y = 4t − 1`. The last identity is checked by a
  `#guard`.
- The other 22 have elementary Rubi antiderivatives (ArcTanh and Log only).

**As written, T4 ("any answer other than `integral`: stop") fires on two correct answers.** A
reader of S5 would see apparent `integral → notElementary` flips.

**Fix:**
- Set per-entry expectations with `rubi_expected`: 22 `integral`, 2 `notElementary` (presumed).
- State T4 as rule 14 against those expectations.
- Correct "Corpus impact" and "Effect on answers". The group "R-log-221–227 … times `xᵏ`" is not
  uniform: `k = −1` is R-log-225.

### F3 (MEDIUM). D7: the type synonym does not enforce which derivation is meant; no sanity tests for the instance

**The instance itself is sound.** `w • D` is a `Derivation ℤ L L`. Instance search does not
unfold `Scaled` (a plain `def`), so there is **no clash** with `L`'s instance. On a `Scaled` type
the `Scaled` instance is found (`Probe2.lean` B and C: `(show Scaled (Lvl 0) 2 from t)′` reads back
as `2`).

**But the synonym does not protect a statement.** When the expected type is `L`, the `′`
elaborates against `L`'s instance, even on `toScaled w a`.
- `((toScaled (2 : Lvl 0) t)′ : Lvl 0) == 1` evaluates to **`true`** (`Probe2.lean`, D).
- `example (w a : L) : ((show Scaled L w from a)′ : L) = a′ := rfl` compiles.
- `toScaled` is cosmetic:
  `HasElementaryIntegral (Scaled L w) a ↔ HasElementaryIntegral (Scaled L w) (toScaled w a)` is
  `Iff.rfl`.

**The draft's statements are currently correct.** G2, G4 and G4a name `Scaled L w` as an explicit
argument (`HasElementaryIntegral (Scaled L w) …`, `Realization T C (Scaled L w)`), so the right
instance is chosen. The risk is in S1 and S4 statements and lemmas, where one ascription silently
switches derivations.

**Recommendation:**
- Make `Scaled` a one-field structure, so that misuse is a type error. `Field` transfers by
  `Equiv`, at small S1 cost.
- Alternatively, add pinning tests per statement.

**Sanity tests are also required.** CLAUDE.md "When proposing a definition" requires them for a
`Differential` instance. The ADR gives none for D7. Feasible `#guard`s, read back through a map
`Scaled L w → L` (not an ascription, per above):
- `t′ = 2` in `Scaled (Lvl 0) 2` (verified: `Probe2.lean` B and C);
- `t′ = 0` for `w = 0` (shows why G2 needs `w ≠ 0`; not yet run in that form).

Also add a non-constant whose scaled derivative is not its unscaled one.

### F4 (MEDIUM). The `unknown` exit's planned path test (S4) has no input to run on

The ADR (checklist item 5) says that an `unknown` path test needs an exp-tower input on which
`risch` answers `unknown`, that "the corpus has one such v1 entry", and that S4 adds the test.
This is out of date.
- After ADR 0007's switch, `corpus/explog_results.json` has **0** `unknown` outcomes (122
  `integral`, 50 `notElementary`, 1 timeout).
- H-unknown-T4 now answers `notElementary`.
- The repo's `unknown` example (`Test/B1PathTestV.lean`) runs `rischV`, the pre-switch run, not
  `risch`.

So the `n = 1` wrapper has no known input to wrap.

**Fix:** state the exit as covered by G3b only, with no end-to-end example, or name an input.
Checklist item 5 requires the end-to-end test only where an example exists, so say which applies.

### F5 (LOW–MEDIUM). T6 and "independent of the K-plan": scope

**The proofs use `risch` only through signed-off statements, and that is right.** The sketches
use:
- `risch_sound`, `risch_unknown_sound`, `risch_ne_internal` and `risch_ne_unknown_of_logTower`,
  all on every tower, with no `hreg` (`Risch/Structure/Switch.lean:53–75`);
- `exists_realization` (signed off in ADR 0005).

**But:**
1. **T6 lists only theorem texts.** G3, G3b, G6 and D6 also depend on these definitions:
   - `RischResult`, `UnknownReason`, `PLDQ` / `PLDQ.Holds`, `RischResult.Holds`;
   - `Realization`, `IsRegularTower`, `Tower.IsLogTower`;
   - `HasElementaryIntegral(AnyConstants)`.

   Extend T6 to them.
2. **Independence covers the proofs, not the outcomes.** The path tests and S5 depend on
   `risch`'s behaviour and speed, which P14's work changes. The transformed problems are exp
   towers such as `exp(t³)`: the class where `notes/p14-slow-inputs.md` records timeouts and
   stack overflows. Say so in the parallel-work claim.

### F6 (LOW). Estimate: arithmetic and the S2 timebox

**Arithmetic and timeboxes:**
- The stage weeks for S1–S5 sum to **7–13**, not 7–14.
- T2 is ambiguous. "4 days or 800 lines for the transfer alone" uses the whole S2 timebox (4
  days) for one part of S2, leaving G1, G1b and G8 no time. Suggest 2 days or 800 lines for the
  transfer, inside S2's 4 days.

**History supports the wide range, and the S2 assets exist.**
- The calibration claims check out: ADR 0006 line 557 (P10, about 1,200 → 7,200–12,250 lines)
  and ADR 0007 line 693 (210 lines against 600–1,000).
- S2's needs are present:
  - `Frac.toRFEquiv : Frac K ≃+* RatFunc K` (`Risch/Tower/Model.lean:41`) and `Frac.toRFHom`;
  - `RatFunc.finrank_eq_max_natDegree`, stated over `K⟮f⟯`;
  - `RatFunc.liftRingHom` and `liftAlgHom`;
  - `algEquivOfTranscendental`;
  - `RatFunc.Luroth.algEquiv`. It needs `import Mathlib.FieldTheory.RatFunc.Luroth`, which
    `Risch` does not import: my `#check` under `import Risch` failed, the note's under
    `import Mathlib` passes.

**F1's fix is not in the estimate:** add 400–1,200 lines.

### F7 (LOW). The 25 → 24 correction leaves stale counts in `v2-scope.md` on the branch

Only §2.4's paragraph is corrected. These still say 25/50 or 50–57:
- line 40;
- lines 363, 367, 376–377;
- lines 393 and 617;
- **line 689, the lead's decision 4 itself** ("(25 → 50)").

Either correct each, or add one note at the top of §2.4 that supersedes them.

### F8 (LOW). The guard mutation control is not a mutation of the reviewed test file

`Mut.lean` comes from an earlier version of the tests:
- it lacks six of the 27 guards (the honest `n = 1`, `a = 0` guard; the two zero-witness
  forgeries; `PInv`; the zero integrand);
- its path tests are `#eval`s, not `#guard`s;
- it differs from `DraftTests.lean` in 23 diff lines.

It still shows that one flipped honest guard and one flipped forgery guard fail (exit 1, two
"Expression" errors). `Mut2.lean` is a true one-line mutation (PGauss → `integral`; exit 1).
Regenerate `Mut.lean` from the final file.

### F9 (LOW). The failure-site table has no rows for F1's failure sites

Missing rows:
- the stored problem is not the user's;
- a front-end rewrite fixes a log constant or a radical sign.

`check_failure_sites.py` cannot see missing rows. Add them, citing the F1 meaning lemma once it
exists.

## Item-by-item

### 1. The link to the user's integrand

Not checked: see F1, with the proposal there.

### 2. Statements

No counterexample to any statement. Arguments checked:

- **G1, G1b, G8.** Let `ψ : ℚ(x)[y] → ℚ(t)` send `x ↦ X`, `y ↦ Y`.
  - Its image `ℚ(X)[Y]` contains `t` by the coordinate check, so `ψ` is onto.
  - `[ℚ(t) : ℚ(X)] = deg X = n` (`finrank_eq_max_natDegree`).
  - `Y` generates over `ℚ(X)` and is a root of `Yⁿ − a(X)`, so that polynomial is its minimal
    polynomial. Hence irreducible, and `ker ψ = (yⁿ − a)`.
  - The same computation works over any `C`, since num/den stay coprime: that is G1b.
  - **In a realization:** the map `E → L` (`x ↦ ev x`, `y ↦ y`) and `ρ₀` agree on `t`, by the
    field `coord`, and both are ring homs out of the field `ℚ(t)`. So they agree, giving
    `ev x = ρ(X)` and `y = ρ(Y)`.
  - The third conjunct of G1 comes from the `deriv` field at level 0 and `x′ = 1`.
  - **G8:** `ψ₁ψ₂⁻¹` fixes `t`, so it is the identity.
  - **The checker's mechanics:** `subst` is evaluated only at a non-constant `X`, so no
    denominator vanishes. `Frac` holds reduced fractions only (`Risch/Tower/Frac.lean:33`, unique
    by `toRF_injective`), so `degX` and `=` are canonical.
- **G2** (`HasElementaryIntegral` as defined at `Risch/DifferentialAlgebra/Elementary.lean:50`):
  - `IsElementaryOver`'s three disjuncts and `ContainConstants` are invariant under `D ↦ w·D` for
    `w ≠ 0`: algebraic; `t′ = u′/u`; `t′/t = u′`.
  - The extension `M` becomes `Scaled M (ι w)` in the same universe.
  - `w ≠ 0` is necessary: `w = 0` makes the derivation zero, by the instance's definition. Not
    machine-checked here: my `#guard` for it used an ascription and hit F3's hazard.
  - `CharZero F` is unused (harmless).
  - Cost note: the converse needs a transport along `Scaled (Scaled F w) w⁻¹ ≅ F`, a small lemma
    to plan in S1.
- **G4a and G4** follow from G1 and G2.
  - `Realization` (`Risch/Tower/Realization.lean:26`) has the data field `ρ` only, so
    `toRealization_ρ` pins `toRealization` and G4's statement is determined.
  - The chain rule gives `(w·D)(ρg) = ρ(T.D g)`; constants are unchanged.
  - Accurate as stated: about the stored `f` (F1).
- **G5.** The sketch works. `L := Scaled L′ (1/ρ′(X′))` from `exists_realization` (same universe),
  with:
  - `x′ = 1`, since `X′ ≠ 0` because `deg X ≥ 1`;
  - `deriv` holds with factor `1/w`;
  - `ev := ρ′ ∘ (x ↦ X)`, which needs the substitution as a ring hom: S2's
    `liftRingHom`/`aeval` work.
- **G6.** True as stated. `risch_ne_unknown_of_logTower` no longer needs `hreg`, after ADR
  0006/0007.
- **G9.** True by definition. Note that it states no completeness: a producer may refuse a
  parametrizable input. That is by design (producer as a parameter), but the user text "Reasons:
  genus > 0, …" is informal and uncertified, so say so.
- **G3 and G3b** transport v1's statements through G4.
- **Extra forgeries** (`Probe.lean`), all rejected:
  - the `t ↦ 1/t` reparametrization of an honest certificate;
  - two candidates for a non-generating coordinate (`t = x + y`, `y² = x`, where
    `[ℚ(x,y) : ℚ(t)] = 2`);
  - a `coord` with a `y`-power `≥ n`;
  - constant `a` with `n = 3`.

  Honest control: a trailing zero in `coord` is accepted.
- **Optional:** D6's `integral` claims only `HasElementaryIntegral`. The returned certificate,
  in `t`, is also an antiderivative of `f` with respect to `d/dx`, since `(w·D)G = w·f` gives
  `DG = f`. A one-line corollary would let the front end present it in `x`.

### 3. Branches

**In the formal semantics there is no trap.**
- D4 lets a realization take any root `y` of `yⁿ = a(x)`, with `t ↦ coord(x, y)`.
- Every branch is a realization, and G3 holds in all of them.
- Under `y ↦ ζy`, both the user's integrand and the stored one move together, through `coord`.

**The trap is in the front end's merges and rewrites** (F1's table: `√(x(x+1))` versus
`x√((x+1)/x)`, and `log x` versus `3 log x^{1/3}`). It is the ADR 0008 analogue.

**The 24 corpus entries are safe.** Each uses a single radicand. Its rewrites
(`x^{3/2} = x·√x`, `log x = 2 log √x`, `log x = 3 log x^{1/3}`) are valid identities of principal
branches. But nothing checks that, and P468 encodes the last as a constant-dropping step.

### 4. D7

Sound, and no instance clash. Fragile under ascription (F3), and has no sanity tests (F3).

### 5. Corpus impact, T4, and K-plan independence

- **The 24-entry list matches the triage** (with R-log-369 excluded), and the not-reached
  arithmetic adds up: 18 + 6 + 2 + 1 + 2 + 1 = 30, and 49 + 30 = 79.
- **Expectations and T4 are wrong for R-log-225 and R-log-524** (F2).
- **Independence holds for the proofs**, with T6 to be extended; not for outcomes (F5).

### 6. Estimate and the S2 timebox

See F6. The wide range is justified by history.

### 7. Trust base

All re-run from copies in `~/scratch/review-adr9/`, against the review worktree's build.
- **Build:** `.lake/packages` symlinked, `.lake/build` copied from `wt-adr9` at the same commit.
  `lake build Risch`: "Build completed successfully (3014 jobs)".
- **The appendices are verbatim:**
  - `Draft.lean` and `Tests.lean` equal Appendices A and B;
  - `DraftTests.lean` = `Draft.lean` + `Tests.lean` without its import line.
- **Lean runs:**
  - `lake env lean Draft.lean`: exit 0, 13 `sorry` warnings, 0 errors.
  - `lake env lean DraftTests.lean`: exit 0, 13 `sorry` warnings, 0 errors. 27 `#guard` lines.
  - `Mut.lean`: exit 1, two "error: Expression" (lines 267, 294). `Mut2.lean`: exit 1, one
    (line 332). See F8 on `Mut.lean`'s base.
- **Failure-site check** (`check_failure_sites.py … --section "7. Failure-site table"`):
  - with `--draft DraftTests.lean`: "failure-site check passed (10 rows)", exit 0;
  - with `--draft Draft.lean`: also passes;
  - negative control `AdrMut.md`: "FAIL row internal errors pass through: names no
    theorem/lemma of the draft", exit 1. Its only table change is that row's cell
    (`risch_ne_internal`).
- **Gaps:**
  - the `unknown` exit (F4);
  - D7's missing sanity tests (F3);
  - the failure-site rows for F1 (F9).

## Commands run (outputs summarized above)

- **Set-up:**
  - `git worktree add --detach ~/scratch/wt-review-adr9 8af87db`;
  - `.lake` set up as described in item 7;
  - `lake build Risch`.
- **Lean runs**, each `lake env lean ~/scratch/review-adr9/<f>.lean`, for
  `f ∈ {Draft, DraftTests, Mut, Mut2, Probe, Probe2, Probe3, Names}`. Outputs are in
  `out-*.txt` for the first four.
  - `Probe.lean`: Q1 and Q3 `#eval`s: `integral`, `integral`, `invalidTower`, `integral`,
    `notElementary`. The six extra forgery guards pass. (Its only errors are three D7 probes, lines
    275, 283 and 284, which failed because of the ascription hazard; that failure is what F3
    reports.)
  - `Probe2.lean`: five `#eval`s. `true` ×4 (A, B, C, and D's `== 1`); D's `== 2` evaluates to
    `false`.
  - `Probe3.lean`: R-log-524 `notElementary`, R-log-225 `notElementary`. Its side proofs use
    `native_decide`, scratch only.
  - `Names.lean`: every name exists except `RatFunc.Luroth.algEquiv` under `import Risch`. It
    exists in `Mathlib/FieldTheory/RatFunc/Luroth.lean:497`.
- **Scripts:**
  - `python3 scripts/check_failure_sites.py` (three runs, as in item 7);
  - `python3 -I ~/scratch/review-adr9/rubi24.py ~/scratch/exit/rubi`: the 24 Rubi lines;
  - a `python3` count of `corpus/explog_results.json` outcomes;
  - `python3 -c` with `cmath`: the branch comparison.
- **Reading:** `grep` and `sed` over `Risch/`, `notes/`, `scripts/make_expcorpus.py`, and ADR 0008
  on `origin/adr8-towers`.
- **Clean-up:** `git worktree remove ~/scratch/wt-review-adr9`.

---

## Resolutions (author, 2026-11-08)

The lead's instructions (2026-11-08) were to resolve every finding in draft v2: adopt F1's
proposed fix with its estimate; T4 against `rubi_expected`; `Scaled` as a one-field structure
with the sanity tests CLAUDE.md requires; `unknown`'s pass-through tested with a constructed
result; T6 widened and the independence claim limited to proofs; F6–F9 fixed. Draft v2 is
`~/scratch/adr9/v2/Draft.lean` and `Tests.lean` (ADR 0009, Appendices A and B). The details are in
ADR 0009, "Changes from draft v1".

| finding | resolution |
|---|---|
| **F1** | **Fixed as proposed.** Source expressions `XYExpr` in `x`, `y` (D1a); `checkSrc` (D3a) checks the stored tower and integrand against them under `x = X(t)`, `y = Y(t)`, step by step, with no rewriting of a step's argument. `OrigRealization` is stated in `x`, `y` (source step equations; v1's chain-rule field removed); answers speak about the source integrand. New refusal reason `sourceMismatch`; new statements G11 `toT_sound`, G12 `checkSrc_sound`; G9 covers the third reason. The review's demonstrations are tests: the dropped factor and v1's rewritten R-log-468 now give `sourceMismatch`; the merged log constant is refused, and the literal steps pass and give `invalidTower` (the test uses the core `log x − 3 log y`, since the depth-3 version took about 4 minutes per guard). R-log-468 is stored literally (`log(t³)`), still `integral`. The front-end rules (one radicand; no rewriting) are stated, and the remaining limit (a two-radicand merge, which the rule refuses) is a test showing both signs pass `checkSrc` with different answers. Estimate: a new stage S2b, 400–1,200 lines, 1–3 weeks, 3 days. |
| **F2** | **Fixed.** Per-entry expectations from `rubi_expected` (`expect24.py`: 22 `integral`, R-log-225 and R-log-524 `notElementary` presumed); T4 compares against them. R-log-524 and R-log-225 are path tests, both `notElementary`. |
| **F3** | **Fixed.** `Scaled` is a one-field structure; its `Field` instance is transported by `Equiv.field`, and its `Differential` instance's laws are proved (no `sorry`). Six sanity `#guard`s (`t′ = 2`; `(t²)′ = 4t` against `2t`; `3′ = 0`; `w = t`; `w = 0`). The misuse is a type error, pinned by `#guard_msgs`, with a negative control (Mut6). |
| **F4** | **Fixed as instructed.** `rischG0Core` takes the solver as a parameter (`rischG0With` passes `risch`); a constructed solver gives `unknown 1` (one cited question, about the stored tower's exp step) and `unknown other`; refusals come before it. G7 states pass-through for every solver. The ADR says that no end-to-end input exists. |
| **F5** | **Fixed.** T6 lists the definitions the statements use; the Context limits independence to proofs and says that tests and S5 outcomes depend on `risch`'s behaviour and speed. |
| **F6** | **Fixed.** Totals recomputed from the rows (1,800–5,500 lines, 8–16 weeks with S2b); T2 is 2 days or 800 lines for the transfer inside S2's 4 days; the calendar guess (2–3 weeks) is set against the timebox sum (18 working days). |
| **F7** | **Fixed** in `notes/research/v2-scope.md` on this branch: every count is after the R-log-369 correction, with the first-recorded values noted (including decision 4's). |
| **F8** | **Fixed.** Six mutants, each `DraftTests.lean` with an asserted single replacement; all fail. |
| **F9** | **Fixed.** Five new failure-site rows; the check passes (15 rows), and its negative control fails. |

## Provenance check (2026-11-08)

- **The reviewer was this top-level session** (`29f100dc-2f64-4306-9d82-800aade657cd`), not a
  sub-agent, so `scripts/extract_subagent_report.py` does not apply.
- **`REPORT.md` is reproduced exactly by replaying the session's own writes of it, in order**
  (`~/scratch/review-adr9/replay.py` over the transcript; result `identical: True`): one `Write`,
  then two Bash `python3` edits. The first corrected the note on `Probe.lean`'s errors, the second
  three overstatements (the `Probe2` count, and two `w = 0` claims that were not machine-checked).
  No other tool call writes it.
- **Rule 10's "as well as printing it" is not met.** The session's final message was a summary
  and said so ("I haven't printed it in full here"). The file is the only full copy.
- **No repo changes by the review.** It worked in the detached worktree
  `~/scratch/wt-review-adr9`, removed at the end.
