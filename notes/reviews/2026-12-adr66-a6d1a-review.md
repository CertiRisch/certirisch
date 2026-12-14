# Review: ADR 0066 §17, stage A6d-1a (draft v1), the trig route's `direct` answers on whole intervals

**Reviewer:** independent review session (2026-12-13), briefed by the lead. I did not write the draft.
**Reviewed:** branch `a6cd-scope` at `f559c283` (ADR 0066 §17; `notes/research/analytic-model/adr66/a6d1a/`:
`DraftA6d1a.lean`, `TestTrigBody.lean`, `mutants-a6d1a.json`, `mut-v1.out`, `mut-v2.out`, `compile-v1.out`). The
branch tip `3121dca9` adds only §17.7 (the lead's decisions on §17.6); I read it too.
**Read:** ADR 0066 §0–§17 (§3–§4 and §12–§16 in full; §5–§11 for context), the draft and path test in full, and on
`main`: `Risch/Analytic/RealForm.lean` (D-V, D-θ, D-G), `Risch/Analytic/Cross.lean` (`exclSet`, `lamHom`,
`jumpLattice`, `open_diff`), `Risch/Tower/Uniqueness.lean` (`Lvl.mem_of_gens`), `Risch/Build/EndToEnd.lean`
(`Tower.D_x`), `scripts/mutate_common.py` (rule 8, the proofs-on mode).
**Rule 10:** no repo file was changed except this note on the new branch `adr66-a6d1a-review`. My scratch work is in
`~/scratch/review-adr66-a6d1a/`.

## Verdict

**Sign off the statements after two Medium fixes (M-1, M-2). No new draft round is needed.** The definitions and
the headline statements are faithful:
- `tauq` is the right function. `tGerm_eq` pins it to A5b's signed-off `tGerm` at every point and for every
  domain.
- `certRHS` is pinned by definitional equality from both sides.
- `trig_pullback` has the right direction and factor.
- The ∀ form, the ∃ form and the lattice really give one antiderivative through the chart points, with no
  hidden hypothesis beyond `KHypsK` on `J` and `o.n = 0`.

The weak part is the evidence, not the statements:
- **Four of the sixteen mutated statements are true.** I proved them in Lean. Their "catches" are proof breakage
  of true statements, and §17.4.2 argues the opposite for each.
- **No mutant is caught by a test's meaning.** The "by meaning" catches are proofs-on catches with an argument on
  the side.
- **The unconditional corollary is stated with the maps as hypotheses, and its path-test instance exports only
  the trivial part.** The one-line composition that would state "from `KHypsK` on `J`" is missing.

Both fixes are cheap: about 60–120 lines of tests and one short corollary.

| id | severity | finding | fix |
|---|---|---|---|
| M-1 | Medium | 4 of 16 `prop_mutants` (U1, X2, K1, S1) are true statements (machine-checked here); no catch is by a test's meaning; the claimed falsities of P2, P3, D1, R1 are argued, not checked | list U1/X2/K1/S1 as true (or replace them); add machine-checked refutations on the path test; re-run at the build with the statement check in `tests` |
| M-2 | Medium | no stated theorem goes from `KHypsK` on `J` to the antiderivative; `trig_cross_unconditional` takes the maps; `path_trig_unconditional` exports only `∃ F, F′ = 1/(2 + cos)` (true by the FTC alone) | add a composed corollary from `hk`; make the path test export `F = G_ℝ` off the excluded set |
| L-1 | Low | `hp`, `rc`, `h`, `hr` are inert in `trig_cross`, `trig_cross_exists` and `trig_cross_unconditional` (`have _ := hr`); a failure-site row cites them for "the certificate is the run's" | say so in the docstrings; cite `trig_family_exists`, `ctlT_ok` (and M-2's corollary) in that row |
| L-2 | Low | `trig_pullback` has a third hypothesis, `hcond` (ADR 0026's conditions for `e_t` at `t`), beyond `cos(qx/2) ≠ 0`; it is stated, but §4.2 and the brief describe only `cos ≠ 0`, and no control or lemma relates `hcond` to `KHypsK` at `x` | record it as a hypothesis in its own right in §17.1; optionally derive it from `hk ∧ hcos` |
| L-3 | Low | §17.5 and §17.7: "every rational function of `sin x`, `cos x` … is on `ℚ(x)`" is not proved (`ctlT` checks one instance) | cite `TRIG26_RESULTS.md` (26 of 26 `n = 0`) as evidence, or phrase it as expected |
| L-4 | Low | the headlines give an antiderivative of `Re (cvalL L e)`; §4.2 item 3's "`e(x)` is real … for free" is not stated in A6d-1a | optional corollary: `cvalL L e` real on `J`; otherwise drop the claim from §4.2's plan |
| L-5 | Low | the definitions up for sign-off (`tauq`, `certRHS`) were never mutated in §17.4.2's table | add the definition mutants (run here, below) to the table |
| N-1 | Nit | `comp_all`'s `hg`, `hgz` and `scaled_identity`'s `hw` are redundant (K1, S1 below) | drop them, or keep them and say they are not needed |
| N-2 | Nit | the path test never shows that the chart points are in `exclSet` (that the crossing is forced) | optional: `Zc ⊆ exclSet Set.univ φ c` in the path test |

## 1. The definitions `tauq` (D-τ) and `certRHS`

**`tauq q z = −i·(e^{iqz} − 1)/(e^{iqz} + 1)`: faithful.**
- **The formula is right.** `tan θ = −i·(e^{2iθ} − 1)/(e^{2iθ} + 1)` with `θ = qz/2`.
- **At the chart points** (`e^{iqz} = −1`) Lean's `x/0 = 0` gives a junk value of `0`. It is harmless:
  - `tauq` is used only as a germ (`mk z₀ (tauq q) _`, meromorphic by `tauq_mero`);
  - or where `cos(qz/2) ≠ 0` (`tauq_eq_tan`, `tauq_real`).
- **It is pinned.** `tGerm_eq` states `tGerm D q = mk z₀ (tauq q) _` for **every** `z₀` and every `D`, against
  A5b's signed-off `tGerm`. That is the strongest available tie: any change to `tauq` that changes its germ
  anywhere breaks `tGerm_eq`'s proof. I checked this with three definition mutants (sign, frequency,
  denominator), all caught (L-5, §5.3).
- `tauq_eq_tan` and `tauq_real` tie it to Mathlib's `Complex.tan` and `Real.tan` off the chart points, with the
  right derivative `(q/2)(1 + tan²)`.

**`certRHS`: faithful, and pinned from both sides by definitional equality.**
- It is an `abbrev` whose body is, character for character, the right-hand side of:
  - `realForm_cross_gen`'s inline `hid`, into which `trig_cross` passes its `hid`;
  - `scaled_identity`'s conclusion, which `trig_family_exists` returns as its `hid`.
- So a change to `certRHS` breaks a proof on one side or the other. Three definition mutants (drop the root sums,
  subtract the logs, `v` underived) confirm this (§5.3).

**Sign-off recommendation:** sign off D-τ and `certRHS` as drafted.

## 2. `trig_pullback` (A6d-P)

**The direction and the factor are right.**
- With `x = (2/q)·arctan t`, `dx/dt = 2/(q(1 + t²))`.
- `∫ e dx = ∫ e_t dt` means `e_t = e·dx/dt`, so `e(x) = e_t(t)·(q/2)·(1 + t²)`, as stated.
- **On the path test** (`q = 1`, `e_t = 2/(t² + 3)`, `t = tan(x/2)`):
  - `1/(2 + cos x) = (1 + t²)/(3 + t²)`;
  - `e_t(t)·(1/2)(1 + t²) = (1 + t²)/(t² + 3)`. ✓

**The hypotheses are `hk` (`KHypsK` at `x`), `ho` (`o.n = 0`), `hcos` (`cos(qx/2) ≠ 0`) and `hcond`** (ADR 0026's
conditions for `e_t` at `t = tan(qx/2)`).
- `hcos` is needed, and `pullback_fails_at_chart` shows it on the path test's own data at `π`.
- **`hcond` is a hypothesis in its own right (L-2).** It is listed in §17.1, but §4.2 item 3 and the brief present
  the pullback as needing only `cos ≠ 0`.
  - It is needed for the stated reading: `realValAt` reads `p.et` syntactically. At a point where a syntactic
    condition of `p.et` fails but `e` is analytic at `x`, the right-hand side is junk, so the hypothesis is
    honest.
  - But nothing relates it to `hk`. Whether `hk ∧ hcos` implies `hcond` for `toTrig`'s output is open.
  - Not a defect. **Suggested:** say in §17.1 that `hcond` is not derived from `hk`, and, if it is cheap, prove
    `hk ∧ hcos → hcond` for `toTrig`'s output, so that the pullback holds at every non-chart point of `J`.
- **`q ≠ 0` is derived** (from `w ≠ 0`), and `tauq_zero` records the degenerate case. Good.
- **The conclusion is real-valued** (`(… : ℝ) : ℂ`), and `p.et : Expr` has rational coefficients. So the pullback
  also gives realness of `e` off the chart points (see L-4).

## 3. The ∀ form, the ∃ form, the lattice and the unconditional corollary

**They say "one antiderivative on the whole interval, chart points included", and the chart points are crossed,
not excluded.**
- `trig_cross` takes `J` open and preconnected, so an interval. Its hypotheses `hF` (`cvalL L e` analytic at
  every `s ∈ J`) and `hid` (the identity at every `s ∈ J`) are quantified over **all** of `J`, chart points
  included.
- The conclusion's `F` satisfies `HasDerivAt F (Re …) t` for every `t ∈ J`. `Z` is any closed discrete set, and
  the chart points may lie in it.
- **On the path test:**
  - `J = ℝ` and `Z = Zc` (exactly the chart points);
  - `F` is one antiderivative of `1/(2 + cos)` on `ℝ`;
  - `jump_trig` shows that `F − G_ℝ` changes by `2π/√3` across `π`. So `G_ℝ` with principal arguments is not a
    restriction of `F` (the classical wrong answer), and the lattice clause is met non-vacuously.
- **The ∃ form is meaningful.** `θ'` must still be a continuous argument (`ContArg`) on `J \ Z`, so `θ' − θ` is
  locally in `2πℤ`, and the re-choice is constrained to the lattice.

**No hidden hypothesis, but the composition is left to the reader (M-2).**
- `trig_cross`, `trig_cross_exists` and `trig_cross_unconditional` all take the family (`φ`, `hx`, `hid`) and
  `hF` as hypotheses. `trig_family_exists` produces them from `hk : ∀ s ∈ J, KHypsK e s L (D s)`. The composite
  hypothesis is therefore exactly `KHypsK` on `J` (with `ho`), which is the right one.
- But **no stated theorem says so**, and the corollary named "unconditional" still has four hypotheses about
  internal maps.
- **The path test doesn't close the gap.** `path_trig_unconditional` composes the two, but exports only
  `∃ F, ∀ t, HasDerivAt F (2 + cos t)⁻¹ t`. That is true by the FTC for any continuous integrand, independent of
  the certificate, so it is no evidence for A6d-U. It drops the clause `F = G_ℝ` on `J \ exclSet`, which is
  the content.
- **Fix:**
  - add the composed corollary, e.g. `trig_cross_of_hyps`: the run's data with `hr`, `ho`, `J` open
    preconnected, `L`, `D`, `hk` ⊢ `∃ φ, hx ∧ hid ∧ exclSet discrete ∧ ∃ V U S θ, … ∧ ∃ F, (∀ t ∈ J, HasDerivAt F
    (cvalL L e t).re t) ∧ ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t`. This is about 15 lines, from
    `trig_family_exists` and `trig_cross_unconditional`;
  - pin it in the statement check;
  - make `path_trig_unconditional` export the `F = G_ℝ` clause. It can still use its own `Z`; N-2 adds
    `exclSet`.

**L-1: the run hypotheses are inert in the three trig headlines.**
- Their proofs begin `have _ := hr; have _ := hp` and never use `hp`, `rc`, `h` or `hr`. The statements hold for
  any checked certificate and any family with `hx` and `hid`.
- That is fine (and more general), but:
  - the docstrings ("For `routeTrig3`'s `direct` `integral` answer …") suggest the run is used;
  - §17.4.1's row "the certificate is not the run's answer" cites `trig_cross`, which cannot exclude it.
- The tie to the run is `trig_family_exists` (it uses `hr` through `trig_direct_germ`) and `ctlT_ok`.
- **Fix:** say this in the docstrings and cite the right lemmas in the row. M-2's corollary would use `hr` for
  real.

## 4. The `ℚ(x)` restriction

**Correctly stated. No statement silently assumes more.**
- **Where `ho : o.n = 0` appears:**
  - It is an explicit hypothesis of `trig_coherent`, `trig_cross`, `trig_cross_exists`,
    `trig_cross_unconditional` and `trig_pullback`.
  - `trig_family_exists` does not need it and does not take it.
- **What it rules out:** `Lvl n` is over `ℚ` (`Lvl n := LvlK ℚ n`; `Lvl.mem_of_gens` generates over `ℚ`). So with
  `o.n = 0`, pinning `x` (`hx`) pins the whole family, and coherence follows. There is no freedom on constants
  (no `i ↦ −i` choice), which I checked because it could have been one.
- **§17.7's reason for the limitation is right:** A5b-TD pins `ψ` only on `x` and the top value.
- **L-3:** the coverage sentence "every rational function of `sin x` and `cos x` has a rational `e_t`, so its
  `direct` answer is on `ℚ(x)`" is a claim about `repOf`, not proved. `ctlT` checks one instance. No statement
  depends on it (`ho` is a hypothesis), but the ADR should cite `TRIG26_RESULTS.md`'s 26 of 26 `n = 0` as the
  evidence, or say "expected".

## 5. The evidence

### 5.1 The path test and its controls

- **The path is end to end, with no stand-in.**
  - `ctlT_ok` checks the run in the kernel: `q = 1`, `e_t = etCos`, `o.n = 0`, `v = 0`, no logs, and one root
    sum `R = z² + 1/3`, `S = x + 3z`.
  - `eCos_hyps` proves `KHypsK` at every real point, so `J = ℝ` includes the chart points (`chart_point_covered`).
  - `path_trig` goes through every stage.
- **The non-vacuity of the lattice clause is good evidence.** `path_trig_jump` shows the jump `2π/√3 ≠ 0` for
  every antiderivative, and that it lies in `jumpLattice c` (`k = −1` on the slot `i/√3`). This is §4.3's first
  planned control ("`H∘tan` alone jumps at `π`"). §4.3's second control (`∫₀^{2π} e = 2π/√3` against the naive 0)
  belongs to A6d-1b with the period integral; its absence here is consistent with §16.
- **`pullback_fails_at_chart` is a non-vacuous control.** Its point `π` meets every other hypothesis of A6d-P
  (`chart_point_covered`, `etCos_cond`), and the formula reads `1 = 1/3` there.
- **Weak spot (M-2):** `path_trig_unconditional` exports only the FTC-trivial part (above).

### 5.2 The 16 mutants (M-1)

**How the mode works.**
- All 16 are `prop_mutants` (the harness's rule 8, proofs on). A mutant is caught iff draft + tests fail to
  compile.
- For a mutated **theorem statement**, the mutated theorem's own proof almost always breaks. A proofs-on catch is
  therefore no evidence about meaning unless the mutated statement is shown false.
- The helpers-`sorry`'d phase of `mut-v2.out` caught nothing (it has no `mutants`). So **no mutant is caught by a
  test's meaning**: the "by meaning" entries of §17.4.2 are proofs-on catches with an argument.

**Four mutated statements are true.** I proved each in Lean, in `~/scratch/review-adr66-a6d1a/lean/Equiv.lean`
(the draft followed by the four proofs; command in §6). The compile exited 0 with no `sorry`, and all four
`#print axioms` lines are standard.

| mutant | §17.4.2 says | in fact | proof (`Risch.Analytic.A6dReview`) |
|---|---|---|---|
| **U1** `trig_cross_unconditional`: `F = G_ℝ` on all of `J` | false, "as R1" (junk at `Z`) | **true.** `RealRep` and `ContArg` constrain `V`, `U`, `S`, `θ` only near points of `J \ Z`, so the existential can redefine `V` at the points of `exclSet` to make `realForm = F` there. | `U1_true`, from the unmutated statement |
| **X2** `cross_reps_exist_gen`: `S ≠ 0` on all of `J` | false ("`S` vanishing on `Z`") | **true**, for the same reason: set `S := 1` on `exclSet` | `X2_true`, from the unmutated statement |
| **K1** `comp_all` without `g` analytic | false ("`g` discontinuous") | **true.** The subfield's carrier already carries `MeromorphicAt (A ∘ g) z`, which is closed under the field operations, so neither `hg` nor `hgz` is needed. | `K1_true`, direct |
| **S1** `scaled_identity` without `w ≠ 0` | false ("`w = 0` collapses the scaled derivation") | **true, vacuously.** `w = 0` and `hι` force `ι((ψ x)′) = 0`, while `hψ` and `Tower.D_x` give `(ψ x)′ = 1`. | `S1_true`, direct |

These four mutants test nothing. U1 and X2 also show that the restriction "on `J \ exclSet`" in those ∃
conclusions is cosmetic. That is harmless: the content is the derivative on all of `J` and the equality off `Z`.
K1 and S1 show redundant hypotheses (N-1).

**The other twelve are false, as argued, but only P1 and R2/E1 have a machine-checked refutation on the
instance:**
- P1: `pullback_fails_at_chart`;
- R2 and E1: `path_trig_jump`.

The rest are argued:
- P2 (`x = 0`: `1/3` against `2/3`), P3 (`x = π/2`: `1/2` against `2/3`) and D1 (`τ₁′(0) = 1/2`, not `1`) are
  concrete real computations on the path test's data;
- R1 could be refuted from `Gc_left` and `Gc_right`: `F − G_ℝ` has different one-sided limits at `π`, so it is
  not locally constant there;
- T1 and F1 could be refuted from `tauq_one` against `tan t` at `t = π/2`.

None of these refutations is in the tests yet. Each would be a few lines in `TestTrigBody.lean`, stated as the
negation of the mutated claim on the instance.

**Should some be caught by meaning? Yes, in the only sense available for theorem statements.**
- A mutated theorem with its proof `sorry`'d cannot make a test fail unless the test uses the statement's exact
  shape. That is what the statement check (`Test/Adr66Statements.lean`, not yet written; §17.4 item 14) does
  textually, and it will catch every one of the 12 false statement mutants.
- **Suggested fix:**
  1. List U1, X2, K1 and S1 as true mutants, or replace them with false ones. For example:
     - U1's intent is already covered by E1;
     - X2′: `θ` continuous on all of `J`. It is false on the path test: the argument of `tan(t/2) + i√3` tends
       to `0` as `t → π⁻` and to `π` as `t → π⁺`, so no continuous choice exists at `π`;
     - drop K1 and S1, or make them definition mutants.
  2. Add machine-checked refutations on the instance for P2, P3, D1, R1, T1 and F1. About 40–80 lines of
     real-number computations. Then "false" in the table is checked, not argued.
  3. At the build (harness rule 10), re-run the spec on the merged modules with the statement check among the
     `tests`, so that the statement mutants are caught by a test, and record that table.
  4. Correct §17.4.2's four arguments.

### 5.3 Definition mutants (L-5), run by this review

§17.4.2 mutates statements only, never the two definitions up for sign-off. I ran six definition mutants with the
shared harness, in its proofs-on mode, on the same draft and path test. Spec:
`~/scratch/review-adr66-a6d1a/mut/mutants-defs.json`.

All six are caught. Each fails to compile in draft + path test, which is where these definitions are pinned:
`tGerm_eq` for `tauq`, and the definitional equalities around `trig_family_exists` and `trig_cross` for
`certRHS`. For a definition, a catch by proof breakage of a theorem that ties it to signed-off objects is the
evidence wanted. Output (`mut-defs.out`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (34.8 s, peak 9937 MB)
BASE (proofs on): 0 #guard failures, 0 other errors (34.7 s, peak 9906 MB)
DT1 tauq sign flipped (-tan): 0 #guard failures, 2 other errors -> caught (proofs on)
DT2 tauq at e^{2iqz} (tan(qz)): 0 #guard failures, 15 other errors -> caught (proofs on)
DT3 tauq denominator e^{iqz} - 1: 0 #guard failures, 5 other errors -> caught (proofs on)
DC1 certRHS without the root sums: 0 #guard failures, 4 other errors -> caught (proofs on)
DC2 certRHS with the logs subtracted: 0 #guard failures, 4 other errors -> caught (proofs on)
DC3 certRHS with v underived: 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], ...
283.75 s 9352500 KB
exit 0
```

(The two `WARNING` lines about BASE's peak being over half the cap are omitted above; the full output is in
`~/scratch/review-adr66-a6d1a/mut/mut-defs.out`.) **Suggested:** add these six mutants to `mutants-a6d1a.json`
and to §17.4.2's table.

## 6. Commands run (2026-12-13)

1. `git fetch origin`. Branch `a6cd-scope` at `3121dca9`; the reviewed files are taken from `f559c283`
   (`git show f559c283:<path>`). They are identical to `~/scratch/a6cd-scope/a6d/{DraftA6d1a,TestTrigBody}.lean`
   (`diff -q`: no output).
2. The four true mutants. In `~/scratch/review-adr66-a6d1a/lean/Equiv.lean` (the draft without its `import` and
   `#print` lines, with `import Risch.Build.EndToEnd` added for `Tower.D_x`, then the four proofs), run from
   `~/scratch/wt-a6c-build` (the A6c build, `Risch.Analytic.Cross` built):
   `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 10 timeout 1200 lake env lean -DautoImplicit=false ~/scratch/review-adr66-a6d1a/lean/Equiv.lean`.
   - Result: exit 0; no error and no `sorry`; two deprecation warnings (`if_pos`, `if_neg`); `4.23 s 4339288 KB`.
   - Output:
     ```
     'Risch.Analytic.A6dReview.U1_true' depends on axioms: [propext, Classical.choice, Quot.sound]
     'Risch.Analytic.A6dReview.X2_true' depends on axioms: [propext, Classical.choice, Quot.sound]
     'Risch.Analytic.A6dReview.K1_true' depends on axioms: [propext, Classical.choice, Quot.sound]
     'Risch.Analytic.A6dReview.S1_true' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```
   - Two earlier compiles of the same file failed on my own proofs (missing `open`s, `simp` steps) before the fix;
     the draft itself compiled each time.
3. The definition mutants (§5.3), from `~/scratch/review-adr66-a6d1a/mut`:
   `nice -n 19 python3 ~/scratch/review-adr66-a6d1a/wt/scripts/mutate_common.py mutants-defs.json --root ~/scratch/wt-a6c-build --strict-listings`.
   - The harness is from `origin/main` (`2f664d51`). The memory cap is the harness's own (16,384 MB per compile).
   - No gate lock (rule 12: mutation runs never take it).

## Resolutions (main session, 2026-12-13)

The lead signed off A6d-1a conditional on the fixes below (ADR 0066 §18, brief verbatim there), with `tauq` and
`certRHS` signed off. Details in ADR 0066 §18.1.

| id | resolution |
|---|---|
| M-1 | U1, X2, K1, S1 dropped from the spec and listed in ADR 0066 §18.1 as true statements (this review's proofs). Refutations in Lean on the path test's data: `P2_false`, `P3_false`, `D1_false`, `R1_false` (`Test/Kernel/Adr66Trig.lean`). The spec re-run at the build on `Risch/Analytic/TrigCross.lean` with `Test/Kernel/Adr66Trig.lean` and `Test/Adr66Statements.lean` as tests (ADR 0066 §18.3). |
| M-2 | `trig_cross_of_hyps` (A6d-C), from `KHypsK` on `J` alone; `path_trig_unconditional` exports the excluded set's discreteness and `F = G_ℝ` off it. Both pinned in the statement check / path check. |
| L-1 | Docstrings say the run's data are unused in the three trig headlines; the failure-site row cites `trig_family_exists`, `trig_cross_of_hyps`, `ctlT_ok`. |
| L-2 | `hcond` not derived: no lemma relates `toTrig`'s output conditions to `e`'s or to `KHypsK`; recorded as a hypothesis in its own right (ADR 0066 §18.1). |
| L-3 | `corpus/TRIG26_RESULTS.md` cited (26 of 26 `n = 0`); the coverage sentence read as expected, with that evidence. |
| L-4 | `trig_real` (A6d-P′): `e` real at non-chart points under A6d-P's hypotheses. |
| L-5 | DT1–DT3, DC1–DC3 added to the build spec; the statement check pins both bodies with a perturbation of each. |
| N-1 | Hypotheses kept; docstrings say they are not needed, citing `K1_true`, `S1_true`. |
| N-2 | Not done (optional). |
