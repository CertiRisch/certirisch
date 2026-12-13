# Independent review: ADR 0066 §12, stage A6c Lean draft v1 (branch `a6cd-scope`, `8f36144d`)

**Reviewer:** an independent review session (rule 10), 2026-12-13. I did not write the draft.
**Read:** ADR 0066 §0–§12 (§4–§5 skimmed, they are A6d/A6r); ADR 0050's definitions D-V, D-θ, D-G and
A6b-E as they are in `Risch/Analytic/RealForm.lean` (`RealRep` :62, `ContArg` :68, `realForm` :78,
`realRep_exists` :519, `contArg_exists` :554, `realForm_reps_exist` :583); `Expr.Cond.RealHoldsAt`
(`Risch/Interval/Eval.lean:72`); the draft `notes/research/analytic-model/adr66/DraftA6c.lean` (all
1,108 lines) and `TestsA6c.lean` (all 690 lines). ADR 0026 and ADR 0049 were consulted only where §12
cites them (the conditions and `run_coherent`/`rootArg_coherent`), not re-read in full.

## Commands run

1. `cmp` of the committed copies against `~/scratch/a6cd-scope/a6c/`: `DraftA6c.lean` and `mutants-a6c.json`
   identical; the committed `TestsA6c.lean` is identical to `TestsA6c.v1.lean` there (the scratch
   `TestsA6c.lean` has since moved on; I reviewed v1, the committed copy).
2. Recompile of draft + tests (concatenated, `~/scratch/review-adr66-a6c/run/AllA6c.lean`), from
   `~/scratch/a6cd-scope/wt-chk` (`3526242d`):
   `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 timeout 1800 nice -n 10 lake env lean -DautoImplicit=false …/AllA6c.lean`
   → exit 0, no error or warning, `11.55 s 4810864 KB`, 22 `#print axioms` lines all
   `[propext, Classical.choice, Quot.sound]`; `grep -c sorry` → 0. Matches §12.
3. Experiment for G-1 (a scratch copy only, `run/ExpV.lean`): the draft with `hV` weakened from
   `RealRep J …` to `RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V` in the four S/R statements, `RealRep.restrict hV`
   replaced by `hV` (2 places) and `rep_agree subset_rfl … hV, hpd] … h1 h2.1` by
   `rep_agree Set.sdiff_subset … hV, hpd] … h1 h2` (1 place). Same command → exit 0, no output (the
   draft alone has no `#print`). The tests were not adapted.

No repository file was changed except this note.

## Findings

Severity scale (as briefed): **error** (a statement is false or says something other than claimed),
**gap** (true, but missing something a reader or the checklist needs), **unclear**, **minor**.
**No errors found.**

### G-1 (gap) — `hV : RealRep J …` on all of `J` is a hidden hypothesis that carries K1's content

- In all four S/R statements, `v`'s representative is required on **all of `J`**, `Z` included. `RealRep`
  (D-V) asks, at each `t ∈ J`, for a function **analytic at `t`** whose germ is `φ t c.v`. So at each
  `z ∈ J ∩ Z` the hypothesis already asserts that `v` is analytic at `z`. That is A6c-K1's conclusion
  (§3.1 (K1)), and the reason A6c needs `cross_v_nonneg` at all.
- No lemma supplies the hypothesis when `Z ∩ J ≠ ∅`. A6b's `realForm_reps_exist` (`RealForm.lean:583`) gets
  `v`'s analyticity from `hfree` (branches at **every** point of `J`) via `v_mem_AnG`, i.e. only when there
  are no excluded points. The path tests supply `V = s²/2` by hand.
- The statements are still true, and the hypothesis is satisfiable in fact (by K1 and `realRep_exists`), so
  this is not an error. But a reader of the headline sees "representatives of `v` on `J`" and cannot
  tell that one hypothesis presupposes part of the theorem.
- **Fix (cheap, checked):** ask for `hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V`. Every conclusion
  evaluates `realForm` only on `J \ Z`, and `cross_real` only needs `V = Av` on a punctured neighbourhood.
  The change is three edits in the draft. The draft compiles with it (Commands run, item 3). The tests'
  calls need `RealRep.restrict` or the analogous change. Then K1 is used for its own content, not assumed.

### G-2 (gap) — the headline's hypotheses are not shown satisfiable for a general answer with excluded points in `J`

- A6c-R∃ is `∀ θ (ContArg on J \ Z) → ∃ θ' …`, not §3.4's "same hypotheses, without `θ`". It is stronger than
  §3.4 in one way (`θ'` is `θ` shifted by locally constant `2π·n`, which is good: the freedom is stated,
  rule 9c). In another way it is weaker: it needs a continuous argument on `J \ Z`, which is open but not
  convex. A6b's `contArg_exists` needs `Convex ℝ J`, and §12.6 Q4 defers the per-component lemma.
- Also, no stated lemma says that the excluded set `Z₀ := {s ∈ J | no LogBranches/RootBranches}` meets
  `hZd`, or that representatives on `J \ Z₀` are nonzero. §12.2 item 1 says `run_branches_codiscrete` and
  `RealRep.ne_zero` give these. The link is prose, and it involves a `codiscreteWithin` → `hZd` conversion.
- Together with G-1: for any answer whose `J` contains an excluded point, the headline is conditional on
  inputs that no library lemma provides. Checklist 10 is met only in the letter: the path tests, on
  hand-built certificates over `x`'s tower, plus A6b-NV with `Z = ∅`. §12.4 item 5 also says the corpus's own
  `integrateExpr` answers are expected to have `Z ∩ J = ∅` (numeric, unverified). So today the crossing
  content of R∃ is realized only on constructed certificates.
- **Suggested fix (I recommend this, against Q4's recommendation):** an existence lemma A6c-E and an
  unconditional corollary of R∃. Given `hcond`, an open preconnected `J` and the run's maps (as
  `run_family`), it would state that `Z₀` satisfies `hZd`, and that `V` on `J \ Z₀`, `U` and `S` on
  `J \ Z₀` (nonzero), `θ` and `F` exist with the R∃ conclusion. The cost:
  - contArg per component: 60–120 lines (§12.6);
  - the `Z₀` lemmas: roughly 30–60.

  That corollary is the sentence a reader expects from "a continuous antiderivative on the whole interval". If
  the lead keeps Q4 as recommended, §12 should say plainly that the headline is conditional on
  `θ` on `J \ Z` (and, without G-1's fix, on `V` on `J`), with no general existence result.

### G-3 (gap) — the G3 mutant's justification: the Cantor argument holds, but "a countable `Z` gives no counterexample" is false, and the prose "any discrete set" is too weak

- **The Cantor counterexample is correct.** Take `J = ℝ`, `Z` the Cantor set, `R` the Cantor function,
  `f = 0`, `Λ = ⊥`.
  - `R` is locally constant off `Z`, so `HasDerivAt R 0` on `J \ Z`.
  - `R` is continuous, so both one-sided limits at each `z ∈ Z` are `R z`, and the jump is `0 ∈ ⊥`.
  - `f` is continuous.
  - The conclusion forces `F` constant and `R` constant on `J \ Z`, but `R = 0` on `(−∞, 0)` and `1` on `(1, ∞)`.
- **But a countable `Z` does give one, once `Λ` is dense.** Take `Z = {0} ∪ {1/n : n ≥ 1}`, `Λ = ℚ` (the
  range of `Rat.cast`), `f = 0`, and rationals `λₙ > 0`, say `λₙ ≤ 10⁻ⁿ`, with `Σ λₙ` irrational (for example
  the decimal digits of `√2`). Let `R(t) = −Σ_{n : 1/n < t} λₙ`.
  - `R` is locally constant off `Z`.
  - At `1/n` it jumps by a rational.
  - At `0` both one-sided limits are `0` (tails of a convergent series).
  - Every hypothesis except `hZd` holds, but `(F − R)(2) − (F − R)(−1) = Σ λₙ ∉ ℚ`.
- `Λ` is not dense when `Λ = ⊥` or discrete. There the claim is plausible: jumps near an accumulation
  point must be `0`. But the instance's `Λ = (lamHom c).range` **can** be dense. For example
  `R = (z² + 1)(z² + 2)` gives `Im α ∈ {±1, ±√2}`, so `Λ = 2π(ℤ + √2ℤ)`. And `cross_global` takes any
  `AddSubgroup`.
- The same example, with `λₙ` decaying fast enough that `R` has derivative `0` at `0`, shows why the
  hypothesis must be the draft's "**every** point of `J`, including points of `Z`, has a punctured
  neighbourhood free of `Z`". That is, `Z ∩ J` must be closed and discrete in `J` (locally finite in `J`),
  not merely discrete. The set `{1/n}` with `0 ∈ J \ Z` is discrete and fails the conclusion. The Lean
  hypothesis `hZd` is right. The prose in §12.1 ("any `Z` discrete in `J`"), §12.2 item 1 and §12.6 Q1 should
  say "closed and discrete in `J`", or "locally finite in `J`".
- **Fix:**
  - correct the sentence in §12.4's mutation notes;
  - catch G3 by meaning with the countable counterexample, which is elementary: a step function, a
    geometric tail bound, `irrational_sqrt_two`, or any rational series with an irrational sum;
  - or keep the Cantor argument, marked as argued and unchecked.

  Either way, Q1's wording should change.

### G-4 (gap) — the root-slot crossing is tested only on a degenerate slot; multiplicity and even order untested

- `path_cross_pair`'s root sum `Σ_{α² = −1} α·log x` contributes `(Σα)/x = 0` to the integrand. That is
  right for its purpose: it separates the ∀ and ∃ forms, mutant S2. But it never exercises a root slot
  whose own analytic part is nonzero across the point. The `Im L` continuity and the cancellation of
  `Re α·m·log|t − t₀|` against other terms in `cross_real` run on root data only in the abstract.
- **Candidate (to be kernel-checked; I did not check it):**
  `Σ_{α² + 1 = 0} α·log(x² + α·x)`, i.e. `S_α = x(x + α)`. Its contribution is `Σ α/x + Σ α/(x + α) = 0 + 2/(x² + 1)`,
  so the certificate `v = 0` + this root sum would be an honest antiderivative of `2/(x² + 1)`. Every `S_α`
  has a real zero at `0`, where the integrand is analytic. This is exactly the "gcd(A, B) has a real zero"
  case §1 item 5 describes. Whether `checkTowerIntegral` accepts an `S` with this `z`-dependence is to be
  confirmed. If it does, it is the natural nondegenerate crossing test, and it leads into A6d.
- **Multiplicity is protected by no mutant by meaning.** Making the lattice coarser leaves the ∀ statement true,
  so such a mutant survives. The planned repeated-root-sum control (§12.4 item 2) should show a
  realized jump of `2·2π` (doubling), not only that the statement holds. The even-order case (`m = 2`) is
  likewise untested. A one-line `cross_real` instance with `U = z²` would do.

### U-1 (unclear) — `removable_not_cont` is not a counterexample to the converse of A6c-C, and "said exactly" overclaims

- **Direction.** A6c-C (`integrand_continuousOn`) is stated the right way round: conditions on an open
  `J` ⇒ the Lean integrand is continuous on `J` (indeed locally the real part of an analytic function). That
  is the direction the proof uses (`cross_global`'s `hf`) and the direction readers will assume. It is right.
- **`cont_not_cond`** (`exp(log x)` at `−1`) is a genuine counterexample to the converse: the Lean reading
  is continuous there and the condition fails. Adequate.
- **`removable_not_cont`** (`x·x⁻¹` at `0`) shows that the condition fails **and** the Lean reading is
  **not** continuous. So it does not witness "continuous but conditions fail". Its docstring and §12.3
  label it "the converse of A6c-C fails, removable kind", which is wrong. What it shows is that the
  brief's "continuous", read as "the mathematical function extends continuously", is not covered by A6c,
  even after continuity of the Lean function is set aside. Suggested relabel: "removable singularities: neither
  the conditions nor Lean's reading are continuous, though the function extends".
- **"Said exactly."** §11.1 and §12.3 promise to say "exactly where they're stronger". What §12.3 gives is
  the definition (`RealHoldsAt`, `Eval.lean:72`, has only two non-trivial clauses: `nonzero a` and
  `logArg a`, while `expArg` is `True`) plus two examples. That meets decision 5's "proved implication, or …".
  Say so, and replace "and the rest of ADR 0026's conditions" (§11.1 item 5) with the two clauses, since
  there is no rest.
- A stronger control would also be cheap: `exp(log x)` on `(−2, −1)`. There the Lean integrand is `−t`, with
  an antiderivative, while the conditions fail on the whole interval. It shows that the restriction loses
  whole intervals, not just points.

### U-2 (unclear) — §3.3's "this is exact: every such `k` is reached" has no Lean statement

The ∀ form proves that the jumps lie **in** the lattice. Tightness (every lattice element is a jump for some
choice of `θ`) is claimed in prose (§3.3) and is not stated. It matters because no mutant can catch a too
coarse lattice: see G-4. Either state it (a short consequence of shifting `θ` by `2π·k` on one side of a
point), or drop "exact" from §3.3.

### M-1 (minor) — `path_cross_pair`'s ∃ conjunct drops the `ContArg` property of `θ'`

The second conjunct is `∃ θ' F, … F t = realForm … θ' t` with no continuity or argument property. With
`Im α = ±1` an arbitrary `θ'` can absorb any discrepancy, so the conjunct is nearly trivial as written. The
library theorem carries the property (the proof discards it with `-`). Keep it in the test.

### M-2 (minor) — two §3.4 items silently dropped

A6c-DI (the definite-integral corollary) and the "proposed" uniqueness conjunct (`F` unique up to a
constant) are not in the draft, and §12.2 does not list them. §12.4 item 1 mentions uniqueness as true
"by `is_const_of_deriv_eq_zero`" without stating it. List both as dropped or deferred, or add them. The
uniqueness conjunct costs a few lines.

### M-3 (minor) — failure-site row 1 cites the lemma that assumes the property

Row "the integrand is not analytic at an excluded point" is excluded in the instance by `hcond` through
`integrand_real` (used in `realForm_cross_struct` and A6c-C). `cross_local` assumes analyticity, and
`crossK_needs_analytic` only shows that the assumption is needed. Cite `integrand_continuousOn` or
`integrand_real`'s use.

### M-4 (minor) — "`v` is analytic at `t₀`" (§1 item 2, §3.1) versus `0 ≤ meromorphicOrderAt V x`

The Lean conclusion is a removable singularity: `V` agrees near `x`, punctured, with an analytic function.
`V x` itself may be junk. The docstring ("has an analytic extension") is right. Align §1 and §3.1.

### M-5 (minor) — the ∀ form does not say where the jumps are

The ∀ conclusion relates any two points of `J \ Z` by a lattice element, but does not state that
`F − G_ℝ` is locally constant on `J \ Z`. That follows from A6b-S, and the proof has it (`hFR` in S∃). One
more conjunct, or A6c-DI, would let a reader see that jumps occur only at points of `Z`.

## On the five questions of the brief

1. **Headlines.**
   - The quantifier structure is right and the freedom is stated (rule 9c): maps, `Z`, `V`, `U`, `S`, `θ`
     are `∀`; `θ'` is `∃`, and is `θ` shifted by locally constant integers; `F` is `∃`.
   - `hr` is genuinely the run's answer, though unused in the proof, as with A6b-R.
   - The vacuous cases are harmless: `J = ∅`; `Z = ∅` (then R∃ is A6b-S plus FTC); `J \ Z = ∅` is impossible
     for nonempty `J`, by `hZd`.
   - No quantifier weakens the conclusion. The hidden hypothesis and the existence gap are G-1 and G-2.
   - Preconnectedness: I checked §12.2 item 4's claim that it is not needed for truth. It is right,
     because `F` can be shifted per component so that the cross-component differences are `0`. Dropping
     §3.5's control was correct.
2. **A6c-K / K′.** Both are correctly stated.
   - The jump `Lp − Lm = −2π·Σ kᵢ·Im cᵢ` comes out of `cross_real`'s side integers (`kp − km`).
   - The `mπ` terms cancel by K2's imaginary part, and the `log|t − t₀|` terms by its real part.
   - Slots with `Im cᵢ = 0` need no argument, and their `θ` is multiplied by `0`.
   - **Repeated root sums:** `coef = (count rs)·α` per distinct `(rs, α)`, and `jump_slots` turns
     `Σ_slots k·Im coef` into the list formula `Σ_{rs ∈ c.roots} Σ_α k rs α·Im α`. So multiplicities are
     carried, keyed by value as D-G's `θ` is. This is correct; untested by meaning (G-4).
   - **Even-order zeros:** `side_factor_left` gives the phase `mπ`, which is `≡ 0` for even `m`. This is correct;
     untested (G-4).
3. **A6c-G.**
   - The argument is correct, and it is correct for **any** subgroup `Λ`, dense ones included. The reason:
     "locally constant" is used through `IsLocallyConstant.iff_eventually_eq`, which is equality of
     values in `ℝ ⧸ Λ`, so it needs nothing of the quotient topology. The class at `z ∈ Z` is taken
     through the right limit, and the left side agrees because `Lp − Lm ∈ Λ`.
   - `Z` "as any discrete subset" is right **as formalized** (`hZd`: closed and discrete in `J`), and
     wrong as worded in the prose (G-3).
   - Allowing `Z` larger than the excluded set is harmless. `hU0`/`hS0` stop `Z` from being smaller than
     the zeros of the representatives on `J`.
4. **A6c-C.** The direction is right (U-1). `cont_not_cond` is adequate. `removable_not_cont` is
   mislabelled (U-1). A whole-interval control would strengthen it.
5. **Failure sites, mutants, path tests.**
   - The 17 rows cover the sites, with M-3's mis-citation. A row is missing: "the hypotheses cannot be met
     for a general answer with `Z ∩ J ≠ ∅`" (G-2), which the "no realization exists" row covers only on
     controls.
   - The mutants test the right things for K, K′, G and S. The missing protections are the lattice's
     tightness and multiplicities (G-4, U-2).
   - G3's Cantor argument is correct, but the countable remark is wrong, and a countable machine-checkable
     counterexample exists (G-3).
   - The path tests are honest (kernel-checked runs, no stand-ins), but the root-slot crossing is degenerate
     (G-4), and one conjunct is weakened (M-1).

## Verdict

**Sound; not yet ready for sign-off as drafted. No errors.** Every statement I checked is true as stated,
and the draft compiles cleanly (re-run here).

- **Before sign-off:**
  - G-1: weaken `hV` to `J \ Z`. Checked to compile; tests to adapt.
  - G-3: correct the countable claim and the "discrete" wording; preferably catch G3 by meaning.
  - U-1: relabel `removable_not_cont`.
  - Either fix or explicitly accept G-2. **This is the lead's decision** (Q4): an existence lemma and an
    unconditional corollary, about 90–180 lines, or a plain statement that the headline is conditional.
- **At the build:** G-4 (the nondegenerate root-slot test if the checker accepts it, a repeated-root-sum
  doubling test, an even-order case), U-2, M-1 – M-5.

## Resolutions (the main session, 2026-12-13; draft v2, ADR 0066 §13)

The lead's brief is quoted in ADR 0066 §13. Each finding:

| finding | resolution |
|---|---|
| G-1 | Done as the reviewer proposed: `hV` on `J \ Z` in the four S/R statements; the tests pass `RealRep.restrict hV`. |
| G-2 | Done (the lead reversed decision 4). New: `exclSet` (D-Z), `exclSet_discrete`, `contArg_exists_open` (per connected component), `cross_reps_exist`, `run_maps_exist`, `realForm_cross_unconditional` (A6c-U, for the run's own answers). |
| G-3 | The countable remark is corrected (dense `Λ`, `{0} ∪ {1/n}`), and the prose says "closed and discrete in `J`". G3 stays caught by proof shape, its meaning argued. |
| U-1 | `removable_not_cont` is relabelled; "the definition plus examples", with the two non-trivial clauses; new `cont_not_cond_interval`. |
| U-2 | "Exact" is dropped from §3.3, not stated in Lean. The consequence for multiplicity mutants is recorded in §13.1. |
| G-4 | `path_cross_quad` (kernel run on `2/(x² + 1)`); `path_cross_pair2` (doubling, realized `4π`); `even_order_no_jump`. |
| M-1 | `ContArg θ'` is kept in the ∃ conjuncts of `path_cross_pair` and `path_cross_pair2`. |
| M-2 | Restored: `antideriv_unique`, `cross_integral`. |
| M-3 | Row 1 now cites `integrand_continuousOn` and `realForm_cross_struct`. |
| M-4 | The prose says "has an analytic extension (`0 ≤ ord v`)". |
| M-5 | The ∀ forms gain the local-constancy conjunct on `J \ Z`. |

Checks of v2:
- compile: exit 0, no error or warning, 33 axiom lines all standard;
- failure sites: 23 of 23 rows pass;
- mutation: 11 of 11 caught (proofs on).

The reviewer re-checks next.
