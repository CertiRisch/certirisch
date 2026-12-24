# ADR 0074: proved displays (the display checker for trig and algebraic answers)

**Status:** draft v0 (2026-12-19), for the lead's sign-off; the analytic-model session reviews the reading theorem's
statement before sign-off (through the lead). Approved in principle: the trig part and the algebraic part (the lead,
2026-12-19). One ADR, built and gated in two parts: trig first, then algebraic.
**Branch:** `adr74-display` (draft v0, `~/scratch/wt-adr74`); the library core on `adr74-display-core`
(`~/scratch/wt-display`). **Owner:** the library core (`Risch/Display`) is the analytic-model session's; the tool
wiring and the status lines stay with the main session (the lead, 2026-12-20, §10).

## 1. The problem and the decisions

A printed answer often says "An antiderivative is proved to exist …; this formula is checked numerically": the library
proves an antiderivative exists (the routed readings, A6d-C for trig), but the formula shown is a display rewrite that
only a numerical self-check covers. For textbook answers (`∫ tan x dx = −log|cos x|`, Chebyshev's integral) that undersells
them. F1 (ADR 0072) gives a reading of every printed form, `DForm.AntiderivOn env d f I`, but nothing yet proves it for a
printed form.

**Decided (the lead, 2026-12-19):**
1. A display checker proves the displayed form itself on intervals, for trig answers (approved in principle) and for
   algebraic answers with logs of `A(x) + B(x)·y`, `yⁿ = p(x)` (approved in principle).
2. `defCond` covers every denominator the exact encoding introduces, not only the display's own; with a forged case in
   which only the encoding's denominator vanishes.
3. The main session builds it in `Risch/Display` (or `Risch/Printed` if the analytic session agrees); the analytic
   session reviews the reading theorem's statement before sign-off, via the lead.
4. `--proved` is the flag (with `:proved` in the REPL) that shows the proved form where the display is not covered.
5. Odd roots: the input `x^(1/3)` means the root for `x > 0` (the `rpow` reading, F1-E2), so the algebraic status says
   "where p(x) > 0" explicitly; a real odd-root constructor is a later item (after this ADR).
6. The exact fallback sentences come with this draft (§5).

## 2. Baseline (2026-12-19; untrusted measurements, `~/scratch/trigdisp/`, `~/scratch/c7a/`)

**Trig** (the textbook benchmark's T-t and T-m rows, 19): 6 printed and proved on the whole line (`trig_floor_checked`),
1 proved in compact form (display rewritten, checked), **10 with "an antiderivative is proved to exist on each interval;
this formula is checked numerically"** (`tan`, `sec²`, `1/sin`, `1/(1 + sin)`, `cot`, `csc²`, `sec`, `tan²`, `1/(1 + cos)`,
`sin/(1 + cos)`), 2 refused (`x·sin x`, `eˣ·sin x`: mixed, outside U4). The Rubi trig corpora: `trig26` (26) all "proved
to exist, not printed" (no display to check yet); `route_trig` (107) 99 refused (radicals of trig functions), 8
`notElementary`.

**Radicals** (the corpus entries with one polynomial radicand, 2,299): 1,181 `integral` answers, **all 1,181** "proved
to exist near each point; this formula is checked numerically". By display shape: rational in `x, y` 309; logs 714;
arctangents 35; logs and arctangents 28; with `arcsin` 95. A sympy prototype of the exact check §3 runs (the displayed
formula differentiated, compared with the integrand in `ℚ(x)[y]/(yⁿ − p)`) passes **1,141 of 1,181**: every rational,
arctangent and log-and-arctangent display, 712 of 714 log displays (2 timed out), and 57 of 95 `arcsin` displays. The 38
`arcsin` failures need an algebraic constant (e.g. `(√2/4)·arcsin((x − 3)/(x + 1))` for `√(x − 1)/(x + 1)²`, whose
derivative brings `√2`): constants in `ℚ(√d)`, a later extension. The count that matters is measured through the Lean
checker at the build (checklist item 9).

## 3. The design

**The checker, shared by both parts.**
1. `derivD : DExpr → DExpr`, the symbolic derivative (sum, product, quotient, chain rule; `log a ↦ a′/a`,
   `abs a ↦ (a/|a|)·a′`, `arctan a ↦ a′/(1 + a²)`, `arcsin a ↦ a′/√(1 − a²)`, `rpow a q ↦ q·a^(q−1)·a′`, the trig and
   hyperbolic rules, `floor a ↦ 0`).
2. `defCond : DExpr → List Cond`: where the display and every denominator the encoding introduces is defined (`≠ 0`; `> 0`
   for `log` and `rpow` arguments, as `DefinedAt`; `floor` only off its jumps).
3. An exact encoding `enc`, partial (none outside its language). `checkDisplay d f := enc (derivD d.main) = enc f`, for
   `d.sums = []`. The display is the witness (rule 9c); an inverse the encoding needs comes as a witness, checked by
   multiplying.
4. **The reading theorem:** `checkDisplay d f = true → ∀ I` open and convex on which every `defCond` holds
   `→ DForm.AntiderivOn env d f I`. Proof: `HasDerivAt` constructor by constructor (`derivD`'s rules), and the encoding's
   soundness (`val` of an encoded value equals the real value where `defCond` holds).

**Part 1, trig.** `enc` into `ℚ(i)(E)`, `E = e^{iqx}` (the encoding U4's input already uses: `sin a = (E − E⁻¹)/(2i)`,
`cos a = (E + E⁻¹)/2`). `defCond` adds `cos(qx) ≠ 0` for `tan`, `sec`; `sin(qx) ≠ 0` for `cot`, `csc`; the denominators of
the `ℚ(i)(E)` normal form (decision 2: a forged display whose only vanishing denominator is the encoding's must be
refused). Floor terms: between their jumps only; whole-line answers keep `trig_floor_checked`.

**Part 2, algebraic.** `enc` into `ℚ(x)[y]/(yⁿ − p)` with `y′ = p′·y/(n·p)`, `y` the display's radical `p^(1/n)` read as
`rpow` (so `defCond` has `p > 0`); an inverse of a log argument modulo `yⁿ − p` is a witness (multiply and compare; no gcd
in the trusted part). `arcsin u` with `1 − u² = r²·p` (`r ∈ ℚ(x)`) carries the witness `r` (checked by squaring).

## 4. Statements (draft; Lean texts in `~/scratch/adr74/draft/` before sign-off)

- **D-S1 `derivD_hasDerivAt`:** where `DefinedAt` holds for `a` and every `defCond a`, `HasDerivAt (val · a) (val (derivD a))`.
- **D-S2 `enc_sound`** (each part): if `enc a = some v` and every `defCond a` holds at `t`, then `val t a = ⟦v⟧(t)` (the
  real value of the encoded element at `t`).
- **D-S3 `checkDisplay_antiderivOn`** (the reading): `checkDisplay d f = true` and every `defCond d.main` on an open convex
  `I` give `DForm.AntiderivOn env d f I`.
- **D-S4 (non-vacuity):** for each accepted display in the tests, an interval on which every `defCond` holds exists
  (machine-checked on `tan`, Chebyshev's integral).

## 5. Status lines (exact sentences)

- **Display covered** (trig): "Proved in Lean on each interval where cos(x) ≠ 0 (--details for the theorem)." (the
  conditions are `defCond`'s, in the tool's notation).
- **Display covered** (algebraic): "Proved in Lean on each interval where x⁴ + 10x² − 96x − 71 > 0 (--details for the
  theorem)."
- **Fallback, trig** (the display not covered): "An antiderivative is proved in Lean to exist on each interval; the
  formula shown is checked numerically (--proved shows the proved form)."
- **Fallback, algebraic:** the routed line as today: "An antiderivative is proved in Lean to exist near each point where
  the integrand is defined (--details for the theorem); this formula is checked numerically."
- `--proved` (and `:proved`) prints the certified form the theorem covers, in place of the display.

## 6. Pre-sign-off checklist (plan; run on the Lean draft)

Rule 9c table (the display and the inverse/root witnesses are witnesses; the integrand is problem data). Degenerate
rows: `f = 0`, a constant display, the zero multiplier at every coefficient of `derivD`'s rules, `p` constant, `n = 1`.
Forgeries, each refused: a wrong constant, a missing `abs`, a log of a negative argument on the claimed interval, a moved
floor, a dropped `defCond`, only the encoding's denominator vanishing (decision 2), a forged inverse witness, `p ≤ 0` on
the claimed interval, the wrong sign of `y`. Honest controls: `tan`, `sec`, Chebyshev's integral, `√(1 − x²)`'s answer.
Mutation table from the shared harness (item 8); failure-site table (item 7); corpus reach through the Lean checker
(item 9); non-vacuity (item 10).

## 7. The family theorem of the parametric-headline plan (part (2))

In the same module: `∀ n : ℕ, DForm.AntiderivOn env (xnExpForm n) (fun t => t ^ n * Real.exp t) Set.univ`, `xnExpForm n`
= `exp(x)·Σₖ (−1)^(n−k)·(n!/k!)·xᵏ`, by induction on `n`; and its reading on `(0, ∞)` for the tool's `exp(n·log x)`
(the two agree there). The tool prints "For n = 0, 1, 2, …: ∫ x^n·exp(x) dx = n!·exp(x)·Σ_{k=0}^{n} (−1)^(n−k)·x^k/k!
(proved in Lean)" beside the qualified headline.

## 8. Size and stop

Part 1 (trig): 1,200–1,800 lines; part 2 (algebraic): 600–1,000; the family theorem: 150–300. Stop at 3,200 for parts 1
and 2 together.

## 9. Questions for the lead

1. `Risch/Display` or `Risch/Printed` (the analytic session's preference)?
2. The trig fallback sentence (§5): fine as drafted?
3. The 38 `arcsin` answers that need `√d` constants: a part 3 (constants `ℚ(√d)`), or leave them on the fallback line?

## 10. The library core: plan approved (the lead, 2026-12-20), verbatim

```
ADR 0074 plan approved: the library core (Risch/Display) is yours,
tool wiring and status lines stay with main; parts 1 (trig) and 2
(Chebyshev-style radical logs) as planned; stop at 2,600. Send the
frozen draft with items 7/8; I'll pass the reading theorem to main for
review. Note for the draft: D-S3 is about fD; until main proves fD
matches the "Read as" tree (the lowering link, as for T0), the status
wording must claim only what's proved, backed by a round-trip test.
Keep the forged "only the encoding's denominator vanishes" test.
```

## 11. Frozen draft v1 (2026-12-20), for sign-off

**Files** (branch `adr74-display-core`; statements `sorry`, which this sign-off precedes):
- `Risch/Display/Core.lean` (198 lines): part 1 and the shared definitions;
- `Risch/Display/Radical.lean` (134 lines): part 2;
- `Test/Adr74Display.lean` (90 lines, 3 s).

**Definitions (for sign-off).**
- **D-1 `derivD : DExpr → DExpr`:** total, with the chain rule throughout. `(c·a)′ = c·a′` for a rational `c`, so no
  `0·x` is left, which the trig encoding could not read. `log |a| ↦ a′/a`, so no `abs` is left. `zpow a 0 ↦ 0`, with no
  `a⁻¹`. `floor`, constants, `π`, parameters and `algRoot` go to `0`. The trig, hyperbolic, `arctan`, `arcsin` and
  `rpow` rules use F1's readings (`tan = sin/cos`, `sec = cos⁻¹`, `coth = tanh⁻¹`, …).
- **D-2 `Cond`, `Cond.Holds`, `defCond`:** the conditions at a point, collected from every subterm:
  - divisors and negative powers' bases are nonzero;
  - `log` and `rpow` bases are positive;
  - `abs` arguments are nonzero (`|·|` is not differentiable at `0`);
  - `tan`, `sec` avoid the zeros of `cos`; `cot`, `csc` avoid those of `sin`; `coth`, `csch` avoid `0`;
  - `arcsin` arguments lie in `(−1, 1)`;
  - `floor` arguments avoid the integers;
  - an `algRoot`'s root exists;
  - `denNe0 c`: an element of `ℚ(x)` that part 2's witnesses introduce has a nonzero reduced denominator.

  They imply F1's `DefinedAt`, and they are stricter: `abs`, `floor`.
- **D-3 `linX`, `trigMults`, `okMult`, `sinE`, `cosE`, `encT`:** the trig encoding into `ℚ(i)(E)`, `E = e^{iqx}`.
  `sinE` and `cosE` are computable copies of ADR 0075's `sinV` and `cosV`, equal by `rfl` (`sinE_eq`, `cosE_eq`), so
  T0's lemmas apply. A trig function of `r·x` is encoded when `r ≠ 0` and `r/q ∈ ℤ`. `encT` gives `none` for `x`
  outside a trig function, and for `π`, `exp`, `log`, `abs`, `rpow` and parameters.
- **D-5T `checkT d fD`:** no root sums, `q` = `chooseQ` (ADR 0022 T2-gcd) of the multiples of `derivD d.main` and
  `fD`, and `encT q (derivD d.main) = encT q fD`.
- **D-4 `RElt`, `RElt.add`/`neg`/`mul`/`pow`/`eqR`/`yFree`, `encQ`, `radOf`, `encR`, `witConds`:** part 2's encoding.
  - `ℚ(x)[y]/(yⁿ − p)` as coefficient lists, multiplied with `yⁿ = p`.
  - `p^(m/n)` is encoded as `p^⌊m/n⌋·y^(m mod n)`.
  - The inverse of a `y`-free element is taken in `ℚ(x)`; the inverse of any other element is a witness from `wit`
    whose product with it is `1` (checked by multiplying; `find?` skips a wrong candidate).
  - `witConds wit` lists the witnesses' denominators as conditions (decision 2).
- **D-5R `checkR d fD wit`:** no root sums, a radical `(p, n)` with `n ≥ 2` and `p ≠ 0` (the first `rpow` with a
  non-integer exponent in the display's derivative or the integrand), and equal encodings.
- **Evaluations, used by D-S2:**
  - `evalE q t c` is the reduced numerator over the reduced denominator at `E = e^{iqt}`, with `i ↦ i` (`σI`);
  - `evalQ c t` is the same over `ℝ`;
  - `evalR n p t v` sums `cᵢ(t)·(p(t)^(1/n))ⁱ`.

**Statements (for sign-off; the lead passes D-S3T and D-S3R to the main session for review).**

```lean
theorem derivD_hasDerivAt (env : ℕ → ℝ) (t : ℝ) (a : DExpr) (h : CondsAt env t (defCond a)) :
    HasDerivAt (fun s => a.val env s) ((derivD a).val env t) t
theorem encT_sound (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) {a : DExpr} {v : LvlK QI 0} (h : encT q a = some v) (t : ℝ)
    (hd : CondsAt env t (defCond a)) : evalE q t v = (a.val env t : ℂ)
theorem checkT_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} (h : checkT d fD = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I
theorem encR_sound (env : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {p : Lvl 0} {wit : List RElt} {a : DExpr} {v : RElt}
    (h : encR n p wit a = some v) (t : ℝ) (hd : CondsAt env t (defCond a)) (hw : CondsAt env t (witConds wit))
    (hp : 0 < evalQ p t) (hpd : Cond.Holds env t (.denNe0 p)) : evalR n p t v = a.val env t
theorem checkR_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {wit : List RElt} (h : checkR d fD wit = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      CondsAt env t (witConds wit)) :
    d.AntiderivOn env (fun t => fD.val env t) I
```

- **The readings (D-S3T, D-S3R) are pointwise.** `AntiderivOn` asks, at each point of `I`, that the display be defined
  and have the integrand as derivative. So the hypotheses are the conditions at each point of `I`; `I` need be neither
  open nor convex, and the constant may differ between components.
- **D-S4 (non-vacuity, at the build):** `tan` on `(−π/2, π/2)`, and Chebyshev's answer on `(5, ∞)`, where `p > 0` and
  `A + B·y > 0`, each satisfy every condition.
- **About `fD`** (the lead's note). D-S3 is about the integrand `fD : DExpr`. Until the main session proves that `fD` is
  the "Read as" tree (the lowering link, as for T0; ADR 0070 §29), the status line claims only what is proved. Proposed
  wording, for the main session to adopt or adjust: "Proved in Lean: this formula is an antiderivative of the integrand
  shown in "Read as" on each interval where cos(x) ≠ 0 (--details for the theorem)." It goes with a round-trip test
  that the integrand the tool checks is the "Read as" tree.

**How the proofs will go** (the build):
- D-S1: by constructor, with Mathlib's derivative of each function, under `defCond`. The `floor` case: locally constant
  off the integers, by continuity.
- D-S2T: by induction. The reduced form of a sum, product or inverse has a denominator dividing the product of the
  children's (as for T0's `nf_sound`), so `defCond` keeps it nonzero at `e^{iqt}`; the leaves are Euler's formulas
  (`sinE`, `cosE`).
- D-S3T: `derivD`'s conditions follow from `defCond`, rule by rule. Then D-S1 gives `F′ = val (derivD d.main)`, and
  D-S2T on both sides equates it with `val fD`.
- D-S2R: the same, with `y(t) = p(t)^(1/n) > 0`, so `y(t)ⁿ = p(t)` and `y(t)^(m) = p(t)^⌊m/n⌋·y(t)^(m mod n)`. A witness
  `v·w = 1` gives value `1` wherever `witConds` holds.

**Rule 9c.** The display `d` and the inverse witnesses `wit` are witnesses; the integrand `fD` is problem data. Every
sub-problem is computed by the check: `q` by `chooseQ`, `(p, n)` by `radOf`, the encodings and the comparison. D-S3
holds for any witness that passes.

**Failure sites (item 7).** Part 1 and the shared rows here; part 2's rows (DC-F5 to DC-F8) are in §12, checked
against `Risch/Display/Radical.lean` (the check reads one draft file).

| # | failure site | excluded by |
|---|---|---|
| DC-F1 | a display whose derivative is not the integrand passes | `checkT_antiderivOn`, `encT_sound`, `checkR_antiderivOn` |
| DC-F2 | the claim reaches a point where the display is not differentiable (`abs` at `0`, a `floor` jump) | `derivD_hasDerivAt` |
| DC-F3 | only the encoding's denominator vanishes where the display is defined (decision 2: `tan x·cos x`) | `encT_sound`, `checkT_antiderivOn` |
| DC-F4 | a missing `abs`: the claim reaches a `log` of a negative argument | `derivD_hasDerivAt` |
| DC-F9 | a root sum (not checked here) | `checkT_antiderivOn`, `checkR_antiderivOn` |
| DC-F10 | a multiple `r` with `r/q ∉ ℤ`, or `r = 0` | `encT_sound` |
| DC-F11 | the checked integrand differs from the one the user typed (the lowering link, the main session's) | `checkT_antiderivOn` (stated about the checked integrand; the status wording above) |
| DC-F12 | no realization: no interval where the conditions hold (non-vacuity, item 10) | `checkT_antiderivOn`, `checkR_antiderivOn` (D-S4 at the build) |

**Checklist.**
- **Item 2, degenerate settings, on every statement:**
  - `f = 0` with a constant display (`chooseQ` gives `none`, the check fails);
  - the multiple `0` (`okMult`);
  - `n = 1` and `p = 0` are refused by `checkR`;
  - `zpow a 0` (D-1's case);
  - a constant integrand.

  The forgeries:
  - a wrong constant, the wrong integrand, a sign: refused;
  - a missing `abs`: passes, with `pos (cos x)` in the conditions;
  - only the encoding's denominator vanishing: passes, with `cosNe0` in the conditions (decision 2);
  - a forged witness, the wrong sign of `y`, no witnesses: refused;
  - a root sum: refused.

  Each is pinned in the tests.
- **Item 3, honest inputs:** `tan`, `cot`, `sec`, `csc`, `tan(2x)` and Chebyshev pass; a wrong witness listed before
  the right one is skipped.
- **Items 5 and 9:**
  - the targets flow through `derivD`, the encodings and the checks;
  - corpus reach (draft v0's baseline: trig 10 textbook rows, radicals 1,141 of 1,181 by the prototype) is measured
    through the Lean checks at the build.
- **Item 10:** D-S4 at the build.
- **Rule 14:** the statement check, in `ci.yml` and `fullsuite.sh`, comes with the build.

**Size:** draft 422 lines so far. The proofs (D-S1 about 350, D-S2T about 350, D-S3T about 150, D-S2R and D-S3R
about 400) bring it to about 1,700–1,900, within the stop at 2,600.

`python3 scripts/check_failure_sites.py notes/decisions/0074-proved-displays.md --section "11. Frozen draft v1"
--draft Risch/Display/Core.lean`: "failure-site check passed (8 rows, draft Risch/Display/Core.lean)", exit 0; and §12's rows: `--section "12. Part 2" --draft
Risch/Display/Radical.lean`: "failure-site check passed (4 rows, draft Risch/Display/Radical.lean)", exit 0.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/adr74/mutants-adr74.json --root . --strict-listings` (`mut-adr74.out`), **exit 0**. These are
definition mutants, caught by `#guard`s. The statements' mutants run with proofs on at the build.

| mutant | result |
|---|---|
| M1 derivD sin | caught |
| M2 derivD tan | caught |
| M3 derivD log|a| | caught |
| M4 derivD rpow | caught |
| M5 derivD c·a | caught |
| M6 derivD product rule | caught |
| M7 defCond abs | caught |
| M8 defCond tan | caught |
| M9 defCond log | caught |
| M10 sinE | caught |
| M11 encT tan = cos/sin | caught |
| M12 linX | caught |
| M13 RElt.mul | caught |
| M14 encR rpow | caught |
| M15 encR inverse | caught |
| M16 witConds empty | caught |
| M17 checkT without the sums test | equivalent: no `#guard` can build a root sum (`RootSum.A : ℚ[X]` is noncomputable); pinned by the tests' theorem and by D-S3T |

BASE is clean (0 errors). Summary: "16 caught, 1 equivalent, 0 unexplained survivors". M12 (`linX` reading `c·a` as
`a`) survived the first run; the test "`−log|cos x|` is not an antiderivative of `tan(2x)`" was added and catches it.

**Frozen:** `Risch/Display/Core.lean` sha256 `312cc7cfff04fc096bf4e8fd0aa176a101e320e4667fb71ad22afbbe652feee3`, `Risch/Display/Radical.lean` sha256 `0026b8ce406020a64f28a5d6f11233b4b62c66734072b9b7adce68457bfe1276` (branch
`adr74-display-core`).

## 12. Part 2 (radicals): failure sites (item 7, continued from §11)

| # | failure site | excluded by |
|---|---|---|
| DC-F5 | a forged inverse witness | `encR_sound` |
| DC-F6 | a witness's denominator vanishes on the claimed interval | `checkR_antiderivOn`, `encR_sound` |
| DC-F7 | `p ≤ 0` on the claimed interval (the radical undefined) | `encR_sound`, `checkR_antiderivOn` |
| DC-F8 | the other branch of `y` (sign) | `encR_sound` |

## 13. Frozen draft v1 signed off (the lead, 2026-12-20), verbatim

```
Signed off: ADR 0074 frozen draft v1 (Core.lean sha256 312cc7cf…eee3,
Radical.lean sha256 0026b8ce…1276): D-1…D-5, D-S1, D-S2T/R, D-S3T/R,
D-S4. Build part 1, then part 2, stop at 2,600. The reading theorems go
to main for review now (via me). Status wording as proposed, provided
main checks on every input that fD (printed) equals the "Read as" tree,
in addition to the round-trip test, until the lowering link is proved.
```

## 14. The reading theorems reviewed by the main session (the lead, 2026-12-20), verbatim

```
Main's review of ADR 0074's reading theorems: they fit. For your build,
note its wiring plan: d is built from the displayed text read back, fD
is the "Read as" tree translated into DExpr (a total translation of the
supported fragment; parameters as .param i matching env), and the
status renders defCond d.main ++ defCond fD (+ witConds) as text. Its
points: checkR's witness conditions are listed in the status ("except
at …"); displays with root sums keep today's wording; floor-term answers
keep the stronger whole-line claim. It will add a run-time check that fD
printed equals the "Read as" tree. No changes to your statements
needed; proceed with the build.
```

## 15. Part 1 build log (2026-12-20; branch `adr74-display-core`)

**Code** (`Risch/Display/Core.lean`, 862 lines, imported from `Risch.lean`). The signed definitions and statements
are unchanged from the frozen v1, with the proofs added. The only change to the file outside the proofs is a set of
Mathlib imports (the derivatives of `abs`, `log`, `rpow`, the trig, hyperbolic and inverse trig functions).
`Risch/Display/Radical.lean` (part 2) is kept unchanged, as signed (sha256 `0026b8ce…1276`), at
`notes/research/adr74/Radical.frozen.lean` until its own build, so that no `sorry` reaches `main`. Part 2's tests are
kept at `notes/research/adr74/radical-tests.part`.
- **D-S1 `derivD_hasDerivAt`:** by induction on the formula, with Mathlib's derivative of each function under
  `defCond`. A few cases needed care:
  - `zpow a 0` (constant);
  - `log |b|`, whose derivative comes from the `abs` case's (`log` of `|b|`);
  - `abs` (through `SignType.sign`);
  - `coth = tanh⁻¹` and `tanh = sinh/cosh`;
  - `floor`: locally constant off the integers, by continuity (`floor_eventually`).
- **D-S2T `encT_sound`:** by induction. The invariant is that the reduced denominator is nonzero at `E = e^{iqt}` and
  `RatFunc.eval` gives the value. Sums and products use `RatFunc.denom_add_dvd` and `denom_mul_dvd` with
  `eval_add`/`eval_mul`. Inverses use `denom_div_dvd`, with a nonzero numerator from `ne0`. The leaves are Euler's
  formulas (`good_sinE`, `good_cosE`, with `E^k = e^{irt}` for `r = k·q`). `linX_sound` is by functional induction.
- **D-S3T `checkT_antiderivOn`:**
  - `defCond a` gives `DefinedAt` (`conds_defined`) and `derivD a`'s conditions (`derivD_conds`, rule by rule);
  - then D-S1 for the display, and D-S2T on both sides of the checked equality, equate the derivative with the
    integrand's value at each point of `I`.

**Tests** (`Test/Adr74Display.lean`, 84 lines):
- frozen v1's part 1 `#guard`s;
- **D-S4:** `tan_conds` (every condition holds on `(−π/2, π/2)`) and `tan_antiderivOn` (`−log|cos x|` is an
  antiderivative of `tan x` there, through D-S3T, with `checkT` closed by `decide +kernel`);
- `#print axioms` for the three statements and `tan_antiderivOn`: `propext`, `Classical.choice`, `Quot.sound` only.

**Statement check (rule 14):** `Test/Adr74Statements.lean` pins D-1, D-2, D-3 and D-5T by `rfl` equations, and copies
D-S1, D-S2T and D-S3T in `∀`-form with `type_of%` and `#same_binders`. `scripts/test_adr74_statements.py`: "Adr74Statements negative control passed (2 positive, 19 negative controls; path-test statement check passed (8 statements and #guards), 2 negative controls)". It is
added to `ci.yml`'s statement step and to `fullsuite.sh` in this merge. This is a new script in the established
pattern; no existing logic changed.

**Mutation (item 8):** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/adr74/mutants-adr74-p1.json --root . --strict-listings` (`mut-adr74-p1.out`), **exit 0**: 11 definition mutants caught by `#guard`s, 1 argued equivalent (M17, as frozen), and 6 of 6 with proofs on (P1–P5 the statements; P6 is frozen v1's M4, `derivD`'s `rpow` rule, which no part 1 `#guard` can reach because `rpow` is outside the trig encoding — Chebyshev's tests, which caught it in v1, move to part 2 — and D-S1's proof needs it)
(part 2's mutants M13 to M16 run at part 2's build).

**Lemma map:** row `RISCH-0074-1`.

**Size:** part 1: library 862 and tests 84. With part 2's frozen 134 lines and its estimated proofs (about 400),
the ADR stands at about 1600 of its stop at 2,600.

## 16. Part 2 build log (2026-12-20; branch `adr74-display-core`)

**Code** (`Risch/Display/Radical.lean`, 698 lines, imported from `Risch.lean`). It is the frozen v1 text (signed
sha256 `0026b8ce…1276`, kept at `notes/research/adr74/Radical.frozen.lean`), with the proofs added. Every frozen line
is still there, in order (checked by script); the header now says "proved", and one `open Polynomial` line opens a
proof section.
- **Generic evaluation** (`GoodG`, over any `K →+* L`): a rational function is *good* at `z` when its reduced
  denominator does not vanish there. Sums, products, negatives, inverses (with a nonzero value), powers and integer
  powers stay good, and `RatFunc.eval` commutes with them (`denom_add_dvd`, `denom_mul_dvd`, `denom_div_dvd`).
- **`encQ_sound`:** by induction, as `encT_sound`.
- **The quotient at a point:** `evalR_eq` (a finite sum over `i < n`), then `goodR_add`, `goodR_neg`, `goodR_mul`
  and `goodR_pow`. `goodR_mul` reduces `y^(i+j)` to `p·y^(i+j−n)` when `i + j ≥ n`, through
  `y^n = p(t)` (`yAt_pow`, from `Real.rpow_inv_natCast_pow`; needs `p(t) > 0`).
- **`invStep`:** the inverse of a `y`-free element is the inverse of its constant term in `ℚ(x)`, which needs a
  nonzero value (`defCond`'s `ne0`). Any other inverse is a witness `v` with `eqR n (u·v) [1]`, so
  `evalR u · evalR v = 1`; `v` is good by `witConds`.
- **`rpow_step`:** `p^(m/n)` with `m = q·n` encoded as `p^⌊m/n⌋ · y^(m mod n)`; its value is `p(t)^q` by
  `rpow_add`, `rpow_mul` and `m = n·⌊m/n⌋ + (m mod n)`. An integer power is `[c^q]`, by `rpow_intCast`.
- **D-S2R `encR_sound`:** `encR_aux`, by induction (the invariant: the first `n` coefficients are good and
  `evalR` gives the value), with `p` good from `hpd` and the witnesses good from `witConds`.
- **D-S3R `checkR_antiderivOn`:** `radOf_conds`: the radical's base is the base of a non-integer `rpow` in the
  display's derivative or in the integrand, so `defCond`'s `pos` makes `p(t) > 0`, and `encQ_sound` makes it good.
  Then D-S1 for the display and D-S2R on both sides of the checked equality, as for D-S3T.
- `#print axioms` `encR_sound`, `checkR_antiderivOn`: `propext`, `Classical.choice`, `Quot.sound` only.

**Tests** (`Test/Adr74Display.lean`, 158 lines; part 2 adds 74):
- frozen v1's part 2 `#guard`s (Chebyshev's `∫ x/√(x⁴ + 10x² − 96x − 71)` passes `checkR` with the witnesses
  `(A + B·y)⁻¹ = (A − B·y)/N`, `y⁻¹ = y/p`, the norm `N = 143327232` a constant; the forged witness sign, the
  wrong sign of `y` and no witnesses are refused; a wrong candidate before the right ones is skipped);
- new controls: zero witnesses are refused; a trig answer (no radical) is refused;
- **D-S4 (part 2):** `sq_conds`, `sq_antiderivOn`: `√(x² + 1)` is an antiderivative of `x/√(x² + 1)` on all of `ℝ`,
  through D-S3R, with `checkR` closed by `decide +kernel`; two forgeries (the wrong power, the wrong constant) are refused.
- **Change from the plan (for the lead):** D-S4 on Chebyshev's answer on `(5, ∞)` is not included. Closing
  `checkR (form cheb) chebF wit = true` by `decide +kernel` ran over 10 minutes and reached 18.9 GB, so I stopped it.
  The kernel would be normalizing degree-8 rational functions in `Frac ℚ`, which computes gcds, and the kernel rule
  forbids that. Chebyshev's check is therefore a compiled `#guard`, and a radical D-S4 on `√(x² + 1)` takes its place.
  On `(5, ∞)` the conditions would hold: `P`, `A` and `B` at `x = 5 + s` have positive coefficients.
  **Accepted by the lead (2026-12-20):** `sq_antiderivOn` is part 2's D-S4 (non-vacuity, kernel-proved), with
  Chebyshev's check kept as a compiled `#guard` together with its forgeries.

**Statement check (rule 14):** part 2's definitions (D-4, D-5R, `evalQ`, `evalR`, `Cond.Holds` on `denNe0`) are
pinned by `rfl` equations, and D-S2R and D-S3R are copied in `∀`-form with `type_of%` and `#same_binders`.
`scripts/test_adr74_statements.py` gains 13 rows and 5 path entries in its established pattern; its logic is
unchanged. Result: "Adr74Statements negative control passed (2 positive, 32 negative controls; path-test statement check passed (13 statements and #guards), 2 negative controls)", exit 0.

**Mutation (item 8):** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/adr74/mutants-adr74-p2.json --root . --strict-listings` (`mut-adr74-p2.out`): **exit 0**: 5 definition mutants caught by `#guard`s (M4, frozen v1's `derivD` `rpow` rule, now reached by part 2's tests; M13 `RElt.mul` without `p` at wrap-around; M14 `encR` `rpow` with `p^(m/n+1)`; M15 an unchecked witness; M16 `witConds` empty), and 5 of 5 statement mutants caught with proofs on (P7–P9 D-S2R without `p(t) > 0`, the witnesses' conditions, `p`'s denominator; P10 D-S3R without the witnesses' conditions; P11 D-S3R for 2·the integrand). BASE clean both ways.

**Failure sites (item 7):** §12 against `Risch/Display/Radical.lean`: "failure-site check passed (4 rows, draft
Risch/Display/Radical.lean)", exit 0; §11 against `Core.lean`: 8 rows, exit 0.

**Lemma map:** row `RISCH-0074-2`.

**Size:** part 1 946 (library 862, tests 84); part 2 772 (library 698, tests 74); total 1,718 of the stop at 2,600.

## 17. The wiring: display code on trees (the lead, 2026-12-22; plan approved, built after `typed-g0`)

**Why.** §28.24 of ADR 0070 (`∫ (−cos 3x)⁰ dx` printed `x + (2/3)·arctan(tan(3x/2))`) came from rewriting a printed
formula as a string. The lead's rule: **display code transforms formula trees, never their printed text.** This changes
§14's wiring note: `d` is no longer read back from the displayed text; it is the tree that is printed.

**Decisions (the lead, 2026-12-22).**
1. **One tree type:** `Risch.Printed.DExpr`/`DForm` (ADR 0072 F1), the type `checkT` and `checkR` read, so the
   tree that is checked is the tree that is printed. If `algRoot`'s or `RootSum.A`'s `ℚ[X]` cannot be built in
   compiled code (step 0 checks), a computable mirror with an exact map into `DExpr`, tested over the comparison
   sets.
2. **Typed curves: F1's `DExpr` gains a curve variable** (decision (1b)). A draft comes for sign-off with the
   analytic session's review: its meaning (y a root of F along a stated branch, as in the typed-curve readings)
   and how `checkR` or a new checker handles it. **Until it is signed, typed curves keep the branch-wise numeric
   check** (`C7aPrint.branchCheck`).
3. **One printer, two outputs** (Unicode and ASCII), `DForm → text`. No other code produces formula text.
   `Display.uniMath` and `Display.asciiText` disappear into it.
4. **Coordination:** the analytic session's Q3a display (`RealForm.ofTower`) produces `DForm` trees for this
   printer, not text (the lead tells it too).

**The sites that rewrite printed formula text** (main's list, 2026-12-22; sizes in lines).
- **A. Rewrites of printed text:**
  - A1: `Run.trigOutcome` lines 563–700 and `substVar` (11); the bug site.
  - A2–A4: `Run.paramOutcome`'s placeholder atoms `exp(2000000+j/999983)` and `exp(3000000/999983)`,
    `Param.unmark` (16) and `Param.substText` (22), C7a's y token in `printTyped`/`printTypedWithSums` (47), and
    `C7aRootSum.sumText`'s z token (9).
  - A5–A6: `Display.uniMath` (about 55) and `asciiText` (about 35).
  - A7–A8: `Run.piText` (11) and `Run.trigAscii` (15).
- **B. Hand-built formulas with sign surgery** (about 175): `CbrtDisplay.kText`, `C7a.wpText`/`pyText`,
  `Answer.rootArgText`, `Hyperbolic.rewrite`, `TrigSinCos.ratParts`, `TrigBack.text`, `Run.linText`.
- **C. Decisions read from printed text** (about 40): `trigOutcome`'s holds and notes (`⌊`, `|`, `tan`), `Run`'s
  `log(`/`log|` notes and printed-sign flip, `RadDisplay.bestTrig`'s count of "-".
  Also (the lead, 2026-12-22; after ADR 0077's step A): the wording decisions on trig, arctan and parameters read the
  parsed tree's function names, not substrings of the input text (`Explain.trigParams`'s test for "arctan"/"atan" in
  the input, ADR 0070 §28.28; `trigOutcome`'s and `paramOutcome`'s refusals).
- **D. Line layout** (about 300): `Display.formula`, `termsAt`, and the text parser behind them.
- **Out of scope:** readers of printed text by design, which check the exact form shown (`DispCheck.prep`,
  `RoundTrip`, `C7aRootSum.sumsOf`); input parsing (`whereParts?`, `Latex`); message-only replacements.

**Order and size** (new / deleted lines, rough):

| Step | What | New / deleted |
|---|---|---|
| 0 | builders, computability check, printer, comparison harness | 650 / 150 |
| A1 | trig route form as a tree | 250 / 150 |
| A2–A4 | substitutions on trees, no planted tokens | 200 / 140 |
| A7–A8 | `piText`, `trigAscii` | 40 / 25 |
| B | hand-built formulas as trees | 250 / 175 |
| C | decisions as tree predicates | 60 / 40 |
| D | layout from the tree | 250 / 300 |
| check | preflight scan with self-test and negative control | 160 |

Total about 1,850 new and 980 deleted lines; 6–8 days; 4 gates (0+A1, A2–A8, B+C, D+check).

**Every step compared.**
- **Inputs:** the parity set, T0's inputs, the rescan's other inputs, the textbook and exp/log corpora, and the
  MIT Integration Bee's indefinite integrands; about 1,700.
- **Method:** the old and new binaries compared on CLI text and JSON. The text is identical, or each deliberate
  change is recorded here (old, new, why; rule 14).
- **Also on every step:** the final check and the rescan's independent derivative check run on the new output.

**The preflight check.**
- **What it fails:** string `replace`/`splitOn`/`startsWith`/`drop`/`take` and character walks in the display
  modules.
- **Allowlist:** only the named readers (`DispCheck.prep`, `RoundTrip`, `C7aRootSum.sumsOf`, and the input-side
  `whereParts?`).
- **Negative control:** a planted `.replace` in a display module, which must fail.
- **Sign-off:** a trust-base change, signed off with the first conversion (step 0+A1).

### 17.1 A third output: the tree as JSON (the lead, 2026-12-22)

**The lead (2026-12-22), verbatim:**

```
For the display-tree plan (ADR 0074 wiring): give the printer a third
output beside Unicode and ASCII: the DForm tree as documented,
versioned JSON, with the display label attached (proved as printed,
checked numerically, proved but not printed) and the "holds where"
statement. This is for future SymPy/Python interoperability, so a bridge
maps trees, never parses text. No SymPy code now. Note the input-side
counterpart (a SymPy expression → the tool's input structure) as a later,
untrusted translation, to join the §29 list when it's built.
```

**What changes in §17.**
- **Decision 3 becomes "one printer, four outputs":** Unicode text, ASCII text, LaTeX (below), and the tree as JSON.
  All are produced from the same `DForm`, so the JSON is the tree that is checked and printed, never a reading of the
  text.
- **The JSON document** (in the tool's `--json` output, beside the existing text fields, which stay):
  - `schema`: a version string (`"dform/1"`). A change to the encoding raises it; the old one stays documented.
  - `shown`: the displayed tree, one node per `DExpr`/`DForm` constructor (`x`, `param`, `rat` as numerator and
    denominator strings, `pi`, `add`, `mul`, `neg`, `inv`, `zpow`, `rpow`, `exp`, `log`, `abs`, the trig, hyperbolic
    and inverse functions, `floor`, `algRoot`, root sums with their polynomials as coefficient lists, and the curve
    variable `y` with its curve once §17's decision 2 is signed), `null` when nothing is printed.
  - `proved`: the proved form's tree when it differs from `shown` (a checked rewrite), else omitted.
  - `label`: one of `proved-as-printed`, `checked-numerically`, `proved-not-printed`, the three display labels the
    tool already prints in words. It comes from the outcome's own fields (`displayFrom`, `checked`), never from the
    text.
  - `holds`: the "holds where" statement as printed, plus the reading theorem's full name (`main`), so a reader can
    find the exact statement.
- **Documentation:** the schema, with one worked example per label, in a docs file named in the tool's `--help`
  (the file is written with step 0).
- **Tests (with step 0):** an encoder and, in the test only, a decoder: JSON → tree → JSON is the identity on the
  comparison sets' answers. A guard pins the schema string. Negative controls: a node with a wrong arity and an
  unknown constructor are refused by the decoder; a label inconsistent with the outcome fails a guard.
- **Size:** about +200 lines at step 0 (encoder, test decoder, schema document); §17's total becomes about 2,050 new
  lines.
- **No SymPy code now.** A later bridge maps these trees to SymPy and back. It never parses the tool's text.

**The input-side counterpart (later; noted, not planned).** A SymPy expression → the tool's input structure (`Src`,
or `DExpr` through `ToDExpr`) is a translation outside the trust base. When it is built, it joins ADR 0070 §29's list
of unproved translation steps, with the same treatment as the others there: a round-trip test now, a correspondence
lemma later, and the "Read as" line still printed from the tree the run received.

### 17.2 LaTeX output, and a Python package later (the lead, 2026-12-22)

**The lead (2026-12-22), verbatim:**

```
Add to the display-tree plan: the single printer gets a LaTeX output too
(for Jupyter/MathJax), beside Unicode, ASCII and the versioned JSON tree.
Goal for later, plan only after the display work: a Python package (pip
install certirisch) with integrate(sympy_expr, var) returning a result
object that pretty-prints in Jupyter (_repr_latex_), with .answer as a
SymPy expression built from the JSON tree, and the verdict and labels.
Also cover the input direction (SymPy → the tool's input), and the engine
options: native wheels per platform, or one wheel running the WebAssembly
build (which would also work in Pyodide). Check now, without registering
anything, whether "certirisch" is free on PyPI, and tell me.
```

**LaTeX, the printer's fourth output (part of step 0).**
- It is produced from the same `DForm` as the other outputs, so it is the tree that is checked and printed. It is
  never made by rewriting the Unicode or ASCII text.
- It targets MathJax's subset: `\frac`, `\sqrt[n]{…}`, `\log\lvert…\rvert`, `\sin`/`\cos`/…, `\arctan`,
  `\lfloor…\rfloor`, `\sum_{…}` for root sums, `+ C`.
- **Tests:** guards on the comparison sets' answers. Each output has balanced braces. Each uses only the allowed
  commands. Each node prints exactly as the guards pin it. Controls: a planted unbalanced brace and an unknown
  command must fail.
- **Size:** about +120 lines at step 0. §17's total becomes about 2,170 new lines.

**Later goal: a Python package `certirisch` (plan only after the display work; nothing built or registered now).**
The plan, when it comes, will cover:
- `integrate(expr, var)`: it returns a result object that pretty-prints in Jupyter (`_repr_latex_`, from the LaTeX
  output). It has:
  - `.answer`: a SymPy expression built from the JSON tree (§17.1), never from text;
  - `.verdict`, `.label` and `.holds`.
- The input direction, SymPy → the tool's input structure. This is §17.1's untrusted translation, which joins ADR 0070
  §29's list when it is built.
- The engine, one of two options:
  - native wheels per platform, wrapping the `certirisch` binary;
  - one pure wheel that runs the WebAssembly build. It would also run under Pyodide.

  The plan compares them on size, speed (the browser build is slower), the 60 s limit, and maintenance.
- **The name (checked 2026-12-22, nothing registered):** `certirisch` is not on PyPI.
  - `https://pypi.org/pypi/certirisch/json` and `https://pypi.org/simple/certirisch/` return 404; the control
    `sympy` returns 200.
  - `certi-risch` and `certi_risch` (the same name after PyPI's normalization) return 404 too, as does TestPyPI.
  - The name can still be taken by anyone until it is registered.

- **A placeholder release, 0.0.1 (the lead, 2026-12-22): prepared, not uploaded.** The lead uploads it. It is not in
  the public repository and is kept out of gates.
  - **Where:** `~/scratch/pypi-certirisch/certirisch-0.0.1/`.
  - **What it holds:** `pyproject.toml` (setuptools, Apache-2.0 as an SPDX expression, Python ≥ 3.9, no
    dependencies, the web page and repository URLs); the repo's `LICENSE` and `NOTICE`; a README; and
    `certirisch.about()`, which prints what CertiRisch is, that `integrate()` with SymPy is coming, and the web page.
    It has no engine.
  - **Checks:** `python -m build` gives the sdist and a `py3-none-any` wheel; `twine check --strict` passes both.
    The wheel was installed into a fresh venv (Python 3.13) and `about()` ran.
  - **Hashes (SHA-256):**
    - wheel `8c9f3142060a4888b1b5fff26f3ae0a4641697c6386f00814cc1d137afa7514e`;
    - sdist `e6d752d2a51641b124bcad1aac0862d19a730d0b6a5330a0d78f0fae38c4146c`.
- **Uploaded (the lead, 2026-12-22).** PyPI shows `certirisch` 0.0.1, uploaded at 18:47 UTC. Its SHA-256 digests
  (`https://pypi.org/pypi/certirisch/json`) match the wheel and sdist above.
  - **Where the package lives:** `~/scratch/pypi-certirisch/`, a local git repository, outside every repository
    and gate.
    - `certirisch/` holds the source. `releases/0.0.1/` holds the files exactly as uploaded (tag `v0.0.1`).
    - `RELEASING.md` gives the steps: build, check, the lead's upload, the hash comparison, and recording here.
    - `.venv-tools/` holds `build` and `twine`.
  - **Next release, 0.0.2 (prepared, not built or uploaded; the lead, 2026-12-22):** 0.0.1's description said
    "with every answer checked by Lean". It is replaced by the README's wording in the description, the README and
    `about()`: answers proved in Lean; where a formula is rewritten for readability, it's checked numerically, and
    the tool says so. A trial build passed `twine check --strict` and `about()` ran; the trial files were deleted.
- **The engine reuses the release's artifacts (the lead, 2026-12-22; plan only, after the display work).**

  ```
  Add to ADR 0074 §17.2's package plan: the package never has its own build.
  It reuses the release's artifacts from the same commit: first the site's
  WebAssembly app (one universal wheel, run through a WebAssembly runtime
  package, which also works in Pyodide), later optionally the native Linux
  x86 binary as a faster wheel. The release steps gain: build the wheel from
  the release commit, run the parity set through the Python package, and I
  upload it with the site and the repository. Plan only, after the display
  work.
  ```

  - **The package has no build of its own.** Its engine is an artifact of the same release commit as the site and the
    repository, never a separate compile.
  - **First: one universal wheel.** It packages the site's WebAssembly app and runs it through a WebAssembly runtime
    package from PyPI. The plan will name the runtime and check that it also runs under Pyodide. It replaces §17.2's
    "native wheels per platform" option as the first engine.
  - **Later, optional: a native Linux x86 wheel.** It packages the release's `certirisch` binary, as a faster
    platform wheel beside the universal one.
  - **Release steps gained** (joining `notes/pre-release/`'s publish steps when built):
    1. build the wheel from the release commit's artifacts;
    2. run the parity set through the Python package (`integrate()` on each input), and compare verdicts and printed
       answers with the CLI's on the same commit;
    3. the lead uploads it together with the site and the repository.
  - The commit map and the publish record name the wheel's version and hashes beside the site's and the repository's
    commits.

### 17.3 Step 0 build log (2026-12-23; branch `display-step0`)

- **The printer:** `Tool/Print.lean`. A `DExpr` becomes a `Doc` once (`ofDExpr`: precedence, signs, `a − b`, `a/b`),
  rendered four ways: `ascii` (input syntax), `uni` (the default display), `latex` (MathJax subset: `\frac`, `\cdot`,
  `\left( \right)`, `\operatorname{sech}`, `\lfloor`), `formJson`/`exprJson` (`dform/1`: the tree, the three texts,
  the label `proved-as-printed` / `checked-numerically` / `proved-not-printed`, where it holds, the theorem).
  QIRoute prints through it; `ToDExpr.toText` (Q4's stopgap) is deleted.
- **Unchanged output:** `uni` is exactly `Display.uniMath` of `ascii` (the product rule `2x`, `−`, superscript integer
  powers, including integer rational powers); `Test/Adr74Print.lean` checks this on 38 hand-built trees and on the trees
  read from 120 inputs of the rescan's comparison set (at least 80 are read), plus LaTeX/JSON snapshots and controls.
  `Display.uniMath` stays for the text the routes still print as strings, until steps A–D move them to trees.
- **Computability check (decision 1):** Mathlib's `ℚ[X]` cannot be built or read in compiled code (`Polynomial.X`,
  `C`, `+`, `−` are noncomputable; checked with a compiled probe). So `DExpr.algRoot` and `RootSum` (which hold a
  `ℚ[X]`) print as `?` and are counted only in JSON, as before; nothing compiled builds them today. The computable
  mirror with an exact map into `DExpr` (decision 1's fallback) comes with the first step that prints them.
- **Old-vs-new comparison** (§17's method; the binaries of main 29ebe10 and of this branch on it): CLI text and
  `--json` identical on all 1,665 distinct inputs of the rescan's comparison set (`inputs.txt`, `corpus2.txt`,
  `ctl-inputs.txt`) and on all 275 distinct MIT Integration Bee indefinite integrands (private, run from
  `~/sources-local`). 23 of the rescan inputs (and 38 of the Bee's) answer through runQ, whose displays the new printer
  prints. No deliberate change, so no rule-14 record.
- **Gate:** step 0 gates alone, before A1 (the plan grouped 0 + A1), because `dexpr-y` (the `.arccos` + `.y`
  constructors, §17.4, which the analytic session's arcsin work waits for) is built on it.

### 17.4 Two new `DExpr` constructors in one change: `arccos` and the curve variable `y` (the lead, 2026-12-23; signed)

The lead's decision (2026-12-23): main adds `DExpr.arccos` (ADR 0076 §16, signed; the analytic session's cases,
copied verbatim from its file `notes/research/analytic-model/adr68/qi/arcsin/arccos-cases-for-main.md` on
`adr76-drafts`) and the curve variable `DExpr.y` (§17 decision 2) in one change, so every induction on `DExpr` changes
once. Branch `dexpr-y`, on `display-step0`. **Signed by the lead (2026-12-23), D-F1-E's pin included, subject to the
analytic session's review of its files; analytic reviewed `061e3a3db` and approved it (2026-12-23).**

- **`.arccos`:** `val = Real.arccos`, `DefinedAt` on `(−1, 1)`, `derivD = −a′·((1 − a²)^(1/2))⁻¹` (proof by
  `Real.hasDerivAt_arccos`), `defCond = .absLt1 a :: defCond a`. Not read as input yet: the parser refuses `arccos` by
  name until §16's route.
- **`.y`:** inert in every existing definition. `val .y = 0`, `DefinedAt .y = False`, `hasX .y = true`,
  `defCond .y = [.ne0 (.rat 0)]` (unsatisfiable, so `conds_defined` holds), `derivD .y = .rat 0`; every encoder and
  `lowerQ`/`InQI`/`AdmQ`/`val0` refuse it. Its meaning is new definitions, signed with the curve-variable draft
  (`valY`, `IsBranch`, `IsBranch.hasDerivAt`, `AntiderivOnY`, the checker `checkC` and its reading theorem).
- **The inductions that change** (the build with both constructors): `val`, `DefinedAt`, `hasX` (ADR 0072);
  `derivD`, `defCond`, `trigMults`, `derivD_hasDerivAt'`, `conds_defined`, `derivD_conds` (this ADR, D-1–D-3 and their
  proofs); `Print.ofDExprP`, `Print.exprJson` (step 0's printer). Everything else ends in a catch-all.
- **Catch-alls that read a wrong value**, fixed in the same change: `RealForm.key` gave `arcsin`, `arccos` and `y`
  the shared key `"?"` (two different functions compared equal in Q3a's normal form; `arcsin`'s was already wrong);
  `QIRoute.noX` answered "no x" for them (`y` depends on `x`). The full classification of every catch-all is in the
  sign-off note.
- **Statement checks:** `test_adr74`, `test_adr76`, `test_adr68b` pass unchanged; `test_adr72`'s D-F1-E pin (the
  recursor of `DExpr`) changes with the constructors, which is the signed text this change asks for.
- **Could either catch-all have given a wrong output?** No, on `main` or in Preview.3 (the lead's question,
  2026-12-23). `RealForm.key` runs only on `ofTower`'s output, which never builds `arcsin`; `QIRoute.noX` runs only in
  `reportTextFor` on `InQI` inputs, and `InQI`'s constructors are exactly `noX`'s explicit arms; the parser refuses
  `arcsin` by name. Preview.3 had neither file.
- **The curve variable's meaning** (signed 2026-12-23 on the condition that `IsBranch.hasDerivAt` and D-YS are
  proved in scratch first): the signed `IsBranch.hasDerivAt` was false when a coefficient of `F` has a pole in `I`
  (counterexample in `~/scratch/dexpr-y/DraftAll3.lean`, `hasDerivAt_needs_coeffs`); the lead signed amendment (A),
  `IsBranch`'s fifth condition (every coefficient defined on `I`). With it both are proved in scratch, the other
  statements unchanged; the counterexample is a permanent test and mutant P1 (drop the fifth condition) is caught.
  The mutation table (`~/scratch/dexpr-y/mutants3.json`, `--strict-listings`, exit 0): 10 caught, 3 equivalent, 2
  required by a statement, M15 (the review's forgery) caught, which closes analytic's review of the draft. The
  meaning moves into `Risch/` after this merge.

### 17.5 The curve variable's meaning and `checkC` in the library (branch `curve-var`, 2026-12-23)

The lead accepted the scratch proofs (2026-12-23) and asked for the build on `dexpr-y` once merged: the meaning, the
checker, both theorems and the permanent tests, then the wiring of `checkC` into the tool, so that "along each real
branch" is backed by D-YS.
- **`Risch/Display/Curve.lean`** (moved verbatim from `~/scratch/dexpr-y/DraftAll3.lean`, namespace
  `Risch.Display.Curve`): D-Y1 `CurveQ` with `ev`, `evx`, `evy`; D-Y2 `IsBranch` with amendment (A);
  `IsBranch.hasDerivAt`; D-Y3/D-Y4 `DExpr.valY`, `DExpr.DefinedAtY`, `hasY`, with `valY_eq_val` and
  `definedAtY_iff`; D-Y5 `DForm.AntiderivOnY`, `DForm.AntiderivAlongY`; `isBranch_sqrt` (non-vacuity); the checker
  `checkC` (`reduce`, `mulC`, `powC`, `eqC`, `invC`, `encC`, `derivC`), `Cond.HoldsY`, `defCondY`, `condsC`; D-YS
  `checkC_antiderivAlongY`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- **`Test/DisplayCurve.lean`:** the Bring-radical guards, the controls (M15's forgery among them), the counterexample
  `hasDerivAt_needs_coeffs`, the degenerate-size probes.
- **Statement check:** pins in `Test/Adr74Statements.lean` (section `Adr74CurveCheck`); 10 negative-control rows added to
  `scripts/test_adr74_statements.py` in its pattern (42 controls in all, passing).
- **Lemma map:** RISCH-0074-3, RISCH-0074-4.
- **Mutation table:** the spec `notes/research/display-trees/curve/mutants-curve.json`, re-targeted at the library
  (harness rule 10), run with `--strict-listings` on the branch merged with main (2026-12-23), exit 0: 10 caught, 3
  equivalent (M12, M13, M14), 2 required by a statement (M4, M11; D-YS reads them), 0 unexplained survivors; with proofs
  on, P1 (drop `IsBranch`'s fifth condition) caught.
- **Also on this branch** (the lead, 2026-12-23): one folding function and one exact-reprint test for every read-back
  check (`TrigProved.fold`, `TrigProved.printsAsShown`): a negated constant stays a negation, and the shown ASCII text
  may equal either of the tree's ASCII printings; `Tool/CurveProved.lean` (not wired: no output change from it); the
  converter `ToDExpr.ofSrcY` (one converter, an optional curve variable); `scripts/tool_text_tests.py` and CLAUDE.md
  rule 12's Tool-text trigger (any change under `Tool/`, `web/`, or to `coverage.json`).
- **Still to come:** the wiring (a witness producer for `W`, untrusted; typed curves' "along each real branch" lines
  backed by D-YS), and the architecture document (rule 24) with it.
