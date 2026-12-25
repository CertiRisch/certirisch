# ADR 0078: one display checker ("atoms with relations")

Status: **signed off by the lead, 2026-12-24** (v3, with the additions of §14, which only refuse more). The library part is
on `main` (`151ffc3ac`, 2026-12-24; nothing in the tool calls it yet); the wiring into the tool is tool-main's part (§11). Planned for Preview.4 if ready within a few
days (the lead, 2026-12-24). Stop: 2,800 lines added for this
part, tool-main's call site counted separately (the lead, 2026-12-24; was 2,700). Owner: the analytic-model session.
Files: `Risch/Display/Atoms.lean` (definitions), `Risch/Display/AtomsSound.lean` (every statement proved; axioms
`propext`, `Classical.choice`, `Quot.sound`), `Test/Adr78Atoms.lean`, `Test/Adr78Statements.lean`; `Tool/AtomsProd.lean`
(untrusted producer), `Proved.byA`. `0078-draft/` keeps the signed text and the mutation spec (`mutants.json`).

## 1. What it does

Given a printed answer `d` (`DForm`) and an integrand `f` (`DExpr`, ADR 0072), one function, `checkA`, decides that `d′ = f`
at every point where `d` and `f` are both defined, in the sense of `DExpr.DefinedAt`, and that such points exist: it is
given one, and both formulas are defined on an interval around it. The steps:

1. Differentiate the printed tree with `derivD` (ADR 0074, signed), so `log|u|` needs only `u`.
2. Write `derivD d − f` as a fraction of polynomials over ℚ in **atoms**: `x`, parameters, `π`, roots `u^r`, `exp u`,
   `log u`, `sin u`, `cos u`, `|u|`. An atom's value at `t` is the value of that formula.
3. A certificate adds **rules** `atom^L = fraction` one at a time. Each is checked, then used to keep numerators reduced.
4. Accept when the difference reduces to `0`.
5. Refuse a formula that can be defined where it has no derivative. That can happen only with `|u|` and `⌊u⌋`. `|u|` is
   accepted when `u ≠ 0` follows from the formulas being defined (as in `log|u|`, or beside `1/u`). Every `⌊u⌋` is refused:
   the trig route's `⌊·⌋` answers keep their own theorem.
6. Refuse every formula with the curve variable `y`, and every display with sums over roots.
7. Check the point: given a rational `x₀` and one rational value for each parameter, enclose every condition's formula in
   an interval (ADR 0026's, with sine and cosine added) and see that it holds.
8. Every product, those inside powers included, is charged to a budget of 200,000 units (terms times terms, weighted by
   coefficient length) before it is computed. When the budget is used up the answer is "no".

**With parameters.** The first half holds for **all** values of the parameters: wherever `d` and `f` are defined, `d′ = f`.
The point is shown for the **one** choice `pv`. For other values the claim may be about no `x` at all (`arctan(x/a)/a` at
`a = 0`), and the check says nothing about that. So a text may say "for all values of a for which both are defined", and
may name the values of the point as an example. It may not say that the formulas are defined for every value.

Denominators are exponent lists over a list `B` of factors, so sums do not multiply denominators together.

## 2. Why it needs no anchor and no segment

Every step is an equality of real numbers at one point `t`. The proof uses only that the relations hold wherever the
atoms are defined. It never uses that the atoms are independent, that the relations are complete, or that the
expressions form a field. If the atoms satisfy a relation the certificate leaves out, the check may refuse a right
answer. It cannot accept a wrong one.

**`sin 2x` against `sin x`.** Treated as unrelated atoms, `(−cos² x)′ = sin 2x` is refused, though it is true. The rule
`sin 2x = 2 sin x cos x` (step `angle`, itself checked by comparing the arguments) makes it pass. So pointwise reading
does not fail there; without the rule it is only incomplete. In a random-point count by script, dropping combined arguments loses about 930
answers.

**Where pointwise reading does run out:**

- **Signs.** `√(x²) = x` holds only for `x > 0`. The certificate proves both signs (`split`), uses a visibly nonnegative
  form (`pow`, e.g. `√(x²) = |x|`), or uses positivity the formulas' own conditions give: `∫log x·√(x²)` needs `x > 0`
  anyway. A claim that needs a sign the formulas do not give is refused. Adding such an assumption later needs no new
  core: `run` takes any list of conditions.
- **Jumps and corners.** `x·⌊x⌋` is defined at `1` and jumps there, so the claim "wherever both are defined" is false for it;
  hence no `⌊·⌋`. `|u|` is as bad where `u = 0`: with v2's steps `x + 0·‖0·x‖` had the derivative `5`, though it is defined
  everywhere and is `x`. Refused with it are right answers such as `∫|x| = ½x|x|`, which a proof by continuity could add.
- **`notElementary`.** That claim is about all elementary functions, not one formula at a point. It keeps its anchors.
- **Somewhere to stand.** If the formulas are defined nowhere, the statement is empty; hence the point, inside the check.

## 3. Definitions for signature

| | definition | what it is |
|---|---|---|
| A-D1 | `same`, `sameC` | syntactic equality of formulas and conditions |
| A-D2 | `M`, `tick`, `demand`, `ofO`, `Pol`, `szP`, `mulP`, `pw`, `Fr`, `Rule`, `powM`, `pwM`, `use1`, `red`, `nf`, `fac`, `Fr.add` … | computations with a budget; fractions over the factor list `B`; reduction by rules; `fac` factors over `B` and multiplies out to check |
| A-D3 | `look`, `lookPow`, `at'` | which atom a formula is |
| A-D4 | `enc` | the encoding of `e` or `1/e` |
| A-D5 | `logOf` | the logarithm of `e^b` and `a^q` |
| A-D6 | `Cert` | the certificate: `done, root, pyth, abs, exps, pow, angle, logs, logExp, split` |
| A-D7 | `domC`, `gives`, `known`, `condsA`, `ratV`, `constV`, `okE`, `nn`, `logSum`, `monoE`, `angSum`, `angPol`, `argProd`, `sumOf` | what being defined says (`domC`) and when a condition follows from it (`known`); the formulas' conditions, their truth on plain numbers, visible nonnegativity, the steps' formulas |
| A-D8 | `stepR` | the rule a step adds; fails if its check does |
| A-D9 | `run` | the certificate's steps |
| A-D10 | `W`, `fracPow`, `checkA` | the budget; **the check, the one function to call** |
| A-D11 | `encl`, `condAt`, `parLt`, `pointAt` (with `rnd`, `csI`, `hypI`, `expG`, `powG`) | the point, a part of `checkA` |

## 4. Statements for signature (all proved in `Proof.lean`)

- **A-S1 `checkA_sound`.** If `checkA A B d f c x₀ pv = true`, then
  - for all values `env` of the parameters and every `t` where `d` and `f` are `DefinedAt`, `d` has derivative `f` at `t`;
  - for the values `pv`, `d` and `f` are `DefinedAt` everywhere on an open interval around `x₀`.
- **A-S2 `checkA_antiderivOn`.** The first half on a set `I` where both are `DefinedAt`, as `DForm.AntiderivOn` (the claim
  `checkR` and `checkT` give). It has no conditions from the witnesses.
- **A-S0 `run_sound`, the core lemma both rest on.** At one point where the conditions hold, the atoms are defined and the
  rules are true: if the steps succeed, the goal formula is `0` there. It says nothing about a derivative.

## 5. Rule 9c: witnesses and problem data

| input | kind |
|---|---|
| `d` (the printed tree), `f` (the integrand) | the problem: read back from the text shown and from the input |
| `A` (atoms) | witness; must be defined wherever `d` and `f` are (`okE`) |
| `B` (factors) | witness; any list is sound (`fac` multiplies out) |
| `c` (steps) | witness; carries indices, integers and the formulas `w` of `pow` and `split`, whose definedness is checked |
| `x₀`, `pv` | witness: a point; every condition is checked there |

No polynomial, fraction, derivative or relation is supplied: the checker computes them all.

## 6. Failure sites

| # | failure site | excluded by |
|---|---|---|
| F1 | a denominator vanishes at `t` | `Good.inv`, `enc_good` |
| F2 | a wrong factorization over `B`, or `0` in `B` | `fac_spec` |
| F3 | a reduction changes the value | `Good.use1`, `Good.red`, `ev_nfP`, `ev_pwN` |
| F4 | an atom undefined where `d` and `f` are defined (`√(−1)`, `log(−1)`) | `okE_sound`, `constV_spec` |
| F5 | a false rule | `stepR_sound` |
| F6 | the wrong sign of a root | `nn_sound`, `run_sound` |
| F7 | `(cos, sin)` of a combined angle | `rot_spec`, `angSum_spec` |
| F8 | logarithms combined with a wrong argument | `logArg_spec`, `argProd_spec` |
| F9 | the formulas are defined nowhere (an empty claim) | `checkA_sound` (second half), `pointAt_sound`, `defined_near` |
| F10 | a condition of the derivative not implied by the display's | `checkA_sound`, by the library's `derivD_conds` |
| F11 | an enclosure misses the value | `encl_mem`, `csI_mem` |
| F12 | the check does not end in reasonable time | not a matter of truth: the budget `W`; `ev_powM` and `ev_pwM` for the powers; `Yields.bind` shows no result escapes a used-up budget |
| F13 | a formula defined at a point where it has no derivative (a floor, an absolute value) | `known_sound`, `gives_sound`, `domC_iff` |
| F14 | `y` treated as a constant (`derivD y = 0`) | `checkA_sound`: `DefinedAt` is false for `y`, and `checkA` refuses it |
| F15 | a parameter without a value read as `0` | `encl_mem`; `parLt` asks for one value each |

## 7. Tests, degenerate settings, mutations

`Tests.lean`: 27 groups, 248 `#guard`s, accepted cases next to refused ones. A refusal (`no`) counts only if a point exists;
a claim about no point is tested as such (`never`). Degenerate rows, all machine-checked: integrand `0` and constant
answers; `0` and constants in `B`; `m = 0` in `pow`; unused undefined atoms; an undefined `w`; `0/0`; `1/(x − x)`; `y`, also
where it cancels, and `y′ = 0` itself; false conditions on numbers; conditions that never hold; `|u|` with `u = 0`
everywhere or on a half-line; `⌊u⌋`; isolated points; missing parameters; a rule that rewrites an atom to itself; huge
exponents; a rule left out; signs of roots; one-branch splits; points outside the domain, on its boundary, and too roughly
known. Groups 19 and 21 to 25 hold every example of the independent review.

`python3 scripts/mutate_common.py notes/decisions/0078-draft/mutants.json`: 116 mutants, 108
caught, 8 harmless with reasons in the file, exit 0. The mutants of v1's reviewer that still apply are among them. For
three of the 8, about `y`, a second guard refuses the same input; without both (P1+) the tests fail. One mutant is left out because it
only makes the tests run without end: removing the charge for a product.

## 8. Reach, measured through the Lean check

All 3,400 printed `integral` answers collected (the Rubi, bee, trig, exp/log, textbook and parametric samples), through
`checkA` compiled, with the scratch producer:

| kind | answers | accepted |
|---|---|---|
| roots | 1,281 | 1,245 |
| trigonometric | 1,211 | 1,190 |
| with parameters (all kinds) | 399 | 392 |
| exp | 115 | 111 |
| rational | 114 | 114 |
| log | 64 | 60 |
| exp + log + roots | 47 | 18 |
| trig with exp or log | 67 | 67 |
| other mixtures | 20 | 13 |
| sums over roots | 80 | 0 |
| typed curves | 2 | 0 |
| **all** | **3,400** | **3,210** |

- **Against v2:** 17 answers fewer, exactly those with `⌊·⌋`, which the trig route proves by its own theorem. The new
  condition on `|u|` refuses none. A point was found for every answer whose steps succeed (28 values of `x` tried, 6 lists
  of parameter values).
- **Budget:** half of the accepted answers use under 600 of the 200,000 units, 99% under 50,000, the largest 177,083.
  Time of the whole check, point included: median 3 ms, 99% under 240 ms, longest about 1 s.
- Of the 1,203 answers now described only as "exists near each point", 1,167 are accepted. `checkR` accepts 402 of them,
  and all 402 are accepted here.
- **Not accepted, 190:** 80 sums over roots and 2 typed curves (§10); 14 texts the scratch reader does not read; 17 with
  `⌊·⌋`; 74 the scratch producer found no certificate for; 3 over the 6 s limit of the run. In a numerical comparison the reviewer found
  no wrong answer among those v1 left with a remainder. v1 of this ADR said that 18 of them are right for one sign only;
  that was wrong (3 of the 18 are accepted, and `∫√((1−x)/(1+x))` has a certificate written by hand).
- **The 45 rational answers with parameters the numerical check refuses:** 27 are accepted as printed; 14 are refused
  because the printed text is wrong (missing parentheses) and accepted once regrouped; 4 are sums over roots. To be
  measured again after tool-main's fix of that printer.
- **Forgeries:** up to four sign changes, `d + x/1000` and `1.001·d`, each against the honest certificate replayed and
  against a new one: 12,857 refused. 19 accepted, all `1.001·0` for the integrand `0`, which is a right answer. 27 answers
  ran over the limit and have no completed forgery test.
- The corpus strings are read by the tool's reader extended with parameters. "Reads back exactly as printed" was not
  measured here.
- The counts by kind, "near each point" and `checkR` come from scratch scripts (`~/scratch/adr78/tab.py`, `run.py`).

## 9. The printing side (with tool-main's review)

- `d` must be the tree of the text shown, obtained by the tool's own read-back (`TrigProved.printsAsShown`), and `f` the
  tree of the input. For parameters the reader must number the names the same way in both; it has no parameters today.
- `checkA` is one function: the point and every condition are inside it, so no weaker check exists to be called by mistake.
  It is called through `Tool/Proved.lean`. The names of its parts (`run`, `pointAt`, `stepR`) join the banned names of
  `Test/ProvedBundles.lean` outside the producer's file, where they only search for certificates.
- Nothing but the two formulas is a condition of the claim. The sentence is "Proved in Lean, exactly
  as shown, on each interval where the integrand and the formula shown are both defined". It is the first half of A-S1 word for word (`DefinedAt`): `√x`
  is not defined at `0` there, `arcsin x` not at `±1`, and `x^(1/3)` not for `x < 0`.
- Conditions on parameters alone (`a ≠ 0`) are those of `domC` whose formula has no `x`; they go into "for all values
  of a with a ≠ 0". That is not a promise that such an `x` exists for each value (§1); the point is one example. Mixed ones (`a·x + b ≠ 0`) stay in "where both are defined".
- A stronger proved claim (the whole line, a named interval) is never replaced by this one.
- `pointAt_sound` would also serve the claims of `checkT`, `checkR` and `checkC`, which show no point today.

## 10. Cost, and what it can replace

The general form does not cost much more than the algebraic one. Encoding, reduction, `root`, `pow`, `split`, `abs` and
the soundness frame are common to both; the trigonometric, exponential, logarithmic and hyperbolic parts are, by a rough
count, a quarter of the checker's lines. So the draft is the general form.

- **`checkR`:** covered on all 402 answers it accepts today. **`checkT`:** the trigonometric row above, but not its `⌊·⌋` answers. Neither inclusion
  is a theorem. Both checkers stay until the tool has run on the new one; retiring them is a later decision.
- **`checkC`:** its curves with `y = u^r` are covered. **Typed curves `F(x, y) = 0` are not:** every formula with `y` is
  refused, and `checkC` stays their checker, with its own theorem along a branch (D-YS). Its derivative takes `y′` from the
  curve (`y′ = −F_x/F_y`). A later extension here would have to do the same, for a branch off the points with `F_y = 0`.
- **`checkQ`:** not a case. It is a complete zero test in a tower and serves `notElementary`; this check is complete only
  as far as its producer finds the relations.
- **Not covered:** sums over roots (`RootSum` is outside `DExpr`), and `algRoot` constants (never equal to an atom).

**Size, as built (`adr78-build` `8339fc85a`):** 2,738 lines added, 38 over the stop of 2,700, without the wiring: definitions and
proofs 1,657, tests 522, statement check 244, producer and bundle 302, registration 13. Reported to the lead
2026-12-24, who raised the stop to 2,800.

## 11. Order after signature

1. `Risch/Display/Atoms.lean` with the signed definitions and proofs, tests, statement check; gate.
2. The producer in `Tool/`, tried first for parametric answers (replacing the numerical refusal), then for the
   "exists near each point" answers; tool-main's wording. Gate, with the full comparison of old and new texts.
3. Only then a decision on retiring `checkR` and `checkT`.

## 12. What the reviews of v1 changed

Reports and the resolution of each finding: `notes/reviews/2026-12-24-adr78-v1.md`.

- The assumption list `S` is gone; positivity comes from the formulas' own conditions.
- `y` and false conditions on numbers are refused; `pointAt` is new.
- The budget is new; running out of reduction steps is a refusal.
- The core is stated for any value of `y` and any starting rules.
- 98 tests and 64 mutants more; the counts of §8 corrected.

## 13. What the independent review of v2 changed

Report and resolution: `notes/reviews/2026-12-24-adr78-v2.md`.

- One function: the point is inside `checkA`, and its theorem gives the derivative and the interval around the point.
- "Defined" is `DefinedAt`. `⌊u⌋` is refused, and `|u|` unless `u ≠ 0` follows. The case `|u|` was not in the review; it was
  found while making this change.
- Formulas with `y` are refused everywhere; the core is no longer stated for a function `y`.
- Parameters: §1 says what is claimed for which values; a missing value is refused.
- Powers are charged for before they are computed.

## 14. The additions at signature (the lead, 2026-12-24)

Report and resolution: `notes/reviews/2026-12-24-adr78-v3.md`.

1. **`fracPow`:** a real power with an integer exponent is refused in the formula and in the integrand. It prints like the
   integer power but is defined only for a positive base. The proofs needed no other change.
2. **The tool's rule:** "exactly as shown" only if the text shown, read back in, gives the very tree that was checked; the
   same for the integrand and its "Read as" line. Measured on the 3,400 answers, with the unfolded read-back as the tree
   checked and the bars `|u|` as shown:

   | | answers |
   |---|---|
   | accepted, and every reading agrees | 3,154 |
   | accepted, but "Read as" differs from what was typed (`(sin x)^(-1)` is shown `1/sin(x)`); covered when the integrand is checked in both forms, and both must pass (confirmed by the lead, 2026-12-24) | 45 |
   | accepted, but the Unicode text read directly differs (`(√x)⁷` is shown `√x⁷`, which reads as `√(x⁷)`); refused | 7 |

   The last row is a printing fault: the printer is to show `(√x)⁷` or `x^(7/2)`, in every style (the lead, 2026-12-24;
   tool-main's part). Whether LaTeX and JSON have the same fault was not checked here.

   `∛` and `∜` are not read, because the real cube root is not the real power `1/3`. Folding constants helps for 2 answers
   and is not used. In the final reading the tree checked is the parser's: the claim is about the text as the tool reads it.
3. **Wording:** tool-main's template 1, with the additions on odd roots and on parameters above.

## 15. The producer fix after the call site (2026-12-24; branch `adr78-prod-order`)

Only the untrusted producer changes (`Tool/AtomsProd.lean`); no definition, statement or check does. It now writes
certificates for a root in the tool's ASCII form `exp((1/2)*log(u))` beside the same root as `√u` or `u^(1/2)`, and for
`√3` in that form; and it gives no rule from an exponential to an atom whose own rule leads back to it.

- **Compared on the 3,400 answers of §8**, old producer → new, accepted by the library's check: as written
  3,136 → 3,167; roots written in the ASCII form 2,337 → 3,166; the integrand's sums reversed 3,117 → 3,164; both
  1,844 → 3,163. Lost: 0 in each.
- **The node cap:** 77 answers the draft's producer had certificates for (§8, measured without a cap) are over the
  library's 400 nodes and keep their former claim.
- **Changed test expectations (rule 14).** Only the claim changes, from "exists near each point" (the route's reading
  first) to "exactly as shown" (`Risch.Display.Atoms.checkA_sound` first, the route's reading under `also`); no verdict
  and no formula. `Test/Adr70U6.lean`: `1/(x^2*sqrt(1+x^2))` (was `g0_germ6`, not re-checked), `sqrt(exp(x)+1)` (was
  `sub_germ6`). `Test/Adr70U6Disp.lean`: `1/sqrt(3*x^2+7)` (was `g0k_germ6`), `x*sqrt(2*x^4 + 3)` (was
  `hypK_germ6_base`).

## 16. Carrying over where a route's claim holds (2026-12-24; branch `adr78-loose`; statements SIGNED)

The lead's rules: "exactly as shown" comes only from `checkA` on the shown tree or from a route's theorem about strictly
the same tree; a looser comparison may only carry over *where* a claim holds, and only with a theorem.

- **`Risch/Display/Loose.lean`** (241 lines; the stop is 250). `looseSame a b` compares normal forms (`nf`) by A-D1's
  `same`. The cases, each needed by real answers: numbers (`1/3`, `(1)/3`), grouping of `+` and `×`, a sign or number
  anywhere in a product, divisions last in a product, `1/√r = (1/r)·√r` for rational `r > 0`, `exp(q·log u) = u^q`.
  No factoring of numbers.
- **`looseSame_sound` (signed 2026-12-24, with the cases listed):** if `looseSame a b = true`, then at every point, for all parameter values, `a`
  is defined iff `b` is, and where they are defined they are equal.
- **`sameY`, `sameY_eq` (signed 2026-12-24):** a strict comparison that also takes the curve variable `y` (`same` never
  equates `y` with `y`): if `sameY a b = true`, then `a = b`. For typed curves.
- **Tests:** `Test/Adr78Loose.lean`, with refused controls: the same value on another domain (`x·(1/x)` and `1`, `log x`
  and `log |x|`, `√x²` as `(√x)^2` and `x`, `0·log x` and `0`, `exp(log x)` and `x`), another value, a cube root for a
  square root, a negative radicand.
- **Reach,** on the 1,744 inputs of the corpus and the hand-picked list, of the 259 answers whose route hands over a
  tree and whose text reads back to one tree: strictly the same 71 (one by `sameY`), `looseSame` 184, neither 4
  (`sinh(x)`, `x*sinh(x)`, `cosh(x)^2`: the route's tree is in exponentials; the curve `y^5 + y = x`: its numbers are
  written differently). 26 further inputs ran out of the measurement's 60 s.
- **Limit on its use (the lead, at signature):** `looseSame` says nothing about points where a formula is undefined. The
  answers with `⌊·⌋` claim "every real x, taking the limit where tan(x/2) is undefined", so for those the route's formula
  and the shown one must be strictly the same tree.
- **The hyperbolic answers** (`sinh(x)`, `x*sinh(x)`, `cosh(x)^2`) don't need it: `checkA` accepts them, and
  `definedEverywhere` proves the formula and the integrand defined at every real point.
- **Statement check:** both statements and the definitions' equations are in `Test/Adr78Statements.lean`, with 12 more
  negative controls in `scripts/test_adr78_statements.py` (its logic is unchanged).

## 17. Carrying a claim with limits over (2026-12-24; SIGNED)

`Risch/Display/LooseLim.lean`: `looseSame_limit` (the same limits, through points where defined), `AntiderivLim env a f I`
(an antiderivative of `f` on `I` that equals the formula where it is defined and its limit everywhere on `I`; the formula
may be undefined only at isolated points) and `looseSame_antiderivLim` (such a claim carries over). All three signed by
the lead 2026-12-24.

## 18. Formulas with `⌊·⌋` on the whole line (2026-12-24; SIGNED)

- **Why.** The whole-line routes' theorems are about functions built from their certificates; the tool's code builds the
  printed formula, and nothing proves that the two agree. Instead of proving that step, this section removes the need for
  it: the shown formula itself is checked.
- **`checkFloor`** (`Risch/Display/FloorLine.lean`; the lead's stop: 400 lines, 500 with root isolation; 458 used): the shown formula is `looseSame` as
  `S(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`; `checkA` accepts `S(tan(qx/2))` against the integrand; the limits of `S` at `±∞`
  (`endL`) differ by `P` (`checkA` on `x·(S(∞) − S(−∞))` against `P`); every condition of the integrand passes `condLine`.
- **`checkFloor_sound`:** then the integrand is defined at every real point, and `AntiderivLim env a f univ`.
- **Large constants** need no new theorem: `checkA` accepts them, and only the producer's list of primes was slow (it tried
  every number up to `n`; now trial division up to `2^16`). `condLine` proves "every real x" for `x² + c`.
- **Rule 9c.** Inputs of `checkFloor`: the shown formula and the integrand (problem data, read back from the text shown and
  typed); `S`, `P`, `q` and both sets of evidence are witnesses, and the theorem holds for any that pass.
- **The statement in full, with both definitions (signed by the lead 2026-12-24):**

```lean
theorem checkFloor_sound {a f S P : DExpr} {q : ℚ} {A : List DExpr} {B : List (Pol A.length)} {c : Cert A.length} {x₀ : ℚ}
    {pv : List ℚ} {A' : List DExpr} {B' : List (Pol A'.length)} {c' : Cert A'.length} {x₀' : ℚ} {pv' : List ℚ}
    (h : checkFloor a f S P q A B c x₀ pv A' B' c' x₀' pv' = true) (env : ℕ → ℝ) :
    (∀ t, f.DefinedAt env t) ∧ AntiderivLim env a (fun t => f.val env t) Set.univ

def checkFloor (a f S P : DExpr) (q : ℚ) (A : List DExpr) (B : List (Pol A.length)) (c : Cert A.length) (x₀ : ℚ)
    (pv : List ℚ) (A' : List DExpr) (B' : List (Pol A'.length)) (c' : Cert A'.length) (x₀' : ℚ) (pv' : List ℚ) : Bool :=
  decide (0 < q) && S.hasX && (csgn P).isSome && (defCond f).all condLine && looseSame (floorTree S P q) a &&
    checkA A B ⟨tanIn (tanT q) S, []⟩ f c x₀ pv &&
    match endL true S, endL false S with
    | some (.inl u), some (.inl v) => checkA A' B' ⟨.mul .x (.add u (.neg v)), []⟩ P c' x₀' pv'
    | _, _ => false

def condLine (c : Cond) : Bool := Risch.Analytic.ArcG0.condEverywhere c || match c with
  | .ne0 a => posL true a || (csgn a).isSome || (match rng a with | some (l, h) => 0 < l || h < 0 | none => false) ||
      ratLine false a
  | .pos a => posL true a || csgn a == some true || ratLine true a
  | _ => false
```

  The arguments before `h` are data only (the shown formula `a`, the integrand `f`, and the witnesses). The theorem has one
  hypothesis, `h`: the check accepts.
- **Rational functions of `x`, completely** (the lead's extension at signature): `condLine`'s last clause, `ratLine`, reads
  the divisor, or the argument of a logarithm or power, as a rational function and asks the library's verified root
  isolation (`Risch.Sturm.isolate`, theorem `isolate_spec`) whether its numerator has a real root. For an argument that must
  be positive, it also asks for a positive value at `0`; a continuous function without a zero keeps its sign.

```lean
def noZero (p : Poly ℚ) : Bool := p != 0 && (Risch.Sturm.isolate p).isEmpty

def ratLine (pos : Bool) (a : DExpr) : Bool := Plain a && match Risch.Analytic.ArcG0.evalR sVar 0 a with
  | some v => noZero v.num && (!pos || decide (0 < v.num.eval 0 * v.den.eval 0))
  | none => false
```

  `evalR_mul` in `Risch/Analytic/QI/DefinedAll.lean` is `nz_ne`'s proof cut in two; `nz_ne`'s statement is unchanged.
- **Not covered:** formulas with logarithms or a term in `x` besides `⌊·⌋`; an integrand whose definedness `condLine` does
  not see (`1/(1 + sin(x)^2)`): the next release.

## 19. For the next release (after Preview.4)

0. **First (the lead, 2026-12-24): an interval version of `condLine`.** `checkA` proves a formula "on each interval where the
   integrand and the formula shown are both defined"; naming the intervals ("on x < 0 and on x > 0" for `1/x`, "on
   x < −1, on −1 < x < 1 and on x > 1" for `1/(x^2-1)`) needs a proof that every condition holds on the whole of each.
   Preview.3 named them, but the route's theorem covers `log u` only where `u > 0`, so for a shown `log|u|` nothing proved
   the sentence where `u < 0`. Preview.4 therefore uses the general sentence. The verified root isolation behind `ratLine`
   (`isolate_spec`) finds the real roots of a rational condition; a condition holds on an interval between them. To cover:
   `log|u|`, divisors, and end points that are not rational; also conditions with `log`, such as `log x ≠ 0` for
   `1/(x*log(x))`, not only rational functions of `x` (the lead, 2026-12-24, passed on by tool-main).
1. **High on the list (the lead, 2026-12-24): quadratics with parameters by the sign of the discriminant.** For `1/(x^2+a)`
   and other quadratics with parameters, show the arctan form and the log form, each with its condition, and the
   degenerate values separately, instead of a sum over roots. For `1/(x^2+a)`: arctan for `a > 0`, log for `a < 0`, and
   `a = 0` on its own. In general, for `q = a·x² + b·x + c` and `Δ = b² − 4ac`:

   | condition | formula for `1/q` | `checkA` today |
   |---|---|---|
   | `Δ < 0` | `(2/√(−Δ))·arctan((2ax + b)/√(−Δ))` | accepts |
   | `Δ > 0`, `a ≠ 0` | `(1/√Δ)·log\|(2ax + b − √Δ)/(2ax + b + √Δ)\|` | accepts, given a sample point |
   | `Δ = 0`, `a ≠ 0` | `−2/(2ax + b)` | not tried |
   | `a = 0`, `b ≠ 0` | `(1/b)·log\|bx + c\|` | not tried |
   | `a = b = 0`, `c ≠ 0` | `x/c` | not tried |

   Probed 2026-12-24 on hand-written formulas, producer and `Proved.byA` together: both forms of `1/(x^2+a)`, the arctan
   form of `1/(a*x^2+b)` and of the general quadratic are accepted; wrong versions (the general arctan with `1/√(−Δ)`, the
   log for `1/(x^2+a)` upside down) are refused. The general log form is refused only because the producer's parameter
   samples (`Prod.point`) contain none with `Δ > 0`; with `a, b, c = 1, 3, 1` and `x = 0` the same evidence is accepted.
   So `checkA` needs no new statement for the first two rows. The work is the route that writes the forms, one answer with
   several conditions in the display, and more samples in `Prod.point`. To design: a condition is on parameters, so the
   sentence is per row; numerators of degree 1 and quadratics inside larger integrands follow the same split.
2. Formulas with `⌊·⌋` that also have logarithms or a separate term in `x` (§18).
3. "For every real x" where definedness needs more than `condLine` sees, such as `1/(1 + sin(x)^2)` (§18).
4. `arccos(2x + 1)` and `arccos(1 + 2x)` are different atoms to `checkA`; a certificate rule relating them would need a
   new proof. Preview.4 avoids it: the route checks the tree read back from its own text.
5. **Search only (the lead, 2026-12-24): `exp(2x)` and `exp(-x)` mixed with a root: found, a test is left to add.** The
   mixed-tower session's example, `y·e^(2x) + x·y·e^(−x)` with `y = √(x³ + 1)`, had no evidence at `0049705dd` (error
   `enc`), though each half alone did. On main since `22303d5f8` the search finds it and `Proved.byA` accepts; the same
   formula with the sign of the second term changed is refused. `22303d5f8` fixed a circular pair of rules, which gave the
   same error on `(exp(2x) + exp(−2x))/(exp(2x) − exp(−2x))`. To do: the example and its wrong version in
   `Test/Adr78Prod.lean`.
6. **The same input, always the same sentence (the lead, 2026-12-24).** The proof step after the routes is skipped once a run
   has taken 3/4 of its time limit (45 s of the default 60; `Tool/Main.lean` and `Tool/Run.lean`, `limitSecs * 750`), so
   the claim depends on the machine and its load. To look at:
   - whether counting steps can replace seconds. `checkA` already counts its own steps (`tick`); the routes and the search
     (`Prod.certify`) do not. The 60 s limit itself would still depend on the machine;
   - why `tan(2x)/cos(3x)` and `(sec(3x) + cos(2x))/cot(2x)` take 42 to 44 s (compiled, run alone, 2026-12-24, on
     `22303d5f8` and on `738b9c119`). Not profiled yet. In parallel runs both lose "exactly as shown" and say that an
     antiderivative is proved to exist. `csc(3x)·csc(2x)·sec(2x)·csc(2x)` takes 24 s and lost it once under load too.
7. **Open points of the Preview.4 reviews (the lead, 2026-12-24/25: next release).** Observed on `89e00e90e`; none is a false
   claim of a proof about the integrand on the screen.
   - *Formulas without a proved sentence:* cube roots (`∛x`), typed curves such as `y² = x` and `y³ = x + 1`, and arctan of a
     shifted or scaled argument (`arctan(x + 1)`, `arctan(x/2)`).
   - *Not answered:* exponentials that need a common root, without a trigonometric term (`exp(x/2) + exp(x/3)`; with
     `+ sin(x)` it is answered and proved); several `RootOf` in one integrand.
   - *LaTeX suggestions* can name another integrand: `2\frac{1}{x}` gives `21/x`, `x^\frac{1}{2}` gives `x^1/2`,
     `e^\frac{x}{2}` gives `e^x/2`, `\frac{x}{2}^{3}` gives `x/2^3`, `x^{2}\frac{1}{x+1}` gives `x^21/(x+1)`. Preview.3 does
     the same. A bracketing change is parked on branch `latex-brackets`.
   - *Texts:* the note under a sum with constants always says "roots α" (`1/(α^3+α+a) dα` sums over β); in ASCII `ℚ` is
     `?`, and the refusal of `Σ` says "sum"; the refusal sentence for a logarithm in an exponent has no brackets
     ("2^log(x) brings in …").
   - *Missing rows:* `checkArcIv_sound` (§22) has no lemma-map row and no row in `Test/Adr78Statements.lean`; only
     `Test/Adr78ArcInterval.lean` covers it (its axioms and its refusals). To add first after the release.
   - *Not covered by the analytic review:* the web page, and output in LaTeX.

## 20. A correction: `log|u|` answers said "exactly as shown" beyond the route's theorem (2026-12-24; merged with `final-claim-all`, `4f3c790c1`)

On `main` from ADR 0077 step B (`c504fb683`, 2026-12-24) to `final-claim-all`, the integrateExpr route set "Proved in Lean, exactly as
shown" itself for answers printed with `log|u|`, with its own set ("where …, taking the formula's limit at the isolated
points where a logarithm's argument is 0", named intervals, or a limit at a named point). Its theorem,
`integrateC_hasDerivAt_all` (`Risch/Analytic/Glue.lean`), is about the tree with `log u`, at points where `u > 0`
(analytic's finding); for `u < 0` nothing in it is about the formula shown. On the 1,681-input set this concerned 39
answers in which some `u` is negative on part of the stated set (checked numerically): the 30 with the limit phrase, and
9 with named intervals or a limit at a named point. In none of the 30 was a logarithm's argument 0 at a point where the
integrand is defined, so their limit phrase never applied. Since `final-claim-all` the route's tree is its theorem's
(`log u`), which never qualifies for a shown `log|u|` and never carries its set to it (`Test/Adr78FinalClaim.lean`);
these answers are proved by `checkA` on the shown formula, on each interval where the integrand and the formula shown
are both defined. Verdicts and formulas are unchanged. Preview.3 never made the claim: it said "Proved in Lean (--details
for the theorem)", its details named the checked form with `log u`, and its README says no printed formula is proved, so
the release notes need no correction.

## 21. The counts at Preview.4 (2026-12-24; `4f3c790c1`)

Measured with the compiled `certirisch` built from `b6abba819` (tree identical to the merge `4f3c790c1`), on the tool
sessions' own comparison set (not published):

- 1,681 inputs (the 1,666-input comparison set plus 15 parametric inputs): 1,263 integral answers, 1,239 of them
  "Proved in Lean, exactly as shown" (98.1%); `main` before the merge (`0754986dc`): 1,235.
- The 1,666-input comparison set alone: 1,252 integral answers, 1,229 "exactly as shown".
- Against `0754986dc`: no verdict and no formula changed; the claims check (`scripts/claims_corpus.py`) passes on all
  1,681 inputs; every changed sentence was approved by the lead (2026-12-24).

The README says "about 98% of the integral answers on our own test set of roughly 1,700 inputs" (the lead).

## 22. The printed interval of the arcsin and arccos answers (2026-12-24; statements SIGNED)

The lead, 2026-12-24, after the review found false sets computed by unproved code: one small proof for this release, at most
150 lines (`Risch/Display/ArcInterval.lean`, 150 lines; `Test/Adr78ArcInterval.lean`).

- **`checkArcIv α β cos e P w p q`** = `checkArc` (the route's checker), `arcEnds` (`p < q`, and `|αx + β| < 1` on all of
  `(p, q)`, by `posOn` at the ends), and `defIv` on the integrand and on the formula (every condition of `defCond` on all of
  `(p, q)`).
- **`checkArcIv_sound`:** if it accepts, then `p < q`, and at every `t` in `(p, q)`: `|αt + β| < 1`, the integrand and the
  formula are defined, and the formula has the integrand as its derivative.
- `p` and `q` are the caller's claim. Nothing depends on how they were computed. Zeros of rational functions are decided by
  `isolateIcc_spec`: exact, no tolerance, no decimal.
- **Measured** on 29 arcsin/arccos answers of the tool at `4f3c790c1`: 24 accepted on the interval the route prints. The
  other five have a point inside where the formula shown is undefined (`arcsin(x)+1/x`, `arcsin(x)/x^2`, ...): fallback.
- **Rule 9c:** `α, β, cos, w, p, q` and `P` are witnesses; `e` is the input. **Degenerate inputs (tests):** empty and
  reversed intervals, `α = 0`, an interval wider by `10⁻³⁰` on either side, a pole at `∛2·10⁻⁶`, `x/x` at `0`.
- `arcEnds_sound` alone gives the set of the not-elementary answers (`affine_notElementary_on` asks `|αx + β| < 1`).
- **Signed by the lead, 2026-12-24,** as printed, on the condition that `e` is the tree read back from the integrand on the
  screen, shown at the call site with a test. On main since `10dc5092a` (Preview.4's final claim). The test is `plantedArc`
  in `Test/NestedPowers.lean`: the run of `arcsin(x)` with `arcsin(2*x)` planted on the "Read as" line loses both the claim
  and its interval.
