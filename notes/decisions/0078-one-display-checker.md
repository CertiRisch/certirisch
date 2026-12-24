# ADR 0078: one display checker ("atoms with relations")

Status: **draft v2, not signed off; nothing is built in the library.** v1 was reviewed by a sub-agent (the checker) and by
tool-main (the printing side); v2 answers both (§12). Next: a top-level review of the frozen v2, then the lead's
signature. Not for Preview.4. Stop: 2,100 lines added (the lead, 2026-12-23); v2 needs more, see §10.
Owner: the analytic-model session (the lead, 2026-12-23). Files: `0078-draft/Draft.lean` (definitions, 465 lines),
`0078-draft/Proof.lean` (every statement proved, 1,024 lines; axioms `propext`, `Classical.choice`, `Quot.sound`),
`0078-draft/Tests.lean` (`TestsM.lean` is the same without its import line, for the harness), `0078-draft/Prod.lean`
(untrusted producer, scratch quality), `0078-draft/mutants.json`.

## 1. What it does

Given a printed answer `d` and an integrand `f` (both `DExpr`, ADR 0072), `checkA` decides that `d′ = f` wherever the
conditions `defCond` of `d` and of `f` hold. Those are the conditions for being defined, with two additions: `|u|` needs
`u ≠ 0` and `⌊u⌋` needs `u ∉ ℤ` (both are defined there, but not differentiable). The steps:

1. Differentiate the printed tree with `derivD` (ADR 0074, signed), so `log|u|` needs only `u`.
2. Write `derivD d − f` as a fraction of polynomials over ℚ in **atoms**: `x`, parameters, `π`, roots `u^r`, `exp u`,
   `log u`, `sin u`, `cos u`, `|u|`. An atom's value at `t` is the value of that formula.
3. A certificate adds **rules** `atom^L = fraction` one at a time. Each is checked, then used to keep numerators reduced.
4. Accept when the difference reduces to `0`.
5. Refuse at once if `y` occurs, or if a condition is false on plain numbers (`log(−1)`, `arcsin 2`).
6. Every product is charged to a budget of 200,000 units (terms times terms, weighted by coefficient length). When it is
   used up the answer is "no".

A second check, `pointAt`, shows that the claim is not empty: given a rational `x₀` and rational parameter values, it
encloses every condition's formula in an interval (ADR 0026's, with sine and cosine added) and sees that it holds.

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
- **Jumps.** `⌊·⌋` has derivative `0` off its jumps, and the conditions exclude the jumps. Nothing is said across one.
- **`notElementary`.** That claim is about all elementary functions, not one formula at a point. It keeps its anchors.
- **Somewhere to stand.** If the conditions hold nowhere, the statement is empty; hence `pointAt`.

## 3. Definitions for signature

| | definition | what it is |
|---|---|---|
| A-D1 | `same`, `sameC` | syntactic equality of formulas and conditions |
| A-D2 | `M`, `tick`, `demand`, `ofO`, `Pol`, `szP`, `mulP`, `pw`, `Fr`, `Rule`, `red`, `nf`, `fac`, `Fr.add` … | computations with a budget; fractions over the factor list `B`; reduction by rules; `fac` factors over `B` and multiplies out to check |
| A-D3 | `look`, `lookPow`, `at'` | which atom a formula is |
| A-D4 | `enc` | the encoding of `e` or `1/e` |
| A-D5 | `logOf` | the logarithm of `e^b` and `a^q` |
| A-D6 | `Cert` | the certificate: `done, root, pyth, abs, exps, pow, angle, logs, logExp, split` |
| A-D7 | `condsA`, `ratV`, `constV`, `okE`, `nn`, `logSum`, `monoE`, `angSum`, `angPol`, `argProd`, `sumOf` | conditions, their truth on plain numbers, visible nonnegativity, the steps' formulas |
| A-D8 | `stepR` | the rule a step adds; fails if its check does |
| A-D9 | `run` | the whole certificate, from any list of starting rules |
| A-D10 | `W`, `checkA` | the budget; the check |
| A-D11 | `encl`, `condAt`, `pointAt` (with `rnd`, `csI`, `hypI`, `expG`, `powG`) | the point |

## 4. Statements for signature (all proved in `Proof.lean`)

- **A-S0 `run_sound` (the core).** For every value of the parameters, every function `yb` read for `y`, every list of
  conditions that hold at `t`, and every list of starting rules true at `t`: if the run succeeds, the goal formula is `0`
  at `t`.
- **A-S1 `checkA_sound`.** If `checkA A B d f c = true`, then at every `t` where the conditions of `d` and of `f` hold, `d`
  has derivative `f` at `t`. For every value `env` of the parameters.
- **A-S2 `checkA_antiderivOn`.** The same on a set `I`, as `DForm.AntiderivOn` (the claim `checkR` and `checkT` give).
  Unlike `checkR_antiderivOn` it has no conditions from the witnesses.
- **A-S3 `pointAt_sound`.** If `pointAt x₀ pv d f = true`, the conditions of `d` and of `f` hold at `x₀` with the parameter
  values `pv`.

## 5. Rule 9c: witnesses and problem data

| input | kind |
|---|---|
| `d` (the printed tree), `f` (the integrand) | the problem: read back from the text shown and from the input |
| `A` (atoms) | witness; must be defined wherever `d` and `f` are (`okE`) |
| `B` (factors) | witness; any list is sound (`fac` multiplies out) |
| `c` (steps) | witness; carries indices, integers and the formulas `w` of `pow` and `split`, whose definedness is checked |
| `x₀`, `pv` (`pointAt`) | witness: a point; every condition is checked there |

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
| F9 | the conditions hold nowhere (an empty claim) | `pointAt_sound`, for a tool that asks for a point; `checkA` alone refuses only `y` and false conditions on plain numbers |
| F10 | a condition of the derivative not implied by the display's | `checkA_eq` with `derivD_conds` |
| F11 | an enclosure misses the value | `encl_mem`, `csI_mem` |
| F12 | the check does not end in reasonable time | not a matter of truth: the budget `W`; when it is used up `checkA` refuses, and `Yields.bind` shows no result escapes |

## 7. Tests, degenerate settings, mutations

`Tests.lean`: 20 groups, 170 `#guard`s, accepted cases next to refused ones. Degenerate rows, all machine-checked:
integrand `0` and constant answers; `0` and constants in `B`; `m = 0` in `pow`; unused undefined atoms; an undefined `w`;
`0/0`; `1/(x − x)`; `y`; false conditions on numbers; a rule that rewrites an atom to itself; huge exponents; a rule left
out; signs of roots; one-branch splits; parameters; points outside the domain, on its boundary, and too roughly known.

`python3 scripts/mutate_common.py notes/decisions/0078-draft/mutants.json`: 91 mutants (the reviewer's 35 among them), 88
caught, 3 equivalent with reasons in the file (M3, Q9, Q18), exit 0. One mutant is left out because it only makes the
tests run without end: removing the charge for a product.

## 8. Reach, measured through the Lean check

All 3,400 printed `integral` answers collected (the Rubi, bee, trig, exp/log, textbook and parametric samples), through
`checkA` and `pointAt` compiled, with the scratch producer:

| kind | answers | accepted |
|---|---|---|
| roots | 1,281 | 1,245 |
| trigonometric | 1,211 | 1,207 |
| with parameters (all kinds) | 399 | 392 |
| exp | 115 | 111 |
| rational | 114 | 114 |
| log | 64 | 60 |
| exp + log + roots | 47 | 18 |
| trig with exp or log | 67 | 67 |
| other mixtures | 20 | 13 |
| sums over roots | 80 | 0 |
| typed curves | 2 | 0 |
| **all** | **3,400** | **3,227** |

- **A point was found for all 3,227** (28 values of `x` tried, 6 lists of parameter values).
- **Budget:** half of the accepted answers use under 600 of the 200,000 units, 99% under 50,000, the largest 171,296. One
  right answer that v1 accepted runs out of budget. Time: median under 1 ms, 47 answers over 100 ms, 22.5 s in all.
- Of the 1,203 answers now described only as "exists near each point", 1,167 are accepted. `checkR` accepts 402 of them,
  and all 402 are accepted here.
- **Not accepted, 173:** 80 sums over roots and 2 typed curves (§10); 14 texts the scratch reader does not read; 73 the
  scratch producer found no certificate for; 4 over the 6 s limit of the run. In a numerical comparison the reviewer found
  no wrong answer among those v1 left with a remainder. v1 of this ADR said that 18 of them are right for one sign only;
  that was wrong (3 of the 18 are accepted, and `∫√((1−x)/(1+x))` has a certificate written by hand).
- **The 45 rational answers with parameters the numerical check refuses:** 27 are accepted as printed; 14 are refused
  because the printed text is wrong (missing parentheses) and accepted once regrouped; 4 are sums over roots. To be
  measured again after tool-main's fix of that printer.
- **Forgeries:** up to four sign changes, `d + x/1000` and `1.001·d`, each against the honest certificate replayed and
  against a new one: 12,945 refused. 19 accepted, all `1.001·0` for the integrand `0`, which is a right answer. 23 answers
  ran over the limit and have no completed forgery test.
- The corpus strings are read by the tool's reader extended with parameters. "Reads back exactly as printed" was not
  measured here.
- The counts by kind, "near each point" and `checkR` come from scratch scripts (`~/scratch/adr78/tab.py`, `run.py`).

## 9. The printing side (with tool-main's review)

- `d` must be the tree of the text shown, obtained by the tool's own read-back (`TrigProved.printsAsShown`), and `f` the
  tree of the input. For parameters the reader must number the names the same way in both; it has no parameters today.
- The check would be bundled like the others (`Tool/Proved.lean`), called nowhere else.
- The conditions are `defCond d` and `defCond f`: nothing else has to be printed. The sentence is "Proved in Lean, exactly
  as shown, on each interval where the integrand and the formula shown are both defined".
- Conditions on parameters alone (`a ≠ 0`) are those of `defCond` whose formula has no `x`; they go into "for all values
  of a with a ≠ 0". Mixed ones (`a·x + b ≠ 0`) stay in "where both are defined".
- A stronger proved claim (the whole line, a named interval) is never replaced by this one.
- `pointAt` would also serve the claims of `checkT`, `checkR` and `checkC`, which show no point today.

## 10. Cost, and what it can replace

The general form does not cost much more than the algebraic one. Encoding, reduction, `root`, `pow`, `split`, `abs` and
the soundness frame are common to both; the trigonometric, exponential, logarithmic and hyperbolic parts are, by a rough
count, a quarter of the checker's lines. So the draft is the general form.

- **`checkR`:** covered on all 402 answers it accepts today. **`checkT`:** the trigonometric row above. Neither inclusion
  is a theorem. Both checkers stay until the tool has run on the new one; retiring them is a later decision.
- **`checkC`:** its curves with `y = u^r` are covered. For a typed curve `F(x, y) = 0` the definitions and A-S0 need no
  change: `F` gives the starting rule, and the goal carries `y′ = −F_x/F_y` (test 19 does this for `y² = x`). Still to
  write: the derivative with `y′`, the rule from `F`, and the reading along branches.
- **`checkQ`:** not a case. It is a complete zero test in a tower and serves `notElementary`; this check is complete only
  as far as its producer finds the relations.
- **Not covered:** sums over roots (`RootSum` is outside `DExpr`), and `algRoot` constants (never equal to an atom).

**Size:** definitions and proofs 1,489 lines, tests 300, producer 340, wiring and statement check about 150: about 2,280,
over the stop of 2,100. The growth since v1 is the budget, the point and the review's tests.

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
