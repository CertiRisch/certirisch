# ADR 0078: one display checker ("atoms with relations")

Status: **draft v1, not signed off; nothing is built in the library.** Definitions and statements for the lead's
signature, after tool-main's review of the printing side (§9) and a fresh reviewer's attack. Not for Preview.4.
Owner: the analytic-model session (the lead, 2026-12-23). Files: `0078-draft/Draft.lean` (definitions, 332 lines),
`0078-draft/Proof.lean` (every statement proved; axioms `propext`, `Classical.choice`, `Quot.sound`),
`0078-draft/Tests.lean`, `0078-draft/Prod.lean` (untrusted producer, scratch quality), `0078-draft/mutants.json`.

## 1. What it does

Given a printed answer `d` and an integrand `f` (both `DExpr`, ADR 0072), `checkA` decides that `d′ = f` wherever `d` and
`f` are defined:

1. Differentiate the printed tree with `derivD` (ADR 0074, signed), so `log|u|` needs only `u`.
2. Write `derivD d − f` as a fraction of polynomials over ℚ in **atoms**: `x`, parameters, `π`, roots `u^r`, `exp u`,
   `log u`, `sin u`, `cos u`, `|u|`. An atom's value at `t` is the value of that formula.
3. A certificate adds **rules** `atom^L = fraction` one at a time. Each is checked, then used to keep numerators reduced.
4. Accept when the difference reduces to `0`.

Denominators are exponent lists over a list `B` of factors, so sums do not multiply denominators together.

## 2. Why it needs no anchor and no segment

Every step is an equality of real numbers at one point `t`. The proof uses only that the relations hold wherever the
atoms are defined. It never uses that the atoms are independent, that the relations are complete, or that the
expressions form a field. If the atoms satisfy a relation the certificate leaves out, the check may refuse a right
answer. It cannot accept a wrong one.

**`sin 2x` against `sin x`.** Treated as unrelated atoms, `(−cos² x)′ = sin 2x` is refused, though it is true. The rule
`sin 2x = 2 sin x cos x` (step `angle`, itself checked by comparing the arguments) makes it pass. So pointwise reading
does not fail there; without the rule it is only incomplete. In the script count, dropping combined arguments loses 929
answers.

**Where pointwise reading does run out:**

- **Signs.** `√(x²) = x` holds only for `x > 0`. The certificate proves both signs (`split`), or uses a visibly
  nonnegative form (`pow`, e.g. `√(x²) = |x|`), or the statement carries the assumption (`S`, a list of formulas assumed
  positive). Showing that such a formula is positive on an interval is an interval argument, outside this checker.
- **Jumps.** `⌊·⌋` has derivative `0` off its jumps, and the conditions exclude the jumps. Nothing is said across one.
- **`notElementary`.** That claim is about all elementary functions, not one formula at a point. It keeps its anchors.
- **Somewhere to stand.** If the conditions hold nowhere, the statement is empty (§6, F9).

## 3. Definitions for signature

| | definition | what it is |
|---|---|---|
| A-D1 | `same`, `sameC` | syntactic equality of formulas and conditions |
| A-D2 | `Pol`, `pw`, `fac`, `Fr`, `Rule`, `red`, `nf`, `Fr.add` … | fractions over the factor list `B`; reduction by rules; `fac` factors over `B` and multiplies out to check |
| A-D3 | `look`, `lookPow`, `at'` | which atom a formula is |
| A-D4 | `enc` | the encoding of `e` or `1/e` |
| A-D5 | `logOf` | the logarithm of `e^b` and `a^q` |
| A-D6 | `Cert` | the certificate: `done, root, pyth, abs, exps, pow, angle, logs, logExp, split` |
| A-D7 | `condsA`, `okE`, `nn`, `logSum`, `monoE`, `angSum`, `angPol`, `argProd`, `sumOf` | conditions, visible nonnegativity, the steps' formulas |
| A-D8 | `stepR` | the rule a step adds, or none if its check fails |
| A-D9 | `run` | the whole certificate |
| A-D10 | `checkA` | the check |

## 4. Statements for signature (all proved in `Proof.lean`)

- **A-S1 `checkA_sound`.** If `checkA A S B d f c = true`, then at every `t` where the conditions of `d` and of `f` hold
  and every formula of `S` is positive, `d` has derivative `f` at `t`. For every value `env` of the parameters.
- **A-S2 `checkA_antiderivOn`.** The same on a set `I`, as `DForm.AntiderivOn` (the claim `checkR` and `checkT` give).
  Unlike `checkR_antiderivOn` it has no conditions from the witnesses.

## 5. Rule 9c: witnesses and problem data

| input | kind |
|---|---|
| `d` (the printed tree), `f` (the integrand) | the problem: read back from the text shown and from the input |
| `A` (atoms) | witness; must be defined wherever `d` and `f` are (`okE`) |
| `B` (factors) | witness; any list is sound (`fac` multiplies out) |
| `c` (steps) | witness; carries indices, integers and the formulas `w` of `pow` and `split`, whose definedness is checked |
| `S` (assumed positive) | **appears in the statement.** A tool must print or prove it; the producer uses `[]` |

No polynomial, fraction, derivative or relation is supplied: the checker computes them all.

## 6. Failure sites

| # | failure site | excluded by |
|---|---|---|
| F1 | a denominator vanishes at `t` | `Good.inv`, `enc_good` |
| F2 | a wrong factorization over `B`, or `0` in `B` | `fac_spec` |
| F3 | a reduction changes the value | `Good.red1`, `ev_nfP`, `ev_pwN` |
| F4 | an atom undefined where `d` and `f` are defined (`√(−1)`, `log(−1)`) | `okE_sound` |
| F5 | a false rule | `stepR_sound` |
| F6 | the wrong sign of a root | `nn_sound`, `run_sound` |
| F7 | `(cos, sin)` of a combined angle | `rot_spec`, `angSum_spec` |
| F8 | logarithms combined with a wrong argument | `logArg_spec`, `argProd_spec` |
| F9 | the conditions hold nowhere (an empty claim) | `ex_point` shows one instance; **not excluded in general**: the tool must exhibit a point, as it must for `checkR` and `checkT` today |
| F10 | a condition of the derivative not implied by the display's | `checkA_eq` with `derivD_conds` |

## 7. Tests, degenerate settings, mutations

`Tests.lean`: 15 groups of `#guard`s, each accepted case next to a refused one. Degenerate rows, all machine-checked:
integrand `0` and constant answers; `0` and constants in `B`; `m = 0` in `pow`; unused undefined atoms; an undefined `w`;
`0/0`; a rule left out; signs of roots; one-branch splits; parameters.

`python3 scripts/mutate_common.py 0078-draft/mutants.json`: 27 mutants, 26 caught, 1 equivalent (M3: `part` is right by
construction; its check spares a proof). The first run had 8 survivors; each led to a new test, except M3.

## 8. Reach, measured through the Lean check

All 3,400 printed `integral` answers collected (the Rubi, bee, trig, exp/log, textbook and parametric samples), through
`checkA` compiled, with the scratch producer:

| kind | answers | accepted |
|---|---|---|
| roots | 1,281 | 1,244 |
| trigonometric | 1,211 | 1,208 |
| with parameters (all kinds) | 399 | 392 |
| exp | 115 | 112 |
| rational | 114 | 114 |
| log | 64 | 60 |
| exp + log + roots | 47 | 18 |
| trig with exp or log | 67 | 67 |
| other mixtures | 20 | 13 |
| sums over roots | 80 | 0 |
| typed curves | 2 | 0 |
| **all** | **3,400** | **3,228** |

- Median check time under 1 ms; 90% within 4 ms; the slowest about 1.7 s. The whole corpus takes about 20 s.
- Of the 1,203 answers now described only as "exists near each point", 1,166 are accepted. `checkR` accepts 402 of them,
  and all 402 are accepted here.
- Not accepted: 80 sums over roots and 2 typed curves (out of scope here, §10), 18 arcsin or similar answers right for
  one sign only, 9 over the 5 s limit, the rest mostly gaps in the scratch producer.
- **The 45 rational answers with parameters the numerical check refuses:** 27 are accepted as printed; 14 are refused
  because the printed text is wrong (missing parentheses) and accepted once regrouped; 4 are sums over roots.
- **Forgeries:** for each accepted answer, up to four sign changes, `d + x/1000` and `1.001·d`, both against the honest
  certificate replayed and against a new one: 12,922 refused. 19 accepted, all `1.001·0` for the integrand `0`, which is
  a right answer.
- The corpus strings are read by the tool's reader extended with parameters. "Reads back exactly as printed" is a
  separate test of the tool and was not measured here.

## 9. For tool-main's review (the printing side)

- `d` must be the tree of the text shown, and `f` the tree of the input. The check says nothing about another reading.
- The conditions are `defCond d` and `defCond f`: nothing more has to be printed.
- For answers with parameters the conditions on parameters (`a ≠ 0`) are among them and must be shown.
- A nonempty `S` must be printed ("for x > −1"). The producer returns `S = []`.
- The misprinted parametric denominators (§8) are refused, as they should be.

## 10. Cost, and what it can replace

The general form does not cost much more than the algebraic one. Encoding, reduction, `root`, `pow`, `split`, `abs` and
the soundness frame are common to both; the trigonometric, exponential, logarithmic and hyperbolic parts are, by a rough
count, a quarter of the lines. So the draft is the general form.

- **`checkR`:** covered on all 402 answers it accepts today. **`checkT`:** the trigonometric row above. Neither inclusion
  is a theorem. Both checkers stay until the tool has run on the new one; retiring them is a later decision.
- **`checkC`:** its curves with `y = u^r` are covered. A typed curve `F(x, y) = 0` is not: its `y` has a value only along
  a branch (`valY`). It could be added as one more rule and a reading along branches; not drafted here.
- **`checkQ`:** not a case. It is a complete zero test in a tower and serves `notElementary`; this check is complete only
  as far as its producer finds the relations.
- **Sums over roots:** `RootSum` is outside `DExpr`. Not covered.

Size if signed: about 1,130 lines of definitions and proofs, 170 of tests, 300 of producer, 150 of wiring and statement
check. **Proposed stop: 2,100 lines added.**

## 11. Order after signature

1. `Risch/Display/Atoms.lean` with the signed definitions and proofs, tests, statement check; gate.
2. The producer in `Tool/`, tried first for parametric answers (replacing the numerical refusal), then for the
   "exists near each point" answers; tool-main's wording. Gate, with the full comparison of old and new texts.
3. Only then a decision on retiring `checkR` and `checkT`.
