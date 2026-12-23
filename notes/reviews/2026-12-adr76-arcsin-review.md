# ADR 0076 §16 (arcsin/arccos): adversarial review, 2026-12-23

A fresh sub-agent (it had not seen the work, and was told not to read the ADR or the author's counterexample files), asked
by the lead to forge an accepted wrong answer or to meet the hypotheses while a conclusion fails. Checkout: c6800a17f;
`ArcAffine.lean` as of d36333eed was added while it ran.

**Provenance.** Saved with `scripts/extract_subagent_report.py`. The script refused the transcript as it was: two
`data-flow-records` entries (which connectors were listed; an artifact marker) have keys it does not know. They were
removed in a copy, the script was not changed. `--compare` of this note: (lines 34–174) "notes/reviews/2026-12-adr76-arcsin-review.md lines 34-174: identical to the agent's final message (141 lines)".

## Resolutions

| Finding | Resolution |
|---|---|
| F1 `checkQ` alone accepts `log|x|`, `floor x`, a parameter read as 0 | fixed: `checkArc` (AS-D5) holds every hypothesis in one check, `affine_printed_on` assumes only it, the tool calls only it. The rows are permanent tests. `fwd`, `sameV` (signed) unchanged |
| F2 the arctan relation across its pole | fixed by the same check (`segAll`); permanent test |
| F3 `segCheck` cannot discharge `SegOK` here | the route answers only for `u = αx + β` (ADR §16.4) |
| V1 arcsin(1/x) never admissible | not reached (`u` not linear; for linear `u` the anchor `u = 0`, or `u = 1` for arccos, always exists). Recorded in §16.4 |
| V2 arcsin with arccos never admissible | refused by the route; permanent test; the way out is recorded in §16.3 |
| V3 holes chosen by the witness | none for the linear witness: `wAff_usable` proves it usable on all of `|αx + β| < 1` |
| M1 `checkLeft` redundant | already recorded in §16; kept as signed |
| M2 `√(4 − 4x²)`, `√(x − x²)` not recognized | recorded as a limit (a new feature, not a fix) |
| M3 no end-to-end `notElementary` test | added |
| M4 cost at quadratic `u` | not reached (linear `u` only) |
| M5 no `elementary_arccos` | open: the statements do not need it |
| A1 a formula can jump inside the interval | the docstring says so; the printed sentence already claims only "every open interval where the integrand and the formula shown are both defined"; permanent test |
| A2 the claim can be empty | fixed in the tool: a logarithm's sign is chosen on the interval (or `(1/2)·log(a²)`), and a formula not defined where the integrand is, at 40 sample points, is not printed. Docstring and tests |
| A3 `segAll` is not "defined on the interval" | said in its docstring |
| A4 "near x; the strongest case is J = {x}" | said in the docstring of `affine_notElementary_on` |
| A5 the open interval | the sentence says `−1 < x < 1` |

## The report, verbatim

# Adversarial review: arcsin/arccos route (DraftArcsin, ArcProofs, ArcPoints, ArcElementary) and ArcAffine

**Verdict.**
- I found no counterexample to a proved theorem. The five main ArcProofs theorems I audited (`compose_sound`, `arc_printed`, `arc_printed_on`, `arc_notElementary_on`, `arc_notElementary_near`) depend only on propext, Classical.choice and Quot.sound.
- `checkParam` + `checkQ` **do accept wrong answers**. Only `Plain` and `SegOK` stop them, and both are separate hypotheses that no single executable check enforces (F1, F2).
- `affine_printed_on` is true but says less than a user would assume. Its set can be **empty** for a natural answer, and the accepted P can **jump by π at an interior point where the integrand is fine** (A1, A2).
- I did not get a false `notElementary` accepted.

All files are in `/home/claude/scratch/review-arcsin/`. "Lean" = I ran it. "Argued" = I did not.
Notation: x = `.x`, W1 = the circle witness, as = arcsin x, Pas = x·as + (1−x²)^(1/2).

## 1. Findings

### Wrong answers accepted by the executable checks (theorems not violated)

**F1 (high). Without `Plain`, `checkQ` accepts false formulas, including the printer's own `log|x|`.** Three separate leaks:

| Input (u = x, W1, anchor 0) | checkQ | Why |
|---|---|---|
| P = `log|x|`, e = 1/(x·√(1−x²)) | **true** | True derivative of P is 1/x. `fwd` ends in `| e => e`, so it leaves the `x` under `.abs` untransformed (read as s). `derivD (.log (.abs a))` then drops the `abs`, so `InQI`/`AdmQAt` never see it. |
| P = `floor x`, e = 0 | **true** | `derivD .floor = 0`. |
| e = `arcsin(x + .param 0)`, P = Pas | **true** | `evalR sVar 0` reads `.param 0` as 0, so `sameV (x+a) x` holds. Same for `rpow (1−x²+a) (1/2)` in P. |

- Ran: `E1.lean`, `C3.lean`. `Plain` is false for P in the first two rows and for e in the third.
- `checkParam (x + .param 0) W1` is also **true**, and the theorems then read the parameter as 0.
- The theorems are safe because they assume `Plain e` and `Plain P`. But the tests only check that `Plain` rejects `.sinh x` and `.y`; none shows that dropping `Plain` gives a wrong answer.
- *Fix:*
  - put `Plain e && Plain P` inside one exported check (say `checkArc u w e P q`) that wiring must call;
  - make `fwd` return `Option`, or map unhandled nodes to a refused node, instead of `| e => e`;
  - refuse `.param` in `sameV` and in `checkParam`'s u;
  - keep the three rows as permanent tests.

**F2 (high for wiring). `checkParam`, `checkQ`, `Plain`, `ParamAt` and definedness all hold, and P is still wrong; only `SegOK` excludes it.**
- Input: u = x, W1, anchor 0, e = arctan(2x√(1−x²)/(1−2x²)), P = 2·(x·arcsin x + √(1−x²)).
- `checkQ` is **true** with `intFirst = false` (`C2.lean`; with the other order the builder reports `logRoot`).
- At x = 4/5, e < 0 but P′ = 2·arcsin(4/5) > 0. Theorem `forged` in `C4.lean` (standard axioms) proves ParamAt ∧ e defined ∧ P defined ∧ ¬HasDerivAt P (e(4/5)) (4/5).
- The answer is right on |x| < 1/√2 and off by π beyond, where the arctan's argument has its pole. A user would expect it on (−1, 1).
- `segAll` refuses e's transform (Lean, `D1.lean`), so the affine theorem is protected.
- *Fix:* no answer without an executable check that discharges `SegOK`. Make this input a permanent test.

**F3 (medium). The library's existing `segCheck` cannot discharge `SegOK` here.** `segCheck 0 …` is false for `gOf x W1 (arcsin x)` on (−∞,1), (−1,1) and (−1/10,1/10), because it only handles linear divisors and T contains 1/(1+s²) (Lean, `C3.lean`). For non-affine u there is therefore no executable way to meet `hseg`; `segAll` fills this only for u = αx+β. *Fix:* say in the ADR that the route answers only for affine u until a general check exists.

### Misleading or vacuous statements

**V1 (medium). arcsin(1/x) is never admissible: proved for every witness and every anchor.**
- `arccsc_never` (`B4.lean`): `AdmQAt c (gOf (1/x) w (arcsin (1/x))) = false` for all w, c. The anchor needs u(X(c)) = 0 with X(c) finite.
- `checkParam (1/x) Wi` is true, so the parametrization passes and the theorems are then vacuous for this integrand.
- In general, arcsin(u) needs a finite rational point where u = 0, and arccos(u) needs one where u = 1.
- arccos(1/x) is admissible at c = 1. With my witness X = (1+s²)/(2s), the points x < −1 lie across X's pole at s = 0, so one witness covers one component (argued).
- *Fix:* state the rational-anchor requirement in the docstrings and in the user sentence.

**V2 (medium). arcsin(u) and arccos(u) together are never admissible: proved.** `both_never` (`B4.lean`) holds for every u, w and any anchor on the curve: the two arctan arguments would need u = 0 and Y = 0 at once. But the test `#guard InQI (fwd x W1 (.add as ac))` suggests support. *Fix:* add a guard that `AdmQAt` refuses it. Rewriting arccos u = π/2 − arcsin u would need `.pi`, which `Plain` and `InQI` both refuse.

**V3 (low). `ParamAt` can have holes chosen by the witness.** `wPole'` at 4/5 is the existing example. The result is a coverage gap, not a wrong answer.

### Minor
- **M1. Check 2 (`checkLeft`) looks redundant.** No soundness proof uses it. The forgery `wNeg`, listed as caught by check 2, is also refused by check 3 (Lean, `C1.lean`). Redundancy in general is argued only.
- **M2. Ordinary radicals are refused.** The base must equal 1−u² exactly. Refused (Lean): √(4−4x²); (1/(1−x²))^(1/2); √((1−x²)²); integer exponents written as `rpow`; √(x−x²) with u = 2x−1, although 1−u² = 4(x−x²).
- **M3. No end-to-end `notElementary` test in TestsArcsin.** I ran arcsin(x)/x with W1: `notElementary` (`C5.lean`). Add it.
- **M4. Cost.** `checkParam` for u = 1−2x² (degree-2 u) gave no answer within the 175 s limit (about 45 s of CPU in one run, on a loaded machine). Unreduced fractions are my guess at the cause.
- **M5. `elementary_arcsin` has no arccos counterpart**, though the claim is made for both.

## 2. ArcAffine: `segAll`, `affine_printed_on`, `affine_notElementary_on`

**A1 (high as wording). The accepted P can have a pole and a jump inside the interval where the integrand is fine.**
- Input: α=1, β=0, e = arcsin x − 1/(1+x²), **P = Pas + arctan(1/x)**.
- `checkParam`, `checkQ` and `segAll` are all **true** (`D1.lean`). `Plain` holds for both by its definition.
- e is defined at every |x| < 1, including 0 (`ej_def`). P minus the pole-free antiderivative Pas − arctan x is π/2 at x = 1/2 and −π/2 at x = −1/2 (`jump`, `D3.lean`). So evaluating P across 0 gives a definite integral wrong by π.
- Why `segAll` misses it: it reads `diffQ`, which contains `derivD P`, and `derivD (arctan a) = a′/(1+a²)` drops the arctan. So P's own arctan arguments are never listed. The theorem is still true because the set excludes 0.
- The docstring is literally correct ("at every x … where both are defined"), but nothing warns that the set can be disconnected with a different constant on each piece.
- *Fix:*
  - either also require `(segArgs (fwd P)).all defAll`, which I expect to refuse this input (not run);
  - or state "on each interval where P is defined; constants may differ between intervals".

  The first fix does not cover jumps that come only from exp, such as 1/(1+e^{1/x}), whose matching integrand is also accepted. There the integrand has a removable gap at the same point. So the wording is needed either way.

**A2 (high as wording). The theorem's set can be empty for an accepted, natural answer.**
- Input: e = arcsin x + 1/(x−2), **P = Pas + log(x−2)**. All three checks are **true**.
- e is defined on all of (−1,1), but P is defined nowhere there. `logset_empty` (`D3.lean`) proves the set is ∅, so an "accepted" answer carries no claim.
- P = Pas + log(−1) for e = arcsin x is accepted too, and is also defined nowhere.
- With e = arcsin x + 1/x, P = Pas + log x is accepted and covers only (0,1). The `log|x|` form is refused by `checkQ`.
- *Fix:* before printing, require P to be defined at a sample point of |αx+β| < 1 on each piece claimed, and print P's own domain with the answer. Have the producer choose log(2−x) here.

**A3. `segAll`, `defAll`, `nz`, `noRoot` mean what their docstrings say, for the listed arguments.**
- I found no accepted expression with an undefined trigonometric or arctan argument. `segAll_sound` is proved.
- It deliberately ignores divisors, logs and exp arguments outside trig/arctan: `1/(x−1/2)`, `log x` and `exp(1/x)` are accepted. That is enough for `SegOK`, but **`segAll` does not mean "defined on the interval"**. Say so in its docstring.
- It refuses harmless inputs because it wants every divisor to be k(1+s²)ʲ for *all* s: sin(1/(x+2)), cos(1/(x²+1)), sin(1/√(1−x²)), sin(log(x+2)), sin(tan x). These are incompleteness, not errors.

**A4. `affine_notElementary_on` against its docstring.**
- The condition F′ = e is asked only at real points near x, not on J. That is a weaker demand on F, so the non-existence is **stronger** than the docstring's "antiderivative on J".
- `ElementaryOn J F` pulls the other way: F must be analytic at *every* point of J. If J contains a pole of e, functions singular there are excluded for that reason alone. **J = {x} is the strongest instance**, and a larger J adds nothing.
- With a pole or branch point inside, the claim is about a neighbourhood of a good point x, and good points on one side suffice. It says nothing about points where e is undefined.
- *Fix:* add "near x; the strongest case is J = {x}" to this docstring.

**A5. Endpoints.** |αx+β| = 1 is excluded, correctly, but the user sentence should say the open interval.

## 3. Attack table

| Attack | Result |
|---|---|
| u = 3/5, 1, 0 (constant); u = 2x/(1+x²) (curve splits) | refused |
| X constant | refused |
| `.param` in X or Y; `.param 1` in S or u; `.pi·0` in S | refused |
| `.param 0` in u, in arcsin's argument, or in the radicand | **accepted** (F1) |
| Y → −Y | refused by checks 2 and 3 |
| `log|x|`, `floor x` as P | **checkQ accepts**, only `Plain` refuses (F1) |
| `.pi`, `.y`, `.param`, `abs`, hyperbolics, `floor` standing alone in e | outside `InQI` after `fwd` |
| Arctan relation across its pole, u = x, x = 4/5 | **checkQ accepts, P wrong**, SegOK excludes (F2) |
| Same relation at u = x/2 | wrongness at 6/5 proved (`not_antideriv`); checkQ did not finish |
| False `notElementary` from (cos(x+D)+cos x)/x, D the relation above | failed: `logRoot`; reordered variant did not finish |
| arcsin(1/x), any witness | never admissible (V1) |
| arcsin u + arccos u | never admissible (V2) |
| Two different arcsin arguments | not run; existing guard shows arcsin(2x) with u = x is outside `InQI` |
| Anchor c = 2 with Y(c) < 0, P = sin√(1−x²) | accepted, answer correct |
| u = ±1 | excluded by `ParamAt`/`DefinedAt` |
| Exponents 3/6, 6/4, −101/2 on 1−x² | transformed |
| (1−x²)^(7/2) against its derivative | accepted, correct |
| Exponents 1, 2/2, 1/4 | refused |
| Base x(1−x²)/x; e = x·arcsin x/x; P = x·Pas/x | accepted; 0 is excluded by `DefinedAt` |
| Several components (u = 1−2x², 4x³−3x) | `checkParam` for 1−2x² did not finish; 4x³−3x not completed |
| `SegOK` satisfiable for arcsin x, W1 | proved for all s (`seg_ok`) |
| **ArcAffine** | |
| (α,β) = (−1,0), (1,1), (1,5), (1, 999999/10⁶), α = 10⁻³, 10⁻¹², 10⁻³⁰ | `checkParam` true |
| α = 10³⁰, β = 7 (arccos witness) | true |
| α = 0 | refused |
| α = −7/3, β = −1/2, ∫arcsin; and with the wrong sign | accepted; wrong sign refused |
| Pole of P inside, e fine: arctan(1/x) | **accepted, jump π** (A1) |
| P undefined everywhere: log(x−2), log(−1) | **accepted, claim empty** (A2) |
| P with a removable pole: x·Pas/x | accepted; 0 excluded |
| Pole of e, P fine: e = x·arcsin x/x | accepted; 0 excluded. A true pole of e where P is defined is impossible (argued) |
| P = Pas + 1/(1+e^{1/x}) with matching e | accepted; jump at 0, both undefined there |
| arcsin x/x, arcsin x/(x−1/2), arccos x/x (pole inside) | `notElementary`, `AdmQAt` and `segAll` true; claim is local to good points |
| log x·arcsin x/x (branch point inside) | did not finish |
| `segAll` on sin(1/x), exp(sin(1/x)), log(sin(1/x)), sin(x·0⁻¹), sin((x−x)⁻¹), sin((1/x)⁰), sin(param) | all refused |

## 4. Not covered
- I did not audit the library beneath (`runQ`, `repOfK_sound`, `buildK`, `lowerQ_real`), nor the mathematics behind individual `notElementary` runs.
- No complete Lean instance of `arc_printed` with every hypothesis discharged. I tested the checks by evaluation and `SegOK` by proof.
- Anything marked "did not finish" above is open, not passed. The machine was loaded, and light jobs were often starved of CPU.
- I did not check how the tool words its answers.
- I changed no file in any checkout.
