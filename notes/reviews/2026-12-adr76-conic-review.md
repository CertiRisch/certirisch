# ADR 0076 §18 (one root of a quadratic): adversarial review of the statement draft, 2026-12-23

A fresh sub-agent, asked to break the draft v1 (`DraftCQ.lean`, sha256 `98601862c783…`). It had the Lean files and a list of attacks, not the author's
conclusions, and was told not to read §18. It found no false statement and proved the three open ones with their text unchanged. The author
recompiled its file: seven theorems, the three standard axioms only.

**Provenance.** Saved with `scripts/extract_subagent_report.py` from a copy of the transcript without its `data-flow-records` entries, which the
script does not know (the script was not changed). Its `--compare` of the report's lines: identical (run before this sentence was added; "The report" to the end).

## Resolutions

| Finding | Resolution |
|---|---|
| M1 `arcsin(1/x)` never has an anchor | true of `fwdC` as reviewed, but not a limit of the method (the lead, 2026-12-24): the arctan argument was unreduced. Fixed by the amendment to CQ-D3 (§18.4, draft v3, awaits signature) |
| M2 the checks do not fix the sign of `r` | docstring; step B needs a proved check of `0 < r` on the interval printed, brought for signature |
| L1 "recomputed" was wrong | docstring corrected |
| L2 unused pairs shrink the claim | docstring; the producer lists only used pairs (step B) |
| L3 poles of `S` | docstring |
| L4 `log|…|` is not `Plain` | step B: §16's `fixLogs`, with a test on `x < −1` |
| L5 `old_*` rested on `sorry` | closed: the reviewer's proofs are in draft v2 |
| L6 `I` not an interval | docstring |

## The report


# Review of DraftCQ.lean (sha256 98601862…b340ca541, unmodified)

**Result: no false statement found, and there cannot be one.** I proved all three `sorry` statements with their text unchanged. `#print axioms` gives only propext, Classical.choice and Quot.sound for `conic_compose`, `conic_printed_on`, `conic_notElementary_on` and `old_notElementary_on`. A diff of draft against proved file shows that only the three lines ending in `by sorry` differ. The statements are therefore true as written. What is left to judge is what they cover and how they read.

Labels: **[Lean]** kernel-checked theorem; **[eval]** compiled `#eval`/`#guard`; **[read]** reading only.

## Verdict per statement
| Statement | Verdict | Basis |
|---|---|---|
| `conic_compose` | true | [Lean] proved. It uses only `checkRightC`. |
| `conic_printed_on` | true | [Lean] proved. It uses `checkCurveC`-free facts plus `checkRightC` and `checkRoots`. |
| `conic_notElementary_on` | true | [Lean] proved. It uses `checkCurveC`, `checkRightC` and `checkRoots`. |
| `conic_segOK` | proved in the draft, usable | [Lean] see Q5 |
| four `old_*` | same as the signed ones | [Lean] see Q5. In the draft they still rest on the sorries. |

The proofs adapt `ArcSound.lean`: about 330 lines of lemmas plus about 45 for `notElementary`.

## Q1. Attacks (all fail to break a statement)
- **q zero, constant or square, and constant X** [eval]: `checkConic` refuses q = 0, 4 (with Y = 2), 2, √x and `.param 0` on the witnesses tried. It also refuses X constant. The draft's guards cover q = 1 and q = x².
- **Reversed witness** [eval]: `X = s², Y = −s, S = −y` for q = x is accepted, and harmlessly so: σ is then negative and Y(σ) = √x > 0.
- **r = 0 or r = 1/0** [eval]: the pair (0, 0) passes `checkRoots`, but `ConicAt` asks `0 < 0`. The pair with r = `.inv (.rat 0)` is refused by `checkRoots`.
- **r using `.param 0`** [eval]: accepted, and consistent, because both the check and `e0` read it as 0. `.param 1` is refused.
- **Conflicting pairs (a, x) and (a, −x)** [Lean `conflict`]: `ConicAt` holds nowhere, so the statement is vacuous rather than false.
- **Other exponents and nested roots** [eval]: exponents 1/3, 1/4 and 2/2 (which reduces to 1), and √(1+√x), stay as `rpow` and fall outside `InQI`, so the route refuses. Exponent −7/2 is handled.
- **P or e undefined, |a| = 1, a log of a negative** [read, and used in the proofs]: excluded by `DefinedAt`.
- **`floor`, `abs`, `.y`** [read]: excluded by `Plain`.
- **I empty, J not open** [read]: harmless. Only the germ at x matters.

## Q2. "Defined here"
Every function has its hypothesis, and none is missing [Lean: the proofs go through].

| Function | Where it is assumed defined |
|---|---|
| q, S, X, Y, and a and r of every pair | `ConicAt` |
| e, P | separate hypotheses |
| u | not in the new statements; it is replaced by the pairs' a |
| g in `conic_compose` | `hg`, `hG` (g is a plain real function) |
| the integrand in s | derived |

- `DefinedAt` means what is needed: divisors are nonzero, bases of `rpow` and `log` are positive, and |a| < 1 for arcsin and arccos.
- `conic_compose` omits "Y defined at σ x" correctly, since Y does not occur in it.
- `conic_segOK`'s `hc` is redundant whenever `AdmQAt c g` is known [Lean `hc_of_adm`].

## Q3. Sign of r
It is handled everywhere, by the last clause of `ConicAt`: odd and negative powers, arcsin and arccos. The clause is needed:
- **Radicand x²(x²+1) with r = x**, e = x/√(x²(x²+1)), P = log(x+√(x²+1)): `checkQ` accepts [eval]. At x = −1, P is not an antiderivative of e [Lean `sign_needed`]. With r = −x the same P is refused and −P is accepted [eval].
- **Power −1/2**: same behaviour [eval].
- **q = 4 − x², a = x/2, r = −1/2**: `checkQ` accepts +arccos(x/2) for 1/√(4−x²) [eval], which has the wrong sign. `ConicAt` excludes it, since r < 0.

So `checkQ` and `checkRoots` alone prove nothing about signs. Any tool sentence must also establish 0 < r on the interval it names.

## Q4. Vacuity
Usable points, all [Lean]:

| q | Where `ConicAt` holds |
|---|---|
| x | every x > 0 (`c_x`) |
| x²+1, with radicand q·x² and r = −x | every x < 0 (`c_plus_neg`; its first pair is q itself with r = 1) |
| x²−1 | x = 2 and x = −2 (`c_minus`) |
| 4−x², with arc pair x/2, r = 1/2 | every x with x² < 4 (`c_4`) |

End to end [eval]:
- `checkQ` accepts correct formulas for 1/√x, √(1/x) (r = 1/x), exp √x, 1/√(x²+1), 1/√(4−x²) (as arcsin and as −arccos), 1/√(x²−1) (forms for both branches) and arccos(1/x). It refuses the wrong-sign variants tried for 1/√(x²+1) and arccos(1/x).
- `runQ` answers `notElementary` for exp(√x)/x, exp(x)/√x, arcsin(x/2)/x and sin(√(x²−1))/x (anchors 0, 2 and −2). It does not for the controls exp √x and arcsin(x/2).

## Q5. `conic_segOK`, `old_*`, definitions
- **`conic_segOK`** [Lean]: used successfully with x₀ an end of the domain (q = x, x₀ = 0, `seg_end`), with x₀ = x (`seg_self`; this forces σ x = c) and with x₀ > x (x₀ = 4, x = 1, `seg_back`).
- **`old_*`** [Lean, `with_reducible rfl` on the types]: `compose_sound`, `arc_printed_on`, `arc_notElementary_near` and `arc_notElementary_on` have the same types as `old_compose`, `old_printed_on`, `old_notElementary_near` and `old_notElementary_on`.
- **Definitions**: all are used. `checkLeft` inside `checkConic` is used by none of the proofs. It is harmless, and §16 has it too.

## Findings
No H findings.

**M1. arcsin(1/x) is never covered.** For the pair (1/x, r), `AdmQAt c (gOfC …)` is false for every anchor c, every parametrization and every r [Lean `acsc_never`, integrand arcsin(1/x)]. The anchor needs the arctan argument to be 0, and 1/X is never 0. So both main statements say nothing about ∫arcsin(1/x), although `checkRoots` accepts the pair and `ConicAt` can hold.
- arccos(1/x) works for x > 1 with c = 0 [eval].
- For x < −1, of the 12 anchors I tried only c = 0 is admissible [eval], and it is not reachable because X has a pole at s = −1 [read]. So that branch is uncovered too with `wMinus`.
- More generally, an arcsin argument needs a zero at a rational anchor that is reachable from x [read].
- This is incompleteness, not unsoundness. Fix: say it in the docstring or ADR, and make the tool refuse with a reason.

**M2. The three facts to state together are spread out.** `checkConic`, `checkRoots` and `checkQ` can all succeed for a false formula (Q3). Fix: in `checkRoots`' docstring add "does not fix the sign of r: both r and −r pass; `ConicAt` does". Plan a sound check of 0 < r on the claimed interval before the tool prints one, as `segAll` does for reachability.

**L1.** "The pairs are recomputed from `q`; `r` is a witness" is inaccurate. The whole pair (a, r) is supplied, and a is *checked* against q·r². Suggest: "(a, r) is a witness; a = q·r² (or 1 − a² = q·r²) is checked".

**L2.** `ConicAt` asks for every pair in the list, including pairs that e and P do not use. An unused or conflicting pair silently shrinks the claim, possibly to nothing. Fix: the producer should list only used pairs, or the docstring should say so.

**L3.** `ConicAt` excludes points where S has a pole inside the domain, and `conic_segOK` cannot cross them. This depends on the witness, not on the integrand. Worth one sentence.

**L4.** `Plain` has no `abs`, so P = log|x+√(x²−1)| is outside the statement. On x < −1 the form log(−(x+√(x²−1))) must be used, and it is accepted [eval]. `Tool/ArcRoute.lean` has a `fixLogs` step for this in §16; I did not check that it carries over.

**L5.** The header says the reductions are proved. In the draft, the `old_*` theorems depend on `sorryAx`, and the final `#print axioms` list omits them and the three main theorems. My proofs can be adopted to close this.

**L6.** `AntiderivOn … I` with I not an interval allows a different constant on each piece. `affine_printed_on` explains this; the CQ-S3 docstring should too.

## Negative controls
- `NegA.lean`: one wrong step in a proof is reported as an error.
- `NegB.lean`: weakening 0 < r to 0 ≤ r makes the proof fail. This shows that the proof uses the clause, not that the weakened statement is false.
- The evaluated checks include refused wrong formulas and `notElementary` controls, as listed above.

## Files (in /home/claude/scratch/review-conic/t/)
- `Proved.lean`: the draft with all three proofs, plus the type comparisons; compiles without errors.
- `Pts2.lean`: that plus all tests; exit 0, output in `Pts2.out`. `Pts.lean` is an earlier version with errors; ignore it.
- `NegA.lean`, `NegB.lean`: controls, meant to fail.
- `lemmas.txt`, `ne.txt`, `mk.py`: the proof pieces and the script that builds `Proved.lean`.

## Not checked
- The soundness of `checkQ`, `runQ`, `repOfK` and the other imported results: I relied on their existing proofs.
- That the end-to-end `checkQ`/`runQ` answers hold in the kernel (compiled evaluation only).
- Any tool code, producer or printed wording.
- Conics without a rational point over ℚ, such as √(3−x²).
- ADR section 18 and ~/scratch/qi/conic: not read, as instructed.

I changed no git checkout and sent no messages.

# Second round: the `red` amendment (draft v3, sha256 `56d47c5afaed…`), 2026-12-24

Same reviewer, asked by the lead's three points and more, after step A's code was first committed. Nothing false found.

**Provenance.** Saved with `scripts/extract_subagent_report.py` from the part of the transcript after the first report, without `data-flow-records`
entries (two reports in one transcript are ambiguous to the script, which was not changed).

| Finding | Resolution |
|---|---|
| M1 `1/0` in `red` passes every check and leaves no usable point | not false. The fix changes a signed definition: brought to the lead (`checkRoots` asks `evalR` to read the form) |
| L1 `ConicAt` covers every form in `red` | docstring |
| L2 `1/s` in the wrong-form guard tests nothing | replaced; and `fwdC` is shown unchanged by each wrong form |
| L3 the comment on round 1 | corrected |
| L4 arcsin and arccos of `1/x` in one integrand: no common anchor | step B refuses it with that reason |
| L5 no formula test for `arccos(1/x)` | added, both sides, with wrong ones |
| L6 `fwdC`'s docstring | "up to `argT`" |

## The second report


# Review 2: the `red` amendment (DraftCQ3.lean, sha256 56d47c5a…b1cab8e, unmodified)

**Verdict: not broken. No `red` list can make a statement false.** The file compiles, and every `#print axioms` line shows only propext, Classical.choice and Quot.sound. The text of `conic_compose`, `conic_printed_on` and `conic_notElementary_on` is unchanged from round 1 (diff). A bad `red` can only shrink a claim. In one case (M1) it shrinks it to nothing without any check failing.

Two of the lead's points have answers below: a **Lean proof** that arccos(1/x) on x < −1 is reachable from anchor 1 (question g), and a correction of what I said about that side in round 1.

Labels: **[Lean]** kernel-checked theorem; **[eval]** compiled `#eval`/`#guard`; **[read]** reading only.

## Answers

**a. Conflicting or irrelevant entries: never false, sometimes vacuous.**
- What is written is either the raw argument or a listed form with `sameV raw form = true` [Lean `argT_cases`].
- At every usable point, `fwdC` has the same value with any `red` as with `red = []` [Lean `red_same_value`]. This covers duplicates, order, one form matching several pairs, one form matching both arcsin and arccos, and forms matching e but not P.
- Order matters only for coverage: the first match is written. With `red = [s²·s⁻¹, s]` the anchor check refuses; with `[s, s²·s⁻¹]` the formula is accepted [eval].
- An irrelevant entry can empty the claim: see M1.

**b. A form undefined at σ(x): always excluded.** `ConicAt` asks every listed form to be defined there.
- *More poles than the raw argument*: the form `s(s − 1/2)/(s − 1/2)` passes `AdmQAt 0`, but `segAll` refuses it. `segCheck` accepts it on (−1/2, 1/2) and refuses it on (−1/2, 2) [eval]. It costs x = 5/4 and what lies beyond it from the anchor [read].
- *Fewer poles than the raw argument*: this is the purpose of `red`, and it is sound. The raw arccos argument is not reachable from anchor 1 on x < −1 [Lean `raw_unreach`], while the reduced one is [Lean `reach`].

**c. Equal only up to sign, constant or reciprocal: never written.** For −s, 2s, 1/s and s+1, `argT` returns the raw argument [eval], as `argT_cases` requires.

**d. `sameV` cannot say yes for two different real values** where both sides are defined at `e0`. That is the existing theorem `sameV_val`.
- `.param 0` in `red`: `s + .param 0` passes `checkRoots` and `sameV` (both read it as 0), and then `AdmQAt` refuses it, so there is no claim [eval].
- `.param 1`, π, |s|, exp s, `.y` and a square root are refused by `checkRoots` [eval].

**e. The meaning is unchanged.**
- With `red = []`, `fwdC` equals my round-1 version for **every** expression, every w and all `rad`, `arc` [Lean `fwd0_eq`].
- `checkRoots` and `ConicAt` reduce to the round-1 versions as well [Lean `roots0`, `conicAt0`].
- The conclusions do not mention `red`. A non-empty `red` only changes which hypotheses can be met.

**f. Tests are non-vacuous, with one weak element.** In the guard over `[−s, 2s, 1/s, s²]`, the entry `1/s` tests nothing: `AdmQAt 0` would refuse it even if it were written. The other three would pass if written, so they are real tests [eval]. See L2.

**g. Coverage of 1/x.**

| Integrand | Side | Witness, form, anchor | Usable | Reachable | Formula |
|---|---|---|---|---|---|
| arcsin(1/x) | x > 1 | `wR`, s, 0 | every x > 1 [Lean `wR_usable`] | `segAll` [eval] | accepted [eval] |
| arcsin(1/x) | x < −1 | `wL`, s, 0 | every x < −1 [Lean `usable_acsc`] | [Lean `reach_sin`] | accepted [eval] |
| arccos(1/x) | x > 1 | `wR`, (1−s)/(1+s), 1 | not proved for this form | `segCheck` on (−1, 2) [eval] | accepted [eval] |
| arccos(1/x) | x < −1 | `wL`, (1−s)/(1+s), 1 | every x < −1 [Lean `usable_acsec`] | **[Lean `reach`]** | accepted [eval] |

For arccos(1/x) on x < −1 (the lead's point 2):
- `sigL`: σ(x) = x + √(x²−1) lies in (−1, 0) [Lean].
- `reach`: `SegOK 1 (σ x) (gOfC …)` for every x < −1 [Lean], through `segCheck_sound` on (−1, 2). `reachNE` is the same for arccos(1/x)/x.
- `no_limit`: 1 is not in the closure of σ's values, for any base point x₀ ≤ −1, so `conic_segOK` cannot apply [Lean]. The lead is right about this.
- `arccos_left`: if `checkConic`, `checkRoots` and `checkQ` pass with anchor 1, then P = x·arccos(1/x) − log(−(x − √(x²−1))) is an antiderivative on x < −1 [Lean]. `arccos_left_dom` shows both functions are defined on all of x < −1 [Lean].
- Those three checks pass on this input [eval]. The +log variant and the x > 1 formula are both refused there [eval].
- arccos(1/x)/x: the run answers `notElementary` on x < −1 with anchor 1 [eval].

**Correction to round 1.** I said arccos(1/x) on x < −1 was uncovered with `wMinus`. That held only for the unreduced argument. With `red = [−s]`, anchor 0 and `segAll`, `wMinus` covers it too, and the formula is accepted [eval].

**Two pieces (the lead's point 3)** [read, except where noted]: each side needs its own (w, rs, P). The pairs differ in the sign of r, and the formulas differ. The x > 1 formula for arccos is refused on x < −1 [eval].

## Findings
No H findings.

**M1. A useless entry can empty the claim while every check passes.** Take `red = [s, 1/0]`, that is `[.x, .inv (.rat 0)]`.
- `checkRoots`, `chk` for ∫arcsin(1/x) and `isNE` for arcsin(1/x)/x all accept [eval].
- `ConicAt` is false at every x, for every q and w [Lean `red_vacuous`].
- The cause: `RatY` accepts `1/0`, although `evalR` refuses it.
- This is not a false claim. The risk is a tool that prints a claim from the checks without establishing `ConicAt`.
- Fix, either one: in `checkRoots`, replace `rs.red.all RatY` by `rs.red.all fun t => (evalR sVar 0 t).isSome`, which leaves only finitely many excluded points; or have `ConicAt` ask only for the forms actually written. The first is smaller, but it touches a signed definition, so it needs the lead's approval.

**L1.** `ConicAt`'s docstring says "every listed pair, used or not", but not that the same holds for every form in `red`. Add it.

**L2.** Replace `1/s` in the wrong-form guard, for example by `s + s²`, which has value 0 at 0 and so would pass if it were written. Better, test directly that `fwdC` is unchanged by a wrong form.

**L3.** The comment "the reviewer found none for x < −1" should say "for the unreduced argument with `wMinus`". With `wL`, even the unreduced argument passes `AdmQAt 1` [eval]; what it fails is reachability [Lean `raw_unreach`]. So the `AdmQAt` guard alone does not show why `red` is needed there; the `segCheck` guard does.

**L4.** arcsin(1/x) + arccos(1/x) in one integrand has no admissible anchor among the 9 tried, though each has one alone (0 and 1) [eval]. The reason is general: the first argument vanishes where a = 0, the second where a = 1 [read]. The tool should refuse with that reason.

**L5.** The draft has no formula test for arccos(1/x), only admissibility and `segCheck`. Mine can be copied: `PcR`, `PcL` and the wrong variant `PcLw`.

**L6.** `fwdC`'s docstring gives the raw arctan arguments as the result. It mentions `argT` only in the parenthesis; "up to `argT`" next to the formulas would be clearer.

## Negative controls
- `raw_unreach` is the control for `reach`.
- `args_nonempty` shows that `reach` is not about an empty list of arguments [Lean].
- Wrong formulas are refused, as listed above.
- An earlier run of my file with errors exited 1 and showed `sorryAx`, so failures are visible.

## Files (in /home/claude/scratch/review-conic/t2/)
- `A.lean`: the draft plus all my tests; exit 0, no `sorryAx`.
- `A.out`: its output.
- `mk.py`: builds `A.lean` from `DraftCQ3.lean`.

## Not checked
- `ConicAt` for arccos(1/x) on x > 1 with the form (1−s)/(1+s): only `wR` with the form s is proved.
- `checkQ` and `runQ` answers in the kernel: compiled evaluation only. The soundness of the imported results is taken from their own proofs.
- Any tool code, including how it would choose `red`, handle two pieces or word its answer.
- ADR section 18 and ~/scratch/qi/conic: not read.

I changed no git checkout, sent no messages and killed no processes.
