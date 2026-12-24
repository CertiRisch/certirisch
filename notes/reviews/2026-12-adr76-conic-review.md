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
