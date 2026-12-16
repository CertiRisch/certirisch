# UT-1: the first usability test of `certirisch` (ADR 0070, 2026-12-16)

**What was tested:** the tool on branch `adr70-u2r` at `8720ac64`, i.e. U1, U2 and U2r. The binary was
`.lake/build/bin/certirisch` in `~/scratch/wt-adr70`, built at 04:11.

**How:** a fresh session given only `docs/tutorial.md` and the tool, playing a newcomer who knows calculus. It ran
about 60 inputs: one-shot calls with each flag, and a short session piped into the interactive prompt.

**Pass criterion:** no "why does it say that?" moments (ADR 0070 §9.1). UT-1 did not pass. The report is copied
below unchanged, as the lead pasted it.

**The lead's triage (2026-12-16).** Fix before launch, in this order:
- **A:** proof claims precise and consistent; "checked by Lean" only for what is checked; explain or rename
  "sample point"; name the excluded points or say "everywhere".
- **B:** real-root sums as explicit real logs; factor root polynomials over ℚ; never unexplained complex logs.
- **E:** one refusal category, with a nonzero exit code; don't advertise `sqrt` until the tool reaches it;
  refusal reasons phrased in terms of the input.
- **F:** no ADR or stage references anywhere user-facing, the tutorial included.

Then C, D and G as polish. Afterwards, re-run UT-1's inputs to confirm, then a fresh UT with a different persona.
How each item was resolved is recorded in ADR 0070's build log.

---

I tried about 60 inputs (far more than a dozen), all with `.lake/build/bin/certirisch` in `~/scratch/wt-adr70` (branch `adr70-u2r`, HEAD `8720ac64`, worktree still clean). I didn't rebuild: the binary dates from 04:11, about 20 s before the last code commit `bc0c120a`. I read only `docs/tutorial.md`, `--help` and `:help`, then ran one-off calls with each flag and piped a short session into the interactive prompt. Every call finished in under a second. Nothing in the repository changed; my helper script is at `/tmp/claude-1001/s/663285309903/scratchpad/run.sh`.

The answers I could check by hand were all mathematically right. What follows is everything that confused me, most serious first.

## A. Does "proof checked by Lean" mean what it says?

1. **`1/(x^2+1)`.** The normal output says "This answer comes with a proof checked by Lean". `--details` then says `checked: not re-checked (display only)`. For `1/(x^2-1)` the same field says the printed answer was "checked by Risch.Const.integrateC (sample point x = 3/2)". "Sample point" sounds like a numerical spot check. I couldn't tell which parts are proved and which are tested at one point.
2. **The printed answer is not the checked one.** The display shows `log|x − 1|`, but the "checked form" is `log(x − 1)`. A caveat explains the bars belong to a "real form" proved by a different theorem. So the headline answer is not the one the main theorem covers.
3. **The main theorem's wording.** It reads "the antiderivative is elementary in every exp/log structure in which the integrand is defined". It never says the derivative of the printed expression equals the integrand, which is what I want to hear. "exp/log structure" is never defined, and "even with new constants" (in the not-elementary theorem) is unexplained.
4. **"Equal to the real form off a closed discrete set".** For `1/(x^2-1)` on x > 1, I expected equality everywhere. I don't know what set is being excluded, or why.

## B. Sums over roots

5. **`1/(x^2-2)`** gives `sum over the roots a of a² − 1/8 = 0 of a·log(−4a + x)`. Both roots are real, and for x < √2 the argument of one log is negative. There are no bars and no log|u| note. Is this the complex logarithm? If so, C is a complex constant, which nothing says. The note promises "Writing it with arctan", but here the real form would use logs or artanh, not arctan.
6. **`1/(x^2-1)` vs `1/(x^2-2)`.** The first gets explicit log|…| terms; the second, almost the same integral, gets a root sum. Nothing explains why irrational roots change the form.
7. **`1/(x^5+x+1)`.** The root-sum polynomial of degree 5 is printed unfactored. I checked with sympy: it factors over ℚ as (21a² + 3a + 1)(161a³ − 23a² − 12a − 1), matching x⁵ + x + 1 = (x² + x + 1)(x³ − x² + 1). The log argument also has stray parentheses: `(x + (256/625))`.
8. **Which root sums are "checked"?** Root sums are exactly the case reported as "not re-checked" (item 1). That makes me trust these answers less, though the tool doesn't say so in the normal output.

## C. "Holds for" lines

9. **Conditions that are always true over ℝ:**
   * `x² + 1 ≠ 0`
   * `1 + exp(x) ≠ 0`
   * `exp(x) > 0` (for `log(exp(x))`)
   * `(1/2)·(exp(x) + exp(−x)) ≠ 0`
   * `x⁴ − x² + 1 ≠ 0`

   Printing them makes me look for a hidden exception that isn't there. They also bring along the note about points where the integrand is undefined, but there are no such points.
10. **Redundant or unsimplified conditions:**
    * `1/(x^3+1)`: "Holds for x ≠ −1; x³ + 1 ≠ 0". The second says the same as the first over ℝ.
    * `1/(x*log(x))`: "x > 0; x·log(x) ≠ 0". I'd expect "x > 0, x ≠ 1".
    * Some lines use a semicolon, others a comma ("x ≠ −1, 1"), and nothing says what the difference is.
11. **Points not named.** For `1/(x^5+x+1)` the only bad point is a single real root near −0.7549. The tool says "x⁵ + x + 1 ≠ 0" rather than locating it.
12. **The note about log without bars appears inconsistently.** "log(…) without bars comes from a log in your integrand" appears for `1/(x*log(x))` but not for `log(x)/x` or `log(-x)`, which have the same situation.
13. **`(x-1)/(x-1)`.** It gives "Holds for x ≠ 1" and says C may differ on each side. That's technically right, but surprising for a removable singularity.

## D. Reading the input

14. **Multi-letter names become the variable.** `foo` gives `∫ foo dfoo = (1/2)foo² + C`. Typing `help` (not `:help`) at the prompt gives `∫ help dhelp = (1/2)help² + C`. `xy` becomes one variable rather than x·y, although `2x` is read as a product. `:help` says "other letters are constants", but `y` on its own is integrated in y, while `x*y` treats y as a constant.
15. **"Read as" rewrites what I typed:**
    * `exp(x*log(x))*(1+log(x))` is shown as `x^x·(1 + log(x))`.
    * `cosh(x)` is shown as `(1/2)·(exp(x) + exp(−x))`, and its answer `((1/2)exp(x)² − (1/2))/exp(x)` is sinh written awkwardly.
    * `--details` for `sqrt(x)` shows "exact form exp((1/2)*log(x))".
16. **`x dy`** calls x "a symbolic constant (letters standing for unknown numbers, such as x)". That's odd wording for x.
17. **Parse errors don't point to a position**, e.g. "expected ')' at the end of the input".

## E. Refusals

18. **Two kinds of refusal, with different exit codes:**
    * "Not supported yet" (exit 2): `sin`, `pi`, `i`, `abs`, symbolic constants.
    * "Not answered" (exit 0): `sqrt`, `2^x`, `1/(x-x)`, `exp(x)^(1/2)`.

    I couldn't tell what the difference is. A script using the exit code would treat "Not answered" as success.
19. **Roots.** `sqrt(x)` says roots "need a part of the integrator that this tool cannot call yet". So the integrator can do roots but the tool can't reach it? Yet `:help` advertises `sqrt`/`√` as syntax, and the "not elementary" note counts roots as elementary. Even `sqrt(x)` itself isn't answered.
20. **Explanations that mention things I didn't type:**
    * `2^x` is refused because "this contains the logarithm of a number, such as log 2". I typed no log.
    * `exp(x)^(1/2)` is refused for "exponentials that are powers of a common one (such as e^(x/2) and e^x)". I typed only one exponential.
21. **`sin(x)`** is "not supported", and the not-elementary note leaves trig out of "elementary". A reader may wonder whether ∫ sin x dx counts as elementary for this tool.

## F. Internal language that leaks out

22. **Development jargon:**
    * The tutorial itself mentions "`Test/Adr70Tutorial.lean`" and "Stage U9 of ADR 0070".
    * `--details` and `--json` show: `route integrateExpr (ADR 0008)`, "(values: stage U7)", "(arctangent forms: ADR 0070 stage U3)", "report rootOverLog: the routed algebraic path (ADR 0070 stage U6)", `"tool": "certirisch (ADR 0070 U1)"`.
    * `verdict refused` is the internal name for "Not answered".
23. **Unexplained fields:**
    * In the certificate, `"v":"0"` appears for answers made only of logs, but holds the whole antiderivative for `log(x)/x`.
    * `"obligations": []`.
    * "the checked report holds (what it says is stated with the refusal)".

## G. Small things

24. `∫ 0 dx = 0 + C`; I'd expect just `C`.
25. `x*exp(x)/(1+x)^2` gives `1/(x + 1)·exp(x)`, which reads as 1/((x+1)·exp(x)). `exp(x)/(x + 1)` would be clearer.
26. `--version` prints a leading `∫` glyph.
27. In the `:tutorial` tour, example 3's text breaks mid-sentence ("…exp and log" / "has the right…"). The tutorial file's hard line wrap is carried into the output.
28. `1/(x*log(x))` took 0.7 s; every other input took about 0.1 s.

**Worked well:** `x*exp(x)`, `log(x)/x`, `1/x`, `x^-1`, `log(-x)` (with x < 0), `exp(1/x)/x^2`, `1/(exp(x)+1)`, `x^100`, `e^x`, `∫ ln(x) dx`, `t^2 dt`, and the not-elementary results for `exp(x^2)`, `exp(x)/x`, `1/log(x)`, `log(log(x))`, `exp(exp(x))`, `x^x`, `exp(x)*log(x)`, `x/(exp(x)+1)` and `log(x)/(x+1)`. Those not-elementary results are where the tool is most convincing.

The two things I'd fix first are the "proof checked by Lean" line next to "not re-checked (display only)" (A1), and the root sums with negative or complex log arguments and no explanation (B5).
