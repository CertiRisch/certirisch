# The certirisch CLI over the corpus: mechanical checks and a newcomer read (2026-12-16)

An untrusted side check of ADR 0070's tool (the lead, 2026-12-16), documentation only. It has two parts:
1. a rerunnable harness that re-verifies every displayed antiderivative numerically and lints the outputs;
2. a newcomer read of a stratified sample of outputs by a Sonnet sub-agent.

To be rerun after each U-stage. The full stratified read (150–300 outputs) comes before launch, once U3–U6 are in.

## 1. The harness: `scripts/cli_corpus_check.py`

**Inputs:** 320 entries:
- `corpus/explog_expr_results.json`: 297 entries (257 Rubi, the rest constructed or hand-written);
- `corpus/rational.json`: 50 entries;
- `corpus/const_entries.json`: the entries with a string integrand.

**How each entry is checked:** the binary runs three ways (`--json`, the default text in UTF-8, the ASCII
fallback under `LANG=C`), each with a 120 s limit.
- **Numerical re-verification.** For every `integral` answer, the displayed antiderivative is differentiated
  numerically and compared with the integrand.
  - The displayed form is used: `log|u|` is read as `log(Abs(u))`, and `arctan` and `√` as themselves.
  - mpmath at 40 digits, with exact rationals; relative tolerance 10⁻²⁵.
  - The points come from rejection sampling inside the parsed "Holds" line, up to six per answer.
  - Every sampled point must also be one where the integrand is real and finite. If not, the "Holds" line is too
    permissive, and that counts as a failure.
  - Answers that contain a compact `Σ` are skipped.
- **Lints:**
  - jargon and development references in the default text;
  - non-ASCII bytes under the ASCII fallback;
  - always-true clauses in "Holds";
  - `;` separators outside parentheses;
  - exit codes (0 for `integral` and `notElementary`, 2 for `notAnswered`, in all three modes);
  - "Read as" fidelity: the ASCII echo is parsed by SymPy and must agree with the input numerically.

**Negative controls**, run first on every invocation; all were caught each time:
- a wrong antiderivative is rejected;
- a "Holds" line that admits x < 0 for `log x` is rejected;
- an always-true clause is flagged, and a genuine one is not;
- a jargon line is flagged;
- an unreadable "Holds" line is not accepted.

Honest controls pass: a right antiderivative, an honest half-line, and the interval form.

**Runs** (light jobs, two workers, about 25 minutes each):

| run | binary | integral | notElementary | notAnswered | timeout | re-verified | skipped (Σ) | failures | lints |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `56b4190f` | 168 | 50 | 100 | 2 | 112 | 8 | 48 | 0 |
| 2 | `56b4190f` | 168 | 50 | 100 | 2 | 156 | 8 | 4 | 9 |
| 3 | `56b4190f` | 168 | 50 | 100 | 2 | **160** | 8 | **0** | **0** |
| 4 | `a0b514c6` | 168 | 50 | 100 | 2 | **160** | 8 | **0** | **0** |
| 5 | `8959bea0` (exit codes 0/1/2/64, radicals, cosh/sinh) | 168 | 50 | 100 | 2 | **160** | 8 | **0** | **0** |

All failures in runs 1–2 were the harness's own:
- **Run 1:** the parser still expected the old "Holds for" sentence, so for 30 log inputs it sampled outside the
  domain. The other 18 failures were tolerance at double precision.
- **Run 2:** the four remaining mismatches agreed to 12 digits. SymPy showed F′ − f = 0 exactly for three of them
  (the fourth differed only inside `Abs`). The cause: `lambdify` printed an unevaluated `9/7` as a Python double,
  which capped the accuracy near 10⁻¹⁵ whatever mpmath's precision. The harness now evaluates the parse and makes
  the rationals exact. The nine `;` lints were the intended separator inside the "Holds" parenthetical; the lint
  now ignores parentheticals.

**The two time-outs** (more than 120 s, in all three modes): `G-Exc13` (degree 7 over degree 8) and `H-big2` (a
cubic with 27-digit coefficients). Whether the time is the library's or the tool's new factoring is not yet known.
It is recorded as open.

Outputs and per-entry records: `~/scratch/adr70/cli-corpus/run<N>/results.json` and `summary.md` (not committed).

## 2. The newcomer read (Sonnet sub-agent, 80 outputs)

**Sample:** 80 outputs from run 2, stratified over 64 shapes. A shape is the verdict plus the features shown
(|…|, arctan, Σ, the form of the "Holds" line, re-checked or rewritten), or the refusal's kind. Produced by
`~/scratch/adr70/cli-corpus/sample.py` with seed 7.

**Reader:** given the tutorial and the sample only, nothing run.

**Report:** copied below unchanged, preamble included (`scripts/extract_subagent_report.py`; the `--compare`
output is at the end of this note). The resolution table follows the report.

---

REPORT: newcomer read of certirisch tutorial.md + sample.md (80 outputs)

Format: title, severity, count (numbers), quotes, newcomer reaction, fix.

## A. Possible mathematical errors (check these first)

A1. #3, wrong-looking or sloppy form (misleading, possibly wrong display)
- Output: `∫ ((log(1·x⁻¹))^2)·(x^5)⁻¹ dx = −(1/4)·log(1/x)²/x⁴ + (1/8)·log(1/x)/x⁴ + −(1/32)/x⁴ + C`
- I differentiated it mentally and it looks right. log(1/x) = −log x, and the integral of log²x/x⁵ is a standard one.
- The condition reads "Holds for x ≠ 0 and x⁻¹ > 0 (C may differ on each interval)". That is the same as x > 0 and is confusingly stated. "x ≠ 0 and x⁻¹ > 0" is redundant, and "each interval" suggests several intervals when there is one.
- It also shows "+ −(1/32)/x⁴". See issue C1.
- Clearer: "Holds for x > 0."

A2. #12, the "Logs without |…|" note does not match the formula (confusing)
- The answer is `10log|log|x| + 3| − log|x| + C`. Every log has bars, yet the output says "Logs without |…| come from your integrand, and are used where it is defined." That sentence applies to nothing here.
- The earlier sentence says "keeps each logarithm real where its argument is negative". But log|x| with the condition x>0 doesn't need bars at all. A newcomer sees bars on a log of a positive quantity.
- The integrand has (7 − log x)/(x(log x + 3)). The answer 10 log|log x+3| − log x checks out (derivative: 10/(x(log x+3)) − 1/x = (7 − log x)/(x(log x+3))). So the math is right and the note is wrong.

A3. #13 and #75, the domain condition shown is not the real domain (misleading)
- #13: "Holds for exp(2x) + exp(x) + −1 ≠ 0 (C may differ on each interval)." The integrand is 1/(e^(2x) + e^x − 1). e^x is a positive function with a single root of e^(2x)+e^x−1, so there are two intervals. The phrase is right in spirit but is stated in terms of the formula, not in x.
- #75: "Holds for exp(2x) + −4 ≠ 0". A newcomer wants "x ≠ log 2".
- The tutorial gives explicit intervals for polynomial cases, so this is inconsistent with it. The "+ −4" form is also ugly (see C1).

A4. #78, the final note vs the domain (confusing)
- "Holds for x ≠ −1 and (1 + −x²)·(x² + 1)⁻¹ > 0". The log argument must be positive, so |x| < 1 and x ≠ −1. The first condition is therefore implied, and the real domain is (−1, 1). Yet the output says "C may differ on each interval", and the note "At x = 1 the formula is undefined but the integral is not; take the limit there" contradicts "holds only where the argument is > 0", because x = 1 is outside it.
- The formula also mixes `log((1 − x²)/(x² + 1))` with `log|x² − 1|`. That is fine mathematically but confusing.

A5. #7, #8, #9, #71, #72: the sum over roots, "Σ_{9α² − 18α + 10 = 0} α·log(...)" (confusing, possibly misleading)
- #7: both roots are complex, so the displayed formula is a complex-valued expression for a real integral. The output says "the complex ones pair up into a real function (written with arctan in a later version)". The answer as printed is not a real antiderivative a calculus student can use.
- The claim "Holds for every real x" next to a log of a complex-valued expression is hard to believe. The tutorial never explains the Σ form, root-sum notation, or "complex".
- #72: "Holds on x < 1.2599… and on x > 1.2599… (a root of x³ − 2; C may differ on each)". The integrand 1/(x³−2) is undefined at x = ∛2, so this is fine. But the form is `Σ_{108α³ − 1 = 0} α·log(x − 6α)`, which is not a closed form. For this standard integral a newcomer expects log|x−∛2|, an arctan and so on.
- #71: "Σ_{256α⁴ + 1 = 0} α·log(x + 4α)" for 1/(1+x⁴). A newcomer expects the textbook arctan/log form and cannot easily verify this.
- #8 is the odd one: "(1 real)" with 3 roots. The statement "Σ runs over the 3 roots ... (1 real)" is clear only to experts.
- Fix: fall back to showing the real form (arctan) or at least explain this notation in the tutorial and print "(complex-valued form; real form not yet implemented)".

## B. Large issues

B1. Unexplained or untruthful claim "Proved in Lean in the exact form shown by --details; the display here is an algebraic rewriting of it." (confusing, possibly misleading)
- Count: 26 outputs: 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 68, 69, 70, 71, 72, 74, 76, 77, 78, and others of that shape.
- A newcomer cannot tell what is proved: the displayed formula or something else. "algebraic rewriting" is vague, and it leaves open whether the displayed text is itself certified. The tutorial examples use the shorter "Proved in Lean (--details for the theorem)" and never explain the difference.
- Fix: one sentence, e.g. "The checked theorem has an equivalent, less tidy form; --details shows it."

B2. Opaque, over-long, unsimplified "Read as:" echo (cosmetic to confusing)
- Count: nearly all of the 80.
- Example #1: `Read as:  (exp(((−1))·(x)))·(((((2))·(exp(x)) + (1)))⁻¹)`. The echo repeats the whole generated input with doubled parentheses, "((1))", "((−1))", "x⁰", "(1)·x⁰" and so on. These inputs look machine-generated, so many readers will not type this. Still, the "Read as" line is meant to confirm the parse, and here it is no cleaner than the input.
- Then the full integrand is repeated again in the ∫ line (e.g. #7, #11, #76, which is hundreds of characters). The result line is almost unreadable.
- Fix: normalize and simplify the display ("x⁰" to 1, drop "((1))·", "(−1)·x" to "−x"), and print the integrand once.

B3. Not-answered messages describe a different thing than the input (misleading)
- Count: 16-19, 31-63, 79 (about 40 outputs). Text: "Not answered. (exp(x) + 1)^(1/3) is a square root or a fractional power."
- 1/3 and 1/4 powers are called "a square root", which is wrong, though it adds "or a fractional power". The #17 and #18 messages say "(exp(x) + 1)^(1/3) is a square root or a fractional power" and the same sentence for ^(1/4). It sounds like a verdict that the thing is a square root.
- Also, the user typed exp((1/3)*log(...)) in these generated cases, not a power. The tool quietly rewrote it as ^(1/3) without telling the user. For a human typist writing (exp(x)+1)^(1/3) this would be fine.
- The message gives a sub-expression but not what the user should do. Does the tool fail on the whole integral, or only because of that term? Examples: #34, #56, #59.
- "by this version yet" is vague. Is it a limit of the algorithm or a bug? Compare #63, "√x is a square root or a fractional power": it names √x, then restates that √x is a square root. Redundant to the point of silliness.
- Fix: "Not answered: the integrand contains √x. Roots of non-constant expressions are not supported yet." And say whether a version that supports them is planned.

B4. Exit code 2 with no way to distinguish categories, and the tutorial never explains exit codes (confusing)
- Count: every "Not answered" output (about 43: 16-63, 79, 80, ones I listed), versus 0 for both an integral and "not elementary" (#64).
- "not elementary" (a successful, proven result) and a normal answer both exit 0, while "Not answered" exits 2. That is defensible, but the tutorial doesn't say so.
- Fix: one line in the tutorial.

B5. Constants: "2^x" etc. (confusing, inconsistent)
- Count: 20-28, 80 (10 outputs). Message: "brings in the logarithm of a number (a power with a numeric base other than e, such as 2^x = e^(x·log 2), or a log of a number). This version cannot work with such constants yet."
- Very long and jargon-heavy ("logarithm of a number", "such constants"). The example in the message ("2^x") is exactly what it fails on, which is okay but then #25 "2^x" (the integrand is 2^x + 2^(−x)) is a plain textbook integral. A newcomer would be surprised that something this basic isn't handled, and the message doesn't say it is a limitation rather than a verdict.
- Inconsistent with #30: "The integrand contains e raised to a number, such as e^2." A different message for similar causes, and #29's "E is read as a symbolic constant" is a third.
- #28 says "4^x brings in the logarithm of a number" but the integrand also has 2^(−x). The message names only the first offender.
- #22: "2^log(7x + −8)": "+ −8" instead of "− 8" (see C1). #23 prints the same thing correctly as "2^log(7x − 8)". Inconsistent between #22 and #23 for the same expression.

B6. #31 message mismatched to input (confusing)
- "The integrand has exponentials whose exponents are fractions of one another (such as e^(x/2) and e^x). This version cannot handle that yet." The input is exp(3x)/sqrt(16exp(2x)+25), which a user would call a square root of a sum, not "exponents that are fractions of one another". Compare #50 and #46, nearly identical-shaped integrals that are blamed on the square root. Inconsistent classification.

## C. Smaller issues

C1. Ugly sign printing: "+ −" (cosmetic)
- Count: 3 (#3, "+ −(1/32)/x⁴"), 13, 22, 35, 36, 37, 38, 39, 40, 42, 43, 44, 48, 49, 55, 60, 62 and 75, 67 and 78 ("+ −1/(x + 1)"), 74 and more: about 20.
- Examples: "√(1 + −exp(2x))", "exp(2x) + −4 ≠ 0", "Holds for exp(2x) + exp(x) + −1 ≠ 0". Mixed in #14 as "− (92/25)·log|x|" where the same output uses proper minus. Fix: print "a − b".

C2. Inconsistent number/product formatting (cosmetic)
- Mixed styles in one formula: "2log(exp(−x) + 2)" (juxtaposition, #1), "(1/2)·log|…|" (middle dot, with fraction), "−3log(x²+2) − 5sqrt(2)·arctan" (#69: "sqrt(2)" vs "√2" elsewhere in the same line), "(1/10)·√5·log". In #69 "5sqrt(2)" is ugly and is inconsistent with #11, #14 that print √.
- "2arctan(3x)" and "3x" are fine, but "2log" is hard to read and could be misread as a variable "2log".
- "x^x" appears in #2 while other outputs use superscripts "x²".
- "−(1/4)·log(1/x)²/x⁴" in #3: log(1/x)² is ambiguous (is it log of (1/x)² or (log(1/x))²?). Prefer log²(1/x) or (log(1/x))².
- "−(1/2)/(log(x)² + 2log(x) + 1)" in #67: not simplified to −1/(2(log x + 1)²), but the integrand was (log x+1)^−3/x, so fine mathematically. The tool expands (log x+1)² unnecessarily, which is less readable.

C3. Result not simplified / odd structure (cosmetic)
- #65: `((1/2)·exp(x)⁴ + 2x·exp(x)² − 1/2)/exp(x)²` instead of (1/2)e^(2x) + 2x − (1/2)e^(−2x). Fine mathematically but needlessly awkward.
- #74: "(1/6)·x²·log(3x + 1) + ((1/18)·x − (1/12)·x²) − (1/54)·log|x + 1/3| + C": superfluous parentheses, and log(3x+1) next to log|x + 1/3| (the two logs differ by a constant, so it's the same function up to C but looks inconsistent: why bars in one place and not the other?). The input was x·(1/3)·log(3x+1), whose answer is (1/6)x² log(3x+1) − ... , all fine.
- #10: log|x| and a rational part; fine.
- #14: the rational part "(−(18/5)·x − 7/5)/(x² + x)" is fine.
- #11 and #76: the formula contains "(x⁷ − x − 1 + (−x² − x)·√2)" with "(−x² − x)·√2" instead of "−(x² + x)√2". Hard to read.

C4. Domain/interval wording (confusing, cosmetic)
- #8, #11, #76: decimals "0.0490…", "x < 0.6791…" are truncated approximate roots with "…", without saying they are approximate roots or giving enough digits. "(the real roots of x¹⁴ − 2x⁸ …)" is correct but verbose.
- #76: "Holds for x ≠ −1.4142…, −0.8043…, ..." A newcomer can't tell whether 1.4142… is √2 (it is). The output also writes the same list twice (the Holds line and the |…| line).
- #11 "The |…| makes it real on both sides of x = 0.6791… and 1.3089…." This sentence is not needed.
- #73: "(a root of x³ − 5; C may differ on each)". Fine, but the statement "Holds on x < 1.7100… and on x > 1.7100…" is good.
- #2: "Holds on x > 0." Fine. #5: "Holds on x > 0." fine, though arctan(log x) requires only x>0, correct.
- #6: "Holds for x³ + x > 0." Equivalent to x > 0, but not simplified. A newcomer would prefer "x > 0".
- Same for #15 "x > 0 and x·log(3x)³ + x ≠ 0": the second condition is the denominator and equivalent to x>0 here (log(3x)³ + 1 ≠ 0). Inconsistent: #12 and #67 say "log(x) + 3 ≠ 0" / "log(x) + 1 ≠ 0", i.e. expressed differently for the same kind of condition (some in terms of the original denominator, some simplified).
- "(C may differ on each interval)" in #3, #9, #12, #13, #15, #67, #70, #75, #78 does not say which intervals. In #70 there is "x > 0 and x·log(7x)² + x·log(7x) + x ≠ 0": the second condition is always true for x > 0, so the output claims C may differ on intervals when there is only one. The same for #15 and #3 (single interval claimed to be many).

C5. The "|…|" explanation notes are noisy and inconsistent (confusing)
- Count: 10, 11, 12, 13, 14, 15, 73, 74, 75, 76, 77, 78 (12).
- Four different boilerplate lines vary between outputs: "The |…| makes it real on both sides of x = …", "The |…| keeps each logarithm real where its argument is negative.", "Logs without |…| come from your integrand, and are used where it is defined.", "The formula may be undefined at isolated points where a logarithm's argument is 0; take the limit there."
- #13/#75 say "take the limit" at isolated points, but the "Holds for … ≠ 0" line already excludes them. "undefined at isolated points ... take the limit there" is hard to parse for a calculus student ("take the limit" of an antiderivative?).
- #77: "log|x| ... log(x² + 4x + 6)", no bars on the second because it's positive, but there is no hint of why one has bars and the other not (except for the unexplained note "Logs without |…| come from your integrand" which appears elsewhere but not here).
- #73's note "The |…| makes it real on both sides of x = 1.7100…" is fine.

C6. Echo of input different from what was typed (cosmetic)
- #20: input `2**(1/x)/x**2`, printed as `2^(1/x)/x²`: nice. But `**` is not mentioned in the tutorial, which only shows `^`. A newcomer would not know both are allowed.
- Tutorial: variable switch "t^2 dt". Fine. #29 hint: "for another variable, add dE at the end" is confusing because "dE" looks like a variable named E. Fine, but E is read as a constant, "-x**E": the user may have meant e (Euler); the message "E is read as a symbolic constant (a letter standing for an unknown number)" is accurate but unhelpful: it doesn't say how to write e or that the tool probably considers exp(1) unsupported. #30 says "e raised to a number is unsupported", so e^1 isn't available either.
- #29 lists "Examples that work:" which is helpful (a good feature) but used only once. #16-63 give none.

C7. #64, "not elementary" for x/(x + exp(x)) (reads well, but one worry)
- This is correct (a classic non-elementary case, nothing to fault). The message "proved, not a failed search" is a strong claim; fine.
- But "No formula built from x, numbers, + − × ÷, powers, roots, exp and log" lists "roots", while the tool refuses to handle roots (#16-63). So the claim "not elementary in terms including roots" is stronger than what the tool supports. Presumably proven over exp/log only. This is a potential misleading statement: the proof only covers elementary functions without roots/algebraic extensions, or the tool couldn't have verified roots. Same text appears in the tutorial for exp(x²). Mild; I flag it as misleading-in-principle (either it handles roots, in which case #16-63 contradict, or it does not, in which case the "No formula ... roots" claim is overbroad). Also it says "powers" while exp(x²) etc. Also logs of numbers (log 2) are unsupported (#20-28) though "numbers" are claimed in the sentence.

C8. Tutorial gaps relative to outputs (confusing)
- The tutorial never mentions: Σ over roots (#7, #8, #9, #71, #72), "Not answered" and its categories, exit codes, `**`, the `--details` command's content (referred to repeatedly but not shown), "Holds for ... ≠ 0" forms, the three different kinds of footer.
- The tutorial says "the answer ends in + C" but doesn't say what "C may differ on each interval" means for people who have never thought about it (examples don't explain). Actually the 1/(x²−1) example does give a short parenthetical. OK.
- Tutorial says "Holds for every real x" for x·exp(x). Fine.
- "elementary function" is defined in the tutorial (good).

## D. Inconsistencies between outputs

D1. Domain claims on #4 and #7: "Holds for every real x" for 1/(1+9x²) is right. #7 claims every real x with a log of a complex expression; see A5.
D2. #2: "Holds on x > 0" for (e^(2x ln x))(ln x + 1) exp(exp(x ln x)): correct (x^x requires x>0), answer (x^x − 1)·exp(x^x): derivative = x^x(ln x + 1)·exp(x^x)... let me check: d/dx[(x^x − 1)e^(x^x)] = x^x(ln x+1)e^(x^x) + (x^x−1)·x^x(ln x+1)e^(x^x) = x^x(ln x+1)e^(x^x)·x^x = x^(2x)(ln x+1)e^(x^x). Matches. Good.
D3. #1: answer `2log(exp(−x) + 2) − exp(−x)`: derivative = 2(−e^(−x))/(e^(−x)+2) + e^(−x) = e^(−x)(−2 + e^(−x) + 2)/(e^(−x)+2) = e^(−2x)/(e^(−x)+2) = e^(−x)/(1 + 2e^x). Integrand: e^(−x)/(2e^x+1). Matches. Good, though the log has no bars where e^(−x)+2 > 0, consistent.

## E. What reads well

- Basic layout: "Read as", then ∫ line, then "Holds ...", then "Proved in Lean". The structure is predictable and good.
- #64 and the tutorial's non-elementary message: clear, direct, says proved not searched.
- #29's "Examples that work:" line and "Hint:" line are helpful.
- Domain statements with explicit numeric breakpoints and "(C may differ on each)" (#8, #14, #66, #73) are informative and match the tutorial.
- Superscript/Unicode math (x², √2, ⁻¹) is generally readable.
- Short rational-function answers (#10, #66, #68: arctan(exp(x)), #5: arctan(log x)) are clean.
- Honest "Not answered" rather than a wrong answer, with the offending sub-expression named (#16-63): the sub-expression naming is useful when it is unambiguous.
- Every answer I checked by differentiation (#1, #2, #12, #3) was correct. I found no output that is mathematically wrong. The worries are all presentation (A1-A5, C7) and notation (the complex Σ form).

Counts are approximate where I said "and others". Repetitive "Not answered" outputs (about 43) account for most of the sample; those are only 3 message templates (fractional powers, constants such as 2^x, plus #29, #30, #31 one-offs).

---

## Resolution of the newcomer read

| item | resolution |
|---|---|
| A1, A4 (redundant or unsimplified domains from logarithms of rational functions, e.g. "x ≠ 0 and x⁻¹ > 0") | **open**: the domain of `log(p/q)` as a union of intervals (sign analysis on the real roots), so the "Holds" line names intervals there too |
| A2 (the bare-log line when every log has bars) | **fixed** `a0b514c6`: shown only when the printed answer has both kinds |
| A3 (conditions in `exp`, e.g. "exp(2x) + exp(x) − 1 ≠ 0") | **open**: solve them through `y = eˣ` (real roots in `y > 0`, then `x = log y`) |
| A5 (Σ forms) | by design until U3 for irreducible factors of degree ≥ 3 (the lead, 2026-12-16); quadratic factors are written out. `1/(1 + x⁴)`'s factor is an irreducible quartic |
| B1 (the "exact form shown by --details" wording) | the lead's wording (2026-12-16); kept until U3 makes display rewrites checked |
| B2 ("Read as" of machine-generated corpus inputs) | **open** (polish): the echo keeps the input's own parentheses (`((1))`); normalize literal clutter |
| B3 (fractional powers called "a square root") | **fixed** `a0b514c6` |
| B4, UT-2 3 (exit codes) | **open**: for the lead (below) |
| B5 (constants such as `2^x`) | the library's route does not take them (known); the message names the first offender only: **open** (minor) |
| B6 (`√(16e^(2x) + 25)` blamed on exponentials) | **open**: the culprit search should prefer the root |
| C1 (`+ −`) | **fixed** `a0b514c6` |
| C2 (`5sqrt(2)`, `2log`) | **fixed** `a0b514c6`; `log(1/x)²` ambiguity **open** |
| C3 (nested parentheses) | **fixed** `a0b514c6` (`a + (b − c)`); unsimplified shapes (expanded denominators, exp(x)² forms): **open**, U3/U4 polish |
| C4, C5 (approximate points, noisy notes) | partly addressed (tight lines); **open** for the clause-form fallbacks (A1, A3) |
| C6, C8 (tutorial gaps: `**`, Σ, exit codes, --details) | U9 (the tutorial) |
| C7 ("roots" in the not-elementary line) | **not a defect**: the library's `IsElementaryOver` (Risch/DifferentialAlgebra/Elementary.lean) includes algebraic extensions, so "no formula with … roots …" is what is proved, although the tool does not integrate roots yet |

## Provenance check (rule 10)

`python3 scripts/extract_subagent_report.py <transcript> --compare notes/findings/2026-12-16-cli-corpus-check.md`
printed: "notes/findings/2026-12-16-cli-corpus-check.md lines 81-221: identical to the agent's final message (141 lines)".

## Run 6 (2026-12-16, `adr70-u3` after U3b, the wrapping policy and the tmux check)

`scripts/cli_corpus_check.py .lake/build/bin/certirisch --jobs 6` (through `scripts/heavy_run.sh`): 320 inputs;
168 integral, 50 notElementary, 100 notAnswered, 2 timeouts (the same verdicts as run 5); integral answers
re-verified numerically: 161 ok, 7 skipped (a compact `Σ` left; one fewer than run 5, now written out by U3b);
0 lints; 0 inputs with failures. The first attempt stopped in the harness itself: its reader of wrapped text took a
line ending in an ellipsis (`1.0762...`) for the end of a sentence; `ended()` now treats a bare ellipsis as
continuing, and the number reader drops trailing dots (two new controls).
