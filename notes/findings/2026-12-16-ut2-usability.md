# UT-1 re-run and UT-2: the second usability test of certirisch (2026-12-16)

## 1. UT-1's inputs, re-run after the fixes

**What was run:** the 50 inputs named in UT-1's report (`notes/findings/2026-12-16-ut1-usability.md`), on
`56b4190f`, with the default output. Each took 100–600 ms; the slowest was `1/(x*log(x))` at 612 ms.

**Per UT-1 item:**
- **A1–A4: fixed.**
  - "Proved in Lean (--details for the theorem)." appears only after the printed formula was read back and
    checked; otherwise the lead's wording for a rewritten display.
  - The theorem claims say what they state, and "sample point" became "witness point", explained.
  - The formula's own undefined points are named, or "defined at every point".
- **B5–B8: fixed.**
  - `1/(x^2-2)` gives `(1/4)·√2·log|(x − √2)/(x + √2)|`.
  - `1/(x^2+1)` gives `arctan(x)`.
  - `1/(x^5+x+1)` gives a log term, an arctan term and a `Σ` over the irreducible cubic, with integer
    coefficients.
- **C9–C12: fixed.** Always-true conditions are gone, `x·log x` reads as "x > 0, x ≠ 1", the actual intervals are
  named, and the irrational point −0.7549… is located.
- **C13 (`(x−1)/(x−1)`, a removable singularity): open.**
- **D14, D16: fixed.** `foo`, `help` and `xy` are refused with suggestions; `x dy` is worded for x.
- **D15: partly fixed.** "Read as" shows the parse, but cosh is still answered in exponential form (open).
- **D17 (parse-error positions): open.**
- **E18–E21: fixed.**
  - One verdict, `notAnswered`, with exit code 2.
  - `sqrt` is no longer advertised.
  - Reasons are phrased around the input (`2^x`, `√(exp(x))`, `1/(x − x)`).
  - The trig refusal says these integrals are coming soon.
- **F22–F23: fixed.** No ADR or stage references in the output, the JSON or the tutorial; JSON schema 2 with
  renamed fields.
- **G24–G27: fixed** (`= C`, `exp(x)/(x + 1)`, `--version`, the tutorial's paragraphs).
- **G28: open** (`1/(x*log(x))` still takes 0.6 s).

Outputs: `~/scratch/adr70/ut1-rerun/out.txt` (not committed).

## 2. UT-2: a fresh session, a different persona

**The session:** a working physicist who uses Mathematica and SymPy daily, checks answers numerically, and
scripts with `--json` and exit codes. It had only the binary (built from `56b4190f`, copied to `~/scratch/ut2/`)
and `docs/tutorial.md`.

**Result:** 30 antiderivatives checked numerically, all correct to 10⁻²⁷, and every not-elementary verdict right.
It found several defects in the CLI's scripting surface.

The report is copied below unchanged, preamble included (`scripts/extract_subagent_report.py`; the `--compare`
output is at the end of this note). The resolution table follows the report.

---

## certirisch usability test (physicist persona), 2026-12-16

I used only `/home/claude/scratch/ut2/certirisch` (2.0.0+dev), its `tutorial.md`, and the tool's own output. I worked only in `/home/claude/scratch/ut2/`. Transcripts are in `run1.txt` to `run4.txt` there, and the check scripts are `chk/verify.py` and `chk/v2.py`.

### Numerical checks: no mismatches
I checked 30 printed antiderivatives with mpmath at 30 digits. For each one I differentiated the printed formula and compared it with the integrand at 2 to 5 points spread over every stated interval. Every result agreed to within 1e-27.

The 30 cases were:
- 1/(x³−1), (x+1)/(x²+2x+5), (3x²+2)/(x³+2x), x²e^−x, x·log²x, log(x²+1), 1/(x²+1)³, 1/(x log x)
- eˣ/(eˣ+1), x/(x²+1)², 1/(x²−1), x·eˣ/(x+1)², (x⁴+1)/(x²−4), 1/(eˣ+1), x³e^(x²), log²x
- 1/(x²+x+1), x/(x⁴−1), (2x+3)/(x²+3x+2)², x²/(x²+4), 1/(2x²+3), e^−x/(1+e^−x)², exp(2 log x)
- the root-sum answer for 1/(x⁴+1), which I evaluated with principal complex logs: it is real and continuous on ℝ
- x sinh x, cosh²x, tanh x, sinh x, eˣ·exp(eˣ), log(eˣ)

Every "not elementary" verdict I gave it matches what I know:
- exp(±x²), exp(−x²/2), eˣ/x, eˣ/x², 1/log x, log log x
- eˣ log x, e^−x log x, log x/(x+1), x eˣ/(1+x), exp(eˣ), x²e^(x²)
- e^(x²+x)(1+2x²): I hand-checked that this one leaves a ½·e^(x²+x) remainder.

### Wrong output and blockers for scripting
1. **`--format=ascii` fails on every answer that contains arctan, even when no root sum is printed.**
   - `certirisch --format=ascii '1/(x^2+1)'` prints "This answer contains sums over the roots of a polynomial, which the input syntax cannot express; run without --format to see it." and exits with rc=1.
   - The same happens for `log(x^2+1)`, `1/(x^3-1)` and `1/(x^2+1)^3`.
   - The normal output for these is plain `arctan(x)`, with no Σ, so the message is false as worded. The script-friendly mode is unusable for the most common physics integrals.
2. **`:as ascii` in the REPL contradicts itself.** After `1/(x^2+1)` it prints `arctan(x)` and then "(not readable back: this answer contains sums over the roots of a polynomial, which the input syntax cannot express)". I can see no root sum.
3. **Exit codes are inconsistent between modes, and `--help` does not document them.**
   - Plain and `--json`: integral 0, not elementary 0, not answered 2, parse error 2, usage error 2.
   - `--format=ascii`: integral 0, but not elementary, not answered and the arctan failure in item 1 all give 1.
   - With plain mode, a script cannot tell "integral" from "not elementary" by exit code. I expected three distinct codes, the same in every mode, and listed in `--help`.
4. **`LANG=C` turns ± into a ?.** `LANG=C certirisch '1/(x^2-1)'` prints "The |...| makes it real on both sides of x = ?1." The rest of the output falls back to ASCII correctly (`int`, `*`, `...`).
5. **Scientific notation is silently misread.**
   - `1e-3*x` → "Read as:  1e − 3x   (e is Euler's number, 2.718…)", then a refusal that talks about "e raised to a number, such as e^2".
   - `2e3*x` → "'e3' is not something this tool knows".
   - Physicists type 1e-3 constantly. I expected it to be read as 0.001, or refused with a clear "scientific notation not supported". Today it is saved only because e is refused; if e were ever accepted, this would give a wrong answer without warning. Decimals do work (`3.5*x` → `(7/4)·x²`).

### Confusing
6. **The proof wording for arctan answers is contradictory.**
   - Plain output says: "Proved in Lean in the exact form shown by --details; the display here is an algebraic rewriting of it."
   - `--details` then shows "checked form   arctan(x)", "re-checked     no: the printed formula was not checked again", and a certificate of "Σ_{4*α^2 + 1 = 0} α*log(x + 2*α)".
   - So the "exact form" is the certificate, but the row labelled "checked form" holds the unchecked rewriting.
   - In JSON, `antiderivative.rechecked` is false and `checked_form` is arctan(x). Caveat: "the printed answer is not re-checked by integrateC". That is jargon (what is integrateC?) and worrying to read.
7. **`1/(x^4+1)` and `1/(x^20+1)` give only root sums**, such as `Σ_{256α⁴ + 1 = 0} α·log(x + 4α)`, with the note "(written with arctan in a later version)".
   - The answers are correct, but a physicist cannot use them directly.
   - For x²⁰ the output has a 16th-degree polynomial with coefficients like 655360000000000000000.
8. **The number e is refused although the help lists it as reserved.**
   - `e*x`, `exp(1)*x` and `log(e)*x` all get "The integrand contains e raised to a number, such as e^2." There is no e² here, and log(e)·x is just x.
   - Meanwhile `e^x` and `exp(x+1)` (which equals e·eˣ) are answered.
   - `log(2)*x`, `2^x` and `pi*x` are also refused. These are routine constants for a physicist.
9. **Hyperbolic answers come back in exponential form.**
   - `sinh(x)` gives "((1/2)·exp(x)² + 1/2)/exp(x)". I expected cosh(x).
   - `sinh(x)*x` gives "(((1/2)·x − 1/2)·exp(x)² + ((1/2)·x + 1/2))/exp(x)". I expected x cosh x − sinh x.
   - The answers are correct but hard to read, and `exp(x)²` is shown rather than `exp(2x)`.
   - sinh, cosh and the other hyperbolic functions are accepted, but only `:help` says so; the tutorial and banner do not.
10. **`1/(x^2+1)^3` prints the denominator expanded**, as "((3/8)·x³ + (5/8)·x)/(x⁴ + 2x² + 1)". I expected it written as (x²+1)².
11. **The REPL tells you to use the command-line flag.** Every answer inside the REPL says "(--details for the theorem)" when it should say ":details". It still says this while `:details` is on and the details are already shown below.
12. **`:help` contradicts the output.** It says "log(…) without bars comes from a log in your integrand". But `(x+1)/(x^2+2*x+5)` gives `(1/2)·log(x² + 2x + 5)` and `exp(x)/(exp(x)+1)` gives `log(exp(x) + 1)`, both without bars and neither from the integrand. The arguments are positive, so the answers are fine; only the explanation is wrong.
13. **Jargon throughout `:about`, `--details` and the JSON** that a user cannot act on:
    - "the library: decides / this tool: not yet from typed input", "superelliptic and smooth plane curves", "the Schanuel boundary"
    - "an exp/log structure", "no elementary germ", "witness point", "route integrateExpr", Lean file paths
    - "read more: README: …" points to a README that is not shipped with the tool.
14. **The banner points to a file that is not shipped:** "New here? Try :tutorial, or read docs/tutorial.md". The tutorial sits next to the binary.
15. **A pasted answer cannot be read back.** Pasting the tool's own `(1/2)·log|x − 1| − …` gets "abs (the absolute value) is not supported as input yet". Pasting `(x − 1)·exp(x)` works, and Unicode − · ² are accepted.
16. **The JSON is usable but has gaps.**
    - stdout is clean, and the keys `verdict`, `antiderivative.text` and `holds` are easy to pick out.
    - `antiderivative.text` uses `log|x - 1|`, which neither SymPy nor certirisch itself parses.
    - The domain exists only as an English sentence (`holds`). There are no structured intervals or singular points.
    - Some keys appear only for some verdicts: `holds` and `antiderivative` are missing when the verdict is notElementary, and `read_as`/`parsed` are missing on a parse error.
    - `--format=ascii --json` silently ignores `--json`, and `--details --json` silently ignores `--details`.
17. **Refusal messages do not all end the same way.** Most end with "Examples that work: …". The `sqrt`, `log(2)` and `x^(-1/2)` refusals omit that line, and the REPL calls it "Examples to try:".
18. **`1/0` gives "1/(0) divides by 0"**, with stray parentheses.

### Cosmetic
19. `:help`, `:about` and long lines wrap in the middle of words at 110 columns, for example "points w|here u is 0".
20. `:version` echoes as "∫ CertiRisch 2.0.0+dev …", with a stray prompt glyph in front of the version line.
21. Multiplication dots are inconsistent: "2arctan(x)" and "2arctan((1/2)·x)" have none, while "(1/2)·log" has one.
22. The history file stores `!!` and `!99` literally rather than the commands they ran. `:history` lists the failed input `clear`.
23. The banner is a truecolor image made of half-block characters. In a 256-colour or monochrome terminal it is a large blob of ▀.

### What worked well
- All 30 answers I checked are numerically correct, and every non-elementary verdict is right.
- Domains are stated carefully and correctly, for example "Holds on 0 < x < 1 and on x > 1 (C may differ on each)".
- Refusals of unsupported input give specific reasons: sin, sqrt, abs, symbolic constants with a "dy" hint, log10 with "Did you mean log(x)?", i, pi.
- The parser is forgiving: `x exp(x)`, `2x`, `**`, `ln`, `exp x`, `∫x dx`, `x^2 dx`, `exp(x)dx`, Unicode `x²`, decimals, and variables other than x (`y^2`, `X^2`).
- In `--format=ascii`, notes go to stderr and the formula to stdout, which is a good design.
- The interactive mode was fine: Up-arrow history, `!n`, `!!`, a sensible "no input number 99" message, Ctrl-C returns to the prompt, `:q` and Ctrl-D exit with rc 0, and `:tutorial` steps through 4 examples.
- Terminal settings were unchanged after exit: `stty -a` before and after `:q` were identical, and echo worked.
- It is fast: about 30 ms for a simple input.

---

## Resolution of UT-2

| item | resolution |
|---|---|
| 1, 2 (`--format=ascii` and `:as ascii` blamed "sums over roots" for arctan answers) | **fixed** `a0b514c6` (the message names arctan) |
| 3 (exit codes differ between modes; integral and notElementary both 0) | **open**: a decision for the lead (below) |
| 4 (`±` became `?` under LANG=C) | **fixed** `a0b514c6` (`+/-`) |
| 5 (scientific notation `1e-3` misread) | **fixed** `a0b514c6`: read exactly as a power of ten (`1e-3` is 1/1000), never as Euler's number |
| 6 ("checked form" held the unchecked rewriting) | **fixed** `a0b514c6`: the certificate's own form; the caveat reworded |
| 7 (`1/(x⁴+1)` as Σ) | by design until U3 (irreducible quartic) |
| 8 (`e·x` refused as "e raised to a number, such as e^2") | **fixed** `a0b514c6` (names e as a constant); `log 2`, π: the library's route (known) |
| 9 (hyperbolic answers in exponential form), 10 (expanded denominators) | **open**: display polish |
| 11 ("--details" inside the REPL) | **fixed** `a0b514c6` (":details") |
| 12 (the `:help` claim about bare logs) | **fixed** `a0b514c6` |
| 13 (jargon in `:about`, `--details`, JSON) | `--details` and the JSON are the expert level by design; `:about`'s "read more: README" should point to shipped or online docs: **open**, at UP |
| 14 (banner points to `docs/tutorial.md`) | a development build prints the path; a release prints the tagged URL (§10). The pip package's layout is UP's: **open** |
| 15 (a pasted `log|…|` answer is not read back) | `abs` is not input until U11 (by design); `:as ascii` gives the readable form |
| 16 (JSON gaps: domain only as a sentence, keys missing per verdict, flags silently ignored) | **open**: structured intervals and points in the JSON; a fixed key set; refuse conflicting flags |
| 17 (refusals end differently) | **fixed** `a0b514c6`: every refusal but a question ends with the examples |
| 18 (`1/(0)`) | **fixed** `a0b514c6` |
| 19 (mid-word wraps) | the tool does not wrap long lines; the terminal does: **open** (wrap `:help`/`:about` to the width) |
| 20 (`:version` shows `∫`) | by design (the version line) |
| 21 (`2arctan`) | **fixed** `a0b514c6` |
| 22 (history stores `!!`) | **fixed** `a0b514c6`; failed inputs stay in `:history` by design |
| 23 (half-block banner in a 256-colour terminal) | the blocks are shown only with `COLORTERM=truecolor`/`24bit` (the session set it); not a defect |

## For the lead: exit codes (UT-2 item 3, the Sonnet read's B4)

Today:
- the default text and `--json` exit 0 for `integral` and `notElementary`, and 2 for `notAnswered`;
- `--format=ascii` exits 0 for `integral` and 1 otherwise.

UT-2 asks for three distinct codes, the same in every mode, and listed in `--help`. A proposal: 0 `integral`, 1
`notElementary`, 2 `notAnswered`, 64 usage error. This changes the meaning of 0 for `notElementary`. The lead's UT-1 triage (item E) asked only that refusals exit
nonzero.

## Provenance check (rule 10)

`python3 scripts/extract_subagent_report.py <transcript> --compare notes/findings/2026-12-16-ut2-usability.md`
printed: "notes/findings/2026-12-16-ut2-usability.md lines 51-137: identical to the agent's final message (87 lines)".
