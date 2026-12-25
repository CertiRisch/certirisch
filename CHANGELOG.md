# Changelog

Public previews of CertiRisch, newest first. Each preview is one push to the public repository; the tool shows its
version (`certirisch --version`, the REPL banner, `--json`'s `tool` field and the web page's footer). Versions follow
[SemVer](https://semver.org/): `3.0.0-preview.N` comes before the `3.0.0` release.

## 3.0.0-preview.4 (2026-12-25)

- **Printed formulas are proved in Lean.** "Proved in Lean, exactly as shown" now means what it says: the tool reads
  the integrand and the formula back from the finished text on the screen (Unicode and ASCII, each on its own), and a
  checker proved correct in Lean confirms that the formula's derivative is the integrand, on the set the sentence
  names. Reading the text is ordinary code: tested, not proved. Four checkers give this sentence: one for products,
  powers, roots, exp, log, trigonometric functions and arctan; one for formulas with ⌊·⌋, on the whole real line; one
  for arcsin and arccos, on their interval; and one for typed curves (`y where y⁵ + y = x`). On our own test set of
  about 1,700 inputs, about 98% of the integral answers carry it.
- **Every other formula says so plainly:** "This formula is not proved", and whether it was checked numerically at
  sample points. A few say instead that an elementary antiderivative is proved to exist.
- **The sets are exact.** "For every real x", "for −1 < x < 1", or "on each interval where the integrand and the formula
  shown are both defined": each comes from the checker's own theorem. Where a power is taken only for a positive base,
  the condition is in the sentence itself (`(a*x+b)^n`: "for a·x + b > 0, …").
- **New input:** `arcsin`, `arccos` (also `asin`, `sin⁻¹`, `acos`, `cos⁻¹`) of a linear argument, and `arctanh` (also
  `atanh`, `artanh`, `tanh⁻¹`), read as (1/2)(log(1 + u) − log(1 − u)) for |u| < 1.
- **Typed curves proved as printed:** `∫ y dx = (5/6)x·y − (1/3)y² + C, where y⁵ + y = x` is proved for every
  continuous real y(x) on the curve, on each interval where 5y⁴ + 1 ≠ 0 and both sides are defined. The proof checks a
  rational point of the curve, so the statement is not empty. The curve is printed with spaces (`y⁵ + y = x`).
- **One way to read every printed formula.** A fraction before a factor is bracketed (`(1/4)x²`, never `1/4x²`); an
  exponent after `^` is bracketed unless it is a single number or letter (`x^(n²)`, `x^(2³)`). On our test set, every
  printed formula reads the same in the tool's reader and in the other common convention.
- **Claims only about the integrand on the screen.** "Not elementary" and "an elementary antiderivative is proved to
  exist" are printed only when the integrand line on the screen reads back to the integrand the theorem is about;
  otherwise no result is claimed, and the text says so.
- **Stricter reading of differentials and curves.** A `dx` before `where` (or after a `RootOf` integrand) is read once;
  `dy`, a second `dx`, two different `RootOf`s in one integrand, and a `y` outside `RootOf` are refused with a sentence
  saying why.
- **Corrections.** Preview.3 read such inputs as something else and could say "proved" wrongly. For
  `RootOf(y^3-x-1)*RootOf(y^3-x-2)` it said that an elementary antiderivative is proved, but on the real branches this
  integrand is ∛((x + 1)(x + 2)), which has none. For `y dy where y^5+y=x` it printed
  `∫ y dy dx = (5/6)·x·y − (1/3)·y² + C, where y⁵+y=x` as proved in Lean. The same could happen for a `y` typed
  outside `RootOf`.
- **Fewer ways to misread or be misread.** `∫` is read only once, at the start (`∫ ∫ x^2` is refused); the LaTeX
  suggestion for `\frac{1}{2x}` is now `1/(2x)`, not `1/2x`; a sum over roots is written with a letter you haven't
  used (`b` in ASCII when the input has `a`); and `Σ` can't be used as a name.
- **Known gap: arctan of a shifted or scaled argument.** `∫ arctan(x) dx` is proved as printed, but for
  `arctan(x + 1)`, `arctan(2x + 1)`, `arctan(x/2)` and the like the checker does not yet accept the printed formula,
  so it says "This formula is not proved. It was checked numerically at sample points."
- **Known gap: powers with a numeric base other than e.** `2^x`, `2^(−x)` and the like are not answered (as in
  Preview.3): they bring in the logarithm of a number, which this version cannot work with yet.
- **Known gap: exponentials that need a common root,** such as `e^(x/2) + e^(x/3)`, are not answered yet (as in
  Preview.3).
- **Known gap: LaTeX input.** The tool only suggests a translation, and it can be wrong, for example when a number
  stands directly before a fraction (`2\frac{1}{x}` is suggested as `21/x`). Check it before accepting.
- **Known gap: arcsin and arccos in Chrome.** arcsin and arccos as input don't work in Chrome yet; they work in Firefox
  and in the command-line tool.
- **Known gap: cube roots.** A formula with `∛` (or `cbrt`) is not yet proved as printed; it says "This formula is not
  proved. It was checked numerically at sample points."

## 3.0.0-preview.3 (2026-12-21)

- **Fixed: a wrong printed formula.** `∫ (−cos 3x)⁰ dx` (and other trigonometric integrands equal to a constant,
  such as `sin(x)² + cos(x)²`) printed `x + (2/3)·arctan(tan(3x/2))`, whose derivative is 2, in Preview.2. The proof
  was right; a display step was not. Every printed formula is now checked, in the form shown, against the integrand.

- **Shorter notes under answers with roots.** Each fact once: what is proved and where (intervals with the same
  statement merged), that C may differ on each interval, and that a simplified display was checked numerically; the
  full statements are under `--details`. A `∛` input's curve is named with its own `∛`.
- **Fixed: one answer said more than was proved.** `∫ 1/(x·∛(x³ + 1)) dx` printed a formula found for the input written
  with `^(1/3)` and said it was a rewrite of the proved form. It now says that an elementary antiderivative is proved
  to exist and that this formula was checked numerically. Each printed answer now records where its formula comes
  from, and the wording follows from that.
- **The integration constant never clashes with the input:** `∫ C dC = (1/2)·C² + C₁` (ASCII `C1`).

- **Printed answers on 17 of 20 entries where FriCAS runs out of memory.** On 20 entries of Rubi's algebraic test
  suite (18 distinct integrands), FriCAS 1.3.11 runs out of memory at a 16 GB cap, within a 30-minute limit. This
  preview prints an antiderivative for 17 of them with `--time-limit 300` on our machine, and 15 at the default 60 s;
  Preview.2 printed 3. The integrals are proved in Lean; the printed formulas, all 17, are checked numerically. These
  20 were chosen because FriCAS fails on them; on the same suite, FriCAS also gives closed forms on many entries where
  this tool gives none.

- **Several radicals in one integrand** (C7b): decided when they combine into one radical. Most of the new answers
  are proofs that no elementary antiderivative exists, such as `∫ √(x² + 1)/√(1 − x²) dx`; integrals are printed in
  the input's own radicals, such as `∫ ∛x·√x dx = (6/11)·x·(√x·∛x) + C`. Of the 768 corpus entries with several
  radicals that no earlier route answers, 689 are decided (644 not elementary, 45 integral). Nested radicals, such as
  `√(x + √x)`, are not answered yet; radicals that depend on each other are refused with "simplify first".
  A root input that is not answered now says which kind it is: nested roots, roots together with exp or log, or
  several roots that do not combine into one (before: "Integrals with roots ... are not answered by this version yet").
- **What is proved, stated more precisely.** The README and `:about` now say that the tool's translation of the typed
  input into the library's input is tested but not yet proved, and that the theorems are about the library's form of
  the integrand; `:about` no longer says the trig route's printed formula is proved (it is the theorem's own form).

- **Fixed: the web pages right after an update.** After Preview.2's publish, a browser that had cached Preview.1's
  worker could pair it with the new page, and every answer became Preview.1's "looks like LaTeX" refusal until the
  cache expired (about 20 minutes). Now each page loads only its own release's files (content-hashed names), the
  previous release's files stay served for one release, and a page that meets another release's files says
  "CertiRisch has been updated. Please reload the page." instead of answering.

- **Input reads what "Read as" prints.** A typed curve can be written `r, where F` (with the comma, as "Read as" and
  the answers print it), so the "Read as" line pasted back is read as before. A `where` input the curve runs cannot
  take now says why (a root in `r`, or a curve that is not a polynomial equation), instead of "unexpected character".
- **New input: `∛` and `∜`.** `∛u` (also `cbrt(u)`) is the real cube root, `∛(−8) = −2`; `u^(1/3)` stays the
  principal root, defined for u > 0. "Read as" shows `∛` and says it is the real cube root. `∜u` is the fourth root,
  for u ≥ 0 (the same as `u^(1/4)`).

- **Answers to `∛` inputs are printed with `∛`:** `∫ ∛x dx = (3/4)·x·∛x`, checked numerically on both signs of the
  radicand. `∫ 1/(x·∛(x³ + 1)) dx`, proved before but not printed, now prints.
- **Clearer refusals.** `tan⁻¹(x)` (also `tan^-1(x)`) and `⌊x⌋` are refused with a plain reason instead of a parse
  error. Refusals for curves no longer say "Not answered." twice. The LaTeX hint suggests `∛(a)` for `\sqrt[3]{a}`.

- **The web pages' Back and Forward.** Each submitted integral is a history entry: Back returns to the previous
  integral and its answer (from this visit, without running it again) instead of leaving the site.

- **The web pages start loading CertiRisch at once.** The engine is downloaded and compiled as soon as the page
  opens, so an integral submitted a few seconds later is answered at once (71 ms instead of about 4 s on a 20 Mbps
  link, in a local measurement).

## 3.0.0-preview.2 (2026-12-19)

- **Fixed: wrong formulas for answers with symbolic constants in a variable other than x.** Preview.1 could display a
  wrong formula, marked "checked numerically", for such answers: `∫ t^a dt` showed `inv(a + 1)·exp((a + 1)·log(x))`,
  and `∫ y^x dy` (a constant named x) mixed up the constant and the variable. The check had passed on a different,
  correct form; the one shown had not been checked. Now `∫ t^a dt = t^(a + 1)/(a + 1)`, and any formula shown must
  itself pass the check, or the tool says the antiderivative is proved but not printed. Square roots and other roots
  in a variable other than x, proved but not printed in Preview.1 for the same reason, are now printed.
- **Not-elementary answers with symbolic constants** say so in the headline: "For symbolic n, ∫ x^n·exp(x) dx is not
  an elementary function.", and the note says what "symbolic" means (no polynomial relation over ℚ, such as n = π;
  particular values can differ). `--json` has `headline.qualifier = "symbolic"` and `headline.qualifier_text`.
- **Credit line** near the top of the README: the work CertiRisch is built on, and
  Bronstein's *Symbolic Integration I* (Springer, 2nd ed. 2005), which the transcendental algorithms follow.
- **Answers with symbolic constants** now say for which values they are proved: for example, `∫ 1/(x² + a²) dx` is
  "Proved for all parameter values with a ≠ 0; values with a = 0 are not covered by this proof." (ADR 0073's
  localization route, `Risch.Loc.loc_real`), instead of "for a treated as a symbol". The old wording stays where the
  check of the exclusions does not pass; answers that are not elementary keep their wording.
- **Two more example buttons on the web page:** "Lemniscate", ∫ dx/√(1 − x⁴), the lemniscate integral (proved not
  elementary; its story is in the tutorial), and "Abelian", the typed-curve syntax on a curve no single radical gives,
  `1/(3*y^2 + 1) where y^3 + y = x^3 + 1` (an elliptic integral of the first kind, proved not elementary).
- **Chebyshev's integral** as an example ("Chebyshev") on the web page; its story in the tutorial and the README:
  ∫ x/√(x⁴ + 10x² − 96x − 71) dx is elementary (a single logarithm), and (x + 1)/√(…), which adds an elliptic
  integral of the first kind, is proved not elementary.
- **Long formulas break where they read well**, at any width (the web page's measured width, the terminal's, or
  `--width N`): between terms of a sum, before `·` in a product, and inside `log|…|` or `√(…)` with the continuation
  lines aligned just inside the bracket; no line is wider than the width (the details too), so nothing scrolls
  sideways. On the web page the answer is laid out once, by the tool, at the width of the output box (re-measured
  on resize or rotation).
- **Share links** are written with `%20` for spaces; links with `+` still open correctly.
- `certirisch --width N`: wrap the text answer at N columns (20 to 100).
- The docs say that `sqrt(u)` and `u^(1/3)` mean the principal root, real only where u > 0.
- **Constant roots are evaluated:** `√0 = 0`, `√4 = 2`, `8^(1/3) = 2`, `(9/4)^(1/2) = 3/2` (so `∫ √0 dx = C`, `∫ √4 dx = 2x`);
  other constant roots (`√3`, `(−8)^(1/3)`) get a message about the root itself, not about a logarithm.
- **Messages name what you typed:** a radical of an expression that is 0 everywhere is named as typed (`√(x − x)`),
  never by an internal form such as `log(0)`.
- **Web page:** when an input is not answered, the page shows the message only, without `certirisch '…'` commands.
- **Web pages, the 60 s limit:** a run stopped while the algebraic-curve runs were working says so ("Stopped after 60 s
  while CertiRisch's algebraic-curve runs were working on this integral; some take longer. The command-line tool
  allows a longer time limit."), on the page and in the REPL; a time-limit message now stays until the next run
  instead of being replaced by "Ready.".
- **Algebraic integrands through the class runs** (ADR 0065 C7a): a single radical such as `x^2/(x^3+1)^(2/3)` or
  `1/(x^2+1)^(1/3)`, an integrand on a curve you give (`y/x where y^2 = x^3 - x`), and `RootOf(…)` (`x*RootOf(y^3 - x - 1)`)
  are now decided where the earlier routes did not answer: proved not elementary, or proved elementary, with the
  formula shown only after it is checked (some answers need a sum over the roots of a polynomial and are not printed
  yet). Where the root is not real on part of the line, the answer says on which intervals it holds. A curve that
  factors is refused with the factorization, multiplied back to check it; other curves of genus 1 or more are refused
  for now.
- **A per-run budget for those runs:** in the command-line tool they get 3/4 of `--time-limit` (45 s of the default
  60 s); a run that does not finish says so and suggests `--time-limit 300`. The web page has its own 60 s limit.
- **Trigonometric integrands whose multiples do not divide one another** are answered: `∫ sin(2x)·cos(3x) dx =
  (1/2)·cos(x) − (1/10)·cos(5x)`, `∫ cos(x/2)·cos(x/3) dx = 3·sin(x/6) + (3/5)·sin(5x/6)`. The substitution
  `t = tan(qx/2)` now takes q as the gcd of the multiples (ADR 0022 amendment T2-gcd), where it used to need one
  multiple dividing all the others.
- **Trigonometric integrands are always answered** when they are rational functions of sin, cos, tan, cot, sec and
  csc of nonzero rational multiples of x, with no radicals (ADR 0075 T0, proved in Lean: `routeTrig3_complete_T0`);
  some inputs can take longer than the time limit.
- **Faster checks of an answer's conditions:** the test that an expression stays positive was exponential on sums;
  `∫ sin(2x)²·cos(x) dx` took 85 s and now takes 0.1 s.
- **Exponentials with different multiples print in x:** `∫ exp(2x)·exp(3x) dx = (1/5)·exp(x)⁵`, and likewise
  `exp(2x) + exp(3x)` and `exp(3x)/(1 + exp(2x))`, where the display wrote `exp(log(exp(x)))` for `exp(x)`.

## 3.0.0-preview.1 (2026-12-19)

The first numbered preview; the first public commit (2026-12-18) showed `3.0.0-dev`.

- **In your browser:** a preview web page, <https://certirisch.github.io/>, and a REPL-style page,
  <https://certirisch.github.io/repl/>. The same tool compiled to WebAssembly, running on your machine; before each
  publication its answers are checked identical to the command-line tool's on the textbook benchmark and the tutorial.
- **Square roots and other radicals in the tool.** Integrands such as `√(1 − x²)`, `1/√(x² + 1)` or `√(x⁸ + 1)/x`
  are answered through the routed run, printed in textbook form, for example
  `∫ √(1 − x²) dx = (1/2)·x·√(1 − x²) + (1/2)·arcsin(x) + C`, with the printed formula checked numerically and the
  existence of the antiderivative proved. Square roots of polynomials of degree 3 or more are answered where a log
  certificate is found (`∫ 1/√(x³ + 1) dx` is proved not elementary). Where no printed form passes the checks, the
  tool says the antiderivative is proved to exist but is not printed.
- **Printed formulas as real functions:** a single real semantics for printed formulas
  (`Risch/Printed/Semantics.lean`), the ground for proving them end to end.
- Clearer refusals for inputs that need the algebraic milestones or the general-curve routes.
