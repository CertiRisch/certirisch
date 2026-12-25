import Tool.Display

/-!
# ADR 0070 U2r: the Unicode display and the ASCII fallback

`Display.uniMath` rewrites a printed formula in Unicode; `Display.asciiText` rewrites a whole output to ASCII
(amendment 3, "Output formats"; §13.1's decision on "Read as"). Pins for each rewrite, and the environment rule.

**Negative controls** (rule 9):
- the ASCII fallback never leaves a byte above 127: a character it does not know becomes `?`, not itself;
- a non-UTF-8 locale, `TERM=dumb`, and no locale at all give the ASCII fallback (fail closed);
- a rational exponent is not turned into a superscript (`x^(1/3)` stays), and `x^(-y)` is not either.
-/

open Risch.Tool.Display

-- Unicode
#guard uniMath "x^2 - 1" == "x² − 1"
#guard uniMath "1/(x^2 - 1)" == "1/(x² − 1)"
#guard uniMath "x^(-2)*sqrt(x)" == "x⁻²·√x"
#guard uniMath "(x - 1)*exp(x)" == "(x − 1)·exp(x)"
-- (rule 14, 2026-12-24: the one display rule writes a factor after a bracketed fraction without ·; was "(1/3)·t³" style)
#guard uniMath "(1/3)*t^3" == "(1/3)t³"   -- the `·` stays after a fraction (the lead, 2026-12-16)
#guard uniMath "2*x" == "2x"
#guard uniMath "2*(x + 1)" == "2·(x + 1)"
#guard uniMath "sqrt(x + 1)" == "√(x + 1)"
#guard uniMath "x^(1/3)" == "x^(1/3)"
#guard uniMath "x^(-y)" == "x^(−y)"
#guard uniMath "x^12" == "x¹²"
#guard uniMath "(1/2)*log|x - 1|" == "(1/2)·log|x − 1|"
#guard uniMath "(-1/2)*x" == "(−1/2)x"
#guard uniMath "8*α^3" == "8α³"
#guard asciiText "Σ_{8α³ − 1 = 0} α·log(x + α)" == "sum[8a^3 - 1 = 0] a*log(x + a)"
-- `sqrt` inside a longer name is left alone
#guard uniMath "xsqrt(x)" == "xsqrt(x)"

-- ASCII
#guard asciiText "x² − 1" == "x^2 - 1"
#guard asciiText "x⁻²·√x" == "x^(-2)*sqrt(x)"
#guard asciiText "∫ x ≠ −1, π…" == "int x != -1, pi..."
#guard asciiText "x¹²" == "x^12"
#guard asciiText "√(x + 1)" == "sqrt(x + 1)"
-- control: an unknown character becomes `?`, and no output byte is above 127
#guard asciiText "x ⊕ y" == "x ? y"
#guard (asciiText "∫ x² ≠ −1 · √x ⊕ π… ⁻³ ✓").toList.all (·.val < 128)

-- the round trip of the whole display through the fallback keeps it readable as ASCII
#guard asciiText (uniMath "(x - 1)*exp(x) + x^(-3) + sqrt(x)") == "(x - 1)*exp(x) + x^(-3) + sqrt(x)"

-- the environment rule
def env (l : List (String × String)) : String → Option String := fun k => l.lookup k
#guard unicodeFromEnv (env [("LANG", "en_US.UTF-8")])
#guard unicodeFromEnv (env [("LC_ALL", "C.utf8")])
#guard unicodeFromEnv (env [("LC_ALL", ""), ("LANG", "en_US.UTF-8")])
-- controls: fail closed
#guard !unicodeFromEnv (env [("LANG", "C")])
#guard !unicodeFromEnv (env [])
#guard !unicodeFromEnv (env [("LANG", "en_US.UTF-8"), ("TERM", "dumb")])
#guard !unicodeFromEnv (env [("LC_ALL", "C"), ("LANG", "en_US.UTF-8")])

-- wrapping (the lead, 2026-12-16): notes at word boundaries keeping their indentation; formulas only between terms
#guard (wrapWords "one two three four five" 12 "  ") == ["  one two", "  three four", "  five"]
#guard (wrapWords "one two three four five" 12 "  ").all (·.length ≤ 12)
#guard topTerms "a + (b + c) − d·|e + f|" == ["a", "+ (b + c)", "− d·|e + f|"]
#guard breakFormula "∫ f dx = " "aaaa + bbbb + cccc" 100 == ["∫ f dx = aaaa + bbbb + cccc"]
#guard breakFormula "∫ f dx = " "aaaa + bbbb + cccc" 20 == ["∫ f dx = aaaa + bbbb", "         + cccc"]
-- no line wider than the width when the terms allow it, and no term split (control: every term appears whole)
#guard (breakFormula "∫ f dx = " "x·log(x + 1) − (1/2)·log(x² + 1) + arctan(x) + C" 30).all (·.length ≤ 30)
#guard ((breakFormula "∫ f dx = " "x·log(x + 1) − (1/2)·log(x² + 1) + arctan(x)" 30).any fun l => (l.splitOn "arctan(x)").length > 1)

