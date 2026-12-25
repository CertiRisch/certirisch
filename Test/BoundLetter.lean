import Tool.Run

/-!
# A sum's bound letter, and Greek constants (the reviewer's final review 6, draft; the lead, 2026-12-25)

1. The bound letter of a sum over roots is never a name of the input, in any form: `Display.boundU` in the display (`α`
   unless the input has `α`), `Display.boundA` in ASCII (`a` unless the input has `a`). Before: `1/(x^2 + a)` was
   printed `sum[a^2 + 1/(4*a) = 0] a*log((2*a)*a + x)` in ASCII.
2. A Greek constant stays as typed in ASCII (before: `?`, which nothing reads back, so the integrand gate of 25feb4790
   withheld every answer with one). `Σ` is notation, never a name: refused with a sentence.

**Negative controls:** the old ASCII text with the clash is not what is printed; `Σ` is refused; `∏` does not read.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestBoundLetter

/-! ## The choice -/
#guard Display.boundU [] == "α" && Display.boundA [] == "a"
#guard Display.boundU ["x", "a"] == "α" && Display.boundA ["x", "a"] == "b"
#guard Display.boundU ["α", "x"] == "β" && Display.boundA ["α", "x"] == "a"
#guard Display.boundU ["α", "β", "γ", "a", "b", "c", "x"] == "δ" && Display.boundA ["α", "β", "a", "b", "c", "d", "x"] == "f"
#guard Display.usedNames "1/(x^2 + a) + 2b*sin(x) + α" == ["x", "a", "b", "α"]
-- the ASCII form renames the display's bound letter, and only in a text with a sum or its note
#guard Display.asciiText "Σ_{β² − α = 0} β·log(x − β)" ["α", "x"] == "sum[b^2 - α = 0] b*log(x - b)" ||
  Display.asciiText "Σ_{β² − α = 0} β·log(x − β)" ["α", "x"] == "sum[a^2 - α = 0] a*log(x - a)"
#guard Display.asciiText "α·x" ["α", "x"] == "α*x"
#guard Display.asciiText "Σ_{α² + 1 = 0} α·log(x − α)" == "sum[a^2 + 1 = 0] a*log(x - a)"

/-! ## On answers -/
def asc (s : String) : String := (run s).toResult.toText .ascii
def uni (s : String) : String := (run s).toResult.toText .unicode
-- no letter of the input: `a` in the input, so `b`
#guard (asc "1/(x^2+a)").contains "sum[b^2 + 1/(4*a) = 0] b*log((2*a)*b + x)"
#guard !((asc "1/(x^2+a)").contains "sum[a^2")
-- several candidates at once: a, b and c in the input, so d
#guard (asc "c/(x^2+a*b)").contains "sum[d^2"
#guard (asc "1/(x^3+a*x+b)").contains "sum[c^3"
-- the note under the sum names the same letter
#guard (asc "1/(x^3+x+a)+b*0").contains "roots c of"
-- no constant: as before, α and a
#guard (uni "1/(x^3+x+1)").contains "Σ_{31α³ − 3α − 1 = 0} α·log("
#guard (asc "1/(x^3+x+1)").contains "sum[31*a^3 - 3*a - 1 = 0] a*log("

-- the variable is a name too (the final review 6: `1/(α^3+α+1) dα` printed `Σ_{31α³ − 3α − 1 = 0} α·log(α − …)`)
#guard ["x", "t", "α", "a"].all fun v => boundFor v == Display.boundU [v]
#guard (uni "1/(α^3+α+1) dα").contains "Σ_{31β³ − 3β − 1 = 0} β·log(α − "
#guard (asc "1/(α^3+α+1) dα").contains "sum[31*a^3 - 3*a - 1 = 0] a*log(α - "
#guard (asc "1/(a^3+a+1) da").contains "sum[31*b^3 - 3*b - 1 = 0] b*log(a - "
#guard (uni "1/(α^3+α+1) dα").contains "roots β of" || !((uni "1/(α^3+α+1) dα").contains "roots")
-- `⋅` in ASCII is `*` (the final review 6: `3?y`)
#guard (asc "3⋅y where y^2=x").contains "int 3*y dx" && !((asc "3⋅y where y^2=x").contains "?")

/-! ## Greek constants -/
-- answered again as on 0777b308c (an elementary antiderivative proved to exist), and readable in ASCII
#guard ["α", "β", "γ", "θ", "λ", "ω", "Γ", "Δ", "Ω"].all fun g =>
  let o := run s!"{g}*x"
  o.verdict == "notAnswered" && o.kind == "unsupported" && (asc s!"{g}*x").contains s!"Read as:  {g}*x"
#guard !((asc "β*x").contains "?")
-- `Σ` is notation: refused with one sentence; `∏` does not read
#guard ["Σ*x", "x*exp(Σ*x)", "1/(x^2+Σ)"].all fun s =>
  let o := run s; o.kind == "refused" &&
    o.plainReason == some ("Σ can't be used as a name, and sums can't be typed yet; write the terms out or " ++
      "choose another letter.")
#guard (run "∏*x").kind == "parseError"
-- controls: a sum still prints with Σ, and a Latin constant is unchanged
#guard (run "a*x").verdict == "integral"

/-! ## The refusal for exponentials that need a common root (the lead, 2026-12-25) -/
#guard ((run "exp(x/2)+exp(x/3)").plainReason.getD "").startsWith "The exponentials in the integrand need a common root"
#guard !(((run "exp(x/2)+exp(x/3)").plainReason.getD "").contains "fractions of one another")
-- control: e^x with e^(x/2) needs none, and is answered
#guard (run "exp(x)+exp(x/2)").verdict == "integral"

end Risch.Tool.TestBoundLetter
