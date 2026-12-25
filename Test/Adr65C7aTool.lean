import Tool.Run
import Risch.C7a.Reads
import Risch.Analytic.Coverage4c

/-!
# ADR 0065 C7a, milestone B: the tool's front end for the class runs

- **Readings:** each names a theorem of the library (checked: `example := @name`).
- **Form 3** (a radical the routes do not answer):
  - a printed integral over a linear `μ`, and one over a quadratic `μ` (real form, half-angle arctangent), each
    shown only after `DispCheck` and the round trip;
  - a notElementary answer;
  - the reducible control `(x²)^(1/2)`, whose factorization is checked by multiplying it back.
- **Forms 1–2:**
  - `r where F = 0`: notElementary on `y² = x³ − x`;
  - `RootOf`: proved, not printed;
  - the reducible control `y³ + y² − x³ − x²` with its checked factor `y − x`;
  - rule 9d: an unreduced integrand answers as the reduced one.
- **Checklist item 11 (conservativity):** inputs answered today through a producer keep their verdict and route
  (stage 2a's notElementary, `hypK`'s integral), and an input `integrateExpr` answers never reaches C7a.
- **The per-gap lines (ADR 0068 AC-4 P3):** form 3's `notElementary` and `integral` lines with "y is not real" where
  the radicand is negative; forms 1–2's lines with the number of real branches; exact rational and approximate
  irrational ends; typed `notElementary` keeps the germ reading only (P3 has no theorem for it).
- **The per-run budget:** the probing run stops before the class runs; honest controls; the timeout's text.
- **Negative controls:** not a typed curve (no `where`, no `RootOf`), a curve linear in `y`, and a refusal printing no
  factorization when no factor is checked.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestC7aTool

-- the readings name library theorems
example := @Risch.C7a.runC7a_reads
example := @Risch.C7a.runC7a_germ
example := @Risch.Analytic.AC4.P3.real_reading_form3
example := @Risch.Analytic.AC4.P3.notElementary_form3
example := @Risch.Analytic.AC4.P3.real_reading_form12
#guard C7a.rP3Form3.thm == "Risch.Analytic.AC4.P3.real_reading_form3"
#guard C7a.rP3NE.thm == "Risch.Analytic.AC4.P3.notElementary_form3"
#guard C7a.rP3Form12.thm == "Risch.Analytic.AC4.P3.real_reading_form12"
example := @Risch.C7a.toXY_g0_root
example := @Risch.C7a.monic_reads
example := @Risch.C7a.rOfXY_value
#guard [C7a.rC7aReads.thm, C7a.rC7aGerm.thm, C7a.rC7aRoot.thm, C7a.rC7aMonic.thm, C7a.rC7aValue.thm] ==
  ["Risch.C7a.runC7a_reads", "Risch.C7a.runC7a_germ", "Risch.C7a.toXY_g0_root", "Risch.C7a.monic_reads",
   "Risch.C7a.rOfXY_value"]

/-! ## Form 3 -/

-- a printed integral (linear μ): ∫ x²/(x³+1)^(2/3) = (x³+1)^(1/3)
#guard (let o := run "x^2/(x^3+1)^(2/3)"
  o.verdict == "integral" && o.route == "runC7a" && o.display == some "(x^3 + 1)^(1/3)" &&
-- (ADR 0078's final claim, rule 14: the one checker proves this formula as printed; its reading is now the main one,
-- the route's moves to `also`)
  o.main.map (·.thm) == some rAtoms.thm && o.also.any (·.thm == C7a.rC7aGerm.thm))
-- a printed integral over a quadratic μ (z² + z + 1): real logs and a half-angle arctangent, checked before shown
#guard (let o := run "1/(x*(x^3+1)^(1/3))"
  o.verdict == "integral" && o.route == "runC7a" && (o.display.map (·.contains "arctan")) == some true)
-- notElementary, with §29.5's sentence naming the principal root
#guard (let o := run "1/(x^2+1)^(1/3)"
  o.verdict == "notElementary" && o.route == "runC7a" &&
  -- the short note (the lead, 2026-12-21: on the whole line, no interval part); the full sentence under --details
  o.notes.head? == some (C7a.neShort ["(−∞, ∞)"]) &&
  o.detailNotes.head? == some (C7a.neSentence "y³ = x² + 1" "(x² + 1)^(1/3)"))
-- the reducible control: the factorization (y = ±x) is printed only after it is multiplied back
#guard (let o := run "(x^2)^(1/2)"
  o.verdict == "notAnswered" &&
  o.plainReason == some "y² = x² factors (y = ±x), so it is not a single curve; simplify the radical first.")

/-! ## Forms 1–2 -/

#guard (let o := run "y/x where y^2 = x^3 - x"
  o.verdict == "notElementary" && o.route == "runC7a" &&
  o.notes.head? == some (C7a.neShort []) && o.detailNotes.head? == some (C7a.neSentenceF "y² = x³ − x"))
#guard (let o := run "x*RootOf(y^3 - x - 1)"
  o.kind == "unsupported" && o.route == "runC7a" && o.plainReason == some C7a.rootOfNotPrinted)
#guard (let o := run "y/x where y^3 + y^2 - x^3 - x^2 = 0"
  o.kind == "refused" && (o.plainReason.map (·.contains "= (y − x)·(y² + (x + 1)·y + x² + x)")) == some true)
-- rule 9d: an unreduced integrand (y³ = y·(x³ − x) on the curve) answers as the reduced one
#guard (run "y^3/x where y^2 = x^3 - x").verdict == (run "(x^2 - 1)*y where y^2 = x^3 - x").verdict
#guard (run "y^3/x where y^2 = x^3 - x").verdict == "notElementary"

/-! ## The typed curve's clause after `dx` (the lead, 2026-12-20) -/
-- "∫ y/x dx, where y² = x³ − x, is not an elementary function.", and "Read as:  y/x, where y² = x³ − x"
#guard (let r := (run "y/x where y^2 = x^3 - x").toResult "cli"
  r.headline.lhs == "∫ y/x dx, where y^2 = x^3 - x," && r.read_formula == some "y/x, where y^2 = x^3 - x" &&
  (r.toText).contains "∫ y/x dx, where y² = x³ − x, cannot be written as an elementary formula." &&
  (r.toText).contains "Read as:  y/x, where y² = x³ − x")
-- the REPL's text too
-- (ADR 0077 B2, rule 14: the headline "… cannot be written as an elementary formula."; was "… is not an elementary
-- function.")
#guard ((run "y/x where y^2 = x^3 - x").toResult "repl").toText.contains "∫ y/x dx, where y² = x³ − x, cannot be"
-- controls: no curve, no clause (an exp/log answer and a single radical keep their headline)
#guard ((run "exp(x^2)").toResult "cli").headline.lhs == "∫ exp(x^2) dx"
#guard (((run "x^2/(x^3+1)^(2/3)").toResult "cli").headline.lhs.splitOn ", where").length == 1
-- an integral on a typed curve: the clause after the formula (the helper; typed-curve integrals are not printed yet)
#guard whereSplit "x*y where y^3 = x + 1" == ("x*y", some "y^3 = x + 1") && whereSplit "x*y" == ("x*y", none)
#guard whereComma "x*y where y^3 = x + 1" == "x*y, where y^3 = x + 1" && whereComma "exp(x)" == "exp(x)"

/-! ## One proof line on C7a's notElementary answers (the lead, 2026-12-20) -/
-- the sentence ends with "(--details for the theorem)" and no generic "Proved in Lean (--details …)" line follows
def countSub (s t : String) : Nat := (s.splitOn t).length - 1
-- the text wraps at its width: compare with the line breaks flattened
def flat (s : String) : String :=
  String.mk ((s.toList.foldl (fun (acc : List Char) c =>
    let c := if c.isWhitespace then ' ' else c
    if c == ' ' && acc.head? == some ' ' then acc else c :: acc) []).reverse)
-- (ADR 0077 B2, rule 14: template 4, "Proved in Lean, not a failed search (see --details)."; was "…
-- (--details for the theorem).")
#guard (let t := flat ((run "1/(3*y^2 + 1) where y^3 + y = x^3 + 1").toResult "cli").toText
  t.contains "Proved in Lean, not a failed search" && countSub t "(see --details)" == 1)
#guard (let t := flat ((run "1/(x^2+1)^(1/3)").toResult "cli").toText
  countSub t "(see --details)" == 1)
-- controls: a C7a integral says its shown form was checked numerically (template 2); a non-C7a notElementary has the
-- same proof line
-- (ADR 0078's final claim, rule 14: proved as printed, template 1; was template 2, "The form shown was checked
-- numerically at sample points.")
#guard (flat ((run "x^2/(x^3+1)^(2/3)").toResult "cli").toText).contains "Proved in Lean, exactly as shown"
#guard ((run "exp(x^2)").toResult "cli").toText.contains "Proved in Lean, not a failed search (see --details)."

/-! ## Conservativity (checklist item 11) -/

-- answered today through producers: verdict and route unchanged
#guard (let o := run "1/sqrt(x^3+1)"
  o.verdict == "notElementary" && o.route != "runC7a" && o.main.map (·.thm) == some rRouteNE.thm)
#guard (let o := run "x*sqrt(2*x^4+3)"
  o.verdict == "integral" && o.route == "routeExpr6")
-- an input integrateExpr answers never reaches C7a
#guard (let o := run "x^2 + 1/x"
  o.verdict == "integral" && o.route == "integrateExpr")

/-! ## The per-gap lines (ADR 0068 AC-4 P3; the lead, 2026-12-19) -/

-- form 3, notElementary (P3-3N): the radicand x⁵ + 1 is negative left of −1 (an exact end, from an open Sturm cell)
#guard (let o := run "1/(x^5+1)^(1/3)"
  o.detailNotes.contains "y is not real on (−∞, −1)." &&
  o.detailNotes.contains ("On (−1, ∞), where y = (x⁵ + 1)^(1/3) is real: no function elementary on that interval has the " ++
    "integrand as its derivative there (proved in Lean).") &&
  (o.also.map (·.thm)).contains C7a.rP3NE.thm &&
  -- the short notes (the lead, 2026-12-21): the interval statement in one sentence, the not-real interval named once
  o.notes.head? == some (C7a.neShort ["(−1, ∞)"]) && o.notes.contains "(x⁵ + 1)^(1/3) is not real on (−∞, −1).")
-- irrational ends, to four decimals; the middle gap has a negative radicand
#guard (let o := run "1/((x^2-2)*(x^2-2)^(1/3))"
  o.detailNotes.contains "y is not real on (−1.4142…, 1.4142…)." &&
  o.detailNotes.any (·.startsWith "On (1.4142…, ∞), where y = (x² − 2)^(1/3) is real: no function elementary"))
-- form 3, integral (P3-3), proved, not printed: logarithm coefficients over a cubic μ, so the jumps are named
#guard (let o := run "x^6/((1-x^3)^(2/3)*(1+x^3))"
  o.detailNotes.contains "y is not real on (1, ∞)." &&
  o.detailNotes.contains (C7a.gapIntSentence "On (−1, 1), where y = (1 − x³)^(1/3) is real" false) &&
  -- (rule 14, the lead's decision for Preview.4: no claim and no reading; was rP3Form3 among the readings)
  o.claim.kind == .noClaim && o.also.isEmpty)
-- forms 1–2, integral (P3-12): one real branch on each gap, real coefficients (one constant)
#guard (let o := run "x*y where y^3 = x + 1"
  o.detailNotes.contains (C7a.gapIntSentence "On (−∞, −1), along the real branch y of y³ = x + 1" true) &&
  o.detailNotes.contains (C7a.gapIntSentence "On (−1, ∞), along the real branch y of y³ = x + 1" true) &&
  -- (rule 14, the lead's decision for Preview.4: no claim and no reading; was rP3Form12 among the readings and the
  -- claim "on (−∞, −1) and (−1, ∞), along each real branch y of y³ = x + 1")
  o.also.isEmpty && (o.toResult.holds == some "This formula is not proved. It was checked numerically at sample points."))
-- a non-monic curve: a_F = x vanishes at the gap's end 0 only; no real y left of 0, two branches right of it
#guard (let o := run "y/x where x*y^2 = 1"
  o.detailNotes.contains "y is not real on (−∞, 0)." &&
  o.detailNotes.any (·.startsWith "On (0, ∞), along each of the 2 real branches y of x·y² = 1: proved in Lean"))
-- typed notElementary: no P3 theorem, so the germ reading only (no per-gap line)
#guard (let o := run "y/x where y^2 = x^3 - x"
  o.verdict == "notElementary" && o.notes.length == 1 && !(o.also.map (·.thm)).contains C7a.rP3Form12.thm)
-- negative controls for P3-12's checked hypothesis `a_F ≠ 0` on the gap (E = x, a root in a cell around 0):
-- a_F = x, the same root as E's: accepted; a_F = x − 1/2, a root inside the gap (0, ∞): refused, whether the gap's
-- end is a point cell or an open cell around 0
open CompPoly in
#guard C7a.lcNonzeroOn CPolynomial.X CPolynomial.X ⟨some (.ivl (-1) 1), none⟩
open CompPoly in
#guard !C7a.lcNonzeroOn (CPolynomial.X - CPolynomial.C (1/2)) CPolynomial.X ⟨some (.ivl (-1) 1), none⟩
open CompPoly in
#guard !C7a.lcNonzeroOn (CPolynomial.X - CPolynomial.C (1/2)) CPolynomial.X ⟨some (.pt 0), none⟩
-- … and accepted when that root is outside the gap (−∞, 0)
open CompPoly in
#guard C7a.lcNonzeroOn (CPolynomial.X - CPolynomial.C (1/2)) CPolynomial.X ⟨none, some (.pt 0)⟩
-- `realCoeffs`: a block over z² + 1 with a coefficient depending on z has non-real c(ρ) (the jump lattice is not 0);
-- over z² − 2 the roots are real; a coefficient constant in z is real
open CompPoly in
#guard !C7a.realCoeffs ⟨default, [(CPolynomial.X ^ 2 + 1, [(CPolynomial.X, default)])]⟩
open CompPoly in
#guard C7a.realCoeffs ⟨default, [(CPolynomial.X ^ 2 - 2, [(CPolynomial.X, default)])]⟩
open CompPoly in
#guard C7a.realCoeffs ⟨default, [(CPolynomial.X ^ 2 + 1, [(CPolynomial.C 3, default)])]⟩

/-! ## The per-run budget (the lead, 2026-12-19, option (a); the CLI side is `Tool/Main.lean`'s `budgetedRun`) -/

-- the probing run stops before the class runs on every form (no run is made, so these are fast)
#guard (let o := run "1/((1-x^2)^(1/3)*(x^2+3))" (probe := true); o.verdict == "pending" && o.route == "runC7a")
#guard (let o := run "y/x where y^2 = x^3 - x" (probe := true); o.verdict == "pending" && o.route == "runC7a")
#guard (let o := run "x*RootOf(y^3 - x - 1)" (probe := true); o.verdict == "pending")
-- honest controls: an input that never reaches the class runs is answered by the probing run, as by the full run
#guard (let a := run "1/sqrt(x^3+1)" (probe := true); let b := run "1/sqrt(x^3+1)"
  a.verdict == b.verdict && a.route == b.route && a.display == b.display)
#guard (let a := run "x*sqrt(2*x^4+3)" (probe := true); let b := run "x*sqrt(2*x^4+3)"
  a.verdict == "integral" && a.verdict == b.verdict && a.route == b.route && a.display == b.display)
#guard (run "x^2 + 1/x" (probe := true)).verdict == "integral"
-- the reducible refusal is `runC7a`'s own (`refused`), so the probe sends it on; the full run refuses it
#guard (run "(x^2)^(1/2)" (probe := true)).verdict == "pending"
#guard (run "(x^2)^(1/2)").kind == "refused"
-- the timeout's answer says the input was tried and ran out of time (not that it is out of scope), with the hint
#guard (let o := c7aTimeOutcome "1/((1-x^2)^(1/3)*(x^2+3))" 60 45
  o.kind == "timeLimit" && o.route == "runC7a" && o.limitSecs == 60 &&
  (o.plainReason.map fun r => r.contains "was tried" && r.contains "did not finish within 45 s") == some true)
-- the hint names no specific --time-limit (the lead, 2026-12-20: 5× need not suffice for the class runs); the other
-- time limits keep theirs (control)
-- (ADR 0077 B2, rule 14: the advice is the time-limit statement's second line, a note, not the refusal message)
#guard (let r := (c7aTimeOutcome "e" 60 45).toResult "cli"
  r.notes.any (·.contains "These runs can take several minutes; a longer --time-limit gives them more room.") &&
  !r.notes.any (·.contains "--time-limit 300"))
#guard ((c7aTimeOutcome "e" 60 45).toResult "repl").notes.any (·.contains "start certirisch with a longer --time-limit")
#guard ((timeLimitOutcome "e" 60).toResult "cli").notes.any (·.contains "try --time-limit 300")

/-! ## Negative controls -/

-- not a typed curve: the usual run reads it
#guard (C7a.typedOutcome? "x^2 + 1").isNone
-- a curve linear in y is not taken by the class runs (monicModel needs degree ≥ 2)
#guard ((run "y where y - x = 0").plainReason.map (·.contains "degree 2 or more")) == some true
-- an irreducible curve's refusal prints no factorization (none is checked)
#guard (C7a.linFactor? [CompPoly.CPolynomial.C (-1) * CompPoly.CPolynomial.X ^ 3 - 1, 0, 1]).isNone

/-! ## C7a's switch to class C's full run (ADR 0065 §29.15; the lead, 2026-12-20) -/

-- genus 1, outside milestones 3 and 4 (y³ − y = x²): refused before the switch (genus ≥ 1), now decided
#guard (let o := run "1/(3*y^2 - 1) where y^3 - y = x^2"
  o.verdict == "notElementary" && o.route == "runC7a")
-- a singular genus-1 curve (y² = x²(x³ + 1)): no longer refused (§29.15); printed since §29.16 (typed printing)
#guard (let o := run "1/y where y^2 = x^2*(x^3+1)"
  o.verdict == "integral" && o.route == "runC7a" && o.display.isSome)
-- where milestone 3 or 4 answers, the answer is unchanged (item 11): a smooth plane cubic through milestone 4
#guard (let o := run "1/(3*y^2 + 1) where y^3 + y = x^3 + 1"
  o.verdict == "notElementary" && o.route == "runC7a")
-- outside class C: still refused, now with the scope text (y² + x² = 0 splits over ℂ); control: not the generic text
#guard (let o := run "1/y where y^2 + x^2 = 0"
  o.kind == "refused" && o.plainReason == some C7a.scopeRefusal && o.plainReason != some C7a.otherRefusal)
#guard (run "1/(-x^2)^(1/2)").plainReason == some C7a.scopeRefusal

end Risch.Tool.TestC7aTool
