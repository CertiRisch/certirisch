import Tool.Run

/-!
# ADR 0070 U3: arctangent forms, checked by the library

For a rational integrand defined on the whole line, the display is read off a whole-line Rioboo certificate that
the library's `checkRiobooQL` accepted (`integrateExpr_lineQ`): the answer says "Proved in Lean" and cites that
theorem. The producer (`Tool/Rioboo.lean`) builds LogToAtan chains over `ℚ(√d)[x]` and positivity witnesses by square
completion.

**Negative controls** (rule 9):
- a certificate changed in one place (a root, a chain argument, a witness) is refused by `checkRiobooQL`;
- `posW` gives no witness for `x² − 1` (it has real roots), and its witnesses pass `checkPos` (honest control);
- an integrand with a pole (`1/(x² − 1)`) is not certified this way (no whole-line claim is made).
-/

open Risch Risch.Tool Risch.Build Risch.Analytic.A6r

namespace Risch.Tool.TestU3

def r (s : String) : Outcome := run s

-- displays read off accepted certificates
#guard (r "1/(x^2+1)").display = some "arctan(x)"
#guard (r "x/(x^2+2*x+5)").display = some "(1/2)*log(x^2 + 2*x + 5) - (1/2)*arctan((x + 1)/2)"
#guard (r "1/(x^2+x+1)").display = some "(2/sqrt(3))*arctan((2*x + 1)/sqrt(3))"
#guard (r "(x^2+1)/(x^4+1)").display = some "(1/sqrt(2))*arctan((x^3 + x)/sqrt(2)) + (1/sqrt(2))*arctan(x/sqrt(2))"
#guard (r "1/(x^2+1)^2").display = some "(1/2)*x/(x^2 + 1) + (1/2)*arctan(x)"
#guard ["1/(x^2+1)", "x/(x^2+2*x+5)", "1/(x^2+x+1)", "(x^2+1)/(x^4+1)", "1/(2*x^2+3)"].all fun s =>
-- (rule 14, the final claim (the lead, 2026-12-24): "exactly as shown" by ADR 0078's checker, the certificate's theorem
  -- among the readings; was its theorem first, from the route's own claim)
  (r s).checked && (r s).notes.contains Explain.provedShort &&
    ((r s).main.toList ++ (r s).also).any (·.thm == "Risch.Analytic.A6r.integrateExpr_lineQ")
-- an integrand with a pole: not this path
#guard (r "1/(x^2-1)").main.map (·.thm) != some "Risch.Analytic.A6r.integrateExpr_lineQ"

/-- The checker on the run's own certificate for an input, changed by `tamper` (`id`: unchanged). -/
def checkWith (s : String) (tamper : RiobooCertQL → RiobooCertQL) : Option Bool :=
  match read s with
  | .ok l =>
    match integrateExpr l.expr with
    | .ran _ _ _ (.integral c _) => (Rioboo.checked l.expr c).map fun cert => checkRiobooQL l.expr c (tamper cert)
    | _ => none
  | .error _ => none

-- the honest certificate passes; changed copies do not
#guard checkWith "x/(x^2+2*x+5)" id == some true
#guard checkWith "x/(x^2+2*x+5)" (fun cert =>
  { cert with rootW := cert.rootW.map fun w => { w with roots := w.roots.map fun r => (r.1 + 1, r.2) } }) == some false
#guard checkWith "(x^2+1)/(x^4+1)" (fun cert =>
  { cert with rootW := cert.rootW.map fun w => { w with chains := w.chains.map fun ch => match ch with
    | .step C D G P qa qb w' => .step C D G (P.1 + 1, P.2) qa qb w'
    | .div P => .div (P.1 + 1, P.2)
    | ch => ch } }) == some false
#guard checkWith "1/(x^2+x+1)" (fun cert =>
  { cert with nzW := cert.nzW.map fun w => { w with w := { w.w with c := w.w.c + 1 } } }) == some false

-- positivity witnesses
#guard (Rioboo.posW (CompPoly.CPolynomial.X ^ 2 - 1)).isNone
#guard match Rioboo.posW (CompPoly.CPolynomial.X ^ 4 + 1) with
  | some w => checkPos (CompPoly.CPolynomial.X ^ 4 + 1) w | none => false
#guard match Rioboo.posW ((CompPoly.CPolynomial.X ^ 2 + 1) ^ 2) with
  | some w => checkPos ((CompPoly.CPolynomial.X ^ 2 + 1) ^ 2) w | none => false

end Risch.Tool.TestU3
