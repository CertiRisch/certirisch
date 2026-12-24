import Tool.Run
open Risch Risch.Tool

/-! # ADR 0076 §16.6: arctanh as input, by its definition (1/2)·(log(1 + u) − log(1 − u)) -/

namespace Risch.Tool.TestAdr76ArctanhTool

def o (s : String) := run s
/-- The answer, its domain, and "Read as" with the name and the definition. -/
def shown (s read d holds : String) : Bool :=
  let r := o s
  r.verdict == "integral" && r.display == some d && r.holds == holds && r.readAs == some read &&
    r.integrand == some read && r.readNotes.contains arctanhClause && r.claimsOk

-- the names, and the tree every route gets
#guard ["arctanh(x)", "atanh(x)", "artanh(x)", "tanh⁻¹(x)", "tanh^-1 x"].all fun s =>
  (parseRaw s).toOption.map readSrcText == some "arctanh(x)" &&
  (parse s).toOption.map srcText == some "((1/2)*(log(1 + (x)) - log(1 - (x))))"
#guard shown "arctanh(x)" "arctanh(x)" "(1/2)*x*log(x + 1) - (1/2)*x*log(1 - x) + (1/2)*log|x^2 - 1|" "Holds on -1 < x < 1."
#guard shown "tanh^-1(2*x+1)" "arctanh(2*x + 1)" "(1/2)*x*log(2*x + 2) - (1/2)*x*log(-2*x) + (1/2)*log|x + 1|" "Holds on -1 < x < 0."
-- the domain is the input's, also where arctanh is no longer in the answer
#guard (o "arctanh(x) - arctanh(x) + 1").holds == "Holds on -1 < x < 1."
#guard (o "exp(2*arctanh(x))").holds == "Holds on -1 < x < 1."
-- control: the same formula without arctanh holds everywhere
#guard (o "x - x + 1").holds == "Holds for every real x."
-- not elementary, on two routes; the `∫ … dx` line keeps the name
#guard (o "arctanh(x)/x").verdict == "notElementary"
-- (`arctanh(x)*sin(x)` too, but its search takes about 20 s)
#guard let r := o "cos(x)*exp(2*arctanh(x))"
  r.verdict == "notElementary" && r.route == "runQ" && r.integrand == some "cos(x)*exp(2*arctanh(x))" && r.claimsOk
#guard let r := o "sin(x)*arctanh(x)^0"
  r.route == "runQ" && r.display == some "-cos(x)" && r.holds == "On every open interval where the integrand and the formula shown are both defined."
-- controls: no clause without arctanh; the other inverses keep their refusal; a misspelling is not arctanh
#guard !(o "tanh(x)").readNotes.contains arctanhClause
#guard ["sinh⁻¹(x)", "arcsinh(x)", "arctanhh(x)", "arctanh(2)*x"].all fun s => (o s).verdict == "notAnswered"
-- the definition is arctanh: tanh of it is u, at sample points; a wrong sign fails the same check
def isArctanh (d : Src → Src) : Bool := [-0.9, -0.3, 0.2, 0.7].all fun t =>
  (DispCheck.evalSrc "x" (d (.ident "x")) t).any fun y => (Float.tanh y - t).abs < 1e-12
#guard isArctanh arctanhDef && !isArctanh (fun u => .neg (arctanhDef u))
#guard [-1.5, -1, 1, 2].all fun t => (DispCheck.evalSrc "x" (arctanhDef (.ident "x")) t).isNone

end Risch.Tool.TestAdr76ArctanhTool
