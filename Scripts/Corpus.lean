import Risch.Rational.Integrate

/-!
# Corpus runner (task 11)

`lake exe corpus NUM DEN` runs `Risch.integrateRational` on `NUM/DEN` and
prints one JSON line with the outcome. `NUM` and `DEN` are comma-separated
rational coefficients, lowest degree first (`"1,0,-2/3"` is `1 − 2x²/3`).

This executable is **not** verified code and has no time limit of its own:
the rational-root search can run for a very long time on large coefficients
(module docs of `Risch/Rational/Integrate.lean`). The driver
`scripts/run_corpus.py` applies a wall-clock limit and a memory watchdog to
every run. Positive answers are re-checked by the kernel separately
(`checkIntegral` by `decide +kernel`).
-/

open CompPoly CPolynomial Risch

def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : ℚ)
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some ((n : ℚ) / d)
  | _ => none

def polyOf (cs : List ℚ) : Poly ℚ :=
  ((List.range cs.length).map fun i => C cs[i]! * X ^ i).sum

def showRat (q : ℚ) : String :=
  if q.den = 1 then s!"\"{q.num}\"" else s!"\"{q.num}/{q.den}\""

def showPoly (p : Poly ℚ) : String :=
  "[" ++ ", ".intercalate ((List.range (p.natDegree + 1)).map fun i => showRat (p.coeff i)) ++ "]"

def showResult : RationalIntegral → String
  | .integral c =>
    let logs := c.logs.map fun aG => s!"\{\"c\": {showRat aG.1}, \"G\": {showPoly aG.2}}"
    s!"\{\"outcome\": \"integral\", \"vnum\": {showPoly c.v.num}, \"vden\": {showPoly c.v.den}, " ++
      s!"\"logs\": [{", ".intercalate logs}]}"
  | .needsAlgebraicExtension p => s!"\{\"outcome\": \"needsAlgebraicExtension\", \"p\": {showPoly p}}"
  | .internalError => "{\"outcome\": \"internalError\"}"

def main (args : List String) : IO UInt32 := do
  match args with
  | [n, d] =>
    match (n.splitOn ",").mapM parseRat, (d.splitOn ",").mapM parseRat with
    | some ns, some ds =>
      let D := polyOf ds
      if h : D = 0 then
        IO.eprintln "zero denominator"; return 2
      else
        IO.println (showResult (integrateRational ⟨polyOf ns, D, h⟩))
        return 0
    | _, _ => IO.eprintln "cannot parse coefficients"; return 2
  | _ => IO.eprintln "usage: corpus NUM DEN"; return 2
