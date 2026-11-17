import Risch.Const.Defs
import Risch.Build.Parse
import Lean.Data.Json

/-!
# ADR 0026's compiled corpus runner (`lake exe construn`)

`lake exe construn [--parse-only] [--entries FILE] [ID ...]` runs `Risch.Const.integrateC e G x₀` on the entries
of `corpus/const_entries.json` (or `FILE`), all of them or the given ids. For each entry it prints
`scripts/const_frontend.py`'s `RESULT` line, word for word, and then a `TIME` line. With `--parse-only` it prints each entry's
parsed `x₀`, `e` and `G` (`repr`) instead of running it, so that the parse can be compared with
`const_frontend.py`'s Lean text.

This executable is a tool: it is **not** verified code and **not** run by CI, and it has no time
limit of its own. Run it as a correctness run (CLAUDE.md rule 12): `nice -n 19`, under `timeout`
and a memory cap, without the gate lock. Its times are not measurements. It exists because the
interpreted run (`const_frontend.py run`, `lake env lean`) did not finish two entries in 900 s
(ADR 0026, "Corpus reach").

The trees are `const_frontend.py produce`'s JSON (the format of `Scripts/ExpCorpus.lean`'s
`parseSugar`, copied below). As in `const_frontend.py`, a parse error fails closed: it stops the
run with a nonzero exit, and the entry is never read as `0`.
-/

open Lean (Json)
open Risch Risch.Build Risch.Const Risch.Interval

namespace ConstRun

set_option linter.constructorNameAsVariable false

/-- `Scripts/ExpCorpus.lean`'s `parseSugar`, verbatim. -/
partial def parseSugar (j : Json) : Except String Sugar := do
  match j with
  | .str "x" => pure .x
  | .str s => pure (.num s)
  | .num n => pure (.num n.toString)
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let args := a.toList.drop 1
    match op, args with
    | "+", x :: xs => do
        let x ← parseSugar x
        xs.foldlM (fun acc y => do pure (.add acc (← parseSugar y))) x
    | "*", x :: xs => do
        let x ← parseSugar x
        xs.foldlM (fun acc y => do pure (.mul acc (← parseSugar y))) x
    | "-", [x, y] => do pure (.sub (← parseSugar x) (← parseSugar y))
    | "/", [x, y] => do pure (.div (← parseSugar x) (← parseSugar y))
    | "neg", [x] => do pure (.neg (← parseSugar x))
    | "inv", [x] => do pure (.inv (← parseSugar x))
    | "^", [x, c] => do
        let cs := match c with | .str s => s | .num n => n.toString | _ => ""
        match parseNum cs with
        | some q => pure (.pow (← parseSugar x) q)
        | none => pure (.powE (← parseSugar x) (← parseSugar c))
    | "sqrt", [x] => do pure (.sqrt (← parseSugar x))
    | "exp", [x] => do pure (.exp (← parseSugar x))
    | "log", [x] => do pure (.log (← parseSugar x))
    | f, [x] => do pure (.fn f (← parseSugar x))
    | _, _ => throw s!"bad node {op}"
  | _ => throw "bad expression"

/-- `const_frontend.py`'s `P`: fails closed (re-review N-1). -/
def P (j : Json) : Except String Expr := do
  match desugar (← parseSugar j) with
  | .ok p => .ok p.expr
  | .error m => .error s!"parse error: {m}"

/-- `const_frontend.py`'s `kindC`, verbatim: the answer as signed off (ADR 0026 decision 10). -/
def kindC {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → String
  | .integral _ _ _ _ _ p _ =>
    s!"integral: e = G′ wherever G's conditions hold, including the certified interval around x₀ = {x₀} (radius 2^-{p}, prec {p})"
  | .refused w => "refused: " ++ w

/-- `const_frontend.py`'s `scs`, verbatim. -/
def scs (e G : Expr) : String :=
  s!"realOnly={(sideConds e G .realOnly).length} structural={(sideConds e G .structural).length} openC={(sideConds e G .openC).length} fromE={(sideConds e G .fromE).length}"

/-- One entry: parse, run, print the `RESULT` and `TIME` lines. -/
def runEntry (parseOnly : Bool) (j : Json) : IO Unit := do
  let name ← IO.ofExcept (j.getObjValAs? String "id")
  let x0s ← match j.getObjVal? "x0" with
    | .ok (.str s) => pure s
    | .ok (.num n) => pure n.toString
    | _ => throw (IO.userError s!"{name}: no x0")
  let some x₀ := parseNum x0s | throw (IO.userError s!"{name}: bad x0 {x0s}")
  let e ← match (j.getObjVal? "e").toOption.map P with
    | some (.ok e) => pure e
    | some (.error m) => throw (IO.userError s!"{name}: {m}")
    | none => throw (IO.userError s!"{name}: no e")
  let G ← match (j.getObjVal? "G").toOption.map P with
    | some (.ok G) => pure G
    | some (.error m) => throw (IO.userError s!"{name}: {m}")
    | none => throw (IO.userError s!"{name}: no G")
  if parseOnly then
    IO.println s!"PARSED {name}: x0={x₀} e={repr e} G={repr G}"
    return
  let t0 ← IO.monoMsNow
  IO.println s!"RESULT {name}: {kindC (integrateC e G x₀)} [{scs e G}]"
  IO.println s!"TIME {name}: {(← IO.monoMsNow) - t0} ms"
  (← IO.getStdout).flush

end ConstRun

open ConstRun in
def main (args : List String) : IO UInt32 := do
  let (parseOnly, args) := match args with
    | "--parse-only" :: rest => (true, rest)
    | rest => (false, rest)
  let (file, ids) := match args with
    | "--entries" :: f :: rest => (f, rest)
    | rest => ("corpus/const_entries.json", rest)
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let some arr := (j.getArr?).toOption | IO.eprintln s!"{file}: not a JSON array"; return 2
  let known := arr.toList.filterMap fun e => (e.getObjValAs? String "id").toOption
  for i in ids do
    unless known.contains i do
      IO.eprintln s!"unknown entry {i}"; return 2
  for e in arr do
    let some name := (e.getObjValAs? String "id").toOption | IO.eprintln "entry without id"; return 2
    if ids.isEmpty || ids.contains name then
      runEntry parseOnly e
  return 0
