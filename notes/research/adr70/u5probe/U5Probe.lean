import Risch.S2b.CompleteOn
import Risch.TB.Instance
import Risch.FF.Canon
import Lean.Data.Json

/-!
# ADR 0070 U5 (the lead, 2026-12-17): a probe of the parametric run `runE` on textbook-style inputs

`u5probe FILE ID` reads one entry (`k`: parameters `c₀..c_k`; `e`: a tree as `speccorpus paramff`'s) and prints one JSON
line: the route, the inner verdict, the answer's shape (log terms, root sums, rational part nonzero) and the time.
Untrusted measurement code; the driver `scripts/u5_probe.py` applies the time and memory limits.
-/

open Lean Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b

namespace U5Probe

def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map (fun n => (n : ℚ))
  | [a, b] => do let n ← a.toInt?; let d ← b.toNat?; if d == 0 then none else some ((n : ℚ) / d)
  | _ => none

partial def parseP (k : ℕ) (j : Json) : Except String (ExprK (FQ k)) := do
  match j with
  | .str "x" => pure .x
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let arg (i : ℕ) : Except String Json := match a[i]? with
      | some v => pure v
      | none => throw s!"{op}: missing argument {i}"
    match op, a.size with
    | "cst", 2 =>
      let .str s ← arg 1 | throw "cst: not a string"
      let some r := parseRat s | throw "cst: bad rational"
      pure (.cst (r : FQ k))
    | "par", 2 =>
      let i ← match ← arg 1 with
        | .num n => pure n.mantissa.toNat
        | _ => throw "par: bad index"
      if h : i < k + 1 then pure (.cst (FQ.fvar k ⟨i, h⟩)) else throw "par: index out of range"
    | "add", 3 => pure (.add (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "mul", 3 => pure (.mul (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "neg", 2 => pure (.neg (← parseP k (← arg 1)))
    | "inv", 2 => pure (.inv (← parseP k (← arg 1)))
    | "exp", 2 => pure (.exp (← parseP k (← arg 1)))
    | "log", 2 => pure (.log (← parseP k (← arg 1)))
    | "zpow", 3 =>
      let .str s ← arg 2 | throw "zpow: not a string"
      let some n := s.toInt? | throw "zpow: bad exponent"
      pure (.zpow (← parseP k (← arg 1)) n)
    | _, _ => throw s!"bad node {op}/{a.size}"
  | _ => throw "bad tree"

def repT : FQRep := fun x => Risch.FF.repCanon x

def shape {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral c _ => s!"integral (n = {n}, logs {c.logs.length}, roots {c.roots.length}, v {if c.v = 0 then "0" else "≠0"})"
  | .notElementary => s!"notElementary (n = {n})"
  | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def answer {k : ℕ} (e : ExprK (FQ k)) : String :=
  match runE (towerBuilderFQ k) repT true e with
  | .viaP _ _ _ r => "viaP " ++ shape r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ shape r
  | .ranGen _ _ _ _ r => "gen " ++ shape r
  | .ranAbsW .. => "absW" | .ranGenW .. => "genW"
  | .ranRel _ _ _ _ _ _ parts => s!"rel ({parts.length} parts: {", ".intercalate (parts.map fun p => shape p.2)})"
  | .refused (.builder w) => "refused builder (" ++ (match w with
      | .undefined => "undefined" | .rootOverLog => "rootOverLog" | .outOfScope m => s!"outOfScope {m}"
      | .internal m => s!"internal {m}") ++ ")"
  | .refused (.unchecked m) => s!"refused unchecked ({m})"
  | .refused .notFree => "refused notFree"
  | .refused .undecided => "refused undecided"

end U5Probe

def main (args : List String) : IO UInt32 := do
  let [file, id] := args | IO.eprintln "usage: u5probe FILE ID"; return 2
  let some js := (Json.parse (← IO.FS.readFile file)).toOption | IO.eprintln "bad json"; return 2
  let some es := js.getArr?.toOption | return 2
  let some e := es.find? (fun e => (e.getObjValAs? String "id").toOption == some id) | IO.eprintln "no entry"; return 2
  let some k := (e.getObjValAs? Nat "k").toOption | return 2
  let some ej := (e.getObjVal? "e").toOption | return 2
  match U5Probe.parseP k ej with
  | .error m => IO.eprintln m; return 2
  | .ok ex =>
    let t0 ← IO.monoMsNow
    let s := U5Probe.answer ex
    IO.println (Json.mkObj [("id", id), ("answer", s), ("ms", (← IO.monoMsNow) - t0)]).compress
    return 0
