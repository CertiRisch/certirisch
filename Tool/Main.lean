import Tool.Run

/-!
# ADR 0070: `certirisch`, the command-line tool

`certirisch [--details | --json] EXPR`: integrates `EXPR` (ordinary notation, the variable `x`) with respect to `x`.
By default it prints a plain answer with one explanation line per non-obvious feature (ADR 0070 §9); `--details`
adds the covering theorems, the readings and the checked form; `--json` prints everything as one JSON object.
Exit code 0 when the run gave a verdict (`integral`, `notElementary`, or a `refused` with its reason), 2 on input
the tool cannot read or does not support yet.

Untrusted code outside the trust base (ADR 0070 §2): the verdict is the library's run; this file only prints it.
-/

open Risch.Tool

def usage : String :=
  "usage: certirisch [--details | --json] EXPR\n" ++ Explain.examples

def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let details := args.contains "--details"
  match args.filter (fun a => a != "--json" && a != "--details") with
  | [s] =>
    let o := run s
    IO.println (if json then o.toJson.pretty else if details then o.toDetails else o.toText)
    return if o.verdict == "parseError" || o.verdict == "unsupported" || o.verdict == "needsInput" then 2 else 0
  | _ => IO.eprintln usage; return 2
