/-!
# ADR 0077 B2: no bare display checker in the tool

The tool may say "proved as printed" only through `Tool/Proved.lean`'s bundled checks, each of which runs a display
checker together with every condition its theorem needs (the lead, 2026-12-23, after a bare `checkQ` call left out
`SegOK`). This test reads every `.lean` file under `Tool/` and fails if any file other than `Tool/Proved.lean` names
`checkT`, `checkQ`, `checkC`, `checkR`, `checkA` or `checkFloor` in code (comments and string literals are skipped).

**Negative controls** (rule 9): `bareCalls` flags a bare call, a qualified one, one in a lambda and one followed by
`⟨`; it does not flag a comment, a doc comment, a string, or a longer name (`checkT_antiderivOn`). The scan is
non-vacuous: it reads at least 30 files, and `Tool/Proved.lean` itself is flagged when it is not excluded.
-/

namespace Risch.Tool.TestProvedBundles

def banned : List String := ["checkT", "checkQ", "checkC", "checkR", "checkA", "checkFloor"]

def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- The code of a file: line comments, (doc) block comments and string literals blanked out. `depth` is the block
comment nesting, `inStr` whether inside a string literal; the result keeps the newlines. -/
partial def strip : List Char → Nat → Bool → List Char
  | [], _, _ => []
  | '\n' :: r, d, s => '\n' :: strip r d s
  | '/' :: '-' :: r, d, false => strip r (d + 1) false
  | '-' :: '/' :: r, d + 1, false => strip r d false
  | '-' :: '-' :: r, 0, false => strip (r.dropWhile (· != '\n')) 0 false
  | '\\' :: _ :: r, d, s => strip r d s
  | '"' :: r, 0, s => ' ' :: strip r 0 (!s)
  | c :: r, 0, false => c :: strip r 0 false
  | _ :: r, d, s => strip r d s

def codeLines (src : String) : List String :=
  (String.ofList (strip src.toList 0 false)).splitOn "\n"

/-- The identifier-like tokens of a line. -/
def tokens (l : String) : List String :=
  ((l.toList.splitBy fun a b => identChar a == identChar b).filter fun g => g.all identChar).map String.ofList

/-- Each (line number, token) in code naming a banned checker, bare or qualified. -/
def bareCalls (src : String) : List (Nat × String) :=
  (codeLines src).zipIdx.flatMap fun (l, i) =>
    ((tokens l).filter fun t => banned.any fun b => t == b || t.endsWith ("." ++ b)).map ((i + 1, ·))

-- negative controls: flagged
#guard !(bareCalls "  if checkT d f then x else y").isEmpty
#guard !(bareCalls "  Risch.Display.checkQ d f w && true").isEmpty
#guard !(bareCalls "  ws.any (fun w => Display.checkQ ⟨d, []⟩ f w)").isEmpty
#guard !(bareCalls "  cands.find? (checkC⟨d, []⟩ f C W ·)").isEmpty
#guard !(bareCalls "def a := 1\n/- c -/ def b := checkR d f wit").isEmpty
#guard !(bareCalls "  if Atoms.checkA e.A e.B d f e.c e.x₀ e.pv then x else y").isEmpty
-- not flagged
#guard (bareCalls "  -- checkT is bundled in Proved").isEmpty
#guard (bareCalls "/-- uses `checkQ` with `SegOK` -/\ndef x := 1").isEmpty
#guard (bareCalls "/- outer /- inner checkC -/ still checkC -/ def y := 2").isEmpty
#guard (bareCalls "  some (txt, \"checkT\")").isEmpty
#guard (bareCalls "  exact checkT_antiderivOn env h hI").isEmpty
#guard (bareCalls "  exact checkA_sound h").isEmpty
#guard (bareCalls "  Proved.byT d f && Proved.byQ d f w none none").isEmpty

/-- Every `.lean` file under `Tool/`. -/
def toolFiles : IO (Array System.FilePath) := do
  let all ← System.FilePath.walkDir "Tool"
  return all.filter (·.extension == some "lean")

#eval show IO Unit from do
  let fs ← toolFiles
  if fs.size < 30 then throw (IO.userError s!"only {fs.size} files under Tool/: run from the repository root")
  let mut bad : Array String := #[]
  let mut provedFlagged := false
  for f in fs do
    let calls := bareCalls (← IO.FS.readFile f)
    if f.toString == "Tool/Proved.lean" then
      provedFlagged := !calls.isEmpty
    else
      for (n, t) in calls do bad := bad.push s!"{f}:{n}: {t}"
  -- non-vacuity: the bundle file itself names the checkers
  unless provedFlagged do throw (IO.userError "the scan did not flag Tool/Proved.lean's own checker calls")
  unless bad.isEmpty do
    throw (IO.userError ("bare display checker calls outside Tool/Proved.lean (use Proved.byT/byQ/byC/byA):\n" ++
      "\n".intercalate bad.toList))

end Risch.Tool.TestProvedBundles
