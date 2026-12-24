/-!
# "Proved in Lean, exactly as shown" is set in one place only (the lead, 2026-12-24)

Template 1 (`Claims.Kind.shownProved`) may be set only by the final check (`Tool/FinalClaim.lean`: `promote`,
`claimFor`); `Tool/Claims.lean` defines and renders it. A route proposes `routeProved` with the tree its theorem is
about, and the final check decides. This test reads every `.lean` file under `Tool/` and fails if any other file names
`shownProved` in code (comments and strings skipped). Reading it goes through `Claims.Kind.isShown`.

**Negative controls** (rule 9): a record setting it, a match on it and a qualified name are flagged; a comment, a
string and `isShown` are not. Non-vacuity: `Tool/FinalClaim.lean` itself is flagged when not excluded, and at least 30
files are read.
-/

namespace Risch.Tool.TestOnlyFinalClaim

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


/-- Each (line number, token) in code naming `shownProved`, bare, with a dot, or qualified. -/
def uses (src : String) : List (Nat × String) :=
  (codeLines src).zipIdx.flatMap fun (l, i) =>
    ((tokens l).filter fun t => t == "shownProved" || t.endsWith ".shownProved").map ((i + 1, ·))

-- negative controls: flagged
#guard !(uses "  claim := { kind := .shownProved, where_ := cw }").isEmpty
#guard !(uses "  | .shownProved => true").isEmpty
#guard !(uses "  Claims.Kind.shownProved").isEmpty
-- not flagged
#guard (uses "  -- template 1 (`.shownProved`) is the final check's").isEmpty
#guard (uses "  s!\"shownProved\"").isEmpty
#guard (uses "  if k.isShown then x else y").isEmpty

def allowed : List String := ["Tool/Claims.lean", "Tool/FinalClaim.lean"]

#eval show IO Unit from do
  let fs := (← System.FilePath.walkDir "Tool").filter (·.extension == some "lean")
  if fs.size < 30 then throw (IO.userError s!"only {fs.size} files under Tool/: run from the repository root")
  let mut bad : Array String := #[]
  let mut finalFlagged := false
  for f in fs do
    let us := uses (← IO.FS.readFile f)
    if f.toString == "Tool/FinalClaim.lean" then finalFlagged := !us.isEmpty
    if !allowed.contains f.toString then
      for (n, t) in us do bad := bad.push s!"{f}:{n}: {t}"
  unless finalFlagged do throw (IO.userError "the scan did not flag Tool/FinalClaim.lean's own use (non-vacuity)")
  unless bad.isEmpty do
    throw (IO.userError ("template 1 set outside the final check (use routeProved and let FinalClaim decide):\n" ++
      "\n".intercalate bad.toList))

end Risch.Tool.TestOnlyFinalClaim
