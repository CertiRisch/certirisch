/-!
# "Proved in Lean, exactly as shown" is set in one place only (the lead, 2026-12-24)

Template 1 (`Claims.Kind.shownProved`) may be set only by the final check (`Tool/FinalClaim.lean`: `promote`,
`claimFor`); `Tool/Claims.lean` defines and renders it. A route proposes `routeProved` with the tree its theorem is
about, and the final check decides. This test reads every `.lean` file under `Tool/` and fails if any other file names
`shownProved` in code (comments and strings skipped). Reading it goes through `Claims.Kind.isShown`.

**Negative controls** (rule 9): a record setting it, a match on it and a qualified name are flagged; a comment, a
string and `isShown` are not; a character literal `'"'` opens no string; a call of the setters `FinalClaim.promote` or
`claimFor` outside `Tool/FinalClaim.lean` and `Run.finalClaim`'s body is flagged. `web/` is read too. Non-vacuity:
`Tool/FinalClaim.lean` itself is flagged when not excluded, and at least 30 files are read.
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
  -- a character literal (`'"'`, `'\\''`) outside comments and strings: skipped, so its quote opens no string
  | '\'' :: '\\' :: _ :: '\'' :: r, 0, false => ' ' :: strip r 0 false
  | '\'' :: c :: '\'' :: r, 0, false => (if c == '\n' then ['\n'] else [' ']) ++ strip r 0 false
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

/-- Each (line number, token) in code calling the setters `FinalClaim.promote` or `FinalClaim.claimFor`. -/
def setterUses (src : String) : List (Nat × String) :=
  (codeLines src).zipIdx.flatMap fun (l, i) =>
    ((tokens l).filter fun t => ["promote", "claimFor"].any fun b => t == b || t.endsWith ("." ++ b)).map ((i + 1, ·))

/-- The lines of `def finalClaim` in `Tool/Run.lean`: from its `def` to the next top-level `def` or doc comment. -/
def finalClaimLines (src : String) : Nat × Nat :=
  let ls := (src.splitOn "\n").zipIdx
  let start := (ls.find? fun (l, _) => l.startsWith "def finalClaim").map (·.2 + 1) |>.getD 0
  let stop := (ls.find? fun (l, i) => i + 1 > start && (l.startsWith "def " || l.startsWith "/--" ||
    l.startsWith "partial def ")).map (·.2) |>.getD ls.length
  (start, stop)

-- negative controls: flagged
#guard !(uses "  claim := { kind := .shownProved, where_ := cw }").isEmpty
#guard !(uses "  | .shownProved => true").isEmpty
#guard !(uses "  Claims.Kind.shownProved").isEmpty
-- a character literal does not open a string (analytic's probe, 2026-12-24)
#guard !(uses "def q := '\"'\ndef r := { c with kind := .shownProved }").isEmpty
#guard !(setterUses "  claim := FinalClaim.promote o.claim").isEmpty
-- not flagged
#guard (uses "  -- template 1 (`.shownProved`) is the final check's").isEmpty
#guard (uses "  s!\"shownProved\"").isEmpty
#guard (uses "  if k.isShown then x else y").isEmpty

def allowed : List String := ["Tool/Claims.lean", "Tool/FinalClaim.lean"]

#eval show IO Unit from do
  let fs := ((← System.FilePath.walkDir "Tool") ++ (← System.FilePath.walkDir "web")).filter fun f =>
    f.extension == some "lean" && (f.toString.splitOn ".lake").length == 1
  if fs.size < 30 then throw (IO.userError s!"only {fs.size} files under Tool/ and web/: run from the repository root")
  let mut bad : Array String := #[]
  let mut finalFlagged := false
  for f in fs do
    let src ← IO.FS.readFile f
    let us := uses src
    if f.toString == "Tool/FinalClaim.lean" then finalFlagged := !us.isEmpty
    if !allowed.contains f.toString then
      for (n, t) in us do bad := bad.push s!"{f}:{n}: {t}"
    -- the setters: only in Tool/FinalClaim.lean, and in Tool/Run.lean only inside `def finalClaim`
    if f.toString != "Tool/FinalClaim.lean" then
      let (a, b) := if f.toString == "Tool/Run.lean" then finalClaimLines src else (0, 0)
      for (n, t) in setterUses src do
        unless a ≤ n && n ≤ b do bad := bad.push s!"{f}:{n}: {t} (outside finalClaim)"
  unless finalFlagged do throw (IO.userError "the scan did not flag Tool/FinalClaim.lean's own use (non-vacuity)")
  unless bad.isEmpty do
    throw (IO.userError ("template 1 set outside the final check (use routeProved and let FinalClaim decide):\n" ++
      "\n".intercalate bad.toList))

end Risch.Tool.TestOnlyFinalClaim
