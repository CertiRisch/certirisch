import Tool.Coverage

/-!
# ADR 0070 U2r: the coverage manifest cannot drift

`coverage.json` is the one source of the banner's summary, `:about` and the README block (amendment 3). Checks:
- the copy embedded at build time equals the file (a stale build fails);
- the README's block equals `Coverage.markdown` on the manifest;
- the manifest parses, and every class has both a library and a tool status from the allowed four.
The theorem names it cites are checked in `Test/Adr70CoverageNames.lean` (it imports the modules that state them).

**Negative controls** (rule 9): an edited README line fails the block comparison; a missing end marker fails it;
a manifest with an unknown status or a missing class list fails the checks.
-/

open Risch.Tool.Coverage

namespace Risch.Tool.TestCoverage

/-- The README's block, from the begin marker to the end marker's line inclusive. -/
def block (readme : String) : Option String :=
  let ls := readme.splitOn "\n"
  let start := ls.dropWhile (fun l => !l.startsWith "<!-- coverage:begin")
  match start.findIdx? (·.startsWith "<!-- coverage:end") with
  | some k => some ("\n".intercalate (start.take (k + 1)) ++ "\n")
  | none => none

def statuses : List String := ["decides", "decides-conditional", "answers-some", "not-yet"]

def wellFormed (m : Manifest) : Bool :=
  !m.classes.isEmpty && m.classes.all fun c =>
    statuses.contains c.library.status && statuses.contains c.tool.status && c.short != "" && c.plain != ""

#guard (parse raw).isOk
#guard wellFormed manifest
#guard manifest.classes.length == 7
-- the summary is about the tool: today it decides two classes
#guard (summary manifest).contains "    rational functions · exp/log expressions"

-- controls for the well-formedness check
#guard !wellFormed { manifest with classes := [] }
#guard !wellFormed { manifest with
  classes := manifest.classes.map fun c => { c with tool := { c.tool with status := "decides-mostly" } } }
#guard !(parse "{\"project\": {}}").isOk

-- the embedded copy and the README block
#eval show IO Unit from do
  let file ← IO.FS.readFile "coverage.json"
  unless file == raw do
    throw (IO.userError "the embedded coverage.json differs from the file: rebuild (lake build CertiRischTool)")
  let readme ← IO.FS.readFile "README.md"
  unless block readme == some markdown do
    throw (IO.userError "README.md's coverage block differs from `certirisch --coverage-markdown`: paste its output")
  -- controls
  let edited := readme.replace "| rational functions | decides | decides |" "| rational functions | decides | decides! |"
  if edited == readme then throw (IO.userError "control: the README edit did not apply")
  if block edited == some markdown then throw (IO.userError "control: an edited README line was accepted")
  let cut := readme.replace "<!-- coverage:end -->" ""
  if block cut == some markdown then throw (IO.userError "control: a README without the end marker was accepted")
  IO.println "coverage: embedded copy current; README block current; controls rejected"

end Risch.Tool.TestCoverage
