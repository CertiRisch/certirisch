import Tool.Repl

/-!
# ADR 0070 U2r: the tutorial cannot drift

`docs/tutorial.md` is the tutorial's one source (amendment 3). Checks:
- the copy embedded at build time equals the file;
- each example's expected output equals the tool's live default output (Unicode);
- `:tutorial` shows exactly the examples marked `tour`, in order, each with its input and live output.

**Negative controls** (rule 9): an edited expected output fails the comparison; an example whose marker loses
`tour` leaves the tour.
-/

open Risch.Tool

namespace Risch.Tool.TestTutorial

def agrees (ex : Tutorial.Example) : Bool := (run ex.input).toText ++ "" == ex.expected ++ "\n"

#guard Tutorial.examples.size ≥ 4
#guard Tutorial.examples.all agrees
#guard Tutorial.tour.size ≥ 3
#guard Tutorial.tour.toList.map (·.input) ==
  (Tutorial.examples.toList.filter (·.tour)).map (·.input)
-- the tour's text: example i of n, its explanation, the input at the prompt, and the live output
#guard Tutorial.tour.toList.zipIdx.all fun (ex, i) =>
  let t := Repl.tourText {} ex (i + 1) Tutorial.tour.size
  (t.splitOn s!"Example {i + 1} of {Tutorial.tour.size}. {ex.explanation}\n∫ {ex.input}\n{(run ex.input).toText (repl := true)}").length > 1

-- controls
#guard !agrees { Tutorial.examples[0]! with expected := Tutorial.examples[0]!.expected.replace "+ C" "+ K" }
#guard ((Tutorial.parse (Tutorial.raw.replace "<!-- example tour -->" "<!-- example -->")).filter (·.tour)).size == 0

#eval show IO Unit from do
  let file ← IO.FS.readFile "docs/tutorial.md"
  unless file == Tutorial.raw do
    throw (IO.userError "the embedded docs/tutorial.md differs from the file: rebuild (lake build CertiRischTool)")
  IO.println "tutorial: embedded copy current"

end Risch.Tool.TestTutorial
