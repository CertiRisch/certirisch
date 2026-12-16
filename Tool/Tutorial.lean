import Tool.Run

/-!
# ADR 0070 U2r: the tutorial's examples (untrusted)

`docs/tutorial.md` is the tutorial's one source (ADR 0070 amendment 3, "The tutorial pointer and `:tutorial`"),
embedded at build time. A worked example is a block

    <!-- example [tour] -->
    a short plain explanation
    ```input
    the input
    ```
    ```output
    the expected default output
    ```
    <!-- /example -->

and the ones marked `tour` are the ones `:tutorial` walks through, in order. `Test/Adr70Tutorial.lean` checks that
the embedded copy equals the file, that each expected output is the tool's live output, and that the tour shows
exactly the marked examples.
-/

namespace Risch.Tool.Tutorial

def raw : String := include_str "../docs/tutorial.md"

structure Example where
  explanation : String
  input : String
  expected : String
  tour : Bool
  deriving Inhabited, Repr

/-- The text of the fenced block ```` ```tag ```` in `ls`, and its explanation (the lines before the first fence). -/
def fenced (ls : List String) (tag : String) : String :=
  let after := (ls.dropWhile (· != s!"```{tag}")).drop 1
  "\n".intercalate (after.takeWhile (· != "```"))

partial def parseAux (ls : List String) (acc : Array Example) : Array Example :=
  match ls.dropWhile (fun l => !l.startsWith "<!-- example") with
  | [] => acc
  | open_ :: rest =>
    let body := rest.takeWhile (· != "<!-- /example -->")
    let rest' := (rest.dropWhile (· != "<!-- /example -->")).drop 1
    -- one paragraph: the file's line breaks are only wrapping (UT-1, G27)
    let expl := " ".intercalate ((body.takeWhile (fun l => !l.startsWith "```")).filter (· ≠ ""))
    let ex : Example :=
      { explanation := expl, input := fenced body "input", expected := fenced body "output"
        tour := (open_.splitOn " tour").length > 1 }
    parseAux rest' (acc.push ex)

def parse (s : String) : Array Example := parseAux (s.splitOn "\n") #[]

def examples : Array Example := parse raw

def tour : Array Example := examples.filter (·.tour)

end Risch.Tool.Tutorial
