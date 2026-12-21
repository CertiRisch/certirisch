import Tool.Coverage
import Tool.License
import Tool.Syntax
import Tool.Explain
import Tool.Display
import Lean.Data.Json

/-!
# ADR 0070 UR (§27): the command content, in one table

Every text the REPL's commands print, and its interaction messages, live here as data: `:help` (its capability
sentence generated from the coverage manifest and its function list from the parser, so it cannot go stale), `:about`,
`:license`, `:version`, the toggles' replies, `:history`'s and `!n`'s messages, `:as`'s replies, the unknown-command
reply, the LaTeX offer and the tour's lines. Front ends render these; `certirisch --content KEY [--json]` prints
any keyed entry, so the web page and the Python API show the same words.
-/

open Lean (Json)

namespace Risch.Tool.Content

/-- UR (ADR 0070 §27): `:help`'s capability sentence, generated from the coverage manifest (`coverage.json`, the
banner's and `:about`'s source too), so it cannot go stale: before UR it still said trigonometric functions were not
answered. -/
def helpCoverage (m : Coverage.Manifest := Coverage.manifest) : String :=
  let answered := (m.classes.filter (·.tool.status != "not-yet")).map (·.short)
  -- the banner's shorter names for what isn't answered yet (no jargon such as "superelliptic"); the pinned gloss of
  -- "symbolic" (`Test/Adr70Gloss.lean`) is `helpGloss`, a line of its own
  let notYet := (m.classes.filter (·.tool.status == "not-yet")).map (·.banner)
  s!"Answered by this version: {", ".intercalate answered}." ++
    (if notYet.isEmpty then "" else s!" Not yet: {", ".intercalate notYet}.")

/-- The gloss of "symbolic" when the capability sentence uses it, as a line of its own: wrapped with the sentence, it
was split across lines ("standing" / "for") once the sentence grew (the coverage rows of ADR 0070 §28.19). -/
def helpGloss (m : Coverage.Manifest := Coverage.manifest) : String :=
  if ((helpCoverage m).splitOn "symbolic").length ≥ 2 then "(Symbolic constants are letters standing for unknown numbers.)\n"
  else ""

/-- UR: the function names, from the parser's own list (`fnNames`). -/
def helpFunctions : String := ", ".intercalate fnNames

def help : String :=
  "Type an integrand and press Enter, for example\n" ++
  "  x*exp(x)        1/(x^2 - 1)        log(x)/x        exp(x^2)        t^2 dt\n" ++
  "\n" ++
  "Syntax: + - * / ^ (or **), parentheses, numbers like 3 or 2/5; implicit products such as 2x or x exp(x).\n" ++
  s!"Functions: {helpFunctions}.\n" ++
  String.join ((Display.wrapWords helpCoverage 100 "").map (· ++ "\n")) ++ helpGloss ++
  "Variables and constants are single letters. The variable is x if x appears, else the one letter that\n" ++
  "appears; a trailing d names it explicitly (t^2 dt). Other letters are constants.\n" ++
  "Reserved: e (Euler's number, 2.718…), i (the imaginary unit, i² = −1), pi or π (3.14159…).\n" ++
  "A leading ∫ and a trailing dx are optional.\n" ++
  "\n" ++
  "Reading the answers:\n" ++
  String.join ([Explain.absLog, Explain.pieces, Explain.inputLog, Explain.notElementary,
    "Every answer and every \"not elementary\" comes with a proof checked by Lean; :details shows the theorem."].map
    fun l => s!"  • {l}\n") ++
  "\n" ++
  "Commands:\n" ++
  "  :help              this text\n" ++
  "  :details           show or hide the expert view (theorems, checked form, certificate)\n" ++
  "  :json              show or hide JSON output\n" ++
  "  :as ascii          the last answer in the form the parser reads back\n" ++
  "  :history           the integrands of this session; !n runs number n again, !! the last one\n" ++
  "  :about             what this tool and the library cover\n" ++
  "  :version           the version line\n" ++
  "  :tutorial          a short guided tour\n" ++
  "  :license           CertiRisch's license, the third-party notices, the logo's provenance\n" ++
  "  :quit (or :q)      leave (end of input, Ctrl-D, also leaves)\n"


def about : String := Coverage.about ++ "\n"
def license : String := License.text
def version (unicode : Bool := true) : String := Coverage.versionLine unicode ++ "\n"

def onOff (b : Bool) : String := if b then "on" else "off"
def expertView (b : Bool) : String := s!"Expert view {onOff b}.\n"
def jsonOutput (b : Bool) : String := s!"JSON output {onOff b}.\n"
def noInputs : String := "No inputs yet.\n"
def noAnswerYet : String := "There is no answer yet: type an integrand first.\n"
def noEarlierInput : String := "There is no earlier input yet."
def noInputNumber (n : Nat) : String := s!"There is no input number {n}; :history lists them."
def bangHelp : String := "After ! write a number from :history (such as !2), or !! for the last input."
def latexOffer (p : String) : String := s!"This looks like LaTeX, which isn't read directly yet. In plain notation: {p}\n"
def asLater (f : String) : String := s!":as {f} comes in a later version; :as ascii works now.\n"
def asUnknown (f : String) : String := s!"Unknown format {f}; :as ascii is the one available now.\n"
def asBare : String := "Write :as ascii.\n"
def unknownCommand (c : String) (sugg : Option String) : String :=
  s!"Unknown command {c}.{match sugg with | some s => s!" Did you mean {s}?" | none => ""} :help lists the commands.\n"
def tourPause : String := "(Enter for the next example, :quit to stop) "
def tourEnd : String :=
  "\nThat's the tour. Type an integrand to try your own; :help lists the syntax and the commands."

/-- The keyed entries (`--content KEY`). -/
def table : List (String × String) :=
  [("help", help), ("about", about), ("license", license), ("version", version),
   ("still-working", Explain.stillWorking), ("stopped", Explain.stopped), ("log-form-note", Explain.logFormNote)]

def keys : List String := table.map (·.1)

/-- `--content KEY --json`: `{"key": …, "text": …}`. -/
def json (k : String) : Option Json :=
  (table.lookup k).map fun t => Json.mkObj [("key", Json.str k), ("text", Json.str t)]

end Risch.Tool.Content
