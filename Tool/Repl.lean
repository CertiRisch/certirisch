import Tool.Run
import Tool.Coverage
import Tool.Tutorial
import Tool.License
import Tool.Latex

/-!
# ADR 0070 U2r: the REPL's commands (untrusted)

`step` handles one line of the interactive loop and is pure, so scripted sessions are tested without a terminal
(`Test/Adr70Repl.lean`). The terminal side (line editing, the banner, the history file, `:tutorial`'s pauses) is in
`Tool/Main.lean` and `Tool/LineEdit.lean`.

Commands (ADR 0070 amendment 3): `:help`, `:details`, `:json`, `:quit` (`:q`), `:history`, `!n`, `!!`, `:about`,
`:version`, `:tutorial`, `:as ascii`. Any other line is an integrand (an optional leading `∫` and trailing `dx`).
A malformed line prints the friendly error and the loop goes on.
-/

namespace Risch.Tool.Repl

structure State where
  details : Bool := false
  json : Bool := false
  style : Display.Style := .unicode
  /-- explanation lines dimmed (a terminal that shows it) -/
  dim : Bool := false
  /-- the width notes and long answers wrap to (the terminal's, at most 100) -/
  width : Nat := 100
  /-- The integrands entered this session (`:history`, `!n`). -/
  history : Array String := #[]
  last : Option Outcome := none
  deriving Inhabited

structure Reply where
  out : String := ""
  quit : Bool := false
  /-- Start `:tutorial` (its pauses need the terminal). -/
  tutorial : Bool := false
  /-- The line to record in the persisted history (the expanded input for `!n`). -/
  record : Option String := none
  /-- Show the full logo before the output (`:about`; the terminal side draws it). -/
  logo : Bool := false
  /-- LaTeX input with a plain equivalent: offer to integrate that instead (the REPL asks on a terminal). -/
  offer : Option String := none

def commands : List String :=
  [":help", ":details", ":json", ":quit", ":q", ":history", ":about", ":version", ":tutorial", ":as", ":license"]

def prompt (st : Display.Style) : String := if st == .unicode then "∫ " else "int> "

def help : String :=
  "Type an integrand and press Enter, for example\n" ++
  "  x*exp(x)        1/(x^2 - 1)        log(x)/x        exp(x^2)        t^2 dt\n" ++
  "\n" ++
  "Syntax: + - * / ^ (or **), parentheses, numbers like 3 or 2/5; implicit products such as 2x or x exp(x);\n" ++
  "functions exp, log (also ln), sinh, cosh, tanh, coth, sech, csch. (Square roots, trigonometric functions\n" ++
  "and symbolic constants (letters standing for unknown numbers) are not answered by this version yet.)\n" ++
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
  "  :license           CertiRisch's licence, the third-party notices, the logo's provenance\n" ++
  "  :quit (or :q)      leave (end of input, Ctrl-D, also leaves)\n"

/-- The output of one integrand under the current settings. -/
def render (st : State) (o : Outcome) : String :=
  if st.json then o.toJson.pretty ++ "\n"
  else if st.details then o.toDetails st.style (repl := true)
  else o.toText st.style (repl := true) (dim := st.dim) (width := st.width)

/-- `:as ascii` on the last answer (ADR 0070 amendment 3, "Output formats"). -/
def asAscii (st : State) : String :=
  match st.last with
  | none => "There is no answer yet: type an integrand first.\n"
  | some o =>
    match o.verdict, o.asciiForm with
    | "integral", some a =>
      a ++ "\n" ++
      (if o.answer.isSome && o.display != o.answer then
        "Note: log(u) is the form the checker reads; on the real line it means log|u|.\n" else "")
    | "integral", none =>
      let shown := Display.asciiText (o.display.getD "")
      s!"{shown}\n(not readable back: this answer uses something the input syntax cannot express yet: arctan, ⌊…⌋, " ++
        "|…| or a sum over the roots of a polynomial)\n"
    | _, _ => "The last input has no antiderivative to print.\n"

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Expand `!n` / `!!` against the session history. -/
def expandBang (st : State) (line : String) : Except String String :=
  if line == "!!" then
    match st.history.back? with
    | some h => .ok h
    | none => .error "There is no earlier input yet."
  else
    match (line.drop 1).toString.trimAscii.toString.toNat? with
    | some n =>
      if 1 ≤ n && n ≤ st.history.size then .ok st.history[n - 1]!
      else .error s!"There is no input number {n}; :history lists them."
    | none => .error "After ! write a number from :history (such as !2), or !! for the last input."

/-- An integrand line. -/
def runLine (st : State) (line : String) (echo : Bool) : State × Reply :=
  let o := run line
  let st' := { st with history := st.history.push line, last := some o }
  let offer := if o.kind == "unsupported" && Latex.looksLike line then Latex.toPlain line else none
  -- LaTeX with a plain equivalent: in the REPL, one short line before the [Y/n] offer, without the refusal's
  -- prefix and examples (the lead, 2026-12-16; the one-shot CLI keeps both, exit code 2)
  let body := match offer with
    | some p =>
      let t := s!"This looks like LaTeX, which isn't read directly yet. In plain notation: {p}\n"
      if st.style == .ascii then Display.asciiText t else t
    | none => render st o ++ "\n"
  (st', { out := (if echo then s!"{prompt st.style}{line}\n" else "") ++ body, record := some line,
          offer := offer })

/-- One line of the loop, before the ASCII fallback. -/
def stepCore (st : State) (line : String) : State × Reply :=
  let l := line.trimAscii.toString
  if l.isEmpty then (st, {}) else
  if l.startsWith "!" then
    match expandBang st l with
    | .ok h => runLine st h true
    | .error m => (st, { out := m ++ "\n" })
  else if l.startsWith ":" then
    let ws := (l.splitOn " ").filter (· ≠ "")
    match ws with
    | [":quit"] | [":q"] | [":exit"] => (st, { quit := true })
    | [":help"] | [":h"] | [":?"] => (st, { out := help })
    | [":details"] =>
      let st' := { st with details := !st.details }
      (st', { out := s!"Expert view {onOff st'.details}.\n" })
    | [":json"] =>
      let st' := { st with json := !st.json }
      (st', { out := s!"JSON output {onOff st'.json}.\n" })
    | [":history"] =>
      if st.history.isEmpty then (st, { out := "No inputs yet.\n" }) else
      let lines := (st.history.toList.zipIdx.map fun (h, i) => s!"{(i + 1 : Nat)}  {h}\n")
      (st, { out := String.join lines })
    | [":about"] => (st, { out := Coverage.about ++ "\n", logo := true })
    | [":license"] | [":licence"] => (st, { out := License.text })
    | [":version"] => (st, { out := Coverage.versionLine (st.style == .unicode) ++ "\n" })
    | [":tutorial"] => (st, { tutorial := true })
    | [":as", "ascii"] => (st, { out := asAscii st })
    | [":as", f] =>
      if ["sympy", "mathematica", "latex"].contains f then
        (st, { out := s!":as {f} comes in a later version; :as ascii works now.\n" })
      else (st, { out := s!"Unknown format {f}; :as ascii is the one available now.\n" })
    | [":as"] => (st, { out := "Write :as ascii.\n" })
    | c :: _ =>
      let sugg := match Explain.closestIn commands c with
        | some s => s!" Did you mean {s}?"
        | none => ""
      (st, { out := s!"Unknown command {c}.{sugg} :help lists the commands.\n" })
    | [] => (st, {})
  else runLine st l false

/-- **One line of the loop.** Under the ASCII fallback every reply is ASCII (`:help` and `:about` included). -/
def step (st : State) (line : String) : State × Reply :=
  let (st', r) := stepCore st line
  (st', if st.style == .ascii then { r with out := Display.asciiText r.out } else r)

/-! ## `:tutorial` (the pauses are in `Main`) -/

/-- One tour example: its explanation, the input at the prompt, and the live output. -/
def tourText (st : State) (ex : Tutorial.Example) (i n : Nat) : String :=
  let t := s!"\nExample {i} of {n}. {ex.explanation}\n{prompt st.style}{ex.input}\n" ++ render st (run ex.input)
  if st.style == .ascii then Display.asciiText t else t

def tourPause (_ : Display.Style) : String := "(Enter for the next example, :quit to stop) "

def tourEnd (_ : Display.Style) : String :=
  "\nThat's the tour. Type an integrand to try your own; :help lists the syntax and the commands."

/-- A whole scripted session (the tests' driver): the concatenated replies, stopping at `:quit`. -/
def session (lines : List String) (st : State := {}) : String := Id.run do
  let mut st := st
  let mut out := ""
  for l in lines do
    let (st', r) := step st l
    st := st'
    out := out ++ r.out
    if r.quit then break
  return out

end Risch.Tool.Repl
