import Tool.Run
import Tool.Coverage
import Tool.Tutorial
import Tool.License
import Tool.Latex
import Tool.Content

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
  /-- The last answer, as the structured result (UR: the REPL renders results, like every front end). -/
  last : Option Result := none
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

/-- The output of one integrand under the current settings: the structured result, laid out. -/
def render (st : State) (r : Result) : String :=
  if st.json then (Lean.ToJson.toJson r).pretty ++ "\n"
  else if st.details then r.toDetails st.style (width := st.width)
  else r.toText st.style (dim := st.dim) (width := st.width)

/-- The REPL's result for an integrand, computed in this process (scripted sessions, the tour). -/
def evalHere (line : String) : Result := (run line).toResult "repl"

/-- `:as ascii` on the last answer (ADR 0070 amendment 3, "Output formats"). -/
def asAscii (st : State) : String :=
  match st.last with
  | none => Content.noAnswerYet
  | some r =>
    match r.verdict, r.ascii_form with
    | "integral", some a =>
      a ++ "\n" ++ (match r.ascii_note with | some n => s!"Note: {n}\n" | none => "")
    | "integral", none =>
      let shown := Display.asciiText ((r.antiderivative.map (·.text)).getD "") (Display.usedNames r.input)
      s!"{shown}\n{Explain.asciiUnreadableRepl}\n"
    | _, _ => "The last input has no antiderivative to print.\n"

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Expand `!n` / `!!` against the session history. -/
def expandBang (st : State) (line : String) : Except String String :=
  if line == "!!" then
    match st.history.back? with
    | some h => .ok h
    | none => .error Content.noEarlierInput
  else
    match (line.drop 1).toString.trimAscii.toString.toNat? with
    | some n =>
      if 1 ≤ n && n ≤ st.history.size then .ok st.history[n - 1]!
      else .error (Content.noInputNumber n)
    | none => .error Content.bangHelp

/-- An integrand line, with its result (computed here, or by a child process under the time limit). -/
def runLine (st : State) (line : String) (echo : Bool) (o : Result) : State × Reply :=
  let st' := { st with history := st.history.push line, last := some o }
  let offer := if o.kind == "unsupported" && Latex.looksLike line then Latex.toPlain line else none
  -- LaTeX with a plain equivalent: in the REPL, one short line before the [Y/n] offer, without the refusal's
  -- prefix and examples (the lead, 2026-12-16; the one-shot CLI keeps both, exit code 2)
  let body := match offer with
    | some p =>
      let t := Content.latexOffer p
      if st.style == .ascii then Display.asciiText t else t
    | none => render st o ++ "\n"
  (st', { out := (if echo then s!"{prompt st.style}{line}\n" else "") ++ body, record := some line,
          offer := offer })

/-- UR: the integrand a line would run (after `!n` / `!!` expansion), if it is one: so the terminal side can run it
in a child process under the time limit before `step`, which then uses that result. Agrees with `stepCore` by
construction (the same tests in the same order). -/
def pending (st : State) (line : String) : Option String :=
  let l := line.trimAscii.toString
  if l.isEmpty then none
  else if l.startsWith "!" then (expandBang st l).toOption
  else if l.startsWith ":" then none
  else some l

/-- One line of the loop, before the ASCII fallback. `eval` gives an integrand's result. -/
def stepCore (st : State) (line : String) (eval : String → Result := evalHere) : State × Reply :=
  let l := line.trimAscii.toString
  if l.isEmpty then (st, {}) else
  if l.startsWith "!" then
    match expandBang st l with
    | .ok h => runLine st h true (eval h)
    | .error m => (st, { out := m ++ "\n" })
  else if l.startsWith ":" then
    let ws := (l.splitOn " ").filter (· ≠ "")
    match ws with
    | [":quit"] | [":q"] | [":exit"] => (st, { quit := true })
    | [":help"] | [":h"] | [":?"] => (st, { out := Content.help })
    | [":details"] =>
      let st' := { st with details := !st.details }
      (st', { out := Content.expertView st'.details })
    | [":json"] =>
      let st' := { st with json := !st.json }
      (st', { out := Content.jsonOutput st'.json })
    | [":history"] =>
      if st.history.isEmpty then (st, { out := Content.noInputs }) else
      let lines := (st.history.toList.zipIdx.map fun (h, i) => s!"{(i + 1 : Nat)}  {h}\n")
      (st, { out := String.join lines })
    | [":about"] => (st, { out := Content.about, logo := true })
    | [":license"] | [":licence"] => (st, { out := Content.license })
    | [":version"] => (st, { out := Content.version (st.style == .unicode) })
    | [":tutorial"] => (st, { tutorial := true })
    | [":as", "ascii"] => (st, { out := asAscii st })
    | [":as", f] =>
      if ["sympy", "mathematica", "latex"].contains f then
        (st, { out := Content.asLater f })
      else (st, { out := Content.asUnknown f })
    | [":as"] => (st, { out := Content.asBare })
    | c :: _ =>
      (st, { out := Content.unknownCommand c (Explain.closestIn commands c) })
    | [] => (st, {})
  else runLine st l false (eval l)

/-- **One line of the loop.** Under the ASCII fallback every reply is ASCII (`:help` and `:about` included). -/
def step (st : State) (line : String) (eval : String → Result := evalHere) : State × Reply :=
  let (st', r) := stepCore st line eval
  (st', if st.style == .ascii then { r with out := Display.asciiText r.out (Display.usedNames line) } else r)

/-! ## `:tutorial` (the pauses are in `Main`) -/

/-- One tour example: its explanation, the input at the prompt, and the live output. -/
def tourText (st : State) (ex : Tutorial.Example) (i n : Nat) : String :=
  let t := s!"\nExample {i} of {n}. {ex.explanation}\n{prompt st.style}{ex.input}\n" ++ render st (evalHere ex.input)
  if st.style == .ascii then Display.asciiText t (Display.usedNames ex.input) else t

def tourPause (_ : Display.Style) : String := Content.tourPause

def tourEnd (_ : Display.Style) : String := Content.tourEnd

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
