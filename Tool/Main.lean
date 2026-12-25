import Tool.Repl
import Tool.LineEdit
import Tool.Banner
import Tool.Tutorial
import Std.Async.Signal

/-!
# ADR 0070: `certirisch`, the command-line tool

    certirisch [--details | --json] [--ascii] EXPR      one integrand
    certirisch --format=ascii EXPR                       only the antiderivative, for scripts
    certirisch [--no-banner] [--no-history] [--history-file PATH] [--details] [--json] [--ascii]
                                                         the interactive loop (no EXPR)
    certirisch --version | --coverage-markdown | --help

One integrand: integrates `EXPR` (ordinary notation) with respect to its variable. By default it prints a plain
answer with one explanation line per non-obvious feature (ADR 0070 §9); `--details` adds the covering theorems,
the readings and the checked form; `--json` prints everything as one JSON object. Exit code 0 when the run gave a
antiderivative, 1 for a proof that none is elementary (a definite result), 2 when it does not answer
(`notAnswered`), 64 for a usage error; the same with `--json` and `--format` (the lead, 2026-12-16). `--format=ascii` prints only the antiderivative, in the form the parser reads back, on standard
output (the explanation and conditions on standard error); a `notElementary` or a refusal prints nothing on
standard output and exits 1.

With no integrand, the interactive loop (U2r): the prompt `∫ ` (`int> ` under the ASCII fallback), the banner when
standard output is a terminal, line editing and the persisted history when standard input is a terminal
(`Tool/LineEdit.lean`), plain lines otherwise.

Untrusted code outside the trust base (ADR 0070 §2): the verdict is the library's run; this file only prints it.
-/

open Risch.Tool

def usage : String :=
  "usage: certirisch [--details | --json] [--ascii] EXPR\n" ++
  "       certirisch --format=ascii EXPR\n" ++
  "       certirisch            (no EXPR: the interactive prompt; --no-banner, --no-history, --history-file PATH)\n" ++
  "       certirisch --version | --coverage-markdown | --help | --content KEY [--json]\n" ++
  "       --time-limit S: stop a run after S seconds (default 60; 0: no limit) and say \"Not answered (time limit)\"\n" ++
  "       --width N: wrap the text answer at N columns (20 to 100; default: the terminal's width, at most 100)\n" ++
  "Exit codes (the same with --json and --format): 0 an antiderivative; 1 proved not elementary, a definite\n" ++
  "result and not a failure (with `set -e`, test for it: `certirisch EXPR || [ $? -eq 1 ]`); 2 not answered (input\n" ++
  "not read or not supported, a time limit, or an answer the chosen --format cannot express); 64 a usage\n" ++
  "error; 130 stopped with Ctrl-C.\n" ++
  Explain.examples

structure Opts where
  details : Bool := false
  json : Bool := false
  ascii : Bool := false
  format : Option String := none
  noBanner : Bool := false
  noHistory : Bool := false
  historyFile : Option String := none
  version : Bool := false
  coverageMd : Bool := false
  help : Bool := false
  exprs : List String := []
  bad : List String := []
  /-- UR: the time limit in seconds (`--time-limit S`; `0`: none). -/
  timeLimit : Nat := 60
  /-- UR: this process is the child that runs the integrand (internal; the parent enforces the time limit). -/
  internalChild : Bool := false
  /-- ADR 0065 C7a's per-run budget: this process is the grandchild that runs the class runs (internal). -/
  internalC7a : Bool := false
  /-- For the overrun test only (internal): the child waits this many ms before the stopgap pass, as a pass that runs
  long would; `--internal-no-early` turns off printing the plain result first (the test's negative control). -/
  internalStopgapDelay : Nat := 0
  internalNoEarly : Bool := false
  /-- UR: the front end the child's result is worded for (`cli` or `repl`); internal. -/
  internalFront : String := "cli"
  /-- The display-claims check on this integrand (`Outcome.claimsOk`; internal, for the corpus check
  `scripts/claims_corpus.py`): one line of JSON, no time limit (the caller sets one). -/
  internalClaims : Bool := false
  /-- UR: `--content KEY`: print one entry of the command content table (`Tool/Content.lean`). -/
  content : Option String := none
  /-- `--width N`: the text layout's line width (clamped to 20–100; the web pages pass their output box's width). -/
  width : Option Nat := none

def parseArgs : List String → Opts → Opts
  | [], o => o
  | "--details" :: r, o => parseArgs r { o with details := true }
  | "--json" :: r, o => parseArgs r { o with json := true }
  | "--ascii" :: r, o => parseArgs r { o with ascii := true }
  | "--no-banner" :: r, o => parseArgs r { o with noBanner := true }
  | "--no-history" :: r, o => parseArgs r { o with noHistory := true }
  | "--history-file" :: p :: r, o => parseArgs r { o with historyFile := some p }
  | "--version" :: r, o => parseArgs r { o with version := true }
  | "--coverage-markdown" :: r, o => parseArgs r { o with coverageMd := true }
  | "--help" :: r, o => parseArgs r { o with help := true }
  | "--time-limit" :: n :: r, o =>
    match n.toNat? with
    | some k => parseArgs r { o with timeLimit := k }
    | none => parseArgs r { o with bad := o.bad ++ [s!"--time-limit {n}"] }
  | "--width" :: n :: r, o =>
    match n.toNat? with
    | some k => parseArgs r { o with width := some (max 20 (min 100 k)) }
    | none => parseArgs r { o with bad := o.bad ++ [s!"--width {n}"] }
  | "--internal-child" :: r, o => parseArgs r { o with internalChild := true }
  | "--internal-c7a" :: r, o => parseArgs r { o with internalC7a := true }
  | "--internal-stopgap-delay" :: n :: r, o => parseArgs r { o with internalStopgapDelay := n.toNat?.getD 0 }
  | "--internal-no-early" :: r, o => parseArgs r { o with internalNoEarly := true }
  | "--internal-front" :: f :: r, o => parseArgs r { o with internalFront := f }
  | "--internal-claims" :: r, o => parseArgs r { o with internalClaims := true }
  | "--content" :: k :: r, o => parseArgs r { o with content := some k }
  | "-h" :: r, o => parseArgs r { o with help := true }
  | a :: r, o =>
    if a.startsWith "--format=" then parseArgs r { o with format := some (a.drop 9).toString }
    else if a.startsWith "--" then parseArgs r { o with bad := o.bad ++ [a] }
    else parseArgs r { o with exprs := o.exprs ++ [a] }

def getEnvF (keys : List String) : IO (String → Option String) := do
  let mut env : List (String × String) := []
  for k in keys do
    if let some v ← IO.getEnv k then env := (k, v) :: env
  return fun k => env.lookup k

/-- The exit codes (the lead, 2026-12-16), the same in every mode: 0 an antiderivative, 1 proved not elementary (a
definite result, not a failure), 2 not answered, 64 a usage error, 130 stopped with Ctrl-C. -/
def exitCode (r : Result) : UInt32 :=
  match r.verdict with
  | "integral" => 0
  | "notElementary" => 1
  | _ => 2

def usageError : UInt32 := 64

/-- The terminal's rendering settings: dimming and the width (100 off a terminal). -/
def ttyLayout : IO (Bool × Bool × Nat) := do
  let tty ← (← IO.getStdout).isTty
  let dim := tty && (← IO.getEnv "NO_COLOR").isNone && (← IO.getEnv "TERM") != some "dumb"
  let width ← if tty then pure (min 100 (← LineEdit.columns)) else pure 100
  return (tty, dim, width)

/-- **One result, rendered in the requested mode** (UR: layout only; the wording is the result's). -/
def emit (opts : Opts) (st : Display.Style) (r : Result) : IO UInt32 := do
  match opts.format with
  | some "ascii" =>
    match r.verdict, r.ascii_form with
    | "integral", some a =>
      IO.println a
      IO.eprint (Display.asciiText ((match r.holds with | some h => h ++ "\n" | none => "") ++
        (match r.ascii_note with | some n => n ++ "\n" | none => "")))
      return 0
    | "integral", none =>
      IO.eprintln Explain.asciiUnreadableCli
      return 2
    | _, _ =>
      IO.eprint (r.toText .ascii)
      return exitCode r
  | some f =>
    IO.eprintln s!"--format={f} comes in a later version; --format=ascii works now."
    return usageError
  | none =>
    let (_, dim, termWidth) ← ttyLayout
    let width := opts.width.getD termWidth
    IO.print (if opts.json then (Lean.ToJson.toJson r).pretty ++ "\n" else if opts.details then r.toDetails st (width := width)
      else r.toText st (dim := dim) (width := width))
    return exitCode r

/-- **ADR 0065 C7a's per-run budget** (the lead, 2026-12-19, option (a)). In the child, the run first goes as far as the
class runs (`run s (probe := true)`, cheap). If it would call them (verdict `pending`), they run in a grandchild
(`--internal-c7a`, which runs the whole `run s`) for at most `budget` = 3/4 of the time limit (45 s of the default 60);
past it, the answer is `c7aTimeOutcome`: the input was tried and ran out of time. The grandchild is started without
`setsid`, so it is in the child's process group, and the parent's `Child.kill` of the child (the time limit, Ctrl-C)
ends it too. Every other input is answered by the probing run itself (it never reached the class runs). -/
def budgetedRun (opts : Opts) (s : String) (early : Result → IO Unit := fun _ => pure ()) : IO Result := do
  let front := opts.internalFront
  let t0 ← IO.monoMsNow
  let o := run s (probe := true) (proofPass := false)
  -- the trig stopgap only when the run left enough time (3/4 of the limit, as `stopgapWithin`). **Overrun guard**
  -- (the lead, 2026-12-23): the finished answer is printed first (`early`), so if the pass is cut off by the time
  -- limit the parent still shows it, in today's wording; the pass's result, if it finishes, is printed after it
  if o.verdict != "pending" then
    -- the plain answer: the final claim without the one checker (template 1 only by read-back against the route's
    -- theorem); the full pass, with the checker, only within the time
    let plain := (proofPass o (atoms := false)).toResult front
    early plain
    if (← IO.monoMsNow) - t0 ≤ opts.timeLimit * 750 then
      if opts.internalStopgapDelay > 0 then IO.sleep opts.internalStopgapDelay.toUInt32
      return (proofPass o).toResult front
    return plain
  let budget := max 1 (opts.timeLimit * 3 / 4)
  let self ← IO.appPath
  let child ← IO.Process.spawn
    { cmd := self.toString, args := #[s, "--internal-child", "--internal-c7a", "--internal-front", front],
      stdin := .null, stdout := .piped, stderr := .piped }
  let reader ← IO.asTask child.stdout.readToEnd
  let ereader ← IO.asTask child.stderr.readToEnd
  let start ← IO.monoMsNow
  repeat
    if let some _ ← child.tryWait then
      let out := match ← IO.wait reader with | .ok o => o | .error _ => ""
      let err := match ← IO.wait ereader with | .ok o => o | .error _ => ""
      match Lean.Json.parse out.trimAscii.toString >>= Result.ofJson? with
      | .ok r => return r
      | .error e =>
        let o : Outcome :=
          { input := s, verdict := "notAnswered", kind := "refused", plainReason := some Explain.internal,
            reason := some s!"the class runs' process gave no result ({e}); {err.trimAscii.toString}" }
        return o.toResult front
    if (← IO.monoMsNow) - start ≥ budget * 1000 then break
    IO.sleep 20
  child.kill
  let _ ← child.wait
  return (c7aTimeOutcome s opts.timeLimit budget).toResult front

/-- One integrand on the command line, in this process (`--time-limit 0`). As the child (`--internal-child`): the
result as one line of JSON, for the parent to render. -/
def oneShot (opts : Opts) (st : Display.Style) (s : String) : IO UInt32 := do
  -- the child prints one JSON line per result: the plain one first, then the stopgap's (the parent keeps the last
  -- complete line it read, also after the time limit)
  let early : Result → IO Unit := fun r => do
    if !opts.internalNoEarly then
      IO.println (Lean.ToJson.toJson r).compress
      (← IO.getStdout).flush
  let r ← if opts.internalChild && !opts.internalC7a && opts.timeLimit != 0 then budgetedRun opts s early
    else pure ((run s).toResult opts.internalFront)
  if opts.internalChild then
    IO.println (Lean.ToJson.toJson r).compress
    return exitCode r
  emit opts st r

/-- The history file: `--history-file`, else `CERTIRISCH_HISTORY`, else `~/.certirisch_history`; none with
`--no-history` or without a home directory. -/
def historyPath (opts : Opts) (get : String → Option String) : Option System.FilePath :=
  if opts.noHistory then none else
  match opts.historyFile, get "CERTIRISCH_HISTORY" with
  | some p, _ => some p
  | none, some p => if p = "" then none else some p
  | none, none => (get "HOME").map fun h => System.FilePath.mk h / ".certirisch_history"

/-- The config directory: `$XDG_CONFIG_HOME/certirisch`, else `~/.config/certirisch`. -/
def configDir (get : String → Option String) : Option System.FilePath :=
  match get "XDG_CONFIG_HOME" with
  | some d => if d = "" then none else some (System.FilePath.mk d / "certirisch")
  | none => (get "HOME").map fun h => System.FilePath.mk h / ".config" / "certirisch"

/-- `true` on the very first launch: no marker yet in the config directory (it is then written). `false` when the
directory cannot be used, so a read-only home never shows the full logo every time. -/
def firstLaunchOnce (get : String → Option String) : IO Bool := do
  match configDir get with
  | none => return false
  | some d =>
    let marker := d / "launched"
    if ← marker.pathExists then return false
    try
      IO.FS.createDirAll d
      IO.FS.writeFile marker "the full logo was shown at the first launch\n"
      return true
    catch _ => return false

/-- What a child run gave: its result, Ctrl-C, or the time limit. -/
inductive ChildOut where
  | done (r : Result)
  | stopped
  | limit

/-- The last line of the child's output that reads as a result (the child prints the plain result first, then the
stopgap's; a line cut off by the time limit does not parse and is skipped). -/
def lastResult (out : String) : Except String Result :=
  let ls := (out.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
  match ls.reverse.findSome? fun l => (Lean.Json.parse l >>= Result.ofJson?).toOption with
  | some r => .ok r
  | none => (Lean.Json.parse out.trimAscii.toString >>= Result.ofJson?)

/-- **UR: one integrand in a child process, under the time limit** (the lead, 2026-12-17; ADR 0070 §27.5–27.7). A pure
computation cannot be interrupted, so the run is a child process of this program (`EXPR --internal-child
--internal-front F`), which prints its structured result as one line of JSON; the parent reads it back
(`Result.ofJson?`) and renders it, so the one-shot command and the REPL render results the same way.
- `notice` (the caller decides: standard output a terminal, and not JSON or `--format`): after about 3 s a quiet
  `Explain.stillWorking` (dim), cleared (`\r\x1b[2K`) when the child ends.
- **Ctrl-C:** the terminal sends SIGINT to both processes; the child stops, and the parent, which listens for it
  (`Std.Async.Signal`), kills the child if it is still there and clears the notice: `stopped`.
- **The limit:** after `opts.timeLimit` seconds the parent kills the child: `limit`.
- A child that ends without a readable result (a crash) gives an internal-error result, never a silent one. -/
def childRun (opts : Opts) (st : Display.Style) (s front : String) (notice : Bool) : IO ChildOut := do
  let self ← IO.appPath
  let child ← IO.Process.spawn
    { cmd := self.toString, args := #[s, "--internal-child", "--internal-front", front,
        "--time-limit", toString opts.timeLimit] ++
        (if opts.internalStopgapDelay > 0 then #["--internal-stopgap-delay", toString opts.internalStopgapDelay]
          else #[]) ++ (if opts.internalNoEarly then #["--internal-no-early"] else #[]), stdin := .null,
      stdout := .piped, stderr := .piped,
      -- its own session: the terminal's Ctrl-C reaches only this process, which then stops the child (else the child
      -- could die first and look like a crash)
      setsid := true }
  let reader ← IO.asTask child.stdout.readToEnd
  let ereader ← IO.asTask child.stderr.readToEnd
  let sig ← Std.Async.Signal.Waiter.mk .sigint false
  let sigT ← sig.wait
  let start ← IO.monoMsNow
  let dim := (← IO.getEnv "NO_COLOR").isNone && (← IO.getEnv "TERM") != some "dumb"
  let shownText := Display.math st Explain.stillWorking
  let mut shown := false
  let clear : IO Unit := do IO.print "\r\x1b[2K"; (← IO.getStdout).flush
  repeat
    if let some _ ← child.tryWait then
      let out := match ← IO.wait reader with | .ok o => o | .error _ => ""
      let err := match ← IO.wait ereader with | .ok o => o | .error _ => ""
      if shown then clear
      sig.stop
      match lastResult out with
      | .ok r => return .done r
      | .error e =>
        let o : Outcome :=
          { input := s, verdict := "notAnswered", kind := "refused", plainReason := some Explain.internal,
            reason := some s!"the run's process gave no result ({e}); {err.trimAscii.toString}" }
        return .done (o.toResult front)
    if ← IO.hasFinished sigT then
      child.kill
      let _ ← child.wait
      if shown then clear
      return .stopped
    let now ← IO.monoMsNow
    if now - start ≥ opts.timeLimit * 1000 then break
    if notice && !shown && now - start ≥ 3000 then
      IO.print (if dim then s!"\x1b[2m{shownText}\x1b[22m" else shownText)
      (← IO.getStdout).flush
      shown := true
    IO.sleep 20
  sig.stop
  child.kill
  let _ ← child.wait
  if shown then clear
  -- the overrun guard: a result the child finished before the limit (its plain answer, printed before the stopgap
  -- pass) is shown; only a child with no finished result is a time-limit answer
  let out := match ← IO.wait reader with | .ok o => o | .error _ => ""
  match lastResult out with
  | .ok r => return .done r
  | .error _ => return .limit

/-- One integrand on the command line under the time limit. Exit code: the result's, 130 after Ctrl-C. -/
def limitedOneShot (opts : Opts) (st : Display.Style) (s : String) : IO UInt32 := do
  let (tty, _, _) ← ttyLayout
  match ← childRun opts st s "cli" (tty && !opts.json && opts.format.isNone) with
  | .done r => emit opts st r
  | .stopped => IO.println (Display.math st Explain.stopped); return 130
  | .limit => emit opts st ((timeLimitOutcome s opts.timeLimit).toResult "cli")

/-- **UR: one REPL line.** An integrand runs in a child process under the time limit (the same `childRun`), then
the pure `Repl.step` takes its result; commands run in this process. `none` after Ctrl-C ("Stopped." is printed;
the loop goes on). -/
def replLine (opts : Opts) (st : Display.Style) (state : Repl.State) (line : String) (tty : Bool) :
    IO (Option (Repl.State × Repl.Reply)) := do
  match Repl.pending state line with
  | none => return some (Repl.step state line)
  | some s =>
    if opts.timeLimit == 0 then return some (Repl.step state line) else
    match ← childRun opts st s "repl" (tty && !state.json) with
    | .done r => return some (Repl.step state line (fun _ => r))
    | .limit => return some (Repl.step state line (fun _ => (timeLimitOutcome s opts.timeLimit).toResult "repl"))
    | .stopped => IO.println (Display.math st Explain.stopped); return none

/-- **The interactive loop.** -/
def repl (opts : Opts) (st : Display.Style) : IO UInt32 := do
  let get0 ← getEnvF ["NO_COLOR", "TERM", "TERM_PROGRAM", "KITTY_WINDOW_ID", "COLORTERM", "TMUX",
    "CERTIRISCH_SIXEL", "CERTIRISCH_HISTORY", "HOME", "WT_SESSION", "CERTIRISCH_DONKEY", "CERTIRISCH_BANNER",
    "XDG_CONFIG_HOME", "CERTIRISCH_TMUX_FEATURES"]
  -- inside tmux, ask tmux what the client supports (the lead, 2026-12-16); a test may set the answer instead
  let tmuxFeatures ← match get0 "CERTIRISCH_TMUX_FEATURES", get0 "TMUX" with
    | some f, _ => pure (some f)
    | none, some t =>
      if t == "" then pure none else
      try
        let out ← IO.Process.output { cmd := "tmux", args := #["display", "-p", "#{client_termfeatures}"] }
        pure (if out.exitCode == 0 then some out.stdout.trimAscii.toString else none)
      catch _ => pure none
    | none, none => pure none
  let get : String → Option String := fun k =>
    if k == "CERTIRISCH_TMUX_FEATURES" then tmuxFeatures else get0 k
  let stdinTty ← (← IO.getStdin).isTty
  let stdoutTty ← (← IO.getStdout).isTty
  let unicode := st == .unicode
  -- the cell size, asked once per session (the banner and `:about`'s logo)
  let mut cellCache : Option (Nat × Nat) := none
  if stdoutTty then
    let conv := fun (l : String) => if unicode then l else Display.asciiText l
    let side := (Coverage.bannerText (unicode := unicode)).map conv
    let start := side
    let cols ← LineEdit.columns
    let kind := Banner.detect get unicode
    let (cell, raw) ← if kind == .sixel then LineEdit.cellSizeRaw else pure (none, "(not asked)")
    cellCache := cell
    -- CERTIRISCH_DEBUG=banner: which layout and why, on standard error (the lead, 2026-12-16)
    if (← IO.getEnv "CERTIRISCH_DEBUG") == some "banner" then
      let px := match cell with | some (h, _) => Banner.sixelPxFor h | none => Banner.sixelPx
      let imgCells := cell.map fun (h, w) => ((px + h - 1) / h, (px + w - 1) / w)
      IO.eprintln s!"banner: kind={repr kind} cols={cols} unicode={unicode} tmux client features={repr tmuxFeatures} variant={(get "CERTIRISCH_BANNER").getD "default (avatar; the full logo on the first launch)"}"
      IO.eprintln s!"banner: cell-size reply={repr raw} parsed={cell} (height, width in px) sixel={px} px image cells (rows, cols)={imgCells}"
      let longest := (Coverage.bannerText (unicode := unicode)).foldl (fun m l => max m (Banner.colWidth l)) 0
      IO.eprintln s!"banner: layout={repr (Banner.shape get unicode cols)}; longest line={longest} columns; terminal={cols} columns; image columns at 12 rows={imgCells.map (·.2)}; beside needs margin+image+gap+longest ≤ terminal"
    -- the full logo on the very first launch, recorded in the config directory (the lead, 2026-12-16)
    let firstLaunch ← firstLaunchOnce get
    IO.println ((if opts.noBanner then String.join (start.map (· ++ "\n"))
      else Banner.startText get unicode cols side cell (fullDefault := firstLaunch)))
  let hpath := if stdinTty then historyPath opts get else none
  let mut persisted : Array String := #[]
  if let some p := hpath then persisted ← LineEdit.loadHistory p
  let termWidth ← if stdoutTty then pure (min 100 (← LineEdit.columns)) else pure 100
  let mut state : Repl.State :=
    { details := opts.details, json := opts.json, style := st,
      dim := stdoutTty && (get "NO_COLOR").isNone && get "TERM" != some "dumb",
      width := termWidth }
  let prompt := Repl.prompt st
  repeat
    let line? ← if stdinTty then LineEdit.readLine prompt persisted else do
      let l ← (← IO.getStdin).getLine
      pure (if l.isEmpty then none else some l.trimAsciiEnd.toString)
    let some line := line? | return 0
    let some (st', r) ← replLine opts st state line stdoutTty | continue
    state := st'
    if stdinTty then
      let t := (r.record.getD line).trimAscii.toString
      if t != "" && persisted.back? != some t then
        persisted := persisted.push t
        if let some p := hpath then LineEdit.saveHistory p persisted
    if r.logo && stdoutTty then IO.print (Banner.logoPicture get unicode cellCache)
    IO.print r.out
    (← IO.getStdout).flush
    if r.quit then return 0
    -- LaTeX with a plain equivalent: offer it (the lead, 2026-12-16); only on a terminal, so scripted sessions are
    -- not asked
    if let some p := r.offer then
      if stdinTty then
        let ans ← LineEdit.readLine (Display.math st s!"Integrate {p} instead? [Y/n] ") #[]
        match ans with
        | some a =>
          let a := a.trimAscii.toString.toLower
          if a == "" || a == "y" || a == "yes" then
            let some (st2, r2) ← replLine opts st state p stdoutTty | pure ()
            state := st2
            persisted := persisted.push p
            if let some hp := hpath then LineEdit.saveHistory hp persisted
            IO.print r2.out
            (← IO.getStdout).flush
        | none => pure ()
    if r.tutorial then
      let tour := Tutorial.tour
      let mut i := 0
      for ex in tour do
        i := i + 1
        IO.print (Repl.tourText state ex i tour.size)
        if i < tour.size then
          IO.print (Repl.tourPause st)
          (← IO.getStdout).flush
          let l ← (← IO.getStdin).getLine
          let t := l.trimAscii.toString
          if l.isEmpty || t == ":quit" || t == ":q" then break
      IO.println (Repl.tourEnd st)
  return 0

def main (args : List String) : IO UInt32 := do
  let opts := parseArgs args {}
  let st ← if opts.ascii then pure .ascii else Display.styleFromEnv
  if !opts.bad.isEmpty then
    IO.eprintln s!"unknown option {", ".intercalate opts.bad}\n{usage}"
    return usageError
  if opts.help then IO.println usage; return 0
  if opts.version then
    -- without the banner's leading `∫` (UT-1, G26)
    let l := Coverage.versionLine (st == .unicode)
    IO.println ((l.dropWhile (· != 'C')).toString); return 0
  if opts.coverageMd then IO.print Coverage.markdown; return 0
  if let some k := opts.content then
    match Content.table.lookup k, Content.json k with
    | some t, some j => IO.print (if opts.json then j.pretty ++ "\n" else t); return 0
    | _, _ =>
      IO.eprintln s!"unknown content key {k}; the keys: {", ".intercalate Content.keys}"
      return usageError
  match opts.exprs with
  | [s] =>
    if opts.internalClaims then
      let o := run s
      let sh := o.shownOutcome
      let ps := match parseD o.input with | .ok (src, _) => srcParams o.var src | .error _ => []
      let sOk := o.sentencesOk ps
      -- the answer as displayed reads back to one tree (every output form; typed curves are read with `y` elsewhere)
      let ansOk : Option Bool := o.answerShownOk
      IO.println (Lean.Json.mkObj [("claims_ok", Lean.Json.bool o.claimsOk), ("sentences_ok", Lean.Json.bool sOk),
        ("integrand_ok", Lean.toJson o.integrandShownOk), ("answer_ok", Lean.toJson ansOk),
        -- the route's theorem is about the integrand on the screen (null: no route integrand recorded)
        ("route_integrand_on_screen", Lean.toJson (o.routeIntegrand.map fun _ =>
          integrandIsRoute o (o.screenIntegrand.map ([·])) && o.screenIntegrand.isSome)),
        ("sentence_forms", Lean.toJson (o.sentenceForms.map (·.1))), ("route", Lean.Json.str o.route),
        ("verdict", Lean.Json.str o.verdict), ("display", Lean.toJson o.display),
        ("theorem_form", Lean.toJson o.theoremForm), ("answer", Lean.toJson o.answer),
        ("proved_form", Lean.toJson o.provedForm), ("holds", Lean.Json.str ((o.toResult).holds.getD sh.holds)),
        ("notes", Lean.toJson sh.notes)]).compress
      return (if o.claimsOk && sOk then 0 else 1)
    if opts.internalChild || opts.timeLimit == 0 then oneShot opts st s
    else limitedOneShot opts st s
  | [] => repl opts st
  | _ => IO.eprintln ("Give one integrand, in quotes: certirisch '1/(x^2 - 1)'.\n" ++ usage); return usageError
