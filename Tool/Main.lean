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
  "       certirisch --version | --coverage-markdown | --help\n" ++
  "       --time-limit S: stop a run after S seconds (default 60; 0: no limit) and say \"Not answered (time limit)\"\n" ++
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
  /-- UR: the parent's standard output is a terminal of this width (the child's output is piped through the parent,
  which clears its "Still working…" notice first); internal. -/
  internalTty : Option Nat := none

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
  | "--internal-child" :: r, o => parseArgs r { o with internalChild := true }
  | "--internal-tty" :: w :: r, o => parseArgs r { o with internalTty := w.toNat? }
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
definite result, not a failure), 2 not answered, 64 a usage error. -/
def exitCode (o : Outcome) : UInt32 :=
  match o.verdict with
  | "integral" => 0
  | "notElementary" => 1
  | _ => 2

def usageError : UInt32 := 64

/-- One integrand on the command line. -/
def oneShot (opts : Opts) (st : Display.Style) (s : String) : IO UInt32 := do
  let o := run s
  match opts.format with
  | some "ascii" =>
    match o.verdict, o.asciiForm with
    | "integral", some a =>
      IO.println a
      IO.eprint (Display.asciiText ((if o.holds = "" then "" else o.holds ++ "\n") ++
        (if o.answer.isSome && o.display != o.answer then "log(u) is the form the checker reads; on the real line it means log|u|.\n"
         else "")))
      return 0
    | "integral", none =>
      IO.eprintln ("This answer uses something the input syntax cannot express yet (arctan, ⌊…⌋, |…| or a sum over the " ++
        "roots of a polynomial); run without --format to see it. (Not answered in this format: exit code 2.)")
      return 2
    | _, _ =>
      IO.eprint (o.toText .ascii)
      return exitCode o
  | some f =>
    IO.eprintln s!"--format={f} comes in a later version; --format=ascii works now."
    return usageError
  | none =>
    let tty := (← (← IO.getStdout).isTty) || opts.internalTty.isSome
    let dim := tty && (← IO.getEnv "NO_COLOR").isNone && (← IO.getEnv "TERM") != some "dumb"
    let width ← match opts.internalTty with
      | some w => pure w
      | none => if (← (← IO.getStdout).isTty) then pure (min 100 (← LineEdit.columns)) else pure 100
    IO.print (if opts.json then o.toJson.pretty ++ "\n" else if opts.details then o.toDetails st
      else o.toText st (dim := dim) (width := width))
    return exitCode o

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
    let (st', r) := Repl.step state line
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
            let (st2, r2) := Repl.step state p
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

/-- **UR: one integrand under the time limit** (the lead, 2026-12-17; ADR 0070 §27.5–27.7). A pure computation
cannot be interrupted, so the run is a child process of this program (`--internal-child`, the same options). Its
standard output is piped through the parent (a task reads it as it comes, so a long answer cannot block the child);
its standard error is inherited.
- **On a terminal** (standard output a TTY, not `--json`, not `--format`): after about 3 s the parent shows the quiet
  notice `Explain.stillWorking` (dim) and clears the line before the answer prints. The child renders for the
  terminal (`--internal-tty WIDTH`: dimming and wrapping as if it owned it). Never in JSON, `--format` or non-terminal
  output.
- **Ctrl-C:** the terminal sends SIGINT to both processes; the child stops, and the parent (which listens for it)
  kills the child if it is still there, clears the notice and prints `Explain.stopped`. Exit code 130. A one-shot run
  never changes the terminal's settings, so nothing else needs restoring.
- **The limit:** after `opts.timeLimit` seconds the parent kills the child, which has printed nothing yet (answers are
  printed at the end), and prints `timeLimitOutcome` in the requested mode. Exit code 2.
Otherwise the exit code is the child's. -/
def limitedOneShot (opts : Opts) (st : Display.Style) (args : List String) (s : String) : IO UInt32 := do
  let self ← IO.appPath
  let notice := (← (← IO.getStdout).isTty) && !opts.json && opts.format.isNone
  let width ← if notice then pure (min 100 (← LineEdit.columns)) else pure 100
  let cargs := args ++ ["--internal-child"] ++ (if notice then ["--internal-tty", toString width] else [])
  let child ← IO.Process.spawn
    { cmd := self.toString, args := cargs.toArray, stdin := .null, stdout := .piped, stderr := .inherit }
  let reader ← IO.asTask child.stdout.readToEnd
  let sig ← Std.Async.Signal.Waiter.mk .sigint false
  let sigT ← sig.wait
  let start ← IO.monoMsNow
  let dim := (← IO.getEnv "NO_COLOR").isNone && (← IO.getEnv "TERM") != some "dumb"
  let shownText := Display.math st Explain.stillWorking
  let mut shown := false
  let clear : IO Unit := do IO.print "\r\x1b[2K"; (← IO.getStdout).flush
  repeat
    if let some code ← child.tryWait then
      let out := match ← IO.wait reader with | .ok o => o | .error _ => ""
      if shown then clear
      IO.print out
      sig.stop
      return code
    if ← IO.hasFinished sigT then
      child.kill
      let _ ← child.wait
      if shown then clear
      IO.println (Display.math st Explain.stopped)
      return 130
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
  let o := timeLimitOutcome s opts.timeLimit
  match opts.format with
  | some _ => IO.eprint (o.toText .ascii)
  | none =>
    IO.print (if opts.json then o.toJson.pretty ++ "\n" else if opts.details then o.toDetails st
      else o.toText st (dim := notice && dim) (width := width))
  return exitCode o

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
  match opts.exprs with
  | [s] =>
    if opts.internalChild || opts.timeLimit == 0 then oneShot opts st s
    else limitedOneShot opts st args s
  | [] => repl opts st
  | _ => IO.eprintln ("Give one integrand, in quotes: certirisch '1/(x^2 - 1)'.\n" ++ usage); return usageError
