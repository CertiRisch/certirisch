import Tool.Explain

/-!
# ADR 0070 U2r: a small line editor in Lean (untrusted)

Arrow-key editing and history for the REPL, written in Lean (the lead, 2026-12-16, replacing linenoise: the TOML
lakefile has no `extern_lib`, and linking C in at the final step cannot see the libc headers, which the CI image
lacks). The terminal is put in raw mode with `stty` (`-icanon -echo -isig -ixon -icrnl`) only while a line is
read, and restored before the line is handled, so Ctrl-C interrupts a long computation as usual.

Keys: ← → Home End (also Ctrl-A, Ctrl-E, Ctrl-B, Ctrl-F), ↑ ↓ (also Ctrl-P, Ctrl-N) through the history,
Backspace, Delete, Ctrl-D (delete; on an empty line, end of input), Ctrl-K, Ctrl-U, Ctrl-W, Ctrl-L (clear the
screen), Ctrl-C (abandon the line), Tab (complete a function name or a command). Long lines scroll horizontally.
Characters are taken as one column wide (the prompt `∫ ` is two columns, whatever its bytes).

The persisted history (`~/.certirisch_history`, or `--history-file`/`CERTIRISCH_HISTORY`; off with `--no-history`)
keeps the last 1,000 lines typed, never outputs, in a file created with mode 0600.
-/

namespace Risch.Tool.LineEdit

/-- Run `stty` on the terminal (standard input inherited); its output, or `none` if it failed. -/
def stty (args : Array String) : IO (Option String) := do
  try
    let child ← IO.Process.spawn
      { cmd := "stty", args := args, stdin := .inherit, stdout := .piped, stderr := .null }
    let out ← child.stdout.readToEnd
    let rc ← child.wait
    return if rc == 0 then some out.trimAscii.toString else none
  catch _ => return none

/-- The terminal's width (80 if unknown). -/
def columns : IO Nat := do
  match ← stty #["size"] with
  | some s =>
    match (s.splitOn " ").getLast?.bind String.toNat? with
    | some c => return if c = 0 then 80 else c
    | none => return 80
  | none => return 80

def rawArgs : Array String := #["-icanon", "-echo", "-isig", "-ixon", "-icrnl", "min", "1", "time", "0"]

/-- The settings `rawArgs` changes, back at their values in a saved `stty -g` string, as `stty` arguments.
GNU format (`iflag:oflag:cflag:lflag:cc…`, hexadecimal; Linux bits) or BSD format (`gfmt1:…:iflag=…:lflag=…:
min=…:time=…`). `none` if the string is in neither. Needed because some `stty`s (uutils coreutils 0.2) cannot read
their own `-g` output back (found 2026-12-16: every exit path then left the terminal raw). -/
def restoreArgs (saved : String) : Option (Array String) := do
  let hex (s : String) : Option Nat := s.toList.foldlM (fun acc c =>
    if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
    else none) 0
  let flag (on : Bool) (n : String) : String := if on then n else "-" ++ n
  let fs := saved.splitOn ":"
  if saved.startsWith "gfmt1" then
    -- BSD: named fields; ICRNL 0x100, IXON 0x200 (iflag); ECHO 0x8, ISIG 0x80, ICANON 0x100 (lflag)
    let get (k : String) : Option String :=
      (fs.find? (·.startsWith (k ++ "="))).map fun f => (f.drop (k.length + 1)).toString
    let i ← hex (← get "iflag")
    let l ← hex (← get "lflag")
    let mn ← get "min"
    let tm ← get "time"
    pure #[flag (i &&& 0x100 != 0) "icrnl", flag (i &&& 0x200 != 0) "ixon", flag (l &&& 0x80 != 0) "isig",
      flag (l &&& 0x100 != 0) "icanon", flag (l &&& 0x8 != 0) "echo", "min", toString ((← hex mn)), "time",
      toString ((← hex tm))]
  else
    -- GNU (Linux): iflag ICRNL 0x100, IXON 0x400; lflag ISIG 0x1, ICANON 0x2, ECHO 0x8; cc VTIME 5, VMIN 6
    if fs.length < 11 then none
    let i ← hex fs[0]!
    let l ← hex fs[3]!
    let tm ← hex fs[4 + 5]!
    let mn ← hex fs[4 + 6]!
    pure #[flag (i &&& 0x100 != 0) "icrnl", flag (i &&& 0x400 != 0) "ixon", flag (l &&& 0x1 != 0) "isig",
      flag (l &&& 0x2 != 0) "icanon", flag (l &&& 0x8 != 0) "echo", "min", toString mn, "time", toString tm]

/-- Restore saved settings: `stty SAVED`; if that fails, the changed settings one by one; if that fails too,
`stty sane`. -/
def restore (saved : String) : IO Unit := do
  if (← stty #[saved]).isSome then return
  if let some args := restoreArgs saved then
    if (← stty args).isSome then return
  let _ ← stty #["sane"]

/-- The visible part of the line and the cursor's column (horizontal scrolling, as linenoise does). -/
def window (pw : Nat) (buf : Array Char) (pos cols : Nat) : List Char × Nat := Id.run do
  let avail := if cols > pw + 1 then cols - pw - 1 else 1
  let mut start := 0
  while pos - start > avail do start := start + 1
  let seg := ((buf.toList.drop start).take avail)
  return (seg, pw + (pos - start))

def refreshText (prompt : String) (buf : Array Char) (pos cols : Nat) : String :=
  let (seg, col) := window prompt.length buf pos cols
  "\r" ++ prompt ++ String.ofList seg ++ "\x1b[0K\r" ++ (if col = 0 then "" else s!"\x1b[{col}C")

/-- Words the Tab key completes. -/
def completions : List String :=
  ["exp", "log", "ln", "sinh", "cosh", "tanh", "coth", "sech", "csch"] ++
  [":help", ":details", ":json", ":quit", ":history", ":about", ":version", ":tutorial", ":as ascii", ":license"]

def commonPrefix (a b : String) : String :=
  String.ofList ((a.toList.zip b.toList).takeWhile (fun (x, y) => x == y) |>.map (·.1))

/-- Tab: the word before the cursor completed to the longest common prefix of its candidates. -/
def complete (buf : Array Char) (pos : Nat) : Array Char × Nat :=
  let before := (buf.toList.take pos).reverse
  let word := (before.takeWhile fun c => c.isAlpha || c == ':').reverse
  let w := String.ofList word
  if w.isEmpty then (buf, pos) else
  match (completions.filter (·.startsWith w)) with
  | [] => (buf, pos)
  | c :: cs =>
    let p := cs.foldl commonPrefix c
    let add := (p.drop w.length).toString.toList
    let buf' := (buf.toList.take pos ++ add ++ buf.toList.drop pos).toArray
    (buf', pos + add.length)

inductive Key where
  | char (c : Char)
  | enter | ctrl (c : Char) | backspace | delete | left | right | up | down | home | «end» | tab | eof | other
  deriving BEq, Inhabited

def readByte (h : IO.FS.Stream) : IO (Option UInt8) := do
  let b ← h.read 1
  return if b.size = 0 then none else some b[0]!

/-- One key: a UTF-8 character, a control key, or an escape sequence. -/
partial def readKey (h : IO.FS.Stream) : IO Key := do
  let some b ← readByte h | return .eof
  match b.toNat with
  | 13 | 10 => return .enter
  | 9 => return .tab
  | 127 | 8 => return .backspace
  | 27 =>
    let some b1 ← readByte h | return .other
    if b1 == '['.toNat.toUInt8 || b1 == 'O'.toNat.toUInt8 then
      let some b2 ← readByte h | return .other
      match Char.ofNat b2.toNat with
      | 'A' => return .up | 'B' => return .down | 'C' => return .right | 'D' => return .left
      | 'H' => return .home | 'F' => return .end
      | c =>
        if c.isDigit then
          let some b3 ← readByte h | return .other
          if b3 == '~'.toNat.toUInt8 then
            match c with
            | '3' => return .delete | '1' | '7' => return .home | '4' | '8' => return .end
            | _ => return .other
          else
            -- longer sequences (e.g. `ESC [ 1 ; 5 C`): read to the final byte and ignore them
            let mut fin := b3
            while !(0x40 ≤ fin.toNat && fin.toNat ≤ 0x7E) do
              match ← readByte h with
              | some x => fin := x
              | none => break
            return .other
        else return .other
    else return .other
  | n =>
    if n < 32 then return .ctrl (Char.ofNat (n + 64)) else
    -- UTF-8: the lead byte gives the length
    let extra := if n < 0x80 then 0 else if n < 0xE0 then 1 else if n < 0xF0 then 2 else 3
    let mut bytes : ByteArray := ByteArray.empty.push b
    for _ in [0:extra] do
      match ← readByte h with
      | some x => bytes := bytes.push x
      | none => break
    match String.fromUTF8? bytes with
    | some s => return match s.toList with | c :: _ => .char c | [] => .other
    | none => return .other

structure Ed where
  buf : Array Char := #[]
  pos : Nat := 0
  /-- Index into the history (`hist.size` is the line being edited), and the line being edited. -/
  hidx : Nat
  scratch : Array Char := #[]

/-- The editing loop (the terminal already raw). -/
partial def editLoop (prompt : String) (hist : Array String) (cols : Nat) : IO (Option String) := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let out (s : String) : IO Unit := do stdout.putStr s; stdout.flush
  let draw (e : Ed) : IO Unit := out (refreshText prompt e.buf e.pos cols)
  do
    out prompt
    let mut e : Ed := { hidx := hist.size }
    repeat
      let k ← readKey stdin
      match k with
      | .enter => out "\n"; return some (String.ofList e.buf.toList)
      | .eof => out "\n"; return none
      | .ctrl 'D' =>
        if e.buf.isEmpty then out "\n"; return none
        if e.pos < e.buf.size then e := { e with buf := e.buf.eraseIdx! e.pos }
      | .ctrl 'C' => out (refreshText prompt e.buf e.buf.size cols ++ "^C\n"); return some ""
      | .char c => e := { e with buf := e.buf.insertIdx! e.pos c, pos := e.pos + 1 }
      | .backspace =>
        if e.pos > 0 then e := { e with buf := e.buf.eraseIdx! (e.pos - 1), pos := e.pos - 1 }
      | .delete => if e.pos < e.buf.size then e := { e with buf := e.buf.eraseIdx! e.pos }
      | .left | .ctrl 'B' => if e.pos > 0 then e := { e with pos := e.pos - 1 }
      | .right | .ctrl 'F' => if e.pos < e.buf.size then e := { e with pos := e.pos + 1 }
      | .home | .ctrl 'A' => e := { e with pos := 0 }
      | .end | .ctrl 'E' => e := { e with pos := e.buf.size }
      | .ctrl 'K' => e := { e with buf := e.buf.extract 0 e.pos }
      | .ctrl 'U' => e := { e with buf := e.buf.extract e.pos e.buf.size, pos := 0 }
      | .ctrl 'W' =>
        let before := e.buf.toList.take e.pos
        let kept := (before.reverse.dropWhile (· == ' ')).dropWhile (· != ' ') |>.reverse
        e := { e with buf := (kept ++ e.buf.toList.drop e.pos).toArray, pos := kept.length }
      | .ctrl 'L' => out "\x1b[H\x1b[2J"
      | .up | .ctrl 'P' =>
        if e.hidx > 0 then
          let scratch := if e.hidx == hist.size then e.buf else e.scratch
          let b := hist[e.hidx - 1]!.toList.toArray
          e := { buf := b, pos := b.size, hidx := e.hidx - 1, scratch := scratch }
      | .down | .ctrl 'N' =>
        if e.hidx < hist.size then
          let b := if e.hidx + 1 == hist.size then e.scratch else hist[e.hidx + 1]!.toList.toArray
          e := { e with buf := b, pos := b.size, hidx := e.hidx + 1 }
      | .tab => let (b, p) := complete e.buf e.pos; e := { e with buf := b, pos := p }
      | _ => pure ()
      draw e
    return none

/-- **Read one line.** `none` at end of input (Ctrl-D on an empty line); `some ""` after Ctrl-C. -/
partial def readLine (prompt : String) (hist : Array String) : IO (Option String) := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let some saved ← stty #["-g"] | do
    -- no terminal control: plain line
    stdout.putStr prompt; stdout.flush
    let l ← stdin.getLine
    return if l.isEmpty then none else some l.trimAsciiEnd.toString
  let _ ← stty rawArgs
  -- The saved settings are restored on every path out of the editing loop: its answer, and any exception (UT
  -- report, 2026-12-16: a `return` from inside `try … finally` left the terminal raw). Ctrl-C during a computation
  -- happens after this, in the terminal's normal mode, so the shell's own handling applies.
  let r ← try editLoop prompt hist (← columns) catch err => do
    restore saved
    throw err
  restore saved
  return r

/-- The cell-size helper (Python, present wherever the pip package is): first `TIOCGWINSZ`'s pixel fields divided by
the rows and columns (foot fills them; no query needed), printed as `W height width`; otherwise `CSI 16 t`, with the
reply read by `select` until its final `t` or 0.5 s (bytes accumulated across chunks: the lead's report, foot's reply
was cut to its last byte), the terminal restored by `tcsetattr`, and anything typed meanwhile drained. -/
def cellPy : String :=
  "import os,sys,fcntl,termios,struct,select,tty,time\n" ++
  "fd=os.open('/dev/tty',os.O_RDWR)\n" ++
  "r,c,xp,yp=struct.unpack('HHHH',fcntl.ioctl(fd,termios.TIOCGWINSZ,bytes(8)))\n" ++
  "if r and c and xp and yp:\n  sys.stdout.write('W %d %d' % (yp//r, xp//c)); sys.exit(0)\n" ++
  "old=termios.tcgetattr(fd)\n" ++
  "buf=b''\n" ++
  "try:\n" ++
  "  tty.setcbreak(fd)\n" ++
  "  os.write(fd,b'\\x1b[16t')\n" ++
  "  end=time.time()+0.5\n" ++
  "  while time.time()<end and b't' not in buf:\n" ++
  "    rd=select.select([fd],[],[],max(0,end-time.time()))[0]\n" ++
  "    if not rd: break\n" ++
  "    buf+=os.read(fd,64)\n" ++
  "  while select.select([fd],[],[],0.02)[0]:\n    os.read(fd,64)\n" ++
  "finally:\n  termios.tcsetattr(fd,termios.TCSADRAIN,old)\n" ++
  "sys.stdout.write(buf.decode('latin-1'))\n"

/-- Without Python: a shell reading the reply one character at a time until its final `t` (bash), else `dd` with a
0.5 s timeout. -/
def cellQuery : String :=
  "if command -v bash >/dev/null 2>&1; then exec bash -c 'stty -icanon -echo </dev/tty; " ++
  "printf \"\\033[16t\" >/dev/tty; r=; while IFS= read -r -s -n 1 -t 0.5 ch </dev/tty; do r=\"$r$ch\"; " ++
  "[ \"$ch\" = t ] && break; done; printf \"%s\" \"$r\"; " ++
  "while IFS= read -r -s -t 0.02 -n 64 x </dev/tty; do :; done'; else " ++
  "stty -icanon -echo min 0 time 5 </dev/tty; printf '\\033[16t' >/dev/tty; dd bs=1 count=64 </dev/tty 2>/dev/null; fi"

/-- Parse `ESC [ 6 ; height ; width t` anywhere in `s`. -/
def parseCell (s : String) : Option (Nat × Nat) :=
  let reply := match s.splitOn "\x1b[6;" with
    | _ :: r :: _ => "6;" ++ r
    | _ => ""
  match ((reply.takeWhile (· != 't')).toString.splitOn ";") with
  | ["6", h, w] => do
    let h ← h.toNat?
    let w ← (w.takeWhile Char.isDigit).toString.toNat?
    if h = 0 || w = 0 then none else some (h, w)
  | _ => none

/-- `W height width` (the helper's window-pixel answer). -/
def parseW (s : String) : Option (Nat × Nat) :=
  match ((s.drop 2).toString.splitOn " ").map (·.trimAscii.toString.toNat?) with
  | [some h, some w] => if h = 0 || w = 0 then none else some (h, w)
  | _ => none

/-- The cell size and the raw reply (for `CERTIRISCH_DEBUG=banner`). -/
def cellSizeRaw : IO (Option (Nat × Nat) × String) := do
  let some saved ← stty #["-g"] | return (none, "(no terminal: stty -g failed)")
  -- Python first (window pixels, then the query), the shell if Python is missing or fails
  let py ← try
      let out ← IO.Process.output { cmd := "python3", args := #["-c", cellPy] }
      pure (if out.exitCode == 0 then some out.stdout else none)
    catch _ => pure none
  let r ← match py with
    | some s => pure (some s)
    | none => try
        let out ← IO.Process.output { cmd := "sh", args := #["-c", cellQuery] }
        pure (some out.stdout)
      catch _ => pure none
  restore saved
  match r with
  | none => return (none, "(the query could not run)")
  | some s =>
    if s.startsWith "W " then return (parseW s, s!"window pixels: {s}")
    else return (parseCell s, s)

def cellSize : IO (Option (Nat × Nat)) := do return (← cellSizeRaw).1

/-! ## The persisted history -/

def maxHistory : Nat := 1000

def loadHistory (path : System.FilePath) : IO (Array String) := do
  try
    let s ← IO.FS.readFile path
    let ls := (s.splitOn "\n").filter (· ≠ "")
    return (ls.drop (ls.length - maxHistory)).toArray
  catch _ => return #[]

/-- Write the history (the last 1,000 lines), creating the file with mode 0600 before any line is written. -/
def saveHistory (path : System.FilePath) (h : Array String) : IO Unit := do
  try
    if !(← path.pathExists) then
      IO.FS.writeFile path ""
    IO.setAccessRights path { user := { read := true, write := true } }
    let ls := h.toList
    IO.FS.writeFile path (String.join ((ls.drop (ls.length - maxHistory)).map (· ++ "\n")))
  catch _ => pure ()

end Risch.Tool.LineEdit
