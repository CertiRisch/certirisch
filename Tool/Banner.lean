/-!
# ADR 0070 U2r: the REPL banner (untrusted)

The CertiRisch avatar at REPL start, only when standard output is a terminal and never with `--no-banner`
(ADR 0070 amendment 3, "Banner"). The pictures are text assets in `Tool/assets/`, generated once by
`scripts/make_banner.py` (Pillow, run by hand): the tool only prints stored text. Detection is from the environment
only, with no terminal query:

- kitty's graphics protocol (`TERM=xterm-kitty` or `KITTY_WINDOW_ID`) and iTerm2's inline images
  (`TERM_PROGRAM=iTerm.app` or `WezTerm`): the stored PNG;
- sixel (`TERM` is `foot`, `foot-extra` or `mlterm`, or `CERTIRISCH_SIXEL=1`): the stored sixel stream;
- otherwise, with 24-bit colour (`COLORTERM` is `truecolor` or `24bit`): the half-block picture (20 lines);
- otherwise (`NO_COLOR`, `TERM=dumb`, no 24-bit colour, or the ASCII fallback): no picture. The version line that
  follows (`∫ CertiRisch 2.0.0 …`) is the one-line banner.

Inside tmux (`TMUX` set) the image protocols are not used (tmux does not pass them through by default); the
half-block picture is, with 24-bit colour.
-/

namespace Risch.Tool.Banner

def halfblockRaw : String := include_str "assets/banner-halfblock.txt"
def pngRaw : String := include_str "assets/banner-png.b64"
def sixelRaw : String := include_str "assets/banner.sixel"

/-- An asset's header line (`certirisch-banner avatar-sha256=…`), and its body. -/
def headerOf (s : String) : String := (s.splitOn "\n").headD ""
def bodyOf (s : String) : String := "\n".intercalate ((s.splitOn "\n").drop 1)

inductive Kind where
  | kitty | iterm | sixel | halfblock | none
  deriving BEq, Repr, Inhabited

def detect (get : String → Option String) (unicode : Bool) : Kind :=
  let is (k v : String) := get k == some v
  let set (k : String) := (get k).isSome && get k != some ""
  if !unicode || set "NO_COLOR" || is "TERM" "dumb" then .none
  else if !set "TMUX" && (is "TERM" "xterm-kitty" || set "KITTY_WINDOW_ID") then .kitty
  else if !set "TMUX" && (is "TERM_PROGRAM" "iTerm.app" || is "TERM_PROGRAM" "WezTerm") then .iterm
  else if !set "TMUX" && (is "TERM" "foot" || is "TERM" "foot-extra" || is "TERM" "mlterm" ||
      is "CERTIRISCH_SIXEL" "1") then .sixel
  else if is "COLORTERM" "truecolor" || is "COLORTERM" "24bit" then .halfblock
  else .none

/-- Split into pieces of at most `n` characters. -/
partial def chunks (s : String) (n : Nat) : List String :=
  if s.length ≤ n then [s] else (s.take n).toString :: chunks (s.drop n).toString n

/-- kitty's graphics protocol: the PNG in 4096-byte chunks, shown 40 columns by 20 rows. -/
def kitty (b64 : String) : String :=
  let cs := chunks b64 4096
  let n := cs.length
  String.join (cs.zipIdx.map fun (c, i) =>
    let more := if i + 1 < n then "1" else "0"
    if i == 0 then s!"\x1b_Ga=T,f=100,c=40,r=20,m={more};{c}\x1b\\" else s!"\x1b_Gm={more};{c}\x1b\\")

/-- iTerm2's inline images (also WezTerm). -/
def iterm (b64 : String) : String :=
  s!"\x1b]1337;File=inline=1;width=40;height=20;preserveAspectRatio=1:{b64}\x07"

/-- The banner's picture for a terminal kind (empty for `.none`). -/
def picture : Kind → String
  | .kitty => kitty (bodyOf pngRaw).trimAscii.toString ++ "\n"
  | .iterm => iterm (bodyOf pngRaw).trimAscii.toString ++ "\n"
  | .sixel => (bodyOf sixelRaw).trimAscii.toString ++ "\n"
  | .halfblock => bodyOf halfblockRaw
  | .none => ""

end Risch.Tool.Banner
