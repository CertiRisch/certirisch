/-!
# ADR 0070 U2r: the REPL banner (untrusted)

The CertiRisch avatar at REPL start, only when standard output is a terminal and never with `--no-banner`
(ADR 0070 amendment 3, "Banner"). The pictures are text assets in `Tool/assets/`, generated once by
`scripts/make_banner.py` (Pillow, run by hand): the tool only prints stored text. Detection is from the environment
only, with no terminal query:

- kitty's graphics protocol (`TERM=xterm-kitty` or `KITTY_WINDOW_ID`) and iTerm2's inline images
  (`TERM_PROGRAM=iTerm.app` or `WezTerm`): the stored PNG;
- sixel (`TERM` is `foot`, `foot-extra` or `mlterm`, or `CERTIRISCH_SIXEL=1`): the stored sixel stream;
- otherwise, with 24-bit colour (`COLORTERM` is `truecolor` or `24bit`): the half-block picture (13 lines);
- otherwise, or on a terminal narrower than 70 columns, the emoji banner (∫ beside 🐓 🐈 🐕 🫏, with 🐴 where 🫏
  may not render) when emoji are likely to show;
- otherwise (the ASCII fallback, `TERM=dumb`, the Linux console): the text alone.

The text block (version line, coverage summary, tutorial line) goes to the right of the picture, wrapped, when the
terminal is at least 70 columns wide (the lead, 2026-12-16).

Inside tmux (`TMUX` set) the image protocols are not used (tmux does not pass them through by default); the
half-block picture is, with 24-bit colour.
-/

namespace Risch.Tool.Banner

def halfblockRaw : String := include_str "assets/banner-halfblock.txt"
def pngRaw : String := include_str "assets/banner-png.b64"
def sixelRaw : String := include_str "assets/banner.sixel"
/-- The full logo, for image-protocol terminals with `CERTIRISCH_BANNER=full` (an experiment; the lead, 2026-12-16:
the avatar stays the default until the lead picks). -/
def logoPngRaw : String := include_str "assets/banner-logo-png.b64"
def logoSixelRaw : String := include_str "assets/banner-logo.sixel"

/-- Sixel images at larger heights, for HiDPI terminals (the lead, 2026-12-16): `(height in px, avatar, full logo)`.
The tool picks the largest whose height fits 12 rows of the terminal's cell height. -/
def sixelSizes : List (Nat × String × String) :=
  [(160, sixelRaw, logoSixelRaw),
   (240, include_str "assets/banner-sixel-240.txt", include_str "assets/banner-logo-sixel-240.txt"),
   (480, include_str "assets/banner-sixel-480.txt", include_str "assets/banner-logo-sixel-480.txt"),
   (720, include_str "assets/banner-sixel-720.txt", include_str "assets/banner-logo-sixel-720.txt"),
   (960, include_str "assets/banner-sixel-960.txt", include_str "assets/banner-logo-sixel-960.txt")]

/-- The sixel size for a cell height: the largest that fits `artRows` rows (else the smallest). -/
def sixelPxFor (cellH : Nat) : Nat :=
  ((sixelSizes.map (·.1)).filter (· ≤ 12 * cellH)).foldl max 160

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

/-! ## Layout (the lead, 2026-12-16): the picture on the left, the text to its right

The art is 26 columns by 13 rows. With at least `sideMin` columns the text block (version line, coverage summary,
tutorial line) is written to the picture's right, wrapped to the remaining width; narrower terminals stack the text
under an inline image, or use the emoji banner instead of the colour blocks. -/

def artCols : Nat := 24
def artRows : Nat := 12
def sideMin : Nat := 70
/-- Banner lines stay under this width, however wide the terminal (the lead, 2026-12-16). -/
def maxWidth : Nat := 82

/-- Word-wrap one line to `w` columns (one column per character), continuation lines indented by `ind`. -/
partial def wrap (w : Nat) (ind : Nat := 4) (line : String) : List String :=
  if line.length ≤ w || w < 20 then [line] else
  let lead := (line.takeWhile (· == ' ')).toString.length
  let words := (line.drop lead).toString.splitOn " "
  let pad := String.ofList (List.replicate lead ' ')
  let cont := String.ofList (List.replicate (lead + ind) ' ')
  Id.run do
    let mut out : List String := []
    let mut cur := pad
    let mut first := true
    for wd in words do
      let sep := if cur.length == (if first then pad.length else cont.length) then "" else " "
      if cur.length + sep.length + wd.length > w && cur.trimAscii.toString != "" then
        out := out ++ [cur]
        cur := cont ++ wd
        first := false
      else cur := cur ++ sep ++ wd
    return out ++ [cur]

/-- The text block, wrapped to `w` columns. -/
def textBlock (w : Nat) (lines : List String) : List String := lines.flatMap (wrap w)

/-- The left margin before the picture and the gap between picture and text (the lead, 2026-12-16: 2 and about the
same). -/
def margin : Nat := 2
def gap : Nat := 2

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- Art rows and text rows side by side: the text single-spaced and centred vertically beside the art, after a
left margin `lm` and the gap. -/
def sideBySide (art : List String) (artW : Nat) (text : List String) (lm : Nat := 0) : String :=
  let n := max art.length text.length
  let top := if text.length < art.length then (art.length - text.length) / 2 else 0
  let blank := spaces artW
  String.join ((List.range n).map fun i =>
    let a := spaces lm ++ art.getD i blank
    let t := if top ≤ i then text.getD (i - top) "" else ""
    (if t = "" then a else a ++ spaces gap ++ t) ++ "\n")

/-- kitty's graphics protocol: the PNG in 4096-byte chunks, shown `c` columns by `r` rows; `move = false` keeps the
cursor where it was (`C=1`). -/
def kitty (b64 : String) (c : Nat := artCols) (r : Nat := artRows) (move : Bool := true) : String :=
  let cs := chunks b64 4096
  let n := cs.length
  String.join (cs.zipIdx.map fun (ch, i) =>
    let more := if i + 1 < n then "1" else "0"
    if i == 0 then s!"\x1b_Ga=T,f=100,c={c},r={r}{if move then "" else ",C=1"},m={more};{ch}\x1b\\"
    else s!"\x1b_Gm={more};{ch}\x1b\\")

/-- iTerm2's inline images (also WezTerm). -/
def iterm (b64 : String) (c : Nat := artCols) (r : Nat := artRows) : String :=
  s!"\x1b]1337;File=inline=1;width={c};height={r};preserveAspectRatio=1:{b64}\x07"

/-- Text to the right of an image already drawn at the cursor's row (the cursor back at the image's top-left):
each text row moved right past the image, then the cursor below the image. -/
def besideImage (text : List String) (rows : Nat := artRows) (cols : Nat := artCols) : String :=
  let n := max rows text.length
  let top := if text.length < rows then (rows - text.length) / 2 else 0
  -- from the first column of the image's top row: the text single-spaced, centred, after margin + image + gap
  "\r" ++ String.join ((List.range n).map fun i =>
    let t := if top ≤ i then text.getD (i - top) "" else ""
    (if t = "" then "" else s!"\x1b[{margin + cols + gap}C{t}") ++ "\n")

/-- The stored sixel image's size in pixels (`scripts/make_banner.py`'s `SIXEL_PX`). -/
def sixelPx : Nat := 160

/-! ## The emoji banner (the lead, 2026-12-16): the compact banner -/

/-- Emoji are likely to be shown: a UTF-8 terminal that is not the Linux console or `dumb`. -/
def emojiOK (get : String → Option String) (unicode : Bool) : Bool :=
  unicode && get "TERM" != some "linux" && get "TERM" != some "dumb"

/-- 🫏 (Unicode 15, 2022) only on terminals known to have it; 🐴 elsewhere. -/
def donkeyOK (get : String → Option String) : Bool :=
  let is (k v : String) := get k == some v
  let set (k : String) := (get k).isSome && get k != some ""
  is "TERM" "xterm-kitty" || set "KITTY_WINDOW_ID" || is "TERM_PROGRAM" "WezTerm" ||
  is "TERM_PROGRAM" "iTerm.app" || is "TERM_PROGRAM" "ghostty" || is "TERM_PROGRAM" "vscode" || set "WT_SESSION" ||
  get "CERTIRISCH_DONKEY" == some "1"

/-- A tall `∫` beside the four animals stacked top to bottom, the text to the right. Each emoji is two columns
wide; the art column is 7 columns (two spaces, the sign's piece, a space, the emoji, a space). -/
def emojiArt (donkey : Bool) : List String :=
  let animals := ["🐓", "🐈", "🐕", if donkey then "🫏" else "🐴"]
  -- a tall integral sign from its pieces (U+2320, U+23AE, U+2321), one row per animal
  let sign := ["⌠", "⎮", "⎮", "⌡"]
  (animals.zip sign).map fun (a, s) => "  " ++ s ++ " " ++ a ++ " "

/-- The emoji art's width in columns (4 + an emoji of 2 + 1). -/
def emojiW : Nat := 7

/-! ## The whole start text -/

inductive Shape where
  | image (k : Kind) | blocks | emoji | plain
  deriving BEq, Repr

/-- Which banner: an inline image or colour blocks where available, the emoji banner where colour blocks are not
available or the terminal is narrow, the plain text otherwise (ASCII fallback, or emoji unlikely). -/
def shape (get : String → Option String) (unicode : Bool) (cols : Nat) : Shape :=
  match detect get unicode with
  | .kitty => .image .kitty
  | .iterm => .image .iterm
  | .sixel => .image .sixel
  | .halfblock => if cols ≥ sideMin then .blocks else if emojiOK get unicode then .emoji else .plain
  | .none => if emojiOK get unicode then .emoji else .plain

/-- **The banner and the start text**, for a terminal `cols` wide. `text` is the version line, the coverage
summary and the tutorial line. -/
def startText (get : String → Option String) (unicode : Bool) (cols0 : Nat) (text0 : List String)
    (cell : Option (Nat × Nat) := none) (fullDefault : Bool := false) : String :=
  -- the full logo for inline images on the first launch (`fullDefault`) and with CERTIRISCH_BANNER=full; the avatar
  -- otherwise and with CERTIRISCH_BANNER=avatar (the colour blocks always use the avatar; the lead, 2026-12-16)
  let full := match get "CERTIRISCH_BANNER" with
    | some "full" => true
    | some "avatar" => false
    | _ => fullDefault
  let pngRaw := if full then logoPngRaw else pngRaw
  let px := match cell with | some (h, _) => sixelPxFor h | none => 160
  let sixelRaw := match sixelSizes.find? (·.1 == px) with
    | some (_, a, l) => if full then l else a
    | none => if full then logoSixelRaw else sixelRaw
  let cols := min cols0 maxWidth
  let plainText := String.join (text0.map (· ++ "\n"))
  let text := text0
  match shape get unicode cols with
  | .plain => plainText
  | .emoji =>
    let tw := if cols > emojiW + 2 then cols - emojiW - 2 else 40
    sideBySide (emojiArt (donkeyOK get)) emojiW (textBlock tw text)
  | .blocks =>
    let art := ((bodyOf halfblockRaw).splitOn "\n").filter (· ≠ "")
    sideBySide art artCols (textBlock (cols - margin - artCols - gap - 1) text) margin
  | .image k =>
    let b64 := (bodyOf pngRaw).trimAscii.toString
    -- sixel beside the text needs the image's size in cells, from the terminal's cell size (the lead, 2026-12-16:
    -- foot at 160 columns stacked); without it, stack
    let sixelCells : Option (Nat × Nat) := cell.map fun (h, w) => ((px + h - 1) / h, (px + w - 1) / w)
    if cols < sideMin || (k == .sixel && sixelCells.isNone) then
      (match k with
        | .kitty => kitty b64 ++ "\n"
        | .iterm => iterm b64 ++ "\n"
        | _ => (bodyOf sixelRaw).trimAscii.toString ++ "\n") ++ plainText
    else
      let tb := textBlock (cols - margin - artCols - gap - 1) text
      -- room for the image below the cursor (the terminal scrolls if needed), then back to its top row
      let reserve := String.join (List.replicate artRows "\n") ++ s!"\x1b[{artRows}A"
      match k with
      | .sixel =>
        let (r, c) := sixelCells.getD (artRows, artCols)
        let reserveS := String.join (List.replicate r "\n") ++ s!"\x1b[{r}A"
        -- save the cursor at the image's top-left, draw, come back, then write the text rows to its right
        reserveS ++ "\x1b7" ++ s!"\x1b[{margin}C" ++ (bodyOf sixelRaw).trimAscii.toString ++ "\x1b8" ++
          besideImage (textBlock (cols - margin - c - gap - 1) text) r c
      | .kitty =>
        -- drawn without moving the cursor (C=1), then the text rows to its right
        reserve ++ s!"\x1b[{margin}C" ++ kitty b64 (move := false) ++ besideImage tb
      | _ =>
        -- iTerm2 moves the cursor below the image: back up, then the text rows
        reserve ++ s!"\x1b[{margin}C" ++ iterm b64 ++ s!"\r\x1b[{artRows}A" ++ besideImage tb

/-- The full logo alone, as an inline image (for `:about`; the lead, 2026-12-16): sized by the cell height for sixel,
in cells for kitty and iTerm2; empty on terminals without an image protocol. -/
def logoPicture (get : String → Option String) (unicode : Bool) (cell : Option (Nat × Nat)) : String :=
  match detect get unicode with
  | .kitty => s!"\x1b[{margin}C" ++ kitty (bodyOf logoPngRaw).trimAscii.toString ++ "\n"
  | .iterm => s!"\x1b[{margin}C" ++ iterm (bodyOf logoPngRaw).trimAscii.toString ++ "\n"
  | .sixel =>
    let px := match cell with | some (h, _) => sixelPxFor h | none => 160
    let raw := match sixelSizes.find? (·.1 == px) with | some (_, _, l) => l | none => logoSixelRaw
    s!"\x1b[{margin}C" ++ (bodyOf raw).trimAscii.toString ++ "\n"
  | _ => ""

/-- The banner's picture alone (for tests and `--banner` previews). -/
def picture : Kind → String
  | .kitty => kitty (bodyOf pngRaw).trimAscii.toString ++ "\n"
  | .iterm => iterm (bodyOf pngRaw).trimAscii.toString ++ "\n"
  | .sixel => (bodyOf sixelRaw).trimAscii.toString ++ "\n"
  | .halfblock => bodyOf halfblockRaw
  | .none => ""

end Risch.Tool.Banner
