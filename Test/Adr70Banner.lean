import Tool.Banner
import Tool.Coverage

/-!
# ADR 0070 U2r: the banner

- Each stored asset's header names the sha256 of the committed `assets/certirisch-avatar.png` (so the assets were
  generated from it by `scripts/make_banner.py`; `make_banner.py --check` regenerates and compares them, by hand,
  since the gate's image has no Pillow).
- The environment rule picks the picture (amendment 3).
- kitty's chunks are at most 4096 bytes, and the last one ends the transfer.

**Negative controls** (rule 9): a wrong digest is rejected by the same comparison; `NO_COLOR`, `TERM=dumb` and
the ASCII fallback give no picture even in kitty; tmux turns the image protocols off.
-/

open Risch.Tool.Banner

namespace Risch.Tool.TestBanner

def env (l : List (String × String)) : String → Option String := fun k => l.lookup k

#guard detect (env [("TERM", "xterm-kitty")]) true == .kitty
#guard detect (env [("KITTY_WINDOW_ID", "1")]) true == .kitty
#guard detect (env [("TERM_PROGRAM", "iTerm.app")]) true == .iterm
#guard detect (env [("TERM_PROGRAM", "WezTerm")]) true == .iterm
#guard detect (env [("TERM", "foot")]) true == .sixel
#guard detect (env [("CERTIRISCH_SIXEL", "1"), ("TERM", "xterm")]) true == .sixel
#guard detect (env [("COLORTERM", "truecolor")]) true == .halfblock
#guard detect (env [("TERM", "xterm-256color")]) true == .none
-- controls
#guard detect (env [("TERM", "xterm-kitty"), ("NO_COLOR", "1")]) true == .none
#guard detect (env [("TERM", "dumb"), ("COLORTERM", "truecolor")]) true == .none
#guard detect (env [("TERM", "xterm-kitty")]) false == .none
#guard detect (env [("TERM", "xterm-kitty"), ("TMUX", "/tmp/t"), ("COLORTERM", "truecolor")]) true == .halfblock
-- tmux's own answer about the client (the lead, 2026-12-16): sixel, else RGB colour blocks, else the emoji banner
#guard detect (env [("TMUX", "/tmp/t"), ("CERTIRISCH_TMUX_FEATURES", "256,RGB,sixel,title")]) true == .sixel
#guard detect (env [("TMUX", "/tmp/t"), ("CERTIRISCH_TMUX_FEATURES", "256,clipboard,RGB,title")]) true == .halfblock
#guard detect (env [("TMUX", "/tmp/t"), ("COLORTERM", "truecolor"), ("CERTIRISCH_TMUX_FEATURES", "256,title")]) true == .none
-- controls: "sixel" only as part of another name is not sixel; no answer keeps the COLORTERM rule; outside tmux the
-- feature list is ignored; NO_COLOR still wins
#guard detect (env [("TMUX", "/tmp/t"), ("CERTIRISCH_TMUX_FEATURES", "nosixel,RGB")]) true == .halfblock
#guard detect (env [("TMUX", "/tmp/t"), ("CERTIRISCH_TMUX_FEATURES", "")]) true == .none
#guard detect (env [("TERM", "xterm"), ("CERTIRISCH_TMUX_FEATURES", "sixel")]) true == .none
#guard detect (env [("TMUX", "/tmp/t"), ("NO_COLOR", "1"), ("CERTIRISCH_TMUX_FEATURES", "sixel")]) true == .none

-- the pictures
#guard (((bodyOf halfblockRaw).splitOn "\n").filter (· ≠ "")).length == 12
#guard (chunks (bodyOf pngRaw).trimAscii.toString 4096).all (·.length ≤ 4096)
#guard (kitty "abc").endsWith "m=0;abc\x1b\\"
#guard (kitty (String.ofList (List.replicate 5000 'a'))).startsWith "\x1b_Ga=T,f=100,c=24,r=12,m=1;"
#guard (kitty "abc" (move := false)).startsWith "\x1b_Ga=T,f=100,c=24,r=12,C=1,m=0;"

-- the layout (the lead, 2026-12-16): side by side from 70 columns, emoji banner when narrow or without 24-bit colour
#guard shape (env [("COLORTERM", "truecolor")]) true 100 == .blocks
#guard shape (env [("COLORTERM", "truecolor")]) true 60 == .emoji
#guard shape (env [("TERM", "xterm-256color")]) true 100 == .emoji
#guard shape (env [("TERM", "linux")]) true 100 == .plain
#guard shape (env [("COLORTERM", "truecolor")]) false 100 == .plain
#guard shape (env [("TERM", "xterm-kitty")]) true 100 == .image .kitty
-- emoji: the tall ∫, the four animals, 🐴 unless 🫏 is known to render
#guard ((emojiArt true).map (fun l => decide ((l.splitOn "🫏").length > 1))) == [false, false, false, true]
#guard (emojiArt false).getLast! == "  ⌡ 🐴 "
#guard donkeyOK (env [("TERM", "xterm-kitty")]) && !donkeyOK (env [("TERM", "xterm-256color")])
-- every text row starts in the same column: the art rows are all `emojiW` columns wide (an emoji is 2 columns)
def width (s : String) : Nat := s.toList.foldl (fun n c => n + if c.val ≥ 0x1F000 then 2 else 1) 0
#guard (emojiArt true ++ emojiArt false).all fun l => width l == emojiW
-- (a short text block is centred beside the art)
#guard ((startText (env [("TERM", "xterm-256color")]) true 100 ["CertiRisch 1.0", "  line two"]).splitOn "\n").take 3 ==
  ["  ⌠ 🐓 ", "  ⎮ 🐈   CertiRisch 1.0", "  ⎮ 🐕     line two"]
-- the text block wraps to the width left of the picture
#guard (textBlock 30 ["  Coming to this tool: rational functions of sin, cos and more"]).all (·.length ≤ 30)
-- every banner line stays within 80 columns, even on a wide terminal (the lead, 2026-12-16)
#guard ((startText (env [("TERM", "xterm-256color")]) true 200
  Risch.Tool.Coverage.bannerText).splitOn "\n").all (width · ≤ 80)
-- the banner's text, in the order the lead gave (2026-12-16)
#guard (Risch.Tool.Coverage.bannerText.getLast?.getD "") == ":tutorial to start · :help · :about · :license"
#guard (Risch.Tool.Coverage.bannerText.head?.getD "").startsWith "CertiRisch "
-- the sixel size follows the cell height (exactly 12 rows, within 96-1440 px)
#guard sixelPxFor 20 == 240 && sixelPxFor 36 == 432 && sixelPxFor 80 == 960 && sixelPxFor 4 == 96 && sixelPxFor 200 == 1440
-- the palette images parse, and the encoder writes the requested size (and a control: a corrupted image does not parse)
#guard (Risch.Tool.Sixel.parse (bodyOf avatarPimgRaw)).isSome && (Risch.Tool.Sixel.parse (bodyOf logoPimgRaw)).isSome
#guard match Risch.Tool.Sixel.parse (bodyOf avatarPimgRaw) with
  | some img => ((Risch.Tool.Sixel.encode img 100).splitOn "\"1;1;100;100").length == 2
  | none => false
#guard (Risch.Tool.Sixel.parse ((bodyOf avatarPimgRaw).dropEnd 40).toString).isNone
-- sixel beside the text with a cell size (8 rows, 16 columns at 20x10 pixels; text at margin 2 + 24 + gap 2 (240 px for a 20-pixel cell)), stacked without one
#guard (((startText (env [("TERM", "foot")]) true 160 ["a", "b"] (some (20, 10))).splitOn "\x1b[28C").length > 1)
#guard !(((startText (env [("TERM", "foot")]) true 160 ["a", "b"] none).splitOn "\x1b[28C").length > 1)
#guard picture .none == ""

/-- The digest an asset's header names. -/
def digestOf (s : String) : String := ((headerOf s).splitOn "sha256=").getLast!

#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "sha256sum", args := #["assets/certirisch-avatar.png"] }
  if out.exitCode != 0 then throw (IO.userError "sha256sum failed")
  let sha := (out.stdout.splitOn " ").head!
  let out2 ← IO.Process.output { cmd := "sha256sum", args := #["assets/certirisch-logo-1024.png"] }
  let shaL := (out2.stdout.splitOn " ").head!
  unless digestOf avatarPimgRaw == sha do
    throw (IO.userError "the avatar's palette image was not generated from the committed avatar: run scripts/make_banner.py")
  unless digestOf logoPimgRaw == shaL do
    throw (IO.userError "the logo's palette image was not generated from the committed logo: run scripts/make_banner.py")
  for (n, a) in [("halfblock", halfblockRaw), ("png", pngRaw), ("sixel", sixelRaw)] do
    unless digestOf a == sha do
      throw (IO.userError s!"the {n} banner asset was not generated from the committed avatar: run scripts/make_banner.py")
  -- control: a wrong digest is rejected by the same comparison
  let bad := (if sha.front == '0' then "1" else "0") ++ (sha.drop 1).toString
  if digestOf (halfblockRaw.replace sha bad) == sha then
    throw (IO.userError "control: a changed digest was accepted")
  IO.println s!"banner assets: generated from avatar {sha.take 12}…; control rejected"

end Risch.Tool.TestBanner
