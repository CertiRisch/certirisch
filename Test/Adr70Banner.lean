import Tool.Banner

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

-- the pictures
#guard (((bodyOf halfblockRaw).splitOn "\n").filter (· ≠ "")).length == 20
#guard (chunks (bodyOf pngRaw).trimAscii.toString 4096).all (·.length ≤ 4096)
#guard (kitty "abc").endsWith "m=0;abc\x1b\\"
#guard (kitty (String.ofList (List.replicate 5000 'a'))).startsWith "\x1b_Ga=T,f=100,c=40,r=20,m=1;"
#guard picture .none == ""

/-- The digest an asset's header names. -/
def digestOf (s : String) : String := ((headerOf s).splitOn "avatar-sha256=").getLast!

#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "sha256sum", args := #["assets/certirisch-avatar.png"] }
  if out.exitCode != 0 then throw (IO.userError "sha256sum failed")
  let sha := (out.stdout.splitOn " ").head!
  for (n, a) in [("halfblock", halfblockRaw), ("png", pngRaw), ("sixel", sixelRaw)] do
    unless digestOf a == sha do
      throw (IO.userError s!"the {n} banner asset was not generated from the committed avatar: run scripts/make_banner.py")
  -- control: a wrong digest is rejected by the same comparison
  let bad := (if sha.front == '0' then "1" else "0") ++ (sha.drop 1).toString
  if digestOf (halfblockRaw.replace sha bad) == sha then
    throw (IO.userError "control: a changed digest was accepted")
  IO.println s!"banner assets: generated from avatar {sha.take 12}…; control rejected"

end Risch.Tool.TestBanner
