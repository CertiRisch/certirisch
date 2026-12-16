/-!
# ADR 0070: sixel at draw time (untrusted display code)

The banner's image for sixel terminals is scaled to exactly 12 rows of the terminal's cell height and encoded here
(the lead, 2026-12-16: pre-rendered sizes 2× apart were too coarse, e.g. 7 rows with 36-pixel cells). The asset is a
palette image (`scripts/make_banner.py`, `pimg`): a line "W H N", a line with the `N` palette colours `r,g,b` in
percent separated by `;`, and the pixels as base64, one byte each, row by row, `255` transparent. Scaling is
nearest-neighbour; transparent pixels are left undrawn (`P2 = 1`).
-/

namespace Risch.Tool.Sixel

/-- A palette image. -/
structure PImg where
  w : Nat
  h : Nat
  palette : Array (Nat × Nat × Nat)
  px : ByteArray

def b64val (c : UInt8) : Option Nat :=
  let c := c.toNat
  if 65 ≤ c && c ≤ 90 then some (c - 65)
  else if 97 ≤ c && c ≤ 122 then some (c - 71)
  else if 48 ≤ c && c ≤ 57 then some (c + 4)
  else if c == 43 then some 62
  else if c == 47 then some 63
  else none

/-- Base64 to bytes (padding and anything else ignored). -/
def b64decode (s : String) : ByteArray := Id.run do
  let mut out : ByteArray := ByteArray.emptyWithCapacity (s.utf8ByteSize * 3 / 4 + 3)
  let mut acc : Nat := 0
  let mut bits : Nat := 0
  for c in s.toUTF8 do
    match b64val c with
    | some v =>
      acc := (acc <<< 6) ||| v
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        out := out.push ((acc >>> bits) &&& 0xFF).toUInt8
        acc := acc &&& ((1 <<< bits) - 1)
    | none => pure ()
  return out

/-- Read a palette image (after the asset's header line). -/
def parse (body : String) : Option PImg := do
  let ls := body.splitOn "\n"
  let dims := (ls.headD "").splitOn " "
  let w ← (dims.getD 0 "").toNat?
  let h ← (dims.getD 1 "").toNat?
  let pal ← ((ls.getD 1 "").splitOn ";").mapM fun t =>
    match t.splitOn "," with
    | [r, g, b] => do pure (← r.toNat?, ← g.toNat?, ← b.toNat?)
    | _ => none
  let px := b64decode (ls.getD 2 "")
  if px.size != w * h then none
  pure ⟨w, h, pal.toArray, px⟩

/-- **Encode** the image scaled to `size × size` pixels as a sixel stream. -/
def encode (img : PImg) (size : Nat) : String := Id.run do
  let n := img.palette.size
  let mut out : String := s!"\x1bP0;1;0q\"1;1;{size};{size}"
  for i in [0:n] do
    let (r, g, b) := img.palette[i]!
    out := out ++ s!"#{i};2;{r};{g};{b}"
  -- the source column and row of each target column and row
  let xs : Array Nat := (Array.range size).map fun x => x * img.w / size
  let ys : Array Nat := (Array.range size).map fun y => y * img.h / size
  -- one flat array of six-bit patterns, colour-major, reused band after band (only used rows are cleared)
  let mut bits : ByteArray := ByteArray.mk (Array.replicate (n * size) 0)
  let mut seen : Array Bool := Array.replicate n false
  let mut band := 0
  while band < size do
    let mut used : Array Nat := #[]
    for k in [0:6] do
      let y := band + k
      if y < size then
        let sy := ys[y]!
        let bit : UInt8 := (1 : UInt8) <<< k.toUInt8
        for x in [0:size] do
          let c := (img.px.get! (sy * img.w + xs[x]!)).toNat
          if c < n then
            if !seen[c]! then
              seen := seen.set! c true
              used := used.push c
            let o := c * size + x
            bits := bits.set! o (bits.get! o ||| bit)
    let mut first := true
    for c in used do
      out := out ++ (if first then "" else "$") ++ s!"#{c}"
      first := false
      -- run-length encoded six-bit characters
      let base := c * size
      let mut i := 0
      while i < size do
        let v := bits.get! (base + i)
        let mut j := i
        while j < size && bits.get! (base + j) == v do j := j + 1
        let ch := Char.ofNat (63 + v.toNat)
        let len := j - i
        out := if len > 3 then out ++ s!"!{len}" ++ ch.toString else out ++ String.ofList (List.replicate len ch)
        i := j
      -- clear this colour's row for the next band
      for x in [0:size] do bits := bits.set! (base + x) 0
      seen := seen.set! c false
    out := out ++ "-"
    band := band + 6
  return out ++ "\x1b\\"

end Risch.Tool.Sixel
