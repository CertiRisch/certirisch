import Tool.Run
import Lasm.UI.Mount

/-!
# UW-preview: the web page's Lean entry (ADR 0070 §28)

Built by Lasm (`--target browser`) through `web/build_web.sh`; the page's Web Worker mounts one fresh instance per
query with `flags` = the input. `main` prints one line of JSON: `result`, the tool's structured result (schema 3,
`Outcome.toResult` for the web front: exactly what `certirisch --json --internal-front web` prints; the web front's
refusals carry the example inputs (`refusal.inputs`, shown as buttons) instead of shell commands), and the core's own layouts of it, `text`
(`Result.toText`, Unicode) and `details` (`Result.toDetails`). The page renders these and composes no wording (§27).

`flags` is either the input alone (text at width 100, as `certirisch` prints off a terminal) or
`{"input": …, "width": w}`: the page passes its output box's width in monospace characters, so the text is laid out
once, by the core, at the width it is shown (clamped to 20–100, as `certirisch --width`).
-/

open Lean in
def main : IO Unit := do
  let s ← Lasm.UI.Mount.flags String
  let (inp, width) : String × Nat := match Json.parse s with
    | .ok j => match j.getObjValAs? String "input" with
      | .ok i => (i, max 20 (min 100 ((j.getObjValAs? Nat "width").toOption.getD 100)))
      | .error _ => (s, 100)
    | .error _ => (s, 100)
  let r := (Risch.Tool.run inp).toResult "web"
  IO.println (Json.mkObj [("result", ToJson.toJson r), ("text", Json.str (r.toText .unicode (width := width))),
    ("details", Json.str (r.toDetails .unicode (width := width)))]).compress
