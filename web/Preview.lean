import Tool.Run
import Lasm.UI.Mount

/-!
# UW-preview: the web page's Lean entry (ADR 0070 §28)

Built by Lasm (`--target browser`) through `web/build_web.sh`; the page's Web Worker mounts one fresh instance per
query with `flags` = the input. `main` prints one line of JSON: `result`, the tool's structured result (schema 3,
`Outcome.toResult`, exactly what `certirisch --json` prints), and the core's own layouts of it, `text`
(`Result.toText`, Unicode) and `details` (`Result.toDetails`). The page renders these and composes no wording (§27).
-/

open Lean in
def main : IO Unit := do
  let s ← Lasm.UI.Mount.flags String
  let r := (Risch.Tool.run s).toResult "cli"
  IO.println (Json.mkObj [("result", ToJson.toJson r), ("text", Json.str (r.toText .unicode)),
    ("details", Json.str (r.toDetails .unicode))]).compress
