import Tool.Repl
import Lasm.UI.Mount

/-!
# The web REPL's Lean entry (draft; ADR 0070 §28)

The terminal REPL's own logic, in the browser: every line goes through `Risch.Tool.Repl.step`, so commands, history,
`!n`, `:details`, `:json`, `:about`, `:license` and the answers are the CLI REPL's, word for word. The page composes
no wording (§27); it only lays out what this entry prints.

Each query runs in a fresh Lean instance (the page's Web Worker), so the REPL's state travels with the request as
JSON (`toggles`, the input `history`, the `last` result, which has its own JSON) and comes back updated. Nothing is
re-evaluated.

Input (`flags`, a JSON object):
- `{"mode": "banner"}` → `{"lines": Coverage.bannerText, "prompt": …}`;
- `{"mode": "line", "state": S, "line": L}` → `{"state": S', "out": …, "quit", "tutorial", "logo", "offer"}`;
- `{"mode": "tour", "state": S, "i": i}` → `{"text": tourText of example i (1-based), "n": …, "pause": …, "end": …}`;
- `{"mode": "content", "key": K}` → `--content K --json`'s object (e.g. `stopped`, `still-working`).
-/

open Lean Risch.Tool

namespace Risch.Tool.WebRepl

def stateToJson (st : Repl.State) : Json :=
  Json.mkObj [("details", toJson st.details), ("json", toJson st.json), ("history", toJson st.history),
    ("last", match st.last with | some r => toJson r | none => Json.null)]

def stateOfJson (j : Json) : Repl.State :=
  let b (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false
  { details := b "details", json := b "json", style := .unicode, dim := false, width := 100,
    history := (j.getObjValAs? (Array String) "history").toOption.getD #[],
    last := (j.getObjVal? "last").toOption.bind fun v => (Result.ofJson? v).toOption }

def answer (req : Json) : Json :=
  let st := stateOfJson ((req.getObjVal? "state").toOption.getD Json.null)
  match (req.getObjValAs? String "mode").toOption.getD "" with
  | "banner" =>
    Json.mkObj [("lines", toJson (Coverage.bannerText (unicode := true))), ("prompt", Json.str (Repl.prompt .unicode))]
  | "line" =>
    let line := (req.getObjValAs? String "line").toOption.getD ""
    let (st', r) := Repl.step st line
    Json.mkObj [("state", stateToJson st'), ("out", Json.str r.out), ("quit", toJson r.quit),
      ("tutorial", toJson r.tutorial), ("logo", toJson r.logo),
      ("offer", match r.offer with | some o => Json.str o | none => Json.null)]
  | "tour" =>
    let tour := Tutorial.tour
    let i := (req.getObjValAs? Nat "i").toOption.getD 1
    let text := match tour[i - 1]? with
      | some ex => Repl.tourText st ex i tour.size
      | none => ""
    Json.mkObj [("text", Json.str text), ("n", toJson tour.size), ("pause", Json.str (Repl.tourPause .unicode)),
      ("end", Json.str (Repl.tourEnd .unicode))]
  | "content" =>
    let k := (req.getObjValAs? String "key").toOption.getD ""
    (Content.json k).getD (Json.mkObj [("error", Json.str s!"unknown content key {k}")])
  | m => Json.mkObj [("error", Json.str s!"unknown mode {m}")]

end Risch.Tool.WebRepl

def main : IO Unit := do
  let s ← Lasm.UI.Mount.flags String
  let req := (Json.parse s).toOption.getD Json.null
  IO.println (Risch.Tool.WebRepl.answer req).compress
