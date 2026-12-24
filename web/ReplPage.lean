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

def lineJson (st' : Repl.State) (r : Repl.Reply) : Json :=
  Json.mkObj [("state", stateToJson st'), ("out", Json.str r.out), ("quit", toJson r.quit),
    ("tutorial", toJson r.tutorial), ("logo", toJson r.logo),
    ("offer", match r.offer with | some o => Json.str o | none => Json.null)]

def answer (req : Json) : Json :=
  let st := stateOfJson ((req.getObjVal? "state").toOption.getD Json.null)
  match (req.getObjValAs? String "mode").toOption.getD "" with
  | "banner" =>
    Json.mkObj [("lines", toJson (Coverage.bannerText (unicode := true))), ("prompt", Json.str (Repl.prompt .unicode))]
  | "line" =>
    let line := (req.getObjValAs? String "line").toOption.getD ""
    let (st', r) := Repl.step st line
    lineJson st' r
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

/-- For the browser overrun test only (`web/parity/overrun.mjs`, which adds `stopgapDelayMs` to the request; the pages
never send it): wait this long before the stopgap pass, as a pass that runs long would (a busy wait: no timer is
needed in the worker). -/
def spinMs (d : Nat) : IO Unit := do
  let t ← IO.monoMsNow
  repeat
    if (← IO.monoMsNow) - t ≥ d then break

/-- The prefix of the plain answer's line on stderr (the overrun guard): the worker forwards it to a page that asks
(`wantEarly`), which keeps it if its time limit cuts the stopgap pass off. -/
def earlyPrefix : String := "certirisch-early: "

/-- The stage note the worker forwards to the page (`worker.js`): the run has entered C7a's class runs. -/
def stageC7a : String := "certirisch-stage: c7a"

/-- **A line, with the class runs' stage note** (the lead, 2026-12-20; as `web/Preview.lean`): the line goes through
`Repl.step` with the probing run (it stops just before C7a's class runs, verdict `pending`). If it stopped there, the
worker is told (`stageC7a` on stderr) and the line goes through `Repl.step` again with the full run; otherwise the
probing run's answer is the answer (it never reached the class runs, so it is the full run's). -/
def answerIO (req : Json) : IO Json := do
  if (req.getObjValAs? String "mode").toOption != some "line" then return answer req
  let st := stateOfJson ((req.getObjVal? "state").toOption.getD Json.null)
  let line := (req.getObjValAs? String "line").toOption.getD ""
  match Repl.pending st line with
  | none =>
    -- a command: no run
    let (st1, r1) := Repl.step st line
    return lineJson st1 r1
  | some s =>
    -- the integrand runs here, as the CLI's child does: the probing run, then the full run if it stopped before the
    -- class runs; the trig stopgap only when the run left enough time of the page's 60 s (`stopgapWithin`)
    let t0 ← IO.monoMsNow
    let o := run s (probe := true) (proofPass := false)
    let o ← if o.verdict == "pending" then do
        IO.eprintln stageC7a
        (← IO.getStderr).flush
        pure (run s (proofPass := false))
      else pure o
    -- the overrun guard (the lead, 2026-12-23): the plain answer's line first, on stderr; then the pass
    let (st0, r0) := Repl.step st line (fun _ => (proofPass o (atoms := false)).toResult "repl")
    IO.eprintln (earlyPrefix ++ (lineJson st0 r0).compress)
    (← IO.getStderr).flush
    let o ← if (← IO.monoMsNow) - t0 ≤ 60 * 750 then do
        let delay := (req.getObjValAs? Nat "stopgapDelayMs").toOption.getD 0
        if delay > 0 then spinMs delay
        pure (proofPass o)
      else pure (proofPass o (atoms := false))
    let (st', r) := Repl.step st line (fun _ => o.toResult "repl")
    return lineJson st' r

end Risch.Tool.WebRepl

def main : IO Unit := do
  let s ← Lasm.UI.Mount.flags String
  let req := (Json.parse s).toOption.getD Json.null
  IO.println (← Risch.Tool.WebRepl.answerIO req).compress
