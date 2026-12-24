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

/-- The stage note the worker forwards to the page (`worker.js`): the run has entered C7a's class runs. -/
def stageC7a : String := "certirisch-stage: c7a"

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

open Lean in
def main : IO Unit := do
  let s ← Lasm.UI.Mount.flags String
  let (inp, width) : String × Nat := match Json.parse s with
    | .ok j => match j.getObjValAs? String "input" with
      | .ok i => (i, max 20 (min 100 ((j.getObjValAs? Nat "width").toOption.getD 100)))
      | .error _ => (s, 100)
    | .error _ => (s, 100)
  let delay : Nat := match Json.parse s with
    | .ok j => (j.getObjValAs? Nat "stopgapDelayMs").toOption.getD 0
    | .error _ => 0
  let line (r : Risch.Tool.Result) : String :=
    (Json.mkObj [("result", ToJson.toJson r), ("text", Json.str (r.toText .unicode (width := width))),
      ("details", Json.str (r.toDetails .unicode (width := width)))]).compress
  -- the class runs' stage note (the lead, 2026-12-20): C7a's budget (Tool/Main.lean `budgetedRun`) needs processes,
  -- which the Web Worker has not. The probing run stops just before the class runs (verdict `pending`); then the worker
  -- is told (`stageC7a` on stderr), so the page's 60 s stop can say the class runs were working. Every other input is
  -- answered by the probing run itself, as in `budgetedRun`.
  -- the trig stopgap only when the run left enough time of the page's 60 s (`stopgapWithin`), as the CLI
  let t0 ← IO.monoMsNow
  let o := Risch.Tool.run inp (probe := true) (proofPass := false)
  let o ← if o.verdict == "pending" then do
      IO.eprintln stageC7a
      (← IO.getStderr).flush
      pure (Risch.Tool.run inp (proofPass := false))
    else pure o
  -- the overrun guard (the lead, 2026-12-23): the plain answer first, on stderr, so the page keeps it if its 60 s
  -- limit cuts the stopgap pass off; then the pass (only if the run left enough time), and the final line
  -- the plain answer: the final claim without the one checker; the full pass only within the time
  IO.eprintln (earlyPrefix ++ line ((Risch.Tool.proofPass o (atoms := false)).toResult "web"))
  (← IO.getStderr).flush
  let o ← if (← IO.monoMsNow) - t0 ≤ 60 * 750 then do
      if delay > 0 then spinMs delay
      pure (Risch.Tool.proofPass o)
    else pure (Risch.Tool.proofPass o (atoms := false))
  IO.println (line (o.toResult "web"))
