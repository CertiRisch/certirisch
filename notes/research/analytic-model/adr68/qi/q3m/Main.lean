import Tool.QIRoute
-- scratch (ADR 0076 Q3a measurement; untrusted harness): for each input, the tool's parser and converter, the library's
-- `runQ` over ℚ(i) (no rebasing producer, as in the tool), then Q3a's `RealForm.ofTower` on an integral answer.
open Risch Risch.Tool Risch.Printed Risch.Analytic.QI Risch.Tool.RealForm Risch.Tool.QIRoute

def esc (s : String) : String := s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def classify (s : String) : String :=
  match parseD s with
  | .error _ => "parseError"
  | .ok (src, _) =>
    match ToDExpr.ofSrc "x" src with
    | none => "noDExpr"
    | some e =>
      if !InQI e then "notInQI" else
      match runQ PE ιI noRebase e with
      | .refused _ => "refused"
      | .ran _ _ _ _ .notElementary => "notElementary"
      | .ran _ _ o _ (.integral c _) =>
        match ofTower conjKI o.T c.v c.logs c.roots with
        | .ok d =>
          let one (b : Bool) : Risch.Display.CheckQW := match lowerQ ιI (Risch.Display.diffQ d e b) with
            | some k => match Risch.M2I.buildK k with | .rep rc => ⟨b, rc⟩ | _ => ⟨b, ⟨[]⟩⟩
            | none => ⟨b, ⟨[]⟩⟩
          let q := if Risch.Display.checkQ d e (one true) then ":checkQ:intFirst"
            else if Risch.Display.checkQ d e (one false) then ":checkQ:dispFirst" else ":noCheckQ"
          (fun (r : String) => r ++ q) <|
          let g := Risch.Display.derivD d.main
          let tApp := match Risch.Trig.chooseQ (Risch.Display.trigMults g ++ Risch.Display.trigMults e) with
            | some q => (Risch.Display.encT q g).isSome && (Risch.Display.encT q e).isSome
            | none => false
          (fun (r : String) => r ++ (if tApp then ":tApplies" else ":tNA") ++ "|" ++ esc (ToDExpr.toText "x" d.main)) <|
          if Risch.Display.checkT d e then "integral:display:checkT"
          else if DispCheck.check (ToDExpr.toText "x" d.main) src "x" then "integral:display:numeric"
          else s!"integral:display:checkFailed:{esc (ToDExpr.toText "x" d.main)}"
        | .error r => s!"integral:refused:{reprStr r}"
      | _ => "other"

def main (args : List String) : IO Unit := do
  let s := args.headD ""
  let t0 ← IO.monoMsNow
  let k := classify s
  let t1 ← IO.monoMsNow
  IO.println s!"\{\"input\": \"{esc s}\", \"class\": \"{k}\", \"ms\": {t1 - t0}}"
