import Tool.BuildInfo
import Lean.Data.Json

/-!
# ADR 0070 U2r: the coverage manifest and its renderers (untrusted)

`coverage.json` (repository root) is the one source of the coverage text: the REPL banner's summary, `:about`, and
the README block (`certirisch --coverage-markdown`), so they cannot drift (ADR 0070 amendment 3). It is embedded
at build time; `Test/Adr70Coverage.lean` checks that the embedded copy equals the file, that the README block
equals `markdown`, and that every theorem it names exists.

Per class it separates what the **library** decides from what the **tool** reaches from typed input (the algebraic
milestones decide on an `AlgInput`, which typed formulas reach since ADR 0065's C7a: one radical, `r(x, y) where
F(x, y) = 0`, or `RootOf(F)`).
-/

namespace Risch.Tool.Coverage

open Lean (Json)

/-- The manifest as embedded at build time. -/
def raw : String := include_str "../coverage.json"

structure Part where
  status : String
  theorems : List String := []
  note : String := ""
  until? : String := ""
  deriving Inhabited

structure Class where
  id : String
  short : String
  /-- the banner's shorter name (lines under ~78 columns) -/
  banner : String
  plain : String
  library : Part
  tool : Part
  conditions : List String
  readMore : List String
  /-- what the tool's `decides-conditional` is conditional on, in a few words for the banner and the summary
  ("Decides for genus 0: …"; the lead, 2026-12-20); empty for the other statuses -/
  bannerCondition : String := ""
  deriving Inhabited

structure Manifest where
  /-- one sentence for the banner's first line under the version -/
  summaryLine : String
  /-- the project's home page (the lead, 2026-12-16: https://github.com/CertiRisch) -/
  url : String
  repository : String
  tutorialPath : String
  classes : List Class
  deriving Inhabited

def strs (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap fun v => (v.getStr?).toOption
  | _ => []

def str (j : Json) (k : String) : String := ((j.getObjVal? k).bind (·.getStr?)).toOption.getD ""

def part (j : Json) : Part :=
  { status := str j "status", theorems := strs j "theorems", note := str j "note", until? := str j "until" }

def parse (s : String) : Except String Manifest := do
  let j ← Json.parse s
  let p ← j.getObjVal? "project"
  let cs ← match j.getObjVal? "classes" with
    | .ok (.arr a) => pure a.toList
    | _ => throw "coverage.json: no classes"
  pure { summaryLine := str p "summary", url := str p "url", repository := str p "repository", tutorialPath := str p "tutorial_path"
         classes := cs.map fun c =>
           { id := str c "id", short := str c "short", banner := str c "banner", plain := str c "plain"
             library := part ((c.getObjVal? "library").toOption.getD Json.null)
             tool := part ((c.getObjVal? "tool").toOption.getD Json.null)
             conditions := strs c "conditions", readMore := strs c "read_more"
             bannerCondition := str c "banner_condition" } }

/-- The embedded manifest (a broken embedded file is a build-time mistake: the coverage test fails on it). -/
def manifest : Manifest := (parse raw).toOption.getD default

/-! ## Renderers -/

def versionLine (unicode : Bool := true) : String :=
  let lead := if unicode then "∫" else "int"
  let dot := if unicode then " · " else " - "
  let stamp := if BuildInfo.isPreview then "preview" else if BuildInfo.isDev then "development build" else s!"{BuildInfo.commit}, {BuildInfo.date}"
  s!"{lead} CertiRisch {BuildInfo.version} ({stamp}){dot}Lean {Lean.versionString}{dot}Mathlib {BuildInfo.mathlib}"

/-- The version line in two parts, for the banner (each under the width beside the picture). -/
def versionLines (unicode : Bool := true) : List String :=
  let dot := if unicode then " · " else " - "
  let stamp := if BuildInfo.isPreview then "preview" else if BuildInfo.isDev then "development build" else s!"{BuildInfo.commit}, {BuildInfo.date}"
  [s!"CertiRisch {BuildInfo.version} ({stamp})", s!"Lean {Lean.versionString}{dot}Mathlib {BuildInfo.mathlib}"]

def shorts (m : Manifest) (p : Class → Bool) (dot : String) : String :=
  dot.intercalate ((m.classes.filter p).map (·.short))

def bannerNames (m : Manifest) (p : Class → Bool) (dot : String) : String :=
  dot.intercalate ((m.classes.filter p).map (·.banner))

/-- The `decides-conditional` classes grouped by their own condition (`bannerCondition`), in manifest order: one
"Decides for ⟨condition⟩: ⟨names⟩" line each (the lead, 2026-12-20: not "for generic constants" unless that is the
condition). `name` picks the short or the banner name. -/
def condLines (m : Manifest) (name : Class → String) (dot : String) : List (String × String) :=
  let cs := m.classes.filter (·.tool.status == "decides-conditional")
  let conds := cs.foldl (fun acc c => if acc.contains c.bannerCondition then acc else acc ++ [c.bannerCondition]) []
  conds.map fun k =>
    (if k = "" then "under conditions" else s!"for {k}",
     dot.intercalate ((cs.filter (·.bannerCondition == k)).map name))

/-- The 3–4 line summary under the version line (about the **tool**). -/
def summary (m : Manifest := manifest) (unicode : Bool := true) : List String :=
  let dot := if unicode then " · " else ", "
  let dec := shorts m (·.tool.status == "decides") dot
  let some_ := shorts m (·.tool.status == "answers-some") dot
  let coming := bannerNames m (fun c => c.tool.status == "not-yet" && c.library.status != "not-yet") dot
  let notYet := bannerNames m (fun c => c.tool.status == "not-yet" && c.library.status == "not-yet") dot
  (if m.summaryLine = "" then [] else [s!"  {m.summaryLine}"]) ++
  ["  Decides elementary integrability, with proofs, for:", s!"    {dec}"] ++
  (condLines m (·.short) dot).map (fun (k, names) => s!"  Decides {k}: {names}") ++
  (if some_ = "" then [] else [s!"  Answers many integrals ({some_}), not yet as a decision"]) ++
  (if coming = "" then [] else [s!"  Coming soon: {coming}"]) ++
  (if notYet = "" then [] else [s!"  Not yet: {notYet}"]) ++
  [s!"  :help for commands{dot}:about for full coverage"]

def tutorialLine (m : Manifest := manifest) : String :=
  let where_ := match BuildInfo.tag with
    | some t => if m.repository = "" then m.tutorialPath else s!"{m.repository}/blob/{t}/{m.tutorialPath}"
    | none => if m.repository = "" then m.tutorialPath else s!"{m.repository}/blob/main/{m.tutorialPath}"
  s!"New here? Try :tutorial, or read {where_}"

/-- **The banner's text** (the lead, 2026-12-16, after Julia's REPL banner): the version line; the summary and the
project URL; what it decides; what is coming; the commands. Short enough to sit beside the picture. -/
def bannerText (m : Manifest := manifest) (unicode : Bool := true) : List String :=
  let dot := if unicode then " · " else " - "
  let dec := bannerNames m (·.tool.status == "decides") dot
  let some_ := bannerNames m (·.tool.status == "answers-some") dot
  let coming := bannerNames m (fun c => c.tool.status == "not-yet" && c.library.status != "not-yet") dot
  let (s1, s2) := match m.summaryLine.splitOn ", checked" with
    | [a, b] => (a ++ ",", "checked" ++ b)
    | _ => (m.summaryLine, "")
  [s!"CertiRisch {BuildInfo.version}{dot}Lean {Lean.versionString}{dot}Mathlib {BuildInfo.mathlib}",
   s1, (if m.url = "" then s2 else s!"{s2}  {m.url}"),
   s!"Decides: {dec}"] ++
  (condLines m (·.banner) dot).map (fun (k, names) => s!"Decides {k}: {names}") ++
  (if some_ = "" then [] else [s!"Answers many: {some_}"]) ++
  (if coming = "" then [] else [s!"Coming soon: {coming}"]) ++
  [s!":tutorial to start{dot}:help{dot}:about{dot}:license"]

/-- The tutorial line split for the banner: the URL on its own line. -/
def tutorialLines (m : Manifest := manifest) : List String :=
  match (tutorialLine m).splitOn " or read " with
  | [a, url] => [a ++ " or read", "  " ++ url]
  | _ => [tutorialLine m]

/-- The project line of the banner. -/
def projectLine (m : Manifest := manifest) : String := if m.url = "" then "" else s!"Project: {m.url}"

def statusWords (library : Bool) : String → String
  | "decides" => "decides"
  | "decides-conditional" => "decides, under the conditions below"
  | "answers-some" => "answers many inputs, not yet as a decision"
  | _ => if library then "not yet" else "not yet from typed input"

/-- **`:about`**: every class, with what the library decides and what the tool reaches, and what the words mean. -/
def about (m : Manifest := manifest) : String :=
  let cls := m.classes.map fun c =>
    s!"• {c.short}: {c.plain}\n" ++
    s!"    the library: {statusWords true c.library.status}{if c.library.note = "" then "" else s!" ({c.library.note})"}\n" ++
    s!"    this tool:   {statusWords false c.tool.status}{if c.tool.note = "" then "" else s!" ({c.tool.note})"}\n" ++
    (if c.conditions.isEmpty then "" else s!"    conditions:  {"; ".intercalate c.conditions}\n") ++
    (if c.library.theorems.isEmpty then "" else s!"    theorems:    {", ".intercalate c.library.theorems}\n") ++
    (if c.readMore.isEmpty then "" else s!"    read more:   {"; ".intercalate c.readMore}\n")
  versionLine ++ "\n" ++ (if manifest.url = "" then "" else s!"Project: {manifest.url}\n") ++ "\n" ++
  "What \"decides\" means: for every input in the class, the answer is either an antiderivative or a proof that " ++
  "none is elementary (no formula built from x, constants (complex too), + − × ÷, powers, roots and other " ++
  "algebraic functions, exp, log, sin, cos, tan and their inverses has it as derivative), never \"don't know\"; each answer of the library is proved by a Lean theorem; this tool's translation of the typed input is tested but not yet proved.\n\n" ++
  String.join cls ++ "\n" ++
  "Refusals say what they mean: an input outside these classes, or a case the run cannot settle, gets a plain " ++
  "reason instead of an answer.\n" ++
  "License: :license shows CertiRisch's license, the third-party notices and the logo's provenance.\n" ++
  "Conditional answers: answers for symbolic constants (letters standing for unknown numbers) hold for generic values, with special values printed " ++
  "separately; some assume constants such as log 2 and e algebraically independent (no polynomial relation " ++
  "with rational coefficients between them: the Schanuel boundary).\n"

/-- **The README block** (between `<!-- coverage:begin -->` and `<!-- coverage:end -->`). -/
def markdown (m : Manifest := manifest) : String :=
  let row (c : Class) : String :=
    s!"| {c.short} | {statusWords true c.library.status} | {statusWords false c.tool.status} | " ++
    s!"{"; ".intercalate c.conditions} |\n"
  "<!-- coverage:begin (generated by `certirisch --coverage-markdown` from coverage.json; do not edit) -->\n" ++
  "| Class | The library | The `certirisch` tool | Conditions |\n|---|---|---|---|\n" ++
  String.join (m.classes.map row) ++ "<!-- coverage:end -->\n"

end Risch.Tool.Coverage
