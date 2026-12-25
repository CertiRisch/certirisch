import Tool.Explain

/-!
# ADR 0077 step B: the tool's claims, typed, and the one place their sentences are written

Each route sets its answer's claim where it decides its text (B2, option (a)); `toResult` prints the claim's lines
(`Claim.lines`), never a route's own status sentence. The sentences are the lead's four templates and the non-answer
texts (approved 2026-12-23; `~/scratch/plans/stepB-wording.md`):
1. the shown formula proved: "Proved in Lean, exactly as shown, <where> (see --details)."
2. another form proved: "Proved in Lean <where>, in another form (see --details). The form shown was checked
   numerically at sample points." (the second sentence only where a check of the run accepted that exact text)
3. existence only: "An elementary antiderivative is proved in Lean to exist <where> (see --details). The formula shown
   was checked numerically at sample points."
4. not elementary: "Proved in Lean, not a failed search[, on each interval where the integrand is real: …]
   (see --details)."
No condition is dropped: the claim's qualifiers ("for any choice of the roots", "away from the points where that form
is undefined", …) stay inside the sentence. "(see --details)" is the command line's; the REPL and the web page name
their own way (`Front`).
-/

namespace Risch.Tool.Claims

/-- What the claim is about (ADR 0077 C, requirement 1): every route still claims about its own input; runQ's
`lowerQ_real` is the first proved lowering from the "Read as" tree (for C). -/
inductive Basis where
  | readTree
  | engineInput
  deriving BEq, Repr, Inhabited

/-- **Where a statement holds**: the set the route's theorem gives, in the words the sentence prints. -/
inductive Where where
  /-- every real `x` -/
  | everywhere
  /-- the listed intervals, separately (`x < −1`, `−1 < x < 1`, …) -/
  | intervals (texts : List String)
  /-- the integrand's own conditions, as one clause (`x ≠ 0 and log(x) + 3 ≠ 0`) -/
  | conditions (text : String)
  /-- each interval where the integrand and the formula shown are both defined, with an optional named bound (`x > 0`)
  that a proved check accepted; `boundOnly` when both are proved defined on the whole bound (then just the bound) -/
  | definedBoth (bound : Option String) (boundOnly : Bool)
  /-- each interval where the integrand is defined -/
  | integrandDefined
  /-- near each point where the integrand is defined (a germ), or of the named set -/
  | nearPoints (on : Option String)
  /-- the claim's own clause, written by the route from its theorem (C7a's per-interval readings) -/
  | clause (text : String)
  /-- no set -/
  | unstated
  deriving BEq, Repr, Inhabited

/-- **The kind of claim.** -/
inductive Kind where
  /-- the formula shown is proved (template 1). **Set only by the final check** (`Tool/FinalClaim.lean`; the lead,
  2026-12-24; `Test/OnlyFinalClaim.lean`) -/
  | shownProved
  /-- a route's proposal: the final check decides (template 1 only through checkA, checkFloor or checkArcIv; otherwise
  `Run.weakerPass`'s sentence) -/
  | routeProved
  /-- a route's proposal not confirmed by the read-back, whose formula reads the same as the text shown: what the
  route's theorem gives, without "exactly as shown" and without "in another form" (the lead, 2026-12-24) -/
  | stated
  /-- another form is proved; the form shown rewrites it (template 2) -/
  | otherForm
  /-- an elementary antiderivative is proved to exist; the formula shown was found separately (template 3) -/
  | existsOnly
  /-- not elementary (template 4) -/
  | notElem
  /-- an elementary antiderivative exists, but this version cannot print it yet -/
  | notPrinted
  /-- an elementary antiderivative exists, but the formula found failed one of the tool's checks (named under
  --details: numerical, or reading the formula back in) -/
  | checkFailed (which : String)
  /-- not answered: the reason, naming what stopped it where the tool knows -/
  | refusal (reason : String)
  /-- not answered within the time limit; the advice is the front end's -/
  | timeLimit (advice : String)
  /-- the input could not be read -/
  | parseError (msg : String)
  /-- no proof is claimed for the answer (the lead's decision for Preview.4, 2026-12-24: only checkA, checkFloor and
  checkArcIv prove a formula as printed; other answers state only what a theorem supports for the integrand as typed) -/
  | noClaim
  /-- no claim set (a route not converted yet) -/
  | unset
  deriving BEq, Repr, Inhabited

/-- **A claim.** -/
structure Claim where
  kind : Kind := .unset
  where_ : Where := .unstated
  /-- conditions kept inside the sentence, in order ("for any choice of the roots", …) -/
  quals : List String := []
  /-- "C may differ on each" -/
  perInterval : Bool := false
  /-- the formula's limit is taken where it is undefined (a qualifier says where); with template 1 still "exactly as
  shown" (`Proved.byF_sound`: the shown formula, with its limits, is the antiderivative; the lead, 2026-12-24) -/
  limitTaken : Bool := false
  /-- the form shown was accepted by a numerical check of this run on exactly that text (rule (d)) -/
  numChecked : Bool := false
  /-- what was done instead, when no such check ran (templates 2 and 3's second sentence) -/
  otherwise : Option String := none
  /-- template 2: the form shown may be undefined where the proved form is fine -/
  formMayBeUndefined : Bool := false
  /-- template 2 for a whole-line route whose formula the tool builds (not linked to the library's real form by a
  proof): "in the library's own form", that form under --details (the lead, 2026-12-24) -/
  libraryForm : Bool := false
  /-- the conditions under which the sentence's powers are taken (`x + 1000 > 0`, from "u^v is taken for u > 0"): put
  into the sentence's set itself (the final review, 2026-12-24), not on a line below -/
  bases : List String := []
  /-- the Σ note: what the roots are -/
  sumNote : Option String := none
  /-- not elementary with parameters: the values the theorem covers ("every transcendental n, such as n = π") -/
  generic : Option String := none
  /-- not elementary: the intervals where the integrand is real, each covered separately by the theorem -/
  realOn : List String := []
  basis : Basis := .engineInput
  deriving BEq, Repr, Inhabited

/-- The front end the sentences are for: how to show the details there. -/
inductive Front where
  | cli
  | repl
  | web
  deriving BEq, Repr, Inhabited

def Front.ofString (s : String) : Front := if s == "repl" then .repl else if s == "web" then .web else .cli

def Front.seeDetails : Front → String
  | .cli => "see --details"
  | .repl => "see :details"
  | .web => "see Details below"

/-- `a`, `a and b`, `a, b and c` -/
def andList : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: r => s!"{a}, {andList r}"

/-- The set, as a phrase after "Proved in Lean" (with its leading word). -/
def Where.phrase (w : Where) (v : String) : String :=
  match w with
  | .everywhere => s!"for every real {v}"
  | .intervals ts => andList (ts.map ("on " ++ ·))
  | .conditions t => s!"where {t}"
  | .definedBoth none _ => "on each interval where the integrand and the formula shown are both defined"
  | .definedBoth (some b) true => s!"for {b}"
  | .definedBoth (some b) false =>
    s!"for {b}, on each interval where the integrand and the formula shown are both defined"
  | .integrandDefined => "on each interval where the integrand is defined"
  | .nearPoints none => "near each point where the integrand is defined"
  | .nearPoints (some on) => s!"near each point of {on}"
  | .clause t => t
  | .unstated => ""

/-- "C may differ on each" applies: several listed intervals, or a per-interval set. -/
def Claim.cMayDiffer (c : Claim) : Bool :=
  c.perInterval || match c.where_ with
    | .intervals (_ :: _ :: _) | .definedBoth _ false | .integrandDefined | .conditions _ => true
    | _ => false

/-- The set phrase with the qualifiers and "C may differ on each". -/
def Claim.wherePhrase (c : Claim) (v cName : String) : String :=
  -- the powers' conditions first ("for x + 1000 > 0"); with them, "for every real x" would contradict, so it is left out
  let pre := if c.bases.isEmpty then [] else [s!"for {" and ".intercalate c.bases}"]
  let base := if !c.bases.isEmpty && c.where_ == .everywhere then "" else c.where_.phrase v
  let parts := pre ++ (if base.isEmpty then [] else [base]) ++ c.quals
  let s := ", ".intercalate parts
  if c.cMayDiffer && !s.isEmpty then s ++ s!"; {cName} may differ on each" else s

/-- The second sentence of templates 2 and 3: the numerical check, only where one ran on exactly the shown text. -/
def Claim.checkedSentence (c : Claim) (what : String) : List String :=
  if c.numChecked then [s!"{what} was checked numerically at sample points."]
  else match c.otherwise with
    | some t => [t]
    | none => []

/-- **The claim's lines** (the status block under the headline), for the front `f`, in the variable `v`, with the
integration constant's name `cName`. Facts the route adds (the limit note, "At a = 0: x", erfi) follow these. -/
def Claim.lines (c : Claim) (f : Front) (v cName : String) : List String :=
  let see := f.seeDetails
  let w := c.wherePhrase v cName
  let sp := if w.isEmpty then "" else " " ++ w
  match c.kind with
  | .shownProved =>
    -- the formula's limit taken where it is undefined: "exactly as shown" too, now that a check proves the shown
    -- formula with its limits (`Proved.byF_sound`, the lead, 2026-12-24); only `FinalClaim` sets template 1
    if c.limitTaken then [s!"Proved in Lean, exactly as shown,{sp} ({see})."]
    else if w.isEmpty then [s!"Proved in Lean, exactly as shown ({see})."]
    else [s!"Proved in Lean, exactly as shown,{sp} ({see})."]
  | .stated =>
    let base := c.where_.phrase v
    let rest := ", ".intercalate c.quals
    let cd := if c.cMayDiffer then s!"; {cName} may differ on each" else ""
    [(if base.isEmpty then "Proved in Lean" else s!"Proved in Lean {base}") ++ (if rest.isEmpty then "" else ", " ++ rest) ++
      cd ++ s!" ({see})."]
  | .otherForm | .routeProved =>
    if c.libraryForm then
      let base := c.where_.phrase v
      [(if base.isEmpty then "Proved in Lean in the library's own form" else s!"Proved in Lean {base}, in the library's own form") ++
        s!" ({see})."] ++
      (if c.numChecked then ["The formula shown was written from it and checked numerically at sample points."]
       else (c.otherwise.map ([·])).getD [])
    else
    -- "in another form" right after the set, before the conditions and "C may differ on each"
    let base := c.where_.phrase v
    let rest := ", ".intercalate c.quals
    let cd := if c.cMayDiffer then s!"; {cName} may differ on each" else ""
    let first := (if base.isEmpty then "Proved in Lean in another form" else s!"Proved in Lean {base}, in another form") ++
      (if rest.isEmpty then "" else ", " ++ rest) ++ cd ++ s!" ({see})."
    [first] ++ (c.sumNote.map ([·])).getD [] ++
      c.checkedSentence "The form shown" ++
      (if c.formMayBeUndefined then ["The form shown holds wherever it is defined."] else [])
  | .existsOnly =>
    [s!"An elementary antiderivative is proved in Lean to exist{sp} ({see})."] ++ c.checkedSentence "The formula shown"
  | .noClaim =>
    -- the lead (2026-12-24): a formula without a proved sentence says so plainly, and whether it was checked numerically;
    -- with no formula shown, the answer's own sentence (`otherwise`)
    match c.otherwise with
    | some t => [t]
    | none =>
      if c.numChecked then ["This formula is not proved. It was checked numerically at sample points."]
      else ["This formula is not proved. It was not checked numerically."]
  | .notElem =>
    let gen := (c.generic.map fun g => s!", for {g}").getD ""
    let on := if c.realOn.isEmpty then "" else ", on each interval where the integrand is real: " ++ andList c.realOn
    -- a set the theorem gives (near each point, on every interval containing a point where the integrand is defined)
    let pre := if c.bases.isEmpty then "" else s!", for {" and ".intercalate c.bases}"
    let ws := pre ++ if w.isEmpty || c.cMayDiffer then (if c.where_ == .unstated then "" else ", " ++ c.where_.phrase v)
      else if c.bases.isEmpty then ", " ++ w else if c.where_ == .unstated then "" else ", " ++ c.where_.phrase v
    [s!"Proved in Lean, not a failed search{gen}{ws}{on} ({see})."]
  | .notPrinted => [s!"Proved in Lean{sp} ({see})."]
  | .checkFailed _ => [s!"Its existence is proved in Lean{sp} ({see})."]
  | .refusal r => [r ++ " This doesn't tell you whether an elementary formula exists."]
  | .timeLimit advice => [advice ++ " This doesn't tell you whether an elementary formula exists."]
  | .parseError _ => []
  | .unset => []

/-- Template 1 (read only: setting it is the final check's). -/
def Kind.isShown : Kind → Bool
  | .shownProved => true
  | _ => false

end Risch.Tool.Claims
