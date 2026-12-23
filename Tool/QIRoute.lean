import Tool.RealForm
import Tool.ToDExpr
import Tool.DispCheck
import Tool.Theorems
import Risch.Analytic.QI.RealNV
import Risch.AlgC.F2.Defs
import Risch.Display.Tower

/-!
# ADR 0076 Q4: the ℚ(i) transcendental route in the tool (untrusted wiring of the signed readings)

Spec: ADR 0076 §9. The route runs only where the trig route has no answer (`trigOutcome`'s two `unsupported` exits;
the call is the only change to `Tool/Run.lean`), and only on inputs in `InQI` with a trigonometric function. The
verdict is `runQ`'s; what is said follows the lead's wording rule (§8, the test helper `claimQ`):
- **notElementary:** the interval form (QI-NE) only when `AdmQ e`; otherwise only QI-NEg's germ form.
- **integral:** the interval reading (QI-RE, non-vacuous by QI-NV) only when `AdmQ e`; otherwise only QI-I's germ form.

The display is Q3a's `RealForm.ofTower` (a `DForm`), checked by ADR 0074's `checkT` where its encoding covers it,
otherwise by DispCheck at sample points, and the output says which. When there is no checked real display, the
answer stays `integral`, worded as proved but not printed in real form, and the proved complex form is shown under
`--details`.
-/

namespace Risch.Tool.QIRoute

open Risch Risch.Printed Risch.Analytic.QI Risch.Tool Risch.Tool.RealForm Risch.NumField Risch.M2I Risch.S2

/-- `ℚ(i) = NF Pi`: conjugation `a + b·i ↦ a − b·i`, and the real and imaginary parts. -/
def conjKI : ConjK KI where
  conj z := let p := z.toCPoly; NF.ofRat (p.coeff 0) + NF.ofRat (-(p.coeff 1)) * ιI
  iota := ιI
  reIm z := let p := z.toCPoly; some (p.coeff 0, p.coeff 1)
  roots R :=
    -- all factors simple and linear (`factorNF`, F2-D6): the roots `−q₀/q₁`
    let fs := AlgC.F2.factorNF (P := Pi) R
    if !fs.isEmpty && fs.all (fun qe => qe.2 == 1 && qe.1.natDegree == 1) then
      some (fs.map fun qe => -(qe.1.coeff 0) / qe.1.coeff 1)
    else none

/-- A trigonometric function occurs. -/
def hasTrig : DExpr → Bool
  | .sin _ | .cos _ | .tan _ | .cot _ | .sec _ | .csc _ | .arctan _ => true
  | .add a b | .mul a b => hasTrig a || hasTrig b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a => hasTrig a
  | _ => false

/-! ## The readings (names checked by `Test/Adr76Tool.lean`) -/

def rQIRE : Reading :=
  ⟨"interval reading", "Risch.Analytic.QI.runQ_real_on", "Risch/Analytic/QI/Route.lean",
   "on an open interval where the integrand is defined and every logarithm's argument is nonzero, the real form (with continuous arguments) is an antiderivative of the integrand", true, ""⟩
def rQINV : Reading :=
  ⟨"non-vacuity", "Risch.Analytic.QI.runQ_real_nonvacuous", "Risch/Analytic/QI/RealNV.lean",
   "next to every point where the integrand is defined there is an interval on which the interval reading's conditions hold", true, ""⟩
def rQII : Reading :=
  ⟨"germ", "Risch.Analytic.QI.runQ_integral_germ", "Risch/Analytic/QI/Route.lean",
   "near each real point where the integrand is defined, the certificate gives an elementary antiderivative there", true, ""⟩
def rQINE : Reading :=
  ⟨"not elementary (interval)", "Risch.Analytic.QI.runQ_notElementary_on", "Risch/Analytic/QI/Adm.lean",
   "on any set containing a point where the integrand is defined, no function elementary there is an antiderivative, with any constants (complex ones included)", true, ""⟩
def rQINEg : Reading :=
  ⟨"not elementary (germ)", "Risch.Analytic.QI.runQ_notElementary_germ", "Risch/Analytic/QI/Route.lean",
   "near each point where the integrand is defined, no elementary function has the integrand as its derivative", true, ""⟩

/-! ## The route's answer (mapped to the tool's `Outcome` by `Run.lean`) -/

structure Out where
  verdict : String
  display : Option String := none
  provedForm : Option String := none
  notes : List String := []
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  holds : String := ""
  detailNotes : List String := []
  /-- `rewrite` when a checked real display is shown (a rewrite of the proved form), else `""`. -/
  displayFrom : String := ""
  /-- How the display was checked: `checkT` (exact, ADR 0074), `checkQ` (exact, ADR 0076 Q3b) or `numeric`
  (DispCheck); `""` with no display. -/
  checkedBy : String := ""
  /-- The display passed `checkT` or `checkQ` (JSON's `rechecked`). -/
  checked : Bool := false
  deriving Inhabited

/-- The status line when the display passed ADR 0074's `checkT` or ADR 0076's `checkQ` (main's `proofLines` lists it: one status line). -/
def noteCheckT : String :=
  "Proved as printed: the library's checker confirms that this formula's derivative is the integrand (--details for the theorem)."
/-- The status line when only DispCheck ran (main's `proofLines` lists it). -/
def noteNumeric : String :=
  "Proved in Lean in the form shown by --details; the formula shown is that form rewritten, checked numerically at sample points."

/-- The sentence on how the proof writes sin x (under `--details`; ADR 0076 §1, the notElementary text). -/
def howProved : String := "The proof writes sin x as (e^{ix} − e^{−ix})/(2i) and works over ℚ(i) (ADR 0076)."

/-- Q3b's witness producer (untrusted): the builder's certificate for the difference in each order, the first that
`checkQ` accepts. Soundness does not depend on it (Q3b-S holds for every witness). -/
def wQ (d : Risch.Printed.DForm) (fD : Risch.Printed.DExpr) : Option Risch.Display.CheckQW :=
  let one (b : Bool) : Option Risch.Display.CheckQW :=
    match Risch.Analytic.QI.lowerQ ιI (Risch.Display.diffQ d fD b) with
    | some k => match buildK k with | .rep rc => some ⟨b, rc⟩ | _ => none
    | none => none
  [true, false].findSome? fun b => (one b).filter (Risch.Display.checkQ d fD ·)

/-! ## The proved form, as text (under `--details` only) -/

/-- A constant `a + b·i`. -/
def kText (z : KI) : String :=
  let p := z.toCPoly
  let (a, b) := (p.coeff 0, p.coeff 1)
  let bi := if b == 1 then "i" else if b == -1 then "(-i)" else s!"{ToDExpr.ratText b}*i"
  if b == 0 then ToDExpr.ratText a
  else if a == 0 then bi else s!"({ToDExpr.ratText a} + {bi})"

/-- An element of level `n` with the generators named `gs` (`exp(…)`, `log(…)`). -/
partial def lvlText (v : String) (gs : Array String) : (n : ℕ) → LvlK KI n → String
  | 0, f => frac (polyText (RealForm.num0 f) (kText) v) (polyText (RealForm.den0 f) kText v)
  | n + 1, f =>
    let g := gs.getD n "t"
    frac (polyText (RealForm.numS f) (lvlText v gs n) g) (polyText (RealForm.denS f) (lvlText v gs n) g)
where
  /-- `Σ cₖ·tᵏ`, zero terms dropped, `1·` and `^1` not written. -/
  polyText {L : Type} (cs : List L) (pc : L → String) (t : String) : String :=
    let ts := (cs.zipIdx).filterMap fun (c, k) =>
      let a := pc c
      if a == "0" then none
      else if k == 0 then some a
      else
        let p := if k == 1 then t else s!"{t}^{k}"
        some (if a == "1" then p else s!"{a}*{p}")
    if ts.isEmpty then "0" else " + ".intercalate ts
  /-- `n/d`, without `/1`; parenthesized when compound. -/
  frac (n d : String) : String :=
    let par := fun (t : String) => if t.contains ' ' then s!"({t})" else t
    if d == "1" then n else s!"{par n}/{par d}"

/-- The generators' names, bottom up. -/
def genNames (v : String) : (n : ℕ) → TowerK KI n → Array String
  | 0, .base => #[]
  | n + 1, .snoc T s =>
    let gs := genNames v n T
    match s with
    | .exp b => gs.push s!"exp({lvlText v gs n b})"
    | .log u _ => gs.push s!"log({lvlText v gs n u})"

/-- `v + Σ c·log u (+ root sums)` over ℚ(i). -/
def provedText (v : String) {n : ℕ} (T : TowerK KI n) {f : LvlK KI n} (c : TowerIntegralCertK T f) : String :=
  let gs := genNames v n T
  let logs := c.logs.map fun (a, u) => s!" + {kText a}*log({lvlText v gs n u})"
  let roots := if c.roots.isEmpty then "" else s!" + {c.roots.length} sum(s) over the roots of polynomials"
  lvlText v gs n c.v ++ String.join logs ++ roots

/-! ## The route -/

/-- A builder report, in plain words. -/
def reportText : ReportK KI → String
  | .undefined => "The integrand is undefined (it divides by an expression that is identically zero)."
  | .expConst .. => "The answer would need a new constant e^c (c a number), which this route does not take yet."
  | .logConst .. => "The answer would need a new constant log c (c a number), which this route does not take yet."
  | .expRoot .. => "The exponentials in the input would need a common root (for example e^(x/2) and e^(x/3)), " ++
      "which this version does not rewrite yet."
  | .logRoot .. => "The logarithms in the input would need a common root, which this version does not rewrite yet."

/-- `arctan` inside `sin`, `cos`, …: `sin(arctan x) = x/√(1 + x²)`, a square root. -/
def arctanInTrig : DExpr → Bool
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => hasArctan a || arctanInTrig a
  | .add a b | .mul a b => arctanInTrig a || arctanInTrig b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .arctan a => arctanInTrig a
  | _ => false
where
  hasArctan : DExpr → Bool
    | .arctan _ => true
    | .add a b | .mul a b => hasArctan a || hasArctan b
    | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => hasArctan a
    | _ => false

/-- No `x` in the expression (a number). -/
def noX : DExpr → Bool
  | .x => false
  | .add a b | .mul a b => noX a && noX b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a => noX a
  | _ => true

/-- `arctan` of a number other than `0` (`arctan 1 = π/4`): a new constant. -/
def arctanConst : DExpr → Bool
  | .arctan a => (noX a && val0 a != some 0) || arctanConst a
  | .add a b | .mul a b => arctanConst a || arctanConst b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => arctanConst a
  | _ => false

/-- The builder's report, worded; for `arctan` inputs the reason is named (ADR 0076 §13, the lead's texts). -/
def reportTextFor (e : DExpr) (r : ReportK KI) : String :=
  match r with
  | .expRoot .. =>
    if arctanInTrig e then
      "arctan inside sin or cos gives a square root here (cos(arctan x) = 1/√(1 + x²)), which this route does not take yet."
    else reportText r
  | .logConst .. =>
    if arctanConst e then
      "arctan of a number (arctan(1) = π/4) is a constant this route does not take yet, as for π."
    else reportText r
  | _ => reportText r

/-- The empty rebasing producer: inputs that need rebasing get the builder's typed `expRoot` report (every signed
statement holds for any producer). -/
def noRebase : ExprK KI → RebaseW KI := fun _ => ⟨[], []⟩

/-- **The route.** `none` when it does not apply (not a `DExpr`, outside `InQI`, or no trigonometric function):
the caller keeps its own outcome. -/
def route? (src : Src) (v : String) : Option Out := do
  let e ← ToDExpr.ofSrc v src
  if !InQI e || !hasTrig e then none
  let adm := AdmQ e
  match runQ PE ιI noRebase e with
  | .refused .notInFragment => none
  | .refused .buildFailed =>
    pure { verdict := "refused", plainReason := some "Internal error: the builder failed (it should not; ADR 0076 QI-T).",
           reason := some "runQ: buildFailed" }
  | .refused (.report r) =>
    pure { verdict := "refused", plainReason := some (reportTextFor e r), reason := some "runQ: the builder's report" }
  | .ran _ _ _ _ .notElementary =>
    if adm then
      pure { verdict := "notElementary", main := some rQINE, also := [rQINEg],
             notes := ["No elementary formula has this derivative: proved, not a failed search. This includes " ++
               "formulas with sin, cos, tan, their inverses and complex constants such as i."],
             holds := "On every interval containing a point where the integrand is defined.",
             detailNotes := [howProved] }
    else
      pure { verdict := "notElementary", main := some rQINEg,
             notes := ["Near each point where it is defined, no elementary function has this derivative: proved, " ++
               "not a failed search."],
             holds := "Near each point where the integrand is defined (no interval is claimed for this input).",
             detailNotes := [howProved] }
  | .ran _ _ _ _ .unknown | .ran _ _ _ _ (.invalidTower _) =>
    pure { verdict := "refused", plainReason := some "Internal error: the run gave no verdict (it should not; QI-T).",
           reason := some "runQ: unknown or invalidTower" }
  | .ran _ _ o _ (.integral c _) =>
    let proved := provedText v o.T c
    let (main, also, holds) :=
      -- the logarithms' clause only when the answer has logarithms (x·sin x has none)
      let hasLogs := !c.logs.isEmpty || !c.roots.isEmpty
      if adm then (rQIRE, [rQINV, rQII],
        if hasLogs then "On every open interval where the integrand is defined and the logarithms' arguments are nonzero."
        else "On every open interval where the integrand is defined.")
      else (rQII, [],
        "Near each point where the integrand is defined: an elementary antiderivative exists there. " ++
        "No interval is claimed for this input.")
    let base : Out := { verdict := "integral", main := some main, also := also, holds := holds,
                        provedForm := some proved, detailNotes := [howProved] }
    let disp : Option (String × String) :=
      match ofTower conjKI o.T c.v c.logs c.roots with
      | .error _ => none
      | .ok d =>
        let txt := ToDExpr.toText v d.main
        if Risch.Display.checkT d e then some (txt, "checkT")
        else if (wQ d e).isSome then some (txt, "checkQ")
        else if DispCheck.check txt src v then some (txt, "numeric")
        else none
    match disp with
    | some (txt, "checkT") | some (txt, "checkQ") =>
      pure { base with display := some txt, displayFrom := "rewrite", checkedBy := (disp.map (·.2)).getD "",
                       checked := true,
                       notes := [noteCheckT] }
    | some (txt, _) =>
      pure { base with display := some txt, displayFrom := "rewrite", checkedBy := "numeric", notes := [noteNumeric] }
    | none =>
      let pr := "This integral has an elementary antiderivative (proved in Lean), but this version " ++
        "cannot print it in real form yet. The proved form, over ℚ(i), is under --details."
      pure { base with verdict := "unsupported", reason := some "runQ: integral, not printed in real form",
                       plainReason := some pr }

end Risch.Tool.QIRoute
