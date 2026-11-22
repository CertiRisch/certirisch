import Risch
import Lean.Data.Json

/-!
# ADR 0036 M5: the specification path against `risch` on the exp/log corpus

`lake exe speccorpus FILE ID` reads the corpus `FILE` (`corpus/explog.json`), builds the tower and
the integrand of the entry `ID` as `expcorpus` does, and evaluates, each timed:
- `risch T f`;
- the specification path: `specA T f`, a computable copy of `specAnswer p11bLevel T f` (E5f; equal
  to it by `rfl`, `specA_eq`), i.e. `report` of `spec p11bImpl` under the library oracle;
- a **perturbed implementation** (the negative control, ADR 0036 §6 item 5): `spec`'s program with
  the top level's `int` implementation replaced, at an exp step, by `.ret .no` (a false `no`),
  flattened over the same composed levels below.

ADR 0039 M5 adds two opt-in evaluations (not in `all`): `k0`, the run over `K₀ = ℚ` with today's
parameters (`rischK₀ RunParamsK.ofQ checkQ`), its certificate checked by `checkTowerIntegralK` and
compared with `(risch T f).toK`, verdict and certificate (S10c); and `k0pert`, the same with every
log stage answering `no` (the negative control).

It prints one JSON line: the `runUW` route (`P10` log tower, `P11a`, `P11b`: the top step's
dispatch), each evaluation's outcome kind, whether its `integral` certificate passes
`checkTowerIntegral`, and the times in milliseconds. Not verified code, no time limit of its own:
the driver `scripts/run_speccorpus.py` applies limits (correctness mode, no lock).
-/

set_option compiler.extract_closed false

open Lean Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp

namespace SpecCorpus
def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : ℚ)
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some ((n : ℚ) / d)
  | _ => none

/-- Lift an element `k` levels up. -/
def liftK : (k : ℕ) → {i : ℕ} → Lvl i → Lvl (i + k)
  | 0, _, a => a
  | k + 1, _, a => Lvl.up (liftK k a)

/-- The generator `t_K` (of level `K ≥ 1`) at level `n ≥ K`. -/
def gen (n K : ℕ) (h1 : 1 ≤ K) (h2 : K ≤ n) : Lvl n :=
  have e : (K - 1 + 1) + (n - (K - 1 + 1)) = n := by omega
  cast (congrArg Lvl e) (liftK (n - (K - 1 + 1)) (Lvl.t (K - 1)))

partial def eval (n : ℕ) : Json → Except String (Lvl n)
  | .str s =>
    if s = "x" then pure (Lvl.x n)
    else if s.startsWith "t" then
      match (s.drop 1).toNat? with
      | some K =>
        if h : 1 ≤ K ∧ K ≤ n then pure (gen n K h.1 h.2)
        else throw s!"generator {s} not available at level {n}"
      | none => throw s!"bad generator {s}"
    else match parseRat s with
      | some q => pure (q : Lvl n)
      | none => throw s!"bad atom {s}"
  | .arr xs =>
    match xs.toList with
    | .str "+" :: as => do
      let vs ← as.mapM (eval n)
      pure (vs.foldl (· + ·) 0)
    | .str "*" :: as => do
      let vs ← as.mapM (eval n)
      pure (vs.foldl (· * ·) 1)
    | [.str "-", a, b] => do pure ((← eval n a) - (← eval n b))
    | [.str "neg", a] => do pure (-(← eval n a))
    | [.str "/", a, b] => do
      let d ← eval n b
      if d = 0 then throw "division by zero" else pure ((← eval n a) / d)
    | [.str "^", a, k] => do
      let b ← eval n a
      match k with
      | .str ks =>
        match ks.toInt? with
        | some e => if e < 0 ∧ b = 0 then throw "0 to a negative power" else pure (b ^ e)
        | none => throw s!"bad exponent {ks}"
      | _ => throw "bad exponent"
    | _ => throw s!"bad expression {xs}"
  | j => throw s!"bad expression {j}"

def build (steps : List Json) : Except String ((n : ℕ) × Tower n) :=
  steps.foldlM (init := (⟨0, Tower.base⟩ : (n : ℕ) × Tower n)) fun ⟨n, T⟩ st => do
    match st with
    | .arr #[.str "exp", e] => do
      let b ← eval n e
      pure ⟨n + 1, T.snoc (.exp b)⟩
    | .arr #[.str "log", e] => do
      let u ← eval n e
      if hu : u = 0 then throw "log 0" else pure ⟨n + 1, T.snoc (.log u hu)⟩
    | _ => throw s!"bad step {st}"

/-! ## The three evaluations -/

/-- **E5f's computable copy** of `specAnswer p11bLevel`. -/
def specA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (spec p11bImpl.{0} T f)

theorem specA_eq {n : ℕ} (T : Tower n) (f : Lvl n) :
    specA T f = specAnswer p11bLevel.{0}.toLevelImpl T f := rfl

/-- `spec`'s program over a given implementation of the top level. -/
def specWith {n : ℕ} (T : Tower n) (impl : Impl (CompBelow.{0} T) (levelClass.{0} T)) (f : Lvl n) :
    Prog (Comp.{0} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  match checkTower T with
  | .relation w => .ret (.invalid w)
  | _ => flatten impl (.ask (LQ.int f) fun o => match o with
      | some (some c) => .ret (.pos c)
      | some none => .ret .neg
      | none => .ret .neg)

theorem specWith_eq {n : ℕ} (T : Tower n) (f : Lvl n) :
    specWith T (implComp p11bImpl.{0} T) f = spec p11bImpl.{0} T f := rfl

/-- The perturbed implementation: at an exp step, the top level's `int` says `no` (falsely when
`f` has an elementary integral); every other question as `p11bImpl`'s. -/
def pertImpl : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{0} T) (levelClass.{0} T)
  | _, .snoc T' (.exp b) => fun q => match q with
    | .int _ => .ret .no
    | q => implComp p11bImpl.{0} (T'.snoc (.exp b)) q
  | _, T => implComp p11bImpl.{0} T

def pertA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (specWith T (pertImpl T) f)

def ak {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower" | .refused _ => "refused"

def aCert {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → Json
  | .integral c => Json.bool (checkTowerIntegral T f c)
  | _ => Json.null

def rk {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def rCert {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Json
  | .integral c _ => Json.bool (checkTowerIntegral T f c)
  | _ => Json.null

/-- The `runUW` route of the top step. -/
def route {n : ℕ} (T : Tower n) : String :=
  if T.isLogB then "P10" else if T.isLogBelowExpB then "P11a" else "P11b"

/-! ## ADR 0039 M5: the `ℚ` instance of the run over `K₀` (`k0`, `k0pert`; opt-in, not in `all`) -/

/-- The perturbed `ℚ` instance (the negative control): every log stage answers `no`. -/
def pertK0 : Risch.S2.RunParamsK ℚ := { Risch.S2.RunParamsK.ofQ with stage := fun _ _ _ => .no }

def kk {n : ℕ} {T : Tower n} {f : Lvl n} : Risch.S2.RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kCert {n : ℕ} {T : Tower n} {f : Lvl n} : Risch.S2.RischResultK T f → Json
  | .integral c _ => Json.bool (Risch.S2.checkTowerIntegralK T f c)
  | _ => Json.null

def rsEq {n : ℕ} (a b : Risch.S2.RootSumC ℚ (Lvl n)) : Bool :=
  decide (a.R = b.R) && decide (a.S = b.S) && decide (a.u = b.u) && decide (a.v = b.v) &&
    decide (a.A = b.A) && decide (a.B = b.B) && decide (a.Q = b.Q) && decide (a.e = b.e) &&
    decide (a.g = b.g) && decide (a.H = b.H)

/-- Verdict **and certificate** equality of two answers over `K₀ = ℚ` (S10c, checked here). -/
def sameK {n : ℕ} {T : Tower n} {f : Lvl n} : Risch.S2.RischResultK T f →
    Risch.S2.RischResultK T f → Bool
  | .integral a _, .integral b _ =>
    decide (a.v = b.v) && decide (a.logs = b.logs) && a.roots.length == b.roots.length &&
      (a.roots.zip b.roots).all fun p => rsEq p.1 p.2
  | .notElementary, .notElementary => true
  | .unknown, .unknown => true
  | .invalidTower _, .invalidTower _ => true
  | _, _ => false

/-- Profiling only (trigger 5): the top log level's stage, and `checkOkK` on its `ok`. -/
def topStage : {n : ℕ} → (T : Tower n) → Lvl n → Option (Unit → Bool) × Option (Unit → Bool)
  | _, .snoc T (.log u _), f =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    let st : Unit → Bool := fun _ =>
      match (logStage (T.D u / u) f) with | .no => true | _ => false
    let ck : Option (Unit → Bool) :=
      match (logStage (T.D u / u) f).toC with
      | .ok v₀ logs roots => some fun _ =>
          (Risch.S2.checkOkK (Risch.LvlK.cst _) (T.D u / u) f v₀ logs roots).isNone
      | _ => none
    (some st, ck)
  | _, _, _ => (none, none)

/-- Run `f ()` and time it (milliseconds, as a float). -/
def timeIt {α : Type} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1.0e6)

def run (id : String) {n : ℕ} (T : Tower n) (f : Lvl n) (which : String) : IO Json := do
  let mut fields : List (String × Json) := [("id", Json.str id), ("route", Json.str (route T)), ("n", toJson n)]
  if which == "all" || which == "risch" then
    let ((k, c), t) ← timeIt fun _ => let r := risch T f; (rk r, rCert r)
    fields := fields ++ [("risch", Json.str k), ("risch_cert", c), ("risch_ms", toJson t)]
  if which == "all" || which == "spec" then
    let ((k, c), t) ← timeIt fun _ => let a := specA T f; (ak a, aCert a)
    fields := fields ++ [("spec", Json.str k), ("spec_cert", c), ("spec_ms", toJson t)]
  if which == "all" || which == "pert" then
    let ((k, c), t) ← timeIt fun _ => let a := pertA T f; (ak a, aCert a)
    fields := fields ++ [("pert", Json.str k), ("pert_cert", c), ("pert_ms", toJson t)]
  if which == "k0" then
    let ((k, c), t) ← timeIt fun _ =>
      let r := Risch.S2.rischK₀ Risch.S2.RunParamsK.ofQ Risch.S2.checkQ T f; (kk r, kCert r)
    let same := sameK (risch T f).toK (Risch.S2.rischK₀ Risch.S2.RunParamsK.ofQ Risch.S2.checkQ T f)
    fields := fields ++ [("k0", Json.str k), ("k0_cert", c), ("k0_ms", toJson t),
      ("k0_same", Json.bool same)]
  if which == "k0pert" then
    let ((k, c), t) ← timeIt fun _ =>
      let r := Risch.S2.rischK₀ pertK0 Risch.S2.checkQ T f; (kk r, kCert r)
    fields := fields ++ [("k0pert", Json.str k), ("k0pert_cert", c), ("k0pert_ms", toJson t)]
  if which == "k0prof" then
    -- profiling only (ADR 0039 M5, trigger 5): each component timed separately, median of 5 (the
    -- whole answers `risch`, `rischK₀` are not timed here: the compiler shares them with `rr`, `kr`)
    let med (g : Unit → IO Float) : IO Float := do
      let mut xs : Array Float := #[]
      for _ in [0:5] do xs := xs.push (← g ())
      return (xs.qsort (· < ·))[2]!
    let tm {α : Type} (h : Unit → α) (force : α → Bool) : Unit → IO Float := fun _ => do
      let (_, t) ← timeIt fun _ => force (h ())
      pure t
    let rr := risch T f
    let kr := Risch.S2.rischK₀ Risch.S2.RunParamsK.ofQ Risch.S2.checkQ T f
    let comps : List (String × (Unit → IO Float)) := [
      ("checkTower", tm (fun _ => checkTower T) fun c => match c with | .regular => true | _ => false),
      ("checkQ", tm (fun _ => Risch.S2.checkQ T) fun c => match c with | .regular => true | _ => false),
      ("runUW", tm (fun _ => Risch.P11b.runUW Risch.B1.combFam T f) fun r => match r with | .no => true | _ => false),
      ("runX", tm (fun _ => runX T f) fun r => match r with | .no => true | _ => false),
      ("runX_toC", tm (fun _ => (runX T f).toC) fun r => match r with | .no => true | _ => false),
      ("runXK", tm (fun _ => Risch.S2.runXK Risch.S2.RunParamsK.ofQ T f) fun r => match r with | .no => true | _ => false),
      ("rCert", tm (fun _ => rCert rr) fun j => j == Json.null),
      ("kCert", tm (fun _ => kCert kr) fun j => j == Json.null)]
    let (st, ck) := topStage T f
    let comps := comps ++ (match st with | some g => [("topStage", tm g (fun b => b))] | none => []) ++
      (match ck with | some g => [("topCheckOkK", tm g (fun b => b))] | none => [])
    for (nm, g) in comps do
      fields := fields ++ [(nm ++ "_ms", toJson (← med g))]
  return Json.mkObj fields

end SpecCorpus

/-! ## `trig26`: `routeTrig3` on the 26 nested-radical trig entries (the lead, 2026-11-20)

`lake exe speccorpus FILE ID trig26` reads the entry `ID` of `corpus/trig26_entries.json`
(`scripts/run_trig26.py`): the integrand `eK` as an `ExprK ℚ(i)` tree (ADR 0018's spelling,
`scripts/trig_frontend.py`), and runs `routeTrig3` with producers that offer nothing (the integrands
have no radical). It prints one JSON line: whether `toTrig` gave a problem, the routed answer's
kind (for `base`'s direct run, `risch`'s answer and its level), the verdict and the time. A tree
that does not parse stops the run with a nonzero exit (fail closed); it is never read as `0`.
Not verified code; the driver applies limits (correctness mode, no lock). -/

namespace Trig26
open Risch.Trig Risch.M2I Risch.Route Risch.Build

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

/-- A tree: `"x"`, `["cst", re, im]`, `["add"|"mul", a, b]`, `["neg"|"inv"|"exp"|"log", a]`,
`["zpow", a, k]`. -/
partial def parseK (j : Json) : Except String (ExprK QI) := do
  match j with
  | .str "x" => pure .x
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let arg (i : ℕ) : Except String Json := match a[i]? with
      | some v => pure v
      | none => throw s!"{op}: missing argument {i}"
    let str (i : ℕ) : Except String String := do
      match ← arg i with
      | .str s => pure s
      | _ => throw s!"{op}: argument {i} is not a string"
    match op, a.size with
    | "cst", 3 =>
      let some re := SpecCorpus.parseRat (← str 1) | throw "cst: bad rational"
      let some im := SpecCorpus.parseRat (← str 2) | throw "cst: bad rational"
      pure (.cst ((re : QI) + (im : QI) * ι))
    | "add", 3 => pure (.add (← parseK (← arg 1)) (← parseK (← arg 2)))
    | "mul", 3 => pure (.mul (← parseK (← arg 1)) (← parseK (← arg 2)))
    | "neg", 2 => pure (.neg (← parseK (← arg 1)))
    | "inv", 2 => pure (.inv (← parseK (← arg 1)))
    | "exp", 2 => pure (.exp (← parseK (← arg 1)))
    | "log", 2 => pure (.log (← parseK (← arg 1)))
    | "zpow", 3 =>
      let some k := (← str 2).toInt? | throw "zpow: bad exponent"
      pure (.zpow (← parseK (← arg 1)) k)
    | _, _ => throw s!"bad node {op}/{a.size}"
  | _ => throw "bad tree"

def rischKind {n : ℕ} {T : Risch.Tower n} {f : Risch.Lvl n} : Risch.RischResult T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

/-- The routed answer's kind: for `base`'s direct run, `risch`'s answer and the tower's level. -/
def kind3 {e : Risch.Build.Expr} : Routed3 e → String
  | .base (.base (.direct (.ran _ o _ r))) => s!"direct ran: risch {rischKind r} (n = {o.n})"
  | .base (.base (.direct (.report ..))) => "direct report"
  | .base (.base (.direct (.failed m))) => s!"direct failed: {m}"
  | .base (.base _) => "routed (Routed)"
  | .base _ => "routed (Routed2)"
  | _ => "routed (Routed3)"

def run (id : String) (j : Json) : IO Json := do
  let eK ← match parseK j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let pr : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
  let pr2 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
  let t0 ← IO.monoMsNow
  let r := routeTrig3 pr pr2 eK
  let (toTrig?, kind) := match r with
    | .noRoute => (false, "noRoute")
    | .routed _ _ r₃ => (true, kind3 r₃)
  let v := r.verdict
  let ms := (← IO.monoMsNow) - t0
  pure <| Json.mkObj [("id", id), ("toTrig", toTrig?), ("kind", kind),
    ("verdict", match v with | some true => "integral" | some false => "notElementary" | none => "none"),
    ("ms", ms)]

end Trig26

/-! ## `param` and `paramprof`: ADR 0044's front end on the log-only parametric entries

`lake exe speccorpus FILE ID param` reads the entry `ID` of `corpus/param_entries.json`
(`scripts/run_paramcorpus.py`): the integrand `e` as an `ExprK (QT k)` tree (`["par", i]` is
`cvar k i`) and `k`, and runs `integrateP buildS e` (ADR 0044 P-D6 with the producer P-D8). It prints
one JSON line: the answer (with the tower's level `n`) and the time. `paramprof` prints the time after
the producer, the checker and `rischK₀`. A tree that does not parse stops the run with a nonzero exit
(fail closed). Not verified code; the driver applies limits (correctness mode, no lock). -/

namespace ParamRun
open Risch.M2I Risch.PF Risch.S2

partial def parseP (k : ℕ) (j : Json) : Except String (ExprK (QT k)) := do
  match j with
  | .str "x" => pure .x
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let arg (i : ℕ) : Except String Json := match a[i]? with
      | some v => pure v
      | none => throw s!"{op}: missing argument {i}"
    let str (i : ℕ) : Except String String := do
      match ← arg i with
      | .str s => pure s
      | _ => throw s!"{op}: argument {i} is not a string"
    match op, a.size with
    | "cst", 2 =>
      let some r := SpecCorpus.parseRat (← str 1) | throw "cst: bad rational"
      pure (.cst (r : QT k))
    | "par", 2 =>
      let i ← match ← arg 1 with
        | .num n => pure n.mantissa.toNat
        | _ => throw "par: bad index"
      if h : i < k + 1 then pure (.cst (cvar k ⟨i, h⟩)) else throw "par: index out of range"
    | "add", 3 => pure (.add (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "mul", 3 => pure (.mul (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "neg", 2 => pure (.neg (← parseP k (← arg 1)))
    | "inv", 2 => pure (.inv (← parseP k (← arg 1)))
    | "exp", 2 => pure (.exp (← parseP k (← arg 1)))
    | "log", 2 => pure (.log (← parseP k (← arg 1)))
    | "zpow", 3 =>
      let some n := (← str 2).toInt? | throw "zpow: bad exponent"
      pure (.zpow (← parseP k (← arg 1)) n)
    | _, _ => throw s!"bad node {op}/{a.size}"
  | _ => throw "bad tree"

def kindP {k : ℕ} {e : ExprK (QT k)} : ParamResult e → String
  | .ran _ o _ _ r =>
    match r with
    | .integral .. => s!"integral (n = {o.n})"
    | .notElementary => s!"notElementary (n = {o.n})"
    | .unknown => s!"unknown (n = {o.n})"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

def run (id : String) (k : ℕ) (j : Json) : IO Json := do
  let e ← match parseP k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let t0 ← IO.monoMsNow
  let s := kindP (integrateP buildS e)
  IO.println s!"progress {s}"
  let ms := (← IO.monoMsNow) - t0
  pure <| Json.mkObj [("id", id), ("k", k), ("answer", s), ("ms", ms)]

def prof (id : String) (k : ℕ) (j : Json) : IO Unit := do
  let e ← match parseP k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  let some c := buildS e | IO.println "buildS: none"; return
  IO.println s!"buildS {(← IO.monoMsNow) - t0} ms, {c.visit.length} visits"; out.flush
  let t1 ← IO.monoMsNow
  match repOfS e c with
  | .error m => IO.println s!"repOfS error {m}"
  | .ok o =>
    IO.println s!"repOfS {(← IO.monoMsNow) - t1} ms, n = {o.n}"; out.flush
    let t2 ← IO.monoMsNow
    let r := rischK₀ PD checkTowerS o.T o.top
    let s := match r with | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown" | .invalidTower _ => "invalidTower"
    IO.println s!"rischK0 {s} {(← IO.monoMsNow) - t2} ms"; out.flush

end ParamRun

/-! ## `paramff`: ADR 0044's front end over ADR 0047's flat field `FQ k`

The same entries and trees as `param`, read over `FQ k` (the parameter `i` is `FQ.fvar k i`); one
JSON line, as `param`'s. The answer's meaning is ADR 0044's P-S5 at `K := FQ k` (generic in `K`). -/

namespace ParamRunFF
open Risch.M2I Risch.PF Risch.S2 Risch.FF

partial def parseP (k : ℕ) (j : Json) : Except String (ExprK (FQ k)) := do
  match j with
  | .str "x" => pure .x
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let arg (i : ℕ) : Except String Json := match a[i]? with
      | some v => pure v
      | none => throw s!"{op}: missing argument {i}"
    let str (i : ℕ) : Except String String := do
      match ← arg i with
      | .str s => pure s
      | _ => throw s!"{op}: argument {i} is not a string"
    match op, a.size with
    | "cst", 2 =>
      let some r := SpecCorpus.parseRat (← str 1) | throw "cst: bad rational"
      pure (.cst (r : FQ k))
    | "par", 2 =>
      let i ← match ← arg 1 with
        | .num n => pure n.mantissa.toNat
        | _ => throw "par: bad index"
      if h : i < k + 1 then pure (.cst (FQ.fvar k ⟨i, h⟩)) else throw "par: index out of range"
    | "add", 3 => pure (.add (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "mul", 3 => pure (.mul (← parseP k (← arg 1)) (← parseP k (← arg 2)))
    | "neg", 2 => pure (.neg (← parseP k (← arg 1)))
    | "inv", 2 => pure (.inv (← parseP k (← arg 1)))
    | "exp", 2 => pure (.exp (← parseP k (← arg 1)))
    | "log", 2 => pure (.log (← parseP k (← arg 1)))
    | "zpow", 3 =>
      let some n := (← str 2).toInt? | throw "zpow: bad exponent"
      pure (.zpow (← parseP k (← arg 1)) n)
    | _, _ => throw s!"bad node {op}/{a.size}"
  | _ => throw "bad tree"

def kindP {k : ℕ} {e : ExprK (FQ k)} : ParamResult e → String
  | .ran _ o _ _ r =>
    match r with
    | .integral .. => s!"integral (n = {o.n})"
    | .notElementary => s!"notElementary (n = {o.n})"
    | .unknown => s!"unknown (n = {o.n})"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

def run (id : String) (k : ℕ) (j : Json) : IO Json := do
  let e ← match parseP k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let t0 ← IO.monoMsNow
  let s := kindP (integrateP buildS e)
  IO.println s!"progress {s}"
  let ms := (← IO.monoMsNow) - t0
  pure <| Json.mkObj [("id", id), ("k", k), ("answer", s), ("ms", ms)]

def prof (id : String) (k : ℕ) (j : Json) : IO Unit := do
  let e ← match parseP k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  let some c := buildS e | IO.println "buildS: none"; return
  IO.println s!"buildS {(← IO.monoMsNow) - t0} ms, {c.visit.length} visits"; out.flush
  let t1 ← IO.monoMsNow
  match repOfS e c with
  | .error m => IO.println s!"repOfS error {m}"
  | .ok o =>
    IO.println s!"repOfS {(← IO.monoMsNow) - t1} ms, n = {o.n}"; out.flush
    let t2 ← IO.monoMsNow
    let r := rischK₀ PD checkTowerS o.T o.top
    let s := match r with | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown" | .invalidTower _ => "invalidTower"
    IO.println s!"rischK0 {s} {(← IO.monoMsNow) - t2} ms"; out.flush

end ParamRunFF


/-! ## `tanp`: ADR 0053's tan-pullback stage over `FQ k` (draft; branch `adr53-tanpull`)

Trees as `paramff`'s, with `sin`/`cos` nodes and no `exp`/`log`. -/

namespace TanRun
open Risch.TanP Risch.S2 Risch.FF

partial def parseT (k : ℕ) (j : Json) : Except String (ExprT (FQ k)) := do
  match j with
  | .str "x" => pure .x
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let arg (i : ℕ) : Except String Json := match a[i]? with
      | some v => pure v
      | none => throw s!"{op}: missing argument {i}"
    let str (i : ℕ) : Except String String := do
      match ← arg i with
      | .str s => pure s
      | _ => throw s!"{op}: argument {i} is not a string"
    match op, a.size with
    | "cst", 2 =>
      let some r := SpecCorpus.parseRat (← str 1) | throw "cst: bad rational"
      pure (.cst (r : FQ k))
    | "par", 2 =>
      let i ← match ← arg 1 with
        | .num n => pure n.mantissa.toNat
        | _ => throw "par: bad index"
      if h : i < k + 1 then pure (.cst (FQ.fvar k ⟨i, h⟩)) else throw "par: index out of range"
    | "add", 3 => pure (.add (← parseT k (← arg 1)) (← parseT k (← arg 2)))
    | "mul", 3 => pure (.mul (← parseT k (← arg 1)) (← parseT k (← arg 2)))
    | "neg", 2 => pure (.neg (← parseT k (← arg 1)))
    | "inv", 2 => pure (.inv (← parseT k (← arg 1)))
    | "sin", 2 => pure (.sin (← parseT k (← arg 1)))
    | "cos", 2 => pure (.cos (← parseT k (← arg 1)))
    | "zpow", 3 =>
      let some n := (← str 2).toInt? | throw "zpow: bad exponent"
      pure (.zpow (← parseT k (← arg 1)) n)
    | _, _ => throw s!"bad node {op}/{a.size}"
  | _ => throw "bad tree"

def kindT {k : ℕ} {e : ExprT (FQ k)} : TanResult e → String
  | .ran p _ r =>
    match r with
    | .integral .. => s!"integral (q = {p.q})"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused .outOfClass => "refused: outOfClass"
  | .refused .undefined => "refused: undefined"

def run (id : String) (k : ℕ) (j : Json) : IO Json := do
  let e ← match parseT k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let t0 ← IO.monoMsNow
  let s := kindT (tanRun e)
  IO.println s!"progress {s}"
  let ms := (← IO.monoMsNow) - t0
  pure <| Json.mkObj [("id", id), ("k", k), ("answer", s), ("ms", ms)]

/-- Profile (scratch): `toTan` alone, forcing `g` (compared with `0`). -/
def runG (id : String) (k : ℕ) (j : Json) : IO Json := do
  let e ← match parseT k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  let t0 ← IO.monoMsNow
  let s := match toTan e with
    | .error .outOfClass => "outOfClass" | .error .undefined => "undefined"
    | .ok p => if p.g == 0 then "g = 0" else "g computed"
  IO.println s!"progress {s}"
  let ms := (← IO.monoMsNow) - t0
  pure <| Json.mkObj [("id", id), ("k", k), ("answer", s), ("ms", ms)]

/-- Scratch: the class check alone (`inTanClass?`, TP-S9). -/
def runC (id : String) (k : ℕ) (j : Json) : IO Json := do
  let e ← match parseT k j with
    | .ok e => pure e
    | .error m => throw (IO.userError s!"{id}: {m}")
  pure <| Json.mkObj [("id", id), ("k", k), ("answer", s!"inTanClass? {inTanClass? e}")]

end TanRun

open SpecCorpus in
/-- `speccorpus FILE ID [all|risch|spec|pert|k0|k0pert|k0prof|trig26|param|paramprof|paramff]` (default `all`; `k0`, `k0pert`,
`k0prof` are ADR 0039 M5's, opt-in; `k0prof` times components for trigger 5's profile; `trig26`
runs `routeTrig3` on an entry of `corpus/trig26_entries.json`, `Trig26` above; `param`,
`paramprof` run ADR 0044's `integrateP` on an entry of `corpus/param_entries.json`, `ParamRun` above). -/
def main (args : List String) : IO UInt32 := do
  let (file, id, which) ← match args with
    | [file, id] => pure (file, id, "all")
    | [file, id, w] => pure (file, id, w)
    | _ => IO.eprintln "usage: speccorpus FILE ID [all|risch|spec|pert|k0|k0pert|k0prof|trig26|param|paramprof|paramff]"; return 2
  let txt ← IO.FS.readFile file
  match Json.parse txt with
  | .error e => IO.eprintln s!"cannot parse {file}: {e}"; return 2
  | .ok js =>
    let entries ← match js.getArr? with
      | .ok a => pure a
      | .error e => IO.eprintln e; return 2
    let some e := entries.find? fun e => (e.getObjValAs? String "id").toOption == some id
      | IO.eprintln s!"no entry {id}"; return 2
    if which == "paramprof" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      ParamRun.prof id k ej
      return 0
    if which == "tanp" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      IO.println (← TanRun.run id k ej).compress
      return 0
    if which == "tanpc" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      IO.println (← TanRun.runC id k ej).compress
      return 0
    if which == "tanpg" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      IO.println (← TanRun.runG id k ej).compress
      return 0
    if which == "paramff" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      IO.println (← ParamRunFF.run id k ej).compress
      return 0
    if which == "param" then
      let some ej := (e.getObjVal? "e").toOption | IO.eprintln "no e"; return 2
      let some k := (e.getObjValAs? Nat "k").toOption | IO.eprintln "no k"; return 2
      IO.println (← ParamRun.run id k ej).compress
      return 0
    if which == "trig26" then
      let some ej := (e.getObjVal? "eK").toOption | IO.eprintln "no eK"; return 2
      IO.println (← Trig26.run id ej).compress
      return 0
    let steps := ((e.getObjVal? "tower").toOption.bind fun t => t.getArr?.toOption).getD #[]
    let some fj := (e.getObjVal? "f").toOption
      | IO.eprintln "no integrand"; return 2
    match build steps.toList with
    | .error m => IO.eprintln s!"tower: {m}"; return 2
    | .ok ⟨n, T⟩ =>
      match eval n fj with
      | .error m => IO.eprintln s!"integrand: {m}"; return 2
      | .ok f =>
        IO.println (← run id T f which).compress
        return 0
