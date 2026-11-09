import Risch
import Lean.Data.Json

/-!
# The exp/log corpus runner (Phase 3 exit)

`lake exe expcorpus FILE ID` reads the corpus `FILE` (`corpus/explog.json`), builds the tower and
the integrand of the entry `ID`, runs `risch`, and prints one JSON line:
`{"id", "outcome", "v", "logs", "roots", "questions"}`. `outcome` is `integral`,
`notElementary`, `unknown` (with its cited questions: level `j`, site, bound and `α`),
`internalError`, `notYetImplemented` or `invalidTower`.

Expressions are JSON trees: a string is a rational (`"3"`, `"-1/2"`), `"x"`, or a generator
`"t1"`, `"t2"`, … (`tᵢ` is the generator of level `i`); an array is `["+", a, b, …]`,
`["*", a, b, …]`, `["-", a, b]`, `["neg", a]`, `["/", a, b]` or `["^", a, k]` with an integer `k`.
A tower is a list of steps `["exp", e]` or `["log", e]`, each `e` at the level below.

`lake exe expcorpus adr8 FILE ID` (ADR 0008's cost runs, T2 and T2b) reads an entry with an
expression `"expr"` (`notes/research/adr8-exprs.py` emits them): a string is a rational or `"x"`;
an array is `["+", a, b, …]`, `["*", a, b, …]`, `["neg", a]`, `["inv", a]`, `["^", a, k]`,
`["exp", a]` or `["log", a]`. It runs ADR 0008's builder (`build`), then the checker on its
output (`repOf` or `checkReport`), then `checkTower` on the checked tower, and prints one JSON line
with the outcome and the three times in milliseconds.

This executable is **not** verified code and has no time limit of its own; the driver
`scripts/run_expcorpus.py` applies limits. An `integral` answer carries the proof that its
certificate passes `checkTowerIntegral` (the `integral` constructor), so it is checked.
-/

set_option compiler.extract_closed false

open Lean Risch Risch.Run Risch.Exp

namespace ExpCorpus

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

/-! ## Printing -/

def showPoly {K : Type} [Field K] [DecidableEq K] (sc : K → String) (var : String)
    (p : Poly K) : String :=
  let terms := (List.range (p.natDegree + 1)).reverse.filterMap fun i =>
    let c := p.coeff i
    if c = 0 then none
    else some (if i = 0 then s!"({sc c})" else if i = 1 then s!"({sc c})*{var}"
      else s!"({sc c})*{var}^{i}")
  if terms.isEmpty then "0" else " + ".intercalate terms

def showFrac {K : Type} [Field K] [DecidableEq K] (sc : K → String) (var : String)
    (f : Frac K) : String :=
  if f.1.den = 1 then showPoly sc var f.1.num
  else s!"({showPoly sc var f.1.num})/({showPoly sc var f.1.den})"

def showLvl : (n : ℕ) → Lvl n → String
  | 0, a => showFrac (fun q : ℚ => toString q) "x" (ofL0 a)
  | n + 1, a => showFrac (showLvl n) s!"t{n + 1}" (ofL a)

def showSite : Site → String
  | .specialDenom => "specialDenom"
  | .degreeBound => "degreeBound"
  | .cancel => "cancel"
  | .pSpecialDenom => "pSpecialDenom"
  | .pDegreeBound => "pDegreeBound"
  | .logDeriv => "logDeriv"

def resultJson {n : ℕ} {T : Tower n} {f : Lvl n} (id : String) : RischResult T f → Json
  | .integral c _ => Json.mkObj [("id", id), ("outcome", "integral"), ("v", showLvl n c.v),
      ("logs", Json.arr (c.logs.map fun cu => Json.arr #[toString cu.1, showLvl n cu.2]).toArray),
      ("roots", (c.roots.length : Nat))]
  | .notElementary => Json.mkObj [("id", id), ("outcome", "notElementary")]
  | .invalidTower _ => Json.mkObj [("id", id), ("outcome", "invalidTower")]
  | .unknown .internalError => Json.mkObj [("id", id), ("outcome", "internalError")]
  | .unknown .notYetImplemented => Json.mkObj [("id", id), ("outcome", "notYetImplemented")]
  | .unknown (.parametricLogDeriv qs _) => Json.mkObj [("id", id), ("outcome", "unknown"),
      ("questions", Json.arr (qs.map fun q => Json.mkObj [("j", (q.j : Nat)),
        ("site", showSite q.site), ("bound", toString q.bound),
        ("alpha", showLvl q.j q.α)]).toArray)]

/-! ## ADR 0008's cost runs -/

/-- An expression from its JSON tree. -/
partial def parseExpr (j : Json) : Except String Risch.Build.Expr := do
  match j with
  | .str "x" => pure .x
  | .str s => match parseRat s with
    | some q => pure (.rat q)
    | none => throw s!"bad atom {s}"
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let args := a.toList.drop 1
    match op, args with
    | "+", x :: xs => do
        let x ← parseExpr x
        xs.foldlM (fun acc y => do pure (.add acc (← parseExpr y))) x
    | "*", x :: xs => do
        let x ← parseExpr x
        xs.foldlM (fun acc y => do pure (.mul acc (← parseExpr y))) x
    | "neg", [x] => do pure (.neg (← parseExpr x))
    | "inv", [x] => do pure (.inv (← parseExpr x))
    | "^", [x, .num k] => do
        let some k := k.toString.toInt? | throw "bad exponent"
        pure (.zpow (← parseExpr x) k)
    | "exp", [x] => do pure (.exp (← parseExpr x))
    | "log", [x] => do pure (.log (← parseExpr x))
    | _, _ => throw s!"bad node {op}"
  | _ => throw "bad expression"

/-- Run `f ()` and time it (nanoseconds). -/
def timeIt {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def kindStr : Risch.Build.ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def towerMs {n : ℕ} (T : Tower n) : IO Nat := do
  let (c, t) ← timeIt fun _ => checkTower T
  let _ := match c with | .regular => 0 | _ => 1
  return t / 1000000

/-- Build, check and time one expression. -/
def runAdr8 (id : String) (e : Risch.Build.Expr) : IO Json := do
  let (b, tb) ← timeIt fun _ => Risch.Build.build e
  let ms (t : Nat) : Json := (t / 1000000 : Nat)
  match b with
  | .failed m => return Json.mkObj [("id", id), ("outcome", "failed"), ("msg", m),
      ("build_ms", ms tb)]
  | .rep c =>
    let (r, tc) ← timeIt fun _ => Risch.Build.repOf e c
    match r with
    | .ok o =>
      let tt ← towerMs o.T
      return Json.mkObj [("id", id), ("outcome", "ok"), ("n", (o.n : Nat)), ("build_ms", ms tb),
        ("check_ms", ms tc), ("tower_ms", (tt : Nat))]
    | .error m => return Json.mkObj [("id", id), ("outcome", "rejected"), ("msg", m),
        ("build_ms", ms tb), ("check_ms", ms tc)]
  | .report w =>
    let (r, tc) ← timeIt fun _ => Risch.Build.checkReport e w
    match r with
    | .ok o =>
      let tt ← towerMs o.T
      return Json.mkObj [("id", id), ("outcome", "report"), ("kind", kindStr o.kind),
        ("pos", (o.pos : Nat)), ("n", (o.n : Nat)), ("build_ms", ms tb), ("check_ms", ms tc),
        ("tower_ms", (tt : Nat))]
    | .error m => return Json.mkObj [("id", id), ("outcome", "rejected"), ("msg", m),
        ("build_ms", ms tb), ("check_ms", ms tc)]

end ExpCorpus

open ExpCorpus in
def main (args : List String) : IO UInt32 := do
  match args with
  | [file, id] =>
    let txt ← IO.FS.readFile file
    match Json.parse txt with
    | .error e => IO.eprintln s!"cannot parse {file}: {e}"; return 2
    | .ok js =>
      let entries ← match js.getArr? with
        | .ok a => pure a
        | .error e => IO.eprintln e; return 2
      let some e := entries.find? fun e => (e.getObjValAs? String "id").toOption == some id
        | IO.eprintln s!"no entry {id}"; return 2
      let steps := ((e.getObjVal? "tower").toOption.bind fun t => t.getArr?.toOption).getD #[]
      let some fj := (e.getObjVal? "f").toOption
        | IO.eprintln "no integrand"; return 2
      match build steps.toList with
      | .error m => IO.eprintln s!"tower: {m}"; return 2
      | .ok ⟨n, T⟩ =>
        match eval n fj with
        | .error m => IO.eprintln s!"integrand: {m}"; return 2
        | .ok f =>
          IO.println (resultJson id (risch T f)).compress
          return 0
  | ["adr8", file, id] =>
    let txt ← IO.FS.readFile file
    match Json.parse txt with
    | .error e => IO.eprintln s!"cannot parse {file}: {e}"; return 2
    | .ok js =>
      let entries ← match js.getArr? with
        | .ok a => pure a
        | .error e => IO.eprintln e; return 2
      let some en := entries.find? fun e => (e.getObjValAs? String "id").toOption == some id
        | IO.eprintln s!"no entry {id}"; return 2
      let some ej := (en.getObjVal? "expr").toOption
        | IO.eprintln "no expression"; return 2
      match parseExpr ej with
      | .error m => IO.eprintln s!"expression: {m}"; return 2
      | .ok e =>
        IO.println (← runAdr8 id e).compress
        return 0
  | _ => IO.eprintln "usage: expcorpus FILE ID | expcorpus adr8 FILE ID"; return 2
