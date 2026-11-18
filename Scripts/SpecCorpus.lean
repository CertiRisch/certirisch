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
  return Json.mkObj fields

end SpecCorpus

open SpecCorpus in
/-- `speccorpus FILE ID [all|risch|spec|pert]` (default `all`). -/
def main (args : List String) : IO UInt32 := do
  let (file, id, which) ← match args with
    | [file, id] => pure (file, id, "all")
    | [file, id, w] => pure (file, id, w)
    | _ => IO.eprintln "usage: speccorpus FILE ID [all|risch|spec|pert]"; return 2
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
        IO.println (← run id T f which).compress
        return 0
