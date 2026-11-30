import Risch.Const.StageNoK
import Risch.BuildK.Rep
import Risch.M2I.Run

/-!
# ADR 0044: the parametric front end, definitions (signed off 2026-11-20, draft v2)

Expressions with symbolic parameters are `ExprK (FQ k)` (ADR 0044 amendment A, 2026-11-21): the
parameters are `FQ.fvar k i` of ADR 0047's flat field `FQ k = ℚ(c₀, …, c_k)`, as constants (P-S9A
in `Risch/ParamFront/SoundFQ.lean`). The run is generic in its `ConstSpan` field, so it also runs
over ADR 0039's nested `QT k` (D4, parameters `cvar k i`; P-S9), which is much slower beyond two
parameters. The run (P-D6): an untrusted
producer offers a representation certificate (witnesses only, rule 9c); `repOfS` (P-D2) checks it
over any `ConstSpan` field (ADR 0018's walk, then `checkTowerS` in place of `checkTowerK`); on a log
tower, `rischK₀` with `dyn`'s parameters answers; otherwise the run refuses. The meaning (P-D7): a
statement about the integrand with its parameters as indeterminates (generic values; P-S5, P-S9 in
`Risch/ParamFront/Sound.lean`, P-S9A in `SoundFQ.lean`); specialization to numeric values is not claimed.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.PF

open Risch Risch.Run Risch.Exp Risch.P11b Risch.M2I Risch.S2
open Risch.Build (ExpLog)
open scoped Differential

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-D1.** Regularity, decided by ADR 0039's `checkTowerS` (over `ConstSpan`). -/
def regularS {n : ℕ} (T : TowerK K n) : Bool :=
  match checkTowerS T with
  | .regular => true
  | _ => false

/-- **P-D2. The representation checker over `ConstSpan`:** ADR 0018's `repOfK` (D4) with
`regularS` in place of `regularB`. Walk all positions with the checker's own step (`walk`),
check regularity, return the tower and the value of `e` (the last position). -/
def repOfS (e : ExprK K) (c : RepCertK) : Except String (RepOutK K) := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularS s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-- **P-D3.** Every step is a log (the `Bool` of `TowerK.IsLogTower`). -/
def logTowerB : {n : ℕ} → TowerK K n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => logTowerB T
  | _, .snoc _ (.exp _) => false

/-- **P-D4.** `dyn`'s parameters over `K` (ADR 0039 M5; `Sound` by `RunParamsK.dyn_sound`). -/
def PD : RunParamsK K :=
  RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))
    (fun T lc w => limitedIntegrateXK T lc w)

/-- **P-D5. The answer:** `rischK₀`'s answer on the tower and value a checked certificate gives,
on a log tower; or a refusal (claims nothing). -/
inductive ParamResult (e : ExprK K) where
  | ran (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) (hL : logTowerB o.T = true)
      (r : RischResultK o.T o.top)
  | refused (why : String)

/-- **P-D6. The run.** The producer `prod` is untrusted (it offers witnesses only); the tower,
the values and every identity are computed from `e` and checked (rule 9c). -/
def integrateP (prod : ExprK K → Option RepCertK) (e : ExprK K) : ParamResult e :=
  match prod e with
  | none => .refused "no representation offered"
  | some c =>
    match h : repOfS e c with
    | .error m => .refused m
    | .ok o =>
      if hL : logTowerB o.T = true then .ran c o h hL (rischK₀ PD checkTowerS o.T o.top)
      else .refused "an exp step (S2b)"

/-- **P-D8 (untrusted producer).** ADR 0018's `decideK` over `ConstSpan` (`spanQS` for `spanQK`),
with every report a refusal (`none`). -/
def decideS (sub : List (ExprK K)) (s : St K) (p : ℕ) : Option Ann := do
  let node ← sub[p]?
  let ch (c : ExprK K) : Option (LvlK K s.n) := s.get (posOf sub c)
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .exp b => do
      let v ← ch b
      match spanQS s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let q ← constOfK ((N : LvlK K s.n) * v - combZ (vecOf k s.n) s.T.theta)
        if q = 0 ∧ N = 1 then pure (.rw 1 k) else none
  | .log b => do
      let v ← ch b
      if v = 0 then none
      match spanQS s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let κ ← constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad)
        if κ = 1 ∧ N = 1 then pure (.rw 1 k) else none
  | _ => pure .plain

/-- **P-D8 (untrusted producer).** Visit the subterms in order (children first: `subterms` is
post-order), deciding each witness with `decideS` and advancing with the checker's own step. -/
def buildS (e : ExprK K) : Option RepCertK :=
  let sub := e.subterms
  let rec go : List ℕ → St K → List (ℕ × Ann) → Option RepCertK
    | [], _, acc => some ⟨acc⟩
    | p :: ps, s, acc => do
      let a ← decideS sub s p
      match visitOne sub s p a with
      | .ok s' => go ps s' (acc ++ [(p, a)])
      | .error _ => none
  go (List.range sub.length) St.init []

end Defs

/-! ## P-D7: what an answer means -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **P-D7. The meaning** in `S` at `X`, with the parameters read by `κ : K →+* C` (a field hom:
the parameters go to constants of `L` algebraically independent over `ℚ`). -/
def ParamResult.Holds {e : ExprK K} (κ : K →+* C) (S : ExpLog L) (X : L) : ParamResult e → Prop
  | .ran _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .refused _ => True

end Meaning

end Risch.PF
