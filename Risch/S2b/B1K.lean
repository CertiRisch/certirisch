import Risch.S2b.LiNonLog
import Risch.S2b.ExpStageK
import Risch.S2b.Sound
import Risch.S2b.B1System
import Risch.S2b.OfQ
import Risch.Roots.Producer
import Risch.Roots.FQ.Complete
import Risch.B1.Root

/-!
# S2b-E1b: B1 over `K₀`, the definitions (ADR 0051; signed off by the lead, 2026-12-02)

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` Part 2 (E1b-D1–D12): the level
reader, `OracleCorrectAllK`, the drivers and the run for an oracle (`drvsOrcK`, `rdeDynOrcK`,
`liDynOrcK`, `RunParamsE.dynOrc`), `integrateWithK`, the stacked system (`selBasisK`, `coordsK`,
`compB`, `b1RowsK`, `b1TargetK`), `nthRootCK`, `b1CoreK`, `b1AtK`, `b1BelowK`, `b1FamK`, `combFamK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

/-! ## Definitions (E1b-D1–D12) -/

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- **E1b-D1. The level reader:** an element of `LvlK K₀ n` is rational iff it is a constant of
`K₀` (`lvlToConst`) that `spanToRat` reads. -/
@[instance_reducible] def lvlToRatK (n : ℕ) : ToRat (LvlK K₀ n) :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat⟩

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **E1b-D2. The oracle is correct on every regular tower over `K₀`** (`OracleCorrectAll` over
`K₀`). -/
def OracleCorrectAllK (orc : ElemOracleFamK K₀) : Prop :=
  ∀ {j : ℕ} (T : TowerK K₀ j), IsRegularTowerK T → ∀ η α : LvlK K₀ j,
    (letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

/-- The drivers over `K₀` for an oracle (the `K₀` readers, `ExpOps.span`, ADR 0039's log LI). -/
def drvsOrcK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) :=
  drvsK (ExpOps.span K₀ K₀ (RingHom.id K₀)) (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n))
    (fun T => Risch.PF.logTowerB T) (fun T lc w => limitedIntegrateXK T lc w) orc T

/-- **E1b-D3. The coefficient RDE for an oracle** (`rdeFromParam` re-typed): a cited question
(`undecided`) reads `err`. -/
def rdeDynOrcK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (_b fc g : LvlK K₀ n) :
    RdeAnsK (LvlK K₀ n) :=
  match rdeFromParamK (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param fc g with
  | .sol y => .sol y
  | .no => .no
  | _ => .err

/-- **E1b-D4. Limited integration for an oracle:** ADR 0039's on log towers, `liNonLogOrcK`
elsewhere. -/
def liDynOrcK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) :
    LIAnswer (LvlK K₀ n) :=
  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w
  else liNonLogOrcK (ExpOps.span K₀ K₀ (RingHom.id K₀))
    (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T lc w => limitedIntegrateXK T lc w)
    orc T lc w

/-- **E1b-D5. The run B1 integrates with** (decision (B)): explicit logs for roots in `K₀`
(`dynR` with the finder, ADR 0059) at the log and exp stages, the oracle in LI and the RDE. -/
def RunParamsE.dynOrc (F : RootFinder K₀) (orc : ElemOracleFamK K₀) : RunParamsE K₀ where
  toRunParamsK := RunParamsK.ofFP (@FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F)
    (fun n => FactorProducer.dynR K₀ (LvlK K₀ n) F) (fun T lc w => liDynOrcK orc T lc w)
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dynR K₀ (LvlK K₀ _) F) (T.D b) f
  rdeE T b fc g := rdeDynOrcK orc T b fc g

/-- **E1b-D6a.** The outcome of integrating one level down, with the checked certificate. -/
inductive IntOutK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  | int (c : TowerIntegralCertK T f)
  | no
  | other

/-- **E1b-D6. Integrate with an oracle** (`integrateWith` over `K₀`): `runXE (dynOrc F orc)`, the
certificate checked by `checkTowerIntegralK`. -/
def integrateWithK (F : RootFinder K₀) (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) : IntOutK T f :=
  match runXE (RunParamsE.dynOrc F orc) T f with
  | .int v logs roots =>
    if checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .int ⟨v, logs, roots⟩ else .other
  | .no => .no
  | _ => .other

/-- **E1b-D7a. A `ℚ`-basis of the coefficients' span, starting with `1`** (greedy over the frame of
`1 :: cs`: an element is kept when its frame vector is not in the span of those kept). -/
def selBasisK (cs : List K₀) : List K₀ :=
  let F := 1 :: cs
  let vec (c : K₀) : Array ℚ := Array.ofFn (ConstSpan.frame F c)
  F.foldl (fun acc c =>
    let A : Array (Array ℚ) :=
      (Array.range (ConstSpan.width F)).map fun i => (acc.map fun a => (vec a).getD i 0).toArray
    match Risch.Linear.solveArr (ConstSpan.width F) acc.length A (vec c) with
    | .inl _ => acc
    | .inr _ => acc ++ [c]) []

/-- **E1b-D7b. The coordinates of `c` along a basis** (`solveArr` on frame vectors; `0` if `c` is not
in the span). -/
def coordsK (cs B : List K₀) (c : K₀) : Fin B.length → ℚ :=
  let F := 1 :: cs
  let vec (x : K₀) : Array ℚ := Array.ofFn (ConstSpan.frame F x)
  let A : Array (Array ℚ) :=
    (Array.range (ConstSpan.width F)).map fun i => (B.map fun a => (vec a).getD i 0).toArray
  match Risch.Linear.solveArr (ConstSpan.width F) B.length A (vec c) with
  | .inl x => Risch.Linear.Arr.toVec B.length x
  | .inr _ => 0

/-- `Σ cᵢ·Dhᵢ/hᵢ`'s rational component along the basis `B` at index `l`. -/
def compB {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (l : Fin B.length) (ls : List (K₀ × LvlK K₀ n)) :
    LvlK K₀ n :=
  (ls.map fun p => ((coordsK cs B p.1 l : ℚ) : LvlK K₀ n) * (T.D p.2 / p.2)).sum

/-- **E1b-D7c. The stacked system** (A) and (B) of `b1_systemK` as rows over `ℚ` (`flatQS`): the
unknowns are `m` (index `0`) and `r_{l,i}` (index `1 + l·n + i`). -/
def b1RowsK {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (vη vα : LvlK K₀ n)
    (Lη Lα : List (K₀ × LvlK K₀ n)) : List (Fin (1 + B.length * n + 1) → ℚ) :=
  let famA : Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
    if (k : ℕ) = 0 then T.D vη else
      let q := ((k : ℕ) - 1) / n
      let i := ((k : ℕ) - 1) % n
      if h : q < B.length ∧ i < n then LvlK.cst n (B.get ⟨q, h.1⟩) * T.w ⟨i, h.2⟩ else 0
  let rowsA := flatQS n (Fin.snoc famA (T.D vα))
  let rowsB := ((List.finRange B.length).filter (fun l : Fin B.length => decide (l.val ≠ 0))).flatMap fun l =>
    let famB : Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
      if (k : ℕ) = 0 then compB T cs B l Lη else
        let q := ((k : ℕ) - 1) / n
        let i := ((k : ℕ) - 1) % n
        if h : q = (l : ℕ) ∧ i < n then -T.w ⟨i, h.2⟩ else 0
    flatQS n (Fin.snoc famB (compB T cs B l Lα))
  rowsA ++ rowsB

/-- **E1b-D7. The `K₀` system** (step 2, derivative form): from root-sum-free certificates of `η`
and `α`, solve (A) and (B) over `ℚ`. `none`: no solution or `m ∉ ℤ` (answer **no**); `some (m, N,
u)`: the root-extraction target, `N·((C)'s left side) = Du/u`. -/
def b1TargetK {j : ℕ} (T : TowerK K₀ j) {η α : LvlK K₀ j} (cη : TowerIntegralCertK T η)
    (cα : TowerIntegralCertK T α) : Option (ℤ × ℕ × LvlK K₀ j) :=
  let cs := (cη.logs ++ cα.logs).map (·.1)
  let B := selBasisK cs
  let M := 1 + B.length * j
  let rows := b1RowsK T cs B cη.v cα.v cη.logs cα.logs
  let A : Array (Array ℚ) := (rows.map fun row => Array.ofFn fun k : Fin M => row k.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last M)).toArray
  match Risch.Linear.solveArr rows.length M A b with
  | .inr _ => none
  | .inl x =>
    let sol := Risch.Linear.Arr.toVec M x
    let m : ℚ := sol ⟨0, by omega⟩
    if m.den ≠ 1 then none else
    let r0 : Fin j → ℚ := fun i => if h : 1 + (i : ℕ) < M then sol ⟨1 + i, h⟩ else 0
    let c0 (c : K₀) : ℚ := if h : 0 < B.length then coordsK cs B c ⟨0, h⟩ else 0
    let qs := (List.ofFn r0) ++ cα.logs.map (fun p => c0 p.1) ++ cη.logs.map (fun p => m * c0 p.1)
    let N : ℕ := Risch.B1.denList qs
    let e : ℚ → ℤ := fun q => ((N : ℚ) * q).num
    let pw (p : ℤ × LvlK K₀ j) : LvlK K₀ j := p.2 ^ p.1
    some (m.num, N, (((List.ofFn fun i => (e (r0 i), T.rad i)) ++
      cα.logs.map (fun p => (e (c0 p.1), p.2)) ++
      cη.logs.map (fun p => (e (-(m * c0 p.1)), p.2))).map pw).prod)

/-- **E1b-D8. Root extraction up to a constant of `K₀`:** some `z` with `z^N = c·u`, `c ∈ K₀*`, or
`none` (`nthRootC` over `K₀`; at level `0` the leading coefficient is absorbed by `c`). -/
def nthRootCK : (k : ℕ) → ℕ → LvlK K₀ k → Option (LvlK K₀ k)
  | 0, N, u => (Risch.B1.rootFrac N (fun _ => some 1) (ofL0K u)).map toL0K
  | k + 1, N, u => (Risch.B1.rootFrac N (nthRootCK k N) (ofLK u)).map toLK

/-- **E1b-D9. B1 at one exp step over `K₀`** (`b1Core` with `b1TargetK`, `nthRootCK`). -/
def b1CoreK {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j) (iη : IntOutK T η) (iα : IntOutK T α) :
    ExpLogDerivAns (LvlK K₀ j) :=
  if α = 0 then .yes 0 1 else
  match iη with
  | .int cη =>
    if cη.roots ≠ [] then .undecided else
    match iα with
    | .no => .no
    | .int cα =>
      if cα.roots ≠ [] then .undecided else
      match b1TargetK T cη cα with
      | none => .no
      | some (m, N, u) =>
        match nthRootCK j N u with
        | some z => if z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z then .yes m z else .undecided
        | none => .no
    | .other => .undecided
  | _ => .undecided

/-- **E1b-D10. B1 over `K₀` by strong recursion on the level:** one level down, the run consults B1
itself at the exp steps below. -/
def b1AtK (F : RootFinder K₀) : (j : ℕ) → TowerK K₀ j → LvlK K₀ j → LvlK K₀ j →
    ExpLogDerivAns (LvlK K₀ j)
  | j, T, η, α =>
    let below : ElemOracleFamK K₀ := fun {i} T' η' α' =>
      if h : i < j then b1AtK F i T' η' α' else .undecided
    if α = 0 then .yes 0 1 else
    b1CoreK T η α (integrateWithK F below T η) (integrateWithK F below T α)
termination_by j => j

/-- The family B1 consults one level down from level `j`. -/
def b1BelowK (F : RootFinder K₀) (j : ℕ) : ElemOracleFamK K₀ := fun {i} T' η' α' =>
  if i < j then b1AtK F i T' η' α' else .undecided

/-- **E1b-D11. B1 over `K₀` at every level.** -/
def b1FamK (F : RootFinder K₀) : ElemOracleFamK K₀ := fun {j} T => b1AtK F j T

/-- **E1b-D12. The combined family over `K₀`** (decision (B); no `expFamK` fast path, decision 3). -/
def combFamK (F : RootFinder K₀) : ElemOracleFamK K₀ := b1FamK F


end Risch.S2b.E1b
