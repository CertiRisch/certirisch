import Risch.S2b.LiNonLog
import Risch.S2b.ExpStageK
import Risch.S2b.Sound
import Risch.S2b.B1System
import Risch.S2b.OfQ
import Risch.Roots.Producer
import Risch.Roots.FQ.Complete
import Risch.B1.Root
import Risch.QLog.Basic

/-!
# ADR 0051 (S2b), stage S2b-E1b-i: draft Lean texts for the lead's sign-off (2026-12-02)

The lead's decisions for S2b-E1b (2026-12-02):
1. `hco` in `sumLogsK_split`, `b1_systemK`, `b1_systemK_suff`, `b1_systemK_m_unique` restricted to
   the logs' coefficients (`Test/S2bHcoVacuous.lean`: the old form is unsatisfiable over `FQ 0`).
2. A `RootFinder` parameter in `RunParamsE.dyn`, `rdeDynK`, `liNonLogK`, and B-S7 `dyn_total`, which
   takes completeness (for `FQ k`: `RepLawful`).
3. B-S5d weakened to agreement of answer kinds on regular towers.
4. `b1FamK`'s correctness conditional on `∀ orc, OracleCorrectAllK orc → (dynOrc F orc).SoundE`
   (discharged in E2).

**Definitions** (new; for sign-off): `lvlToRatK`, `OracleCorrectAllK`, `IntOutK`,
`rdeDynOrcK`, `liDynOrcK`, `RunParamsE.dynOrc`, `integrateWithK`, `selBasisK`, `coordsK`, `b1RowsK`,
`b1TargetK`, `nthRootCK`, `b1CoreK`, `b1AtK`, `b1BelowK`, `b1FamK`, `combFamK`, and the amended
`liNonLogK`, `rdeDynK`, `liDyn`, `RunParamsE.dyn`. **Statements** (`sorry`): the amended B1 system
statements, `b1TargetK`'s spec and its pin at `ℚ` under uniqueness, `nthRootCK`'s soundness and
completeness, `b1CoreK_correct`, `b1FamK_correct`, B-S5d (weakened), B-S5e (with the finder), B-S7.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

/-! ## Part 1: the B1 system, `hco` restricted to the logs' coefficients (decision 1) -/

section System
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **E1-S1′ (amended).** `sumLogsK` splits along `γ` when the logs' coefficients do. -/
theorem sumLogsK_split {n s : ℕ} (T : TowerK K n) (γ : Fin s → K) (co : K → Fin s → ℚ)
    (ls : List (K × LvlK K n)) (hco : ∀ p ∈ ls, p.1 = ∑ l, (co p.1 l : K) * γ l) :
    sumLogsK T ls = ∑ l, LvlK.cst n (γ l) * compLogs T co l ls := by
  sorry

/-- **E1-S3′ (amended).** Sufficiency, with `hco` on `Lη ++ Lα` only. -/
theorem b1_systemK_suff {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (r : Fin (s + 1) → Fin n → ℚ) (z : LvlK K n)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hC : compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z) :
    α = (m : LvlK K n) * η + T.D z / z := by
  sorry

/-- **E1-S4′ (amended).** Uniqueness of `m`, with `hco` on `Lη ++ Lα` only. -/
theorem b1_systemK_m_unique {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l) (hLη : ∀ p ∈ Lη, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη)
    (hηr : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (m m' : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m' : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m' : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    m = m' := by
  sorry

/-- **E1-S2′ (amended).** Necessity, with `hco` on `Lη ++ Lα` only. -/
theorem b1_systemK {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ) (hγ0 : γ 0 = 1)
    (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (z : LvlK K n) (hz : z ≠ 0) (hsol : α = (m : LvlK K n) * η + T.D z / z) :
    ∃ r : Fin (s + 1) → Fin n → ℚ,
      T.D vα - (m : LvlK K n) * T.D vη =
          ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w ∧
      (∀ l : Fin (s + 1), l ≠ 0 →
          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) ∧
      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z := by
  sorry

end System

/-! ## Part 2: definitions -/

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

/-- **B-D8a (amended, decision 2). Limited integration on a non-log tower over `K₀`.** -/
def liNonLogK (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  liNonLogOrcK (ExpOps.span K₀ K₀ (RingHom.id K₀)) (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n))
    (fun T lc w => limitedIntegrateXK T lc w) (combFamK F) T lc w

/-- **B-D8b (amended).** `dyn`'s limited integration. -/
def liDyn (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w else liNonLogK F T lc w

/-- **B-D8d (amended, decision 2). The coefficient RDE over `K₀`.** -/
def rdeDynK (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (b fc g : LvlK K₀ n) : RdeAnsK (LvlK K₀ n) :=
  rdeDynOrcK (combFamK F) T b fc g

/-- **B-D8 (amended, decision 2). The `K₀` instance:** ADR 0044's `PD` on log components (so
`dyn_agree` keeps its signed text), `liDyn` for limited integration, the exp stage with `dyn`'s
producer (decision (B): only B1's internal runs use `dynR`), `rdeDynK` with the finder. -/
def RunParamsE.dyn (F : RootFinder K₀) : RunParamsE K₀ where
  stage0 := (Risch.PF.PD : RunParamsK K₀).stage0
  stage := (Risch.PF.PD : RunParamsK K₀).stage
  LI := liDyn F
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dyn K₀ (LvlK K₀ _)) (T.D b) f
  rdeE T b fc g := rdeDynK F T b fc g

/-! ## Part 3: statements -/

/-- **E1b-S1. `b1TargetK`'s `none` is a correct no**, on root-sum-free checked certificates, on a
regular tower, at an `η` that is not a log-derivative radical. -/
theorem b1TargetK_none {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  sorry

/-- **E1b-S2. `b1TargetK`'s target:** a solution `α = m·η + Dz/z` gives `z'` with `z'^N = c·u`
for a constant `c ∈ K₀*`, where `b1TargetK = some (m, N, u)` (so `nthRootCK`'s `none` is a no,
with E1b-S4). -/
theorem b1TargetK_some {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (h : b1TargetK T cη cα = some (m, N, u)) (m' : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0)
    (hsol : α = (m' : LvlK K₀ j) * η + T.D z / z) :
    m' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u := by
  sorry

/-- **E1b-S3. `b1TargetK`'s pin at `ℚ`, under uniqueness:** on a regular `ℚ` tower, at an `η` that is
not a log-derivative radical, with root-sum-free certificates, `b1TargetK` and today's `b1Target`
agree on the exponent `m`, and both answer `none` together. -/
theorem b1TargetK_ofQ {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) :
    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone ∧
      ((b1TargetK (K₀ := ℚ) T cη.toK cα.toK).map (·.1)) = ((Risch.B1.b1Target T cη cα).map (·.1)) := by
  sorry

/-- **E1b-S4. `nthRootCK` is sound** (`z^N = c·u`, `c ∈ K₀*`). -/
theorem nthRootCK_sound (k N : ℕ) (u z : LvlK K₀ k) (h : nthRootCK k N u = some z) :
    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u := by
  sorry

/-- **E1b-S5. `nthRootCK` is complete** (up to a constant of `K₀`). -/
theorem nthRootCK_complete (k N : ℕ) (u : LvlK K₀ k) (hN : 0 < N) (hu : u ≠ 0)
    (h : ∃ (z : LvlK K₀ k) (c : K₀), c ≠ 0 ∧ z ^ N = LvlK.cst k c * u) :
    ∃ z, nthRootCK k N u = some z := by
  sorry

/-- **E1b-S6. `b1CoreK` is correct** given an oracle `orc` correct one level down whose run is sound
(the hypothesis E2 discharges, decision 4): a `yes` solves, a `no` is correct. Any finder (an
incomplete one only leaves root sums, so more `undecided`). -/
theorem b1CoreK_correct (F : RootFinder K₀) (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc)
    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match b1CoreK T η α (integrateWithK F orc T η) (integrateWithK F orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  sorry

/-- **E1b-S7 (decision 4). B1 over `K₀` is correct on every regular tower, conditionally:** if the
run with every correct oracle is sound (`SoundE`; E2's B-S6), then `b1FamK F` is correct, for any
finder. -/
theorem b1FamK_correct (F : RootFinder K₀)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    OracleCorrectAllK (b1FamK F) := by
  sorry

/-- **E1b-D13 (review L-1). The kind of a limited-integration answer.** -/
inductive LIKind where
  | sol
  | no
  | fail
  deriving DecidableEq

/-- The kind of an `LIAnswer`. -/
def liKind {k : Type*} : LIAnswer k → LIKind
  | .sol .. => .sol
  | .no => .no
  | .fail => .fail

/-- **B-S5d (weakened, decision 3; Q-E1b-1 (a)). `liNonLogK`'s pin at `ℚ` by kind**, on regular
non-log towers: wherever today's drivers **with B1 alone** (`drvs b1Fam`, not `combFam`, whose
`expFam` may decide where B1 does not) answer without a cited question, `liNonLogK` (with `ℚ`'s
finder) answers the same kind (`sol`, `no` or `fail`). -/
theorem liNonLogK_ofQ {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (hT : Risch.PF.logTowerB T = false) (lc w : Lvl n) (a : LIAnswer (Lvl n))
    (h : (Risch.P11b.drvs Risch.B1.b1Fam T).li lc w = some (a, [])) :
    liKind (liNonLogK (K₀ := ℚ) rootFinderQ T lc w) = liKind a := by
  sorry

/-- **B-S5e (amended: decision 2, with `ℚ`'s finder; review M-2, against today's drivers with B1
alone, `drvs b1Fam`; review L-2, the exp step `T.snoc (.exp b)` regular, as the call).** Text and body in E1b-i; its proof needs K1
over `K₀` at `ℚ` (`rdeDynK` decides where today's does) and lands in E1b-ii (Q-E1b-2). -/
theorem rdeDynK_ofQ {n : ℕ} (T : Tower n) (b g : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b)))
    (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .no) := by
  sorry

/-- **`dyn_agree` (restated, review M-3): for every finder**, `dyn` agrees with ADR 0044's `PD` on
log towers (on a log tower `liDyn F` is `limitedIntegrateXK`). -/
theorem dyn_agree (F : RootFinder K₀) : AgreeOnLog (RunParamsE.dyn F) (Risch.PF.PD : RunParamsK K₀) := by
  sorry

/-- **B-S6 (restated, review M-3): `dyn` is sound, for every finder.** -/
theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS := by
  sorry

/-- **B-S7 (amended, decision 2; `hS` by decision (a), 2026-12-02). `dyn` is total**, for a complete
finder, given that the run with a correct oracle is sound (`hS`, discharged by E2's B-S6). -/
theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn F).TotalE checkTowerS := by
  sorry

/-- **B-S7 at `FQ k`:** with the finder of a lawful representative (ADR 0059 R-S14). -/
theorem RunParamsE.dyn_total_FQ {k : ℕ} (rep : Risch.TB.FQRep)
    (hrep : RepLawful rep)
    (hS : ∀ orc : ElemOracleFamK (Risch.FF.FQ k), OracleCorrectAllK orc →
      (RunParamsE.dynOrc (rootFinderFQ rep) orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn (rootFinderFQ (k := k) rep)).TotalE checkTowerS :=
  RunParamsE.dyn_total _ (rootFinderFQ_complete rep hrep) hS

/-! ## Part 4: E1b-K, K1 over `K₀` (signed off by the lead, 2026-12-02; M-1)

Every question the run asks is in `K₀`-log form (`drvsK_k0log`, the port of K1's `drvs_qlog`), and
on such a question B1 with a complete finder is never `undecided` (`b1AtK_k0log`). They are proved
jointly by induction on the level, together with the totality of `integrateWithK` (over `K₀` a cited
question is `err`, then `internalError`). -/

section K1K
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.QLog

/-- **E1b-K-D1** (K1-D2 over `K₀`). A question's `α` is in `K₀`-log form in the level of its step. -/
def _root_.Risch.PLDQ.K0Log {n : ℕ} {T : TowerK K₀ n} (q : PLDQ T) : Prop :=
  letI : Differential (LvlK K₀ q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsK₀LogForm (LvlK.cst q.j) q.α

/-- **E1b-K-D2.** The drivers at `T` ask only `K₀`-log-form questions (for any oracle): the
parametric RDE when `f` is in the form, LimitedIntegrate, and P9b when `α` is in the form. -/
def DrvQK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsOrcK orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ f w r qs, (drvsOrcK orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)

/-- **E1b-K-S1** (K1-S over `K₀`; the port of `drvs_qlog`). -/
theorem drvsK_k0log (orc : ElemOracleFamK K₀) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → DrvQK orc T := by
  sorry

/-- **E1b-K-S2** (K1-B3 over `K₀`): with a complete finder, B1 is never `undecided` on a
`K₀`-log-form question. Proved jointly with the totality of `integrateWithK` below level `j`.
`hS` (the lead's decision (a), 2026-12-02): the run with a correct oracle is sound, as for
`b1FamK_correct`; E2's B-S6 discharges it once for all three. -/
theorem b1AtK_k0log (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (b α : LvlK K₀ j)
    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :
    b1FamK F T (T.D b) α ≠ .undecided := by
  sorry

end K1K

end Risch.S2b.E1b
