import Risch.Const.Span
import Risch.Const.Lawful
import Risch.Exp.PolyStages
import Risch.Rde.Basic
import Risch.Const.StatementsK
import Risch.Const.CheckSpanK
import Risch.Exp.ExpStep
import Risch.QLog.Headline
import Risch.Const.TotalK
import Risch.Const.ModelK
import Risch.ParamFront.Sound
import Risch.B1.Run
import Risch.Structure.Switch

/-!
# ADR 0051 (S2b), stage S2b-F: the exp step over `K₀` and the run (B-D1–B-D7, the obligations B-S1/B-S1′)

Moved from the signed-off draft (`notes/decisions/0051-draft/v3.4/Draft.lean`, Part B: sections
`ExpStep`, `Tower` and `Real`). The goals B-S2, B-S3 and B-S4 are proved in `Risch/S2b/Sound.lean`,
`Total.lean` and `Log.lean`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

universe u

section ExpStep

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-D1. The exp level's stage answer over `K₀`** (`LogResE` with `ℚ ↦ K₀`; as ADR 0039 v2 H-1,
`ok` carries no remainder: the run recomputes it). -/
inductive ExpResC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
  | no
  | err

/-- **B-D3. A coefficient RDE's answer** `Dy + fc·y = g` over a level (`RdeOutX` without
`undecided`: over `K₀` the component must decide; B1 over `K₀` is its `TotalE` obligation). -/
inductive RdeAnsK (K : Type) where
  | sol (y : K)
  | no
  | err

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **B-D2. The remainder after the exp stage** (`Dt = η₀·t`), computed by the run from `f`. -/
def remEK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum

/-- **B-D2. The run's check of an exp stage's `ok`:** every root sum passes `rootOkC`, and the
recomputed remainder is a Laurent polynomial in `t` (`laurentEntryX`), whose support and
coefficients the run then uses. -/
def checkOkEK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Finset ℤ × (ℤ → K)) :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then Risch.Exp.laurentEntryX (remEK ι η₀ f v₀ logs roots)
  else none

/-- **B-D3. The run's check of a `sol`.** -/
def rdeCheckK (fc g y : K) : Bool := decide (y′ + fc * y = g)

/-- **B-D4. One exp level** `K(t)`, `Dt = η₀·t` (`stepExpR` with `ℚ ↦ K₀` and its components as
parameters): the stage, checked; for each `i` in the support (`laurentEntryX`'s `s` excludes `0`), the coefficient RDE
`Dy + i·η₀·y = aᵢ`, each `sol` checked; then `down` on `a₀`. A failed check is an internal error,
never a `no`. -/
def stepExpK (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkEK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some (s, a) =>
      let rs : List (ℤ × RdeAnsK K) :=
        (s.sort (· ≤ ·)).map fun i => (i, rde ((i : K) * η₀) (a i))
      let bad := rs.any fun r => match r.2 with
        | .err => true
        | .sol y => !rdeCheckK ((r.1 : K) * η₀) (a r.1) y
        | .no => false
      if bad then .internalError else
      match down (a 0) with
      | .int v' logs' roots' =>
        if rs.any (fun r => match r.2 with | .no => true | _ => false) then .no else
        .int (v₀ + (rs.map fun r => match r.2 with
              | .sol y => Frac.C y * Frac.X ^ r.1
              | _ => 0).sum + Frac.C v')
          (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

end ExpStep

section Tower

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-D5. The run's parameters with exp steps:** ADR 0039's (`RunParamsK`, unchanged) plus the
exp level's stage and its coefficient RDE. -/
structure RunParamsE (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] extends RunParamsK K₀ where
  /-- the exp level's stage at `T.snoc (exp b)`, `Dt = Db·t` (Hermite, residues, log part) -/
  stageE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ (n + 1) →
    ExpResC K₀ (LvlK K₀ n)
  /-- the coefficient RDE `Dy + fc·y = g` on level `T` below an exp step `b` -/
  rdeE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ n → LvlK K₀ n →
    RdeAnsK (LvlK K₀ n)

/-- **B-D6. The run on every tower over `K₀`** (`runXK` with the exp case `stepExpK`). -/
def runXE (P : RunParamsE K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (runXE P T)
  | _, .snoc T (.exp b), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T)

/-- **B-D7. `rischK₀E`:** `rischK₀` with `runXE` (the tower check, the run, the `int` certificate
checked by `checkTowerIntegralK`). -/
def rischK₀E (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXE P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown

/-- **B-S1 (the obligations, soundness).** As `RunParamsK.Sound`, on **every** regular tower (not
only log towers), plus the exp components: a stage's `no` at an exp level, and a coefficient RDE's
`no` at the run's call shape (`fc = i·Db`, `i ≠ 0`: checklist item 2, call-site generality), are true
in every realization over `K₀`. -/
structure RunParamsE.SoundE (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_no : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) → P.stage T u f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  LI_no : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), IsRegularTowerK T →
    P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w
  stageE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) → P.stageE T b f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.exp b)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  rdeE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) → P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ y : L, y′ + ρ.ρ ((i : LvlK K₀ n) * T.D b) * y = ρ.ρ g
  check_relation : ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
    ¬ IsRegularTowerK T
  check_regular : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T


/-- **B-S1′ (the obligations, totality).** As `RunParamsK.Total` on every regular tower, plus: the
exp stage never errs and its `ok` passes the run's check with nonzero log data; the coefficient RDE
never errs at the run's call shape and its `sol` passes `rdeCheckK`. **This is where S2b's
mathematics sits** for the `K₀` instance: the exp stage's totality for `dyn`-like producers
(`stageE_ok`), the drivers' totality over `K₀` (`rdeE_ok`), and B1/K1 over `K₀` (`rdeE_ok` never `err`
where today's run would be `undecided`). Neither field needs N4 (the weak normalizer's completeness)
or Part A's integrality: only the witness `q ≠ 0` (E1b-T1/T2, machine-checked dependency walk;
corrected 2026-12-02); those serve soundness (`SoundE`). -/
structure RunParamsE.TotalE (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  stage0_ok : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  LI_ne_fail : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
    IsRegularTowerK (T.snoc (.log u hu)) → P.LI T lc (T.D u / u) ≠ .fail
  LI_sol_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n), IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true
  stageE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) →
    P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some sa ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  rdeE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) →
    P.rdeE T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
      ∀ y, P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true
  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed

/-- **B-D5′ (v2, H-1). Agreement on log towers** (replaces v1's `toRunParamsK = PD`): the log
components of `P` are `Q`'s on log towers. Off log towers `P`'s may differ (they must, at a log
level above an exp level: `PD.LI` fails on every exp level, review CE1). -/
def AgreeOnLog (P : RunParamsE K₀) (Q : RunParamsK K₀) : Prop :=
  P.stage0 = Q.stage0 ∧
  ∀ {n} (T : TowerK K₀ n), T.IsLogTower →
    (∀ u f, P.stage T u f = Q.stage T u f) ∧ ∀ lc w, P.LI T lc w = Q.LI T lc w

end Tower

section Real
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **B-S9 (proved; checklist item 10, non-vacuity).** B-S2 quantifies over realizations over
`K₀`: every regular tower over `K₀`, **exp steps included**, has one over any embedding `κ` of `K₀`
(ADR 0039 M4's `exists_realizationK`, whose model `MO C n` covers exp steps). -/
theorem realizationK_exists_exp {n : ℕ} (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ :=
  exists_realizationK T hT C κ

end Real

end Risch.S2b
