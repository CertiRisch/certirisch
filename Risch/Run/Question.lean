import Risch.Run.Run

/-!
# P11a: towers below the top, and the element-form questions (ADR 0005 P11.11–P11.15)

Signed off by the lead (P11.13, P11.15). The provenance definitions come first: every question
an `unknown` answer cites is built by `askAt` at the step where a stage computed it, and lifted
up the tower by `PLDQ.lift` (CLAUDE.md rule 9c, as extended in P11.15).

* `Tower.prefix`, `Tower.lastStep`, `Tower.stepAt`: the tower below level `j`, its top step, step
  `j`. `prefix_self`, `prefix_snoc_of_le`.
* `Tower.IsLogBelowExp`: P11a's class (no log step above an exp step).
* **S31** `IsExpLogDerivElt η α`: `α = m·η + Dz/z` for some `m ∈ ℤ`, `z ≠ 0` (the meaning of a
  cited question).
* `Site`, **`PLDQ T`** (a question at an exp step `j` of `T`, with its `α`, site and bound),
  `PLDQ.Holds`.
* **`PLDQ.lift`** (the same question on `T.snoc s`; `lift_holds`) and **`askAt`** (the question
  at the top exp step; `askAt_holds`).
-/

namespace Risch

open scoped Differential

/-! ## Towers below the top -/

/-- The prefix of length `j ≤ n` (over any `K₀`; ADR 0051 S2b-E). -/
def TowerK.prefix {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] :
    {n : ℕ} → TowerK K₀ n → (j : ℕ) → j ≤ n → TowerK K₀ j
  | 0, .base, j, h => (Nat.le_zero.mp h) ▸ .base
  | n + 1, .snoc T s, j, h => if hj : j = n + 1 then hj ▸ .snoc T s else T.prefix j (by omega)

/-- The top step of a nonempty tower (over any `K₀`). -/
def TowerK.lastStep {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] :
    {n : ℕ} → TowerK K₀ (n + 1) → StepK K₀ n
  | _, .snoc _ s => s

/-- Step `j` (over `LvlK K₀ j`). -/
def TowerK.stepAt {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (T : TowerK K₀ n)
    (j : ℕ) (hj : j + 1 ≤ n) : StepK K₀ j :=
  (T.prefix (j + 1) hj).lastStep

/-- The prefix of length `j ≤ n`. -/
abbrev Tower.prefix {n : ℕ} (T : Tower n) (j : ℕ) (h : j ≤ n) : Tower j := TowerK.prefix T j h

/-- The top step of a nonempty tower. -/
abbrev Tower.lastStep {n : ℕ} (T : Tower (n + 1)) : Step n := TowerK.lastStep T

/-- Step `j` (over `Lvl j`). -/
abbrev Tower.stepAt {n : ℕ} (T : Tower n) (j : ℕ) (hj : j + 1 ≤ n) : Step j := TowerK.stepAt T j hj

theorem TowerK.prefix_self {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] :
    ∀ {n : ℕ} (T : TowerK K₀ n), T.prefix n le_rfl = T
  | 0, .base => rfl
  | n + 1, .snoc T s => by simp [TowerK.prefix]

theorem TowerK.prefix_snoc_of_le {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (s : StepK K₀ n) (j : ℕ) (h : j ≤ n) :
    (T.snoc s).prefix j (by omega) = T.prefix j h := by
  simp [TowerK.prefix, show j ≠ n + 1 by omega]

theorem TowerK.stepAt_snoc_of_lt {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (s : StepK K₀ n) (j : ℕ) (hj : j + 1 ≤ n) :
    (T.snoc s).stepAt j (by omega) = T.stepAt j hj := by
  unfold TowerK.stepAt; rw [TowerK.prefix_snoc_of_le T s (j + 1) hj]

theorem TowerK.stepAt_top {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (s : StepK K₀ n) : (T.snoc s).stepAt n le_rfl = s := by
  unfold TowerK.stepAt; rw [TowerK.prefix_self]; rfl

theorem Tower.prefix_self {n : ℕ} (T : Tower n) : T.prefix n le_rfl = T := TowerK.prefix_self T

theorem Tower.prefix_snoc_of_le {n : ℕ} (T : Tower n) (s : Step n) (j : ℕ) (h : j ≤ n) :
    (T.snoc s).prefix j (by omega) = T.prefix j h := TowerK.prefix_snoc_of_le T s j h

theorem Tower.stepAt_snoc_of_lt {n : ℕ} (T : Tower n) (s : Step n) (j : ℕ) (hj : j + 1 ≤ n) :
    (T.snoc s).stepAt j (by omega) = T.stepAt j hj := TowerK.stepAt_snoc_of_lt T s j hj

theorem Tower.stepAt_top {n : ℕ} (T : Tower n) (s : Step n) : (T.snoc s).stepAt n le_rfl = s :=
  TowerK.stepAt_top T s

/-- **P11a's class**: no log step above an exp step. -/
def Tower.IsLogBelowExp : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc T (.exp _) => T.IsLogBelowExp

theorem Tower.isLogBelowExp_of_isLogTower : ∀ {n : ℕ} (T : Tower n), T.IsLogTower → T.IsLogBelowExp
  | 0, .base, _ => trivial
  | _, .snoc _ (.log _ _), h => h
  | _, .snoc _ (.exp _), h => h.elim

/-! ## The element-form question (S31) -/

/-- **S31.** `α = m·η + Dz/z` for some `m ∈ ℤ`, `z ∈ k*` (the `n = 1` form of (7.37), p.250; the
question of pp.190, 200, 213). -/
def IsExpLogDerivElt {k : Type*} [Field k] [Differential k] (η α : k) : Prop :=
  ∃ (m : ℤ) (z : k), z ≠ 0 ∧ α = (m : k) * η + z′ / z

/-- Where a question was asked. -/
inductive Site where
  | specialDenom
  | degreeBound
  | cancel
  /-- P11b (L-2, signed off 2026-11-05): ParamRdeSpecialDenomExp, p.221. -/
  | pSpecialDenom
  /-- P11b: ParamRdeBoundDegreeExp, p.229. -/
  | pDegreeBound
  /-- P11b (decision 5): P9b's log-derivative question at an exp level. -/
  | logDeriv
  deriving DecidableEq

/-- **An element-form question** of `T`: the exp step `j` with its `b`, the stage-computed `α`, the
site, and the bound the run used for its "no" value. It is built only by `askAt` and `lift`. -/
structure PLDQ {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (T : TowerK K₀ n) where
  j : ℕ
  hj : j + 1 ≤ n
  b : LvlK K₀ j
  hb : T.stepAt j hj = .exp b
  α : LvlK K₀ j
  site : Site
  bound : ℤ
  /-- **The cited RDE** (P11-iff (a), A1, signed off 2026-11-05): at the degree-bound site the
  polynomial problem `(a, b, c)` over `Lvl j` after the special denominator (p.190), the one the
  degree bound is computed for and SPDE then runs on (P11a review I-1); `none` at the other sites. Informational for `Holds`; the local corollary reads it. -/
  inst : Option (Poly (LvlK K₀ j) × Poly (LvlK K₀ j) × Poly (LvlK K₀ j)) := none


/-- Its "yes" semantics: `α = m·Db + Dz/z` in the level of the step. -/
def PLDQ.Holds {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsExpLogDerivElt ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α

/-- **The question at the top exp step** of `T.snoc (.exp b)`. -/
def askAtK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (T : TowerK K₀ n)
    (b α : LvlK K₀ n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (LvlK K₀ n) × Poly (LvlK K₀ n) × Poly (LvlK K₀ n)) := none) :
    PLDQ (T.snoc (.exp b)) where
  j := n
  hj := le_rfl
  b := b
  hb := TowerK.stepAt_top T (.exp b)
  α := α
  site := site
  bound := bound
  inst := inst

/-- **The same question on a taller tower.** -/
def PLDQ.liftK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    (s : StepK K₀ n) (q : PLDQ T) : PLDQ (T.snoc s) where
  j := q.j
  hj := by have := q.hj; omega
  b := q.b
  hb := (TowerK.stepAt_snoc_of_lt T s q.j q.hj).trans q.hb
  α := q.α
  site := q.site
  bound := q.bound
  inst := q.inst

/-- **The question at the top exp step** of `T.snoc (.exp b)`. -/
def askAt {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n)) := none) :
    PLDQ (T.snoc (.exp b)) where
  j := n
  hj := le_rfl
  b := b
  hb := Tower.stepAt_top T (.exp b)
  α := α
  site := site
  bound := bound
  inst := inst

/-- **The same question on a taller tower.** -/
def PLDQ.lift {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) : PLDQ (T.snoc s) where
  j := q.j
  hj := by have := q.hj; omega
  b := q.b
  hb := (Tower.stepAt_snoc_of_lt T s q.j q.hj).trans q.hb
  α := q.α
  site := q.site
  bound := q.bound
  inst := q.inst

theorem askAt_holds {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n)) := none) :
    (askAt T b α site bound inst).Holds ↔
      letI : Differential (Lvl n) := ⟨T.D⟩
      IsExpLogDerivElt (T.D b) α := by
  unfold PLDQ.Holds askAt
  simp only
  rw [Tower.prefix_snoc_of_le T (.exp b) n le_rfl, Tower.prefix_self]

theorem PLDQ.lift_holds {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) :
    (q.lift s).Holds ↔ q.Holds := by
  unfold PLDQ.Holds PLDQ.lift
  simp only
  rw [Tower.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

end Risch
