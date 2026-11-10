import Risch.Tower.Frac

/-!
# The executable levels and tower descriptors (ADR 0005, S10, S11, S13; ADR 0012, Part R)

Since ADR 0012 (Part R, E1–E3) the levels, steps, towers and their derivation are defined over a
constant field `K` (`levelDataK`, `LvlK`, `StepK`, `TowerK`, `TowerK.D`); the names below are
their abbreviations at `K = ℚ` (`Lvl := LvlK ℚ`, `Tower := TowerK ℚ`, …), with
`@[match_pattern]` abbreviations for the constructors, so that every `ℚ` statement keeps its text.
`Test/LvlKBridge.lean` proves that they keep their meaning (ADR 0012, Appendix C).

* `Lvl n`: the computable field of level `n`. `Lvl 0 = Frac ℚ` is `ℚ(x)`, and
  `Lvl (n+1) = Frac (Lvl n)`. The type and its instances (`Field`, `DecidableEq`,
  `CharZero`) are defined together by recursion (`LevelData`), so they are
  available for variable `n`. The carrier does not depend on any tower.
* `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens`: the inclusion of a level into the next,
  `x` at every level, the newest generator, and all generators.
* `Step n`, `Tower n`: a tower descriptor with `n` steps `log u` (with `u ≠ 0`) or
  `exp b` over the previous level.
* `Tower.D`: its derivation, a computable `Derivation ℤ (Lvl n) (Lvl n)`. It is a
  value, not a `Differential` instance (ADR 0005, D2). At each step the previous
  level's derivation is supplied to `Frac.derivation` as a local instance (`letI`),
  which does not escape the definition.
* `Tower.IsLogTower`, `IsRegularTower`, `TowerRelation` (S13).
-/

namespace Risch

open scoped Differential

/-- A level: the carrier with its instances, bundled so that `Lvl n` can be defined
by recursion on `n`. -/
structure LevelData where
  carrier : Type
  [field : Field carrier]
  [deq : DecidableEq carrier]
  [charZero : CharZero carrier]

/-- **E1.** Level `0` is `K(x)`; level `n+1` is reduced fractions over level `n`. -/
def levelDataK (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → LevelData
  | 0 => ⟨Frac K⟩
  | n + 1 =>
    letI := (levelDataK K n).field
    letI := (levelDataK K n).deq
    letI := (levelDataK K n).charZero
    ⟨Frac (levelDataK K n).carrier⟩

/-- Level `0` is `ℚ(x)`; level `n+1` is reduced fractions over level `n`. -/
abbrev levelData : ℕ → LevelData := levelDataK ℚ

/-- **E1.** The executable field at level `n` over the constants `K`. -/
abbrev LvlK (K : Type) [Field K] [DecidableEq K] [CharZero K] (n : ℕ) : Type :=
  (levelDataK K n).carrier

section
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
instance (n : ℕ) : Field (LvlK K n) := (levelDataK K n).field
instance (n : ℕ) : DecidableEq (LvlK K n) := (levelDataK K n).deq
instance (n : ℕ) : CharZero (LvlK K n) := (levelDataK K n).charZero
end

/-- **S11.** The executable field at level `n`. -/
abbrev Lvl (n : ℕ) : Type := LvlK ℚ n

section Generic
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The inclusion of level `n` into level `n+1` (constant fractions). -/
def LvlK.up {n : ℕ} : LvlK K n →+* LvlK K (n + 1) := Frac.C

/-- `x` at every level. -/
def LvlK.x : (n : ℕ) → LvlK K n
  | 0 => Frac.X
  | n + 1 => LvlK.up (LvlK.x n)

/-- The newest generator `tₙ₊₁` at level `n+1`. -/
def LvlK.t (n : ℕ) : LvlK K (n + 1) := Frac.X

/-- **E1.** The constants `K` inside level `0`. -/
def LvlK.const : K →+* LvlK K 0 := Frac.C

/-- The generators `x, t₁, …, tₙ` of level `n` (`0` is `x`). -/
def LvlK.gens : (n : ℕ) → Fin (n + 1) → LvlK K n
  | 0 => fun _ => LvlK.x 0
  | n + 1 => Fin.lastCases (LvlK.t n) (fun i => LvlK.up (LvlK.gens n i))

/-- **E2.** One step over level `n`. -/
inductive StepK (K : Type) [Field K] [DecidableEq K] [CharZero K] (n : ℕ) where
  | log (u : LvlK K n) (hu : u ≠ 0)
  | exp (b : LvlK K n)

/-- **E2.** A tower descriptor with `n` steps over `K(x)`. -/
inductive TowerK (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → Type where
  | base : TowerK K 0
  | snoc {n : ℕ} (T : TowerK K n) (s : StepK K n) : TowerK K (n + 1)

/-- **E3.** The derivation of a tower on its top level. -/
def TowerK.D : {n : ℕ} → TowerK K n → Derivation ℤ (LvlK K n) (LvlK K n)
  | 0, .base =>
    letI : Differential K := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C 1)
  | _, .snoc T (.log u _) =>
    letI : Differential (LvlK K _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))
  | _, .snoc T (.exp b) =>
    letI : Differential (LvlK K _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)

/-- Every step is a logarithm. -/
def TowerK.IsLogTower : {n : ℕ} → TowerK K n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc _ (.exp _) => False

end Generic

/-! ## The `ℚ` names (abbreviations) -/

/-- The inclusion of level `n` into level `n+1` (constant fractions). -/
abbrev Lvl.up {n : ℕ} : Lvl n →+* Lvl (n + 1) := LvlK.up
/-- `x` at every level. -/
abbrev Lvl.x (n : ℕ) : Lvl n := LvlK.x n
/-- The newest generator `tₙ₊₁` at level `n+1`. -/
abbrev Lvl.t (n : ℕ) : Lvl (n + 1) := LvlK.t n
/-- The generators `x, t₁, …, tₙ` of level `n` (`0` is `x`). -/
abbrev Lvl.gens (n : ℕ) : Fin (n + 1) → Lvl n := LvlK.gens n

/-- One step over level `n`. `log 0` is rejected by construction. -/
abbrev Step (n : ℕ) : Type := StepK ℚ n
@[match_pattern] abbrev Step.log {n : ℕ} (u : Lvl n) (hu : u ≠ 0) : Step n := StepK.log u hu
@[match_pattern] abbrev Step.exp {n : ℕ} (b : Lvl n) : Step n := StepK.exp b

/-- **S10.** A tower descriptor with `n` steps over `ℚ(x)`. -/
abbrev Tower (n : ℕ) : Type := TowerK ℚ n
@[match_pattern] abbrev Tower.base : Tower 0 := TowerK.base
@[match_pattern] abbrev Tower.snoc {n : ℕ} (T : Tower n) (s : Step n) : Tower (n + 1) :=
  TowerK.snoc T s

/-- **S11.** The derivation of a tower on its top level: `x′ = 1`; for `log u`,
`t′ = u′/u`; for `exp b`, `t′ = b′·t`. -/
abbrev Tower.D {n : ℕ} (T : Tower n) : Derivation ℤ (Lvl n) (Lvl n) := TowerK.D T

/-- Every step is a logarithm (class A, ADR 0005 D7). -/
abbrev Tower.IsLogTower {n : ℕ} (T : Tower n) : Prop := TowerK.IsLogTower T

/-- **R1 (ADR 0012).** At `K = ℚ` the levels are the `ℚ` levels: the same `LevelData`, instances
included, at every `n`. Since S1 `levelData` is `levelDataK ℚ`, so this is `rfl`; that both are
today's levels is `Test/LvlKBridge.lean`'s `levelDataK_eq`. -/
theorem levelDataK_rat : ∀ n, levelDataK ℚ n = levelData n := fun _ => rfl

@[simp] theorem Lvl.x_succ (n : ℕ) : Lvl.x (n + 1) = Lvl.up (Lvl.x n) := rfl

theorem Lvl.up_injective {n : ℕ} : Function.Injective (Lvl.up (n := n)) :=
  (Lvl.up (n := n)).injective

/-- The newest generator is not a constant of the level below (transcendence). -/
theorem Lvl.t_ne_up {n : ℕ} (a : Lvl n) : Lvl.t n ≠ Lvl.up a := Frac.X_ne_C a

theorem Lvl.t_ne_zero (n : ℕ) : Lvl.t n ≠ 0 := Frac.X_ne_zero

theorem Lvl.x_ne_zero : (n : ℕ) → Lvl.x n ≠ 0
  | 0 => Frac.X_ne_zero
  | n + 1 => by
    rw [Lvl.x_succ, ← map_zero (Lvl.up (n := n))]
    exact Lvl.up_injective.ne (Lvl.x_ne_zero n)

/-- **S13.** No new constants: every constant of the top level is rational.
Transcendence of each `tᵢ` holds by construction. -/
def IsRegularTower {n : ℕ} (T : Tower n) : Prop :=
  ∀ a : Lvl n, T.D a = 0 → ∃ q : ℚ, a = (q : Lvl n)

/-- **S17.** A witness that the tower is not regular: a new constant. -/
structure TowerRelation {n : ℕ} (T : Tower n) where
  a : Lvl n
  deriv_eq : T.D a = 0
  not_rat : ∀ q : ℚ, a ≠ (q : Lvl n)

/-! ## Values of `Tower.D` on the generators -/

@[simp] theorem Tower.D_base_x : (Tower.base : Tower 0).D (Lvl.x 0) = 1 := by
  let _ : Differential ℚ := ⟨0⟩
  exact (Frac.derivation_X_of_C (1 : ℚ)).trans (map_one Frac.C)

@[simp] theorem Tower.D_log_t {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) :
    (T.snoc (.log u hu)).D (Lvl.t n) = Lvl.up (T.D u / u) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C _

@[simp] theorem Tower.D_exp_t {n : ℕ} (T : Tower n) (b : Lvl n) :
    (T.snoc (.exp b)).D (Lvl.t n) = Lvl.up (T.D b) * Lvl.t n := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  exact Frac.derivation_X_of_C_mul_X _

@[simp] theorem Tower.D_up {n : ℕ} (T : Tower n) (s : Step n) (a : Lvl n) :
    (T.snoc s).D (Lvl.up a) = Lvl.up (T.D a) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases s with
  | log u hu => exact Frac.derivation_C _ a
  | exp b => exact Frac.derivation_C _ a

end Risch
