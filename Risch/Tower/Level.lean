import Risch.Tower.Frac

/-!
# The executable levels and tower descriptors (ADR 0005, S10, S11, S13)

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

/-- Level `0` is `ℚ(x)`; level `n+1` is reduced fractions over level `n`. -/
def levelData : ℕ → LevelData
  | 0 => ⟨Frac ℚ⟩
  | n + 1 =>
    letI := (levelData n).field
    letI := (levelData n).deq
    letI := (levelData n).charZero
    ⟨Frac (levelData n).carrier⟩

/-- **S11.** The executable field at level `n`. -/
abbrev Lvl (n : ℕ) : Type := (levelData n).carrier

instance (n : ℕ) : Field (Lvl n) := (levelData n).field
instance (n : ℕ) : DecidableEq (Lvl n) := (levelData n).deq
instance (n : ℕ) : CharZero (Lvl n) := (levelData n).charZero

/-- The inclusion of level `n` into level `n+1` (constant fractions). -/
def Lvl.up {n : ℕ} : Lvl n →+* Lvl (n + 1) := Frac.C

/-- `x` at every level. -/
def Lvl.x : (n : ℕ) → Lvl n
  | 0 => Frac.X
  | n + 1 => Lvl.up (Lvl.x n)

/-- The newest generator `tₙ₊₁` at level `n+1`. -/
def Lvl.t (n : ℕ) : Lvl (n + 1) := Frac.X

/-- The generators `x, t₁, …, tₙ` of level `n` (`0` is `x`). -/
def Lvl.gens : (n : ℕ) → Fin (n + 1) → Lvl n
  | 0 => fun _ => Lvl.x 0
  | n + 1 => Fin.lastCases (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))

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

/-! ## Tower descriptors -/

/-- One step over level `n`. `log 0` is rejected by construction. -/
inductive Step (n : ℕ) where
  | log (u : Lvl n) (hu : u ≠ 0)
  | exp (b : Lvl n)

/-- **S10.** A tower descriptor with `n` steps over `ℚ(x)`. -/
inductive Tower : ℕ → Type where
  | base : Tower 0
  | snoc {n : ℕ} (T : Tower n) (s : Step n) : Tower (n + 1)

/-- **S11.** The derivation of a tower on its top level: `x′ = 1`; for `log u`,
`t′ = u′/u`; for `exp b`, `t′ = b′·t`. -/
def Tower.D : {n : ℕ} → Tower n → Derivation ℤ (Lvl n) (Lvl n)
  | 0, .base =>
    letI : Differential ℚ := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C 1)
  | _, .snoc T (.log u _) =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))
  | _, .snoc T (.exp b) =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)

/-- Every step is a logarithm (class A, ADR 0005 D7). -/
def Tower.IsLogTower : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc _ (.exp _) => False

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
