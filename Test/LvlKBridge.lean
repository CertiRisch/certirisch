import Risch.Structure.Check
import Risch.Run.Question
import Risch.Tower.ModelOver

/-!
# ADR 0012 Part R: the meaning bridge (S1; Appendix C)

Verbatim copies of the pre-S1 definitions under `Risch.Old`, and proofs that the generic
definitions at `K = ℚ` agree with them:

* levels: `Old.levelData` (today's body) and `levelDataK ℚ n = Old.levelData n` for every `n`;
* towers: `Old.Step`, `Old.Tower`, `Old.Tower.D` (today's bodies, over `Lvl`), a transport
  `Old.Tower.toNew : Old.Tower n → Tower n`, and for **every** tower
  `(toNew T).D = Old.Tower.D T`;
* ADR 0006's D1 bodies (`theta`, `rad`, `w`), `IsLogTower`, `IsLogBelowExp` and `prefix`: the
  same, through the transport;
* P11b's model derivation `MD` (adopted from the re-review), through the transport;
* `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens`: equal for every `n`.

The copies are over today's `Lvl` (the new one, `LvlK ℚ`), not over `Old.levelData`'s carrier:
"today's object" is the composition of `levelDataK_eq` (the levels) with the transport (the
towers), which is argued in ADR 0012 Part R, not proved. Every other `Tower`-recursive definition
(the run: `runUW`, `drvs`, `logDeriv3`, `checkTower`, …) is covered by Part R's structural
argument, not by this file.
-/

namespace Risch.Old

open Risch
open scoped Differential

/-- Today's `levelData`, verbatim. -/
def levelData : ℕ → LevelData
  | 0 => ⟨Frac ℚ⟩
  | n + 1 =>
    letI := (levelData n).field
    letI := (levelData n).deq
    letI := (levelData n).charZero
    ⟨Frac (levelData n).carrier⟩

theorem levelDataK_eq : ∀ n, levelDataK ℚ n = Old.levelData n
  | 0 => rfl
  | n + 1 => by
    have h := levelDataK_eq n
    show (letI := (levelDataK ℚ n).field; letI := (levelDataK ℚ n).deq
          letI := (levelDataK ℚ n).charZero; (⟨Frac (levelDataK ℚ n).carrier⟩ : LevelData)) = _
    rw [h]; rfl

example : levelDataK ℚ 3 = Old.levelData 3 := rfl

/-- Today's `Step`, verbatim (over today's `Lvl`, which R1 relates to `Old.levelData`). -/
inductive Step (n : ℕ) where
  | log (u : Lvl n) (hu : u ≠ 0)
  | exp (b : Lvl n)

/-- Today's `Tower`, verbatim. -/
inductive Tower : ℕ → Type where
  | base : Tower 0
  | snoc {n : ℕ} (T : Tower n) (s : Step n) : Tower (n + 1)

/-- Today's `Tower.D`, verbatim. -/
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

/-- Today's `Tower.IsLogTower`, verbatim. -/
def Tower.IsLogTower : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc _ (.exp _) => False

/-- ADR 0006 D1, verbatim. -/
def Tower.theta : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up b) fun i => Lvl.up (T.theta i)

/-- ADR 0006 D1, verbatim. -/
def Tower.rad : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up u) fun i => Lvl.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.rad i)

/-- ADR 0006 D1, verbatim. -/
def Tower.w : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up (T.D u / u)) fun i => Lvl.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up (T.D b)) fun i => Lvl.up (T.w i)

/-- `Run/Question.lean`'s `IsLogBelowExp`, verbatim. -/
def Tower.IsLogBelowExp : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc T (.exp _) => T.IsLogBelowExp

/-- `Run/Question.lean`'s `prefix`, verbatim. -/
def Tower.prefix : {n : ℕ} → Tower n → (j : ℕ) → j ≤ n → Tower j
  | 0, .base, j, h => (Nat.le_zero.mp h) ▸ .base
  | n + 1, .snoc T s, j, h => if hj : j = n + 1 then hj ▸ .snoc T s else T.prefix j (by omega)

/-! ## The transport -/

def Step.toNew {n : ℕ} : Step n → Risch.Step n
  | .log u hu => .log u hu
  | .exp b => .exp b

def Tower.toNew : {n : ℕ} → Tower n → Risch.Tower n
  | 0, .base => .base
  | _, .snoc T s => .snoc T.toNew s.toNew

theorem Tower.toNew_injective {n : ℕ} : Function.Injective (Tower.toNew (n := n)) := by
  intro T₁ T₂ h
  induction T₁ with
  | base => cases T₂; rfl
  | snoc T₁ s₁ ih =>
    cases T₂ with
    | snoc T₂ s₂ =>
      simp only [Tower.toNew, Risch.Tower.snoc] at h
      injection h with _ hT hs
      have := ih hT; subst this
      cases s₁ <;> cases s₂ <;> simp_all [Step.toNew, Risch.Step.log, Risch.Step.exp]

def Tower.ofNew : {n : ℕ} → Risch.Tower n → Tower n
  | 0, .base => .base
  | _, .snoc T (.log u hu) => .snoc (Tower.ofNew T) (.log u hu)
  | _, .snoc T (.exp b) => .snoc (Tower.ofNew T) (.exp b)

theorem Tower.toNew_ofNew : ∀ {n : ℕ} (T : Risch.Tower n), (Tower.ofNew T).toNew = T
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    simp only [Tower.ofNew, Tower.toNew, Step.toNew, Tower.toNew_ofNew T]
  | _, .snoc T (.exp b) => by
    simp only [Tower.ofNew, Tower.toNew, Step.toNew, Tower.toNew_ofNew T]

/-- **Every new tower is a transported old one** (so the statements below cover every tower). -/
theorem Tower.toNew_surjective {n : ℕ} : Function.Surjective (Tower.toNew (n := n)) :=
  fun T => ⟨Tower.ofNew T, Tower.toNew_ofNew T⟩

/-! ## The bridge, for every tower -/

theorem Tower.D_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.D = T.D
  | 0, .base => rfl
  | n + 1, .snoc T (.log u hu) => by
    have ih : T.toNew.D = T.D := Tower.D_toNew T
    have key : ∀ D₁ D₂ : Derivation ℤ (Lvl n) (Lvl n), D₁ = D₂ →
        (letI : Differential (Lvl n) := ⟨D₁⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₁ u / u))) =
        (letI : Differential (Lvl n) := ⟨D₂⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₂ u / u))) := by
      rintro _ _ rfl; rfl
    exact key _ _ ih
  | n + 1, .snoc T (.exp b) => by
    have ih : T.toNew.D = T.D := Tower.D_toNew T
    have key : ∀ D₁ D₂ : Derivation ℤ (Lvl n) (Lvl n), D₁ = D₂ →
        (letI : Differential (Lvl n) := ⟨D₁⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₁ b) * CompPoly.CPolynomial.X)) =
        (letI : Differential (Lvl n) := ⟨D₂⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₂ b) * CompPoly.CPolynomial.X)) := by
      rintro _ _ rfl; rfl
    exact key _ _ ih

theorem Tower.theta_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.theta = T.theta
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.theta_toNew T
    show Risch.Tower.theta (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.theta, Tower.theta, ih]
  | _, .snoc T (.exp b) => by
    have ih := Tower.theta_toNew T
    show Risch.Tower.theta (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.theta, Tower.theta, ih]

theorem Tower.rad_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.rad = T.rad
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.rad_toNew T
    show Risch.Tower.rad (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.rad, Tower.rad, ih]
  | _, .snoc T (.exp b) => by
    have ih := Tower.rad_toNew T
    show Risch.Tower.rad (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.rad, Tower.rad, ih]

theorem Tower.w_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.w = T.w
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.w_toNew T
    have hD := Tower.D_toNew T
    show Risch.Tower.w (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.w, Tower.w, ih, hD]
  | _, .snoc T (.exp b) => by
    have ih := Tower.w_toNew T
    have hD := Tower.D_toNew T
    show Risch.Tower.w (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.w, Tower.w, ih, hD]

theorem Tower.isLogTower_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.IsLogTower ↔ T.IsLogTower
  | 0, .base => Iff.rfl
  | _, .snoc T (.log u hu) => Tower.isLogTower_toNew T
  | _, .snoc T (.exp b) => Iff.rfl

theorem Tower.isLogBelowExp_toNew : ∀ {n : ℕ} (T : Tower n),
    T.toNew.IsLogBelowExp ↔ T.IsLogBelowExp
  | 0, .base => Iff.rfl
  | _, .snoc T (.log u hu) => Tower.isLogTower_toNew T
  | _, .snoc T (.exp b) => Tower.isLogBelowExp_toNew T

theorem Tower.prefix_toNew : ∀ {n : ℕ} (T : Tower n) (j : ℕ) (h : j ≤ n),
    T.toNew.prefix j h = (T.prefix j h).toNew
  | 0, .base, j, h => by
    obtain rfl := Nat.le_zero.mp h; rfl
  | n + 1, .snoc T s, j, h => by
    by_cases hj : j = n + 1
    · subst hj; simp [Risch.Tower.prefix, TowerK.prefix, Tower.prefix, Tower.toNew]
    · simp only [Tower.toNew, Risch.Tower.prefix, TowerK.prefix, Tower.prefix, hj, dite_false]
      exact Tower.prefix_toNew T j _

/-! ## Negative controls: the bridge distinguishes towers -/

private def u1 : Lvl 0 := Lvl.x 0
private theorem u1_ne : u1 ≠ 0 := Lvl.x_ne_zero 0

/-- The log tower's `D` is not the exp tower's on `t` (so `D_toNew` is not about a constant). -/
example : (Tower.snoc .base (.log u1 u1_ne)).toNew.D (Lvl.t 0) ≠
    (Tower.snoc .base (.exp u1)).toNew.D (Lvl.t 0) := by
  rw [Tower.D_toNew, Tower.D_toNew]
  simp only [Tower.D]
  decide +kernel

/-! ## `MD`, P11b's model derivation (re-review M-1)

Adopted from the re-review's `probe/BridgeMD.lean` (independent reviewer, 2026-11-10), unchanged
except for this heading. -/

section MDbridge
variable (F : Type) [Field F] [CharZero F]

/-- `ModelOver.lean`'s `MD`, verbatim (over today's `MO`, `emb`). -/
noncomputable def Tower.MD : {n : ℕ} → Tower n → Derivation ℤ (MO F n) (MO F n)
  | 0, .base =>
    letI : Differential F := ⟨0⟩
    monomialDerivation (1 : RatFunc F)
  | n + 1, .snoc T (.log u _) =>
    letI : Differential (MO F n) := ⟨Tower.MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D u / u)))
  | n + 1, .snoc T (.exp b) =>
    letI : Differential (MO F n) := ⟨Tower.MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D b)) * RatFunc.X)

theorem Tower.MD_toNew : ∀ {n : ℕ} (T : Tower n), Risch.MD F T.toNew = Tower.MD F T
  | 0, .base => rfl
  | n + 1, .snoc T (.log u hu) => by
    have ih := Tower.MD_toNew T
    have hD := Tower.D_toNew T
    have key : ∀ (D₁ D₂ : Derivation ℤ (MO F n) (MO F n)) (E₁ E₂ : Derivation ℤ (Lvl n) (Lvl n)),
        D₁ = D₂ → E₁ = E₂ →
        (letI : Differential (MO F n) := ⟨D₁⟩
         monomialDerivation (RatFunc.C (emb F n (E₁ u / u)))) =
        (letI : Differential (MO F n) := ⟨D₂⟩
         monomialDerivation (RatFunc.C (emb F n (E₂ u / u)))) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact key _ _ _ _ ih hD
  | n + 1, .snoc T (.exp b) => by
    have ih := Tower.MD_toNew T
    have hD := Tower.D_toNew T
    have key : ∀ (D₁ D₂ : Derivation ℤ (MO F n) (MO F n)) (E₁ E₂ : Derivation ℤ (Lvl n) (Lvl n)),
        D₁ = D₂ → E₁ = E₂ →
        (letI : Differential (MO F n) := ⟨D₁⟩
         monomialDerivation (RatFunc.C (emb F n (E₁ b)) * RatFunc.X)) =
        (letI : Differential (MO F n) := ⟨D₂⟩
         monomialDerivation (RatFunc.C (emb F n (E₂ b)) * RatFunc.X)) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact key _ _ _ _ ih hD
end MDbridge

/-! ## `Lvl`'s helpers (re-review M-1)

Today's bodies, verbatim, after the negative controls above so that the earlier copies keep
referring to `Risch.Lvl.*` exactly as before. -/

/-- Today's `Lvl.up`, verbatim. -/
def Lvl.up {n : ℕ} : Lvl n →+* Lvl (n + 1) := Frac.C

/-- Today's `Lvl.x`, verbatim. -/
def Lvl.x : (n : ℕ) → Lvl n
  | 0 => Frac.X
  | n + 1 => Lvl.up (Lvl.x n)

/-- Today's `Lvl.t`, verbatim. -/
def Lvl.t (n : ℕ) : Lvl (n + 1) := Frac.X

/-- Today's `Lvl.gens`, verbatim. -/
def Lvl.gens : (n : ℕ) → Fin (n + 1) → Lvl n
  | 0 => fun _ => Lvl.x 0
  | n + 1 => Fin.lastCases (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))

theorem Lvl.up_eq {n : ℕ} : (Risch.Lvl.up : Risch.Lvl n →+* Risch.Lvl (n + 1)) = Lvl.up := rfl

theorem Lvl.t_eq (n : ℕ) : Risch.Lvl.t n = Lvl.t n := rfl

theorem Lvl.x_eq : ∀ n, Risch.Lvl.x n = Lvl.x n
  | 0 => rfl
  | n + 1 => by
    show Risch.Lvl.up (Risch.Lvl.x n) = Lvl.up (Lvl.x n)
    rw [Lvl.x_eq n]; rfl

theorem Lvl.gens_eq : ∀ n, Risch.Lvl.gens n = Lvl.gens n
  | 0 => funext fun _ => Lvl.x_eq 0
  | n + 1 => by
    show Fin.lastCases (motive := fun _ => Risch.Lvl (n + 1)) (Risch.Lvl.t n)
        (fun i => Risch.Lvl.up (Risch.Lvl.gens n i)) =
      Fin.lastCases (motive := fun _ => Risch.Lvl (n + 1)) (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))
    rw [Lvl.gens_eq n]; rfl

end Risch.Old
