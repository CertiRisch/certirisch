import Risch.Spec.Tower.Level
import Risch.Tower.ModelOver
import Risch.B1.Comb
import Risch.Run.S14
import Risch.Run.Question
import Risch.DifferentialAlgebra.Elementary

/-!
# The integrator's transcendental core (S1): the level's question classes

E3: the questions about a level (`li`, `rde` by ℚ-log data, `int`, `pld`), their answers (with the
semantic no), pessimistic assumptions over every model, meanings and checkers, `levelClass`; the
composed class `Comp T` (E5's class part); `pld_okComplete`.

ADR 0036 (signed off by the lead 2026-11-16, draft v3), Appendix A, moved into the library at M1.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

universe u

/-! ## E3: the level's question classes (ADR 0034 §6.1's O2, O3, O4, O5; amended in v3, re-review M1) -/

/-- **E3a.** The questions about level `n`: limited integration (O3), the Risch DE (O4, its `m = 1`
form; the parametric form is the build's), integration (O2), and the PLD leaf question (O5).
**`rde` is presented by ℚ-log data** (v3): `rde c hs g'` asks `y′ + g·y = g'` for the coefficient
`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`). -/
inductive LQ (n : ℕ) where
  | li (α η : Lvl n)
  | rde (c : Lvl n) (hs : List (ℚ × Lvl n)) (g' : Lvl n)
  | int (a : Lvl n)
  | pld (η α : Lvl n)
  deriving DecidableEq

/-- The `rde` coefficient of a ℚ-log presentation (a zero `hᵢ` contributes `0′/0 = 0`). -/
def rdeCoeff {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) : Lvl n :=
  T.D c + (hs.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

/-- **The presented coefficient has ℚ-log form** (zero arguments dropped). -/
theorem rdeCoeff_qlog {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm (rdeCoeff T c hs) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  refine ⟨c, hs.filter (fun p => p.2 ≠ 0), fun p hp => by simpa using (List.mem_filter.mp hp).2, ?_⟩
  unfold rdeCoeff
  congr 1
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    by_cases hp : p.2 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, ih, map_zero, div_zero, mul_zero, zero_add]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, ih]

/-- **Their answers** (v3). Implemented classes (`li`, `rde`, `int`): `some` a solution, checked; or
`none`, the **semantic no**, meaning `Pess` and NEVER accepted by the checker. The leaf `pld` has
both (a negative is the library oracle's `no`, re-checked by recomputation, D12).
**The passed-through-no rules** (re-review M1):
1. implementations never return `.ans none` (its `chk` is false, so it would be passed through and
   cited); their negatives stay explicit `.no` under `ImplSound`;
2. trees and continuations treat a passed-through semantic no (`some none`, from a correct
   strategy) as negative, as they treat `none` (see `spec`). -/
abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
  | .li _ _ => Option (Lvl n × Lvl n)
  | .rde _ _ _ => Option (Lvl n)
  | .int a => Option (TowerIntegralCert T a)
  | .pld _ _ => ExpLogDerivAns (Lvl n)

/-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
model `MO C n` (no realization appears). `pld` is in the tower's own data. -/
def LPess {n : ℕ} (T : Tower n) : LQ n → Prop
  | .li α η => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η
  | .rde c hs g' => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n (rdeCoeff T c hs) * y = emb C n g'
  | .int a => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α

/-- **E3b. Meanings** (ADR 0034 §6.3: positive meanings stated before any completeness claim, in
the tower's own data, exactly what the checkers decide; `checkTowerIntegral_sound_gen` carries
`int`'s to every realization). The semantic no means `Pess` (v3). -/
def LOk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Prop
  | .li α η, some (b, c) => T.D c = 0 ∧ α = T.D b + c * η
  | .rde c hs g', some y => T.D y + rdeCoeff T c hs * y = g'
  | .int a, some c => checkTowerIntegral T a c = true
  | .li α η, none => LPess.{u} T (.li α η)
  | .rde c hs g', none => LPess.{u} T (.rde c hs g')
  | .int a, none => LPess.{u} T (.int a)
  | .pld η α, .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | .pld η α, .no => IsRegularTower T →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α)
  | .pld _ _, .undecided => False

def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
  | .li α η, some (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
  | .rde c hs g', some y => decide (T.D y + rdeCoeff T c hs * y = g')
  | .int a, some c => checkTowerIntegral T a c
  | .li _ _, none => false
  | .rde _ _ _, none => false
  | .int _, none => false
  | .pld η α, .yes m z => decide (z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z)
  | .pld η α, .no => match combFam T η α with | .no => true | _ => false
  | .pld _ _, .undecided => false

/-- **E3d.** The level's question class. -/
def levelClass {n : ℕ} (T : Tower n) : Problems where
  Q := LQ n
  A := LA T
  Ok := LOk.{u} T
  chk := LChk T
  chk_sound := by
    intro q a h
    cases q with
    | li α η =>
      rcases a with _ | ⟨b, c⟩
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | rde c hs g' =>
      rcases a with _ | y
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | int x =>
      rcases a with _ | c
      · cases h
      · exact h
    | pld η α =>
      cases a with
      | yes m z => simp only [LChk, decide_eq_true_eq] at h; exact h
      | no =>
        intro hreg hη
        have hc := combFam_correct T hreg η α hη
        dsimp only at hc
        cases hcf : combFam T η α with
        | no => rw [hcf] at hc; exact hc
        | yes m z => simp [LChk, hcf] at h
        | undecided => simp [LChk, hcf] at h
      | undecided => cases h
  Pess := LPess.{u} T

/-- Checker soundness, as a named lemma (`levelClass`'s field). -/
theorem LChk_sound {n : ℕ} (T : Tower n) (q : LQ n) (a : LA T q) (h : LChk T q a = true) :
    LOk.{0} T q a :=
  (levelClass.{0} T).chk_sound q a h

/-- The empty class (below level 0). -/
def emptyClass : Problems where
  Q := Empty
  A := fun e => e.elim
  Ok := fun e => e.elim
  chk := fun e => e.elim
  chk_sound := fun e => e.elim
  Pess := fun e => e.elim

/-- **E5a.** Everything below level `n`: every lower level's class, nested by `Problems.plus`. -/
def CompBelow : {n : ℕ} → Tower n → Problems
  | 0, .base => emptyClass
  | _, .snoc T _ => Problems.plus (CompBelow T) (levelClass.{u} T)

/-- **E5c. The composed class** of `T` (ADR 0034 §4.1's `Comp T`): citations range over it. -/
abbrev Comp {n : ℕ} (T : Tower n) : Problems := Problems.plus (CompBelow.{u} T) (levelClass.{u} T)

/-- The leaf hypothesis of S27 holds: every `pld` question has a true answer (excluded middle). -/
theorem pld_okComplete {m : ℕ} (T' : Tower m) (η α : Lvl m) :
    ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a := by
  classical
  let _ : Differential (Lvl m) := ⟨T'.D⟩
  by_cases h : IsExpLogDerivElt η α
  · obtain ⟨k, z, hz, he⟩ := h
    exact ⟨.yes k z, hz, he⟩
  · exact ⟨.no, fun _ _ => h⟩

end Risch.S1
