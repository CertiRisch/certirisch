import Risch.TB.NL.LevelPure
import Risch.Tower.Realization

/-!
# The nested purity argument over all levels of the model (ADR 0063 step 2)

`MO F n` is iterated `RatFunc` over `F`. Data per level (`LD`): monic polynomials `Pⱼ` over the
level below with exponents `aⱼ`, and an exponent `e` of the level variable. If
`Yᴺ = γ · Π_levels (Xᵉ · Π Pⱼ^{aⱼ})` (`prodD`), then at every level and every monic irreducible
`q`: `N ∣ e·cnt_q(X) + Σ aⱼ·cnt_q(Pⱼ)` (`nest_pure`). This generalizes `TB.L5.mo_pure` and
`l5_model`'s per-root statement to pieces at every level (ADR 0063 §9.6, the S2-S4 proof).
-/

open Polynomial

namespace Risch.TB.NL

universe u

/-- One level's data over the field `B` below it. -/
structure LD (B : Type u) [Field B] where
  k : ℕ
  P : Fin k → B[X]
  a : Fin k → ℤ
  e : ℤ

variable {B : Type u} [Field B]

/-- The level's product `Xᵉ · Π Pⱼ^{aⱼ}`. -/
noncomputable def LD.val (d : LD B) : RatFunc B :=
  (algebraMap B[X] (RatFunc B) X) ^ d.e * ∏ j, (algebraMap B[X] (RatFunc B) (d.P j)) ^ d.a j

/-- The level's divisibility conclusion. -/
def LD.cond [DecidableEq B] (N : ℕ) (d : LD B) : Prop :=
  ∀ q : B[X], Irreducible q → q.Monic → (N : ℤ) ∣ d.e * cnt q X + ∑ j, d.a j * cnt q (d.P j)

/-- The level's pieces are monic. -/
def LD.Mon (d : LD B) : Prop := ∀ j, (d.P j).Monic

theorem LD.val_ne_zero {d : LD B} (h : d.Mon) : d.val ≠ 0 := by
  have hinj := RatFunc.algebraMap_injective B
  exact mul_ne_zero (zpow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr X_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr (h j).ne_zero))

variable (F : Type u) [Field F] [CharZero F]

/-- Data for the levels `0, …, n` of `MO F n`. -/
def LevD : ℕ → Type u
  | 0 => LD F
  | n + 1 => LevD n × LD (MO F n)

variable {F}

/-- The product over all levels, in `MO F n`. -/
noncomputable def prodD : (n : ℕ) → LevD F n → MO F n
  | 0, d => LD.val (B := F) d
  | n + 1, (D, d) => RatFunc.C (prodD n D) * LD.val (B := MO F n) d

/-- Every level's pieces are monic. -/
def MonD : (n : ℕ) → LevD F n → Prop
  | 0, d => LD.Mon (B := F) d
  | n + 1, (D, d) => MonD n D ∧ LD.Mon (B := MO F n) d

open Classical in
/-- Every level's divisibility conclusion. -/
def CondD (N : ℕ) : (n : ℕ) → LevD F n → Prop
  | 0, d => LD.cond (B := F) N d
  | n + 1, (D, d) => CondD N n D ∧ LD.cond (B := MO F n) N d

theorem prodD_ne_zero : ∀ (n : ℕ) (D : LevD F n), MonD n D → prodD n D ≠ 0
  | 0, d, h => LD.val_ne_zero (B := F) h
  | n + 1, (D, d), ⟨h1, h2⟩ => by
    show (RatFunc.C (prodD n D) * LD.val (B := MO F n) d : RatFunc (MO F n)) ≠ 0
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (prodD_ne_zero n D h1))
      (LD.val_ne_zero (B := MO F n) h2)

open Classical in
/-- **Nested purity.** -/
theorem nest_pure {N : ℕ} (hN : N ≠ 0) : ∀ (n : ℕ) (D : LevD F n) (γ : MO F n), MonD n D →
    (∃ c : F, c ≠ 0 ∧ γ = algebraMap F (MO F n) c) → ∀ Y : MO F n, Y ^ N = γ * prodD n D → CondD N n D
  | 0, d, γ, hm, ⟨c, hc, hγ⟩, Y, h => by
    refine (level_pure (B := F) hN d.P hm d.a d.e hc (show RatFunc F from Y) ?_).1
    have h' : (show RatFunc F from Y) ^ N =
        (show RatFunc F from algebraMap F (MO F 0) c) * LD.val (B := F) d := by
      rw [← hγ]; exact h
    rw [h']
    show RatFunc.C c * LD.val (B := F) d = _
    unfold LD.val; ring
  | n + 1, (D, d), γ, ⟨hm1, hm2⟩, ⟨c, hc, hγ⟩, Y, h => by
    have hA : (algebraMap F (MO F n) c) * prodD n D ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (prodD_ne_zero n D hm1)
    obtain ⟨h1, a', ha'⟩ := level_pure (B := MO F n) hN d.P hm2 d.a d.e hA
      (show RatFunc (MO F n) from Y) (by
      have h' : (show RatFunc (MO F n) from Y) ^ N =
          (show RatFunc (MO F n) from algebraMap F (MO F (n + 1)) c) *
            (RatFunc.C (prodD n D) * LD.val (B := MO F n) d) := by
        rw [← hγ]; exact h
      rw [h']
      show RatFunc.C (algebraMap F (MO F n) c) * (RatFunc.C (prodD n D) * LD.val (B := MO F n) d) = _
      unfold LD.val
      rw [map_mul]
      ring)
    exact ⟨nest_pure hN n D _ hm1 ⟨c, hc, rfl⟩ a' ha', h1⟩

end Risch.TB.NL
