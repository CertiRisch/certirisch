import Risch.G0.Source

/-!
# G0-Q: realizations of the stored tower (ADR 0009, stage S4, the tower part)

Two general facts about a v1 tower `T` and a ring hom `ρ : Lvl k →+* L` into a differential
field, neither specific to G0-Q:
* `deriv_of_steps`: if `ρ x` has derivative `1` and each generator satisfies its step's equation
  (`StepHolds`, stated with the step's stored argument), then `ρ ∘ T.D = D ∘ ρ`. By induction on
  the tower, and at each level by `Risch.deriv_eq_of_adjoin` on the generators (`Lvl.adjoin_gens`).
* `steps_of_deriv`: the converse.
-/

universe u

namespace Risch.G0

open scoped Differential

/-! ## Bookkeeping: `argsTop`, `genVal`, `from0` -/

lemma argsTop_length : {k : ℕ} → (T : Tower k) → (argsTop T).length = k
  | 0, .base => rfl
  | _, .snoc T (.log _ _) => by simp [argsTop, argsTop_length T]
  | _, .snoc T (.exp _) => by simp [argsTop, argsTop_length T]

/-- The step-`i` entry of `argsTop` one level up. -/
lemma argsTop_snoc_lt {k : ℕ} (T : Tower k) (s : Step k) {i : ℕ} {p : StepKind × Lvl k}
    (h : (argsTop T)[i]? = some p) : (argsTop (T.snoc s))[i]? = some (p.1, Lvl.up p.2) := by
  have hi : i < (argsTop T).length := (List.getElem?_eq_some_iff.1 h).1
  cases s <;>
  · simp only [argsTop]
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, h]
    rfl

/-- The last entry of `argsTop`. -/
lemma argsTop_snoc_last {k : ℕ} (T : Tower k) (s : Step k) :
    (argsTop (T.snoc s))[k]? = some (match s with
      | .log u _ => (StepKind.log, Lvl.up u)
      | .exp b => (StepKind.exp, Lvl.up b)) := by
  cases s <;>
  · simp only [argsTop]
    rw [List.getElem?_append_right (by simp [argsTop_length T])]
    simp [argsTop_length T]

lemma genVal_up {k : ℕ} {L : Type u} [Field L] (ρ : Lvl (k + 1) →+* L) {i : ℕ} (hi : i < k) :
    genVal (ρ.comp Lvl.up) i = genVal ρ i := by
  unfold genVal
  split_ifs with h1 h2 <;> try omega
  have : (⟨i + 1, h2⟩ : Fin (k + 2)) = Fin.castSucc ⟨i + 1, h1⟩ := rfl
  rw [this, Lvl.gens_castSucc]
  rfl

lemma genVal_last {k : ℕ} {L : Type u} [Field L] (ρ : Lvl (k + 1) →+* L) :
    genVal ρ k = ρ (Lvl.t k) := by
  unfold genVal
  split_ifs with h1 <;> try omega
  have : (⟨k + 1, h1⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  rw [this, Lvl.gens_last]

lemma from0_x : (m : ℕ) → from0 m (Lvl.x 0) = Lvl.x m
  | 0 => rfl
  | m + 1 => by
    change Lvl.up (from0 m (Lvl.x 0)) = Lvl.x (m + 1)
    rw [from0_x m]; rfl

/-- `T.D` on level 0 is the base derivation. -/
lemma D_from0 : {m : ℕ} → (T : Tower m) → (a : Lvl 0) → T.D (from0 m a) = from0 m (Tower.base.D a)
  | 0, .base, _ => rfl
  | _ + 1, .snoc T s, a => by
    change (T.snoc s).D (Lvl.up (from0 _ a)) = Lvl.up (from0 _ (Tower.base.D a))
    rw [Tower.D_up, D_from0 T a]

lemma from0_injective : (m : ℕ) → Function.Injective (from0 m)
  | 0 => fun _ _ h => h
  | m + 1 => fun _ _ h => from0_injective m (Lvl.up_injective h)

/-! ## The step equations -/

variable {L : Type u} [Field L] [Differential L]

/-- Generator `i` satisfies the equation of its step, given as `(kind, stored argument)`. -/
def StepHolds {k : ℕ} (ρ : Lvl k →+* L) (i : ℕ) (p : StepKind × Lvl k) : Prop :=
  match p.1 with
  | .log => (genVal ρ i)′ = Differential.logDeriv (ρ p.2)
  | .exp => (genVal ρ i)′ = (ρ p.2)′ * genVal ρ i

/-- **The tower's derivation from the generators' equations.** -/
theorem deriv_of_steps [CharZero L] : {k : ℕ} → (T : Tower k) → (ρ : Lvl k →+* L) →
    (ρ (Lvl.x k))′ = 1 → (∀ i p, (argsTop T)[i]? = some p → StepHolds ρ i p) →
    ∀ a, ρ (T.D a) = (ρ a)′
  | 0, .base, ρ, hx, _ => by
    have := deriv_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0) ρ (fun a => ρ (Tower.base.D a))
      (fun a => (ρ a)′)
      (fun a b => by simp) (fun a b => by simp [Derivation.leibniz])
      (fun a b => by simp) (fun a b => by simp [Derivation.leibniz])
      (fun q => by rw [eq_ratCast, derivation_ratCast, map_zero])
      (fun q => by rw [eq_ratCast, map_ratCast, derivation_ratCast])
      (by rintro _ ⟨i, rfl⟩; simpa [Lvl.gens, LvlK.gens] using hx.symm)
    exact congrFun this
  | k + 1, .snoc T s, ρ, hx, hs => by
    have ih := deriv_of_steps T (ρ.comp Lvl.up) hx (fun i p hp => by
      have hi : i < k := by
        have := (List.getElem?_eq_some_iff.1 hp).1; rwa [argsTop_length] at this
      have h := hs i _ (argsTop_snoc_lt T s hp)
      unfold StepHolds at h ⊢
      rw [genVal_up ρ hi]
      exact h)
    have ih' : ∀ a, ρ (Lvl.up (T.D a)) = (ρ (Lvl.up a))′ := ih
    have := deriv_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens (k + 1)) ρ
      (fun a => ρ ((T.snoc s).D a)) (fun a => (ρ a)′)
      (fun a b => by simp) (fun a b => by simp [Derivation.leibniz])
      (fun a b => by simp) (fun a b => by simp [Derivation.leibniz])
      (fun q => by rw [eq_ratCast, derivation_ratCast, map_zero])
      (fun q => by rw [eq_ratCast, map_ratCast, derivation_ratCast])
      (by
        rintro _ ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last =>
          rw [Lvl.gens_last]
          have h := hs k _ (argsTop_snoc_last T s)
          unfold StepHolds at h
          rw [genVal_last] at h
          cases s with
          | log u hu =>
            simp only at h ⊢
            rw [h, Tower.D_log_t, map_div₀, map_div₀, ih']
            rfl
          | exp b =>
            simp only at h ⊢
            rw [h, Tower.D_exp_t, map_mul, ih']
        | cast i =>
          rw [Lvl.gens_castSucc]
          rw [Tower.D_up, ih'])
    exact congrFun this

/-- **The converse:** in a realization of the tower, each generator satisfies its step's
equation. -/
theorem steps_of_deriv : {k : ℕ} → (T : Tower k) → (ρ : Lvl k →+* L) →
    (∀ a, ρ (T.D a) = (ρ a)′) → ∀ i p, (argsTop T)[i]? = some p → StepHolds ρ i p
  | 0, .base, _, _, i, p, hp => by simp [argsTop] at hp
  | k + 1, .snoc T s, ρ, hρ, i, p, hp => by
    have hρ' : ∀ a, (ρ.comp Lvl.up) (T.D a) = ((ρ.comp Lvl.up) a)′ := fun a => by
      simp only [RingHom.comp_apply]; rw [← hρ, Tower.D_up]
    have hlen := (List.getElem?_eq_some_iff.1 hp).1
    rw [argsTop_length] at hlen
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlen with hi | rfl
    · obtain ⟨p', hp'⟩ : ∃ p', (argsTop T)[i]? = some p' :=
        Option.isSome_iff_exists.1 (by simp [argsTop_length T, hi])
      have := steps_of_deriv T _ hρ' i p' hp'
      rw [argsTop_snoc_lt T s hp', Option.some.injEq] at hp
      subst hp
      unfold StepHolds at this ⊢
      rw [← genVal_up ρ hi]
      exact this
    · rw [argsTop_snoc_last, Option.some.injEq] at hp
      subst hp
      unfold StepHolds
      rw [genVal_last, ← hρ]
      cases s with
      | log u hu =>
        simp only
        rw [Tower.D_log_t, map_div₀, map_div₀, ← Tower.D_up T (.log u hu), hρ]
        rfl
      | exp b =>
        simp only
        rw [Tower.D_exp_t, map_mul, ← Tower.D_up T (.exp b), hρ]

end Risch.G0
