import Risch.P11b.Spec.CoreChain
import Risch.P11b.Spec.PrimFront

/-!
# P11b: where the drivers' questions come from (toward S3, S4, S7)

For a predicate `P` on questions: if every question the level below returns satisfies `P`, so
does every question of `coreG` (the rounds only collect the level below's questions), of
`viaWeak`, of `intLimFrom` and of `liFromParam`.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  (P : Q → Prop)

/-- The level below's questions satisfy `P`. -/
def BelowQs (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) : Prop :=
  ∀ b' M rhs a qs, below b' M rhs = some (a, qs) → ∀ q ∈ qs, P q

theorem expRounds_qs (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : BelowQs P below) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), expRounds η₀ b₀ below j S = some (S', qs) →
      ∀ q ∈ qs, P q
  | 0, S, S', qs, h => by
    simp only [expRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | j + 1, S, S', qs, h => by
    simp only [expRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb _ _ _ _ _ ha q hq
    · exact expRounds_qs η₀ b₀ below hb j _ S'' r hrest q hq

theorem primRounds_qs (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : BelowQs P below) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), primRounds η₀ b₀ below j S = some (S', qs) →
      ∀ q ∈ qs, P q
  | 0, S, S', qs, h => by
    simp only [primRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | j + 1, S, S', qs, h => by
    simp only [primRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb _ _ _ _ _ ha q hq
    · exact primRounds_qs η₀ b₀ below hb j _ S'' r hrest q hq

/-- **`coreG`'s questions are the level below's.** -/
theorem coreG_qs (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : BelowQs P below) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (a : ParamRdeAns (Frac K) m) (qs : List Q) (h : coreG κ η₀ below f g ci = some (a, qs)) :
    ∀ q ∈ qs, P q := by
  obtain ⟨-, -, -, -, S, hR, -⟩ := coreG_eq_some κ η₀ ci below f g a qs h
  unfold cRounds at hR
  split_ifs at hR
  · cases hR; simp
  · cases hR; simp
  · cases κ with
    | exp => exact expRounds_qs P η₀ _ below hb _ _ S qs hR
    | prim => exact primRounds_qs P η₀ _ below hb _ _ S qs hR

/-- `viaWeak` passes the inner driver's questions through. -/
theorem viaWeak_qs (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K) a qs, solve f' g' = some (a, qs) →
      ∀ q ∈ qs, P q)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  obtain ⟨a₀, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := viaWeak_questions tp q solve f g a qs h
  · exact hs _ _ _ _ _ h1
  · exact hs _ _ _ _ _ h1

/-- `intLimFrom`'s questions are LimitedIntegrate's. -/
theorem intLimFrom_qs (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β r qs, li α β = some (r, qs) → ∀ q ∈ qs, P q) (α η₀ : K) (ans : IntLimAns K)
    (qs : List Q) (h : intLimFrom li α η₀ = some (ans, qs)) : ∀ q ∈ qs, P q := by
  unfold intLimFrom at h
  split at h
  · rename_i z c qs' hl
    split at h
    · split_ifs at h
      · cases h; simp
      · cases h; exact hli _ _ _ _ hl
    · cases h; exact hli _ _ _ _ hl
  · rename_i qs' hl
    cases h; exact hli _ _ _ _ hl
  · cases h
  · cases h

/-- **`paramPrimX0`'s questions** are LimitedIntegrate's, P9b's or the level below's. -/
theorem paramPrimX0_qs (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β r qs, li α β = some (r, qs) → ∀ q ∈ qs, P q)
    (ld : K → Option (LogDerivAns K × List Q))
    (hld : ∀ α r qs, ld α = some (r, qs) → ∀ q ∈ qs, P q)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : BelowQs P below) (f : Frac K) {m : ℕ} (g : Fin m → Frac K)
    (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  obtain ⟨-, ans1, q1, ansL, qL, ans2, q2, r, h1, hL, h2, hr, -, rfl⟩ :=
    paramPrimX0_eq_some η₀ f g li ld below a qs h
  have hq1 : ∀ q ∈ q1, P q := by
    unfold ppO1 at h1
    split_ifs at h1
    · exact intLimFrom_qs P li hli _ _ _ _ h1
    · cases h1; simp
  have hqL : ∀ q ∈ qL, P q := by
    unfold ppOL at hL
    split_ifs at hL
    · exact hld _ _ _ hL
    · cases hL; simp
  have hq2 : ∀ q ∈ q2, P q := by
    cases ansL with
    | yes z =>
      unfold ppO2 at h2
      dsimp only at h2
      split_ifs at h2
      exact intLimFrom_qs P li hli _ _ _ _ h2
    | no => cases h2; simp
  have hqr := coreG_qs P Kind.prim η₀ below hb f g _ r.1 r.2 hr
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact hq1 q hq
  · exact hqL q hq
  · exact hq2 q hq
  · exact hqr q hq

end Gen

end Risch.P11b
