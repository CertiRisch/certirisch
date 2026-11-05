import Risch.P11b.Exec

/-!
# P11b: the cited questions are the run's own (statements v4, S5a–c, S8c)

The questions a level asks itself are the named computations of `Exec.lean`:
- `viaWeak_questions` (S5b): weak normalization passes the inner driver's questions through;
- `paramExpX_eq` (S5c): `paramExpX` is `paramExpX0` after `viaWeak`, by definition;
- `paramExpX0_questions` (S5a): every question at an exp top is the p.221 question at
  `ExpND.alphaSD`/`ExpND.n0` or the p.229 question at `ExpBD.alphaDB`/`ExpBD.nD0`, left undecided
  by the oracle, or a lift;
- `logDeriv3_exp_questions` (S8c): P9b's question at an exp level cites `ldAlpha0 α`.
-/

namespace Risch.P11b

open Risch Risch.Run Risch.Exp Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

/-- **S5b.** -/
theorem viaWeak_questions {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ a₀, (q = 1 ∧ solve f g = some (a₀, qs)) ∨
      (q ≠ 1 ∧ solve (f - (Run.ofP q)′ / Run.ofP q) (fun i => Run.ofP q * g i) =
        some (a₀, qs)) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  unfold viaWeak at h
  dsimp only at h
  have h0 : ¬ (Run.ofP q : Frac K) = 0 := fun h0 => by simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : q = 1
  · simp only [h1, ↓reduceIte] at h
    exact ⟨a, Or.inl ⟨h1, h⟩⟩
  · simp only [h1, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i a' qs' he
      split_ifs at h with hc
      cases h
      exact ⟨a', Or.inr ⟨h1, he⟩⟩

/-- **What `viaWeak` returning `some` means.** -/
theorem viaWeak_some {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    (Run.ofP q : Frac K) ≠ 0 ∧ ((q = 1 ∧ solve f g = some (a, qs)) ∨
      (q ≠ 1 ∧ ∃ a₀ : ParamRdeAns (Frac K) m,
        solve (f - (Run.ofP q)′ / Run.ofP q) (fun i => Run.ofP q * g i) = some (a₀, qs) ∧
        a = ⟨a₀.r, fun j => a₀.f j / Run.ofP q, a₀.s, a₀.A, fun l => a₀.W l / Run.ofP q⟩ ∧
        ansCheckX f g a = true)) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  unfold viaWeak at h
  dsimp only at h
  have h0 : ¬ (Run.ofP q : Frac K) = 0 := fun h0 => by simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, ↓reduceIte] at h
  refine ⟨h0, ?_⟩
  by_cases h1 : q = 1
  · simp only [h1, ↓reduceIte] at h
    exact Or.inl ⟨h1, h⟩
  · rw [if_neg h1] at h
    split at h
    · cases h
    rename_i a' qs' he
    split_ifs at h with hc
    cases h
    exact Or.inr ⟨h1, a', he, rfl, hc⟩

/-- **S5c.** -/
theorem paramExpX_eq {n : ℕ} (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1)) :
    paramExpX orc T' b0 below f g =
      (letI : Differential (Lvl n) := ⟨T'.D⟩
      viaWeak (CPolynomial.C (T'.D b0) * CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1
        (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i)))
        (ofL f) (fun i => ofL (g i))) := rfl

section ExpTop

variable {n : ℕ} (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n)

theorem sdStage_questions {m : ℕ} (F : ExpND n m) {nS : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : sdStage orc T' b0 F = some (nS, qs)) :
    ∀ q ∈ qs, ∃ α, F.alphaSD = some α ∧ orc T' (T'.D b0) α = .undecided ∧
      q = askAt T' b0 α .pSpecialDenom F.n0 := by
  intro q hq
  unfold sdStage at h
  split at h
  · rename_i α hα
    split at h
    · split_ifs at h; cases h; simp at hq
    · cases h; simp at hq
    · rename_i hu
      cases h
      exact ⟨α, hα, hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq

theorem bdStage_questions {m : ℕ} (E : ExpBD n m) {nD : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : bdStage orc T' b0 E = some (nD, qs)) :
    ∀ q ∈ qs, ∃ α, E.alphaDB = some α ∧ orc T' (T'.D b0) α = .undecided ∧
      q = askAt T' b0 α .pDegreeBound E.nD0 := by
  intro q hq
  unfold bdStage at h
  split at h
  · rename_i α hα
    split at h
    · split_ifs at h; cases h; simp at hq
    · cases h; simp at hq
    · rename_i hu
      cases h
      exact ⟨α, hα, hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq

/-- **S5a.** -/
theorem paramExpX0_questions (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∃ F : ExpND n M, expND T' b0 f g = some F ∧ ∀ q ∈ qs,
      (∃ α, F.alphaSD = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pSpecialDenom F.n0) ∨
      (∃ nS qs₁ α, sdStage orc T' b0 F = some (nS, qs₁) ∧
          (expBD T' b0 F nS).alphaDB = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pDegreeBound (expBD T' b0 F nS).nD0) ∨
      (∃ q₀ : PLDQ T', q = q₀.lift (.exp b0)) := by
  unfold paramExpX0 at h
  split at h
  · cases h
  rename_i F hF
  refine ⟨F, hF, ?_⟩
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.mp h
  cases hr
  intro q hq
  simp only [List.mem_append, List.mem_map] at hq
  rcases hq with (hq | hq) | ⟨q₀, -, rfl⟩
  · exact Or.inl (sdStage_questions orc T' b0 F hsd q hq)
  · obtain ⟨α, h1, h2, h3⟩ := bdStage_questions orc T' b0 _ hbd q hq
    exact Or.inr (Or.inl ⟨nS, qs₁, α, hsd, h1, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨q₀, rfl⟩)

end ExpTop

/-- **S8c.** -/
theorem logDeriv3_exp_questions {n : ℕ} (orc : ElemOracleFam) (T' : Tower n) (b0 : Lvl n)
    (α : Lvl (n + 1)) (r : LogDerivAns (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : logDeriv3 orc (T'.snoc (.exp b0)) α = some (r, qs)) :
    ∀ q ∈ qs, ∃ α₀, ldAlpha0 T' b0 α = some α₀ ∧ orc T' (T'.D b0) α₀ = .undecided ∧
      q = askAt T' b0 α₀ .logDeriv 0 := by
  intro q hq
  simp only [logDeriv3] at h
  unfold ldAlpha0
  split at h
  · rename_i z₁ rp hs
    rw [hs]
    dsimp only
    split_ifs at h with hd
    · cases h; simp at hq
    · split at h
      · split_ifs at h; cases h; simp at hq
      · cases h; simp at hq
      · rename_i hu
        cases h
        exact ⟨rp.coeff 0, by simp [hd], hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq
  · cases h

end Risch.P11b
