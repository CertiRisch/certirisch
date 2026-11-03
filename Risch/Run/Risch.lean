import Risch.Run.Run

/-!
# `risch` on log towers (ADR 0005 P10b; S17 as amended)

`risch T f` runs `runX` (log towers; an exp step answers `unknown .notYetImplemented`, Q2) and
checks the assembled S14′ certificate with the real `checkTowerIntegral`: a certificate that fails
the check answers `unknown .internalError`. The `notElementary` answer carries no certificate
(P7.5 §9); its meaning is `risch_sound`.
-/

universe u

namespace Risch

open Risch.Run

/-- Step `j` of `T` is an exponential step `exp b` (`b : Lvl j`), so `θ = Lvl.t j` and
`Dθ/θ = D b` are fixed by `j`. -/
def Tower.IsExpStepAt : {n : ℕ} → Tower n → ℕ → Prop
  | 0, .base, _ => False
  | n + 1, .snoc T s, j => (j = n ∧ ∃ b, s = .exp b) ∨ T.IsExpStepAt j

/-- **S17, as amended** (v0.4 review M-1, signed off 2026-11-03).

`parametricLogDeriv j hj hexp α n₀` cites the element-form question (P7.5 §10–§11)
`α = m·Dθ/θ + Dz/z`, `z ∈ (Lvl j)*`, at the exp step `j` (`θ = Lvl.t j`, `Dθ/θ = D b` where step
`j` is `exp b`), with `α : Lvl j` and optionally the degree-bound datum `n₀` (§12). Its spec
(`risch_unknown_sound`: the run did not decide that question on this payload) is P11's.
P10's Q2 adds `notYetImplemented`, removed in P11. -/
inductive UnknownReason {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (j : ℕ) (hj : j + 1 ≤ n) (hexp : T.IsExpStepAt j) (α : Lvl j)
      (n₀ : Option ℕ)
  | internalError
  | notYetImplemented

/-- **S17, as amended** (P7.5 §9): `notElementary` carries no certificate. -/
inductive RischResult {n : ℕ} (T : Tower n) (f : Lvl n) where
  | integral (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true)
  | notElementary
  | unknown (r : UnknownReason T)
  | invalidTower (w : TowerRelation T)

/-- The certificate of a run's `int` answer. -/
def certOf {n : ℕ} {T : Tower n} {f : Lvl n} (v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) : TowerIntegralCert T f := ⟨v, logs, roots⟩

/-- **The Risch algorithm on log towers** (P10b): the run, with its certificate checked. -/
def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  if T.isLogB then
    match runX T f with
    | .int v logs roots =>
      if h : checkTowerIntegral T f (certOf v logs roots) = true then
        .integral (certOf v logs roots) h
      else .unknown .internalError
    | .no => .notElementary
    | .internalError => .unknown .internalError
    | .notYetImplemented => .unknown .notYetImplemented
  else .unknown .notYetImplemented

end Risch
