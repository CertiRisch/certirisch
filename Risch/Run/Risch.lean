import Risch.Run.Question

/-!
# `risch`'s answer types (S17 as amended; P11)

`RischResult`, `UnknownReason` and `certOf`. `risch` itself (P11's body: the run `runU`, its
certificate checked) is in `Risch/Exp/Driver.lean`, after the run; its meaning is `risch_sound`
(`Risch/Run/Headline.lean`).
-/

universe u

namespace Risch

open Risch.Run

/-- Step `j` of `T` is an exponential step `exp b` (`b : Lvl j`), so `θ = Lvl.t j` and
`Dθ/θ = D b` are fixed by `j`. -/
def Tower.IsExpStepAt : {n : ℕ} → Tower n → ℕ → Prop
  | 0, .base, _ => False
  | n + 1, .snoc T s, j => (j = n ∧ ∃ b, s = .exp b) ∨ T.IsExpStepAt j

/-- **S17, as amended** (v0.4 review M-1, signed off 2026-11-03; **P11 change, signed off**
(P11.13, U1 (a)): `parametricLogDeriv` cites a nonempty list of `PLDQ` questions, each computed by
the run (P2/P3); its meaning is `risch_unknown_sound`).

`parametricLogDeriv j hj hexp α n₀` cites the element-form question (P7.5 §10–§11)
`α = m·Dθ/θ + Dz/z`, `z ∈ (Lvl j)*`, at the exp step `j` (`θ = Lvl.t j`, `Dθ/θ = D b` where step
`j` is `exp b`), with `α : Lvl j` and optionally the degree-bound datum `n₀` (§12). Its spec
(`risch_unknown_sound`: the run did not decide that question on this payload) is P11's.
P10's Q2 adds `notYetImplemented`, removed in P11. -/
inductive UnknownReason {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (qs : List (PLDQ T)) (hne : qs ≠ [])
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

end Risch
