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

/-- **S17, as amended** (P0 shape; P10's Q2 adds `notYetImplemented`, removed in P11). -/
inductive UnknownReason {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (m : ℕ) (hm : m + 1 ≤ n) (f w : Lvl (m + 1))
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
