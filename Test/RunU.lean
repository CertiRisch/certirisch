import Risch

/-!
# P11a item 5: the run `runU` on exp towers, end to end

Every stage runs on the real data, and each `int` answer's certificate is checked by the real
S14′ checker `checkTowerIntegral`.
* `ℚ(x)(eˣ)`:
  - `∫ x·eˣ` is `int` with `v = (x − 1)eˣ`;
  - `∫ eˣ/x` is **no**;
  - `∫ (eˣ)² = e^{2x}/2`;
  - path test E5's integrand is `int`;
  - `∫ 1/(eˣ + x)` is **no** (at the residue criterion).
* `ℚ(x)(e^{−x²})`: `∫ e^{−x²}` is **no** (H6c).
* `ℚ(x)(eˣ)(e^{x/2 + e^{−x}})`: P7.5 §10's `∫ φ` is **no**. The question `−1/2` at `j = 0` is
  decided by `elemForm0`, so no `unknown`.
* `ℚ(x)(eˣ)(e^{x²})`:
  - `∫ eˣ·e^{x²}` is **no** (path E2, through CancelExp's "no" branch);
  - `∫ (2x + 1)·eˣ·e^{x²} = eˣ·e^{x²}` is `int`.
* The `unknown` channel (E7): on `ℚ(x)(eˣ)(e^{eˣ})` the old E7 question is now decided by
  Lemma 7.3.1 (a **no**); on `ℚ(x)(eˣ)(e^{x²})` the same RDE shape reaches p.253's "failed" exit
  and cites exactly its question.
-/

namespace Risch.Test.RunU

open Risch Risch.Exp Risch.Run

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def summary {n : ℕ} {T : Tower n} : RunResU T → String
  | .int _ _ _ => "int" | .no => "no" | .undecided _ => "undecided"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"
def certOk {n : ℕ} (T : Tower n) (f : Lvl n) : Bool := match runU T f with
  | .int v logs roots => checkTowerIntegral T f (certOf v logs roots) | _ => false

-- `ℚ(x)(eˣ)`
def T1 : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
#guard certOk T1 (X * θ)
#guard match runU T1 (X * θ) with | .int v _ _ => decide (v = (X - 1) * θ) | _ => false
#guard summary (runU T1 (θ / X)) = "no"
#guard certOk T1 (θ ^ 2)
def fE5 : Lvl 1 := θ / (θ + 1) + θ / (θ + 1) ^ 2 + 1 / θ
#guard certOk T1 fE5
def fNo : Lvl 1 := 1 / (θ + X)
#guard summary (runU T1 fNo) = "no"

-- `ℚ(x)(e^{−x²})`
def Tg : Tower 1 := T0.snoc (.exp (-x ^ 2))
#guard summary (runU Tg (Lvl.t 0)) = "no"

-- P7.5 §10: `ℚ(x)(eˣ)(φ)`, `Dφ/φ = 1/2 − 1/θ`
def T2 : Tower 2 := T1.snoc (.exp (X / 2 + 1 / θ))
#guard summary (runU T2 (Lvl.t 1)) = "no"

-- `ℚ(x)(eˣ)(e^{x²})`
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def θ3 : Lvl 2 := Lvl.up θ
#guard summary (runU T3 (θ3 * φ3)) = "no"
def f3 : Lvl 2 := (2 * Lvl.up X + 1) * θ3 * φ3
#guard certOk T3 f3

/-! ### The `unknown` channel (path E7): a question at `j = 1` -/

-- `ℚ(x)(eˣ)(φ = e^{eˣ})`, `Dφ = θ·φ`: the RDE `Dv + (1/2 − θ/φ)·v = 1`. Its degree bound asks
-- `α = −1/2` with `η = θ` at `j = 1`. Before P11a (2) the oracle answered `undecided` there; now
-- Lemma 7.3.1 decides it (candidate `M = 0`, then `m = −1/2` is forced at `ℚ(x)`): a **no**.
def T2' : Tower 2 := T1.snoc (.exp θ)
def φ' : Lvl 2 := Lvl.t 1
def fR : Lvl 2 := 1 / 2 - Lvl.up θ / φ'
#guard match rdeX T2' fR 1 with | .no => true | _ => false

-- `ℚ(x)(eˣ)(φ = e^{x²})`: the same RDE shape `Dv + (1/2 − θ/φ)·v = 1` asks `α = −1/2` with
-- `η = 2x ∈ ℚ(x)` at `j = 1`: p.253's "failed" exit (`η, α` in the level below an exp top, the
-- (7.40) case), so the oracle answers `undecided` and the run cites exactly that question.
def fR3 : Lvl 2 := 1 / 2 - θ3 / φ3
#guard match rdeX T3 fR3 1 with
  | .undecided [q] => decide (q.j = 1) && decide (q.α = -1 / 2) &&
      (match q.site with | .degreeBound => true | _ => false) && decide (q.bound = 0)
  | _ => false

-- P11a's guard: a log step above an exp step is `notYetImplemented`
def Tel : Tower 2 := T1.snoc (.log X ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
#guard summary (runU Tel (Lvl.t 1)) = "notYetImplemented"
#guard match rischU T1 (X * θ) with | .inl (.integral _ _) => true | _ => false
#guard match rischU T1 (θ / X) with | .inl .notElementary => true | _ => false

end Risch.Test.RunU
