import Risch

/-!
# P11a (2): the element-form oracle above level 0 (Lemma 7.3.1, p.251–253)

`expLogDerivX T η α` answers `α = m·η + Dz/z` (`m ∈ ℤ`, `z ∈ Lvl n*`; S31):
* Bronstein's Example 7.3.1 (p.254): candidate `M = 3`; `f − 3w` has residue `1/2`, so with `n = 1`
  the answer is **no** (the book's solution has `n = 2`);
* yes instances with the candidate from both of the lemma's branches (`deg q > 0`, and the
  remainder modulo `l_s·l_n⁻`), at a log top and at an exp top;
* no instances: a non-integer candidate, a non-integer residue after the candidate, `θ` in the
  denominator at an exp top;
* the extended p.252 descent (log top, `η ∈ k`, `α ∉ k`): decided;
* p.253's "failed" exit at an exp top with `η, α ∈ k` (the (7.40) case): `undecided`;
* `α = 0` is decided (`expLogDerivX_zero`);
* P9b at an exp level (`logDerivExp`): yes with `z = θ²·(θ + x)³·x`, no for `1/θ`, `1/2`.
Each `yes` is checked here by substitution (`yesOkX`), as every stage does.
-/

namespace Risch.Test.ElemOracle

open Risch Risch.Exp Risch.Run Risch.Rde

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def TL : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def t : Lvl 1 := Lvl.t 0

def sm {k : Type} : ExpLogDerivAns k → String
  | .yes m _ => s!"yes {m}" | .no => "no" | .undecided => "undecided"

/-- The answer, and a `yes` checked by substitution in `T`. -/
def chk {n : ℕ} (T : Tower n) (η α : Lvl n) : String :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  let a := expLogDerivX T η α
  if yesOkX η α a then sm a else "UNCHECKED"

-- Example 7.3.1 (p.254): `t = log x`, `η = Dθ/θ = −1/(x t²)`
def ηE : Lvl 1 := -1 / (X * t ^ 2)
#guard chk TL ηE ((5 * t ^ 2 + t - 6) / (2 * X * t ^ 2)) = "no"
-- the same `η`, an honest instance: `α = 3η + D(x·t)/(x·t)` (remainder branch)
#guard chk TL ηE (3 * ηE + (t + 1) / (X * t)) = "yes 3"
-- non-integer candidate `1/2`: no
#guard chk TL ηE ((1 / 2) * ηE + 1 / X) = "no"
-- `deg q > 0` branch: `η = D(t²) = 2t/x`, `α = −2η + Dt/t`
#guard chk TL (2 * t / X) (-4 * t / X + 1 / (X * t)) = "yes -2"
-- `deg q > 0`, the polynomial parts are not proportional: no
#guard chk TL (2 * t / X) (t ^ 2 / X) = "no"
-- `α = 0`
#guard chk TL (2 * t / X) 0 = "yes 0"
-- the extended descent: `η = D(t + x) = 1/x + 1 ∈ k`, `α = 3η + D(t + 2)/(t + 2)`
def ηD : Lvl 1 := TL.D (t + X)
#guard chk TL ηD (3 * ηD + TL.D (t + 2) / (t + 2)) = "yes 3"
#guard chk TL ηD ((7 / 2) * ηD + TL.D (t + 2) / (t + 2)) = "no"
#guard chk TL ηD (3 * ηD + 1 / (2 * (t + 2) * X)) = "no"   -- residue 1/2

-- exp top `θ = eˣ`, `η = Dθ = θ` (the old E7 question `α = −1/2`): no
#guard chk T1 t (-1 / 2) = "no"
#guard chk T1 t (2 * t + 1 + 3 * (t + 1) / (t + X)) = "yes 2"     -- z = θ·(θ + x)³
#guard chk T1 t (2 * t + 1 + 3 / (t + X)) = "no"                  -- residue 3/(1 − x)
#guard chk T1 (T1.D (1 / t)) (-(T1.D (1 / t)) + T1.D (X * t) / (X * t)) = "yes -1"
-- p.253's "failed" exit (`η = 2x ∈ k` at an exp top): undecided
#guard chk T1 (2 * X) (-1 / 2) = "undecided"
#guard chk T1 (2 * X) 0 = "yes 0"
-- **P11a review M-1** (review 3 I-2's control): at the same "failed" exit the cheap checked
-- candidates decide the easy questions: `α = m·η` (`z = 1`) and `α = Dz/z` with `z` one level down
#guard chk T1 (2 * X) (2 * X) = "yes 1"
#guard chk T1 (2 * X) (4 * X) = "yes 2"
#guard chk T1 (2 * X) (-6 * X) = "yes -3"
#guard chk T1 (2 * X) (1 / X) = "yes 0"
-- still `undecided` (no cheap candidate; `−1/2` and `x` are in fact unsolvable, `1 = Dθ/θ` solvable)
#guard chk T1 (2 * X) X = "undecided"
#guard chk T1 (2 * X) 1 = "undecided"

-- `α = 0` at the base for every `η` (`expLogDerivX_zero`): before this was decided first, `elemForm0`
-- answered `undecided` for `η` with zero polynomial and non-simple parts (`η = 0`, `1/(x² − 2)`)
#guard chk T0 0 0 = "yes 0"
#guard chk T0 (1 / (x ^ 2 - 2)) 0 = "yes 0"
-- `α = 1/x` with such an `η` was `undecided` (Lemma 7.3.1 fails: no polynomial parts,
-- squarefree `lcm`; no caller asks it, since an exp step's `η = Db` has a polynomial or a
-- non-simple part); `α = 1` is a correct `no` (its polynomial part)
-- since P11a review M-1 the cheap candidate `z = x` (P9b) answers it: `1/x = Dx/x`
#guard chk T0 (1 / (x ^ 2 - 2)) (1 / x) = "yes 0"
#guard chk T0 (1 / (x ^ 2 - 2)) 1 = "no"

-- P9b at an exp level, through the exp top's path: `IsLogDerivElt β` is `stripL`, then the element
-- form of the remainder one level down (here `β` asked of the oracle with `η = D(x·θ²)`,
-- whose candidate is `M = 0`)
def logDerivAtExp (β : Lvl 1) : String := chk T1 (T1.D (X * t ^ 2)) β
#guard logDerivAtExp (2 + 3 * (t + 1) / (t + X) + 1 / X) = "yes 0"
#guard logDerivAtExp (1 / t) = "no"
#guard logDerivAtExp (1 / 2) = "no"
#guard logDerivAtExp (1 / (t + X) ^ 2) = "no"

end Risch.Test.ElemOracle
