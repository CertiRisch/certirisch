import Risch.GK.C6c7.Run
import Risch.GK.C6c5.RBK1Exits
import Risch.GC.R2Decide

/-!
# ADR 0065 GK group 4: the mixed branch at genus ≥ 1 — ℚ regressions

The genus ≥ 1 dispatch over `K` (`Risch.GK.C6c.logBranchC1K`) at `K = ℚ` (`d = 1`, through `toK`) against the ℚ run
(`integrateMC1`, removed in ADR 0065 §28.59; its root-block branch `rbBranchC1` stays), on `y² = x³ − 2`:

* (J1) `(5/(x − 3) + 6/(x − 2))·dx/y` (mixed over ℚ: residues `±1` on linear factors, `±√6` on `z² − 6`):
  `notElementary` from both (the divisor `(3, 5) − (3, −5)` is non-torsion);
* (J2) `6·dx/((x − 2)·y)` (only the nonlinear factor): `notElementary` from both (its divisor is `3`-torsion, the
  root-block run answers `ok`, and the tail finds the holomorphic remainder).

The runs' answers are compared by kind: at `K = ℚ` the generic run takes its base point from `baseSearchK` over
`Kᵢ` and the ℚ run from `xASearch` over `ℚ(i)`, so `integral` blocks could differ by the order `N` (both correct);
neither input here is `integral`. Every route flag is guarded. Negative controls: each guard compares with one
specific value, so none passes vacuously.
-/

set_option autoImplicit false

namespace Adr65GKMixed1Q

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField

def kindK {K : Type} [Field K] {inp : AlgInputK K} : AlgResult2K K inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

def kindQ {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

/-- The route flags the run reads: `(checkAccept, genus, resZeroC, resRatC)`. -/
def routeK {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] (inp : AlgInputK K) :
    Option (Bool × ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    let r := Risch.GK.C6c.remC inp B mc
    some (AC.checkAccept inp.C B mc Bi mci δ, Risch.GC.C5c.genusC δ, Risch.GK.C4.resZeroC inp.C B mc r,
      Risch.GK.C4.resRatC inp.C B mc r)
  | _ => none

/-- The genus ≥ 1 dispatch on the run's accepted data. -/
def run1 {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] (inp : AlgInputK K) :
    AlgResult2K K inp :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      Risch.GK.C6c.logBranchC1K inp B mc Bi mci δ hA hn hl hd
    else .refused .outOfScope
  | _ => .refused .outOfScope
  else .refused .outOfScope else .refused .outOfScope else .refused .outOfScope

def X : PQ := CPolynomial.X
/-- (J1) `(5/(x − 3) + 6/(x − 2))·dx/y = (11x − 28)·y/((x − 3)(x − 2)(x³ − 2))`. -/
def J1 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [0, 11 * X - 28], (X - 3) * (X - 2) * (X ^ 3 - 2)⟩
/-- (J2) `6·dx/((x − 2)·y)`. -/
def J2 : AlgInput := ⟨⟨2, [-(X ^ 3) + 2, 0]⟩, [0, 6], (X - 2) * (X ^ 3 - 2)⟩

#guard routeK (toK J1) == some (true, 1, false, false)
#guard kindQ (integrateMCcQ J1) == 1  -- was `integrateMC1` (removed in ADR 0065 §28.59)
#guard kindK (run1 (toK J1)) == 1
#guard routeK (toK J2) == some (true, 1, false, false)
#guard kindQ (integrateMCcQ J2) == 1  -- was `integrateMC1` (removed in ADR 0065 §28.59)
#guard kindK (run1 (toK J2)) == 1

end Adr65GKMixed1Q
