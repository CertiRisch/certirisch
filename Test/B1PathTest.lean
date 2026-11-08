import Risch

/-!
# ADR 0007 P2: the end-to-end path test on the library (`#guard`, timed)

The end-to-end path test of ADR 0007 (Appendix C, `T4b`) on the library's `rischW`, now computed
rather than drafted: the pre-switch algorithm `rischV` answers `unknown` with one cited question;
`rischB` (the run with the combined family, D4c), `rischW` and, since the switch (P3), `risch`
answer `notElementary`. This is ADR 0007's recorded `unknown → notElementary` change (not a rule 14
flip). The branch controls of `rischW` are `Test/B1RunTests.lean`.

Split into one file per evaluation (each ~4.4 min interpreted) so they run in parallel: `rischV` in
`Test/B1PathTestV.lean`, `rischB` in `Test/B1PathTestB.lean`, `rischW` here. `risch` is `rischW` by
definition (`Risch/Structure/Switch.lean`), so its evaluation is replaced by `rfl`. The fixture
definitions are copied verbatim in each file.
-/

namespace Risch.B1.PathTest

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def θ : Lvl 1 := Lvl.t 0
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def θ3 : Lvl 2 := Lvl.up θ
def X3 : Lvl 2 := Lvl.up X
def b0 : Lvl 2 := -(X3 ^ 2) / 2 - θ3 / ((1 - 2 * X3) * φ3)
def T4b : Tower 3 := T3.snoc (.exp b0)
def ψ : Lvl 3 := Lvl.t 2

def res {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv qs _) => s!"unknown {qs.length}"
  | .unknown _ => "unknown other"
  | .invalidTower _ => "invalidTower"

/-! ## The path test (ADR 0007 Appendix C) on the library -/
-- the switched algorithm: notElementary
#guard res (rischW T4b ψ) == "notElementary"
-- the library's `risch` since the switch (P3; it was `unknown 1` before) is `rischW`, by definition,
-- so it answers `notElementary` too (this replaced its own ~4.4-minute evaluation)
example : risch T4b ψ = rischW T4b ψ := rfl

end Risch.B1.PathTest
