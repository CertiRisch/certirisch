import Risch

/-!
# ADR 0007 P2: `rischB` and `rischW` evaluated (`#guard`)

One control per branch of `rischW` (D6): an irregular tower gives `invalidTower`, and a regular
one gives the run's answer, which agrees with the shipped `risch` where that already decides. The
end-to-end path test (ADR 0007 Appendix C, `T4b`) is `Test/B1PathTest.lean` (timed: it runs the
algorithm on a three-level tower, interpreted).
-/

namespace Risch.B1.RunTests

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def θ : Lvl 1 := Lvl.t 0
-- ℚ(x)(e^{x²}), and an irregular tower: eˣ adjoined twice
def G1 : Tower 1 := T0.snoc (.exp (x ^ 2))
def g : Lvl 1 := Lvl.t 0
def Bad : Tower 2 := T1.snoc (.exp X)

def res {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv qs _) => s!"unknown {qs.length}"
  | .unknown _ => "unknown other"
  | .invalidTower _ => "invalidTower"

/-! ## `rischW`'s branches (D6) -/
-- irregular tower: invalidTower (from the tower check, before any run) …
#guard res (rischW Bad (Lvl.t 1)) == "invalidTower"
#guard res (risch Bad (Lvl.t 1)) == "invalidTower"
-- … and a regular tower is not refused (honest control): ∫ e^{x²} is not elementary
#guard res (rischW G1 g) == "notElementary"
#guard res (risch G1 g) == "notElementary"
-- integral answers: ∫ 2x·e^{x²} = e^{x²}; ∫ eˣ = eˣ
#guard res (rischW G1 (2 * Lvl.up x * g)) == "integral"
#guard res (rischW T1 θ) == "integral"
-- rational base: ∫ 1/(x+1) is integral (a log); ∫ 0 is integral
#guard res (rischW T0 (1 / (x + 1))) == "integral"
#guard res (rischW T0 0) == "integral"

end Risch.B1.RunTests
