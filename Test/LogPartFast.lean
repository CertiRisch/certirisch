import Risch

/-!
# The fast root-sum path (ADR 0005 P11.13 item 4)

`logPartF` computes the root sums from the subresultant PRS over `K[z]` (unverified). `logStageB`
uses it only if every root sum passes `rootOkG` **and** the remainder is a polynomial; otherwise
it falls back to the proved `logPartB` (`dynGcd`).

* **Positive:** on fuzz case 21 (`(t − x)(t² + x)(t³ − 2)` over `ℚ(x)(log x)`), the fast path is
  accepted: its root sum passes `rootOkG`, and the remainder is a polynomial.
* **Negative controls:**
  - a perturbed `S` with the old evidence fails `rootOkG`;
  - **a wrong `S` whose evidence `rootSumOfS` recomputes passes `rootOkG`**, but its remainder is
    **not** a polynomial. So `rootOkG` alone would not protect totality, and the remainder check
    is the one that sends such a result to the fallback.
* `risch` answers `integral` on case 21, with the certificate checked (timed in
  `scripts/run_tests.py`; it gave no answer within 15 minutes before).
-/

namespace Risch.Test.LogPartFast

open Risch Risch.Run CompPoly

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
def η₀ : Lvl 0 := T0.D x / x
def f21 : Lvl 1 := (-1/2 : Lvl 1) * (T1.D (t - X) / (t - X)) +
  (2/1 : Lvl 1) * (T1.D (t ^ 2 + X) / (t ^ 2 + X)) + (2/3 : Lvl 1) * ((1 / X) * (1 / (t ^ 3 - 2)))

instance : Differential (Lvl 0) := ⟨T0.D⟩
instance : Differential (Frac (Lvl 0)) := ⟨Frac.derivation (CPolynomial.C η₀)⟩

def I := logInputs η₀ f21
def F := logPartF η₀ (fun R => [R]) I.1 I.2.1 I.2.2.1 I.2.2.2

/-- All checks on one evaluation of `F` (each `#guard` would recompute it). -/
def checksOf (F : Option (List (ℚ × Frac (Lvl 0)) × List (RootSumG (Frac (Lvl 0))))) :
    List Bool :=
  match F with
  | some (logs, [r]) =>
    let wrong := rootSumOfS η₀ r.R [CPolynomial.C 1, CPolynomial.C 1]
    [ -- positive: accepted (one root sum, `rootOkG`, polynomial remainder)
      rootOkG r, (ippEntryX (logRem η₀ f21 logs [r]).1).isSome,
      -- negative control 1: a perturbed `S` with the old evidence fails `rootOkG`
      !rootOkG { r with S := r.S + 1 },
      -- negative control 2: a wrong `S` (`t + 1`) with recomputed evidence passes `rootOkG` …
      (wrong.map rootOkG) == some true,
      -- … but leaves a non-polynomial remainder, so the stage would fall back
      (wrong.map fun w => (ippEntryX (logRem η₀ f21 logs [w]).1).isSome) == some false ]
  | _ => [false]

#guard checksOf F = [true, true, true, true, true]

-- the whole run: `integral`, certificate checked
#guard match risch T1 f21 with | .integral _ _ => true | _ => false

end Risch.Test.LogPartFast
