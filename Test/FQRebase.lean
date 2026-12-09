import Risch.TB.RebaseLawful

/-!
# Known debt 27 step 1: `FQ.rebase` (`c_w ↦ c_wᵈ`) and `opsFQ`'s `rebase`

Sanity tests for the definition. Each would fail if the map were trivial, the identity, or
substituted the wrong parameter:
- `c₁ ↦ c₁²` and `c₁ ↦ c₁³`, with `c₀` and the rationals fixed;
- a quotient `(c₁ + 1)/(c₁ − 1) ↦ (c₁² + 1)/(c₁² − 1)`;
- the hom property on a sample;
- injectivity on a sample (`c₁` and `−c₁` stay distinct);
- `d = 0` acting as `d = 1` (the exponent is `max d 1`);
- through `cfFQ`: symbol `j` is the parameter `c_{k+1+j}`.
-/

namespace Risch.FF.TestRebase

open Risch Risch.FF Risch.TB

abbrev F := FQ 2
def c0 : F := FQ.fvar 2 0
def c1 : F := FQ.fvar 2 1
def c2 : F := FQ.fvar 2 2

-- `c₁ ↦ c₁²`, `c₁ ↦ c₁³`; `c₀`, `c₂` and rationals fixed
#guard FQ.rebase 1 2 c1 == c1 ^ 2
#guard FQ.rebase 1 3 c1 == c1 ^ 3
#guard FQ.rebase 1 2 c1 != c1
#guard FQ.rebase 1 2 c0 == c0 && FQ.rebase 1 2 c2 == c2
#guard FQ.rebase 1 2 ((3 : ℚ) / 7 : F) == ((3 : ℚ) / 7 : F)
-- a quotient
#guard FQ.rebase 1 2 ((c1 + 1) / (c1 - 1)) == (c1 ^ 2 + 1) / (c1 ^ 2 - 1)
-- the hom property on a sample
def a : F := (c0 * c1 + 2) / (c1 ^ 2 - c2)
def b : F := c1 - c0 / (c1 + 3)
#guard FQ.rebase 1 3 (a * b) == FQ.rebase 1 3 a * FQ.rebase 1 3 b
#guard FQ.rebase 1 3 (a + b) == FQ.rebase 1 3 a + FQ.rebase 1 3 b
#guard FQ.rebase 1 3 (a / b) == FQ.rebase 1 3 a / FQ.rebase 1 3 b
-- injectivity on a sample: `c₁` and `−c₁` stay distinct under `d = 2` (their squares agree)
#guard FQ.rebase 1 2 c1 != FQ.rebase 1 2 (-c1)
#guard (c1 ^ 2 : F) == (-c1) ^ 2
-- `d = 0` acts as `d = 1`
#guard FQ.rebase 1 0 a == a && FQ.rebase 1 1 a == a

/-! ## Through the builder's configuration over `FQ 0` with `J = 2` (symbols `c₁`, `c₂`) -/

/-- `rebase` does not read the representative, so the zero one serves. -/
def cf : BCfg (FQ 0) (FQ 2) := cfFQ (fun _ => FQpair.zero) 0 2

#guard cf.ops.rebase 0 2 c1 == c1 ^ 2 && cf.ops.rebase 0 2 c2 == c2
#guard cf.ops.rebase 1 2 c2 == c2 ^ 2 && cf.ops.rebase 1 2 c1 == c1
-- the image of `ι` (`c₀`) is fixed; an out-of-range symbol index changes nothing
#guard cf.ops.rebase 0 5 c0 == c0 && cf.ops.rebase 1 5 c0 == c0
#guard cf.ops.rebase 2 5 c1 == c1 && cf.ops.rebase 2 5 c2 == c2

/-- The lawfulness statement, instantiated. -/
example (rep : FQRep) : RebaseLawful (cfFQ rep 0 2) := rebaseLawful_cfFQ rep 0 2

end Risch.FF.TestRebase
