/-! `segCheck`'s guards (copied from `Test/Adr76Interval.lean`), run on the library file and each mutant. -/

namespace TestsSeg
open Risch Risch.Printed Risch.Analytic.QI

def X : DExpr := .x
def L (p q : ℚ) : DExpr := .add (.mul (.rat p) .x) (.rat q)
def two : DExpr := .sin (.add (.log X) (.inv (L 1 (-2))))
def neg : DExpr := .cos (.log (L (-1) 1))

/-! ## The check: honest intervals -/

#guard segCheck 1 (some 0) none (.sin (.log X))
#guard segCheck (-5/3) (some (-2)) none (.cos (.log (L 3 6)))
#guard segCheck 1 (some 0) (some 2) two
#guard segCheck 0 none (some 1) neg
#guard segCheck (-1) none none (.arctan (L 1 1))
#guard segCheck 1 (some (1/2)) (some (3/2)) two              -- a smaller interval is fine
#guard segCheck 1 (some 0) none (.sin (.zpow X (-2)))

/-! ## Forged intervals (each near an honest one) -/

#guard !segCheck 1 none none (.sin (.log X))                 -- no bound at all
#guard !segCheck 1 (some (-1/100)) none (.sin (.log X))      -- a bound past the singularity
#guard !segCheck (-1) none (some 0) (.sin (.log X))          -- the wrong side: log of a negative number
#guard segCheck (-1) none (some 0) (.sin (.inv X))           -- (non-vacuous: for 1/x that side is fine)
#guard !segCheck 1 (some 0) (some 3) two                     -- across the pole at 2
#guard !segCheck 3 (some 0) (some 2) two                     -- the anchor outside
#guard !segCheck 0 (some 0) (some 2) two                     -- the anchor at the end
#guard !segCheck 0 none (some 2) neg                         -- past the end, a negative slope
#guard !segCheck 1 (some 0) none (.sin (.log (.mul X X)))    -- not linear: refused, not guessed
#guard !segCheck 1 (some 0) none (.arctan (.inv (.rat 0)))   -- 1/0
-- the curve variable and arccos, inside a listed argument and bare
#guard !segCheck 0 none none (.sin .y)
#guard !segCheck 0 none none (.sin (.arccos .x))
#guard !segCheck 0 none none .y
#guard !segCheck 0 none none (.arccos .x)

end TestsSeg
